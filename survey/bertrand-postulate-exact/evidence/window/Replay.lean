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
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 4
+ 10 2
s 1
* 12 1
+ 13 0
* 12 14
+ 15 0
* 12 16
+ 17 0
* 12 18
+ 19 0
* 12 20
+ 21 0
* 12 22
+ 23 1
* 12 24
+ 25 0
* 12 26
+ 27 0
* 12 28
+ 29 1
= 11 30
imp 31 6
all 32
imp 33 6
+ 12 2
= 35 4
imp 36 6
all 37
imp 38 6
* 4 2
v n2
= 40 41
imp 42 6
all 43
imp 44 6
= 2 1
imp 46 6
= 2 4
imp 47 48
imp 45 49
all 50
imp 51 6
imp 39 52
imp 53 6
s 41
+ 55 2
= 56 4
imp 57 6
all 58
imp 59 6
+ 4 2
* 12 41
= 61 62
imp 63 6
all 64
imp 65 6
imp 66 6
imp 60 67
imp 68 6
imp 69 6
imp 54 70
imp 71 6
imp 72 6
all 73
imp 74 6
imp 34 75
imp 9 76
all 77"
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
= 10 20
imp 221 89
all 222
imp 223 89
imp 205 224
all 225
all 226
imp 191 89
imp 228 209
all 229
all 230
s 57
+ 232 0
= 233 8
imp 234 89
all 235
imp 236 89
= 65 20
imp 238 89
all 239
imp 240 89
= 0 57
imp 242 89
= 0 8
imp 243 244
imp 241 245
all 246
imp 247 89
imp 237 248
imp 249 89
* 232 20
= 11 251
imp 252 89
all 253
imp 254 89
s 117
+ 256 0
= 257 20
imp 258 89
all 259
imp 260 89
s 132
+ 262 0
= 263 8
imp 264 89
all 265
imp 266 89
* 232 132
= 11 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 267 273
imp 274 89
imp 275 89
imp 250 276
imp 277 89
imp 278 89
all 279
imp 280 89
imp 261 281
= 257 8
imp 283 89
all 284
imp 285 89
imp 286 281
imp 282 287
imp 255 288
imp 250 289
all 290
all 291
all 292
* 1 1
+ 294 0
= 295 1
imp 296 89
all 297
imp 298 89
+ 57 0
* 57 57
= 300 301
imp 302 89
all 303
imp 304 89
imp 305 89
imp 299 306
imp 307 89
* 8 8
s 309
+ 310 0
* 9 9
= 311 312
imp 313 89
all 314
imp 315 89
all 316
+ 309 0
= 318 309
imp 319 89
all 320
imp 321 89
imp 316 89
imp 322 323
imp 324 89
all 325
= 318 20
imp 327 89
all 328
imp 329 89
= 174 312
imp 331 89
all 332
imp 333 89
imp 334 89
imp 330 335
imp 336 89
= 318 256
imp 338 89
all 339
imp 340 89
s 256
+ 342 0
= 343 312
imp 344 89
all 345
imp 346 89
imp 347 89
imp 341 348
imp 349 89
imp 350 89
all 351
imp 352 89
imp 337 353
all 354
all 355
imp 337 89
all 357
imp 358 89
all 359
= 76 8
imp 361 89
all 362
imp 363 89
= 8 57
imp 365 89
imp 250 89
imp 192 367
imp 366 368
imp 364 369
all 370
all 371
= 233 20
imp 373 89
all 374
imp 375 89
imp 191 367
imp 376 377
imp 364 378
all 379
all 380
= 263 117
imp 382 89
all 383
imp 384 89
= 300 20
imp 386 89
all 387
imp 388 89
s 151
+ 390 0
= 391 153
imp 392 89
all 393
imp 394 89
imp 113 395
imp 389 396
imp 385 397
all 398
all 399
all 400
all 401
= 10 309
imp 403 89
all 404
imp 405 89
imp 237 406
all 407
imp 337 224
imp 376 409
all 410
all 411
all 409
imp 237 413
all 414
imp 244 89
imp 416 89
imp 243 417
imp 418 89
imp 419 89
imp 241 420
imp 421 89
imp 422 89
all 423
imp 424 89
imp 367 425
imp 237 426
all 427
= 54 8
imp 429 89
all 430
imp 431 89
imp 432 196
all 433
= 8 1
imp 435 89
imp 197 436
imp 364 437
all 438
all 439
= 300 8
imp 441 89
all 442
imp 443 89
= 28 75
imp 445 89
all 446
imp 447 89
imp 444 448
all 449
all 450
imp 197 113
imp 364 452
all 453
all 454
imp 224 89
imp 237 456
imp 457 89
imp 458 89
imp 241 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 367 464
imp 237 465
all 466
* 20 20
+ 468 0
= 469 117
imp 470 89
all 471
imp 472 89
= 318 117
imp 474 89
all 475
imp 476 89
= 257 312
imp 478 89
all 479
imp 480 89
imp 481 89
imp 477 482
imp 483 89
imp 484 113
imp 473 485
all 486
all 487
all 488
all 485
imp 241 89
imp 490 491
imp 237 492
all 493
imp 494 89
imp 237 495
imp 496 89
imp 250 497
imp 497 250
imp 499 89
imp 498 500
imp 501 89
all 502
= 65 117
imp 504 89
all 505
imp 506 89
imp 507 89
imp 209 508
imp 237 509
all 510
= 0 20
imp 243 512
imp 507 513
all 514
imp 515 89
imp 376 516
imp 517 89
imp 511 518
imp 334 519
imp 376 520
all 521
all 522
+ 0 57
= 198 524
all 525
* 232 117
+ 527 8
+ 251 0
+ 528 529
+ 117 20
* 232 531
+ 532 11
= 530 533
all 534
all 535
all 536
all 537
* 232 0
+ 539 232
* 232 524
+ 541 1
= 540 542
all 543
+ 57 57
* 232 57
+ 546 1
= 545 547
= 232 547
* 232 8
+ 550 0
* 20 551
* 232 75
+ 553 76
= 552 554
all 555
all 556
all 557
* 547 547
* 232 547
+ 560 1
= 559 561
* 547 561
* 232 561
+ 564 1
= 563 565
* 547 565
* 232 565
+ 568 1
= 567 569
* 547 569
* 232 569
+ 572 1
= 571 573
* 547 573
* 232 573
+ 576 1
= 575 577
* 547 577
* 232 577
+ 580 1
= 579 581
+ 581 57
+ 580 57
= 583 584
* 232 581
+ 586 1
+ 587 547
* 232 584
+ 589 1
= 588 590
* 547 584
= 592 590
+ 590 57
+ 589 57
= 594 595
* 232 590
+ 597 1
+ 598 547
* 232 595
+ 600 1
= 599 601
* 547 595
= 603 601
+ 601 57
+ 600 57
= 605 606
+ 577 57
+ 576 57
= 608 609
+ 584 57
* 232 609
+ 612 1
= 611 613
+ 57 595
* 232 613
+ 616 1
= 615 617
+ 547 606
* 232 617
+ 620 57
= 619 621
+ 581 547
= 623 613
* 547 609
= 625 613
* 547 613
= 627 617
* 547 617
+ 620 1
= 629 630
+ 630 57
= 632 621
+ 617 57
+ 616 57
= 634 635
+ 621 57
* 232 635
+ 638 1
= 637 639
+ 547 57
+ 546 57
= 641 642
s 232
= 644 642
+ 642 57
= 646 561
s 644
= 648 561
+ 561 57
+ 560 57
= 650 651
s 648
= 653 651
+ 651 57
* 232 642
+ 656 1
= 655 657
s 653
= 659 657
+ 657 57
+ 656 57
= 661 662
s 659
= 664 662
+ 613 57
+ 612 57
= 666 667
+ 573 57
+ 572 57
= 669 670
+ 609 57
* 232 670
+ 673 1
= 672 674
+ 667 57
* 232 674
+ 677 1
= 676 678
+ 635 642
* 232 678
+ 681 1
= 680 682
+ 639 662
* 232 682
+ 685 57
= 684 686
+ 662 57
= 688 565
s 664
= 690 565
+ 565 57
+ 564 57
= 692 693
s 690
= 695 693
+ 693 57
* 232 651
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
* 232 657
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
* 232 662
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
= 730 569
s 728
= 732 569
+ 569 57
+ 568 57
= 734 735
s 732
= 737 735
+ 735 57
* 232 693
+ 740 1
= 739 741
s 737
= 743 741
+ 741 57
+ 740 57
= 745 746
s 743
= 748 746
+ 746 57
* 232 699
+ 751 1
= 750 752
s 748
= 754 752
+ 752 57
+ 751 57
= 756 757
s 754
= 759 757
+ 757 57
* 232 704
+ 762 1
= 761 763
s 759
= 765 763
+ 763 57
+ 762 57
= 767 768
* 768 547
* 232 768
+ 771 1
= 770 772
+ 704 547
= 774 715
+ 768 651
* 232 721
+ 777 1
= 776 778
+ 772 704
* 232 778
+ 781 57
= 780 782
* 232 772
+ 784 1
+ 785 768
* 232 782
+ 787 57
= 786 788
* 768 651
= 790 788
+ 778 547
* 232 726
+ 793 1
= 792 794
+ 794 57
+ 793 57
= 796 797
+ 782 651
* 232 797
+ 800 1
= 799 801
+ 801 57
+ 800 57
= 803 804
+ 788 704
* 232 804
+ 807 1
= 806 808
* 232 788
+ 810 1
+ 811 768
* 232 808
+ 813 57
= 812 814
* 768 704
= 816 814
+ 797 57
= 818 573
+ 804 547
= 820 609
+ 808 651
= 822 667
+ 814 704
= 824 682
* 232 814
+ 826 1
+ 827 768
= 828 686
* 768 768
= 830 686
+ 565 642
= 832 704
+ 569 657
= 834 763
= 11 1
imp 836 89
all 837
imp 838 89
imp 839 196
all 840
* 117 0
= 842 20
imp 843 89
all 844
imp 845 89
= 842 21
imp 847 89
all 848
imp 849 89
= 842 8
imp 851 89
all 852
imp 853 89
imp 850 854
imp 846 855
all 856
all 857
all 858
+ 565 547
= 860 699
* 547 651
= 862 699
+ 752 547
= 864 763
* 547 704
= 866 763
* 763 547
* 232 763
+ 869 1
= 868 870
+ 763 651
* 232 715
+ 873 57
= 872 874
+ 870 704
* 232 874
+ 877 57
= 876 878
* 232 870
+ 880 1
+ 881 763
* 232 878
+ 883 1
= 882 884
* 763 651
= 886 884
+ 874 547
+ 777 57
= 888 889
+ 889 57
= 891 794
+ 878 651
* 232 794
+ 894 1
= 893 895
+ 884 704
* 232 895
+ 898 57
= 897 899
* 232 884
+ 901 1
+ 902 763
* 232 899
+ 904 1
= 903 905
* 763 704
= 907 905
+ 895 547
= 909 801
+ 899 651
= 911 808
+ 905 704
= 913 814
* 232 905
+ 915 1
+ 916 763
= 917 827
* 763 768
= 919 827
+ 804 57
= 921 577
+ 808 642
= 923 584
+ 814 662
= 925 617
+ 827 726
= 927 621
+ 741 642
= 929 757
+ 561 547
= 931 657
* 547 642
= 933 657
* 547 657
= 935 710
* 547 710
* 232 710
+ 938 1
= 937 939
+ 651 547
= 941 662
+ 699 651
= 943 726
+ 757 699
= 945 797
* 232 757
+ 947 1
+ 948 757
= 949 804
* 757 642
= 951 804
* 757 657
= 953 808
* 757 710
+ 813 1
= 955 956
* 757 939
* 232 956
+ 959 1
= 958 960
+ 808 561
= 962 613
+ 956 565
= 964 617
+ 960 735
= 966 621
+ 569 547
= 968 741
* 547 693
= 970 741
+ 57 693
= 972 699
+ 547 741
= 974 752
+ 939 547
+ 873 1
= 976 977
* 547 715
= 979 977
+ 752 699
= 981 794
* 232 752
+ 983 1
+ 984 752
= 985 895
* 752 642
= 987 895
* 752 657
+ 898 1
= 989 990
+ 794 547
= 992 573
+ 895 651
= 994 609
+ 990 699
= 996 613
* 232 990
+ 998 1
+ 999 752
= 1000 617
* 752 715
= 1002 617
* 752 977
= 1004 630
+ 547 547
= 1006 561
+ 561 651
= 1008 693
+ 693 699
= 1010 746
+ 977 57
= 1012 874
+ 693 561
= 1014 715
+ 746 693
= 1016 778
* 232 746
+ 1018 1
+ 1019 746
= 1020 782
* 746 642
= 1022 782
* 746 657
+ 787 1
= 1024 1025
+ 782 561
+ 894 57
= 1027 1028
+ 1025 693
* 232 1028
+ 1031 57
= 1030 1032
* 232 1025
+ 1034 1
+ 1035 746
* 232 1032
+ 1037 57
= 1036 1038
* 746 715
= 1040 1038
+ 1028 547
= 1042 804
+ 1032 561
+ 807 57
= 1044 1045
+ 1045 57
= 1047 581
+ 1038 693
= 1049 587
* 232 1038
+ 1051 1
+ 1052 746
* 232 587
+ 1054 57
= 1053 1055
* 746 874
= 1057 1055
+ 587 561
= 1059 617
+ 1055 565
= 1061 621
+ 710 547
= 1063 721
* 547 662
= 1065 721
* 547 721
= 1067 778
+ 741 693
= 1069 874
* 232 741
+ 1071 1
+ 1072 741
+ 877 1
= 1073 1074
* 741 642
= 1076 1074
+ 715 547
= 1078 726
+ 874 561
= 1080 797
+ 1074 693
= 1082 804
* 232 1074
+ 1084 1
+ 1085 741
= 1086 808
* 741 662
= 1088 808
* 741 721
= 1090 956
* 741 778
= 1092 960
+ 657 547
= 1094 565
+ 710 651
= 1096 735
* 547 726
= 1098 794
+ 565 561
= 1100 710
+ 735 565
+ 938 57
= 1102 1103
* 232 735
+ 1105 1
+ 1106 735
* 232 1103
+ 1108 57
= 1107 1109
* 735 642
= 1111 1109
+ 1103 561
= 1113 889
+ 1109 565
* 232 889
+ 1116 57
= 1115 1117
* 232 1109
+ 1119 1
+ 1120 735
* 232 1117
+ 1122 57
= 1121 1123
* 735 662
= 1125 1123
+ 889 547
= 1127 797
+ 1117 561
= 1129 804
+ 1123 565
= 1131 1045
* 232 1123
+ 1133 1
+ 1134 735
* 232 1045
+ 1136 57
= 1135 1137
* 735 726
= 1139 1137
* 735 794
* 232 1137
+ 1142 1
= 1141 1143
+ 1045 547
= 1145 584
+ 1137 651
= 1147 617
+ 1143 704
= 1149 621
+ 651 642
= 1151 565
+ 699 657
= 1153 569
* 569 547
= 1155 573
* 569 561
= 1157 577
* 569 565
= 1159 581
* 569 569
= 1161 587
* 569 573
+ 1054 1
= 1163 1164
+ 1164 693
= 1166 621
+ 710 642
= 1168 726
+ 573 547
= 1170 1106
* 547 735
= 1172 1106
* 726 547
= 1174 794
* 726 561
= 1176 895
* 726 565
= 1178 990
+ 895 642
= 1180 804
+ 990 662
= 1182 1045
+ 999 726
= 1184 1137
* 726 735
= 1186 1137
* 726 1106
= 1188 1143
+ 57 547
= 1190 642
+ 547 651
= 1192 662
+ 561 699
= 1194 721
* 547 741
= 1196 1072
+ 1072 57
+ 1071 57
= 1198 1199
* 721 547
= 1201 778
* 721 561
+ 781 1
= 1203 1204
+ 778 642
= 1206 797
+ 1204 662
= 1208 804
* 232 1204
+ 1210 1
+ 1211 721
= 1212 808
* 721 693
= 1214 808
* 721 741
= 1216 956
+ 956 662
= 1218 595
+ 960 721
= 1220 601
* 721 1199
= 1222 601
+ 595 57
= 1224 617
+ 601 642
= 1226 621
+ 57 651
= 1228 657
+ 547 704
= 1230 715
* 547 699
= 1232 752
* 547 752
= 1234 984
* 715 547
= 1236 977
+ 715 642
= 1238 569
+ 977 657
= 1240 573
* 232 977
+ 1242 1
+ 1243 715
= 1244 609
* 715 651
= 1246 609
* 715 699
= 1248 613
* 715 752
= 1250 617
* 715 984
= 1252 630
+ 642 642
= 1254 657
+ 657 657
= 1256 710
+ 984 547
= 1258 948
* 547 757
= 1260 948
+ 948 57
+ 947 57
= 1262 1263
* 710 547
= 1265 939
+ 939 657
= 1267 794
* 232 939
+ 1269 1
+ 1270 710
= 1271 895
* 710 651
= 1273 895
* 710 699
= 1275 990
+ 990 657
= 1277 808
+ 999 710
= 1279 956
* 710 757
= 1281 956
+ 956 657
= 1283 590
+ 960 710
= 1285 598
* 710 1263
= 1287 598
+ 590 547
= 1289 617
+ 598 651
= 1291 621
+ 547 642
= 1293 651
+ 651 657
= 1295 704
+ 870 547
= 1297 772
* 547 768
= 1299 772
+ 772 57
+ 771 57
= 1301 1302
* 704 547
= 1304 763
* 704 651
= 1306 878
* 704 704
= 1308 899
* 704 768
= 1310 814
+ 808 547
= 1312 581
+ 814 651
= 1314 590
+ 827 704
+ 597 57
= 1316 1317
* 704 1302
= 1319 1317
+ 1317 561
= 1321 621
+ 57 561
= 1323 651
+ 547 565
= 1325 699
* 547 977
= 1327 1243
* 699 642
= 1329 794
* 699 657
= 1331 895
* 699 715
= 1333 613
* 699 977
= 1335 617
* 699 1243
= 1337 630
* 547 778
= 1339 1204
+ 1204 57
= 1341 782
* 693 642
= 1343 874
* 693 662
= 1345 804
* 693 721
= 1347 808
* 693 778
= 1349 956
+ 956 561
= 1351 587
+ 960 693
= 1353 1055
* 693 782
= 1355 1055
+ 57 642
= 1357 561
+ 547 657
= 1359 565
* 565 547
= 1361 569
* 565 561
= 1363 573
* 565 565
= 1365 577
* 565 569
= 1367 581
* 565 573
= 1369 587
+ 1164 565
= 1371 630
* 565 609
= 1373 630
+ 561 642
= 1375 662
* 232 1072
+ 1377 1
+ 1378 547
* 232 1199
+ 1380 1
= 1379 1381
* 547 1199
= 1383 1381
* 662 547
= 1385 721
* 662 561
= 1387 778
* 662 693
= 1389 804
* 662 741
= 1391 808
* 662 1199
= 1393 595
* 662 1381
= 1395 601
* 232 948
+ 1397 1
+ 1398 547
* 232 1263
+ 1400 1
= 1399 1401
* 547 1263
= 1403 1401
* 657 547
= 1405 710
* 657 651
= 1407 794
* 657 699
= 1409 895
* 657 757
= 1411 808
* 657 1263
= 1413 590
* 657 1401
= 1415 598
* 547 1243
* 232 1243
+ 1418 1
= 1417 1419
* 651 642
= 1421 726
* 651 657
= 1423 794
* 651 715
= 1425 609
* 651 977
= 1427 613
* 651 1243
= 1429 617
* 651 1419
= 1431 630
* 561 547
= 1433 565
* 561 561
= 1435 569
* 561 565
= 1437 573
* 561 569
= 1439 577
* 561 573
= 1441 581
* 561 609
= 1443 617
* 561 613
= 1445 630
* 547 1401
* 232 1401
+ 1448 1
= 1447 1449
+ 1449 57
+ 1448 57
= 1451 1452
* 642 547
= 1454 657
* 642 651
= 1456 726
* 642 699
= 1458 794
* 642 757
= 1460 804
* 642 1263
= 1462 584
* 642 1401
= 1464 590
+ 598 642
= 1466 606
* 642 1452
= 1468 606
+ 606 547
= 1470 621
= 233 621
imp 1472 89
all 1473
imp 1474 89
= 65 621
imp 1476 89
all 1477
imp 1478 89
= 0 621
imp 243 1480
imp 1479 1481
all 1482
imp 1483 89
imp 1475 1484
imp 1485 89
+ 617 547
* 232 667
+ 1488 1
= 1487 1489
+ 1489 57
+ 1488 57
= 1491 1492
+ 621 651
* 232 1492
+ 1495 1
= 1494 1496
* 547 667
= 1498 1489
* 232 1489
+ 1500 1
+ 1501 547
= 1502 1496
* 547 1492
= 1504 1496
+ 57 613
= 1506 667
+ 547 635
= 1508 1492
+ 1492 57
= 1510 682
+ 939 57
= 1512 1103
+ 670 642
= 1514 1072
+ 674 657
= 1516 1378
+ 678 710
* 232 1378
+ 1519 1
= 1518 1520
+ 682 1103
* 232 1520
+ 1523 57
= 1522 1524
* 735 547
= 1526 1106
* 735 561
* 232 1106
+ 1529 1
= 1528 1530
* 735 565
* 232 1530
+ 1533 1
= 1532 1534
+ 1106 547
= 1536 1072
+ 1530 561
= 1538 1378
+ 1534 565
= 1540 1520
* 232 1534
+ 1542 1
+ 1543 735
= 1544 1524
* 735 735
= 1546 1524
+ 561 561
= 1548 565
+ 565 565
= 1550 569
+ 581 642
= 1552 667
+ 587 662
= 1554 1492
+ 693 657
= 1556 726
+ 1045 561
= 1558 667
+ 1137 565
= 1560 1492
+ 956 704
= 1562 1492
+ 547 561
= 1564 657
+ 561 693
= 1566 715
+ 617 642
= 1568 1492
+ 814 699
= 1570 1492
+ 561 657
= 1572 699
+ 642 657
= 1574 693
+ 778 57
= 1576 889
+ 956 693
= 1578 635
* 693 889
= 1580 635
+ 635 547
= 1582 1492
+ 584 547
= 1584 667
+ 595 561
= 1586 1492
+ 590 651
= 1588 1492
+ 1401 57
+ 1400 57
= 1590 1591
+ 590 642
= 1593 635
* 642 1591
= 1595 635
= 233 1492
imp 1597 89
all 1598
imp 1599 89
= 65 1492
imp 1601 89
all 1602
imp 1603 89
= 0 1492
imp 243 1605
imp 1604 1606
all 1607
imp 1608 89
imp 1600 1609
imp 1610 89
+ 609 547
+ 673 57
= 1612 1613
+ 670 57
= 1615 1106
+ 1613 57
= 1617 1530
+ 667 651
= 1619 1534
+ 1534 57
+ 1533 57
= 1621 1622
+ 1492 704
* 232 1622
+ 1625 1
= 1624 1626
* 547 1106
= 1628 1530
* 547 1530
= 1630 1534
+ 1543 547
= 1632 1626
* 547 1622
= 1634 1626
+ 577 547
= 1636 674
* 547 670
= 1638 674
+ 674 57
= 1640 1613
+ 678 547
* 232 1613
+ 1643 1
= 1642 1644
* 547 1613
= 1646 1644
+ 1644 57
+ 1643 57
= 1648 1649
+ 57 1613
= 1651 1530
+ 547 1649
= 1653 1622
+ 1530 57
+ 1529 57
= 1655 1656
+ 1622 57
* 232 1656
+ 1659 1
= 1658 1660
+ 1106 57
+ 1105 57
= 1662 1663
+ 1663 57
= 1665 1072
+ 1656 642
= 1667 1378
+ 1660 657
= 1669 1520
+ 657 642
= 1671 693
+ 710 657
= 1673 741
+ 939 710
= 1675 1072
* 710 642
= 1677 1072
* 710 657
= 1679 1378
* 710 710
= 1681 1520
+ 642 547
= 1683 651
+ 657 651
= 1685 704
+ 704 651
= 1687 569
+ 763 704
= 1689 670
* 704 642
= 1691 670
* 704 657
= 1693 674
* 704 710
= 1695 678
+ 674 547
= 1697 1530
+ 678 651
= 1699 1622
+ 609 642
= 1701 1530
+ 613 662
= 1703 1622
+ 797 547
= 1705 670
+ 804 561
= 1707 1613
+ 808 693
= 1709 1649
* 693 726
= 1711 1649
+ 1649 547
= 1713 1622
+ 577 561
= 1715 1530
+ 581 565
= 1717 1534
* 565 735
= 1719 1534
+ 804 642
= 1721 674
+ 808 662
+ 677 57
= 1723 1724
* 662 746
= 1726 1724
+ 1724 561
= 1728 1622
+ 794 642
= 1730 670
+ 895 657
= 1732 674
* 657 704
= 1734 674
* 657 763
= 1736 678
+ 613 651
= 1738 1649
* 651 874
= 1740 1649
* 561 735
= 1742 1530
* 561 1106
= 1744 1534
* 547 763
= 1746 870
+ 870 57
+ 869 57
= 1748 1749
* 642 704
= 1751 670
* 642 763
= 1753 674
+ 678 642
= 1755 1649
* 642 1749
= 1757 1649
= 233 1622
imp 1759 89
all 1760
imp 1761 89
= 65 1622
imp 1763 89
all 1764
imp 1765 89
= 0 1622
imp 243 1767
imp 1766 1768
all 1769
imp 1770 89
imp 1762 1771
imp 1772 89
+ 1530 547
* 232 1663
+ 1775 1
= 1774 1776
+ 1776 57
+ 1775 57
= 1778 1779
+ 1622 651
* 232 1779
+ 1782 1
= 1781 1783
* 547 1663
= 1785 1776
* 232 1776
+ 1787 1
+ 1788 547
= 1789 1783
* 547 1779
= 1791 1783
+ 57 1106
= 1793 1663
+ 547 1656
= 1795 1779
+ 1779 57
= 1797 1378
+ 741 547
= 1799 752
+ 1072 561
= 1801 984
+ 1378 693
* 232 984
+ 1804 57
= 1803 1805
* 693 547
= 1807 741
* 693 561
= 1809 1072
* 693 693
= 1811 1805
+ 573 642
= 1813 1663
+ 577 662
= 1815 1779
+ 721 642
= 1817 735
+ 778 662
= 1819 1663
* 662 651
= 1821 1663
* 662 699
= 1823 1776
+ 670 547
= 1825 1663
+ 674 651
= 1827 1779
+ 726 547
= 1829 735
+ 794 651
= 1831 1663
* 651 662
= 1833 1663
* 651 721
= 1835 1776
+ 1530 642
= 1837 1779
+ 674 642
= 1839 1656
* 642 768
= 1841 1656
+ 1656 547
= 1843 1779
= 233 1779
imp 1845 89
all 1846
imp 1847 89
= 65 1779
imp 1849 89
all 1850
imp 1851 89
= 0 1779
imp 243 1853
imp 1852 1854
all 1855
imp 1856 89
imp 1848 1857
imp 1858 89
+ 1779 642
= 1860 1381
+ 57 735
= 1862 741
+ 547 1663
= 1864 1199
+ 1199 57
= 1866 1019
+ 693 547
= 1868 704
+ 746 651
= 1870 939
+ 1019 704
+ 1269 57
= 1872 1873
+ 662 642
= 1875 699
+ 721 662
= 1877 757
* 662 642
= 1879 757
+ 757 642
= 1881 939
+ 948 662
= 1883 1873
* 662 662
= 1885 1873
* 657 642
= 1887 741
* 657 657
= 1889 1072
+ 1663 547
= 1891 1199
+ 573 561
= 1893 1072
* 561 693
= 1895 1072
* 642 642
= 1897 693
* 642 657
= 1899 741
* 642 710
= 1901 1072
= 233 1199
imp 1903 89
all 1904
imp 1905 89
= 65 1199
imp 1907 89
all 1908
imp 1909 89
= 0 1199
imp 243 1911
imp 1910 1912
all 1913
imp 1914 89
imp 1906 1915
imp 1916 89
+ 1072 547
= 1918 1019
* 547 746
= 1920 1019
+ 57 565
= 1922 693
+ 547 735
= 1924 746
+ 699 547
= 1926 710
+ 752 651
= 1928 1103
* 651 547
= 1930 699
* 651 651
= 1932 1103
+ 569 642
= 1934 746
= 233 746
imp 1936 89
all 1937
imp 1938 89
= 65 746
imp 1940 89
all 1941
imp 1942 89
= 0 746
imp 243 1944
imp 1943 1945
all 1946
imp 1947 89
imp 1939 1948
imp 1949 89
+ 746 642
= 1951 763
+ 550 57
= 539 1953
imp 1954 89
all 1955
all 1956
imp 1956 89
imp 1958 89
all 1959
= 233 706
imp 1961 89
all 1962
imp 1963 89
= 65 706
imp 1965 89
all 1966
imp 1967 89
= 0 706
imp 243 1969
imp 1968 1970
all 1971
imp 1972 89
imp 1964 1973
imp 1974 89
+ 704 642
= 1976 721
= 233 664
imp 1978 89
all 1979
imp 1980 89
= 65 664
imp 1982 89
all 1983
imp 1984 89
= 0 664
imp 243 1986
imp 1985 1987
all 1988
imp 1989 89
imp 1981 1990
imp 1991 89
= 233 653
imp 1993 89
all 1994
imp 1995 89
= 65 653
imp 1997 89
all 1998
imp 1999 89
= 0 653
imp 243 2001
imp 2000 2002
all 2003
imp 2004 89
imp 1996 2005
imp 2006 89
= 233 644
imp 2008 89
all 2009
imp 2010 89
= 65 644
imp 2012 89
all 2013
imp 2014 89
= 0 644
imp 243 2016
imp 2015 2017
all 2018
imp 2019 89
imp 2011 2020
imp 2021 89
= 233 232
imp 2023 89
all 2024
imp 2025 89
= 65 232
imp 2027 89
all 2028
imp 2029 89
= 0 232
imp 243 2031
imp 2030 2032
all 2033
imp 2034 89
imp 2026 2035
imp 2036 89
= 10 621
imp 2038 89
all 2039
imp 2040 89
= 10 1492
imp 2042 89
all 2043
imp 2044 89
imp 255 89
imp 191 2046
imp 2047 89
imp 2048 89
imp 250 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2045 2054
+ 621 0
= 2056 1495
imp 2057 89
all 2058
imp 2059 89
= 11 1495
imp 2061 89
all 2062
imp 2063 89
= 174 1492
imp 2065 89
all 2066
imp 2067 89
= 11 527
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 286 2073
imp 2074 89
imp 2075 89
imp 250 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2068 2081
imp 191 2081
imp 2082 2083
imp 2064 2084
imp 250 2085
hyp
spec 292 0 2087
spec 291 1492 2088
spec 2086 621 2089
mp 1486 2090 2087
+ 621 653
= 2092 1495
spec 2058 653 2087
= 2092 0
= 0 1495
= 1495 0
* 547 0
= 1504 2098
= 1492 0
+ 1489 0
= 1491 2101
refl 57
law 2103
refl 1491
law 2105
subst 2102 57 57 2104 2106
= 1492 524
= 1488 0
= 1498 2098
= 667 0
+ 613 0
= 666 2112
refl 666
law 2114
subst 2113 57 57 2104 2115
= 667 524
= 612 0
= 625 2098
= 609 0
+ 577 0
= 608 2121
refl 608
law 2123
subst 2122 57 57 2104 2124
= 609 524
= 576 0
= 575 2098
= 573 0
+ 573 1
spec 3 573 2087
+ 573 0
= 2130 2132
refl 1
law 2134
refl 2130
law 2136
subst 2133 1 1 2135 2137
= 573 2
= 572 0
= 571 2098
= 569 0
+ 569 1
spec 3 569 2087
+ 569 0
= 2143 2145
refl 2143
law 2147
subst 2146 1 1 2135 2148
= 569 2
= 568 0
= 567 2098
= 565 0
+ 565 1
spec 3 565 2087
+ 565 0
= 2154 2156
refl 2154
law 2158
subst 2157 1 1 2135 2159
= 565 2
= 564 0
= 563 2098
= 561 0
+ 561 1
spec 3 561 2087
+ 561 0
= 2165 2167
refl 2165
law 2169
subst 2168 1 1 2135 2170
= 561 2
= 560 0
= 559 2098
= 547 0
+ 547 1
spec 3 547 2087
+ 547 0
= 2176 2178
refl 2176
law 2180
subst 2179 1 1 2135 2181
= 547 2
= 546 0
* 547 57
spec 59 547 2087
= 2185 2098
refl 2185
law 2188
subst 2187 57 57 2104 2189
= 546 58
refl 546
law 2192
subst 2191 232 547 2087 2193
subst 2184 2185 2185 2190 2194
subst 2184 2185 547 2186 2195
refl 547
law 2197
subst 2183 546 547 2196 2198
subst 2175 2176 2176 2182 2199
subst 2175 2176 547 2177 2200
refl 559
law 2202
subst 2174 547 547 2201 2203
* 0 547
= 560 2205
refl 560
law 2207
subst 2206 232 547 2087 2208
subst 2173 559 559 2204 2209
subst 2173 559 561 2087 2210
refl 561
law 2212
subst 2172 560 561 2211 2213
subst 2164 2165 2165 2171 2214
subst 2164 2165 561 2166 2215
refl 563
law 2217
subst 2163 561 561 2216 2218
* 0 561
= 564 2220
refl 564
law 2222
subst 2221 232 547 2087 2223
subst 2162 563 563 2219 2224
subst 2162 563 565 2087 2225
refl 565
law 2227
subst 2161 564 565 2226 2228
subst 2153 2154 2154 2160 2229
subst 2153 2154 565 2155 2230
refl 567
law 2232
subst 2152 565 565 2231 2233
* 0 565
= 568 2235
refl 568
law 2237
subst 2236 232 547 2087 2238
subst 2151 567 567 2234 2239
subst 2151 567 569 2087 2240
refl 569
law 2242
subst 2150 568 569 2241 2243
subst 2142 2143 2143 2149 2244
subst 2142 2143 569 2144 2245
refl 571
law 2247
subst 2141 569 569 2246 2248
* 0 569
= 572 2250
refl 572
law 2252
subst 2251 232 547 2087 2253
subst 2140 571 571 2249 2254
subst 2140 571 573 2087 2255
refl 573
law 2257
subst 2139 572 573 2256 2258
subst 2129 2130 2130 2138 2259
subst 2129 2130 573 2131 2260
refl 575
law 2262
subst 2128 573 573 2261 2263
* 0 573
= 576 2265
refl 576
law 2267
subst 2266 232 547 2087 2268
subst 2127 575 575 2264 2269
subst 2127 575 577 2087 2270
refl 609
law 2272
subst 2126 576 577 2271 2273
subst 2120 608 608 2125 2274
subst 2120 608 609 2087 2275
refl 625
law 2277
subst 2119 609 609 2276 2278
* 0 609
= 612 2280
refl 612
law 2282
subst 2281 232 547 2087 2283
subst 2118 625 625 2279 2284
subst 2118 625 613 2087 2285
refl 667
law 2287
subst 2117 612 613 2286 2288
subst 2111 666 666 2116 2289
subst 2111 666 667 2087 2290
refl 1498
law 2292
subst 2110 667 667 2291 2293
* 0 667
= 1488 2295
refl 1488
law 2297
subst 2296 232 547 2087 2298
subst 2109 1498 1498 2294 2299
subst 2109 1498 1489 2087 2300
refl 1492
law 2302
subst 2108 1488 1489 2301 2303
subst 2100 1491 1491 2107 2304
subst 2100 1491 1492 2087 2305
refl 1504
law 2307
subst 2099 1492 1492 2306 2308
* 0 1492
= 1495 2310
refl 1495
law 2312
subst 2311 232 547 2087 2313
subst 2097 1504 1504 2309 2314
subst 2097 1504 1496 2087 2315
subst 2096 1495 1496 2316 2313
= 2092 2056
refl 2092
law 2319
subst 2318 653 651 2087 2320
+ 0 653
= 2092 2322
= 621 0
+ 630 0
= 632 2325
refl 632
law 2327
subst 2326 57 57 2104 2328
= 621 524
= 620 0
= 629 2098
= 617 0
+ 617 1
spec 3 617 2087
+ 617 0
= 2334 2336
refl 2334
law 2338
subst 2337 1 1 2135 2339
= 617 2
= 616 0
= 627 2098
= 613 0
+ 613 1
spec 3 613 2087
= 2345 2112
refl 2345
law 2348
subst 2347 1 1 2135 2349
= 613 2
refl 613
law 2352
subst 2351 612 613 2286 2353
subst 2344 2345 2345 2350 2354
subst 2344 2345 613 2346 2355
refl 627
law 2357
subst 2343 613 613 2356 2358
* 0 613
= 616 2360
refl 616
law 2362
subst 2361 232 547 2087 2363
subst 2342 627 627 2359 2364
subst 2342 627 617 2087 2365
refl 617
law 2367
subst 2341 616 617 2366 2368
subst 2333 2334 2334 2340 2369
subst 2333 2334 617 2335 2370
refl 629
law 2372
subst 2332 617 617 2371 2373
* 0 617
= 620 2375
refl 620
law 2377
subst 2376 232 547 2087 2378
subst 2331 629 629 2374 2379
subst 2331 629 630 2087 2380
refl 621
law 2382
subst 2330 620 630 2381 2383
subst 2324 632 632 2329 2384
subst 2324 632 621 2087 2385
subst 2323 621 621 2386 2320
subst 2095 2092 1494 2321 2387
subst 2095 1494 1496 2087 2388
subst 2095 1496 1495 2317 2389
mp 2093 2094 2390
intro 2391
mp 2060 2091 2392
= 10 1622
imp 2394 89
all 2395
imp 2396 89
imp 2397 2054
+ 1492 0
= 2399 1625
imp 2400 89
all 2401
imp 2402 89
= 11 1625
imp 2404 89
all 2405
imp 2406 89
= 174 1622
imp 2408 89
all 2409
imp 2410 89
imp 2411 2081
imp 2412 2083
imp 2407 2413
imp 250 2414
spec 291 1622 2088
spec 2415 1492 2416
mp 1611 2417 2087
+ 1492 706
= 2419 1625
spec 2401 706 2087
= 2419 0
= 0 1625
= 1625 0
= 1634 2098
= 1622 0
+ 1534 0
= 1621 2427
refl 1621
law 2429
subst 2428 57 57 2104 2430
= 1622 524
= 1533 0
= 1630 2098
= 1530 0
+ 1530 1
spec 3 1530 2087
+ 1530 0
= 2436 2438
refl 2436
law 2440
subst 2439 1 1 2135 2441
= 1530 2
= 1529 0
= 1628 2098
= 1106 0
+ 1106 1
spec 3 1106 2087
+ 1106 0
= 2447 2449
refl 2447
law 2451
subst 2450 1 1 2135 2452
= 1106 2
= 1105 0
= 1172 2098
= 735 0
= 734 2145
refl 734
law 2459
subst 2458 57 57 2104 2460
= 735 524
refl 735
law 2463
subst 2462 568 569 2241 2464
subst 2457 734 734 2461 2465
subst 2457 734 735 2087 2466
refl 1172
law 2468
subst 2456 735 735 2467 2469
* 0 735
= 1105 2471
refl 1105
law 2473
subst 2472 232 547 2087 2474
subst 2455 1172 1172 2470 2475
subst 2455 1172 1106 2087 2476
refl 1106
law 2478
subst 2454 1105 1106 2477 2479
subst 2446 2447 2447 2453 2480
subst 2446 2447 1106 2448 2481
refl 1628
law 2483
subst 2445 1106 1106 2482 2484
* 0 1106
= 1529 2486
refl 1529
law 2488
subst 2487 232 547 2087 2489
subst 2444 1628 1628 2485 2490
subst 2444 1628 1530 2087 2491
refl 1530
law 2493
subst 2443 1529 1530 2492 2494
subst 2435 2436 2436 2442 2495
subst 2435 2436 1530 2437 2496
refl 1630
law 2498
subst 2434 1530 1530 2497 2499
* 0 1530
= 1533 2501
refl 1533
law 2503
subst 2502 232 547 2087 2504
subst 2433 1630 1630 2500 2505
subst 2433 1630 1534 2087 2506
refl 1622
law 2508
subst 2432 1533 1534 2507 2509
subst 2426 1621 1621 2431 2510
subst 2426 1621 1622 2087 2511
refl 1634
law 2513
subst 2425 1622 1622 2512 2514
* 0 1622
= 1625 2516
refl 1625
law 2518
subst 2517 232 547 2087 2519
subst 2424 1634 1634 2515 2520
subst 2424 1634 1626 2087 2521
subst 2423 1625 1626 2522 2519
= 2419 2399
refl 2419
law 2525
subst 2524 706 704 2087 2526
+ 0 706
= 2419 2528
subst 2529 1492 1492 2306 2526
subst 2422 2419 1624 2527 2530
subst 2422 1624 1626 2087 2531
subst 2422 1626 1625 2523 2532
mp 2420 2421 2533
intro 2534
mp 2403 2418 2535
= 10 1779
imp 2537 89
all 2538
imp 2539 89
imp 2540 2054
+ 1622 0
= 2542 1782
imp 2543 89
all 2544
imp 2545 89
= 11 1782
imp 2547 89
all 2548
imp 2549 89
= 174 1779
imp 2551 89
all 2552
imp 2553 89
imp 2554 2081
imp 2555 2083
imp 2550 2556
imp 250 2557
spec 291 1779 2088
spec 2558 1622 2559
mp 1773 2560 2087
+ 1622 653
= 2562 1782
spec 2544 653 2087
= 2562 0
= 0 1782
= 1782 0
= 1791 2098
= 1779 0
+ 1776 0
= 1778 2570
refl 1778
law 2572
subst 2571 57 57 2104 2573
= 1779 524
= 1775 0
= 1785 2098
= 1663 0
= 1662 2449
refl 1662
law 2580
subst 2579 57 57 2104 2581
= 1663 524
refl 1663
law 2584
subst 2583 1105 1106 2477 2585
subst 2578 1662 1662 2582 2586
subst 2578 1662 1663 2087 2587
refl 1785
law 2589
subst 2577 1663 1663 2588 2590
* 0 1663
= 1775 2592
refl 1775
law 2594
subst 2593 232 547 2087 2595
subst 2576 1785 1785 2591 2596
subst 2576 1785 1776 2087 2597
refl 1779
law 2599
subst 2575 1775 1776 2598 2600
subst 2569 1778 1778 2574 2601
subst 2569 1778 1779 2087 2602
refl 1791
law 2604
subst 2568 1779 1779 2603 2605
* 0 1779
= 1782 2607
refl 1782
law 2609
subst 2608 232 547 2087 2610
subst 2567 1791 1791 2606 2611
subst 2567 1791 1783 2087 2612
subst 2566 1782 1783 2613 2610
= 2562 2542
refl 2562
law 2616
subst 2615 653 651 2087 2617
= 2562 2322
subst 2619 1622 1622 2512 2617
subst 2565 2562 1781 2618 2620
subst 2565 1781 1783 2087 2621
subst 2565 1783 1782 2614 2622
mp 2563 2564 2623
intro 2624
mp 2546 2561 2625
= 10 1199
imp 2627 89
all 2628
imp 2629 89
imp 2630 2054
+ 1779 0
= 2632 1380
imp 2633 89
all 2634
imp 2635 89
= 11 1380
imp 2637 89
all 2638
imp 2639 89
= 174 1199
imp 2641 89
all 2642
imp 2643 89
imp 2644 2081
imp 2645 2083
imp 2640 2646
imp 250 2647
spec 291 1199 2088
spec 2648 1779 2649
mp 1859 2650 2087
+ 1779 644
= 2652 1380
spec 2634 644 2087
= 2652 0
= 0 1380
= 1380 0
= 1383 2098
= 1199 0
+ 1072 0
= 1198 2660
refl 1198
law 2662
subst 2661 57 57 2104 2663
= 1199 524
= 1071 0
= 1196 2098
= 741 0
+ 741 1
spec 3 741 2087
+ 741 0
= 2669 2671
refl 2669
law 2673
subst 2672 1 1 2135 2674
= 741 2
= 740 0
= 970 2098
= 693 0
= 692 2156
refl 692
law 2681
subst 2680 57 57 2104 2682
= 693 524
refl 693
law 2685
subst 2684 564 565 2226 2686
subst 2679 692 692 2683 2687
subst 2679 692 693 2087 2688
refl 970
law 2690
subst 2678 693 693 2689 2691
* 0 693
= 740 2693
refl 740
law 2695
subst 2694 232 547 2087 2696
subst 2677 970 970 2692 2697
subst 2677 970 741 2087 2698
refl 741
law 2700
subst 2676 740 741 2699 2701
subst 2668 2669 2669 2675 2702
subst 2668 2669 741 2670 2703
refl 1196
law 2705
subst 2667 741 741 2704 2706
* 0 741
= 1071 2708
refl 1071
law 2710
subst 2709 232 547 2087 2711
subst 2666 1196 1196 2707 2712
subst 2666 1196 1072 2087 2713
refl 1199
law 2715
subst 2665 1071 1072 2714 2716
subst 2659 1198 1198 2664 2717
subst 2659 1198 1199 2087 2718
refl 1383
law 2720
subst 2658 1199 1199 2719 2721
* 0 1199
= 1380 2723
refl 1380
law 2725
subst 2724 232 547 2087 2726
subst 2657 1383 1383 2722 2727
subst 2657 1383 1381 2087 2728
subst 2656 1380 1381 2729 2726
= 2652 2632
refl 2652
law 2732
subst 2731 644 642 2087 2733
+ 0 644
= 2652 2735
subst 2736 1779 1779 2603 2733
subst 2655 2652 1860 2734 2737
subst 2655 1860 1381 2087 2738
subst 2655 1381 1380 2730 2739
mp 2653 2654 2740
intro 2741
mp 2636 2651 2742
= 10 746
imp 2744 89
all 2745
imp 2746 89
imp 2747 2054
+ 1199 0
= 2749 1018
imp 2750 89
all 2751
imp 2752 89
= 11 1018
imp 2754 89
all 2755
imp 2756 89
= 174 746
imp 2758 89
all 2759
imp 2760 89
imp 2761 2081
imp 2762 2083
imp 2757 2763
imp 250 2764
spec 291 746 2088
spec 2765 1199 2766
mp 1917 2767 2087
= 1866 1018
spec 2751 57 2087
= 1866 0
= 0 1018
= 1018 0
= 1920 2098
= 746 0
= 745 2671
refl 745
law 2777
subst 2776 57 57 2104 2778
= 746 524
refl 746
law 2781
subst 2780 740 741 2699 2782
subst 2775 745 745 2779 2783
subst 2775 745 746 2087 2784
refl 1920
law 2786
subst 2774 746 746 2785 2787
* 0 746
= 1018 2789
refl 1018
law 2791
subst 2790 232 547 2087 2792
subst 2773 1920 1920 2788 2793
subst 2773 1920 1019 2087 2794
subst 2772 1018 1019 2795 2792
= 1866 2749
refl 1866
law 2798
subst 2797 57 57 2104 2799
= 1866 524
subst 2801 1199 1199 2719 2799
subst 2771 1866 1866 2800 2802
subst 2771 1866 1019 2087 2803
subst 2771 1019 1018 2796 2804
mp 2769 2770 2805
intro 2806
mp 2753 2768 2807
= 10 706
imp 2809 89
all 2810
imp 2811 89
imp 2812 2054
+ 746 0
* 232 706
= 2814 2815
imp 2816 89
all 2817
imp 2818 89
= 11 2815
imp 2820 89
all 2821
imp 2822 89
= 174 706
imp 2824 89
all 2825
imp 2826 89
imp 2827 2081
imp 2828 2083
imp 2823 2829
imp 250 2830
spec 291 706 2088
spec 2831 746 2832
mp 1950 2833 2087
+ 746 644
= 2835 2815
spec 2817 644 2087
= 2835 0
= 0 2815
= 2815 0
* 547 706
= 2841 2098
refl 2841
law 2843
subst 2842 706 704 2087 2844
* 0 706
= 2815 2846
refl 2815
law 2848
subst 2847 232 547 2087 2849
subst 2840 2841 866 2845 2850
subst 2840 866 763 2087 2851
subst 2839 2815 763 2852 2849
= 2835 2814
refl 2835
law 2855
subst 2854 644 642 2087 2856
= 2835 2735
subst 2858 746 746 2785 2856
subst 2838 2835 1951 2857 2859
subst 2838 1951 763 2087 2860
subst 2838 763 2815 2853 2861
mp 2836 2837 2862
intro 2863
mp 2819 2834 2864
= 10 664
imp 2866 89
all 2867
imp 2868 89
imp 2869 2054
+ 706 0
* 232 664
= 2871 2872
imp 2873 89
all 2874
imp 2875 89
= 11 2872
imp 2877 89
all 2878
imp 2879 89
= 174 664
imp 2881 89
all 2882
imp 2883 89
imp 2884 2081
imp 2885 2083
imp 2880 2886
imp 250 2887
spec 291 664 2088
spec 2888 706 2889
mp 1975 2890 2087
+ 706 644
= 2892 2872
spec 2874 644 2087
= 2892 0
= 0 2872
= 2872 0
* 547 664
= 2898 2098
refl 2898
law 2900
subst 2899 664 662 2087 2901
* 0 664
= 2872 2903
refl 2872
law 2905
subst 2904 232 547 2087 2906
subst 2897 2898 1065 2902 2907
subst 2897 1065 721 2087 2908
subst 2896 2872 721 2909 2906
+ 704 644
+ 704 0
= 2911 2912
refl 2911
law 2914
subst 2913 644 642 2087 2915
= 2892 2735
refl 2892
law 2918
subst 2917 706 704 2087 2919
subst 2895 2911 1976 2916 2920
subst 2895 1976 721 2087 2921
subst 2895 721 2872 2910 2922
mp 2893 2894 2923
intro 2924
mp 2876 2891 2925
= 10 653
imp 2927 89
all 2928
imp 2929 89
imp 2930 2054
+ 664 0
* 232 653
= 2932 2933
imp 2934 89
all 2935
imp 2936 89
= 11 2933
imp 2938 89
all 2939
imp 2940 89
= 174 653
imp 2942 89
all 2943
imp 2944 89
imp 2945 2081
imp 2946 2083
imp 2941 2947
imp 250 2948
spec 291 653 2088
spec 2949 664 2950
mp 1992 2951 2087
+ 664 644
= 2953 2933
spec 2935 644 2087
= 2953 0
= 0 2933
= 2933 0
* 547 653
= 2959 2098
refl 2959
law 2961
subst 2960 653 651 2087 2962
* 0 653
= 2933 2964
refl 2933
law 2966
subst 2965 232 547 2087 2967
subst 2958 2959 862 2963 2968
subst 2958 862 699 2087 2969
subst 2957 2933 699 2970 2967
+ 662 644
+ 662 0
= 2972 2973
refl 2972
law 2975
subst 2974 644 642 2087 2976
= 2953 2735
refl 2953
law 2979
subst 2978 664 662 2087 2980
subst 2956 2972 1875 2977 2981
subst 2956 1875 699 2087 2982
subst 2956 699 2933 2971 2983
mp 2954 2955 2984
intro 2985
mp 2937 2952 2986
= 10 644
imp 2988 89
all 2989
imp 2990 89
imp 2991 2054
+ 653 0
* 232 644
= 2993 2994
imp 2995 89
all 2996
imp 2997 89
= 11 2994
imp 2999 89
all 3000
imp 3001 89
= 174 644
imp 3003 89
all 3004
imp 3005 89
imp 3006 2081
imp 3007 2083
imp 3002 3008
imp 250 3009
spec 291 644 2088
spec 3010 653 3011
mp 2007 3012 2087
+ 653 57
= 3014 2994
spec 2996 57 2087
= 3014 0
= 0 2994
= 2994 0
* 547 644
= 3020 2098
refl 3020
law 3022
subst 3021 644 642 2087 3023
* 0 644
= 2994 3025
refl 2994
law 3027
subst 3026 232 547 2087 3028
subst 3019 3020 933 3024 3029
subst 3019 933 657 2087 3030
subst 3018 2994 657 3031 3028
+ 651 0
= 655 3033
refl 655
law 3035
subst 3034 57 57 2104 3036
= 3014 524
refl 3014
law 3039
subst 3038 653 651 2087 3040
subst 3017 655 655 3037 3041
subst 3017 655 657 2087 3042
subst 3017 657 2994 3032 3043
mp 3015 3016 3044
intro 3045
mp 2998 3013 3046
= 10 232
imp 3048 89
all 3049
imp 3050 89
imp 3051 2054
+ 644 0
* 232 232
= 3053 3054
imp 3055 89
all 3056
imp 3057 89
= 11 3054
imp 3059 89
all 3060
imp 3061 89
= 174 232
imp 3063 89
all 3064
imp 3065 89
imp 3066 2081
imp 3067 2083
imp 3062 3068
imp 250 3069
spec 291 232 2088
spec 3070 644 3071
mp 2022 3072 2087
+ 644 57
= 3074 3054
spec 3056 57 2087
= 3074 0
= 0 3054
= 3054 0
* 547 232
= 3080 2098
refl 3080
law 3082
subst 3081 232 547 2087 3083
* 0 232
= 3054 3085
refl 3054
law 3087
subst 3086 232 547 2087 3088
subst 3079 3080 559 3084 3089
subst 3079 559 561 2087 3090
subst 3078 3054 561 3091 3088
+ 642 0
= 646 3093
refl 646
law 3095
subst 3094 57 57 2104 3096
= 3074 524
refl 3074
law 3099
subst 3098 644 642 2087 3100
subst 3077 646 646 3097 3101
subst 3077 646 561 2087 3102
subst 3077 561 3054 3092 3103
mp 3075 3076 3104
intro 3105
mp 3058 3073 3106
= 233 550
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
imp 3051 3112
imp 3113 89
imp 3114 89
imp 2037 3115
imp 3116 89
spec 2052 232 2087
mp 2037 2087 2087
mp 3051 2087 2087
+ 546 0
= 3121 550
imp 3122 89
all 3123
imp 3124 89
= 233 546
imp 3126 89
all 3127
imp 3128 89
= 3121 8
imp 3130 89
all 3131
imp 3132 89
imp 3133 237
imp 3129 3134
imp 113 237
imp 376 3136
all 3137
spec 130 232 2087
spec 3138 546 3139
spec 3135 539 3140
= 232 546
= 232 0
imp 3143 237
spec 115 232 2087
spec 3144 546 3145
= 0 546
* 545 57
= 3148 0
+ 301 301
= 3150 0
+ 57 301
= 3152 300
spec 62 57 2087
refl 3152
law 3155
subst 3153 301 57 3154 3156
+ 0 301
= 3150 3158
refl 3150
law 3160
subst 3159 301 57 3154 3161
subst 3151 3152 545 3157 3162
* 545 0
+ 61 61
= 3164 3165
+ 57 8
* 3167 0
+ 61 65
= 3168 3169
all 3170
spec 86 57 2087
spec 3171 57 3172
spec 3166 57 3173
subst 3149 3150 545 3163 3174
= 0 545
= 545 0
+ 57 1
s 3178
= 3179 198
add0 57
law 3181
refl 3179
law 3183
subst 3180 3178 57 3182 3184
addS 57 1
law 3186
subst 3177 3179 232 3185 3187
refl 545
law 3189
subst 3176 545 232 3188 3190
subst 2191 232 545 3191 2193
subst 2184 3148 545 3175 3192
subst 3147 546 545 3193 2193
subst 3143 545 546 3194 3191
mp 3142 3146 3195
mp 3129 3141 3196
= 551 550
imp 3198 89
all 3199
imp 3200 89
= 3121 251
imp 3202 89
all 3203
imp 3204 89
= 529 8
imp 3206 89
all 3207
imp 3208 89
imp 3209 3133
imp 3205 3210
= 3121 20
imp 3212 89
all 3213
imp 3214 89
imp 113 3133
imp 3215 3216
all 3217
spec 130 546 2087
spec 3218 539 3219
spec 3211 539 3220
imp 444 3125
imp 2026 3222
= 529 550
imp 3224 89
all 3225
imp 3226 89
imp 113 3227
imp 2026 3228
all 3229
= 233 117
imp 3231 89
all 3232
imp 3233 89
= 529 153
imp 3235 89
all 3236
imp 3237 89
imp 113 3238
imp 3234 3239
all 3240
all 3241
spec 162 232 2087
spec 3242 232 3243
spec 3230 57 3244
spec 3223 0 3245
spec 97 232 2087
mp 2026 3246 3247
mp 444 3248 2087
mp 3125 3221 3249
= 539 539
= 550 0
imp 3252 3209
spec 115 539 2087
spec 3253 539 3254
refl 539
law 3256
mp 3251 3255 3257
mp 3201 3250 3258
mp 3125 3197 3259
mp 3111 3120 3260
intro 3261
mp 3114 3119 3262
intro 3263
mp 3117 3118 3264
intro 3265
intro 3266
mp 3052 3107 3267
mp 2991 3268 2087
intro 3269
mp 2992 3047 3270
mp 2930 3271 2087
intro 3272
mp 2931 2987 3273
mp 2869 3274 2087
intro 3275
mp 2870 2926 3276
mp 2812 3277 2087
intro 3278
mp 2813 2865 3279
mp 2747 3280 2087
intro 3281
mp 2748 2808 3282
mp 2630 3283 2087
intro 3284
mp 2631 2743 3285
mp 2540 3286 2087
intro 3287
mp 2541 2626 3288
mp 2397 3289 2087
intro 3290
mp 2398 2536 3291
mp 2045 3292 2087
intro 3293
mp 2055 2393 3294
mp 2041 3295 2087
intro 3296
intro 3297
gen 3298
intro 3299
= 11 57
imp 3301 89
all 3302
imp 3303 89
imp 2030 89
imp 3304 3305
imp 237 3306
all 3307
= 3053 312
imp 3309 89
all 3310
imp 3311 89
imp 209 3305
imp 237 3313
all 3314
imp 3315 2037
imp 3312 3316
imp 2026 3317
spec 522 232 2087
spec 3318 57 3319
+ 232 1
= 3321 232
spec 2024 1 2087
= 3321 0
refl 232
law 3325
subst 2031 232 545 3191 3326
+ 545 1
add0 545
law 3329
= 3321 2
refl 3321
law 3332
subst 3331 232 545 3191 3333
subst 3324 3328 545 3330 3334
subst 3324 545 232 3327 3335
mp 3322 3323 3336
intro 3337
mp 2026 3320 3338
+ 57 545
+ 57 3340
* 545 545
= 3342 0
+ 545 545
+ 545 0
+ 57 300
= 3345 3346
+ 3167 0
+ 57 11
= 3348 3349
all 3350
spec 26 57 2087
spec 3351 57 3352
spec 3347 545 3353
* 57 545
+ 3355 3355
= 3356 0
+ 545 3355
= 3358 3345
= 3355 0
* 57 300
+ 301 61
= 3361 3362
* 57 11
* 57 8
+ 3365 61
= 3364 3366
all 3367
spec 80 57 2087
spec 3368 57 3369
spec 3363 57 3370
subst 3360 3150 545 3163 3371
refl 3358
law 3373
subst 3359 3355 545 3372 3374
+ 0 3355
= 3356 3376
refl 3356
law 3378
subst 3377 3355 545 3372 3379
subst 3357 3358 3344 3375 3380
spec 3166 545 3173
subst 3343 3356 3344 3381 3382
subst 3343 3344 3341 3354 3383
* 545 232
= 3385 3164
refl 3385
law 3387
subst 3386 232 545 3191 3388
subst 3086 232 545 3191 3088
subst 3079 3385 3342 3389 3390
subst 3079 3342 3341 3384 3391
subst 3078 3054 3341 3392 3088
+ 3340 57
= 3394 0
+ 545 57
+ 57 3396
= 3397 300
spec 3347 57 3353
refl 3397
law 3400
subst 3398 3396 3340 3399 3401
+ 3340 0
+ 57 3345
= 3403 3404
spec 3351 545 3352
spec 3405 57 3406
subst 3395 3397 3341 3402 3407
= 644 0
s 545
= 0 3396
= 3396 0
s 3328
= 3413 198
refl 3413
law 3415
subst 3414 3328 545 3330 3416
addS 545 1
law 3418
subst 3412 3413 3410 3417 3419
refl 3396
law 3421
subst 3411 3396 3410 3420 3422
= 644 198
refl 644
law 3425
subst 3424 232 545 3191 3426
subst 3409 3410 3396 3423 3427
subst 3409 3396 3340 3399 3428
subst 3098 644 3340 3429 3100
subst 3077 3394 3341 3408 3430
subst 3077 3341 3054 3393 3431
mp 3075 3076 3432
intro 3433
mp 3058 3339 3434
= 233 57
imp 3436 89
all 3437
imp 3438 89
spec 186 57 2087
spec 3138 0 3139
spec 3137 57 3441
mp 237 3442 2087
mp 3304 3443 2087
mp 3439 3440 3444
intro 3445
intro 3446
intro 3447
gen 3448
mp 3308 3435 3449
mp 2037 3300 3450
intro 3451
imp 2015 89
imp 3304 3453
imp 237 3454
all 3455
+ 648 0
= 3457 3054
imp 3458 89
all 3459
imp 3460 89
= 3457 312
imp 3462 89
all 3463
imp 3464 89
imp 209 3453
imp 237 3466
all 3467
imp 3468 2022
imp 3465 3469
imp 2011 3470
spec 522 644 2087
spec 3471 57 3472
+ 232 57
= 3474 644
spec 2009 57 2087
= 3474 0
subst 2016 644 3340 3429 3426
= 3474 524
refl 3474
law 3480
subst 3479 232 545 3191 3481
subst 3477 3396 3340 3399 3482
subst 3477 3340 644 3478 3483
mp 3475 3476 3484
intro 3485
mp 2011 3473 3486
+ 648 1
= 3488 3054
spec 3459 1 2087
= 3488 0
+ 3341 1
add0 3341
law 3493
= 3488 2
= 648 0
s 3340
= 0 3394
+ 3340 1
s 3499
= 3500 198
add0 3340
law 3502
refl 3500
law 3504
subst 3501 3499 3340 3503 3505
addS 3340 1
law 3507
subst 3395 3500 3497 3506 3508
refl 3394
law 3510
subst 3498 3394 3497 3509 3511
= 648 198
refl 648
law 3514
subst 3513 644 3340 3429 3515
subst 3496 3497 3394 3512 3516
subst 3496 3394 3341 3408 3517
refl 3488
law 3519
subst 3495 648 3341 3518 3520
subst 3491 3492 3341 3494 3521
subst 3491 3341 3054 3393 3522
mp 3489 3490 3523
intro 3524
mp 3461 3487 3525
mp 3456 3526 3449
mp 2022 3452 3527
intro 3528
= 11 232
imp 3530 89
all 3531
imp 3532 89
imp 2000 89
imp 3533 3534
imp 237 3535
all 3536
+ 659 0
* 644 644
= 3538 3539
imp 3540 89
all 3541
imp 3542 89
= 3538 312
imp 3544 89
all 3545
imp 3546 89
imp 209 3534
imp 237 3548
all 3549
imp 3550 2007
imp 3547 3551
imp 1996 3552
spec 522 653 2087
spec 3553 232 3554
+ 232 644
= 3556 653
spec 1994 644 2087
= 3556 0
+ 57 3341
= 653 0
+ 3341 57
= 3562 0
+ 57 3394
= 3564 300
refl 3564
law 3566
subst 3565 3394 3341 3408 3567
+ 3341 0
+ 57 3403
= 3569 3570
spec 3351 3340 3352
spec 3571 57 3572
subst 3563 3564 3560 3568 3573
s 3341
= 0 3562
s 3492
= 3577 198
refl 3577
law 3579
subst 3578 3492 3341 3494 3580
addS 3341 1
law 3582
subst 3563 3577 3575 3581 3583
refl 3562
law 3585
subst 3576 3562 3575 3584 3586
= 653 198
refl 653
law 3589
subst 3588 648 3341 3518 3590
subst 3561 3575 3562 3587 3591
subst 3561 3562 3560 3574 3592
subst 2001 653 3560 3593 3590
+ 545 3340
spec 3347 3340 3353
+ 545 644
= 3597 3345
refl 3597
law 3599
subst 3598 644 3340 3429 3600
= 3556 2735
refl 3556
law 3603
subst 3602 232 545 3191 3604
subst 3559 3597 3595 3601 3605
subst 3559 3595 3560 3596 3606
subst 3559 3560 653 3594 3607
mp 3557 3558 3608
intro 3609
mp 1996 3555 3610
+ 659 644
= 3612 3539
spec 3541 644 2087
= 3612 0
+ 57 3560
+ 57 3616
+ 57 3617
+ 57 3618
= 0 3539
= 3539 0
* 3340 3340
= 3622 0
+ 3340 3616
= 3624 0
+ 545 3616
+ 57 3626
= 3627 300
spec 3347 3616 3353
refl 3627
law 3630
subst 3628 3626 3618 3629 3631
spec 3405 3616 3406
subst 3625 3627 3619 3632 3633
* 57 3340
* 545 3340
+ 3635 3636
= 3637 0
+ 3340 3636
= 3639 3403
= 3636 0
+ 3340 3340
= 3642 0
+ 57 3595
= 3644 300
refl 3644
law 3646
subst 3645 3595 3560 3596 3647
spec 3405 3340 3406
subst 3643 3644 3616 3648 3649
+ 3635 3635
= 3651 0
+ 3340 3635
= 3653 3403
= 3635 0
+ 301 3355
= 3656 0
+ 57 3355
= 3658 300
refl 3658
law 3660
subst 3659 3355 545 3372 3661
= 3656 3376
refl 3656
law 3664
subst 3663 301 57 3154 3665
subst 3657 3658 3340 3662 3666
spec 3363 545 3370
subst 3655 3656 3340 3667 3668
refl 3653
law 3670
subst 3654 3635 3340 3669 3671
+ 0 3635
= 3651 3673
refl 3651
law 3675
subst 3674 3635 3340 3669 3676
subst 3652 3653 3642 3672 3677
spec 3166 3340 3173
subst 3641 3651 3642 3678 3679
subst 3641 3642 3616 3650 3680
refl 3639
law 3682
subst 3640 3636 3616 3681 3683
+ 0 3636
= 3637 3685
refl 3637
law 3687
subst 3686 3635 3340 3669 3688
subst 3638 3639 3624 3684 3689
* 3340 0
+ 61 3164
= 3691 3692
spec 3171 545 3172
spec 3693 3340 3694
subst 3623 3637 3624 3690 3695
subst 3623 3624 3619 3634 3696
* 3340 644
= 3698 3691
refl 3698
law 3700
subst 3699 644 3340 3429 3701
= 3539 3025
refl 3539
law 3704
subst 3703 644 3340 3429 3705
subst 3621 3698 3622 3702 3706
subst 3621 3622 3619 3697 3707
subst 3620 3539 3619 3708 3705
+ 3616 3340
= 3710 0
+ 3560 3340
+ 57 3712
= 3713 300
= 3712 0
+ 3341 3340
+ 57 3716
= 3717 300
= 3716 0
+ 57 3642
= 3720 300
refl 3720
law 3722
subst 3721 3642 3616 3650 3723
spec 3571 3340 3572
subst 3719 3720 3617 3724 3725
refl 3717
law 3727
subst 3718 3716 3617 3726 3728
+ 3560 0
+ 57 3569
= 3730 3731
spec 3351 3341 3352
spec 3732 3340 3733
subst 3715 3717 3618 3729 3734
refl 3713
law 3736
subst 3714 3712 3618 3735 3737
+ 3616 0
+ 57 3730
= 3739 3740
spec 3351 3560 3352
spec 3741 3340 3742
subst 3711 3713 3619 3738 3743
+ 3616 644
= 3745 3739
refl 3745
law 3747
subst 3746 644 3340 3429 3748
= 3612 2735
= 659 0
+ 3560 57
= 3752 0
+ 57 3562
= 3754 300
refl 3754
law 3756
subst 3755 3562 3560 3574 3757
spec 3732 57 3733
subst 3753 3754 3616 3758 3759
s 3560
= 0 3752
+ 3560 1
s 3763
= 3764 198
add0 3560
law 3766
refl 3764
law 3768
subst 3765 3763 3560 3767 3769
addS 3560 1
law 3771
subst 3753 3764 3761 3770 3772
refl 3752
law 3774
subst 3762 3752 3761 3773 3775
= 659 198
refl 659
law 3778
subst 3777 653 3560 3593 3779
subst 3751 3761 3752 3776 3780
subst 3751 3752 3616 3760 3781
refl 3612
law 3783
subst 3750 659 3616 3782 3784
subst 3615 3745 3710 3749 3785
subst 3615 3710 3619 3744 3786
subst 3615 3619 3539 3709 3787
mp 3613 3614 3788
intro 3789
mp 3543 3611 3790
= 539 653
imp 3792 89
all 3793
imp 3794 89
= 539 8
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
+ 3054 57
= 3801 0
= 3801 524
refl 3801
law 3804
subst 3803 3054 3341 3392 3805
subst 3802 3562 3560 3574 3806
subst 3802 3560 653 3594 3807
spec 1959 232 2087
subst 3800 3801 653 3808 3809
subst 2000 0 232 2087 2087
mp 3795 3810 3811
intro 3812
spec 219 0 2087
spec 218 232 3814
mp 3533 3815 2087
mp 237 3816 2087
mp 2031 3813 3817
intro 3818
intro 3819
intro 3820
gen 3821
mp 3537 3791 3822
mp 2007 3529 3823
intro 3824
imp 1985 89
imp 3533 3826
imp 237 3827
all 3828
+ 690 0
= 3830 3539
imp 3831 89
all 3832
imp 3833 89
= 3830 312
imp 3835 89
all 3836
imp 3837 89
imp 209 3826
imp 237 3839
all 3840
imp 3841 1992
imp 3838 3842
imp 1981 3843
spec 522 664 2087
spec 3844 232 3845
+ 232 653
= 3847 664
spec 1979 653 2087
= 3847 0
= 664 0
+ 3616 57
= 3852 0
+ 57 3752
= 3854 300
refl 3854
law 3856
subst 3855 3752 3616 3760 3857
spec 3741 57 3742
subst 3853 3854 3617 3858 3859
s 3616
= 0 3852
+ 3616 1
s 3863
= 3864 198
add0 3616
law 3866
refl 3864
law 3868
subst 3865 3863 3616 3867 3869
addS 3616 1
law 3871
subst 3853 3864 3861 3870 3872
refl 3852
law 3874
subst 3862 3852 3861 3873 3875
= 664 198
refl 664
law 3878
subst 3877 659 3616 3782 3879
subst 3851 3861 3852 3876 3880
subst 3851 3852 3617 3860 3881
subst 1986 664 3617 3882 3879
+ 545 3560
spec 3347 3560 3353
+ 545 653
= 3886 3345
refl 3886
law 3888
subst 3887 653 3560 3593 3889
= 3847 2322
refl 3847
law 3892
subst 3891 232 545 3191 3893
subst 3850 3886 3884 3890 3894
subst 3850 3884 3617 3885 3895
subst 3850 3617 664 3883 3896
mp 3848 3849 3897
intro 3898
mp 1981 3846 3899
+ 690 57
= 3901 3539
spec 3832 57 2087
= 3901 0
+ 3618 57
= 3905 0
+ 3617 57
+ 57 3907
= 3908 300
= 3907 0
+ 57 3852
= 3911 300
refl 3911
law 3913
subst 3912 3852 3617 3860 3914
+ 3617 0
+ 57 3739
= 3916 3917
spec 3351 3616 3352
spec 3918 57 3919
subst 3910 3911 3618 3915 3920
refl 3908
law 3922
subst 3909 3907 3618 3921 3923
+ 3618 0
+ 57 3916
= 3925 3926
spec 3351 3617 3352
spec 3927 57 3928
subst 3906 3908 3619 3924 3929
= 3901 524
= 690 0
s 3617
= 0 3907
+ 3617 1
s 3935
= 3936 198
add0 3617
law 3938
refl 3936
law 3940
subst 3937 3935 3617 3939 3941
addS 3617 1
law 3943
subst 3910 3936 3933 3942 3944
refl 3907
law 3946
subst 3934 3907 3933 3945 3947
= 690 198
refl 690
law 3950
subst 3949 664 3617 3882 3951
subst 3932 3933 3907 3948 3952
subst 3932 3907 3618 3921 3953
refl 3901
law 3955
subst 3931 690 3618 3954 3956
subst 3904 3905 3619 3930 3957
subst 3904 3619 3539 3709 3958
mp 3902 3903 3959
intro 3960
mp 3834 3900 3961
= 539 664
imp 3963 89
all 3964
imp 3965 89
+ 2994 57
= 3967 0
= 3967 524
* 545 644
= 3970 3164
refl 3970
law 3972
subst 3971 644 3340 3429 3973
subst 3026 232 545 3191 3028
subst 3019 3970 3636 3974 3975
subst 3019 3636 3616 3681 3976
refl 3967
law 3978
subst 3969 2994 3616 3977 3979
subst 3968 3852 3617 3860 3980
subst 3968 3617 664 3883 3981
spec 1959 644 2087
subst 3800 3967 664 3982 3983
subst 1985 0 232 2087 2087
mp 3966 3984 3985
intro 3986
mp 2031 3987 3817
intro 3988
intro 3989
intro 3990
gen 3991
mp 3829 3962 3992
mp 1992 3825 3993
intro 3994
= 1976 0
* 232 655
+ 3997 545
= 3998 0
+ 709 232
= 4000 0
* 232 661
+ 4002 1
= 4003 0
= 0 721
refl 721
law 4006
subst 4005 721 721 4007 4007
+ 720 0
= 721 4009
subst 4010 1 1 2135 4007
= 4003 2
= 4002 539
refl 4002
law 4014
subst 4013 661 662 2087 4015
refl 4003
law 4017
subst 4012 4002 720 4016 4018
subst 4004 721 721 4011 4019
subst 4004 721 721 4008 4020
spec 543 657 2087
subst 4001 4003 721 4021 4022
+ 709 545
+ 709 0
= 4024 4025
refl 4024
law 4027
subst 4026 545 232 3327 4028
+ 0 545
= 3998 4030
= 3997 539
refl 3997
law 4033
subst 4032 655 657 2087 4034
refl 3998
law 4036
subst 4031 3997 709 4035 4037
subst 3999 4024 4000 4029 4038
subst 3999 4000 721 4023 4039
+ 704 3121
+ 3997 300
= 4041 4042
+ 698 8
+ 4044 3121
+ 3997 11
= 4045 4046
all 4047
+ 4044 529
+ 651 20
* 232 4050
+ 4051 11
= 4049 4052
all 4053
all 4054
spec 537 651 2087
spec 4055 57 4056
spec 4048 57 4057
spec 4043 57 4058
subst 3996 3998 721 4040 4059
= 1976 2912
refl 642
law 4062
refl 1976
law 4064
subst 4061 642 642 4063 4065
+ 0 642
= 1976 4067
refl 704
law 4069
subst 4068 704 704 4070 4065
subst 3996 1976 1976 4066 4071
subst 3996 1976 721 4060 4072
mp 1977 3995 4073
intro 4074
= 11 644
imp 4076 89
all 4077
imp 4078 89
imp 1968 89
imp 4079 4080
imp 237 4081
all 4082
+ 712 0
* 648 648
= 4084 4085
imp 4086 89
all 4087
imp 4088 89
= 4084 312
imp 4090 89
all 4091
imp 4092 89
imp 209 4080
imp 237 4094
all 4095
imp 4096 1975
imp 4093 4097
imp 1964 4098
spec 522 706 2087
spec 4099 644 4100
+ 232 695
= 4102 706
spec 1962 695 2087
= 4102 0
+ 57 3619
+ 57 4106
= 706 0
+ 4106 57
= 4109 0
+ 3619 57
+ 57 4111
= 4112 300
= 4111 0
+ 57 3905
= 4115 300
refl 4115
law 4117
subst 4116 3905 3619 3930 4118
+ 3619 0
+ 57 3925
= 4120 4121
spec 3351 3618 3352
spec 4122 57 4123
subst 4114 4115 4106 4119 4124
refl 4112
law 4126
subst 4113 4111 4106 4125 4127
+ 4106 0
+ 57 4120
= 4129 4130
spec 3351 3619 3352
spec 4131 57 4132
subst 4110 4112 4107 4128 4133
s 4106
= 0 4109
+ 4106 1
s 4137
= 4138 198
add0 4106
law 4140
refl 4138
law 4142
subst 4139 4137 4106 4141 4143
addS 4106 1
law 4145
subst 4110 4138 4135 4144 4146
refl 4109
law 4148
subst 4136 4109 4135 4147 4149
= 706 198
= 701 0
s 3619
= 0 4111
+ 3619 1
s 4155
= 4156 198
add0 3619
law 4158
refl 4156
law 4160
subst 4157 4155 3619 4159 4161
addS 3619 1
law 4163
subst 4114 4156 4153 4162 4164
refl 4111
law 4166
subst 4154 4111 4153 4165 4167
= 701 198
= 695 0
s 3618
= 0 3905
+ 3618 1
s 4173
= 4174 198
add0 3618
law 4176
refl 4174
law 4178
subst 4175 4173 3618 4177 4179
addS 3618 1
law 4181
subst 3906 4174 4171 4180 4182
refl 3905
law 4184
subst 4172 3905 4171 4183 4185
= 695 198
refl 695
law 4188
subst 4187 690 3618 3954 4189
subst 4170 4171 3905 4186 4190
subst 4170 3905 3619 3930 4191
refl 701
law 4193
subst 4169 695 3619 4192 4194
subst 4152 4153 4111 4168 4195
subst 4152 4111 4106 4125 4196
refl 706
law 4198
subst 4151 701 4106 4197 4199
subst 4108 4135 4109 4150 4200
subst 4108 4109 4107 4134 4201
subst 1969 706 4107 4202 4199
+ 545 3619
spec 3347 3619 3353
+ 545 695
= 4206 3345
refl 4206
law 4208
subst 4207 695 3619 4192 4209
+ 0 695
= 4102 4211
refl 4102
law 4213
subst 4212 232 545 3191 4214
subst 4105 4206 4204 4210 4215
subst 4105 4204 4107 4205 4216
subst 4105 4107 706 4203 4217
mp 4103 4104 4218
intro 4219
mp 1964 4101 4220
+ 712 648
= 4222 4085
spec 4087 648 2087
= 4222 0
+ 57 4107
+ 57 4226
+ 57 4227
+ 57 4228
+ 57 4229
= 0 4085
= 4085 0
* 3341 3341
= 4233 0
+ 3341 4226
= 4235 0
+ 3340 4226
+ 57 4237
= 4238 300
= 4237 0
+ 545 4226
+ 57 4241
= 4242 300
spec 3347 4226 3353
refl 4242
law 4245
subst 4243 4241 4228 4244 4246
spec 3405 4226 3406
subst 4240 4242 4229 4247 4248
refl 4238
law 4250
subst 4239 4237 4229 4249 4251
spec 3571 4226 3572
subst 4236 4238 4230 4252 4253
* 57 3341
* 3340 3341
+ 4255 4256
= 4257 0
+ 3341 4256
= 4259 3569
= 4256 0
+ 3341 3618
= 4262 0
+ 3340 3618
+ 57 4264
= 4265 300
= 4264 0
+ 545 3618
+ 57 4268
= 4269 300
spec 3347 3618 3353
refl 4269
law 4272
subst 4270 4268 4106 4271 4273
spec 3405 3618 3406
subst 4267 4269 4107 4274 4275
refl 4265
law 4277
subst 4266 4264 4107 4276 4278
spec 3571 3618 3572
subst 4263 4265 4226 4279 4280
* 545 3341
+ 4255 4282
= 4283 0
+ 3341 4282
= 4285 3569
= 4282 0
+ 3341 3341
= 4288 0
+ 3340 3341
+ 57 4290
= 4291 300
= 4290 0
+ 545 3341
+ 57 4294
= 4295 300
spec 3347 3341 3353
refl 4295
law 4298
subst 4296 4294 3616 4297 4299
spec 3405 3341 3406
subst 4293 4295 3617 4300 4301
refl 4291
law 4303
subst 4292 4290 3617 4302 4304
spec 3571 3341 3572
subst 4289 4291 3618 4305 4306
+ 4255 4255
= 4308 0
+ 3341 4255
= 4310 3569
= 4255 0
+ 301 3635
= 4313 0
+ 57 3635
= 4315 300
refl 4315
law 4317
subst 4316 3635 3340 3669 4318
= 4313 3673
refl 4313
law 4321
subst 4320 301 57 3154 4322
subst 4314 4315 3341 4319 4323
spec 3363 3340 3370
subst 4312 4313 3341 4324 4325
refl 4310
law 4327
subst 4311 4255 3341 4326 4328
+ 0 4255
= 4308 4330
refl 4308
law 4332
subst 4331 4255 3341 4326 4333
subst 4309 4310 4288 4329 4334
spec 3166 3341 3173
subst 4287 4308 4288 4335 4336
subst 4287 4288 3618 4307 4337
refl 4285
law 4339
subst 4286 4282 3618 4338 4340
+ 0 4282
= 4283 4342
refl 4283
law 4344
subst 4343 4255 3341 4326 4345
subst 4284 4285 4262 4341 4346
spec 3693 3341 3694
subst 4261 4283 4262 4347 4348
subst 4261 4262 4226 4281 4349
refl 4259
law 4351
subst 4260 4256 4226 4350 4352
+ 0 4256
= 4257 4354
refl 4257
law 4356
subst 4355 4255 3341 4326 4357
subst 4258 4259 4235 4353 4358
* 3341 0
+ 61 3691
= 4360 4361
spec 3171 3340 3172
spec 4362 3341 4363
subst 4234 4257 4235 4359 4364
subst 4234 4235 4230 4254 4365
* 3341 648
= 4367 4360
refl 4367
law 4369
subst 4368 648 3341 3518 4370
* 0 648
= 4085 4372
refl 4085
law 4374
subst 4373 648 3341 3518 4375
subst 4232 4367 4233 4371 4376
subst 4232 4233 4230 4366 4377
subst 4231 4085 4230 4378 4375
+ 4226 3341
= 4380 0
+ 4107 3341
+ 57 4382
= 4383 300
= 4382 0
+ 4106 3341
+ 57 4386
= 4387 300
= 4386 0
+ 3619 3341
+ 57 4390
= 4391 300
= 4390 0
+ 3618 3341
+ 57 4394
= 4395 300
= 4394 0
+ 3617 3341
+ 57 4398
= 4399 300
= 4398 0
+ 3616 3341
+ 57 4402
= 4403 300
= 4402 0
+ 3560 3341
+ 57 4406
= 4407 300
= 4406 0
+ 57 4288
= 4410 300
refl 4410
law 4412
subst 4411 4288 3618 4307 4413
spec 3732 3341 3733
subst 4409 4410 3619 4414 4415
refl 4407
law 4417
subst 4408 4406 3619 4416 4418
spec 3741 3341 3742
subst 4405 4407 4106 4419 4420
refl 4403
law 4422
subst 4404 4402 4106 4421 4423
spec 3918 3341 3919
subst 4401 4403 4107 4424 4425
refl 4399
law 4427
subst 4400 4398 4107 4426 4428
spec 3927 3341 3928
subst 4397 4399 4226 4429 4430
refl 4395
law 4432
subst 4396 4394 4226 4431 4433
spec 4122 3341 4123
subst 4393 4395 4227 4434 4435
refl 4391
law 4437
subst 4392 4390 4227 4436 4438
spec 4131 3341 4132
subst 4389 4391 4228 4439 4440
refl 4387
law 4442
subst 4388 4386 4228 4441 4443
+ 4107 0
+ 57 4129
= 4445 4446
spec 3351 4106 3352
spec 4447 3341 4448
subst 4385 4387 4229 4444 4449
refl 4383
law 4451
subst 4384 4382 4229 4450 4452
+ 4226 0
+ 57 4445
= 4454 4455
spec 3351 4107 3352
spec 4456 3341 4457
subst 4381 4383 4230 4453 4458
+ 4226 648
= 4460 4454
refl 4460
law 4462
subst 4461 648 3341 3518 4463
+ 0 648
= 4222 4465
= 712 0
+ 4107 57
= 4468 0
+ 57 4109
= 4470 300
refl 4470
law 4472
subst 4471 4109 4107 4134 4473
spec 4447 57 4448
subst 4469 4470 4226 4474 4475
s 4107
= 0 4468
+ 4107 1
s 4479
= 4480 198
add0 4107
law 4482
refl 4480
law 4484
subst 4481 4479 4107 4483 4485
addS 4107 1
law 4487
subst 4469 4480 4477 4486 4488
refl 4468
law 4490
subst 4478 4468 4477 4489 4491
= 712 198
refl 712
law 4494
subst 4493 706 4107 4202 4495
subst 4467 4477 4468 4492 4496
subst 4467 4468 4226 4476 4497
refl 4222
law 4499
subst 4466 712 4226 4498 4500
subst 4225 4460 4380 4464 4501
subst 4225 4380 4230 4459 4502
subst 4225 4230 4085 4379 4503
mp 4223 4224 4504
intro 4505
mp 4089 4221 4506
imp 2031 89
= 3053 232
imp 4509 89
all 4510
imp 4511 89
spec 186 232 2087
= 3053 644
imp 4514 89
all 4515
imp 4516 89
= 3053 8
imp 4518 89
all 4519
imp 4520 89
imp 4521 4521
imp 4517 4522
= 3053 20
imp 4524 89
all 4525
imp 4526 89
imp 113 4521
imp 4527 4528
all 4529
spec 130 644 2087
spec 4530 644 4531
spec 4523 232 4532
spec 97 644 2087
mp 4517 4533 4534
= 232 1
imp 4536 89
* 644 0
= 4538 232
imp 4539 89
all 4540
imp 4541 89
= 4538 8
imp 4543 89
all 4544
imp 4545 89
imp 197 4521
imp 4546 4547
spec 454 644 2087
spec 4548 232 4549
+ 3539 232
= 4538 4551
imp 4552 89
all 4553
imp 4554 89
= 4538 3539
imp 4556 89
all 4557
imp 4558 89
+ 3539 8
= 4538 4560
imp 4561 89
all 4562
imp 4563 89
imp 4564 4546
imp 4559 4565
= 4538 20
imp 4567 89
all 4568
imp 4569 89
= 4538 21
imp 4571 89
all 4572
imp 4573 89
imp 4574 4546
imp 4570 4575
all 4576
spec 858 644 2087
spec 4577 3539 4578
spec 4566 232 4579
= 3539 3539
spec 4557 644 2087
mp 4581 4582 3705
intro 4583
mp 4559 4580 4584
= 0 4551
= 4551 0
+ 3619 545
= 4588 0
+ 3618 545
+ 57 4590
= 4591 300
= 4590 0
+ 3617 545
+ 57 4594
= 4595 300
= 4594 0
+ 3616 545
+ 57 4598
= 4599 300
= 4598 0
+ 3560 545
+ 57 4602
= 4603 300
= 4602 0
+ 3341 545
+ 57 4606
= 4607 300
= 4606 0
+ 3340 545
+ 57 4610
= 4611 300
= 4610 0
+ 57 3344
= 4614 300
refl 4614
law 4616
subst 4615 3344 3341 3354 4617
spec 3405 545 3406
subst 4613 4614 3560 4618 4619
refl 4611
law 4621
subst 4612 4610 3560 4620 4622
spec 3571 545 3572
subst 4609 4611 3616 4623 4624
refl 4607
law 4626
subst 4608 4606 3616 4625 4627
spec 3732 545 3733
subst 4605 4607 3617 4628 4629
refl 4603
law 4631
subst 4604 4602 3617 4630 4632
spec 3741 545 3742
subst 4601 4603 3618 4633 4634
refl 4599
law 4636
subst 4600 4598 3618 4635 4637
spec 3918 545 3919
subst 4597 4599 3619 4638 4639
refl 4595
law 4641
subst 4596 4594 3619 4640 4642
spec 3927 545 3928
subst 4593 4595 4106 4643 4644
refl 4591
law 4646
subst 4592 4590 4106 4645 4647
spec 4122 545 4123
subst 4589 4591 4107 4648 4649
+ 3619 232
= 4651 4120
refl 4651
law 4653
subst 4652 232 545 3191 4654
+ 0 232
= 4551 4656
refl 4551
law 4658
subst 4657 3539 3619 3708 4659
subst 4587 4651 4588 4655 4660
subst 4587 4588 4107 4650 4661
subst 4586 4551 4107 4662 4659
subst 4108 4107 4551 4663 4202
subst 1968 0 644 2087 2087
subst 4546 706 4551 4664 4665
mp 4555 4585 4666
mp 4542 4550 4667
nz 57
law 4669
mp 4537 4668 4670
mp 4512 4535 4671
mp 4512 4513 4672
intro 4673
spec 218 644 3814
mp 4079 4675 2087
imp 3143 89
imp 4677 4521
imp 237 4678
spec 215 232 2087
spec 4679 0 4680
mp 237 4681 2087
subst 2031 232 0 2087 3326
mp 2031 2087 4683
intro 4684
mp 4677 4682 4685
mp 4521 4676 4686
mp 2016 4674 4687
mp 89 2087 4688
intro 4689
= 539 706
imp 4691 89
all 4692
imp 4693 89
+ 2933 57
= 4695 0
= 4695 524
* 545 3560
= 4698 0
+ 3560 3560
= 4700 0
+ 3341 3560
+ 57 4702
= 4703 300
= 4702 0
+ 3340 3560
+ 57 4706
= 4707 300
= 4706 0
+ 57 3884
= 4710 300
refl 4710
law 4712
subst 4711 3884 3617 3885 4713
spec 3405 3560 3406
subst 4709 4710 3618 4714 4715
refl 4707
law 4717
subst 4708 4706 3618 4716 4718
spec 3571 3560 3572
subst 4705 4707 3619 4719 4720
refl 4703
law 4722
subst 4704 4702 3619 4721 4723
spec 3732 3560 3733
subst 4701 4703 4106 4724 4725
* 57 3560
+ 4727 4727
= 4728 0
+ 3560 4727
= 4730 3730
= 4727 0
+ 301 4255
= 4733 0
+ 57 4255
= 4735 300
refl 4735
law 4737
subst 4736 4255 3341 4326 4738
= 4733 4330
refl 4733
law 4741
subst 4740 301 57 3154 4742
subst 4734 4735 3560 4739 4743
spec 3363 3341 3370
subst 4732 4733 3560 4744 4745
refl 4730
law 4747
subst 4731 4727 3560 4746 4748
+ 0 4727
= 4728 4750
refl 4728
law 4752
subst 4751 4727 3560 4746 4753
subst 4729 4730 4700 4749 4754
spec 3166 3560 3173
subst 4699 4728 4700 4755 4756
subst 4699 4700 4106 4726 4757
* 545 653
= 4759 3164
refl 4759
law 4761
subst 4760 653 3560 3593 4762
subst 2965 232 545 3191 2967
subst 2958 4759 4698 4763 4764
subst 2958 4698 4106 4758 4765
refl 4695
law 4767
subst 4697 2933 4106 4766 4768
subst 4696 4109 4107 4134 4769
subst 4696 4107 706 4203 4770
spec 1959 653 2087
subst 3800 4695 706 4771 4772
subst 1968 0 232 2087 2087
mp 4694 4773 4774
mp 89 2087 4775
intro 4776
mp 4508 4690 4777
intro 4778
dne 4779
intro 4780
intro 4781
intro 4782
gen 4783
mp 4083 4507 4784
mp 1975 4075 4785
intro 4786
+ 251 57
= 539 4788
imp 4789 89
spec 1956 8 2087
spec 4790 0 4791
mp 1954 4792 2087
mp 89 2087 4793
intro 4794
gen 4795
mp 1956 2087 4796
intro 4797
dne 4798
intro 4799
gen 4800
mp 1960 4787 4801
intro 4802
imp 209 89
s 4788
+ 4805 0
= 4806 4788
imp 4807 89
all 4808
imp 4809 89
spec 186 1953 2087
+ 4788 0
= 4812 4788
imp 4813 89
all 4814
imp 4815 89
+ 527 57
s 4817
+ 4818 0
= 4819 4817
imp 4820 89
all 4821
imp 4822 89
+ 4817 0
= 4824 8
imp 4825 89
all 4826
imp 4827 89
= 4819 8
imp 4829 89
all 4830
imp 4831 89
imp 4828 4832
imp 4823 4833
+ 268 57
s 4835
+ 4836 0
= 4837 20
imp 4838 89
all 4839
imp 4840 89
= 4837 8
imp 4842 89
all 4843
imp 4844 89
imp 113 4845
imp 4841 4846
all 4847
s 1953
spec 130 4849 2087
spec 4848 1953 4850
spec 4834 1953 4851
* 232 173
+ 4853 0
= 4854 4788
imp 4855 89
all 4856
imp 4857 89
= 4806 4853
imp 4859 89
all 4860
imp 4861 89
* 232 256
= 4819 4863
imp 4864 89
all 4865
imp 4866 89
+ 4863 0
= 4868 8
imp 4869 89
all 4870
imp 4871 89
imp 4872 4832
imp 4867 4873
* 232 9
spec 4848 4875 4850
spec 4874 1953 4876
= 4849 4875
= 4805 0
imp 4879 4832
spec 115 4849 2087
spec 4880 4875 4881
+ 8 8
+ 57 4883
+ 57 4884
= 0 4853
= 4853 0
* 545 3167
+ 57 20
* 545 4889
= 4890 0
+ 3167 3167
+ 4889 4889
= 4893 0
+ 8 3167
+ 57 4895
+ 20 4889
+ 57 4897
= 4898 300
+ 20 300
+ 57 28
= 4900 4901
+ 117 11
+ 8 118
= 4903 4904
all 4905
spec 37 8 2087
spec 4906 57 4907
spec 4902 8 4908
refl 4896
law 4910
subst 4899 4895 4884 4909 4911
+ 4889 0
= 4913 4901
spec 3351 8 3352
spec 4914 3167 4915
subst 4894 4896 4885 4912 4916
* 57 3167
+ 4918 4918
* 57 4889
+ 4920 4920
= 4921 0
+ 3167 4918
+ 4889 4920
= 4924 4913
= 4920 0
+ 301 3365
* 57 20
+ 301 4928
= 4929 0
+ 57 3365
+ 57 4928
= 4932 300
spec 62 8 2087
refl 4931
law 4935
subst 4933 3365 8 4934 4936
+ 0 4928
= 4929 4938
refl 4927
law 4940
subst 4939 301 57 3154 4941
subst 4930 4931 3167 4937 4942
spec 3363 8 3370
subst 4926 4927 3167 4943 4944
refl 4923
law 4946
subst 4925 4918 3167 4945 4947
+ 0 4920
= 4921 4949
refl 4919
law 4951
subst 4950 4918 3167 4945 4952
subst 4922 4923 4892 4948 4953
spec 3166 3167 3173
subst 4891 4919 4892 4954 4955
subst 4891 4892 4885 4917 4956
* 545 9
* 545 173
= 4959 3164
= 173 0
+ 8 57
= 28 45
spec 18 8 2087
spec 4963 57 4964
+ 20 57
= 0 4966
= 4966 0
+ 8 1
s 4969
+ 20 1
s 4971
= 4972 198
add0 8
law 4974
refl 4970
law 4976
subst 4973 4969 8 4975 4977
addS 8 1
law 4979
subst 4968 4970 9 4978 4980
refl 4962
law 4982
subst 4967 4962 9 4981 4983
subst 4961 4962 3167 4965 4984
refl 4958
law 4986
subst 4960 9 3167 4985 4987
* 0 173
= 4853 4989
refl 4875
law 4991
subst 4990 232 545 3191 4992
subst 4887 4958 4888 4988 4993
subst 4887 4888 4885 4957 4994
subst 4886 4875 4885 4995 4992
+ 4884 57
+ 20 20
+ 57 4998
+ 4999 57
= 5000 0
+ 4883 57
+ 57 5002
+ 4998 57
+ 57 5004
= 5005 300
= 5004 0
+ 8 4962
+ 20 4966
= 5009 28
refl 5008
law 5011
subst 5010 4962 3167 4965 5012
+ 4998 0
+ 20 28
= 5014 5015
= 164 4903
all 5017
spec 26 8 2087
spec 5018 8 5019
spec 5016 57 5020
subst 5007 5008 4895 5013 5021
subst 5007 4895 4884 4909 5022
refl 5003
law 5024
subst 5006 5002 4884 5023 5025
+ 4999 0
+ 57 5014
= 5027 5028
spec 3351 4883 3352
spec 5029 57 5030
subst 5001 5003 4885 5026 5031
s 4884
= 0 5000
+ 4884 1
s 5035
+ 4999 1
s 5037
= 5038 198
add0 4884
law 5040
refl 5036
law 5042
subst 5039 5035 4884 5041 5043
addS 4884 1
law 5045
subst 5001 5036 5033 5044 5046
refl 4997
law 5048
subst 5034 4997 5033 5047 5049
= 4805 198
= 4788 0
= 4788 524
= 251 0
* 545 8
* 545 20
= 5056 0
+ 3365 3365
+ 4928 4928
= 5059 0
+ 8 3365
+ 20 4928
= 5062 28
refl 5061
law 5064
subst 5063 3365 8 4934 5065
= 5059 4938
refl 5058
law 5068
subst 5067 3365 8 4934 5069
subst 5060 5061 4883 5066 5070
spec 3166 8 3173
subst 5057 5058 4883 5071 5072
* 0 20
= 251 5074
refl 550
law 5076
subst 5075 232 545 3191 5077
subst 5054 5055 4883 5073 5078
refl 1953
law 5080
subst 5053 550 4883 5079 5081
subst 5052 5002 4884 5023 5082
refl 4849
law 5084
subst 5051 1953 4884 5083 5085
subst 4879 5033 4997 5050 5086
subst 4879 4997 4885 5032 5087
subst 4879 4885 4875 4996 5088
mp 4878 4882 5089
mp 4862 4877 5090
= 551 4788
imp 5092 89
all 5093
imp 5094 89
= 4854 550
imp 5096 89
all 5097
imp 5098 89
= 4868 251
imp 5100 89
all 5101
imp 5102 89
imp 3209 4872
imp 5103 5104
* 232 262
+ 5106 0
= 5107 20
imp 5108 89
all 5109
imp 5110 89
= 5107 8
imp 5112 89
all 5113
imp 5114 89
imp 113 5115
imp 5111 5116
all 5117
spec 130 4875 2087
spec 5118 539 5119
spec 5105 1953 5120
= 4868 550
imp 5122 89
all 5123
imp 5124 89
imp 286 5125
imp 2026 5126
spec 3230 9 3244
spec 5127 0 5128
mp 2026 5129 3247
spec 226 0 2087
spec 225 8 5131
mp 4804 5132 2087
mp 191 5130 5133
mp 5099 5121 5134
spec 3253 1953 3254
mp 1954 5136 2087
mp 5095 5135 5137
mp 4858 5091 5138
mp 4810 4852 5139
spec 97 1953 2087
mp 4816 5140 5141
mp 4810 4811 5142
mp 89 2087 5143
intro 5144
s 251
+ 5146 0
= 5147 251
imp 5148 89
all 5149
imp 5150 89
spec 186 550 2087
= 529 251
imp 5153 89
all 5154
imp 5155 89
s 527
+ 5157 0
= 5158 527
imp 5159 89
all 5160
imp 5161 89
+ 527 0
= 5163 8
imp 5164 89
all 5165
imp 5166 89
= 5158 8
imp 5168 89
all 5169
imp 5170 89
imp 5167 5171
imp 5162 5172
s 268
+ 5174 0
= 5175 20
imp 5176 89
all 5177
imp 5178 89
= 5175 8
imp 5180 89
all 5181
imp 5182 89
imp 113 5183
imp 5179 5184
all 5185
s 550
spec 130 5187 2087
spec 5186 550 5188
spec 5173 550 5189
= 551 251
imp 5191 89
all 5192
imp 5193 89
= 5147 550
imp 5195 89
all 5196
imp 5197 89
= 5158 251
imp 5199 89
all 5200
imp 5201 89
imp 3209 5171
imp 5202 5203
spec 5186 539 5188
spec 5204 550 5205
= 5187 539
= 5146 0
imp 5208 5171
spec 115 5187 2087
spec 5209 539 5210
= 0 550
subst 5212 539 1953 2087 3257
= 0 4788
subst 5214 1953 4884 5083 5081
s 4883
= 0 5004
+ 4883 1
s 5218
+ 4998 1
s 5220
= 5221 198
add0 4883
law 5223
refl 5219
law 5225
subst 5222 5218 4883 5224 5226
addS 4883 1
law 5228
subst 5007 5219 5216 5227 5229
refl 5002
law 5231
subst 5217 5002 5216 5230 5232
= 5146 198
refl 5187
law 5235
subst 5234 550 4883 5079 5236
subst 5208 5216 5002 5233 5237
subst 5208 5002 4884 5023 5238
subst 5208 4884 1953 5215 5239
subst 5208 1953 539 5213 5240
mp 5207 5211 5241
mp 5198 5206 5242
spec 3230 0 3244
spec 3229 8 5244
mp 2026 5245 3247
mp 209 5246 2087
mp 5194 5243 5247
mp 5151 5190 5248
spec 97 550 2087
mp 5156 5249 5250
mp 5151 5152 5251
mp 89 2087 5252
intro 5253
mp 4804 5145 5254
intro 5255
dne 5256
intro 5257
gen 5258
gen 5259
mp 1957 4803 5260
intro 5261
= 1951 0
* 232 697
+ 5264 545
= 5265 0
+ 751 232
= 5267 0
* 232 703
+ 5269 1
= 5270 0
= 0 763
refl 763
law 5273
subst 5272 763 763 5274 5274
+ 762 0
= 763 5276
subst 5277 1 1 2135 5274
= 5270 2
= 5269 539
refl 5269
law 5281
subst 5280 703 704 2087 5282
refl 5270
law 5284
subst 5279 5269 762 5283 5285
subst 5271 763 763 5278 5286
subst 5271 763 763 5275 5287
spec 543 699 2087
subst 5268 5270 763 5288 5289
+ 751 545
+ 751 0
= 5291 5292
refl 5291
law 5294
subst 5293 545 232 3327 5295
= 5265 4030
= 5264 539
refl 5264
law 5299
subst 5298 697 699 2087 5300
refl 5265
law 5302
subst 5297 5264 751 5301 5303
subst 5266 5291 5267 5296 5304
subst 5266 5267 763 5290 5305
+ 746 3121
+ 5264 300
= 5307 5308
+ 740 8
+ 5310 3121
+ 5264 11
= 5311 5312
all 5313
+ 5310 529
+ 693 20
* 232 5316
+ 5317 11
= 5315 5318
all 5319
all 5320
spec 537 693 2087
spec 5321 57 5322
spec 5314 57 5323
spec 5309 57 5324
subst 5263 5265 763 5306 5325
= 1951 2814
refl 1951
law 5328
subst 5327 642 642 4063 5329
= 1951 4067
subst 5331 746 746 2782 5329
subst 5263 1951 1951 5330 5332
subst 5263 1951 763 5326 5333
mp 1952 5262 5334
intro 5335
= 11 648
imp 5337 89
all 5338
imp 5339 89
imp 1943 89
imp 5340 5341
imp 237 5342
all 5343
s 746
+ 5345 0
* 653 653
= 5346 5347
imp 5348 89
all 5349
imp 5350 89
= 5346 312
imp 5352 89
all 5353
imp 5354 89
imp 209 5341
imp 237 5356
all 5357
imp 5358 1950
imp 5355 5359
imp 1939 5360
spec 522 746 2087
spec 5361 648 5362
+ 232 735
= 5364 746
spec 1937 735 2087
= 5364 0
subst 1944 746 746 2785 2782
= 1924 2178
refl 1924
law 5370
subst 5369 735 735 2467 5371
+ 0 735
= 5364 5373
refl 5364
law 5375
subst 5374 232 547 2087 5376
subst 5367 1924 1924 5372 5377
subst 5367 1924 746 2087 5378
subst 5367 746 746 5368 5379
mp 5365 5366 5380
intro 5381
mp 1939 5363 5382
+ 5345 653
= 5384 5347
spec 5349 653 2087
= 5384 0
= 0 5347
= 5347 0
* 651 653
* 651 0
= 5390 5391
s 561
= 5393 0
spec 525 561 2087
subst 5394 650 651 2087 5395
subst 3588 648 561 2087 3590
subst 3561 5393 651 5396 5397
refl 5390
law 5399
subst 5392 653 651 5398 5400
= 5347 2964
refl 5347
law 5403
subst 5402 653 651 5398 5404
subst 5389 5390 1932 5401 5405
subst 5389 1932 1103 2087 5406
subst 5388 5347 1103 5407 5404
+ 752 653
+ 752 0
= 5409 5410
refl 5409
law 5412
subst 5411 653 651 2087 5413
= 5384 2322
= 5345 0
spec 525 746 2087
subst 5416 750 752 2087 5417
= 5345 198
refl 5345
law 5420
subst 5419 746 746 2785 5421
subst 5416 5345 752 5418 5422
refl 5384
law 5424
subst 5415 5345 752 5423 5425
subst 5387 5409 1928 5414 5426
subst 5387 1928 1103 2087 5427
subst 5387 1103 5347 5408 5428
mp 5385 5386 5429
intro 5430
mp 5351 5383 5431
imp 4079 89
= 3457 8
imp 5434 89
all 5435
imp 5436 89
= 0 648
= 3457 644
imp 5439 89
all 5440
imp 5441 89
spec 186 644 2087
= 3457 648
imp 5444 89
all 5445
imp 5446 89
imp 5437 5437
imp 5447 5448
= 3457 20
imp 5450 89
all 5451
imp 5452 89
imp 113 5437
imp 5453 5454
all 5455
spec 130 648 2087
spec 5456 648 5457
spec 5449 644 5458
= 3488 648
spec 5445 1 2087
subst 5438 648 561 2087 3515
s 642
= 5463 0
spec 525 642 2087
subst 5464 646 561 2087 5465
subst 3513 644 642 2087 3515
subst 3496 5463 561 5466 5467
subst 3495 648 561 5468 3520
subst 3491 2165 2165 2171 5469
subst 3491 2165 561 2166 5470
subst 3491 561 648 5462 5471
mp 5460 5461 5472
intro 5473
mp 5447 5459 5474
= 644 1
imp 5476 89
* 648 0
= 5478 644
imp 5479 89
all 5480
imp 5481 89
= 5478 8
imp 5483 89
all 5484
imp 5485 89
imp 197 5437
imp 5486 5487
spec 454 648 2087
spec 5488 644 5489
+ 4085 644
= 5478 5491
imp 5492 89
all 5493
imp 5494 89
= 5478 4085
imp 5496 89
all 5497
imp 5498 89
+ 4085 8
= 5478 5500
imp 5501 89
all 5502
imp 5503 89
imp 5504 5486
imp 5499 5505
= 5478 20
imp 5507 89
all 5508
imp 5509 89
= 5478 21
imp 5511 89
all 5512
imp 5513 89
imp 5514 5486
imp 5510 5515
all 5516
spec 858 648 2087
spec 5517 4085 5518
spec 5506 644 5519
= 4085 4085
spec 5497 648 2087
mp 5521 5522 4375
intro 5523
mp 5499 5520 5524
= 0 5491
= 5491 0
+ 569 644
= 5528 2145
refl 5528
law 5530
subst 5529 644 642 2087 5531
= 5491 2735
* 561 648
* 561 0
= 5534 5535
refl 5534
law 5537
subst 5536 648 561 2087 5538
subst 4373 648 561 2087 4375
subst 4232 5534 1435 5539 5540
subst 4232 1435 569 2087 5541
refl 5491
law 5543
subst 5533 4085 569 5542 5544
subst 5527 5528 1934 5532 5545
subst 5527 1934 746 2087 5546
subst 5526 5491 746 5547 5544
subst 2775 746 5491 5548 2785
subst 1943 0 648 2087 2087
subst 5486 746 5491 5549 5550
mp 5495 5525 5551
mp 5482 5490 5552
nz 232
law 5554
mp 5477 5553 5555
mp 5442 5475 5556
mp 5442 5443 5557
intro 5558
spec 218 648 3814
mp 5340 5560 2087
mp 5437 5561 2087
mp 5438 5559 5562
intro 5563
spec 225 644 5131
mp 5433 5565 2087
mp 5437 5564 5566
mp 89 2087 5567
intro 5568
imp 3533 89
= 3053 57
imp 5571 89
all 5572
imp 5573 89
imp 4521 237
imp 2011 5575
spec 3138 644 3139
spec 5576 57 5577
subst 2016 644 642 2087 3426
= 641 2178
refl 641
law 5581
subst 5580 57 57 2104 5582
spec 525 57 2087
subst 3143 545 547 2087 5584
= 232 198
subst 5586 57 57 2104 3326
subst 3143 232 547 5585 5587
subst 3479 232 547 5588 3481
subst 3477 641 641 5583 5589
subst 3477 641 642 2087 5590
subst 3477 642 644 5579 5591
mp 3475 3476 5592
intro 5593
mp 2011 5578 5594
= 57 1
imp 5596 89
= 4538 57
imp 5598 89
all 5599
imp 5600 89
spec 4548 57 4549
* 644 659
+ 5603 57
= 4538 5604
imp 5605 89
all 5606
imp 5607 89
= 4538 5603
imp 5609 89
all 5610
imp 5611 89
+ 5603 8
= 4538 5613
imp 5614 89
all 5615
imp 5616 89
imp 5617 4546
imp 5612 5618
spec 4577 5603 4578
spec 5619 57 5620
= 5603 5603
spec 5610 659 2087
refl 5603
law 5624
mp 5622 5623 5625
intro 5626
mp 5612 5621 5627
= 0 5604
= 5604 0
= 5604 524
= 5603 0
* 642 659
* 642 0
= 5633 5634
refl 5633
law 5636
subst 5635 659 657 2087 5637
* 0 659
= 5603 5639
subst 5640 644 642 2087 5625
subst 5632 5633 1899 5638 5641
subst 5632 1899 741 2087 5642
refl 5604
law 5644
subst 5631 5603 741 5643 5645
subst 5630 745 745 2779 5646
subst 5630 745 746 2087 5647
subst 5629 5604 746 5648 5645
subst 2775 746 5604 5649 2785
subst 1943 0 644 2087 2087
subst 4546 746 5604 5650 5651
mp 5608 5628 5652
mp 5601 5602 5653
nz 1
law 5655
mp 5597 5654 5656
mp 5574 5595 5657
mp 3439 3440 5658
intro 5659
mp 4521 4676 2087
mp 2016 5660 5661
intro 5662
spec 225 232 5131
mp 5570 5664 2087
mp 4521 5663 5665
mp 89 2087 5666
intro 5667
imp 237 237
imp 2026 5669
spec 3138 232 3139
spec 5670 57 5671
subst 2031 232 547 2087 3326
subst 3331 232 547 5588 3333
subst 3324 2176 2176 2182 5674
subst 3324 2176 547 2177 5675
subst 3324 547 232 5673 5676
mp 3322 3323 5677
intro 5678
mp 2026 5672 5679
= 539 57
imp 5681 89
all 5682
imp 5683 89
imp 197 237
imp 3799 5685
spec 454 232 2087
spec 5686 57 5687
* 232 695
+ 5689 57
= 539 5690
imp 5691 89
all 5692
imp 5693 89
= 539 5689
imp 5695 89
all 5696
imp 5697 89
+ 5689 8
= 539 5699
imp 5700 89
all 5701
imp 5702 89
imp 5703 3799
imp 5698 5704
= 539 20
imp 5706 89
all 5707
imp 5708 89
= 539 21
imp 5710 89
all 5711
imp 5712 89
imp 5713 3799
imp 5709 5714
all 5715
spec 858 232 2087
spec 5716 5689 5717
spec 5705 57 5718
= 5689 5689
spec 5696 695 2087
refl 5689
law 5722
mp 5720 5721 5723
intro 5724
mp 5698 5719 5725
= 0 5690
= 5690 0
= 5690 524
= 5689 0
* 547 695
= 5731 2098
refl 5731
law 5733
subst 5732 695 693 2087 5734
* 0 695
= 5689 5736
subst 5737 232 547 2087 5723
subst 5730 5731 970 5735 5738
subst 5730 970 741 2087 5739
refl 5690
law 5741
subst 5729 5689 741 5740 5742
subst 5728 745 745 2779 5743
subst 5728 745 746 2087 5744
subst 5727 5690 746 5745 5742
subst 2775 746 5690 5746 2785
subst 1943 0 232 2087 2087
subst 3799 746 5690 5747 5748
mp 5694 5726 5749
mp 5684 5688 5750
mp 5597 5751 5656
mp 3439 5680 5752
mp 3439 3440 5753
intro 5754
mp 2031 5755 3817
mp 89 2087 5756
intro 5757
mp 5570 5668 5758
intro 5759
dne 5760
mp 89 2087 5761
intro 5762
mp 5433 5569 5763
intro 5764
dne 5765
intro 5766
intro 5767
intro 5768
gen 5769
mp 5344 5432 5770
mp 1950 5336 5771
intro 5772
= 1934 0
* 232 692
+ 1 57
+ 5775 5776
= 5777 0
subst 1944 746 746 2782 2782
+ 740 5776
+ 740 0
= 5780 5781
spec 6 57 2087
refl 5780
law 5784
subst 5782 5776 57 5783 5785
+ 0 5776
= 5777 5787
= 5775 539
refl 5775
law 5790
subst 5789 692 693 2087 5791
refl 5777
law 5793
subst 5788 5775 740 5792 5794
subst 5778 5780 746 5786 5795
subst 5778 746 746 5779 5796
+ 569 3121
+ 5775 5
= 5798 5799
+ 568 8
+ 5801 3121
+ 5775 11
= 5802 5803
all 5804
+ 5801 529
+ 565 20
* 232 5807
+ 5808 11
= 5806 5809
all 5810
all 5811
spec 537 565 2087
spec 5812 57 5813
spec 5805 1 5814
spec 5800 57 5815
subst 5774 5777 746 5797 5816
= 1934 2145
refl 1934
law 5819
subst 5818 642 642 4063 5820
= 1934 4067
subst 5822 569 569 2243 5820
subst 5774 1934 1934 5821 5823
subst 5774 1934 746 5817 5824
mp 1935 5773 5825
intro 5826
= 1932 0
* 232 1930
* 651 57
+ 5829 5830
= 5831 0
+ 751 651
= 5833 0
= 1928 5410
refl 651
law 5836
refl 1928
law 5838
subst 5835 651 651 5837 5839
+ 0 651
= 5833 5841
= 0 752
spec 3 751 2087
refl 752
law 5845
subst 5843 752 751 5844 5846
refl 5833
law 5848
subst 5842 751 752 5847 5849
subst 5834 1928 1928 5840 5850
subst 5834 1928 1103 2087 5851
+ 751 5830
= 5853 5292
spec 59 651 2087
refl 5853
law 5856
subst 5854 5830 651 5855 5857
+ 0 5830
= 5831 5859
= 5829 539
refl 5829
law 5862
subst 5861 1930 699 2087 5863
refl 5831
law 5865
subst 5860 5829 751 5864 5866
subst 5832 5853 5833 5858 5867
subst 5832 5833 1103 5852 5868
+ 560 0
* 651 5870
+ 5829 5391
= 5871 5872
* 651 551
* 651 8
* 232 5875
+ 5876 5391
= 5874 5877
all 5878
spec 557 651 2087
spec 5879 547 5880
spec 5873 57 5881
subst 5828 5831 1103 5869 5882
= 1932 5391
refl 1932
law 5885
subst 5884 651 651 5837 5886
subst 5828 1932 1103 5883 5887
mp 1933 5827 5888
intro 5889
= 1930 0
* 232 5830
* 651 1
+ 5892 5893
= 5894 0
= 699 0
+ 699 1
spec 3 699 2087
+ 699 0
= 5897 5899
refl 5897
law 5901
subst 5900 1 1 2135 5902
= 699 2
= 0 699
spec 3 698 2087
refl 699
law 5907
subst 5905 699 698 5906 5908
subst 5904 698 699 5909 5908
subst 5896 5897 5897 5903 5910
subst 5896 5897 699 5898 5911
+ 698 5893
+ 698 0
= 5913 5914
spec 52 651 2087
refl 5913
law 5917
subst 5915 5893 1 5916 5918
+ 0 5893
= 5894 5920
= 5892 539
refl 5892
law 5923
subst 5922 5830 651 5855 5924
refl 5894
law 5926
subst 5921 5892 698 5925 5927
subst 5895 5913 699 5919 5928
subst 5895 699 699 5912 5929
* 651 3121
+ 5892 5391
= 5931 5932
spec 5879 57 5880
spec 5933 1 5934
subst 5891 5894 699 5930 5935
= 1930 5391
refl 1930
law 5938
subst 5937 547 547 2198 5939
subst 5891 1930 699 5936 5940
mp 1931 5890 5941
intro 5942
= 1928 0
* 232 1926
+ 5945 5776
= 5946 0
= 0 1103
refl 1103
law 5949
subst 5948 1103 1103 5950 5950
+ 938 5776
+ 938 0
= 5952 5953
refl 5952
law 5955
subst 5954 5776 57 5783 5956
= 5946 5787
= 5945 539
refl 5945
law 5960
subst 5959 1926 710 2087 5961
refl 5946
law 5963
subst 5958 5945 938 5962 5964
subst 5947 5952 1103 5957 5965
subst 5947 1103 1103 5951 5966
+ 752 5870
+ 5945 5
= 5968 5969
+ 751 8
+ 5971 5870
+ 5945 11
= 5972 5973
all 5974
+ 5971 529
+ 699 20
* 232 5977
+ 5978 11
= 5976 5979
all 5980
all 5981
spec 537 699 2087
spec 5982 547 5983
spec 5975 1 5984
spec 5970 57 5985
subst 5944 5946 1103 5967 5986
= 1928 5841
subst 5988 752 752 5846 5839
subst 5944 1928 1928 5840 5989
subst 5944 1928 1103 5987 5990
mp 1929 5943 5991
intro 5992
= 1926 0
+ 1 1
+ 3997 5995
= 5996 0
= 0 710
refl 710
law 5999
subst 5998 710 710 6000 6000
+ 709 5995
= 6002 4025
add0 1
law 6004
refl 6002
law 6006
subst 6003 5995 1 6005 6007
+ 0 5995
= 5996 6009
refl 5996
law 6011
subst 6010 3997 709 4035 6012
subst 5997 6002 710 6008 6013
subst 5997 710 710 6001 6014
+ 699 3121
+ 3997 5
= 6016 6017
spec 4048 1 4057
spec 6018 1 6019
subst 5994 5996 710 6015 6020
= 1926 5899
refl 1926
law 6023
subst 6022 547 547 2198 6024
+ 0 547
= 1926 6026
subst 6027 699 699 5908 6024
subst 5994 1926 1926 6025 6028
subst 5994 1926 710 6021 6029
mp 1927 5993 6030
intro 6031
= 1924 0
* 232 1922
+ 6034 5776
= 6035 0
= 6035 5787
= 6034 539
refl 6034
law 6039
subst 6038 1922 693 2087 6040
refl 6035
law 6042
subst 6037 6034 740 6041 6043
subst 6036 5780 746 5786 6044
subst 6036 746 746 5779 6045
+ 568 0
+ 547 6047
+ 6034 5
= 6048 6049
+ 546 8
+ 6051 6047
+ 6034 11
= 6052 6053
all 6054
+ 6051 529
* 232 4889
+ 6057 11
= 6056 6058
all 6059
all 6060
spec 537 57 2087
spec 6061 565 6062
spec 6055 1 6063
spec 6050 57 6064
subst 6033 6035 746 6046 6065
subst 5369 735 735 2464 5371
= 1924 5373
subst 6068 547 547 2198 5371
subst 6033 1924 1924 6067 6069
subst 6033 1924 746 6066 6070
mp 1925 6032 6071
intro 6072
= 1922 0
* 232 1
+ 6075 57
+ 6076 565
= 6077 0
+ 1 561
* 232 6079
+ 6080 3178
= 6081 0
= 0 693
subst 6083 693 693 2686 2686
+ 564 3178
+ 564 0
= 6085 6086
refl 6085
law 6088
subst 6087 3178 57 3182 6089
+ 0 3178
= 6081 6091
= 6080 539
spec 6 561 2087
refl 6080
law 6095
subst 6093 6079 561 6094 6096
refl 6081
law 6098
subst 6092 6080 564 6097 6099
subst 6082 6085 693 6090 6100
subst 6082 693 693 6084 6101
+ 6076 6086
+ 6080 300
= 6103 6104
+ 6075 8
+ 6106 6086
+ 6080 11
= 6107 6108
all 6109
+ 6106 529
+ 1 20
* 232 6112
+ 6113 11
= 6111 6114
all 6115
all 6116
spec 537 1 2087
spec 6117 561 6118
spec 6110 57 6119
spec 6105 1 6120
subst 6078 6081 693 6102 6121
+ 6076 0
= 6077 6123
refl 6077
law 6125
subst 6124 565 565 2228 6126
+ 0 565
= 1922 6128
= 0 6076
= 6076 0
= 6076 524
= 6075 0
* 545 1
mul0 545
law 6135
= 6075 51
refl 6075
law 6138
subst 6137 232 545 3191 6139
subst 6133 6134 1 6136 6140
refl 6076
law 6142
subst 6132 6075 1 6141 6143
subst 6131 5776 57 5783 6144
subst 6130 6076 57 6145 6143
refl 1922
law 6147
subst 6129 57 6076 6146 6148
subst 6074 6077 6077 6127 6149
subst 6074 6077 693 6122 6150
mp 1923 6073 6151
intro 6152
= 1920 0
* 232 970
+ 6155 2185
= 6156 0
+ 1071 547
= 6158 0
= 1918 2660
refl 1918
law 6161
subst 6160 547 547 2198 6162
= 6158 6026
= 0 1072
spec 3 1071 2087
refl 1072
law 6167
subst 6165 1072 1071 6166 6168
refl 6158
law 6170
subst 6164 1071 1072 6169 6171
subst 6159 1918 1918 6163 6172
subst 6159 1918 1019 2087 6173
+ 1071 2185
+ 1071 0
= 6175 6176
refl 6175
law 6178
subst 6177 2185 547 2186 6179
+ 0 2185
= 6156 6181
= 6155 539
refl 6155
law 6184
subst 6183 970 741 2087 6185
refl 6156
law 6187
subst 6182 6155 1071 6186 6188
subst 6157 6175 6158 6180 6189
subst 6157 6158 1019 6174 6190
* 547 5781
+ 6155 2098
= 6192 6193
* 547 551
* 547 8
* 232 6196
+ 6197 2098
= 6195 6198
all 6199
spec 557 547 2087
spec 6200 693 6201
spec 6194 57 6202
subst 6154 6156 1019 6191 6203
subst 2774 746 746 2782 2787
subst 6154 1920 1019 6204 6205
mp 1921 6153 6206
intro 6207
= 1918 0
* 232 745
+ 6210 5995
= 6211 0
= 0 1019
refl 1019
law 6214
subst 6213 1019 1019 6215 6215
+ 1018 5995
+ 1018 0
= 6217 6218
refl 6217
law 6220
subst 6219 5995 1 6005 6221
= 6211 6009
= 6210 539
refl 6210
law 6225
subst 6224 745 746 2087 6226
refl 6211
law 6228
subst 6223 6210 1018 6227 6229
subst 6212 6217 1019 6222 6230
subst 6212 1019 1019 6216 6231
+ 1072 3121
+ 6210 5
= 6233 6234
+ 1071 8
+ 6236 3121
+ 6210 11
= 6237 6238
all 6239
+ 6236 529
+ 741 20
* 232 6242
+ 6243 11
= 6241 6244
all 6245
all 6246
spec 537 741 2087
spec 6247 57 6248
spec 6240 1 6249
spec 6235 1 6250
subst 6209 6211 1019 6232 6251
= 1918 6026
subst 6253 1072 1072 6168 6162
subst 6209 1918 1918 6163 6254
subst 6209 1918 1019 6252 6255
mp 1919 6208 6256
intro 6257
= 11 659
imp 6259 89
all 6260
imp 6261 89
imp 1910 89
imp 6262 6263
imp 237 6264
all 6265
s 1199
+ 6267 0
* 664 664
= 6268 6269
imp 6270 89
all 6271
imp 6272 89
= 6268 312
imp 6274 89
all 6275
imp 6276 89
imp 209 6263
imp 237 6278
all 6279
imp 6280 1917
imp 6277 6281
imp 1906 6282
spec 522 1199 2087
spec 6283 659 6284
+ 232 1663
= 6286 1199
spec 1904 1663 2087
= 6286 0
subst 1911 1199 1199 2719 2716
= 1864 2178
refl 1864
law 6292
subst 6291 1663 1663 2588 6293
+ 0 1663
= 6286 6295
refl 6286
law 6297
subst 6296 232 547 2087 6298
subst 6289 1864 1864 6294 6299
subst 6289 1864 1199 2087 6300
subst 6289 1199 1199 6290 6301
mp 6287 6288 6302
intro 6303
mp 1906 6285 6304
+ 6267 706
= 6306 6269
spec 6271 706 2087
= 6306 0
= 0 6269
= 6269 0
* 662 664
* 662 0
= 6312 6313
s 657
= 6315 0
spec 525 657 2087
subst 6316 661 662 2087 6317
subst 3877 659 657 2087 3879
subst 3851 6315 662 6318 6319
refl 6312
law 6321
subst 6314 664 662 6320 6322
= 6269 2903
refl 6269
law 6325
subst 6324 664 662 6320 6326
subst 6311 6312 1885 6323 6327
subst 6311 1885 1873 2087 6328
subst 6310 6269 1873 6329 6326
+ 1019 706
+ 1019 0
= 6331 6332
refl 6331
law 6334
subst 6333 706 704 2087 6335
= 6306 2528
= 6267 0
spec 525 1199 2087
subst 6338 1866 1019 2087 6339
= 6267 198
refl 6267
law 6342
subst 6341 1199 1199 2719 6343
subst 6338 6267 1019 6340 6344
refl 6306
law 6346
subst 6337 6267 1019 6345 6347
subst 6309 6331 1872 6336 6348
subst 6309 1872 1873 2087 6349
subst 6309 1873 6269 6330 6350
mp 6307 6308 6351
intro 6352
mp 6273 6305 6353
imp 5340 89
= 2993 8
imp 6356 89
all 6357
imp 6358 89
= 11 653
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
= 3538 8
imp 6365 89
all 6366
imp 6367 89
= 0 659
= 3538 57
imp 6370 89
all 6371
imp 6372 89
= 233 659
imp 6374 89
all 6375
imp 6376 89
imp 6368 237
imp 6377 6378
spec 3138 659 3139
spec 6379 57 6380
+ 232 648
= 6382 659
spec 6375 648 2087
= 6382 0
subst 6369 659 657 2087 3779
+ 547 648
= 6387 2178
refl 6387
law 6389
subst 6388 648 561 2087 6390
= 6382 4465
refl 6382
law 6393
subst 6392 232 547 5588 6394
subst 6385 6387 1564 6391 6395
subst 6385 1564 657 2087 6396
subst 6385 657 659 6386 6397
mp 6383 6384 6398
intro 6399
mp 6377 6381 6400
* 659 0
= 6402 57
imp 6403 89
all 6404
imp 6405 89
= 6402 8
imp 6407 89
all 6408
imp 6409 89
imp 197 6368
imp 6410 6411
spec 454 659 2087
spec 6412 57 6413
* 659 659
+ 6415 57
= 6402 6416
imp 6417 89
all 6418
imp 6419 89
= 6402 6415
imp 6421 89
all 6422
imp 6423 89
+ 6415 8
= 6402 6425
imp 6426 89
all 6427
imp 6428 89
imp 6429 6410
imp 6424 6430
= 6402 20
imp 6432 89
all 6433
imp 6434 89
= 6402 21
imp 6436 89
all 6437
imp 6438 89
imp 6439 6410
imp 6435 6440
all 6441
spec 858 659 2087
spec 6442 6415 6443
spec 6431 57 6444
= 6415 6415
spec 6422 659 2087
refl 6415
law 6448
mp 6446 6447 6449
intro 6450
mp 6424 6445 6451
= 0 6416
= 6416 0
= 6416 524
= 6415 0
* 657 659
* 657 0
= 6457 6458
refl 6457
law 6460
subst 6459 659 657 2087 6461
= 6415 5639
subst 6463 659 657 2087 6449
subst 6456 6457 1889 6462 6464
subst 6456 1889 1072 2087 6465
refl 6416
law 6467
subst 6455 6415 1072 6466 6468
subst 6454 1198 1198 2664 6469
subst 6454 1198 1199 2087 6470
subst 6453 6416 1199 6471 6468
subst 2659 1199 6416 6472 2719
subst 1910 0 659 2087 2087
subst 6410 1199 6416 6473 6474
mp 6420 6452 6475
mp 6406 6414 6476
mp 5597 6477 5656
mp 6373 6401 6478
mp 3439 3440 6479
intro 6480
spec 218 659 3814
mp 6262 6482 2087
mp 6368 6483 2087
mp 6369 6481 6484
intro 6485
spec 225 653 5131
mp 6364 6487 2087
mp 6368 6486 6488
mp 89 2087 6489
intro 6490
= 2993 232
imp 6492 89
all 6493
imp 6494 89
= 3053 653
imp 6496 89
all 6497
imp 6498 89
imp 6359 4521
imp 6499 6500
spec 4530 653 4531
spec 6501 232 6502
+ 644 232
= 6504 653
spec 6497 232 2087
= 6504 0
subst 2001 653 651 2087 3590
+ 642 232
= 6509 3093
refl 6509
law 6511
subst 6510 232 547 2087 6512
= 6504 4656
s 547
= 6515 0
spec 525 547 2087
subst 6516 641 642 2087 6517
subst 3424 232 547 2087 3426
subst 3409 6515 642 6518 6519
refl 6504
law 6521
subst 6514 644 642 6520 6522
subst 6507 6509 1683 6513 6523
subst 6507 1683 651 2087 6524
subst 6507 651 653 6508 6525
mp 6505 6506 6526
intro 6527
mp 6499 6503 6528
* 653 0
= 6530 232
imp 6531 89
all 6532
imp 6533 89
= 6530 8
imp 6535 89
all 6536
imp 6537 89
imp 197 6359
imp 6538 6539
spec 454 653 2087
spec 6540 232 6541
* 653 664
+ 6543 232
= 6530 6544
imp 6545 89
all 6546
imp 6547 89
= 6530 6543
imp 6549 89
all 6550
imp 6551 89
+ 6543 8
= 6530 6553
imp 6554 89
all 6555
imp 6556 89
imp 6557 6538
imp 6552 6558
= 6530 20
imp 6560 89
all 6561
imp 6562 89
= 6530 21
imp 6564 89
all 6565
imp 6566 89
imp 6567 6538
imp 6563 6568
all 6569
spec 858 653 2087
spec 6570 6543 6571
spec 6559 232 6572
= 6543 6543
spec 6550 664 2087
refl 6543
law 6576
mp 6574 6575 6577
intro 6578
mp 6552 6573 6579
= 0 6544
= 6544 0
+ 1663 232
+ 1663 0
= 6583 6584
refl 6583
law 6586
subst 6585 232 547 2087 6587
= 6544 4656
= 6543 0
* 651 664
= 6591 5391
refl 6591
law 6593
subst 6592 664 662 2087 6594
= 6543 2903
subst 6596 653 651 2087 6577
subst 6590 6591 1833 6595 6597
subst 6590 1833 1663 2087 6598
refl 6544
law 6600
subst 6589 6543 1663 6599 6601
subst 6582 6583 1891 6588 6602
subst 6582 1891 1199 2087 6603
subst 6581 6544 1199 6604 6601
subst 2659 1199 6544 6605 2719
subst 1910 0 653 2087 2087
subst 6538 1199 6544 6606 6607
mp 6548 6580 6608
mp 6534 6542 6609
mp 4537 6610 4670
mp 6495 6529 6611
mp 4512 4513 6612
intro 6613
spec 218 653 3814
mp 6363 6615 2087
mp 6359 6616 2087
mp 2001 6614 6617
mp 89 2087 6618
intro 6619
mp 6364 6491 6620
intro 6621
dne 6622
intro 6623
spec 225 648 5131
mp 6355 6625 2087
mp 6359 6624 6626
mp 89 2087 6627
intro 6628
= 3457 57
imp 6630 89
all 6631
imp 6632 89
= 233 648
imp 6634 89
all 6635
imp 6636 89
imp 5437 237
imp 6637 6638
spec 3138 648 3139
spec 6639 57 6640
+ 232 232
= 6642 648
spec 6635 232 2087
= 6642 0
+ 547 232
= 6646 2178
refl 6646
law 6648
subst 6647 232 547 2087 6649
= 6642 4656
refl 6642
law 6652
subst 6651 232 547 5588 6653
subst 6645 6646 1006 6650 6654
subst 6645 1006 561 2087 6655
subst 6645 561 648 5462 6656
mp 6643 6644 6657
intro 6658
mp 6637 6641 6659
= 5478 57
imp 6661 89
all 6662
imp 6663 89
spec 5488 57 5489
* 648 695
+ 6666 57
= 5478 6667
imp 6668 89
all 6669
imp 6670 89
= 5478 6666
imp 6672 89
all 6673
imp 6674 89
+ 6666 8
= 5478 6676
imp 6677 89
all 6678
imp 6679 89
imp 6680 5486
imp 6675 6681
spec 5517 6666 5518
spec 6682 57 6683
= 6666 6666
spec 6673 695 2087
refl 6666
law 6687
mp 6685 6686 6688
intro 6689
mp 6675 6684 6690
= 0 6667
= 6667 0
= 6667 524
= 6666 0
* 561 695
= 6696 5535
refl 6696
law 6698
subst 6697 695 693 2087 6699
= 6666 5736
subst 6701 648 561 2087 6688
subst 6695 6696 1895 6700 6702
subst 6695 1895 1072 2087 6703
refl 6667
law 6705
subst 6694 6666 1072 6704 6706
subst 6693 1198 1198 2664 6707
subst 6693 1198 1199 2087 6708
subst 6692 6667 1199 6709 6706
subst 2659 1199 6667 6710 2719
subst 1910 0 648 2087 2087
subst 5486 1199 6667 6711 6712
mp 6671 6691 6713
mp 6664 6665 6714
mp 5597 6715 5656
mp 6633 6660 6716
mp 3439 3440 6717
intro 6718
mp 5438 6719 5562
intro 6720
mp 5437 6721 5566
mp 89 2087 6722
intro 6723
* 644 710
+ 6725 57
= 4538 6726
imp 6727 89
all 6728
imp 6729 89
= 4538 6725
imp 6731 89
all 6732
imp 6733 89
+ 6725 8
= 4538 6735
imp 6736 89
all 6737
imp 6738 89
imp 6739 4546
imp 6734 6740
spec 4577 6725 4578
spec 6741 57 6742
= 6725 6725
spec 6732 710 2087
refl 6725
law 6746
mp 6744 6745 6747
intro 6748
mp 6734 6743 6749
= 0 6726
= 6726 0
= 6726 524
= 6725 0
= 1901 5634
= 710 0
+ 710 1
spec 3 710 2087
+ 710 0
= 6757 6759
refl 6757
law 6761
subst 6760 1 1 2135 6762
= 710 2
= 709 0
= 935 2098
= 657 0
+ 657 1
spec 3 657 2087
+ 657 0
= 6768 6770
refl 6768
law 6772
subst 6771 1 1 2135 6773
= 657 2
= 656 0
= 933 2098
= 642 0
= 642 524
subst 6779 546 547 2196 4063
subst 6778 641 641 5583 6780
subst 6778 641 642 2087 6781
refl 933
law 6783
subst 6777 642 642 6782 6784
* 0 642
= 656 6786
refl 656
law 6788
subst 6787 232 547 2087 6789
subst 6776 933 933 6785 6790
subst 6776 933 657 2087 6791
refl 657
law 6793
subst 6775 656 657 6792 6794
subst 6767 6768 6768 6774 6795
subst 6767 6768 657 6769 6796
refl 935
law 6798
subst 6766 657 657 6797 6799
* 0 657
= 709 6801
refl 709
law 6803
subst 6802 232 547 2087 6804
subst 6765 935 935 6800 6805
subst 6765 935 710 2087 6806
subst 6764 709 710 6807 6000
subst 6756 6757 6757 6763 6808
subst 6756 6757 710 6758 6809
refl 1901
law 6811
subst 6755 710 710 6810 6812
* 0 710
= 6725 6814
subst 6815 644 642 2087 6747
subst 6754 1901 1901 6813 6816
subst 6754 1901 1072 2087 6817
refl 6726
law 6819
subst 6753 6725 1072 6818 6820
subst 6752 1198 1198 2664 6821
subst 6752 1198 1199 2087 6822
subst 6751 6726 1199 6823 6820
subst 2659 1199 6726 6824 2719
subst 1910 0 644 2087 2087
subst 4546 1199 6726 6825 6826
mp 6730 6750 6827
mp 5601 5602 6828
mp 5597 6829 5656
mp 5574 5595 6830
mp 3439 3440 6831
intro 6832
mp 2016 6833 5661
intro 6834
mp 4521 6835 5665
mp 89 2087 6836
intro 6837
= 539 1199
imp 6839 89
all 6840
imp 6841 89
= 539 1071
imp 6843 89
all 6844
imp 6845 89
= 539 6236
imp 6847 89
all 6848
imp 6849 89
imp 6850 3799
imp 6846 6851
spec 5716 1071 5717
spec 6852 57 6853
= 1071 1071
spec 6844 741 2087
mp 6855 6856 2711
intro 6857
mp 6846 6854 6858
subst 2659 1199 1199 6290 2719
subst 1910 0 232 2087 2087
subst 3799 1199 1199 6860 6861
mp 6842 6859 6862
mp 5684 5688 6863
mp 5597 6864 5656
mp 3439 5680 6865
mp 3439 3440 6866
intro 6867
mp 2031 6868 3817
mp 89 2087 6869
intro 6870
mp 5570 6838 6871
intro 6872
dne 6873
mp 89 2087 6874
intro 6875
mp 5433 6724 6876
intro 6877
dne 6878
mp 89 2087 6879
intro 6880
mp 6355 6629 6881
intro 6882
dne 6883
intro 6884
intro 6885
intro 6886
gen 6887
mp 6266 6354 6888
mp 1917 6258 6889
intro 6890
= 1901 0
* 232 1899
* 642 1
+ 6893 6894
= 6895 0
= 1072 0
+ 1072 1
spec 3 1072 2087
= 6898 2660
refl 6898
law 6901
subst 6900 1 1 2135 6902
= 1072 2
subst 6904 1071 1072 6169 6168
subst 6897 6898 6898 6903 6905
subst 6897 6898 1072 6899 6906
+ 1071 6894
= 6908 6176
spec 52 642 2087
refl 6908
law 6911
subst 6909 6894 1 6910 6912
+ 0 6894
= 6895 6914
= 6893 539
refl 6893
law 6917
subst 6916 1899 741 2087 6918
refl 6895
law 6920
subst 6915 6893 1071 6919 6921
subst 6896 6908 1072 6913 6922
subst 6896 1072 1072 6907 6923
* 642 4025
+ 6893 5634
= 6925 6926
* 642 551
* 642 8
* 232 6929
+ 6930 5634
= 6928 6931
all 6932
spec 557 642 2087
spec 6933 657 6934
spec 6927 1 6935
subst 6892 6895 1072 6924 6936
subst 6755 710 710 6000 6812
subst 6892 1901 1072 6937 6938
mp 1902 6891 6939
intro 6940
= 1899 0
* 232 1897
+ 6943 6894
= 6944 0
= 0 741
spec 3 740 2087
subst 6946 741 740 6947 2701
subst 2676 740 741 6948 2701
subst 2668 2669 2669 2675 6949
subst 2668 2669 741 2670 6950
+ 740 6894
= 6952 5781
refl 6952
law 6954
subst 6953 6894 1 6910 6955
= 6944 6914
= 6943 539
refl 6943
law 6959
subst 6958 1897 693 2087 6960
refl 6944
law 6962
subst 6957 6943 740 6961 6963
subst 6945 6952 741 6956 6964
subst 6945 741 741 6951 6965
+ 656 0
* 642 6967
+ 6943 5634
= 6968 6969
spec 6933 642 6934
spec 6970 1 6971
subst 6942 6944 741 6966 6972
= 1899 5634
refl 1899
law 6975
subst 6974 657 657 6794 6976
subst 6942 1899 741 6973 6977
mp 1900 6941 6978
intro 6979
= 1897 0
* 642 57
* 232 6982
+ 6983 6982
= 6984 0
+ 656 642
= 6986 0
= 1671 6770
refl 1671
law 6989
subst 6988 642 642 4063 6990
= 6986 4067
= 0 657
spec 3 656 2087
subst 6993 657 656 6994 6794
refl 6986
law 6996
subst 6992 656 657 6995 6997
subst 6987 1671 1671 6991 6998
subst 6987 1671 693 2087 6999
+ 656 6982
= 7001 6967
spec 59 642 2087
refl 7001
law 7004
subst 7002 6982 642 7003 7005
+ 0 6982
= 6984 7007
= 6983 539
refl 6983
law 7010
subst 7009 6982 642 7003 7011
refl 6984
law 7013
subst 7008 6983 656 7012 7014
subst 6985 7001 6986 7006 7015
subst 6985 6986 693 7000 7016
* 642 3121
+ 6983 5634
= 7018 7019
spec 6933 57 6934
spec 7020 57 7021
subst 6981 6984 693 7017 7022
= 1897 5634
refl 1897
law 7025
subst 7024 642 642 4063 7026
subst 6981 1897 693 7023 7027
mp 1898 6980 7028
intro 7029
= 1895 0
* 232 1435
* 561 57
+ 7032 7033
= 7034 0
+ 572 561
= 7036 0
= 1893 2132
refl 1893
law 7039
subst 7038 561 561 2213 7040
+ 0 561
= 7036 7042
= 0 573
spec 3 572 2087
subst 7044 573 572 7045 2258
refl 7036
law 7047
subst 7043 572 573 7046 7048
subst 7037 1893 1893 7041 7049
subst 7037 1893 1072 2087 7050
+ 572 7033
+ 572 0
= 7052 7053
spec 59 561 2087
refl 7052
law 7056
subst 7054 7033 561 7055 7057
+ 0 7033
= 7034 7059
= 7032 539
refl 7032
law 7062
subst 7061 1435 569 2087 7063
refl 7034
law 7065
subst 7060 7032 572 7064 7066
subst 7035 7052 7036 7058 7067
subst 7035 7036 1072 7051 7068
* 561 6086
+ 7032 5535
= 7070 7071
* 561 551
* 561 8
* 232 7074
+ 7075 5535
= 7073 7076
all 7077
spec 557 561 2087
spec 7078 561 7079
spec 7072 57 7080
subst 7031 7034 1072 7069 7081
= 1895 5535
refl 1895
law 7084
subst 7083 693 693 2686 7085
subst 7031 1895 1072 7082 7086
mp 1896 7030 7087
intro 7088
= 1893 0
* 232 968
+ 7091 5995
= 7092 0
subst 6165 1072 1072 6168 6168
+ 1071 5995
= 7095 6176
refl 7095
law 7097
subst 7096 5995 1 6005 7098
= 7092 6009
= 7091 539
refl 7091
law 7102
subst 7101 968 741 2087 7103
refl 7092
law 7105
subst 7100 7091 1071 7104 7106
subst 7093 7095 1072 7099 7107
subst 7093 1072 1072 7094 7108
+ 573 5870
+ 7091 5
= 7110 7111
+ 572 8
+ 7113 5870
+ 7091 11
= 7114 7115
all 7116
+ 7113 529
+ 569 20
* 232 7119
+ 7120 11
= 7118 7121
all 7122
all 7123
spec 537 569 2087
spec 7124 547 7125
spec 7117 1 7126
spec 7112 1 7127
subst 7090 7092 1072 7109 7128
= 1893 7042
subst 7130 573 573 2258 7040
subst 7090 1893 1893 7041 7131
subst 7090 1893 1072 7129 7132
mp 1894 7089 7133
intro 7134
= 1891 0
* 232 739
+ 7137 3178
= 7138 0
subst 1911 1199 1199 2716 2716
+ 1071 3178
= 7141 6176
refl 7141
law 7143
subst 7142 3178 57 3182 7144
= 7138 6091
= 7137 539
refl 7137
law 7148
subst 7147 739 741 2087 7149
refl 7138
law 7151
subst 7146 7137 1071 7150 7152
subst 7139 7141 1199 7145 7153
subst 7139 1199 1199 7140 7154
+ 1663 3121
+ 7137 300
= 7156 7157
+ 1105 8
+ 7159 3121
+ 7137 11
= 7160 7161
all 7162
+ 7159 529
+ 735 20
* 232 7165
+ 7166 11
= 7164 7167
all 7168
all 7169
spec 537 735 2087
spec 7170 57 7171
spec 7163 57 7172
spec 7158 1 7173
subst 7136 7138 1199 7155 7174
= 1891 6584
refl 1891
law 7177
subst 7176 547 547 2198 7178
= 1891 6026
subst 7180 1663 1663 2585 7178
subst 7136 1891 1891 7179 7181
subst 7136 1891 1199 7175 7182
mp 1892 7135 7183
intro 7184
= 1889 0
* 232 1887
* 657 1
+ 7187 7188
= 7189 0
+ 1071 7188
= 7191 6176
spec 52 657 2087
refl 7191
law 7194
subst 7192 7188 1 7193 7195
+ 0 7188
= 7189 7197
= 7187 539
refl 7187
law 7200
subst 7199 1887 741 2087 7201
refl 7189
law 7203
subst 7198 7187 1071 7202 7204
subst 7190 7191 1072 7196 7205
subst 7190 1072 1072 6907 7206
* 657 6967
+ 7187 6458
= 7208 7209
* 657 551
* 657 8
* 232 7212
+ 7213 6458
= 7211 7214
all 7215
spec 557 657 2087
spec 7216 642 7217
spec 7210 1 7218
subst 7186 7189 1072 7207 7219
= 1889 6458
refl 1889
law 7222
subst 7221 657 657 6794 7223
subst 7186 1889 1072 7220 7224
mp 1890 7185 7225
intro 7226
= 1887 0
* 657 57
* 232 7229
+ 7230 7229
= 7231 0
+ 709 657
= 7233 0
= 1673 6759
refl 1673
law 7236
subst 7235 657 657 6794 7237
+ 0 657
= 7233 7239
spec 3 709 2087
subst 5998 710 709 7241 6000
refl 7233
law 7243
subst 7240 709 710 7242 7244
subst 7234 1673 1673 7238 7245
subst 7234 1673 741 2087 7246
+ 709 7229
= 7248 4025
spec 59 657 2087
refl 7248
law 7251
subst 7249 7229 657 7250 7252
+ 0 7229
= 7231 7254
= 7230 539
refl 7230
law 7257
subst 7256 7229 657 7250 7258
refl 7231
law 7260
subst 7255 7230 709 7259 7261
subst 7232 7248 7233 7253 7262
subst 7232 7233 741 7247 7263
* 657 3121
+ 7230 6458
= 7265 7266
spec 7216 57 7217
spec 7267 57 7268
subst 7228 7231 741 7264 7269
= 1887 6458
refl 1887
law 7272
subst 7271 642 642 4063 7273
subst 7228 1887 741 7270 7274
mp 1888 7227 7275
intro 7276
= 1885 0
* 232 1879
* 662 57
+ 7279 7280
= 7281 0
+ 947 662
= 7283 0
+ 948 0
= 1883 7285
refl 662
law 7287
refl 1883
law 7289
subst 7286 662 662 7288 7290
+ 0 662
= 7283 7292
= 0 948
spec 3 947 2087
refl 948
law 7296
subst 7294 948 947 7295 7297
refl 7283
law 7299
subst 7293 947 948 7298 7300
subst 7284 1883 1883 7291 7301
subst 7284 1883 1873 2087 7302
+ 947 7280
+ 947 0
= 7304 7305
spec 59 662 2087
refl 7304
law 7308
subst 7306 7280 662 7307 7309
+ 0 7280
= 7281 7311
= 7279 539
refl 7279
law 7314
subst 7313 1879 757 2087 7315
refl 7281
law 7317
subst 7312 7279 947 7316 7318
subst 7282 7304 7283 7310 7319
subst 7282 7283 1873 7303 7320
* 662 6967
+ 7279 6313
= 7322 7323
* 662 551
* 662 8
* 232 7326
+ 7327 6313
= 7325 7328
all 7329
spec 557 662 2087
spec 7330 642 7331
spec 7324 57 7332
subst 7278 7281 1873 7321 7333
= 1885 6313
refl 1885
law 7336
subst 7335 662 662 7288 7337
subst 7278 1885 1873 7334 7338
mp 1886 7277 7339
intro 7340
= 1883 0
* 232 1881
+ 7343 5776
= 7344 0
= 0 1873
refl 1873
law 7347
subst 7346 1873 1873 7348 7348
+ 1269 5776
+ 1269 0
= 7350 7351
refl 7350
law 7353
subst 7352 5776 57 5783 7354
= 7344 5787
= 7343 539
refl 7343
law 7358
subst 7357 1881 939 2087 7359
refl 7344
law 7361
subst 7356 7343 1269 7360 7362
subst 7345 7350 1873 7355 7363
subst 7345 1873 1873 7349 7364
+ 948 6967
+ 7343 5
= 7366 7367
+ 947 8
+ 7369 6967
+ 7343 11
= 7370 7371
all 7372
+ 7369 529
+ 757 20
* 232 7375
+ 7376 11
= 7374 7377
all 7378
all 7379
spec 537 757 2087
spec 7380 642 7381
spec 7373 1 7382
spec 7368 57 7383
subst 7342 7344 1873 7365 7384
= 1883 7292
subst 7386 948 948 7297 7290
subst 7342 1883 1883 7291 7387
subst 7342 1883 1873 7385 7388
mp 1884 7341 7389
intro 7390
= 1881 0
+ 5269 545
= 7393 0
+ 762 232
= 7395 0
* 232 708
+ 7397 1
= 7398 0
= 0 939
refl 939
law 7401
subst 7400 939 939 7402 7402
= 939 5953
subst 7404 1 1 2135 7402
= 7398 2
= 7397 539
refl 7397
law 7408
subst 7407 708 710 2087 7409
refl 7398
law 7411
subst 7406 7397 938 7410 7412
subst 7399 939 939 7405 7413
subst 7399 939 939 7403 7414
spec 543 704 2087
subst 7396 7398 939 7415 7416
+ 762 545
= 7418 5276
refl 7418
law 7420
subst 7419 545 232 3327 7421
= 7393 4030
refl 7393
law 7424
subst 7423 5269 762 5283 7425
subst 7394 7418 7395 7422 7426
subst 7394 7395 939 7417 7427
+ 757 3121
+ 5269 300
= 7429 7430
+ 5971 3121
+ 5269 11
= 7432 7433
all 7434
spec 5982 57 5983
spec 7435 57 7436
spec 7431 57 7437
subst 7392 7393 939 7428 7438
+ 757 0
= 1881 7440
refl 1881
law 7442
subst 7441 642 642 4063 7443
= 1881 4067
refl 757
law 7446
subst 7445 757 757 7447 7443
subst 7392 1881 1881 7444 7448
subst 7392 1881 939 7439 7449
mp 1882 7391 7450
intro 7451
= 1879 0
* 232 7280
+ 7454 7280
= 7455 0
+ 720 662
= 7457 0
+ 721 0
= 1877 7459
refl 1877
law 7461
subst 7460 662 662 7288 7462
= 7457 7292
spec 3 720 2087
subst 4005 721 720 7465 4007
refl 7457
law 7467
subst 7464 720 721 7466 7468
subst 7458 1877 1877 7463 7469
subst 7458 1877 757 2087 7470
+ 720 7280
= 7472 4009
refl 7472
law 7474
subst 7473 7280 662 7307 7475
= 7455 7311
= 7454 539
refl 7454
law 7479
subst 7478 7280 662 7307 7480
refl 7455
law 7482
subst 7477 7454 720 7481 7483
subst 7456 7472 7457 7476 7484
subst 7456 7457 757 7471 7485
* 662 3121
+ 7454 6313
= 7487 7488
spec 7330 57 7331
spec 7489 57 7490
subst 7453 7455 757 7486 7491
= 1879 6313
refl 1879
law 7494
subst 7493 642 642 4063 7495
subst 7453 1879 757 7492 7496
mp 1880 7452 7497
intro 7498
= 1877 0
* 232 1875
+ 7501 5776
= 7502 0
= 0 757
subst 7504 757 757 7447 7447
+ 751 5776
= 7506 5292
refl 7506
law 7508
subst 7507 5776 57 5783 7509
= 7502 5787
= 7501 539
refl 7501
law 7513
subst 7512 1875 699 2087 7514
refl 7502
law 7516
subst 7511 7501 751 7515 7517
subst 7503 7506 757 7510 7518
subst 7503 757 757 7505 7519
+ 721 6967
+ 7501 5
= 7521 7522
+ 720 8
+ 7524 6967
+ 7501 11
= 7525 7526
all 7527
+ 7524 529
+ 662 20
* 232 7530
+ 7531 11
= 7529 7532
all 7533
all 7534
spec 537 662 2087
spec 7535 642 7536
spec 7528 1 7537
spec 7523 57 7538
subst 7500 7502 757 7520 7539
= 1877 7292
subst 7541 721 721 4007 7462
subst 7500 1877 1877 7463 7542
subst 7500 1877 757 7540 7543
mp 1878 7499 7544
intro 7545
= 1875 0
* 232 646
+ 7548 545
= 7549 0
+ 564 232
= 7551 0
* 232 650
+ 7553 1
= 7554 0
subst 5905 699 699 5908 5908
= 699 5914
subst 7557 1 1 2135 5908
= 7554 2
= 7553 539
refl 7553
law 7561
subst 7560 650 651 2087 7562
refl 7554
law 7564
subst 7559 7553 698 7563 7565
subst 7555 699 699 7558 7566
subst 7555 699 699 7556 7567
spec 543 561 2087
subst 7552 7554 699 7568 7569
+ 564 545
= 7571 6086
refl 7571
law 7573
subst 7572 545 232 3327 7574
= 7549 4030
= 7548 539
refl 7548
law 7578
subst 7577 646 561 2087 7579
refl 7549
law 7581
subst 7576 7548 564 7580 7582
subst 7550 7571 7551 7575 7583
subst 7550 7551 699 7570 7584
+ 662 3121
+ 7548 300
= 7586 7587
+ 656 8
+ 7589 3121
+ 7548 11
= 7590 7591
all 7592
+ 7589 529
+ 642 20
* 232 7595
+ 7596 11
= 7594 7597
all 7598
all 7599
spec 537 642 2087
spec 7600 57 7601
spec 7593 57 7602
spec 7588 57 7603
subst 7547 7549 699 7585 7604
= 1875 2973
refl 1875
law 7607
subst 7606 642 642 4063 7608
= 1875 4067
subst 7610 662 662 7288 7608
subst 7547 1875 1875 7609 7611
subst 7547 1875 699 7605 7612
mp 1876 7546 7613
intro 7614
= 1872 0
* 232 1870
+ 7617 5776
= 7618 0
= 7618 5787
= 7617 539
refl 7617
law 7622
subst 7621 1870 939 2087 7623
refl 7618
law 7625
subst 7620 7617 1269 7624 7626
subst 7619 7350 1873 7355 7627
subst 7619 1873 1873 7349 7628
+ 1019 5914
+ 7617 5
= 7630 7631
+ 1018 8
+ 7633 5914
+ 7617 11
= 7634 7635
all 7636
+ 7633 529
+ 746 20
* 232 7639
+ 7640 11
= 7638 7641
all 7642
all 7643
spec 537 746 2087
spec 7644 651 7645
spec 7637 1 7646
spec 7632 57 7647
subst 7616 7618 1873 7629 7648
= 1872 6332
refl 1872
law 7651
subst 7650 704 704 4070 7652
+ 0 704
= 1872 7654
subst 7655 1019 1019 6215 7652
subst 7616 1872 1872 7653 7656
subst 7616 1872 1873 7649 7657
mp 1874 7615 7658
intro 7659
= 1870 0
* 232 1868
+ 7662 545
= 7663 0
= 7663 4030
= 7662 539
refl 7662
law 7667
subst 7666 1868 704 2087 7668
refl 7663
law 7670
subst 7665 7662 762 7669 7671
subst 7664 7418 7395 7422 7672
subst 7664 7395 939 7417 7673
+ 746 5870
+ 7662 300
= 7675 7676
+ 5310 5870
+ 7662 11
= 7678 7679
all 7680
spec 5321 547 5322
spec 7681 57 7682
spec 7677 57 7683
subst 7661 7663 939 7674 7684
= 1870 2814
refl 1870
law 7687
subst 7686 651 651 5837 7688
= 1870 5841
subst 7690 746 746 2782 7688
subst 7661 1870 1870 7689 7691
subst 7661 1870 939 7685 7692
mp 1871 7660 7693
intro 7694
= 1868 0
+ 7553 3178
= 7697 0
= 0 704
subst 7699 704 704 4070 4070
+ 698 3178
= 7701 5914
refl 7701
law 7703
subst 7702 3178 57 3182 7704
= 7697 6091
refl 7697
law 7707
subst 7706 7553 698 7563 7708
subst 7698 7701 704 7705 7709
subst 7698 704 704 7700 7710
+ 693 3121
+ 7553 300
= 7712 7713
+ 564 8
+ 7715 3121
+ 7553 11
= 7716 7717
all 7718
+ 7715 529
+ 561 20
* 232 7721
+ 7722 11
= 7720 7723
all 7724
all 7725
spec 537 561 2087
spec 7726 57 7727
spec 7719 57 7728
spec 7714 1 7729
subst 7696 7697 704 7711 7730
+ 693 0
= 1868 7732
refl 1868
law 7734
subst 7733 547 547 2198 7735
= 1868 6026
subst 7737 693 693 2686 7735
subst 7696 1868 1868 7736 7738
subst 7696 1868 704 7731 7739
mp 1869 7695 7740
intro 7741
+ 1199 6076
= 7743 0
* 232 2669
+ 7745 545
= 7746 0
+ 1071 232
= 7748 0
+ 6210 1
= 7750 0
= 1019 6218
subst 7752 1 1 2135 6215
= 7750 2
refl 7750
law 7755
subst 7754 6210 1018 6227 7756
subst 7751 1019 1019 7753 7757
subst 7751 1019 1019 6216 7758
spec 543 741 2087
subst 7749 7750 1019 7759 7760
+ 1071 545
= 7762 6176
refl 7762
law 7764
subst 7763 545 232 3327 7765
= 7746 4030
= 7745 539
refl 7745
law 7769
subst 7768 2669 741 2670 7770
refl 7746
law 7772
subst 7767 7745 1071 7771 7773
subst 7747 7762 7748 7766 7774
subst 7747 7748 1019 7761 7775
+ 6075 0
+ 1199 7777
+ 7745 300
= 7778 7779
+ 6236 7777
+ 7745 11
= 7781 7782
all 7783
spec 6247 1 6248
spec 7784 57 7785
spec 7780 57 7786
subst 7744 7746 1019 7776 7787
subst 2797 57 6076 6146 2799
subst 2801 1199 1199 2716 2799
subst 2771 1866 7743 7789 7790
subst 2771 7743 1019 7788 7791
mp 1867 7742 7792
intro 7793
= 1864 0
* 232 1862
+ 7796 5776
= 7797 0
+ 1071 5776
= 7799 6176
refl 7799
law 7801
subst 7800 5776 57 5783 7802
= 7797 5787
= 7796 539
refl 7796
law 7806
subst 7805 1862 741 2087 7807
refl 7797
law 7809
subst 7804 7796 1071 7808 7810
subst 7798 7799 1199 7803 7811
subst 7798 1199 1199 7140 7812
+ 1105 0
+ 547 7814
+ 7796 5
= 7815 7816
+ 6051 7814
+ 7796 11
= 7818 7819
all 7820
spec 6061 735 6062
spec 7821 1 7822
spec 7817 57 7823
subst 7795 7797 1199 7813 7824
subst 6291 1663 1663 2585 6293
= 1864 6295
subst 7827 547 547 2198 6293
subst 7795 1864 1864 7826 7828
subst 7795 1864 1199 7825 7829
mp 1865 7794 7830
intro 7831
= 1862 0
+ 6076 735
= 7834 0
+ 1 565
* 232 7836
+ 7837 545
= 7838 0
+ 568 232
= 7840 0
+ 5775 1
= 7842 0
subst 6946 741 741 2701 2701
= 741 5781
subst 7845 1 1 2135 2701
= 7842 2
refl 7842
law 7848
subst 7847 5775 740 5792 7849
subst 7843 741 741 7846 7850
subst 7843 741 741 7844 7851
spec 543 565 2087
subst 7841 7842 741 7852 7853
+ 568 545
= 7855 6047
refl 7855
law 7857
subst 7856 545 232 3327 7858
= 7838 4030
= 7837 539
spec 6 565 2087
refl 7837
law 7863
subst 7861 7836 565 7862 7864
refl 7838
law 7866
subst 7860 7837 568 7865 7867
subst 7839 7855 7840 7859 7868
subst 7839 7840 741 7854 7869
+ 6076 6047
+ 7837 300
= 7871 7872
+ 6106 6047
+ 7837 11
= 7874 7875
all 7876
spec 6117 565 6118
spec 7877 57 7878
spec 7873 57 7879
subst 7835 7838 741 7870 7880
= 7834 6123
refl 7834
law 7883
subst 7882 735 735 2464 7884
= 1862 5373
refl 1862
law 7887
subst 7886 57 6076 6146 7888
subst 7833 7834 7834 7885 7889
subst 7833 7834 741 7881 7890
mp 1863 7832 7891
intro 7892
= 1860 0
* 232 1665
+ 7895 545
= 7896 0
+ 1377 232
= 7898 0
* 232 1198
+ 7900 1
= 7901 0
= 0 1381
refl 1381
law 7904
subst 7903 1381 1381 7905 7905
+ 1380 0
= 1381 7907
subst 7908 1 1 2135 7905
= 7901 2
= 7900 539
refl 7900
law 7912
subst 7911 1198 1199 2087 7913
refl 7901
law 7915
subst 7910 7900 1380 7914 7916
subst 7902 1381 1381 7909 7917
subst 7902 1381 1381 7906 7918
spec 543 1072 2087
subst 7899 7901 1381 7919 7920
+ 1377 545
+ 1377 0
= 7922 7923
refl 7922
law 7925
subst 7924 545 232 3327 7926
= 7896 4030
= 7895 539
refl 7895
law 7930
subst 7929 1665 1072 2087 7931
refl 7896
law 7933
subst 7928 7895 1377 7932 7934
subst 7897 7922 7898 7927 7935
subst 7897 7898 1381 7921 7936
+ 1779 3121
+ 7895 300
= 7938 7939
+ 1775 8
+ 7941 3121
+ 7895 11
= 7942 7943
all 7944
+ 7941 529
+ 1663 20
* 232 7947
+ 7948 11
= 7946 7949
all 7950
all 7951
spec 537 1663 2087
spec 7952 57 7953
spec 7945 57 7954
spec 7940 57 7955
subst 7894 7896 1381 7937 7956
= 1860 2632
refl 1860
law 7959
subst 7958 642 642 4063 7960
= 1860 4067
subst 7962 1779 1779 2600 7960
subst 7894 1860 1860 7961 7963
subst 7894 1860 1381 7957 7964
mp 1861 7893 7965
intro 7966
= 11 690
imp 7968 89
all 7969
imp 7970 89
imp 1852 89
imp 7971 7972
imp 237 7973
all 7974
s 1779
+ 7976 0
* 695 695
= 7977 7978
imp 7979 89
all 7980
imp 7981 89
= 7977 312
imp 7983 89
all 7984
imp 7985 89
imp 209 7972
imp 237 7987
all 7988
imp 7989 1859
imp 7986 7990
imp 1848 7991
spec 522 1779 2087
spec 7992 690 7993
+ 232 1656
= 7995 1779
spec 1846 1656 2087
= 7995 0
subst 1853 1779 1779 2603 2600
= 1795 2178
= 1656 0
= 1655 2438
refl 1655
law 8003
subst 8002 57 57 2104 8004
= 1656 524
refl 1656
law 8007
subst 8006 1529 1530 2492 8008
subst 8001 1655 1655 8005 8009
subst 8001 1655 1656 2087 8010
refl 1795
law 8012
subst 8000 1656 1656 8011 8013
+ 0 1656
= 7995 8015
refl 7995
law 8017
subst 8016 232 547 2087 8018
subst 7998 1795 1795 8014 8019
subst 7998 1795 1779 2087 8020
subst 7998 1779 1779 7999 8021
mp 7996 7997 8022
intro 8023
mp 1848 7994 8024
+ 7976 695
= 8026 7978
spec 7980 695 2087
= 8026 0
= 0 7978
= 7978 0
* 693 695
* 693 0
= 8032 8033
s 565
= 8035 0
spec 525 565 2087
subst 8036 692 693 2087 8037
subst 4187 690 565 2087 4189
subst 4170 8035 693 8038 8039
refl 8032
law 8041
subst 8034 695 693 8040 8042
= 7978 5736
refl 7978
law 8045
subst 8044 695 693 8040 8046
subst 8031 8032 1811 8043 8047
subst 8031 1811 1805 2087 8048
subst 8030 7978 1805 8049 8046
+ 1378 695
+ 1378 0
= 8051 8052
refl 8051
law 8054
subst 8053 695 693 2087 8055
= 8026 4211
= 7976 0
spec 525 1779 2087
subst 8058 1797 1378 2087 8059
= 7976 198
refl 7976
law 8062
subst 8061 1779 1779 2603 8063
subst 8058 7976 1378 8060 8064
refl 8026
law 8066
subst 8057 7976 1378 8065 8067
subst 8029 8051 1803 8056 8068
subst 8029 1803 1805 2087 8069
subst 8029 1805 7978 8050 8070
mp 8027 8028 8071
intro 8072
mp 7982 8025 8073
= 11 664
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
= 3830 8
imp 8080 89
all 8081
imp 8082 89
= 0 690
= 3830 664
imp 8085 89
all 8086
imp 8087 89
spec 186 664 2087
= 3830 690
imp 8090 89
all 8091
imp 8092 89
imp 8083 8083
imp 8093 8094
= 3830 20
imp 8096 89
all 8097
imp 8098 89
imp 113 8083
imp 8099 8100
all 8101
spec 130 690 2087
spec 8102 690 8103
spec 8095 664 8104
+ 690 1
= 8106 690
spec 8091 1 2087
= 8106 0
subst 8084 690 565 2087 3951
= 8106 2
s 662
= 8112 0
spec 525 662 2087
subst 8113 688 565 2087 8114
subst 3949 664 662 2087 3951
subst 3932 8112 565 8115 8116
refl 8106
law 8118
subst 8111 690 565 8117 8119
subst 8109 2154 2154 2160 8120
subst 8109 2154 565 2155 8121
subst 8109 565 690 8110 8122
mp 8107 8108 8123
intro 8124
mp 8093 8105 8125
= 664 1
imp 8127 89
* 690 0
= 8129 664
imp 8130 89
all 8131
imp 8132 89
= 8129 8
imp 8134 89
all 8135
imp 8136 89
imp 197 8083
imp 8137 8138
spec 454 690 2087
spec 8139 664 8140
* 690 690
+ 8142 664
= 8129 8143
imp 8144 89
all 8145
imp 8146 89
= 8129 8142
imp 8148 89
all 8149
imp 8150 89
+ 8142 8
= 8129 8152
imp 8153 89
all 8154
imp 8155 89
imp 8156 8137
imp 8151 8157
= 8129 20
imp 8159 89
all 8160
imp 8161 89
= 8129 21
imp 8163 89
all 8164
imp 8165 89
imp 8166 8137
imp 8162 8167
all 8168
spec 858 690 2087
spec 8169 8142 8170
spec 8158 664 8171
= 8142 8142
spec 8149 690 2087
refl 8142
law 8175
mp 8173 8174 8176
intro 8177
mp 8151 8172 8178
= 0 8143
= 8143 0
+ 577 664
= 8182 2121
refl 8182
law 8184
subst 8183 664 662 2087 8185
+ 0 664
= 8143 8187
= 8142 0
* 565 690
* 565 0
= 8190 8191
refl 8190
law 8193
subst 8192 690 565 2087 8194
* 0 690
= 8142 8196
subst 8197 690 565 2087 8176
subst 8189 8190 1365 8195 8198
subst 8189 1365 577 2087 8199
refl 8143
law 8201
subst 8188 8142 577 8200 8202
subst 8181 8182 1815 8186 8203
subst 8181 1815 1779 2087 8204
subst 8180 8143 1779 8205 8202
subst 2569 1779 8143 8206 2603
subst 1852 0 690 2087 2087
subst 8137 1779 8143 8207 8208
mp 8147 8179 8209
mp 8133 8141 8210
nz 659
law 8212
mp 8128 8211 8213
mp 8088 8126 8214
mp 8088 8089 8215
intro 8216
spec 218 690 3814
mp 7971 8218 2087
mp 8083 8219 2087
mp 8084 8217 8220
intro 8221
spec 225 664 5131
mp 8079 8223 2087
mp 8083 8222 8224
mp 89 2087 8225
intro 8226
imp 6262 89
= 2932 8
imp 8229 89
all 8230
imp 8231 89
= 2932 57
imp 8233 89
all 8234
imp 8235 89
imp 8232 237
imp 1981 8237
spec 3138 664 3139
spec 8238 57 8239
subst 1986 664 662 2087 3879
+ 547 653
= 8242 2178
refl 8242
law 8244
subst 8243 653 651 2087 8245
subst 3891 232 547 5588 3893
subst 3850 8242 1192 8246 8247
subst 3850 1192 662 2087 8248
subst 3850 662 664 8241 8249
mp 3848 3849 8250
intro 8251
mp 1981 8240 8252
* 664 0
= 8254 57
imp 8255 89
all 8256
imp 8257 89
= 8254 8
imp 8259 89
all 8260
imp 8261 89
imp 197 8232
imp 8262 8263
spec 454 664 2087
spec 8264 57 8265
* 664 701
+ 8267 57
= 8254 8268
imp 8269 89
all 8270
imp 8271 89
= 8254 8267
imp 8273 89
all 8274
imp 8275 89
+ 8267 8
= 8254 8277
imp 8278 89
all 8279
imp 8280 89
imp 8281 8262
imp 8276 8282
= 8254 20
imp 8284 89
all 8285
imp 8286 89
= 8254 21
imp 8288 89
all 8289
imp 8290 89
imp 8291 8262
imp 8287 8292
all 8293
spec 858 664 2087
spec 8294 8267 8295
spec 8283 57 8296
= 8267 8267
spec 8274 701 2087
refl 8267
law 8300
mp 8298 8299 8301
intro 8302
mp 8276 8297 8303
= 0 8268
= 8268 0
= 8268 524
= 8267 0
* 662 701
= 8309 6313
refl 8309
law 8311
subst 8310 701 699 2087 8312
* 0 701
= 8267 8314
subst 8315 664 662 2087 8301
subst 8308 8309 1823 8313 8316
subst 8308 1823 1776 2087 8317
refl 8268
law 8319
subst 8307 8267 1776 8318 8320
subst 8306 1778 1778 2574 8321
subst 8306 1778 1779 2087 8322
subst 8305 8268 1779 8323 8320
subst 2569 1779 8268 8324 2603
subst 1852 0 664 2087 2087
subst 8262 1779 8268 8325 8326
mp 8272 8304 8327
mp 8258 8266 8328
mp 5597 8329 5656
mp 8236 8253 8330
mp 3439 3440 8331
intro 8332
spec 218 664 3814
mp 8078 8334 2087
mp 8232 8335 2087
mp 1986 8333 8336
intro 8337
spec 225 659 5131
mp 8228 8339 2087
mp 8232 8338 8340
mp 89 2087 8341
intro 8342
= 3538 653
imp 8344 89
all 8345
imp 8346 89
spec 186 653 2087
= 3538 659
imp 8349 89
all 8350
imp 8351 89
imp 6368 6368
imp 8352 8353
= 3538 20
imp 8355 89
all 8356
imp 8357 89
imp 113 6368
imp 8358 8359
all 8360
spec 130 659 2087
spec 8361 659 8362
spec 8354 653 8363
+ 659 1
= 8365 659
spec 8350 1 2087
= 8365 0
= 8365 2
s 651
= 8370 0
spec 525 651 2087
subst 8371 655 657 2087 8372
subst 3777 653 651 2087 3779
subst 3751 8370 657 8373 8374
refl 8365
law 8376
subst 8369 659 657 8375 8377
subst 8368 6768 6768 6774 8378
subst 8368 6768 657 6769 8379
subst 8368 657 659 6386 8380
mp 8366 8367 8381
intro 8382
mp 8352 8364 8383
= 653 1
imp 8385 89
= 6402 653
imp 8387 89
all 8388
imp 8389 89
spec 6412 653 6413
* 659 706
+ 8392 653
= 6402 8393
imp 8394 89
all 8395
imp 8396 89
= 6402 8392
imp 8398 89
all 8399
imp 8400 89
+ 8392 8
= 6402 8402
imp 8403 89
all 8404
imp 8405 89
imp 8406 6410
imp 8401 8407
spec 6442 8392 6443
spec 8408 653 8409
= 8392 8392
spec 8399 706 2087
refl 8392
law 8413
mp 8411 8412 8414
intro 8415
mp 8401 8410 8416
= 0 8393
= 8393 0
+ 674 653
+ 674 0
= 8420 8421
refl 8420
law 8423
subst 8422 653 651 2087 8424
= 8393 2322
= 8392 0
* 657 706
= 8428 6458
refl 8428
law 8430
subst 8429 706 704 2087 8431
= 8392 2846
subst 8433 659 657 2087 8414
subst 8427 8428 1734 8432 8434
subst 8427 1734 674 2087 8435
refl 8393
law 8437
subst 8426 8392 674 8436 8438
subst 8419 8420 1827 8425 8439
subst 8419 1827 1779 2087 8440
subst 8418 8393 1779 8441 8438
subst 2569 1779 8393 8442 2603
subst 1852 0 659 2087 2087
subst 6410 1779 8393 8443 8444
mp 8397 8417 8445
mp 8390 8391 8446
nz 648
law 8448
mp 8386 8447 8449
mp 8347 8384 8450
mp 8347 8348 8451
intro 8452
mp 6369 8453 6484
mp 89 2087 8454
intro 8455
mp 8228 8343 8456
intro 8457
dne 8458
mp 89 2087 8459
intro 8460
mp 8079 8227 8461
intro 8462
dne 8463
intro 8464
mp 6368 8465 6488
mp 89 2087 8466
intro 8467
= 2993 57
imp 8469 89
all 8470
imp 8471 89
imp 6359 237
imp 1996 8473
spec 3138 653 3139
spec 8474 57 8475
+ 547 644
= 8477 2178
refl 8477
law 8479
subst 8478 644 642 2087 8480
subst 3602 232 547 5588 3604
subst 3559 8477 1293 8481 8482
subst 3559 1293 651 2087 8483
subst 3559 651 653 6508 8484
mp 3557 3558 8485
intro 8486
mp 1996 8476 8487
= 6530 57
imp 8489 89
all 8490
imp 8491 89
spec 6540 57 6541
* 653 721
+ 8494 57
= 6530 8495
imp 8496 89
all 8497
imp 8498 89
= 6530 8494
imp 8500 89
all 8501
imp 8502 89
+ 8494 8
= 6530 8504
imp 8505 89
all 8506
imp 8507 89
imp 8508 6538
imp 8503 8509
spec 6570 8494 6571
spec 8510 57 8511
= 8494 8494
spec 8501 721 2087
refl 8494
law 8515
mp 8513 8514 8516
intro 8517
mp 8503 8512 8518
= 0 8495
= 8495 0
= 8495 524
= 8494 0
= 1835 5391
= 721 0
+ 721 1
spec 3 721 2087
= 8526 7459
refl 8526
law 8529
subst 8528 1 1 2135 8530
= 721 2
= 720 0
= 1065 2098
= 662 0
= 661 6770
refl 661
law 8537
subst 8536 57 57 2104 8538
= 662 524
subst 8540 656 657 6792 7288
subst 8535 661 661 8539 8541
subst 8535 661 662 2087 8542
refl 1065
law 8544
subst 8534 662 662 8543 8545
* 0 662
= 720 8547
refl 720
law 8549
subst 8548 232 547 2087 8550
subst 8533 1065 1065 8546 8551
subst 8533 1065 721 2087 8552
subst 8532 720 721 8553 4007
subst 8525 8526 8526 8531 8554
subst 8525 8526 721 8527 8555
refl 1835
law 8557
subst 8524 721 721 8556 8558
* 0 721
= 8494 8560
subst 8561 653 651 2087 8516
subst 8523 1835 1835 8559 8562
subst 8523 1835 1776 2087 8563
refl 8495
law 8565
subst 8522 8494 1776 8564 8566
subst 8521 1778 1778 2574 8567
subst 8521 1778 1779 2087 8568
subst 8520 8495 1779 8569 8566
subst 2569 1779 8495 8570 2603
subst 1852 0 653 2087 2087
subst 6538 1779 8495 8571 8572
mp 8499 8519 8573
mp 8492 8493 8574
mp 5597 8575 5656
mp 8472 8488 8576
mp 3439 3440 8577
intro 8578
mp 2001 8579 6617
intro 8580
mp 6359 8581 6626
mp 89 2087 8582
intro 8583
* 648 735
+ 8585 644
= 5478 8586
imp 8587 89
all 8588
imp 8589 89
= 5478 8585
imp 8591 89
all 8592
imp 8593 89
+ 8585 8
= 5478 8595
imp 8596 89
all 8597
imp 8598 89
imp 8599 5486
imp 8594 8600
spec 5517 8585 5518
spec 8601 644 8602
= 8585 8585
spec 8592 735 2087
refl 8585
law 8606
mp 8604 8605 8607
intro 8608
mp 8594 8603 8609
= 0 8586
= 8586 0
+ 1530 644
= 8613 2438
refl 8613
law 8615
subst 8614 644 642 2087 8616
= 8586 2735
= 8585 0
= 1742 5535
refl 1742
law 8621
subst 8620 735 735 2467 8622
= 8585 2471
subst 8624 648 561 2087 8607
subst 8619 1742 1742 8623 8625
subst 8619 1742 1530 2087 8626
refl 8586
law 8628
subst 8618 8585 1530 8627 8629
subst 8612 8613 1837 8617 8630
subst 8612 1837 1779 2087 8631
subst 8611 8586 1779 8632 8629
subst 2569 1779 8586 8633 2603
subst 1852 0 648 2087 2087
subst 5486 1779 8586 8634 8635
mp 8590 8610 8636
mp 5482 5490 8637
mp 5477 8638 5555
mp 5442 5475 8639
mp 5442 5443 8640
intro 8641
mp 5438 8642 5562
mp 89 2087 8643
intro 8644
mp 6355 8584 8645
intro 8646
dne 8647
intro 8648
mp 5437 8649 5566
mp 89 2087 8650
intro 8651
+ 644 1
= 8653 644
spec 4515 1 2087
= 8653 0
+ 642 1
spec 3 642 2087
= 8657 3093
refl 8657
law 8660
subst 8659 1 1 2135 8661
= 8653 2
refl 8653
law 8664
subst 8663 644 642 6520 8665
subst 8656 8657 8657 8662 8666
subst 8656 8657 642 8658 8667
subst 8656 642 644 5579 8668
mp 8654 8655 8669
intro 8670
mp 4517 4533 8671
* 644 768
+ 8673 232
= 4538 8674
imp 8675 89
all 8676
imp 8677 89
= 4538 8673
imp 8679 89
all 8680
imp 8681 89
+ 8673 8
= 4538 8683
imp 8684 89
all 8685
imp 8686 89
imp 8687 4546
imp 8682 8688
spec 4577 8673 4578
spec 8689 232 8690
= 8673 8673
spec 8680 768 2087
refl 8673
law 8694
mp 8692 8693 8695
intro 8696
mp 8682 8691 8697
= 0 8674
= 8674 0
+ 1656 232
+ 1656 0
= 8701 8702
refl 8701
law 8704
subst 8703 232 547 2087 8705
= 8674 4656
= 8673 0
= 1841 5634
= 768 0
+ 763 0
= 767 8711
refl 767
law 8713
subst 8712 57 57 2104 8714
= 768 524
= 762 0
= 866 2098
= 704 0
= 703 5899
refl 703
law 8721
subst 8720 57 57 2104 8722
= 704 524
= 698 0
= 862 2098
= 651 0
= 650 2167
refl 650
law 8729
subst 8728 57 57 2104 8730
= 651 524
subst 8732 560 561 2211 5837
subst 8727 650 650 8731 8733
subst 8727 650 651 2087 8734
refl 862
law 8736
subst 8726 651 651 8735 8737
* 0 651
= 698 8739
refl 698
law 8741
subst 8740 232 547 2087 8742
subst 8725 862 862 8738 8743
subst 8725 862 699 2087 8744
subst 8724 698 699 8745 4070
subst 8719 703 703 8723 8746
subst 8719 703 704 2087 8747
refl 866
law 8749
subst 8718 704 704 8748 8750
* 0 704
= 762 8752
refl 762
law 8754
subst 8753 232 547 2087 8755
subst 8717 866 866 8751 8756
subst 8717 866 763 2087 8757
refl 768
law 8759
subst 8716 762 763 8758 8760
subst 8710 767 767 8715 8761
subst 8710 767 768 2087 8762
refl 1841
law 8764
subst 8709 768 768 8763 8765
* 0 768
= 8673 8767
subst 8768 644 642 2087 8695
subst 8708 1841 1841 8766 8769
subst 8708 1841 1656 2087 8770
refl 8674
law 8772
subst 8707 8673 1656 8771 8773
subst 8700 8701 1843 8706 8774
subst 8700 1843 1779 2087 8775
subst 8699 8674 1779 8776 8773
subst 2569 1779 8674 8777 2603
subst 1852 0 644 2087 2087
subst 4546 1779 8674 8778 8779
mp 8678 8698 8780
mp 4542 4550 8781
mp 4537 8782 4670
mp 4512 8672 8783
mp 4512 4513 8784
intro 8785
mp 2016 8786 5661
intro 8787
mp 4521 8788 5665
mp 89 2087 8789
intro 8790
= 539 1779
imp 8792 89
all 8793
imp 8794 89
= 539 1775
imp 8796 89
all 8797
imp 8798 89
= 539 7941
imp 8800 89
all 8801
imp 8802 89
imp 8803 3799
imp 8799 8804
spec 5716 1775 5717
spec 8805 57 8806
= 1775 1775
spec 8797 1663 2087
mp 8808 8809 2595
intro 8810
mp 8799 8807 8811
subst 2569 1779 1779 7999 2603
subst 1852 0 232 2087 2087
subst 3799 1779 1779 8813 8814
mp 8795 8812 8815
mp 5684 5688 8816
mp 5597 8817 5656
mp 3439 5680 8818
mp 3439 3440 8819
intro 8820
mp 2031 8821 3817
mp 89 2087 8822
intro 8823
mp 5570 8791 8824
intro 8825
dne 8826
mp 89 2087 8827
intro 8828
mp 5433 8652 8829
intro 8830
dne 8831
mp 89 2087 8832
intro 8833
mp 6364 8468 8834
intro 8835
dne 8836
intro 8837
intro 8838
intro 8839
gen 8840
mp 7975 8074 8841
mp 1859 7967 8842
intro 8843
= 1843 0
* 232 1662
+ 8846 3178
= 8847 0
subst 1853 1779 1779 2600 2600
+ 1775 3178
+ 1775 0
= 8850 8851
refl 8850
law 8853
subst 8852 3178 57 3182 8854
= 8847 6091
= 8846 539
refl 8846
law 8858
subst 8857 1662 1663 2087 8859
refl 8847
law 8861
subst 8856 8846 1775 8860 8862
subst 8848 8850 1779 8855 8863
subst 8848 1779 1779 8849 8864
+ 1656 3121
+ 8846 300
= 8866 8867
+ 1529 8
+ 8869 3121
+ 8846 11
= 8870 8871
all 8872
+ 8869 529
+ 1106 20
* 232 8875
+ 8876 11
= 8874 8877
all 8878
all 8879
spec 537 1106 2087
spec 8880 57 8881
spec 8873 57 8882
spec 8868 1 8883
subst 8845 8847 1779 8865 8884
= 1843 8702
refl 1843
law 8887
subst 8886 547 547 2198 8888
= 1843 6026
subst 8890 1656 1656 8008 8888
subst 8845 1843 1843 8889 8891
subst 8845 1843 1779 8885 8892
mp 1844 8844 8893
intro 8894
= 1841 0
* 232 1751
+ 8897 6982
= 8898 0
+ 673 642
= 8900 0
= 1839 8421
refl 1839
law 8903
subst 8902 642 642 4063 8904
= 8900 4067
= 0 674
spec 3 673 2087
refl 674
law 8909
subst 8907 674 673 8908 8910
refl 8900
law 8912
subst 8906 673 674 8911 8913
subst 8901 1839 1839 8905 8914
subst 8901 1839 1656 2087 8915
+ 673 6982
+ 673 0
= 8917 8918
refl 8917
law 8920
subst 8919 6982 642 7003 8921
= 8898 7007
= 8897 539
refl 8897
law 8925
subst 8924 1751 670 2087 8926
refl 8898
law 8928
subst 8923 8897 673 8927 8929
subst 8899 8917 8900 8922 8930
subst 8899 8900 1656 8916 8931
* 642 5276
+ 8897 5634
= 8933 8934
spec 6933 704 6934
spec 8935 57 8936
subst 8896 8898 1656 8932 8937
subst 8709 768 768 8760 8765
subst 8896 1841 1656 8938 8939
mp 1842 8895 8940
intro 8941
= 1839 0
* 232 1615
+ 8944 5776
= 8945 0
= 0 1656
subst 8947 1656 1656 8008 8008
+ 1529 5776
+ 1529 0
= 8949 8950
refl 8949
law 8952
subst 8951 5776 57 5783 8953
= 8945 5787
= 8944 539
refl 8944
law 8957
subst 8956 1615 1106 2087 8958
refl 8945
law 8960
subst 8955 8944 1529 8959 8961
subst 8946 8949 1656 8954 8962
subst 8946 1656 1656 8948 8963
+ 674 3121
+ 8944 5
= 8965 8966
+ 673 8
+ 8968 3121
+ 8944 11
= 8969 8970
all 8971
+ 8968 529
+ 670 20
* 232 8974
+ 8975 11
= 8973 8976
all 8977
all 8978
spec 537 670 2087
spec 8979 57 8980
spec 8972 1 8981
spec 8967 57 8982
subst 8943 8945 1656 8964 8983
= 1839 4067
subst 8985 674 674 8910 8904
subst 8943 1839 1839 8905 8986
subst 8943 1839 1656 8984 8987
mp 1840 8942 8988
intro 8989
= 1837 0
+ 8846 5776
= 8992 0
+ 1775 5776
= 8994 8851
refl 8994
law 8996
subst 8995 5776 57 5783 8997
= 8992 5787
refl 8992
law 9000
subst 8999 8846 1775 8860 9001
subst 8993 8994 1779 8998 9002
subst 8993 1779 1779 8849 9003
+ 1530 3121
+ 8846 5
= 9005 9006
spec 8873 1 8882
spec 9007 57 9008
subst 8991 8992 1779 9004 9009
= 1837 2438
refl 1837
law 9012
subst 9011 642 642 4063 9013
= 1837 4067
subst 9015 1530 1530 2494 9013
subst 8991 1837 1837 9014 9016
subst 8991 1837 1779 9010 9017
mp 1838 8990 9018
intro 9019
= 1835 0
* 232 1833
+ 9022 5893
= 9023 0
= 1776 0
+ 1776 1
spec 3 1776 2087
= 9026 2570
refl 9026
law 9029
subst 9028 1 1 2135 9030
= 1776 2
= 0 1776
spec 3 1775 2087
refl 1776
law 9035
subst 9033 1776 1775 9034 9036
subst 9032 1775 1776 9037 9036
subst 9025 9026 9026 9031 9038
subst 9025 9026 1776 9027 9039
+ 1775 5893
= 9041 8851
refl 9041
law 9043
subst 9042 5893 1 5916 9044
= 9023 5920
= 9022 539
refl 9022
law 9048
subst 9047 1833 1663 2087 9049
refl 9023
law 9051
subst 9046 9022 1775 9050 9052
subst 9024 9041 1776 9045 9053
subst 9024 1776 1776 9040 9054
* 651 4009
+ 9022 5391
= 9056 9057
spec 5879 662 5880
spec 9058 1 9059
subst 9021 9023 1776 9055 9060
subst 8524 721 721 4007 8558
subst 9021 1835 1776 9061 9062
mp 1836 9020 9063
intro 9064
= 1833 0
* 232 1421
+ 9067 5830
= 9068 0
+ 793 651
= 9070 0
+ 794 0
= 1831 9072
refl 1831
law 9074
subst 9073 651 651 5837 9075
= 9070 5841
= 0 794
spec 3 793 2087
refl 794
law 9080
subst 9078 794 793 9079 9081
refl 9070
law 9083
subst 9077 793 794 9082 9084
subst 9071 1831 1831 9076 9085
subst 9071 1831 1663 2087 9086
+ 793 5830
+ 793 0
= 9088 9089
refl 9088
law 9091
subst 9090 5830 651 5855 9092
= 9068 5859
= 9067 539
refl 9067
law 9096
subst 9095 1421 726 2087 9097
refl 9068
law 9099
subst 9094 9067 793 9098 9100
subst 9069 9088 9070 9093 9101
subst 9069 9070 1663 9087 9102
* 651 6967
+ 9067 5391
= 9104 9105
spec 5879 642 5880
spec 9106 57 9107
subst 9066 9068 1663 9103 9108
= 1833 5391
refl 1833
law 9111
subst 9110 662 662 7288 9112
subst 9066 1833 1663 9109 9113
mp 1834 9065 9114
intro 9115
= 1831 0
* 232 1829
+ 9118 5776
= 9119 0
= 0 1663
subst 9121 1663 1663 2585 2585
+ 1105 5776
= 9123 7814
refl 9123
law 9125
subst 9124 5776 57 5783 9126
= 9119 5787
= 9118 539
refl 9118
law 9130
subst 9129 1829 735 2087 9131
refl 9119
law 9133
subst 9128 9118 1105 9132 9134
subst 9120 9123 1663 9127 9135
subst 9120 1663 1663 9122 9136
+ 794 5870
+ 9118 5
= 9138 9139
+ 793 8
+ 9141 5870
+ 9118 11
= 9142 9143
all 9144
+ 9141 529
+ 726 20
* 232 9147
+ 9148 11
= 9146 9149
all 9150
all 9151
spec 537 726 2087
spec 9152 547 9153
spec 9145 1 9154
spec 9140 57 9155
subst 9117 9119 1663 9137 9156
= 1831 5841
subst 9158 794 794 9081 9075
subst 9117 1831 1831 9076 9159
subst 9117 1831 1663 9157 9160
mp 1832 9116 9161
intro 9162
= 1829 0
* 232 688
+ 9165 3178
= 9166 0
= 0 735
subst 9168 735 735 2464 2464
+ 568 3178
= 9170 6047
refl 9170
law 9172
subst 9171 3178 57 3182 9173
= 9166 6091
= 9165 539
refl 9165
law 9177
subst 9176 688 565 2087 9178
refl 9166
law 9180
subst 9175 9165 568 9179 9181
subst 9167 9170 735 9174 9182
subst 9167 735 735 9169 9183
+ 726 3121
+ 9165 300
= 9185 9186
+ 7524 3121
+ 9165 11
= 9188 9189
all 9190
spec 7535 57 7536
spec 9191 57 9192
spec 9187 1 9193
subst 9164 9166 735 9184 9194
+ 726 0
= 1829 9196
refl 1829
law 9198
subst 9197 547 547 2198 9199
= 1829 6026
refl 726
law 9202
subst 9201 726 726 9203 9199
subst 9164 1829 1829 9200 9204
subst 9164 1829 735 9195 9205
mp 1830 9163 9206
intro 9207
= 1827 0
* 232 1825
+ 9210 5776
= 9211 0
= 9211 5787
= 9210 539
refl 9210
law 9215
subst 9214 1825 1663 2087 9216
refl 9211
law 9218
subst 9213 9210 1775 9217 9219
subst 9212 8994 1779 8998 9220
subst 9212 1779 1779 8849 9221
+ 674 5870
+ 9210 5
= 9223 9224
+ 8968 5870
+ 9210 11
= 9226 9227
all 9228
spec 8979 547 8980
spec 9229 1 9230
spec 9225 57 9231
subst 9209 9211 1779 9222 9232
= 1827 8421
refl 1827
law 9235
subst 9234 651 651 5837 9236
= 1827 5841
subst 9238 674 674 8910 9236
subst 9209 1827 1827 9237 9239
subst 9209 1827 1779 9233 9240
mp 1828 9208 9241
intro 9242
= 1825 0
* 232 734
+ 9245 3178
= 9246 0
+ 1105 3178
= 9248 7814
refl 9248
law 9250
subst 9249 3178 57 3182 9251
= 9246 6091
= 9245 539
refl 9245
law 9255
subst 9254 734 735 2087 9256
refl 9246
law 9258
subst 9253 9245 1105 9257 9259
subst 9247 9248 1663 9252 9260
subst 9247 1663 1663 9122 9261
+ 670 3121
+ 9245 300
= 9263 9264
+ 7113 3121
+ 9245 11
= 9266 9267
all 9268
spec 7124 57 7125
spec 9269 57 9270
spec 9265 1 9271
subst 9244 9246 1663 9262 9272
+ 670 0
= 1825 9274
refl 1825
law 9276
subst 9275 547 547 2198 9277
= 1825 6026
refl 670
law 9280
subst 9279 670 670 9281 9277
subst 9244 1825 1825 9278 9282
subst 9244 1825 1663 9273 9283
mp 1826 9243 9284
intro 9285
= 1823 0
* 232 1821
* 662 1
+ 9288 9289
= 9290 0
+ 1775 9289
= 9292 8851
spec 52 662 2087
refl 9292
law 9295
subst 9293 9289 1 9294 9296
+ 0 9289
= 9290 9298
= 9288 539
refl 9288
law 9301
subst 9300 1821 1663 2087 9302
refl 9290
law 9304
subst 9299 9288 1775 9303 9305
subst 9291 9292 1776 9297 9306
subst 9291 1776 1776 9040 9307
* 662 5914
+ 9288 6313
= 9309 9310
spec 7330 651 7331
spec 9311 1 9312
subst 9287 9290 1776 9308 9313
= 1823 6313
refl 1823
law 9316
subst 9315 699 699 5908 9317
subst 9287 1823 1776 9314 9318
mp 1824 9286 9319
intro 9320
= 1821 0
* 232 1385
+ 9323 7280
= 9324 0
+ 777 662
= 9326 0
+ 778 0
= 1819 9328
refl 1819
law 9330
subst 9329 662 662 7288 9331
= 9326 7292
= 0 778
spec 3 777 2087
refl 778
law 9336
subst 9334 778 777 9335 9337
refl 9326
law 9339
subst 9333 777 778 9338 9340
subst 9327 1819 1819 9332 9341
subst 9327 1819 1663 2087 9342
+ 777 7280
+ 777 0
= 9344 9345
refl 9344
law 9347
subst 9346 7280 662 7307 9348
= 9324 7311
= 9323 539
refl 9323
law 9352
subst 9351 1385 721 2087 9353
refl 9324
law 9355
subst 9350 9323 777 9354 9356
subst 9325 9344 9326 9349 9357
subst 9325 9326 1663 9343 9358
* 662 5870
+ 9323 6313
= 9360 9361
spec 7330 547 7331
spec 9362 57 9363
subst 9322 9324 1663 9359 9364
= 1821 6313
refl 1821
law 9367
subst 9366 651 651 5837 9368
subst 9322 1821 1663 9365 9369
mp 1822 9321 9370
intro 9371
= 1819 0
* 232 1817
+ 9374 5776
= 9375 0
= 9375 5787
= 9374 539
refl 9374
law 9379
subst 9378 1817 735 2087 9380
refl 9375
law 9382
subst 9377 9374 1105 9381 9383
subst 9376 9123 1663 9127 9384
subst 9376 1663 1663 9122 9385
+ 778 6967
+ 9374 5
= 9387 9388
+ 777 8
+ 9390 6967
+ 9374 11
= 9391 9392
all 9393
+ 9390 529
+ 721 20
* 232 9396
+ 9397 11
= 9395 9398
all 9399
all 9400
spec 537 721 2087
spec 9401 642 9402
spec 9394 1 9403
spec 9389 57 9404
subst 9373 9375 1663 9386 9405
= 1819 7292
subst 9407 778 778 9337 9331
subst 9373 1819 1819 9332 9408
subst 9373 1819 1663 9406 9409
mp 1820 9372 9410
intro 9411
= 1817 0
+ 9165 5776
= 9414 0
+ 568 5776
= 9416 6047
refl 9416
law 9418
subst 9417 5776 57 5783 9419
= 9414 5787
refl 9414
law 9422
subst 9421 9165 568 9179 9423
subst 9415 9416 735 9420 9424
subst 9415 735 735 9169 9425
+ 721 3121
+ 9165 5
= 9427 9428
spec 9191 1 9192
spec 9429 57 9430
subst 9413 9414 735 9426 9431
= 1817 7459
refl 1817
law 9434
subst 9433 642 642 4063 9435
= 1817 4067
subst 9437 721 721 4007 9435
subst 9413 1817 1817 9436 9438
subst 9413 1817 735 9432 9439
mp 1818 9412 9440
intro 9441
= 1815 0
* 232 1813
+ 9444 5776
= 9445 0
= 9445 5787
= 9444 539
refl 9444
law 9449
subst 9448 1813 1663 2087 9450
refl 9445
law 9452
subst 9447 9444 1775 9451 9453
subst 9446 8994 1779 8998 9454
subst 9446 1779 1779 8849 9455
+ 577 6967
+ 9444 5
= 9457 9458
+ 576 8
+ 9460 6967
+ 9444 11
= 9461 9462
all 9463
+ 9460 529
+ 573 20
* 232 9466
+ 9467 11
= 9465 9468
all 9469
all 9470
spec 537 573 2087
spec 9471 642 9472
spec 9464 1 9473
spec 9459 57 9474
subst 9443 9445 1779 9456 9475
= 1815 2121
refl 1815
law 9478
subst 9477 662 662 7288 9479
= 1815 7292
refl 577
law 9482
subst 9481 577 577 9483 9479
subst 9443 1815 1815 9480 9484
subst 9443 1815 1779 9476 9485
mp 1816 9442 9486
intro 9487
= 1813 0
+ 9245 5776
= 9490 0
= 9490 5787
refl 9490
law 9493
subst 9492 9245 1105 9257 9494
subst 9491 9123 1663 9127 9495
subst 9491 1663 1663 9122 9496
+ 573 3121
+ 9245 5
= 9498 9499
spec 9269 1 9270
spec 9500 57 9501
subst 9489 9490 1663 9497 9502
= 1813 2132
refl 1813
law 9505
subst 9504 642 642 4063 9506
= 1813 4067
subst 9508 573 573 2258 9506
subst 9489 1813 1813 9507 9509
subst 9489 1813 1663 9503 9510
mp 1814 9488 9511
intro 9512
= 1811 0
* 232 1809
* 693 57
+ 9515 9516
= 9517 0
+ 1377 693
= 9519 0
= 1803 8052
refl 1803
law 9522
subst 9521 693 693 2686 9523
+ 0 693
= 9519 9525
= 0 1378
spec 3 1377 2087
refl 1378
law 9529
subst 9527 1378 1377 9528 9530
refl 9519
law 9532
subst 9526 1377 1378 9531 9533
subst 9520 1803 1803 9524 9534
subst 9520 1803 1805 2087 9535
+ 1377 9516
= 9537 7923
spec 59 693 2087
refl 9537
law 9540
subst 9538 9516 693 9539 9541
+ 0 9516
= 9517 9543
= 9515 539
refl 9515
law 9546
subst 9545 1809 1072 2087 9547
refl 9517
law 9549
subst 9544 9515 1377 9548 9550
subst 9518 9537 9519 9542 9551
subst 9518 9519 1805 9536 9552
* 693 6086
+ 9515 8033
= 9554 9555
* 693 551
* 693 8
* 232 9558
+ 9559 8033
= 9557 9560
all 9561
spec 557 693 2087
spec 9562 561 9563
spec 9556 57 9564
subst 9514 9517 1805 9553 9565
= 1811 8033
refl 1811
law 9568
subst 9567 693 693 2686 9569
subst 9514 1811 1805 9566 9570
mp 1812 9513 9571
intro 9572
= 1809 0
* 232 1807
* 693 1
+ 9575 9576
= 9577 0
+ 1071 9576
= 9579 6176
spec 52 693 2087
refl 9579
law 9582
subst 9580 9576 1 9581 9583
+ 0 9576
= 9577 9585
= 9575 539
refl 9575
law 9588
subst 9587 1807 741 2087 9589
refl 9577
law 9591
subst 9586 9575 1071 9590 9592
subst 9578 9579 1072 9584 9593
subst 9578 1072 1072 6907 9594
* 693 5870
+ 9575 8033
= 9596 9597
spec 9562 547 9563
spec 9598 1 9599
subst 9574 9577 1072 9595 9600
= 1809 8033
refl 1809
law 9603
subst 9602 561 561 2213 9604
subst 9574 1809 1072 9601 9605
mp 1810 9573 9606
intro 9607
= 1807 0
* 232 9516
+ 9610 9576
= 9611 0
+ 740 9576
= 9613 5781
refl 9613
law 9615
subst 9614 9576 1 9581 9616
= 9611 9585
= 9610 539
refl 9610
law 9620
subst 9619 9516 693 9539 9621
refl 9611
law 9623
subst 9618 9610 740 9622 9624
subst 9612 9613 741 9617 9625
subst 9612 741 741 6951 9626
* 693 3121
+ 9610 8033
= 9628 9629
spec 9562 57 9563
spec 9630 1 9631
subst 9609 9611 741 9627 9632
= 1807 8033
refl 1807
law 9635
subst 9634 547 547 2198 9636
subst 9609 1807 741 9633 9637
mp 1808 9608 9638
intro 9639
= 1803 0
* 232 1801
+ 9642 5776
= 9643 0
= 0 1805
refl 1805
law 9646
subst 9645 1805 1805 9647 9647
+ 1804 5776
+ 1804 0
= 9649 9650
refl 9649
law 9652
subst 9651 5776 57 5783 9653
= 9643 5787
= 9642 539
refl 9642
law 9657
subst 9656 1801 984 2087 9658
refl 9643
law 9660
subst 9655 9642 1804 9659 9661
subst 9644 9649 1805 9654 9662
subst 9644 1805 1805 9648 9663
+ 1378 6086
+ 9642 5
= 9665 9666
+ 1377 8
+ 9668 6086
+ 9642 11
= 9669 9670
all 9671
+ 9668 529
+ 1072 20
* 232 9674
+ 9675 11
= 9673 9676
all 9677
all 9678
spec 537 1072 2087
spec 9679 561 9680
spec 9672 1 9681
spec 9667 57 9682
subst 9641 9643 1805 9664 9683
= 1803 9525
subst 9685 1378 1378 9530 9523
subst 9641 1803 1803 9524 9686
subst 9641 1803 1805 9684 9687
mp 1806 9640 9688
intro 9689
= 1801 0
* 232 1799
+ 9692 5995
= 9693 0
= 0 984
refl 984
law 9696
subst 9695 984 984 9697 9697
+ 983 5995
+ 983 0
= 9699 9700
refl 9699
law 9702
subst 9701 5995 1 6005 9703
= 9693 6009
= 9692 539
refl 9692
law 9707
subst 9706 1799 752 2087 9708
refl 9693
law 9710
subst 9705 9692 983 9709 9711
subst 9694 9699 984 9704 9712
subst 9694 984 984 9698 9713
+ 1072 5870
+ 9692 5
= 9715 9716
+ 6236 5870
+ 9692 11
= 9718 9719
all 9720
spec 6247 547 6248
spec 9721 1 9722
spec 9717 1 9723
subst 9691 9693 984 9714 9724
= 1801 2660
refl 1801
law 9727
subst 9726 561 561 2213 9728
= 1801 7042
subst 9730 1072 1072 6168 9728
subst 9691 1801 1801 9729 9731
subst 9691 1801 984 9725 9732
mp 1802 9690 9733
intro 9734
= 1799 0
+ 5264 5995
= 9737 0
subst 5843 752 752 5846 5846
+ 751 5995
= 9740 5292
refl 9740
law 9742
subst 9741 5995 1 6005 9743
= 9737 6009
refl 9737
law 9746
subst 9745 5264 751 5301 9747
subst 9738 9740 752 9744 9748
subst 9738 752 752 9739 9749
+ 741 3121
+ 5264 5
= 9751 9752
spec 5314 1 5323
spec 9753 1 9754
subst 9736 9737 752 9750 9755
= 1799 2671
refl 1799
law 9758
subst 9757 547 547 2198 9759
= 1799 6026
subst 9761 741 741 2701 9759
subst 9736 1799 1799 9760 9762
subst 9736 1799 752 9756 9763
mp 1800 9735 9764
intro 9765
= 1797 0
+ 1779 6076
= 9768 0
+ 1663 1
* 232 9770
+ 9771 545
= 9772 0
+ 1775 232
= 9774 0
+ 7895 1
= 9776 0
subst 9527 1378 1378 9530 9530
= 1378 7923
subst 9779 1 1 2135 9530
= 9776 2
refl 9776
law 9782
subst 9781 7895 1377 7932 9783
subst 9777 1378 1378 9780 9784
subst 9777 1378 1378 9778 9785
spec 543 1663 2087
subst 9775 9776 1378 9786 9787
+ 1775 545
= 9789 8851
refl 9789
law 9791
subst 9790 545 232 3327 9792
= 9772 4030
= 9771 539
spec 3 1663 2087
refl 9771
law 9797
subst 9795 9770 1663 9796 9798
refl 9772
law 9800
subst 9794 9771 1775 9799 9801
subst 9773 9789 9774 9793 9802
subst 9773 9774 1378 9788 9803
+ 1779 7777
+ 9771 300
= 9805 9806
+ 7941 7777
+ 9771 11
= 9808 9809
all 9810
spec 7952 1 7953
spec 9811 57 9812
spec 9807 57 9813
subst 9769 9772 1378 9804 9814
= 1797 2632
refl 1797
law 9817
subst 9816 57 6076 6146 9818
= 1797 524
subst 9820 1779 1779 2600 9818
subst 9767 1797 9768 9819 9821
subst 9767 9768 1378 9815 9822
mp 1798 9766 9823
intro 9824
= 1795 0
* 232 1793
+ 9827 5776
= 9828 0
= 9828 5787
= 9827 539
refl 9827
law 9832
subst 9831 1793 1663 2087 9833
refl 9828
law 9835
subst 9830 9827 1775 9834 9836
subst 9829 8994 1779 8998 9837
subst 9829 1779 1779 8849 9838
+ 547 8950
+ 9827 5
= 9840 9841
+ 6051 8950
+ 9827 11
= 9843 9844
all 9845
spec 6061 1106 6062
spec 9846 1 9847
spec 9842 57 9848
subst 9826 9828 1779 9839 9849
subst 8000 1656 1656 8008 8013
= 1795 8015
subst 9852 547 547 2198 8013
subst 9826 1795 1795 9851 9853
subst 9826 1795 1779 9850 9854
mp 1796 9825 9855
intro 9856
= 1793 0
+ 6076 1106
= 9859 0
+ 1 735
* 232 9861
+ 9862 3178
= 9863 0
= 9863 6091
= 9862 539
spec 6 735 2087
refl 9862
law 9868
subst 9866 9861 735 9867 9869
refl 9863
law 9871
subst 9865 9862 1105 9870 9872
subst 9864 9248 1663 9252 9873
subst 9864 1663 1663 9122 9874
+ 6076 7814
+ 9862 300
= 9876 9877
+ 6106 7814
+ 9862 11
= 9879 9880
all 9881
spec 6117 735 6118
spec 9882 57 9883
spec 9878 1 9884
subst 9860 9863 1663 9875 9885
= 9859 6123
refl 9859
law 9888
subst 9887 1106 1106 2479 9889
+ 0 1106
= 1793 9891
refl 1793
law 9893
subst 9892 57 6076 6146 9894
subst 9858 9859 9859 9890 9895
subst 9858 9859 1663 9886 9896
mp 1794 9857 9897
intro 9898
= 1791 0
* 232 1785
+ 9901 2185
= 9902 0
+ 1787 547
= 9904 0
+ 1788 0
= 1789 9906
refl 1789
law 9908
subst 9907 547 547 2198 9909
= 9904 6026
= 0 1788
spec 3 1787 2087
refl 1788
law 9914
subst 9912 1788 1787 9913 9915
refl 9904
law 9917
subst 9911 1787 1788 9916 9918
subst 9905 1789 1789 9910 9919
subst 9905 1789 1783 2087 9920
+ 1787 2185
+ 1787 0
= 9922 9923
refl 9922
law 9925
subst 9924 2185 547 2186 9926
= 9902 6181
= 9901 539
refl 9901
law 9930
subst 9929 1785 1776 2087 9931
refl 9902
law 9933
subst 9928 9901 1787 9932 9934
subst 9903 9922 9904 9927 9935
subst 9903 9904 1783 9921 9936
* 547 8851
+ 9901 2098
= 9938 9939
spec 6200 1663 6201
spec 9940 57 9941
subst 9900 9902 1783 9937 9942
subst 2568 1779 1779 2600 2605
subst 9900 1791 1783 9943 9944
mp 1792 9899 9945
intro 9946
= 1789 0
* 232 1778
+ 9949 5995
= 9950 0
= 0 1783
refl 1783
law 9953
subst 9952 1783 1783 9954 9954
+ 1782 5995
+ 1782 0
= 9956 9957
refl 9956
law 9959
subst 9958 5995 1 6005 9960
= 9950 6009
= 9949 539
refl 9949
law 9964
subst 9963 1778 1779 2087 9965
refl 9950
law 9967
subst 9962 9949 1782 9966 9968
subst 9951 9956 1783 9961 9969
subst 9951 1783 1783 9955 9970
+ 1788 3121
+ 9949 5
= 9972 9973
+ 1787 8
+ 9975 3121
+ 9949 11
= 9976 9977
all 9978
+ 9975 529
+ 1776 20
* 232 9981
+ 9982 11
= 9980 9983
all 9984
all 9985
spec 537 1776 2087
spec 9986 57 9987
spec 9979 1 9988
spec 9974 1 9989
subst 9948 9950 1783 9971 9990
= 1789 6026
subst 9992 1788 1788 9915 9909
subst 9948 1789 1789 9910 9993
subst 9948 1789 1783 9991 9994
mp 1790 9947 9995
intro 9996
= 1785 0
* 232 1172
+ 9999 2185
= 10000 0
+ 1529 547
= 10002 0
= 1774 2438
refl 1774
law 10005
subst 10004 547 547 2198 10006
= 10002 6026
= 0 1530
spec 3 1529 2087
subst 10009 1530 1529 10010 2494
refl 10002
law 10012
subst 10008 1529 1530 10011 10013
subst 10003 1774 1774 10007 10014
subst 10003 1774 1776 2087 10015
+ 1529 2185
= 10017 8950
refl 10017
law 10019
subst 10018 2185 547 2186 10020
= 10000 6181
= 9999 539
refl 9999
law 10024
subst 10023 1172 1106 2087 10025
refl 10000
law 10027
subst 10022 9999 1529 10026 10028
subst 10001 10017 10002 10021 10029
subst 10001 10002 1776 10016 10030
* 547 7814
+ 9999 2098
= 10032 10033
spec 6200 735 6201
spec 10034 57 10035
subst 9998 10000 1776 10031 10036
subst 2577 1663 1663 2585 2590
subst 9998 1785 1776 10037 10038
mp 1786 9997 10039
intro 10040
= 1781 0
* 232 1774
+ 10043 545
= 10044 0
+ 1787 232
= 10046 0
+ 9949 1
= 10048 0
= 1783 9957
subst 10050 1 1 2135 9954
= 10048 2
refl 10048
law 10053
subst 10052 9949 1782 9966 10054
subst 10049 1783 1783 10051 10055
subst 10049 1783 1783 9955 10056
spec 543 1776 2087
subst 10047 10048 1783 10057 10058
+ 1787 545
= 10060 9923
refl 10060
law 10062
subst 10061 545 232 3327 10063
= 10044 4030
= 10043 539
refl 10043
law 10067
subst 10066 1774 1776 2087 10068
refl 10044
law 10070
subst 10065 10043 1787 10069 10071
subst 10045 10060 10046 10064 10072
subst 10045 10046 1783 10059 10073
+ 1622 5870
+ 10043 300
= 10075 10076
+ 1533 8
+ 10078 5870
+ 10043 11
= 10079 10080
all 10081
+ 10078 529
+ 1530 20
* 232 10084
+ 10085 11
= 10083 10086
all 10087
all 10088
spec 537 1530 2087
spec 10089 547 10090
spec 10082 57 10091
spec 10077 57 10092
subst 10042 10044 1783 10074 10093
= 1781 2542
refl 1781
law 10096
subst 10095 651 651 5837 10097
= 1781 5841
subst 10099 1622 1622 2509 10097
subst 10042 1781 1781 10098 10100
subst 10042 1781 1783 10094 10101
mp 1784 10041 10102
intro 10103
= 1778 0
+ 1776 6076
= 10106 0
+ 9771 5776
= 10108 0
= 10108 5787
refl 10108
law 10111
subst 10110 9771 1775 9799 10112
subst 10109 8994 1779 8998 10113
subst 10109 1779 1779 8849 10114
+ 1776 7777
+ 9771 5
= 10116 10117
spec 9811 1 9812
spec 10118 57 10119
subst 10107 10108 1779 10115 10120
subst 2571 57 6076 6146 2573
= 1778 524
subst 10123 1776 1776 9036 2573
subst 10105 1778 10106 10122 10124
subst 10105 10106 1779 10121 10125
mp 1780 10104 10126
intro 10127
= 1774 0
+ 8846 5995
= 10130 0
subst 9033 1776 1776 9036 9036
+ 1775 5995
= 10133 8851
refl 10133
law 10135
subst 10134 5995 1 6005 10136
= 10130 6009
refl 10130
law 10139
subst 10138 8846 1775 8860 10140
subst 10131 10133 1776 10137 10141
subst 10131 1776 1776 10132 10142
spec 9007 1 9008
subst 10129 10130 1776 10143 10144
= 1774 6026
subst 10146 1530 1530 2494 10006
subst 10129 1774 1774 10007 10147
subst 10129 1774 1776 10145 10148
mp 1777 10128 10149
intro 10150
= 11 706
imp 10152 89
all 10153
imp 10154 89
imp 1766 89
imp 10155 10156
imp 237 10157
all 10158
s 1622
+ 10160 0
* 712 712
= 10161 10162
imp 10163 89
all 10164
imp 10165 89
= 10161 312
imp 10167 89
all 10168
imp 10169 89
imp 209 10156
imp 237 10171
all 10172
imp 10173 1773
imp 10170 10174
imp 1762 10175
spec 522 1622 2087
spec 10176 706 10177
+ 232 1649
= 10179 1622
spec 1760 1649 2087
= 10179 0
subst 1767 1622 1622 2512 2509
= 1653 2178
= 1649 0
+ 1644 0
= 1648 10186
refl 1648
law 10188
subst 10187 57 57 2104 10189
= 1649 524
= 1643 0
= 1646 2098
= 1613 0
= 1640 8421
refl 1640
law 10196
subst 10195 57 57 2104 10197
= 1613 524
= 673 0
= 1638 2098
= 670 0
= 669 2132
refl 669
law 10204
subst 10203 57 57 2104 10205
= 670 524
subst 10207 572 573 2256 9281
subst 10202 669 669 10206 10208
subst 10202 669 670 2087 10209
refl 1638
law 10211
subst 10201 670 670 10210 10212
* 0 670
= 673 10214
refl 673
law 10216
subst 10215 232 547 2087 10217
subst 10200 1638 1638 10213 10218
subst 10200 1638 674 2087 10219
refl 1613
law 10221
subst 10199 673 674 10220 10222
subst 10194 1640 1640 10198 10223
subst 10194 1640 1613 2087 10224
refl 1646
law 10226
subst 10193 1613 1613 10225 10227
* 0 1613
= 1643 10229
refl 1643
law 10231
subst 10230 232 547 2087 10232
subst 10192 1646 1646 10228 10233
subst 10192 1646 1644 2087 10234
refl 1649
law 10236
subst 10191 1643 1644 10235 10237
subst 10185 1648 1648 10190 10238
subst 10185 1648 1649 2087 10239
refl 1653
law 10241
subst 10184 1649 1649 10240 10242
+ 0 1649
= 10179 10244
refl 10179
law 10246
subst 10245 232 547 2087 10247
subst 10182 1653 1653 10243 10248
subst 10182 1653 1622 2087 10249
subst 10182 1622 1622 10183 10250
mp 10180 10181 10251
intro 10252
mp 1762 10178 10253
+ 10160 659
= 10255 10162
spec 10164 659 2087
= 10255 0
= 0 10162
= 10162 0
* 710 712
* 710 0
= 10261 10262
s 704
= 10264 0
spec 525 704 2087
subst 10265 708 710 2087 10266
subst 4493 706 704 2087 4495
subst 4467 10264 710 10267 10268
refl 10261
law 10270
subst 10263 712 710 10269 10271
* 0 712
= 10162 10273
refl 10162
law 10275
subst 10274 712 710 10269 10276
subst 10260 10261 1681 10272 10277
subst 10260 1681 1520 2087 10278
subst 10259 10162 1520 10279 10276
+ 1660 659
+ 1660 0
= 10281 10282
refl 10281
law 10284
subst 10283 659 657 2087 10285
+ 0 659
= 10255 10287
= 10160 0
spec 525 1622 2087
subst 10289 1658 1660 2087 10290
= 10160 198
refl 10160
law 10293
subst 10292 1622 1622 2512 10294
subst 10289 10160 1660 10291 10295
refl 10255
law 10297
subst 10288 10160 1660 10296 10298
subst 10258 10281 1669 10286 10299
subst 10258 1669 1520 2087 10300
subst 10258 1520 10162 10280 10301
mp 10256 10257 10302
intro 10303
mp 10166 10254 10304
= 11 695
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
+ 701 0
= 10311 8
imp 10312 89
all 10313
imp 10314 89
= 11 701
imp 10316 89
all 10317
imp 10318 89
imp 10319 89
= 2871 8
imp 10321 89
all 10322
imp 10323 89
= 2871 653
imp 10325 89
all 10326
imp 10327 89
= 3538 706
imp 10329 89
all 10330
imp 10331 89
imp 10324 6368
imp 10332 10333
spec 8361 706 8362
spec 10334 653 10335
+ 659 653
= 10337 706
spec 10330 653 2087
= 10337 0
subst 1969 706 704 2087 4199
+ 657 653
= 10342 6770
refl 10342
law 10344
subst 10343 653 651 2087 10345
= 10337 2322
refl 10337
law 10348
subst 10347 659 657 8375 10349
subst 10340 10342 1685 10346 10350
subst 10340 1685 704 2087 10351
subst 10340 704 706 10341 10352
mp 10338 10339 10353
intro 10354
mp 10332 10336 10355
* 706 0
= 10357 653
imp 10358 89
all 10359
imp 10360 89
= 10357 8
imp 10362 89
all 10363
imp 10364 89
imp 197 10324
imp 10365 10366
spec 454 706 2087
spec 10367 653 10368
* 706 710
+ 10370 653
= 10357 10371
imp 10372 89
all 10373
imp 10374 89
= 10357 10370
imp 10376 89
all 10377
imp 10378 89
+ 10370 8
= 10357 10380
imp 10381 89
all 10382
imp 10383 89
imp 10384 10365
imp 10379 10385
= 10357 20
imp 10387 89
all 10388
imp 10389 89
= 10357 21
imp 10391 89
all 10392
imp 10393 89
imp 10394 10365
imp 10390 10395
all 10396
spec 858 706 2087
spec 10397 10370 10398
spec 10386 653 10399
= 10370 10370
spec 10377 710 2087
refl 10370
law 10403
mp 10401 10402 10404
intro 10405
mp 10379 10400 10406
= 0 10371
= 10371 0
+ 678 653
+ 678 0
= 10410 10411
refl 10410
law 10413
subst 10412 653 651 2087 10414
= 10371 2322
= 10370 0
* 704 0
= 1695 10418
refl 1695
law 10420
subst 10419 710 710 6810 10421
= 10370 6814
subst 10423 706 704 2087 10404
subst 10417 1695 1695 10422 10424
subst 10417 1695 678 2087 10425
refl 10371
law 10427
subst 10416 10370 678 10426 10428
subst 10409 10410 1699 10415 10429
subst 10409 1699 1622 2087 10430
subst 10408 10371 1622 10431 10428
subst 2426 1622 10371 10432 2512
subst 1766 0 706 2087 2087
subst 10365 1622 10371 10433 10434
mp 10375 10407 10435
mp 10361 10369 10436
mp 8386 10437 8449
mp 10328 10356 10438
mp 8347 8348 10439
intro 10440
spec 218 706 3814
mp 10155 10442 2087
mp 10324 10443 2087
mp 1969 10441 10444
intro 10445
spec 225 701 5131
mp 10320 10447 2087
mp 10324 10446 10448
mp 89 2087 10449
intro 10450
= 0 701
= 10311 664
imp 10453 89
all 10454
imp 10455 89
= 3830 701
imp 10457 89
all 10458
imp 10459 89
imp 10315 8083
imp 10460 10461
spec 8102 701 8103
spec 10462 664 10463
+ 690 232
= 10465 701
spec 10458 232 2087
= 10465 0
subst 10452 701 699 2087 4194
+ 565 232
= 10470 2156
refl 10470
law 10472
subst 10471 232 547 2087 10473
= 10465 4656
refl 10465
law 10476
subst 10475 690 565 8117 10477
subst 10468 10470 860 10474 10478
subst 10468 860 699 2087 10479
subst 10468 699 701 10469 10480
mp 10466 10467 10481
intro 10482
mp 10460 10464 10483
* 701 0
= 10485 664
imp 10486 89
all 10487
imp 10488 89
= 10485 8
imp 10490 89
all 10491
imp 10492 89
imp 197 10315
imp 10493 10494
spec 454 701 2087
spec 10495 664 10496
* 701 715
+ 10498 664
= 10485 10499
imp 10500 89
all 10501
imp 10502 89
= 10485 10498
imp 10504 89
all 10505
imp 10506 89
+ 10498 8
= 10485 10508
imp 10509 89
all 10510
imp 10511 89
imp 10512 10493
imp 10507 10513
= 10485 20
imp 10515 89
all 10516
imp 10517 89
= 10485 21
imp 10519 89
all 10520
imp 10521 89
imp 10522 10493
imp 10518 10523
all 10524
spec 858 701 2087
spec 10525 10498 10526
spec 10514 664 10527
= 10498 10498
spec 10505 715 2087
refl 10498
law 10531
mp 10529 10530 10532
intro 10533
mp 10507 10528 10534
= 0 10499
= 10499 0
+ 613 664
= 10538 2112
refl 10538
law 10540
subst 10539 664 662 2087 10541
= 10499 8187
= 10498 0
* 699 0
= 1333 10545
= 715 0
= 714 6759
refl 714
law 10549
subst 10548 57 57 2104 10550
= 715 524
refl 715
law 10553
subst 10552 709 710 6807 10554
subst 10547 714 714 10551 10555
subst 10547 714 715 2087 10556
refl 1333
law 10558
subst 10546 715 715 10557 10559
* 0 715
= 10498 10561
subst 10562 701 699 2087 10532
subst 10544 1333 1333 10560 10563
subst 10544 1333 613 2087 10564
refl 10499
law 10566
subst 10543 10498 613 10565 10567
subst 10537 10538 1703 10542 10568
subst 10537 1703 1622 2087 10569
subst 10536 10499 1622 10570 10567
subst 2426 1622 10499 10571 2512
subst 1766 0 701 2087 2087
subst 10493 1622 10499 10572 10573
mp 10503 10535 10574
mp 10489 10497 10575
mp 8128 10576 8213
mp 10456 10484 10577
mp 8088 8089 10578
intro 10579
spec 218 701 3814
mp 10319 10581 2087
mp 10315 10582 2087
mp 10452 10580 10583
mp 89 2087 10584
intro 10585
mp 10320 10451 10586
intro 10587
dne 10588
intro 10589
spec 225 695 5131
mp 10310 10591 2087
mp 10315 10590 10592
mp 89 2087 10593
intro 10594
imp 7971 89
+ 695 0
= 10597 8
imp 10598 89
all 10599
imp 10600 89
= 0 695
= 10597 232
imp 10603 89
all 10604
imp 10605 89
= 3053 695
imp 10607 89
all 10608
imp 10609 89
imp 10601 4521
imp 10610 10611
spec 4530 695 4531
spec 10612 232 10613
+ 644 659
= 10615 695
spec 10608 659 2087
= 10615 0
subst 10602 695 693 2087 4189
+ 642 659
= 10620 3093
refl 10620
law 10622
subst 10621 659 657 2087 10623
= 10615 10287
refl 10615
law 10626
subst 10625 644 642 6520 10627
subst 10618 10620 1574 10624 10628
subst 10618 1574 693 2087 10629
subst 10618 693 695 10619 10630
mp 10616 10617 10631
intro 10632
mp 10610 10614 10633
* 695 0
= 10635 232
imp 10636 89
all 10637
imp 10638 89
= 10635 8
imp 10640 89
all 10641
imp 10642 89
imp 197 10601
imp 10643 10644
spec 454 695 2087
spec 10645 232 10646
* 695 726
+ 10648 232
= 10635 10649
imp 10650 89
all 10651
imp 10652 89
= 10635 10648
imp 10654 89
all 10655
imp 10656 89
+ 10648 8
= 10635 10658
imp 10659 89
all 10660
imp 10661 89
imp 10662 10643
imp 10657 10663
= 10635 20
imp 10665 89
all 10666
imp 10667 89
= 10635 21
imp 10669 89
all 10670
imp 10671 89
imp 10672 10643
imp 10668 10673
all 10674
spec 858 695 2087
spec 10675 10648 10676
spec 10664 232 10677
= 10648 10648
spec 10655 726 2087
refl 10648
law 10681
mp 10679 10680 10682
intro 10683
mp 10657 10678 10684
= 0 10649
= 10649 0
+ 1649 232
+ 1649 0
= 10688 10689
refl 10688
law 10691
subst 10690 232 547 2087 10692
= 10649 4656
= 10648 0
= 1711 8033
= 726 0
= 725 7459
refl 725
law 10699
subst 10698 57 57 2104 10700
= 726 524
subst 10702 720 721 8553 9203
subst 10697 725 725 10701 10703
subst 10697 725 726 2087 10704
refl 1711
law 10706
subst 10696 726 726 10705 10707
* 0 726
= 10648 10709
subst 10710 695 693 2087 10682
subst 10695 1711 1711 10708 10711
subst 10695 1711 1649 2087 10712
refl 10649
law 10714
subst 10694 10648 1649 10713 10715
subst 10687 10688 1713 10693 10716
subst 10687 1713 1622 2087 10717
subst 10686 10649 1622 10718 10715
subst 2426 1622 10649 10719 2512
subst 1766 0 695 2087 2087
subst 10643 1622 10649 10720 10721
mp 10653 10685 10722
mp 10639 10647 10723
mp 4537 10724 4670
mp 10606 10634 10725
mp 4512 4513 10726
intro 10727
spec 218 695 3814
mp 10309 10729 2087
mp 10601 10730 2087
mp 10602 10728 10731
intro 10732
spec 225 690 5131
mp 10596 10734 2087
mp 10601 10733 10735
mp 89 2087 10736
intro 10737
= 3830 57
imp 10739 89
all 10740
imp 10741 89
= 233 690
imp 10743 89
all 10744
imp 10745 89
imp 8083 237
imp 10746 10747
spec 3138 690 3139
spec 10748 57 10749
+ 232 659
= 10751 690
spec 10744 659 2087
= 10751 0
+ 547 659
= 10755 2178
refl 10755
law 10757
subst 10756 659 657 2087 10758
= 10751 10287
refl 10751
law 10761
subst 10760 232 547 5588 10762
subst 10754 10755 1359 10759 10763
subst 10754 1359 565 2087 10764
subst 10754 565 690 8110 10765
mp 10752 10753 10766
intro 10767
mp 10746 10750 10768
= 8129 57
imp 10770 89
all 10771
imp 10772 89
spec 8139 57 8140
* 690 735
+ 10775 57
= 8129 10776
imp 10777 89
all 10778
imp 10779 89
= 8129 10775
imp 10781 89
all 10782
imp 10783 89
+ 10775 8
= 8129 10785
imp 10786 89
all 10787
imp 10788 89
imp 10789 8137
imp 10784 10790
spec 8169 10775 8170
spec 10791 57 10792
= 10775 10775
spec 10782 735 2087
refl 10775
law 10796
mp 10794 10795 10797
intro 10798
mp 10784 10793 10799
= 0 10776
= 10776 0
= 10776 524
= 10775 0
= 1719 8191
refl 1719
law 10806
subst 10805 735 735 2467 10807
= 10775 2471
subst 10809 690 565 2087 10797
subst 10804 1719 1719 10808 10810
subst 10804 1719 1534 2087 10811
refl 10776
law 10813
subst 10803 10775 1534 10812 10814
subst 10802 1621 1621 2431 10815
subst 10802 1621 1622 2087 10816
subst 10801 10776 1622 10817 10814
subst 2426 1622 10776 10818 2512
subst 1766 0 690 2087 2087
subst 8137 1622 10776 10819 10820
mp 10780 10800 10821
mp 10773 10774 10822
mp 5597 10823 5656
mp 10742 10769 10824
mp 3439 3440 10825
intro 10826
mp 8084 10827 8220
intro 10828
mp 8083 10829 8224
mp 89 2087 10830
intro 10831
= 2993 648
imp 10833 89
all 10834
imp 10835 89
spec 186 648 2087
= 2932 648
imp 10838 89
all 10839
imp 10840 89
= 2993 664
imp 10842 89
all 10843
imp 10844 89
imp 8232 6359
imp 10845 10846
= 2993 20
imp 10848 89
all 10849
imp 10850 89
imp 113 6359
imp 10851 10852
all 10853
spec 130 653 2087
spec 10854 664 10855
spec 10847 648 10856
+ 653 232
= 10858 664
spec 10843 232 2087
= 10858 0
+ 651 232
= 10862 3033
refl 10862
law 10864
subst 10863 232 547 2087 10865
= 10858 4656
refl 10858
law 10868
subst 10867 653 651 5398 10869
subst 10861 10862 941 10866 10870
subst 10861 941 662 2087 10871
subst 10861 662 664 8241 10872
mp 10859 10860 10873
intro 10874
mp 10845 10857 10875
= 648 1
imp 10877 89
= 8254 648
imp 10879 89
all 10880
imp 10881 89
spec 8264 648 8265
* 664 746
+ 10884 648
= 8254 10885
imp 10886 89
all 10887
imp 10888 89
= 8254 10884
imp 10890 89
all 10891
imp 10892 89
+ 10884 8
= 8254 10894
imp 10895 89
all 10896
imp 10897 89
imp 10898 8262
imp 10893 10899
spec 8294 10884 8295
spec 10900 648 10901
= 10884 10884
spec 10891 746 2087
refl 10884
law 10905
mp 10903 10904 10906
intro 10907
mp 10893 10902 10908
= 0 10885
= 10885 0
+ 1724 648
+ 1724 0
= 10912 10913
refl 10912
law 10915
subst 10914 648 561 2087 10916
= 10885 4465
= 10884 0
= 1726 6313
refl 1726
law 10921
subst 10920 746 746 2785 10922
= 10884 2789
subst 10924 664 662 2087 10906
subst 10919 1726 1726 10923 10925
subst 10919 1726 1724 2087 10926
refl 10885
law 10928
subst 10918 10884 1724 10927 10929
subst 10911 10912 1728 10917 10930
subst 10911 1728 1622 2087 10931
subst 10910 10885 1622 10932 10929
subst 2426 1622 10885 10933 2512
subst 1766 0 664 2087 2087
subst 8262 1622 10885 10934 10935
mp 10889 10909 10936
mp 10882 10883 10937
nz 644
law 10939
mp 10878 10938 10940
mp 10841 10876 10941
mp 10836 10837 10942
intro 10943
mp 1986 10944 8336
mp 89 2087 10945
intro 10946
mp 8079 10832 10947
intro 10948
dne 10949
mp 89 2087 10950
intro 10951
mp 10596 10738 10952
intro 10953
dne 10954
mp 89 2087 10955
intro 10956
mp 10310 10595 10957
intro 10958
dne 10959
intro 10960
mp 8232 10961 8340
mp 89 2087 10962
intro 10963
* 659 763
+ 10965 653
= 6402 10966
imp 10967 89
all 10968
imp 10969 89
= 6402 10965
imp 10971 89
all 10972
imp 10973 89
+ 10965 8
= 6402 10975
imp 10976 89
all 10977
imp 10978 89
imp 10979 6410
imp 10974 10980
spec 6442 10965 6443
spec 10981 653 10982
= 10965 10965
spec 10972 763 2087
refl 10965
law 10986
mp 10984 10985 10987
intro 10988
mp 10974 10983 10989
= 0 10966
= 10966 0
= 10966 2322
= 10965 0
= 1736 6458
= 763 0
+ 763 1
spec 3 763 2087
= 10997 8711
refl 10997
law 11000
subst 10999 1 1 2135 11001
= 763 2
subst 11003 762 763 8758 5274
subst 10996 10997 10997 11002 11004
subst 10996 10997 763 10998 11005
refl 1736
law 11007
subst 10995 763 763 11006 11008
* 0 763
= 10965 11010
subst 11011 659 657 2087 10987
subst 10994 1736 1736 11009 11012
subst 10994 1736 678 2087 11013
refl 10966
law 11015
subst 10993 10965 678 11014 11016
subst 10992 10410 1699 10415 11017
subst 10992 1699 1622 2087 11018
subst 10991 10966 1622 11019 11016
subst 2426 1622 10966 11020 2512
subst 1766 0 659 2087 2087
subst 6410 1622 10966 11021 11022
mp 10970 10990 11023
mp 8390 8391 11024
mp 8386 11025 8449
mp 8347 8384 11026
mp 8347 8348 11027
intro 11028
mp 6369 11029 6484
intro 11030
mp 6368 11031 6488
mp 89 2087 11032
intro 11033
* 653 874
+ 11035 232
= 6530 11036
imp 11037 89
all 11038
imp 11039 89
= 6530 11035
imp 11041 89
all 11042
imp 11043 89
+ 11035 8
= 6530 11045
imp 11046 89
all 11047
imp 11048 89
imp 11049 6538
imp 11044 11050
spec 6570 11035 6571
spec 11051 232 11052
= 11035 11035
spec 11042 874 2087
refl 11035
law 11056
mp 11054 11055 11057
intro 11058
mp 11044 11053 11059
= 0 11036
= 11036 0
= 11036 4656
= 11035 0
= 1740 5391
= 874 0
+ 977 0
= 1012 11067
refl 1012
law 11069
subst 11068 57 57 2104 11070
= 874 524
= 873 0
= 979 2098
refl 979
law 11075
subst 11074 715 715 10557 11076
= 873 10561
refl 873
law 11079
subst 11078 232 547 2087 11080
subst 11073 979 979 11077 11081
subst 11073 979 977 2087 11082
refl 874
law 11084
subst 11072 873 977 11083 11085
subst 11066 1012 1012 11071 11086
subst 11066 1012 874 2087 11087
refl 1740
law 11089
subst 11065 874 874 11088 11090
* 0 874
= 11035 11092
subst 11093 653 651 2087 11057
subst 11064 1740 1740 11091 11094
subst 11064 1740 1649 2087 11095
refl 11036
law 11097
subst 11063 11035 1649 11096 11098
subst 11062 10688 1713 10693 11099
subst 11062 1713 1622 2087 11100
subst 11061 11036 1622 11101 11098
subst 2426 1622 11036 11102 2512
subst 1766 0 653 2087 2087
subst 6538 1622 11036 11103 11104
mp 11040 11060 11105
mp 6534 6542 11106
mp 4537 11107 4670
mp 6495 6529 11108
mp 4512 4513 11109
intro 11110
mp 2001 11111 6617
mp 89 2087 11112
intro 11113
mp 6364 11034 11114
intro 11115
dne 11116
intro 11117
mp 6359 11118 6626
mp 89 2087 11119
intro 11120
* 648 1106
+ 11122 57
= 5478 11123
imp 11124 89
all 11125
imp 11126 89
= 5478 11122
imp 11128 89
all 11129
imp 11130 89
+ 11122 8
= 5478 11132
imp 11133 89
all 11134
imp 11135 89
imp 11136 5486
imp 11131 11137
spec 5517 11122 5518
spec 11138 57 11139
= 11122 11122
spec 11129 1106 2087
refl 11122
law 11143
mp 11141 11142 11144
intro 11145
mp 11131 11140 11146
= 0 11123
= 11123 0
= 11123 524
= 11122 0
= 1744 5535
refl 1744
law 11153
subst 11152 1106 1106 2482 11154
= 11122 2486
subst 11156 648 561 2087 11144
subst 11151 1744 1744 11155 11157
subst 11151 1744 1534 2087 11158
refl 11123
law 11160
subst 11150 11122 1534 11159 11161
subst 11149 1621 1621 2431 11162
subst 11149 1621 1622 2087 11163
subst 11148 11123 1622 11164 11161
subst 2426 1622 11123 11165 2512
subst 1766 0 648 2087 2087
subst 5486 1622 11123 11166 11167
mp 11127 11147 11168
mp 6664 6665 11169
mp 5597 11170 5656
mp 6633 6660 11171
mp 3439 3440 11172
intro 11173
mp 5438 11174 5562
intro 11175
mp 5437 11176 5566
mp 89 2087 11177
intro 11178
* 644 1749
+ 11180 232
= 4538 11181
imp 11182 89
all 11183
imp 11184 89
= 4538 11180
imp 11186 89
all 11187
imp 11188 89
+ 11180 8
= 4538 11190
imp 11191 89
all 11192
imp 11193 89
imp 11194 4546
imp 11189 11195
spec 4577 11180 4578
spec 11196 232 11197
= 11180 11180
spec 11187 1749 2087
refl 11180
law 11201
mp 11199 11200 11202
intro 11203
mp 11189 11198 11204
= 0 11181
= 11181 0
= 11181 4656
= 11180 0
= 1757 5634
= 1749 0
+ 870 0
= 1748 11212
refl 1748
law 11214
subst 11213 57 57 2104 11215
= 1749 524
= 869 0
= 1746 2098
refl 1746
law 11220
subst 11219 763 763 11006 11221
= 869 11010
refl 869
law 11224
subst 11223 232 547 2087 11225
subst 11218 1746 1746 11222 11226
subst 11218 1746 870 2087 11227
refl 1749
law 11229
subst 11217 869 870 11228 11230
subst 11211 1748 1748 11216 11231
subst 11211 1748 1749 2087 11232
refl 1757
law 11234
subst 11210 1749 1749 11233 11235
* 0 1749
= 11180 11237
subst 11238 644 642 2087 11202
subst 11209 1757 1757 11236 11239
subst 11209 1757 1649 2087 11240
refl 11181
law 11242
subst 11208 11180 1649 11241 11243
subst 11207 10688 1713 10693 11244
subst 11207 1713 1622 2087 11245
subst 11206 11181 1622 11246 11243
subst 2426 1622 11181 11247 2512
subst 1766 0 644 2087 2087
subst 4546 1622 11181 11248 11249
mp 11185 11205 11250
mp 4542 4550 11251
mp 4537 11252 4670
mp 4512 8672 11253
mp 4512 4513 11254
intro 11255
mp 2016 11256 5661
intro 11257
mp 4521 11258 5665
mp 89 2087 11259
intro 11260
= 539 1622
imp 11262 89
all 11263
imp 11264 89
= 539 1533
imp 11266 89
all 11267
imp 11268 89
= 539 10078
imp 11270 89
all 11271
imp 11272 89
imp 11273 3799
imp 11269 11274
spec 5716 1533 5717
spec 11275 57 11276
= 1533 1533
spec 11267 1530 2087
mp 11278 11279 2504
intro 11280
mp 11269 11277 11281
subst 2426 1622 1622 10183 2512
subst 1766 0 232 2087 2087
subst 3799 1622 1622 11283 11284
mp 11265 11282 11285
mp 5684 5688 11286
mp 5597 11287 5656
mp 3439 5680 11288
mp 3439 3440 11289
intro 11290
mp 2031 11291 3817
mp 89 2087 11292
intro 11293
mp 5570 11261 11294
intro 11295
dne 11296
mp 89 2087 11297
intro 11298
mp 5433 11179 11299
intro 11300
dne 11301
mp 89 2087 11302
intro 11303
mp 6355 11121 11304
intro 11305
dne 11306
mp 89 2087 11307
intro 11308
mp 8228 10964 11309
intro 11310
dne 11311
intro 11312
intro 11313
intro 11314
gen 11315
mp 10159 10305 11316
mp 1773 10151 11317
intro 11318
= 1757 0
* 232 1753
+ 11321 6982
= 11322 0
+ 677 642
= 11324 0
= 1755 10411
refl 1755
law 11327
subst 11326 642 642 4063 11328
= 11324 4067
= 0 678
spec 3 677 2087
refl 678
law 11333
subst 11331 678 677 11332 11334
refl 11324
law 11336
subst 11330 677 678 11335 11337
subst 11325 1755 1755 11329 11338
subst 11325 1755 1649 2087 11339
+ 677 6982
+ 677 0
= 11341 11342
refl 11341
law 11344
subst 11343 6982 642 7003 11345
= 11322 7007
= 11321 539
refl 11321
law 11349
subst 11348 1753 674 2087 11350
refl 11322
law 11352
subst 11347 11321 677 11351 11353
subst 11323 11341 11324 11346 11354
subst 11323 11324 1649 11340 11355
+ 869 0
* 642 11357
+ 11321 5634
= 11358 11359
spec 6933 763 6934
spec 11360 57 11361
subst 11320 11322 1649 11356 11362
subst 11210 1749 1749 11230 11235
subst 11320 1757 1649 11363 11364
mp 1758 11319 11365
intro 11366
= 1755 0
* 232 1640
+ 11369 5776
= 11370 0
= 0 1649
subst 11372 1649 1649 10237 10237
+ 1643 5776
+ 1643 0
= 11374 11375
refl 11374
law 11377
subst 11376 5776 57 5783 11378
= 11370 5787
= 11369 539
refl 11369
law 11382
subst 11381 1640 1613 2087 11383
refl 11370
law 11385
subst 11380 11369 1643 11384 11386
subst 11371 11374 1649 11379 11387
subst 11371 1649 1649 11373 11388
+ 678 3121
+ 11369 5
= 11390 11391
+ 677 8
+ 11393 3121
+ 11369 11
= 11394 11395
all 11396
+ 11393 529
+ 674 20
* 232 11399
+ 11400 11
= 11398 11401
all 11402
all 11403
spec 537 674 2087
spec 11404 57 11405
spec 11397 1 11406
spec 11392 57 11407
subst 11368 11370 1649 11389 11408
= 1755 4067
subst 11410 678 678 11334 11328
subst 11368 1755 1755 11329 11411
subst 11368 1755 1649 11409 11412
mp 1756 11367 11413
intro 11414
= 1753 0
+ 8897 6894
= 11417 0
= 674 0
+ 674 1
spec 3 674 2087
= 11420 8421
refl 11420
law 11423
subst 11422 1 1 2135 11424
= 674 2
subst 11426 673 674 8911 8910
subst 11419 11420 11420 11425 11427
subst 11419 11420 674 11421 11428
+ 673 6894
= 11430 8918
refl 11430
law 11432
subst 11431 6894 1 6910 11433
= 11417 6914
refl 11417
law 11436
subst 11435 8897 673 8927 11437
subst 11418 11430 674 11434 11438
subst 11418 674 674 11429 11439
spec 8935 1 8936
subst 11416 11417 674 11440 11441
= 1753 5634
refl 1753
law 11444
subst 11443 763 763 5274 11445
subst 11416 1753 674 11442 11446
mp 1754 11415 11447
intro 11448
= 1751 0
* 232 1456
+ 11451 6982
= 11452 0
+ 793 642
= 11454 0
= 1730 9072
refl 1730
law 11457
subst 11456 642 642 4063 11458
= 11454 4067
refl 11454
law 11461
subst 11460 793 794 9082 11462
subst 11455 1730 1730 11459 11463
subst 11455 1730 670 2087 11464
+ 793 6982
= 11466 9089
refl 11466
law 11468
subst 11467 6982 642 7003 11469
= 11452 7007
= 11451 539
refl 11451
law 11473
subst 11472 1456 726 2087 11474
refl 11452
law 11476
subst 11471 11451 793 11475 11477
subst 11453 11466 11454 11470 11478
subst 11453 11454 670 11465 11479
* 642 5914
+ 11451 5634
= 11481 11482
spec 6933 651 6934
spec 11483 57 11484
subst 11450 11452 670 11480 11485
= 1751 5634
refl 1751
law 11488
subst 11487 704 704 4070 11489
subst 11450 1751 670 11486 11490
mp 1752 11449 11491
intro 11492
= 1748 0
+ 870 6076
= 11495 0
* 232 10997
+ 11497 5776
= 11498 0
= 0 1749
subst 11500 1749 1749 11230 11230
+ 869 5776
= 11502 11357
refl 11502
law 11504
subst 11503 5776 57 5783 11505
= 11498 5787
= 11497 539
refl 11497
law 11509
subst 11508 10997 763 10998 11510
refl 11498
law 11512
subst 11507 11497 869 11511 11513
subst 11499 11502 1749 11506 11514
subst 11499 1749 1749 11501 11515
+ 870 7777
+ 11497 5
= 11517 11518
+ 869 8
+ 11520 7777
+ 11497 11
= 11521 11522
all 11523
+ 11520 529
+ 763 20
* 232 11526
+ 11527 11
= 11525 11528
all 11529
all 11530
spec 537 763 2087
spec 11531 1 11532
spec 11524 1 11533
spec 11519 57 11534
subst 11496 11498 1749 11516 11535
subst 11213 57 6076 6146 11215
= 1748 524
refl 870
law 11539
subst 11538 870 870 11540 11215
subst 11494 1748 11495 11537 11541
subst 11494 11495 1749 11536 11542
mp 1750 11493 11543
intro 11544
= 1746 0
* 232 866
* 547 1
+ 11547 11548
= 11549 0
= 870 0
+ 870 1
spec 3 870 2087
= 11552 11212
refl 11552
law 11555
subst 11554 1 1 2135 11556
= 870 2
= 0 870
spec 3 869 2087
subst 11559 870 869 11560 11540
subst 11558 869 870 11561 11540
subst 11551 11552 11552 11557 11562
subst 11551 11552 870 11553 11563
+ 869 11548
= 11565 11357
spec 52 547 2087
refl 11565
law 11568
subst 11566 11548 1 11567 11569
+ 0 11548
= 11549 11571
= 11547 539
refl 11547
law 11574
subst 11573 866 763 2087 11575
refl 11549
law 11577
subst 11572 11547 869 11576 11578
subst 11550 11565 870 11570 11579
subst 11550 870 870 11564 11580
* 547 5276
+ 11547 2098
= 11582 11583
spec 6200 704 6201
spec 11584 1 11585
subst 11546 11549 870 11581 11586
subst 11219 763 763 5274 11221
subst 11546 1746 870 11587 11588
mp 1747 11545 11589
intro 11590
= 1744 0
* 232 1742
* 561 1
+ 11593 11594
= 11595 0
= 1534 0
+ 1534 1
spec 3 1534 2087
= 11598 2427
refl 11598
law 11601
subst 11600 1 1 2135 11602
= 1534 2
= 0 1534
spec 3 1533 2087
refl 1534
law 11607
subst 11605 1534 1533 11606 11608
subst 11604 1533 1534 11609 11608
subst 11597 11598 11598 11603 11610
subst 11597 11598 1534 11599 11611
+ 1533 11594
+ 1533 0
= 11613 11614
spec 52 561 2087
refl 11613
law 11617
subst 11615 11594 1 11616 11618
+ 0 11594
= 11595 11620
= 11593 539
refl 11593
law 11623
subst 11622 1742 1530 2087 11624
refl 11595
law 11626
subst 11621 11593 1533 11625 11627
subst 11596 11613 1534 11619 11628
subst 11596 1534 1534 11612 11629
* 561 7814
+ 11593 5535
= 11631 11632
spec 7078 735 7079
spec 11633 1 11634
subst 11592 11595 1534 11630 11635
subst 11152 1106 1106 2479 11154
subst 11592 1744 1534 11636 11637
mp 1745 11591 11638
intro 11639
= 1742 0
* 232 1437
+ 11642 7033
= 11643 0
+ 576 561
= 11645 0
= 1715 2121
refl 1715
law 11648
subst 11647 561 561 2213 11649
= 11645 7042
= 0 577
spec 3 576 2087
subst 11652 577 576 11653 9483
refl 11645
law 11655
subst 11651 576 577 11654 11656
subst 11646 1715 1715 11650 11657
subst 11646 1715 1530 2087 11658
+ 576 7033
+ 576 0
= 11660 11661
refl 11660
law 11663
subst 11662 7033 561 7055 11664
= 11643 7059
= 11642 539
refl 11642
law 11668
subst 11667 1437 573 2087 11669
refl 11643
law 11671
subst 11666 11642 576 11670 11672
subst 11644 11660 11645 11665 11673
subst 11644 11645 1530 11659 11674
* 561 6047
+ 11642 5535
= 11676 11677
spec 7078 565 7079
spec 11678 57 11679
subst 11641 11643 1530 11675 11680
subst 8620 735 735 2464 8622
subst 11641 1742 1530 11681 11682
mp 1743 11640 11683
intro 11684
= 1740 0
* 232 1425
+ 11687 5830
= 11688 0
+ 612 651
= 11690 0
= 1738 2112
refl 1738
law 11693
subst 11692 651 651 5837 11694
= 11690 5841
= 0 613
spec 3 612 2087
subst 11697 613 612 11698 2353
refl 11690
law 11700
subst 11696 612 613 11699 11701
subst 11691 1738 1738 11695 11702
subst 11691 1738 1649 2087 11703
+ 612 5830
+ 612 0
= 11705 11706
refl 11705
law 11708
subst 11707 5830 651 5855 11709
= 11688 5859
= 11687 539
refl 11687
law 11713
subst 11712 1425 609 2087 11714
refl 11688
law 11716
subst 11711 11687 612 11715 11717
subst 11689 11705 11690 11710 11718
subst 11689 11690 1649 11704 11719
+ 873 0
* 651 11721
+ 11687 5391
= 11722 11723
spec 5879 715 5880
spec 11724 57 11725
subst 11686 11688 1649 11720 11726
subst 11065 874 874 11085 11090
subst 11686 1740 1649 11727 11728
mp 1741 11685 11729
intro 11730
= 1738 0
* 232 1612
+ 11733 5776
= 11734 0
= 11734 5787
= 11733 539
refl 11733
law 11738
subst 11737 1612 1613 2087 11739
refl 11734
law 11741
subst 11736 11733 1643 11740 11742
subst 11735 11374 1649 11379 11743
subst 11735 1649 1649 11373 11744
+ 613 5870
+ 11733 5
= 11746 11747
+ 612 8
+ 11749 5870
+ 11733 11
= 11750 11751
all 11752
+ 11749 529
+ 609 20
* 232 11755
+ 11756 11
= 11754 11757
all 11758
all 11759
spec 537 609 2087
spec 11760 547 11761
spec 11753 1 11762
spec 11748 57 11763
subst 11732 11734 1649 11745 11764
= 1738 5841
subst 11766 613 613 2353 11694
subst 11732 1738 1738 11695 11767
subst 11732 1738 1649 11765 11768
mp 1739 11731 11769
intro 11770
= 1736 0
* 232 1734
+ 11773 7188
= 11774 0
= 678 0
+ 678 1
spec 3 678 2087
= 11777 10411
refl 11777
law 11780
subst 11779 1 1 2135 11781
= 678 2
subst 11783 677 678 11335 11334
subst 11776 11777 11777 11782 11784
subst 11776 11777 678 11778 11785
+ 677 7188
= 11787 11342
refl 11787
law 11789
subst 11788 7188 1 7193 11790
= 11774 7197
= 11773 539
refl 11773
law 11794
subst 11793 1734 674 2087 11795
refl 11774
law 11797
subst 11792 11773 677 11796 11798
subst 11775 11787 678 11791 11799
subst 11775 678 678 11786 11800
* 657 5276
+ 11773 6458
= 11802 11803
spec 7216 704 7217
spec 11804 1 11805
subst 11772 11774 678 11801 11806
subst 10995 763 763 5274 11008
subst 11772 1736 678 11807 11808
mp 1737 11771 11809
intro 11810
= 1734 0
* 232 1407
+ 11813 7229
= 11814 0
+ 894 657
= 11816 0
+ 895 0
= 1732 11818
refl 1732
law 11820
subst 11819 657 657 6794 11821
= 11816 7239
= 0 895
spec 3 894 2087
refl 895
law 11826
subst 11824 895 894 11825 11827
refl 11816
law 11829
subst 11823 894 895 11828 11830
subst 11817 1732 1732 11822 11831
subst 11817 1732 674 2087 11832
+ 894 7229
+ 894 0
= 11834 11835
refl 11834
law 11837
subst 11836 7229 657 7250 11838
= 11814 7254
= 11813 539
refl 11813
law 11842
subst 11841 1407 794 2087 11843
refl 11814
law 11845
subst 11840 11813 894 11844 11846
subst 11815 11834 11816 11839 11847
subst 11815 11816 674 11833 11848
* 657 5914
+ 11813 6458
= 11850 11851
spec 7216 651 7217
spec 11852 57 11853
subst 11812 11814 674 11849 11854
= 1734 6458
refl 1734
law 11857
subst 11856 704 704 4070 11858
subst 11812 1734 674 11855 11859
mp 1735 11811 11860
intro 11861
= 1732 0
* 232 1730
+ 11864 5995
= 11865 0
subst 8907 674 674 8910 8910
+ 673 5995
= 11868 8918
refl 11868
law 11870
subst 11869 5995 1 6005 11871
= 11865 6009
= 11864 539
refl 11864
law 11875
subst 11874 1730 670 2087 11876
refl 11865
law 11878
subst 11873 11864 673 11877 11879
subst 11866 11868 674 11872 11880
subst 11866 674 674 11867 11881
+ 895 6967
+ 11864 5
= 11883 11884
+ 894 8
+ 11886 6967
+ 11864 11
= 11887 11888
all 11889
+ 11886 529
+ 794 20
* 232 11892
+ 11893 11
= 11891 11894
all 11895
all 11896
spec 537 794 2087
spec 11897 642 11898
spec 11890 1 11899
spec 11885 1 11900
subst 11863 11865 674 11882 11901
= 1732 7239
subst 11903 895 895 11827 11821
subst 11863 1732 1732 11822 11904
subst 11863 1732 674 11902 11905
mp 1733 11862 11906
intro 11907
= 1730 0
* 232 730
+ 11910 5776
= 11911 0
= 0 670
subst 11913 670 670 9281 9281
+ 572 5776
= 11915 7053
refl 11915
law 11917
subst 11916 5776 57 5783 11918
= 11911 5787
= 11910 539
refl 11910
law 11922
subst 11921 730 569 2087 11923
refl 11911
law 11925
subst 11920 11910 572 11924 11926
subst 11912 11915 670 11919 11927
subst 11912 670 670 11914 11928
+ 794 3121
+ 11910 5
= 11930 11931
+ 9141 3121
+ 11910 11
= 11933 11934
all 11935
spec 9152 57 9153
spec 11936 1 11937
spec 11932 57 11938
subst 11909 11911 670 11929 11939
= 1730 4067
subst 11941 794 794 9081 11458
subst 11909 1730 1730 11459 11942
subst 11909 1730 670 11940 11943
mp 1731 11908 11944
intro 11945
= 1728 0
* 232 1697
+ 11948 3178
= 11949 0
subst 1767 1622 1622 2509 2509
+ 1533 3178
= 11952 11614
refl 11952
law 11954
subst 11953 3178 57 3182 11955
= 11949 6091
= 11948 539
refl 11948
law 11959
subst 11958 1697 1530 2087 11960
refl 11949
law 11962
subst 11957 11948 1533 11961 11963
subst 11950 11952 1622 11956 11964
subst 11950 1622 1622 11951 11965
+ 1724 5870
+ 11948 300
= 11967 11968
+ 11393 5870
+ 11948 11
= 11970 11971
all 11972
spec 11404 547 11405
spec 11973 57 11974
spec 11969 1 11975
subst 11947 11949 1622 11966 11976
= 1728 10913
refl 1728
law 11979
subst 11978 561 561 2213 11980
= 1728 7042
refl 1724
law 11983
subst 11982 1724 1724 11984 11980
subst 11947 1728 1728 11981 11985
subst 11947 1728 1622 11977 11986
mp 1729 11946 11987
intro 11988
= 1726 0
* 232 1389
+ 11991 7280
= 11992 0
+ 807 662
= 11994 0
+ 808 0
= 1723 11996
refl 1723
law 11998
subst 11997 662 662 7288 11999
= 11994 7292
= 0 808
spec 3 807 2087
refl 808
law 12004
subst 12002 808 807 12003 12005
refl 11994
law 12007
subst 12001 807 808 12006 12008
subst 11995 1723 1723 12000 12009
subst 11995 1723 1724 2087 12010
+ 807 7280
+ 807 0
= 12012 12013
refl 12012
law 12015
subst 12014 7280 662 7307 12016
= 11992 7311
= 11991 539
refl 11991
law 12020
subst 12019 1389 804 2087 12021
refl 11992
law 12023
subst 12018 11991 807 12022 12024
subst 11993 12012 11994 12017 12025
subst 11993 11994 1724 12011 12026
* 662 5781
+ 11991 6313
= 12028 12029
spec 7330 693 7331
spec 12030 57 12031
subst 11990 11992 1724 12027 12032
subst 10920 746 746 2782 10922
subst 11990 1726 1724 12033 12034
mp 1727 11989 12035
intro 12036
= 1723 0
* 232 1721
+ 12039 5776
= 12040 0
= 0 1724
subst 12042 1724 1724 11984 11984
+ 677 5776
= 12044 11342
refl 12044
law 12046
subst 12045 5776 57 5783 12047
= 12040 5787
= 12039 539
refl 12039
law 12051
subst 12050 1721 674 2087 12052
refl 12040
law 12054
subst 12049 12039 677 12053 12055
subst 12041 12044 1724 12048 12056
subst 12041 1724 1724 12043 12057
+ 808 6967
+ 12039 5
= 12059 12060
+ 807 8
+ 12062 6967
+ 12039 11
= 12063 12064
all 12065
+ 12062 529
+ 804 20
* 232 12068
+ 12069 11
= 12067 12070
all 12071
all 12072
spec 537 804 2087
spec 12073 642 12074
spec 12066 1 12075
spec 12061 57 12076
subst 12038 12040 1724 12058 12077
= 1723 7292
subst 12079 808 808 12005 11999
subst 12038 1723 1723 12000 12080
subst 12038 1723 1724 12078 12081
mp 1725 12037 12082
intro 12083
= 1721 0
* 232 818
+ 12086 545
= 12087 0
+ 576 232
= 12089 0
* 232 669
+ 12091 1
= 12092 0
= 674 8918
subst 12094 1 1 2135 8910
= 12092 2
= 12091 539
refl 12091
law 12098
subst 12097 669 670 2087 12099
refl 12092
law 12101
subst 12096 12091 673 12100 12102
subst 12093 674 674 12095 12103
subst 12093 674 674 11867 12104
spec 543 573 2087
subst 12090 12092 674 12105 12106
+ 576 545
= 12108 11661
refl 12108
law 12110
subst 12109 545 232 3327 12111
= 12087 4030
= 12086 539
refl 12086
law 12115
subst 12114 818 573 2087 12116
refl 12087
law 12118
subst 12113 12086 576 12117 12119
subst 12088 12108 12089 12112 12120
subst 12088 12089 674 12107 12121
+ 804 3121
+ 12086 300
= 12123 12124
+ 800 8
+ 12126 3121
+ 12086 11
= 12127 12128
all 12129
+ 12126 529
+ 797 20
* 232 12132
+ 12133 11
= 12131 12134
all 12135
all 12136
spec 537 797 2087
spec 12137 57 12138
spec 12130 57 12139
spec 12125 57 12140
subst 12085 12087 674 12122 12141
+ 804 0
= 1721 12143
refl 1721
law 12145
subst 12144 642 642 4063 12146
= 1721 4067
refl 804
law 12149
subst 12148 804 804 12150 12146
subst 12085 1721 1721 12147 12151
subst 12085 1721 674 12142 12152
mp 1722 12084 12153
intro 12154
= 1719 0
* 232 1365
* 565 57
+ 12157 12158
= 12159 0
+ 580 565
= 12161 0
+ 581 0
= 1717 12163
refl 1717
law 12165
subst 12164 565 565 2228 12166
= 12161 6128
= 0 581
spec 3 580 2087
refl 581
law 12171
subst 12169 581 580 12170 12172
refl 12161
law 12174
subst 12168 580 581 12173 12175
subst 12162 1717 1717 12167 12176
subst 12162 1717 1534 2087 12177
+ 580 12158
+ 580 0
= 12179 12180
spec 59 565 2087
refl 12179
law 12183
subst 12181 12158 565 12182 12184
+ 0 12158
= 12159 12186
= 12157 539
refl 12157
law 12189
subst 12188 1365 577 2087 12190
refl 12159
law 12192
subst 12187 12157 580 12191 12193
subst 12160 12179 12161 12185 12194
subst 12160 12161 1534 12178 12195
* 565 6047
+ 12157 8191
= 12197 12198
* 565 551
* 565 8
* 232 12201
+ 12202 8191
= 12200 12203
all 12204
spec 557 565 2087
spec 12205 565 12206
spec 12199 57 12207
subst 12156 12159 1534 12196 12208
subst 10805 735 735 2464 10807
subst 12156 1719 1534 12209 12210
mp 1720 12155 12211
intro 12212
= 1717 0
* 232 1715
+ 12215 5995
= 12216 0
subst 11605 1534 1534 11608 11608
+ 1533 5995
= 12219 11614
refl 12219
law 12221
subst 12220 5995 1 6005 12222
= 12216 6009
= 12215 539
refl 12215
law 12226
subst 12225 1715 1530 2087 12227
refl 12216
law 12229
subst 12224 12215 1533 12228 12230
subst 12217 12219 1534 12223 12231
subst 12217 1534 1534 12218 12232
+ 581 6086
+ 12215 5
= 12234 12235
+ 580 8
+ 12237 6086
+ 12215 11
= 12238 12239
all 12240
+ 12237 529
+ 577 20
* 232 12243
+ 12244 11
= 12242 12245
all 12246
all 12247
spec 537 577 2087
spec 12248 561 12249
spec 12241 1 12250
spec 12236 1 12251
subst 12214 12216 1534 12233 12252
= 1717 6128
subst 12254 581 581 12172 12166
subst 12214 1717 1717 12167 12255
subst 12214 1717 1534 12253 12256
mp 1718 12213 12257
intro 12258
= 1715 0
* 232 1170
+ 12261 5995
= 12262 0
subst 10009 1530 1530 2494 2494
+ 1529 5995
= 12265 8950
refl 12265
law 12267
subst 12266 5995 1 6005 12268
= 12262 6009
= 12261 539
refl 12261
law 12272
subst 12271 1170 1106 2087 12273
refl 12262
law 12275
subst 12270 12261 1529 12274 12276
subst 12263 12265 1530 12269 12277
subst 12263 1530 1530 12264 12278
+ 577 5870
+ 12261 5
= 12280 12281
+ 9460 5870
+ 12261 11
= 12283 12284
all 12285
spec 9471 547 9472
spec 12286 1 12287
spec 12282 1 12288
subst 12260 12262 1530 12279 12289
= 1715 7042
subst 12291 577 577 9483 11649
subst 12260 1715 1715 11650 12292
subst 12260 1715 1530 12290 12293
mp 1716 12259 12294
intro 12295
= 1713 0
* 232 1617
+ 12298 3178
= 12299 0
= 12299 6091
= 12298 539
refl 12298
law 12303
subst 12302 1617 1530 2087 12304
refl 12299
law 12306
subst 12301 12298 1533 12305 12307
subst 12300 11952 1622 11956 12308
subst 12300 1622 1622 11951 12309
+ 1649 3121
+ 12298 300
= 12311 12312
+ 1643 8
+ 12314 3121
+ 12298 11
= 12315 12316
all 12317
+ 12314 529
+ 1613 20
* 232 12320
+ 12321 11
= 12319 12322
all 12323
all 12324
spec 537 1613 2087
spec 12325 57 12326
spec 12318 57 12327
spec 12313 1 12328
subst 12297 12299 1622 12310 12329
= 1713 10689
refl 1713
law 12332
subst 12331 547 547 2198 12333
= 1713 6026
subst 12335 1649 1649 10237 12333
subst 12297 1713 1713 12334 12336
subst 12297 1713 1622 12330 12337
mp 1714 12296 12338
intro 12339
= 1711 0
* 232 1345
+ 12342 9516
= 12343 0
+ 807 693
= 12345 0
= 1709 11996
refl 1709
law 12348
subst 12347 693 693 2686 12349
= 12345 9525
refl 12345
law 12352
subst 12351 807 808 12006 12353
subst 12346 1709 1709 12350 12354
subst 12346 1709 1649 2087 12355
+ 807 9516
= 12357 12013
refl 12357
law 12359
subst 12358 9516 693 9539 12360
= 12343 9543
= 12342 539
refl 12342
law 12364
subst 12363 1345 804 2087 12365
refl 12343
law 12367
subst 12362 12342 807 12366 12368
subst 12344 12357 12345 12361 12369
subst 12344 12345 1649 12356 12370
* 693 4009
+ 12342 8033
= 12372 12373
spec 9562 662 9563
spec 12374 57 12375
subst 12341 12343 1649 12371 12376
subst 10696 726 726 9203 10707
subst 12341 1711 1649 12377 12378
mp 1712 12340 12379
intro 12380
= 1709 0
* 232 1707
+ 12383 5776
= 12384 0
= 12384 5787
= 12383 539
refl 12383
law 12388
subst 12387 1707 1613 2087 12389
refl 12384
law 12391
subst 12386 12383 1643 12390 12392
subst 12385 11374 1649 11379 12393
subst 12385 1649 1649 11373 12394
+ 808 6086
+ 12383 5
= 12396 12397
+ 12062 6086
+ 12383 11
= 12399 12400
all 12401
spec 12073 561 12074
spec 12402 1 12403
spec 12398 57 12404
subst 12382 12384 1649 12395 12405
= 1709 9525
subst 12407 808 808 12005 12349
subst 12382 1709 1709 12350 12408
subst 12382 1709 1649 12406 12409
mp 1710 12381 12410
intro 12411
= 1707 0
* 232 1705
+ 12414 3178
= 12415 0
= 0 1613
subst 12417 1613 1613 10222 10222
+ 673 3178
= 12419 8918
refl 12419
law 12421
subst 12420 3178 57 3182 12422
= 12415 6091
= 12414 539
refl 12414
law 12426
subst 12425 1705 670 2087 12427
refl 12415
law 12429
subst 12424 12414 673 12428 12430
subst 12416 12419 1613 12423 12431
subst 12416 1613 1613 12418 12432
+ 804 5870
+ 12414 300
= 12434 12435
+ 12126 5870
+ 12414 11
= 12437 12438
all 12439
spec 12137 547 12138
spec 12440 57 12441
spec 12436 1 12442
subst 12413 12415 1613 12433 12443
= 1707 12143
refl 1707
law 12446
subst 12445 561 561 2213 12447
= 1707 7042
subst 12449 804 804 12150 12447
subst 12413 1707 1707 12448 12450
subst 12413 1707 1613 12444 12451
mp 1708 12412 12452
intro 12453
= 1705 0
+ 11910 3178
= 12456 0
+ 572 3178
= 12458 7053
refl 12458
law 12460
subst 12459 3178 57 3182 12461
= 12456 6091
refl 12456
law 12464
subst 12463 11910 572 11924 12465
subst 12457 12458 670 12462 12466
subst 12457 670 670 11914 12467
+ 797 3121
+ 11910 300
= 12469 12470
spec 11936 57 11937
spec 12471 1 12472
subst 12455 12456 670 12468 12473
+ 797 0
= 1705 12475
refl 1705
law 12477
subst 12476 547 547 2198 12478
= 1705 6026
refl 797
law 12481
subst 12480 797 797 12482 12478
subst 12455 1705 1705 12479 12483
subst 12455 1705 670 12474 12484
mp 1706 12454 12485
intro 12486
= 1703 0
* 232 1701
+ 12489 5776
= 12490 0
+ 1533 5776
= 12492 11614
refl 12492
law 12494
subst 12493 5776 57 5783 12495
= 12490 5787
= 12489 539
refl 12489
law 12499
subst 12498 1701 1530 2087 12500
refl 12490
law 12502
subst 12497 12489 1533 12501 12503
subst 12491 12492 1622 12496 12504
subst 12491 1622 1622 11951 12505
+ 613 6967
+ 12489 5
= 12507 12508
+ 11749 6967
+ 12489 11
= 12510 12511
all 12512
spec 11760 642 11761
spec 12513 1 12514
spec 12509 57 12515
subst 12488 12490 1622 12506 12516
= 1703 2112
refl 1703
law 12519
subst 12518 662 662 7288 12520
= 1703 7292
subst 12522 613 613 2353 12520
subst 12488 1703 1703 12521 12523
subst 12488 1703 1622 12517 12524
mp 1704 12487 12525
intro 12526
= 1701 0
+ 12091 545
= 12529 0
+ 673 232
= 12531 0
+ 8944 1
= 12533 0
= 1530 8950
subst 12535 1 1 2135 2494
= 12533 2
refl 12533
law 12538
subst 12537 8944 1529 8959 12539
subst 12534 1530 1530 12536 12540
subst 12534 1530 1530 12264 12541
spec 543 670 2087
subst 12532 12533 1530 12542 12543
+ 673 545
= 12545 8918
refl 12545
law 12547
subst 12546 545 232 3327 12548
= 12529 4030
refl 12529
law 12551
subst 12550 12091 673 12100 12552
subst 12530 12545 12531 12549 12553
subst 12530 12531 1530 12544 12554
+ 609 3121
+ 12091 300
= 12556 12557
+ 9460 3121
+ 12091 11
= 12559 12560
all 12561
spec 9471 57 9472
spec 12562 57 12563
spec 12558 57 12564
subst 12528 12529 1530 12555 12565
+ 609 0
= 1701 12567
refl 1701
law 12569
subst 12568 642 642 4063 12570
= 1701 4067
subst 12572 609 609 2273 12570
subst 12528 1701 1701 12571 12573
subst 12528 1701 1530 12566 12574
mp 1702 12527 12575
intro 12576
= 1699 0
+ 11948 5776
= 12579 0
= 12579 5787
refl 12579
law 12582
subst 12581 11948 1533 11961 12583
subst 12580 12492 1622 12496 12584
subst 12580 1622 1622 11951 12585
+ 678 5870
+ 11948 5
= 12587 12588
spec 11973 1 11974
spec 12589 57 12590
subst 12578 12579 1622 12586 12591
= 1699 10411
refl 1699
law 12594
subst 12593 651 651 5837 12595
= 1699 5841
subst 12597 678 678 11334 12595
subst 12578 1699 1699 12596 12598
subst 12578 1699 1622 12592 12599
mp 1700 12577 12600
intro 12601
= 1697 0
+ 8944 5995
= 12604 0
= 12604 6009
refl 12604
law 12607
subst 12606 8944 1529 8959 12608
subst 12605 12265 1530 12269 12609
subst 12605 1530 1530 12264 12610
spec 8967 1 8982
subst 12603 12604 1530 12611 12612
= 1697 8421
refl 1697
law 12615
subst 12614 547 547 2198 12616
= 1697 6026
subst 12618 674 674 8910 12616
subst 12603 1697 1697 12617 12619
subst 12603 1697 1530 12613 12620
mp 1698 12602 12621
intro 12622
= 1695 0
* 232 1693
* 704 1
+ 12625 12626
= 12627 0
+ 677 12626
= 12629 11342
spec 52 704 2087
refl 12629
law 12632
subst 12630 12626 1 12631 12633
+ 0 12626
= 12627 12635
= 12625 539
refl 12625
law 12638
subst 12637 1693 674 2087 12639
refl 12627
law 12641
subst 12636 12625 677 12640 12642
subst 12628 12629 678 12634 12643
subst 12628 678 678 11786 12644
* 704 4025
+ 12625 10418
= 12646 12647
* 704 551
* 704 8
* 232 12650
+ 12651 10418
= 12649 12652
all 12653
spec 557 704 2087
spec 12654 657 12655
spec 12648 1 12656
subst 12624 12627 678 12645 12657
subst 10419 710 710 6000 10421
subst 12624 1695 678 12658 12659
mp 1696 12623 12660
intro 12661
= 1693 0
* 232 1691
+ 12664 12626
= 12665 0
+ 673 12626
= 12667 8918
refl 12667
law 12669
subst 12668 12626 1 12631 12670
= 12665 12635
= 12664 539
refl 12664
law 12674
subst 12673 1691 670 2087 12675
refl 12665
law 12677
subst 12672 12664 673 12676 12678
subst 12666 12667 674 12671 12679
subst 12666 674 674 11429 12680
* 704 6967
+ 12664 10418
= 12682 12683
spec 12654 642 12655
spec 12684 1 12685
subst 12663 12665 674 12681 12686
= 1693 10418
refl 1693
law 12689
subst 12688 657 657 6794 12690
subst 12663 1693 674 12687 12691
mp 1694 12662 12692
intro 12693
= 1691 0
* 704 57
* 232 12696
+ 12697 12696
= 12698 0
+ 762 704
= 12700 0
= 1689 8711
refl 1689
law 12703
subst 12702 704 704 4070 12704
= 12700 7654
spec 3 762 2087
subst 5272 763 762 12707 5274
refl 12700
law 12709
subst 12706 762 763 12708 12710
subst 12701 1689 1689 12705 12711
subst 12701 1689 670 2087 12712
+ 762 12696
= 12714 5276
spec 59 704 2087
refl 12714
law 12717
subst 12715 12696 704 12716 12718
+ 0 12696
= 12698 12720
= 12697 539
refl 12697
law 12723
subst 12722 12696 704 12716 12724
refl 12698
law 12726
subst 12721 12697 762 12725 12727
subst 12699 12714 12700 12719 12728
subst 12699 12700 670 12713 12729
* 704 3121
+ 12697 10418
= 12731 12732
spec 12654 57 12655
spec 12733 57 12734
subst 12695 12698 670 12730 12735
= 1691 10418
refl 1691
law 12738
subst 12737 642 642 4063 12739
subst 12695 1691 670 12736 12740
mp 1692 12694 12741
intro 12742
= 1689 0
* 232 1687
+ 12745 5776
= 12746 0
= 12746 5787
= 12745 539
refl 12745
law 12750
subst 12749 1687 569 2087 12751
refl 12746
law 12753
subst 12748 12745 572 12752 12754
subst 12747 11915 670 11919 12755
subst 12747 670 670 11914 12756
+ 763 5914
+ 12745 5
= 12758 12759
+ 762 8
+ 12761 5914
+ 12745 11
= 12762 12763
all 12764
+ 12761 529
+ 704 20
* 232 12767
+ 12768 11
= 12766 12769
all 12770
all 12771
spec 537 704 2087
spec 12772 651 12773
spec 12765 1 12774
spec 12760 57 12775
subst 12744 12746 670 12757 12776
= 1689 7654
subst 12778 763 763 5274 12704
subst 12744 1689 1689 12705 12779
subst 12744 1689 670 12777 12780
mp 1690 12743 12781
intro 12782
= 1687 0
* 232 941
+ 12785 545
= 12786 0
+ 720 232
= 12788 0
+ 9165 1
= 12790 0
= 0 569
subst 12792 569 569 2243 2243
= 569 6047
subst 12794 1 1 2135 2243
= 12790 2
refl 12790
law 12797
subst 12796 9165 568 9179 12798
subst 12791 569 569 12795 12799
subst 12791 569 569 12793 12800
spec 543 662 2087
subst 12789 12790 569 12801 12802
+ 720 545
= 12804 4009
refl 12804
law 12806
subst 12805 545 232 3327 12807
= 12786 4030
= 12785 539
refl 12785
law 12811
subst 12810 941 662 2087 12812
refl 12786
law 12814
subst 12809 12785 720 12813 12815
subst 12787 12804 12788 12808 12816
subst 12787 12788 569 12803 12817
+ 704 5870
+ 12785 300
= 12819 12820
+ 4044 5870
+ 12785 11
= 12822 12823
all 12824
spec 4055 547 4056
spec 12825 57 12826
spec 12821 57 12827
subst 12784 12786 569 12818 12828
= 1687 2912
refl 1687
law 12831
subst 12830 651 651 5837 12832
= 1687 5841
subst 12834 704 704 4070 12832
subst 12784 1687 1687 12833 12835
subst 12784 1687 569 12829 12836
mp 1688 12783 12837
intro 12838
= 1685 0
* 232 1683
+ 12841 5776
= 12842 0
+ 698 5776
= 12844 5914
refl 12844
law 12846
subst 12845 5776 57 5783 12847
= 12842 5787
= 12841 539
refl 12841
law 12851
subst 12850 1683 651 2087 12852
refl 12842
law 12854
subst 12849 12841 698 12853 12855
subst 12843 12844 704 12848 12856
subst 12843 704 704 7700 12857
+ 657 5870
+ 12841 5
= 12859 12860
+ 7589 5870
+ 12841 11
= 12862 12863
all 12864
spec 7600 547 7601
spec 12865 1 12866
spec 12861 57 12867
subst 12840 12842 704 12858 12868
= 1685 6770
refl 1685
law 12871
subst 12870 651 651 5837 12872
= 1685 5841
subst 12874 657 657 6794 12872
subst 12840 1685 1685 12873 12875
subst 12840 1685 704 12869 12876
mp 1686 12839 12877
intro 12878
= 1683 0
* 232 545
+ 12881 3178
= 12882 0
= 0 651
subst 12884 651 651 5837 5837
+ 560 3178
= 12886 5870
refl 12886
law 12888
subst 12887 3178 57 3182 12889
= 12882 6091
= 12881 539
refl 12881
law 12893
subst 12892 545 547 2087 12894
refl 12882
law 12896
subst 12891 12881 560 12895 12897
subst 12883 12886 651 12890 12898
subst 12883 651 651 12885 12899
+ 642 3121
+ 12881 300
= 12901 12902
+ 6051 3121
+ 12881 11
= 12904 12905
all 12906
spec 6061 57 6062
spec 12907 57 12908
spec 12903 1 12909
subst 12880 12882 651 12900 12910
= 1683 3093
refl 1683
law 12913
subst 12912 547 547 2198 12914
= 1683 6026
subst 12916 642 642 4063 12914
subst 12880 1683 1683 12915 12917
subst 12880 1683 651 12911 12918
mp 1684 12879 12919
intro 12920
= 1681 0
* 232 1679
* 710 1
+ 12923 12924
= 12925 0
= 1520 0
+ 1520 1
spec 3 1520 2087
+ 1520 0
= 12928 12930
refl 12928
law 12932
subst 12931 1 1 2135 12933
= 1520 2
= 0 1520
spec 3 1519 2087
refl 1520
law 12938
subst 12936 1520 1519 12937 12939
subst 12935 1519 1520 12940 12939
subst 12927 12928 12928 12934 12941
subst 12927 12928 1520 12929 12942
+ 1519 12924
+ 1519 0
= 12944 12945
spec 52 710 2087
refl 12944
law 12948
subst 12946 12924 1 12947 12949
+ 0 12924
= 12925 12951
= 12923 539
refl 12923
law 12954
subst 12953 1679 1378 2087 12955
refl 12925
law 12957
subst 12952 12923 1519 12956 12958
subst 12926 12944 1520 12950 12959
subst 12926 1520 1520 12943 12960
* 710 4025
+ 12923 10262
= 12962 12963
* 710 551
* 710 8
* 232 12966
+ 12967 10262
= 12965 12968
all 12969
spec 557 710 2087
spec 12970 657 12971
spec 12964 1 12972
subst 12922 12925 1520 12961 12973
= 1681 10262
refl 1681
law 12976
subst 12975 710 710 6000 12977
subst 12922 1681 1520 12974 12978
mp 1682 12921 12979
intro 12980
= 1679 0
* 232 1677
+ 12983 12924
= 12984 0
= 1378 0
+ 1378 1
spec 3 1378 2087
= 12987 8052
refl 12987
law 12990
subst 12989 1 1 2135 12991
= 1378 2
subst 12993 1377 1378 9531 9530
subst 12986 12987 12987 12992 12994
subst 12986 12987 1378 12988 12995
+ 1377 12924
= 12997 7923
refl 12997
law 12999
subst 12998 12924 1 12947 13000
= 12984 12951
= 12983 539
refl 12983
law 13004
subst 13003 1677 1072 2087 13005
refl 12984
law 13007
subst 13002 12983 1377 13006 13008
subst 12985 12997 1378 13001 13009
subst 12985 1378 1378 12996 13010
* 710 6967
+ 12983 10262
= 13012 13013
spec 12970 642 12971
spec 13014 1 13015
subst 12982 12984 1378 13011 13016
= 1679 10262
refl 1679
law 13019
subst 13018 657 657 6794 13020
subst 12982 1679 1378 13017 13021
mp 1680 12981 13022
intro 13023
= 1677 0
* 710 57
* 232 13026
+ 13027 13026
= 13028 0
+ 938 710
= 13030 0
+ 939 0
= 1675 13032
refl 1675
law 13034
subst 13033 710 710 6000 13035
+ 0 710
= 13030 13037
spec 3 938 2087
subst 7400 939 938 13039 7402
refl 13030
law 13041
subst 13038 938 939 13040 13042
subst 13031 1675 1675 13036 13043
subst 13031 1675 1072 2087 13044
+ 938 13026
= 13046 5953
spec 59 710 2087
refl 13046
law 13049
subst 13047 13026 710 13048 13050
+ 0 13026
= 13028 13052
= 13027 539
refl 13027
law 13055
subst 13054 13026 710 13048 13056
refl 13028
law 13058
subst 13053 13027 938 13057 13059
subst 13029 13046 13030 13051 13060
subst 13029 13030 1072 13045 13061
* 710 3121
+ 13027 10262
= 13063 13064
spec 12970 57 12971
spec 13065 57 13066
subst 13025 13028 1072 13062 13067
= 1677 10262
refl 1677
law 13070
subst 13069 642 642 4063 13071
subst 13025 1677 1072 13068 13072
mp 1678 13024 13073
intro 13074
= 1675 0
* 232 1673
+ 13077 5995
= 13078 0
= 13078 6009
= 13077 539
refl 13077
law 13082
subst 13081 1673 741 2087 13083
refl 13078
law 13085
subst 13080 13077 1071 13084 13086
subst 13079 7095 1072 7099 13087
subst 13079 1072 1072 7094 13088
+ 939 4025
+ 13077 5
= 13090 13091
+ 938 8
+ 13093 4025
+ 13077 11
= 13094 13095
all 13096
+ 13093 529
+ 710 20
* 232 13099
+ 13100 11
= 13098 13101
all 13102
all 13103
spec 537 710 2087
spec 13104 657 13105
spec 13097 1 13106
spec 13092 1 13107
subst 13076 13078 1072 13089 13108
= 1675 13037
subst 13110 939 939 7402 13035
subst 13076 1675 1675 13036 13111
subst 13076 1675 1072 13109 13112
mp 1676 13075 13113
intro 13114
= 1673 0
* 232 1671
+ 13117 5995
= 13118 0
+ 740 5995
= 13120 5781
refl 13120
law 13122
subst 13121 5995 1 6005 13123
= 13118 6009
= 13117 539
refl 13117
law 13127
subst 13126 1671 693 2087 13128
refl 13118
law 13130
subst 13125 13117 740 13129 13131
subst 13119 13120 741 13124 13132
subst 13119 741 741 7844 13133
+ 710 6967
+ 13117 5
= 13135 13136
+ 709 8
+ 13138 6967
+ 13117 11
= 13139 13140
all 13141
+ 13138 529
+ 657 20
* 232 13144
+ 13145 11
= 13143 13146
all 13147
all 13148
spec 537 657 2087
spec 13149 642 13150
spec 13142 1 13151
spec 13137 1 13152
subst 13116 13118 741 13134 13153
= 1673 7239
subst 13155 710 710 6000 7237
subst 13116 1673 1673 7238 13156
subst 13116 1673 741 13154 13157
mp 1674 13115 13158
intro 13159
= 1671 0
+ 7548 5776
= 13162 0
+ 564 5776
= 13164 6086
refl 13164
law 13166
subst 13165 5776 57 5783 13167
= 13162 5787
refl 13162
law 13170
subst 13169 7548 564 7580 13171
subst 13163 13164 693 13168 13172
subst 13163 693 693 6084 13173
+ 657 3121
+ 7548 5
= 13175 13176
spec 7593 1 7602
spec 13177 57 13178
subst 13161 13162 693 13174 13179
= 1671 4067
subst 13181 657 657 6794 6990
subst 13161 1671 1671 6991 13182
subst 13161 1671 693 13180 13183
mp 1672 13160 13184
intro 13185
= 1669 0
* 232 1667
+ 13188 5995
= 13189 0
subst 12936 1520 1520 12939 12939
+ 1519 5995
= 13192 12945
refl 13192
law 13194
subst 13193 5995 1 6005 13195
= 13189 6009
= 13188 539
refl 13188
law 13199
subst 13198 1667 1378 2087 13200
refl 13189
law 13202
subst 13197 13188 1519 13201 13203
subst 13190 13192 1520 13196 13204
subst 13190 1520 1520 13191 13205
+ 1660 6967
+ 13188 5
= 13207 13208
+ 1659 8
+ 13210 6967
+ 13188 11
= 13211 13212
all 13213
+ 13210 529
+ 1656 20
* 232 13216
+ 13217 11
= 13215 13218
all 13219
all 13220
spec 537 1656 2087
spec 13221 642 13222
spec 13214 1 13223
spec 13209 1 13224
subst 13187 13189 1520 13206 13225
= 1669 10282
refl 1669
law 13228
subst 13227 657 657 6794 13229
= 1669 7239
refl 1660
law 13232
subst 13231 1660 1660 13233 13229
subst 13187 1669 1669 13230 13234
subst 13187 1669 1520 13226 13235
mp 1670 13186 13236
intro 13237
= 1667 0
+ 8846 545
= 13240 0
= 13240 4030
refl 13240
law 13243
subst 13242 8846 1775 8860 13244
subst 13241 9789 9774 9793 13245
subst 13241 9774 1378 9788 13246
spec 8868 57 8883
subst 13239 13240 1378 13247 13248
= 1667 8702
refl 1667
law 13251
subst 13250 642 642 4063 13252
= 1667 4067
subst 13254 1656 1656 8008 13252
subst 13239 1667 1667 13253 13255
subst 13239 1667 1378 13249 13256
mp 1668 13238 13257
intro 13258
= 1665 0
+ 1663 6076
= 13261 0
+ 735 1
* 232 13263
+ 13264 545
= 13265 0
+ 1105 232
= 13267 0
+ 7137 1
= 13269 0
= 1072 6176
subst 13271 1 1 2135 6168
= 13269 2
refl 13269
law 13274
subst 13273 7137 1071 7150 13275
subst 13270 1072 1072 13272 13276
subst 13270 1072 1072 7094 13277
spec 543 735 2087
subst 13268 13269 1072 13278 13279
+ 1105 545
= 13281 7814
refl 13281
law 13283
subst 13282 545 232 3327 13284
= 13265 4030
= 13264 539
spec 3 735 2087
refl 13264
law 13289
subst 13287 13263 735 13288 13290
refl 13265
law 13292
subst 13286 13264 1105 13291 13293
subst 13266 13281 13267 13285 13294
subst 13266 13267 1072 13280 13295
+ 1663 7777
+ 13264 300
= 13297 13298
+ 7159 7777
+ 13264 11
= 13300 13301
all 13302
spec 7170 1 7171
spec 13303 57 13304
spec 13299 57 13305
subst 13262 13265 1072 13296 13306
= 1665 6584
refl 1665
law 13309
subst 13308 57 6076 6146 13310
= 1665 524
subst 13312 1663 1663 2585 13310
subst 13260 1665 13261 13311 13313
subst 13260 13261 1072 13307 13314
mp 1666 13259 13315
intro 13316
= 1662 0
+ 1106 6076
= 13319 0
+ 13264 5776
= 13321 0
= 13321 5787
refl 13321
law 13324
subst 13323 13264 1105 13291 13325
subst 13322 9123 1663 9127 13326
subst 13322 1663 1663 9122 13327
+ 1106 7777
+ 13264 5
= 13329 13330
spec 13303 1 13304
spec 13331 57 13332
subst 13320 13321 1663 13328 13333
subst 2579 57 6076 6146 2581
= 1662 524
subst 13336 1106 1106 2479 2581
subst 13318 1662 13319 13335 13337
subst 13318 13319 1663 13334 13338
mp 1664 13317 13339
intro 13340
= 1658 0
+ 1622 6076
= 13343 0
* 232 2436
+ 13345 545
= 13346 0
+ 1533 232
= 13348 0
* 232 1655
+ 13350 1
= 13351 0
= 0 1660
subst 13353 1660 1660 13233 13233
+ 1659 0
= 1660 13355
subst 13356 1 1 2135 13233
= 13351 2
= 13350 539
refl 13350
law 13360
subst 13359 1655 1656 2087 13361
refl 13351
law 13363
subst 13358 13350 1659 13362 13364
subst 13352 1660 1660 13357 13365
subst 13352 1660 1660 13354 13366
spec 543 1530 2087
subst 13349 13351 1660 13367 13368
+ 1533 545
= 13370 11614
refl 13370
law 13372
subst 13371 545 232 3327 13373
= 13346 4030
= 13345 539
refl 13345
law 13377
subst 13376 2436 1530 2437 13378
refl 13346
law 13380
subst 13375 13345 1533 13379 13381
subst 13347 13370 13348 13374 13382
subst 13347 13348 1660 13369 13383
+ 1622 7777
+ 13345 300
= 13385 13386
+ 10078 7777
+ 13345 11
= 13388 13389
all 13390
spec 10089 1 10090
spec 13391 57 13392
spec 13387 57 13393
subst 13344 13346 1660 13384 13394
= 1658 2542
refl 1658
law 13397
subst 13396 57 6076 6146 13398
= 1658 524
subst 13400 1622 1622 2509 13398
subst 13342 1658 13343 13399 13401
subst 13342 13343 1660 13395 13402
mp 1661 13341 13403
intro 13404
= 1655 0
+ 1530 6076
= 13407 0
* 232 2447
+ 13409 5776
= 13410 0
= 13410 5787
= 13409 539
refl 13409
law 13414
subst 13413 2447 1106 2448 13415
refl 13410
law 13417
subst 13412 13409 1529 13416 13418
subst 13411 8949 1656 8954 13419
subst 13411 1656 1656 8948 13420
+ 1530 7777
+ 13409 5
= 13422 13423
+ 8869 7777
+ 13409 11
= 13425 13426
all 13427
spec 8880 1 8881
spec 13428 1 13429
spec 13424 57 13430
subst 13408 13410 1656 13421 13431
subst 8002 57 6076 6146 8004
= 1655 524
subst 13434 1530 1530 2494 8004
subst 13406 1655 13407 13433 13435
subst 13406 13407 1656 13432 13436
mp 1657 13405 13437
intro 13438
= 1653 0
* 232 1651
+ 13441 5776
= 13442 0
= 13442 5787
= 13441 539
refl 13441
law 13446
subst 13445 1651 1530 2087 13447
refl 13442
law 13449
subst 13444 13441 1533 13448 13450
subst 13443 12492 1622 12496 13451
subst 13443 1622 1622 11951 13452
+ 547 11375
+ 13441 5
= 13454 13455
+ 6051 11375
+ 13441 11
= 13457 13458
all 13459
spec 6061 1613 6062
spec 13460 1 13461
spec 13456 57 13462
subst 13440 13442 1622 13453 13463
subst 10184 1649 1649 10237 10242
= 1653 10244
subst 13466 547 547 2198 10242
subst 13440 1653 1653 13465 13467
subst 13440 1653 1622 13464 13468
mp 1654 13439 13469
intro 13470
= 1651 0
+ 6076 1613
= 13473 0
+ 1 670
* 232 13475
+ 13476 545
= 13477 0
= 13477 4030
= 13476 539
spec 6 670 2087
refl 13476
law 13482
subst 13480 13475 670 13481 13483
refl 13477
law 13485
subst 13479 13476 673 13484 13486
subst 13478 12545 12531 12549 13487
subst 13478 12531 1530 12544 13488
+ 6076 8918
+ 13476 300
= 13490 13491
+ 6106 8918
+ 13476 11
= 13493 13494
all 13495
spec 6117 670 6118
spec 13496 57 13497
spec 13492 57 13498
subst 13474 13477 1530 13489 13499
= 13473 6123
refl 13473
law 13502
subst 13501 1613 1613 10222 13503
+ 0 1613
= 1651 13505
refl 1651
law 13507
subst 13506 57 6076 6146 13508
subst 13472 13473 13473 13504 13509
subst 13472 13473 1530 13500 13510
mp 1652 13471 13511
intro 13512
= 1648 0
+ 1644 6076
= 13515 0
+ 1613 1
* 232 13517
+ 13518 5776
= 13519 0
= 13519 5787
= 13518 539
spec 3 1613 2087
refl 13518
law 13524
subst 13522 13517 1613 13523 13525
refl 13519
law 13527
subst 13521 13518 1643 13526 13528
subst 13520 11374 1649 11379 13529
subst 13520 1649 1649 11373 13530
+ 1644 7777
+ 13518 5
= 13532 13533
+ 12314 7777
+ 13518 11
= 13535 13536
all 13537
spec 12325 1 12326
spec 13538 1 13539
spec 13534 57 13540
subst 13516 13519 1649 13531 13541
subst 10187 57 6076 6146 10189
= 1648 524
refl 1644
law 13545
subst 13544 1644 1644 13546 10189
subst 13514 1648 13515 13543 13547
subst 13514 13515 1649 13542 13548
mp 1650 13513 13549
intro 13550
= 1646 0
* 232 1638
+ 13553 2185
= 13554 0
+ 677 547
= 13556 0
= 1642 10411
refl 1642
law 13559
subst 13558 547 547 2198 13560
= 13556 6026
refl 13556
law 13563
subst 13562 677 678 11335 13564
subst 13557 1642 1642 13561 13565
subst 13557 1642 1644 2087 13566
+ 677 2185
= 13568 11342
refl 13568
law 13570
subst 13569 2185 547 2186 13571
= 13554 6181
= 13553 539
refl 13553
law 13575
subst 13574 1638 674 2087 13576
refl 13554
law 13578
subst 13573 13553 677 13577 13579
subst 13555 13568 13556 13572 13580
subst 13555 13556 1644 13567 13581
* 547 8918
+ 13553 2098
= 13583 13584
spec 6200 670 6201
spec 13585 57 13586
subst 13552 13554 1644 13582 13587
subst 10193 1613 1613 10222 10227
subst 13552 1646 1644 13588 13589
mp 1647 13551 13590
intro 13591
= 1642 0
+ 11369 5995
= 13594 0
= 0 1644
subst 13596 1644 1644 13546 13546
+ 1643 5995
= 13598 11375
refl 13598
law 13600
subst 13599 5995 1 6005 13601
= 13594 6009
refl 13594
law 13604
subst 13603 11369 1643 11384 13605
subst 13595 13598 1644 13602 13606
subst 13595 1644 1644 13597 13607
spec 11392 1 11407
subst 13593 13594 1644 13608 13609
= 1642 6026
subst 13611 678 678 11334 13560
subst 13593 1642 1642 13561 13612
subst 13593 1642 1644 13610 13613
mp 1645 13592 13614
intro 13615
= 1640 0
+ 674 6076
= 13618 0
+ 670 1
* 232 13620
+ 13621 5776
= 13622 0
+ 673 5776
= 13624 8918
refl 13624
law 13626
subst 13625 5776 57 5783 13627
= 13622 5787
= 13621 539
spec 3 670 2087
refl 13621
law 13632
subst 13630 13620 670 13631 13633
refl 13622
law 13635
subst 13629 13621 673 13634 13636
subst 13623 13624 1613 13628 13637
subst 13623 1613 1613 12418 13638
+ 674 7777
+ 13621 5
= 13640 13641
+ 8968 7777
+ 13621 11
= 13643 13644
all 13645
spec 8979 1 8980
spec 13646 1 13647
spec 13642 57 13648
subst 13619 13622 1613 13639 13649
subst 10195 57 6076 6146 10197
= 1640 524
subst 13652 674 674 8910 10197
subst 13617 1640 13618 13651 13653
subst 13617 13618 1613 13650 13654
mp 1641 13616 13655
intro 13656
= 1638 0
* 232 571
+ 13659 2185
= 13660 0
+ 576 547
= 13662 0
= 1636 2121
refl 1636
law 13665
subst 13664 547 547 2198 13666
= 13662 6026
refl 13662
law 13669
subst 13668 576 577 11654 13670
subst 13663 1636 1636 13667 13671
subst 13663 1636 674 2087 13672
+ 576 2185
= 13674 11661
refl 13674
law 13676
subst 13675 2185 547 2186 13677
= 13660 6181
= 13659 539
refl 13659
law 13681
subst 13680 571 573 2087 13682
refl 13660
law 13684
subst 13679 13659 576 13683 13685
subst 13661 13674 13662 13678 13686
subst 13661 13662 674 13673 13687
* 547 7053
+ 13659 2098
= 13689 13690
spec 6200 569 6201
spec 13691 57 13692
subst 13658 13660 674 13688 13693
subst 10201 670 670 9281 10212
subst 13658 1638 674 13694 13695
mp 1639 13657 13696
intro 13697
= 1636 0
+ 12091 5995
= 13700 0
= 13700 6009
refl 13700
law 13703
subst 13702 12091 673 12100 13704
subst 13701 11868 674 11872 13705
subst 13701 674 674 11867 13706
+ 577 3121
+ 12091 5
= 13708 13709
spec 12562 1 12563
spec 13710 1 13711
subst 13699 13700 674 13707 13712
= 1636 6026
subst 13714 577 577 9483 13666
subst 13699 1636 1636 13667 13715
subst 13699 1636 674 13713 13716
mp 1637 13698 13717
intro 13718
= 1634 0
* 232 1630
+ 13721 2185
= 13722 0
+ 1542 547
= 13724 0
+ 1543 0
= 1632 13726
refl 1632
law 13728
subst 13727 547 547 2198 13729
= 13724 6026
= 0 1543
spec 3 1542 2087
refl 1543
law 13734
subst 13732 1543 1542 13733 13735
refl 13724
law 13737
subst 13731 1542 1543 13736 13738
subst 13725 1632 1632 13730 13739
subst 13725 1632 1626 2087 13740
+ 1542 2185
+ 1542 0
= 13742 13743
refl 13742
law 13745
subst 13744 2185 547 2186 13746
= 13722 6181
= 13721 539
refl 13721
law 13750
subst 13749 1630 1534 2087 13751
refl 13722
law 13753
subst 13748 13721 1542 13752 13754
subst 13723 13742 13724 13747 13755
subst 13723 13724 1626 13741 13756
* 547 11614
+ 13721 2098
= 13758 13759
spec 6200 1530 6201
spec 13760 57 13761
subst 13720 13722 1626 13757 13762
subst 2425 1622 1622 2509 2514
subst 13720 1634 1626 13763 13764
mp 1635 13719 13765
intro 13766
= 1632 0
* 232 1621
+ 13769 5995
= 13770 0
= 0 1626
refl 1626
law 13773
subst 13772 1626 1626 13774 13774
+ 1625 5995
+ 1625 0
= 13776 13777
refl 13776
law 13779
subst 13778 5995 1 6005 13780
= 13770 6009
= 13769 539
refl 13769
law 13784
subst 13783 1621 1622 2087 13785
refl 13770
law 13787
subst 13782 13769 1625 13786 13788
subst 13771 13776 1626 13781 13789
subst 13771 1626 1626 13775 13790
+ 1543 3121
+ 13769 5
= 13792 13793
+ 1542 8
+ 13795 3121
+ 13769 11
= 13796 13797
all 13798
+ 13795 529
+ 1534 20
* 232 13801
+ 13802 11
= 13800 13803
all 13804
all 13805
spec 537 1534 2087
spec 13806 57 13807
spec 13799 1 13808
spec 13794 1 13809
subst 13768 13770 1626 13791 13810
= 1632 6026
subst 13812 1543 1543 13735 13729
subst 13768 1632 1632 13730 13813
subst 13768 1632 1626 13811 13814
mp 1633 13767 13815
intro 13816
= 1630 0
* 232 1628
+ 13819 11548
= 13820 0
+ 1533 11548
= 13822 11614
refl 13822
law 13824
subst 13823 11548 1 11567 13825
= 13820 11571
= 13819 539
refl 13819
law 13829
subst 13828 1628 1530 2087 13830
refl 13820
law 13832
subst 13827 13819 1533 13831 13833
subst 13821 13822 1534 13826 13834
subst 13821 1534 1534 11612 13835
* 547 8950
+ 13819 2098
= 13837 13838
spec 6200 1106 6201
spec 13839 1 13840
subst 13818 13820 1534 13836 13841
subst 2434 1530 1530 2494 2499
subst 13818 1630 1534 13842 13843
mp 1631 13817 13844
intro 13845
= 1628 0
+ 9999 11548
= 13848 0
subst 2443 1529 1530 10011 2494
subst 2435 2436 2436 2442 13850
subst 2435 2436 1530 2437 13851
+ 1529 11548
= 13853 8950
refl 13853
law 13855
subst 13854 11548 1 11567 13856
= 13848 11571
refl 13848
law 13859
subst 13858 9999 1529 10026 13860
subst 13849 13853 1530 13857 13861
subst 13849 1530 1530 13852 13862
spec 10034 1 10035
subst 13847 13848 1530 13863 13864
subst 2445 1106 1106 2479 2484
subst 13847 1628 1530 13865 13866
mp 1629 13846 13867
intro 13868
= 1624 0
* 232 1619
+ 13871 545
= 13872 0
+ 1542 232
= 13874 0
+ 13769 1
= 13876 0
= 1626 13777
subst 13878 1 1 2135 13774
= 13876 2
refl 13876
law 13881
subst 13880 13769 1625 13786 13882
subst 13877 1626 1626 13879 13883
subst 13877 1626 1626 13775 13884
spec 543 1534 2087
subst 13875 13876 1626 13885 13886
+ 1542 545
= 13888 13743
refl 13888
law 13890
subst 13889 545 232 3327 13891
= 13872 4030
= 13871 539
refl 13871
law 13895
subst 13894 1619 1534 2087 13896
refl 13872
law 13898
subst 13893 13871 1542 13897 13899
subst 13873 13888 13874 13892 13900
subst 13873 13874 1626 13887 13901
+ 1492 5914
+ 13871 300
= 13903 13904
+ 1488 8
+ 13906 5914
+ 13871 11
= 13907 13908
all 13909
+ 13906 529
+ 667 20
* 232 13912
+ 13913 11
= 13911 13914
all 13915
all 13916
spec 537 667 2087
spec 13917 651 13918
spec 13910 57 13919
spec 13905 57 13920
subst 13870 13872 1626 13902 13921
= 1624 2399
refl 1624
law 13924
subst 13923 704 704 4070 13925
= 1624 7654
subst 13927 1492 1492 2303 13925
subst 13870 1624 1624 13926 13928
subst 13870 1624 1626 13922 13929
mp 1627 13869 13930
intro 13931
= 1621 0
+ 1534 6076
= 13934 0
+ 13345 5776
= 13936 0
= 13936 5787
refl 13936
law 13939
subst 13938 13345 1533 13379 13940
subst 13937 12492 1622 12496 13941
subst 13937 1622 1622 11951 13942
+ 1534 7777
+ 13345 5
= 13944 13945
spec 13391 1 13392
spec 13946 57 13947
subst 13935 13936 1622 13943 13948
subst 2428 57 6076 6146 2430
= 1621 524
subst 13951 1534 1534 11608 2430
subst 13933 1621 13934 13950 13952
subst 13933 13934 1622 13949 13953
mp 1623 13932 13954
intro 13955
= 1619 0
+ 11733 545
= 13958 0
+ 1643 232
= 13960 0
+ 12298 1
= 13962 0
= 1534 11614
subst 13964 1 1 2135 11608
= 13962 2
refl 13962
law 13967
subst 13966 12298 1533 12305 13968
subst 13963 1534 1534 13965 13969
subst 13963 1534 1534 12218 13970
spec 543 1613 2087
subst 13961 13962 1534 13971 13972
+ 1643 545
= 13974 11375
refl 13974
law 13976
subst 13975 545 232 3327 13977
= 13958 4030
refl 13958
law 13980
subst 13979 11733 1643 11740 13981
subst 13959 13974 13960 13978 13982
subst 13959 13960 1534 13973 13983
+ 667 5870
+ 11733 300
= 13985 13986
spec 11753 57 11762
spec 13987 57 13988
subst 13957 13958 1534 13984 13989
+ 667 0
= 1619 13991
refl 1619
law 13993
subst 13992 651 651 5837 13994
= 1619 5841
subst 13996 667 667 2288 13994
subst 13957 1619 1619 13995 13997
subst 13957 1619 1534 13990 13998
mp 1620 13956 13999
intro 14000
= 1617 0
+ 1613 6076
= 14003 0
+ 13621 545
= 14005 0
= 14005 4030
refl 14005
law 14008
subst 14007 13621 673 13634 14009
subst 14006 12545 12531 12549 14010
subst 14006 12531 1530 12544 14011
+ 1613 7777
+ 13621 300
= 14013 14014
spec 13646 57 13647
spec 14015 57 14016
subst 14004 14005 1530 14012 14017
+ 1613 0
= 1617 14019
refl 1617
law 14021
subst 14020 57 6076 6146 14022
= 1617 524
subst 14024 1613 1613 10222 14022
subst 14002 1617 14003 14023 14025
subst 14002 14003 1530 14018 14026
mp 1618 14001 14027
intro 14028
= 1615 0
+ 670 6076
= 14031 0
* 232 2143
+ 14033 545
= 14034 0
+ 572 232
= 14036 0
+ 9245 1
= 14038 0
= 0 1106
subst 14040 1106 1106 2479 2479
= 1106 7814
subst 14042 1 1 2135 2479
= 14038 2
refl 14038
law 14045
subst 14044 9245 1105 9257 14046
subst 14039 1106 1106 14043 14047
subst 14039 1106 1106 14041 14048
spec 543 569 2087
subst 14037 14038 1106 14049 14050
+ 572 545
= 14052 7053
refl 14052
law 14054
subst 14053 545 232 3327 14055
= 14034 4030
= 14033 539
refl 14033
law 14059
subst 14058 2143 569 2144 14060
refl 14034
law 14062
subst 14057 14033 572 14061 14063
subst 14035 14052 14036 14056 14064
subst 14035 14036 1106 14051 14065
+ 670 7777
+ 14033 300
= 14067 14068
+ 7113 7777
+ 14033 11
= 14070 14071
all 14072
spec 7124 1 7125
spec 14073 57 14074
spec 14069 57 14075
subst 14032 14034 1106 14066 14076
= 1615 9274
refl 1615
law 14079
subst 14078 57 6076 6146 14080
= 1615 524
subst 14082 670 670 9281 14080
subst 14030 1615 14031 14081 14083
subst 14030 14031 1106 14077 14084
mp 1616 14029 14085
intro 14086
= 1612 0
+ 12091 3178
= 14089 0
= 14089 6091
refl 14089
law 14092
subst 14091 12091 673 12100 14093
subst 14090 12419 1613 12423 14094
subst 14090 1613 1613 12418 14095
spec 12558 1 12564
subst 14088 14089 1613 14096 14097
= 1612 12567
refl 1612
law 14100
subst 14099 547 547 2198 14101
= 1612 6026
subst 14103 609 609 2273 14101
subst 14088 1612 1612 14102 14104
subst 14088 1612 1613 14098 14105
mp 1614 14087 14106
intro 14107
= 11 732
imp 14109 89
all 14110
imp 14111 89
imp 1604 89
imp 14112 14113
imp 237 14114
all 14115
s 1492
+ 14117 0
* 737 737
= 14118 14119
imp 14120 89
all 14121
imp 14122 89
= 14118 312
imp 14124 89
all 14125
imp 14126 89
imp 209 14113
imp 237 14128
all 14129
imp 14130 1611
imp 14127 14131
imp 1600 14132
spec 522 1492 2087
spec 14133 732 14134
+ 232 635
= 14136 1492
spec 1598 635 2087
= 14136 0
subst 1605 1492 1492 2306 2303
= 1508 2178
= 635 0
= 634 2336
refl 634
law 14144
subst 14143 57 57 2104 14145
= 635 524
refl 635
law 14148
subst 14147 616 617 2366 14149
subst 14142 634 634 14146 14150
subst 14142 634 635 2087 14151
refl 1508
law 14153
subst 14141 635 635 14152 14154
+ 0 635
= 14136 14156
refl 14136
law 14158
subst 14157 232 547 2087 14159
subst 14139 1508 1508 14155 14160
subst 14139 1508 1492 2087 14161
subst 14139 1492 1492 14140 14162
mp 14137 14138 14163
intro 14164
mp 1600 14135 14165
+ 14117 1103
= 14167 14119
spec 14121 1103 2087
= 14167 0
= 0 14119
= 14119 0
* 735 737
* 735 0
= 14173 14174
= 737 0
s 569
= 14177 0
spec 525 569 2087
subst 14178 734 735 2087 14179
= 737 198
refl 737
law 14182
subst 14181 732 569 2087 14183
subst 14176 14177 735 14180 14184
refl 14173
law 14186
subst 14175 737 735 14185 14187
* 0 737
= 14119 14189
refl 14119
law 14191
subst 14190 737 735 14185 14192
subst 14172 14173 1546 14188 14193
subst 14172 1546 1524 2087 14194
subst 14171 14119 1524 14195 14192
+ 682 0
= 1522 14197
= 1103 0
= 1512 13032
refl 1512
law 14201
subst 14200 57 57 2104 14202
= 1103 524
= 938 0
= 937 2098
refl 937
law 14207
subst 14206 710 710 6810 14208
= 938 6814
refl 938
law 14211
subst 14210 232 547 2087 14212
subst 14205 937 937 14209 14213
subst 14205 937 939 2087 14214
subst 14204 938 939 14215 5950
subst 14199 1512 1512 14203 14216
subst 14199 1512 1103 2087 14217
refl 1522
law 14219
subst 14198 1103 1103 14218 14220
+ 0 1103
= 14167 14222
= 14117 0
spec 525 1492 2087
subst 14224 1510 682 2087 14225
= 14117 198
refl 14117
law 14228
subst 14227 1492 1492 2306 14229
subst 14224 14117 682 14226 14230
refl 14167
law 14232
subst 14223 14117 682 14231 14233
subst 14170 1522 1522 14221 14234
subst 14170 1522 1524 2087 14235
subst 14170 1524 14119 14196 14236
mp 14168 14169 14237
intro 14238
mp 14123 14166 14239
= 11 717
imp 14241 89
all 14242
imp 14243 89
imp 14244 89
+ 723 0
= 14246 8
imp 14247 89
all 14248
imp 14249 89
= 11 728
imp 14251 89
all 14252
imp 14253 89
imp 14254 89
+ 732 0
= 14256 8
imp 14257 89
all 14258
imp 14259 89
= 0 732
= 14256 664
imp 14262 89
all 14263
imp 14264 89
= 3830 732
imp 14266 89
all 14267
imp 14268 89
imp 14260 8083
imp 14269 14270
spec 8102 732 8103
spec 14271 664 14272
+ 690 690
= 14274 732
spec 14267 690 2087
= 14274 0
refl 732
law 14278
subst 14261 732 569 2087 14279
+ 565 690
= 14281 2156
refl 14281
law 14283
subst 14282 690 565 2087 14284
+ 0 690
= 14274 14286
refl 14274
law 14288
subst 14287 690 565 8117 14289
subst 14277 14281 1550 14285 14290
subst 14277 1550 569 2087 14291
subst 14277 569 732 14280 14292
mp 14275 14276 14293
intro 14294
mp 14269 14273 14295
* 732 0
= 14297 664
imp 14298 89
all 14299
imp 14300 89
= 14297 8
imp 14302 89
all 14303
imp 14304 89
imp 197 14260
imp 14305 14306
spec 454 732 2087
spec 14307 664 14308
* 732 569
+ 14310 664
= 14297 14311
imp 14312 89
all 14313
imp 14314 89
= 14297 14310
imp 14316 89
all 14317
imp 14318 89
+ 14310 8
= 14297 14320
imp 14321 89
all 14322
imp 14323 89
imp 14324 14305
imp 14319 14325
= 14297 20
imp 14327 89
all 14328
imp 14329 89
= 14297 21
imp 14331 89
all 14332
imp 14333 89
imp 14334 14305
imp 14330 14335
all 14336
spec 858 732 2087
spec 14337 14310 14338
spec 14326 664 14339
= 14310 14310
spec 14317 569 2087
refl 14310
law 14343
mp 14341 14342 14344
intro 14345
mp 14319 14340 14346
= 0 14311
= 14311 0
+ 587 664
+ 587 0
= 14350 14351
refl 14350
law 14353
subst 14352 664 662 2087 14354
= 14311 8187
= 14310 0
* 569 0
= 1161 14358
refl 1161
law 14360
subst 14359 569 569 2246 14361
= 14310 2250
subst 14363 732 569 2087 14344
subst 14357 1161 1161 14362 14364
subst 14357 1161 587 2087 14365
refl 14311
law 14367
subst 14356 14310 587 14366 14368
subst 14349 14350 1554 14355 14369
subst 14349 1554 1492 2087 14370
subst 14348 14311 1492 14371 14368
subst 2100 1492 14311 14372 2306
subst 1604 0 732 2087 2087
subst 14305 1492 14311 14373 14374
mp 14315 14347 14375
mp 14301 14309 14376
mp 8128 14377 8213
mp 14265 14296 14378
mp 8088 8089 14379
intro 14380
spec 218 732 3814
mp 14112 14382 2087
mp 14260 14383 2087
mp 14261 14381 14384
intro 14385
spec 225 728 5131
mp 14255 14387 2087
mp 14260 14386 14388
mp 89 2087 14389
intro 14390
= 11 723
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
+ 728 0
= 14397 8
imp 14398 89
all 14399
imp 14400 89
= 0 728
= 10597 690
imp 14403 89
all 14404
imp 14405 89
spec 186 690 2087
= 14397 690
imp 14408 89
all 14409
imp 14410 89
= 10597 728
imp 14412 89
all 14413
imp 14414 89
imp 14401 10601
imp 14415 14416
= 10597 20
imp 14418 89
all 14419
imp 14420 89
imp 113 10601
imp 14421 14422
all 14423
spec 130 695 2087
spec 14424 728 14425
spec 14417 690 14426
+ 695 659
= 14428 728
spec 14413 659 2087
= 14428 0
refl 728
law 14432
subst 14402 728 726 2087 14433
+ 693 659
= 14435 7732
refl 14435
law 14437
subst 14436 659 657 2087 14438
= 14428 10287
refl 14428
law 14441
subst 14440 695 693 8040 14442
subst 14431 14435 1556 14439 14443
subst 14431 1556 726 2087 14444
subst 14431 726 728 14434 14445
mp 14429 14430 14446
intro 14447
mp 14415 14427 14448
= 690 1
imp 14450 89
* 728 0
= 14452 690
imp 14453 89
all 14454
imp 14455 89
= 14452 8
imp 14457 89
all 14458
imp 14459 89
imp 197 14401
imp 14460 14461
spec 454 728 2087
spec 14462 690 14463
* 728 735
+ 14465 690
= 14452 14466
imp 14467 89
all 14468
imp 14469 89
= 14452 14465
imp 14471 89
all 14472
imp 14473 89
+ 14465 8
= 14452 14475
imp 14476 89
all 14477
imp 14478 89
imp 14479 14460
imp 14474 14480
= 14452 20
imp 14482 89
all 14483
imp 14484 89
= 14452 21
imp 14486 89
all 14487
imp 14488 89
imp 14489 14460
imp 14485 14490
all 14491
spec 858 728 2087
spec 14492 14465 14493
spec 14481 690 14494
= 14465 14465
spec 14472 735 2087
refl 14465
law 14498
mp 14496 14497 14499
intro 14500
mp 14474 14495 14501
= 0 14466
= 14466 0
+ 1137 690
+ 1137 0
= 14505 14506
refl 14505
law 14508
subst 14507 690 565 2087 14509
= 14466 14286
= 14465 0
* 726 0
= 1186 14513
refl 1186
law 14515
subst 14514 735 735 2467 14516
= 14465 2471
subst 14518 728 726 2087 14499
subst 14512 1186 1186 14517 14519
subst 14512 1186 1137 2087 14520
refl 14466
law 14522
subst 14511 14465 1137 14521 14523
subst 14504 14505 1560 14510 14524
subst 14504 1560 1492 2087 14525
subst 14503 14466 1492 14526 14523
subst 2100 1492 14466 14527 2306
subst 1604 0 728 2087 2087
subst 14460 1492 14466 14528 14529
mp 14470 14502 14530
mp 14456 14464 14531
nz 664
law 14533
mp 14451 14532 14534
mp 14411 14449 14535
mp 14406 14407 14536
intro 14537
spec 218 728 3814
mp 14254 14539 2087
mp 14401 14540 2087
mp 14402 14538 14541
intro 14542
spec 225 723 5131
mp 14396 14544 2087
mp 14401 14543 14545
mp 89 2087 14546
intro 14547
= 0 723
= 4084 706
imp 14550 89
all 14551
imp 14552 89
spec 186 706 2087
= 14246 706
imp 14555 89
all 14556
imp 14557 89
= 4084 723
imp 14559 89
all 14560
imp 14561 89
= 4084 8
imp 14563 89
all 14564
imp 14565 89
imp 14250 14566
imp 14562 14567
= 4084 20
imp 14569 89
all 14570
imp 14571 89
imp 113 14566
imp 14572 14573
all 14574
spec 130 712 2087
spec 14575 723 14576
spec 14568 706 14577
+ 712 232
= 14579 723
spec 14560 232 2087
= 14579 0
refl 723
law 14583
subst 14549 723 721 2087 14584
+ 710 232
= 14586 6759
refl 14586
law 14588
subst 14587 232 547 2087 14589
= 14579 4656
refl 14579
law 14592
subst 14591 712 710 10269 14593
subst 14582 14586 1063 14590 14594
subst 14582 1063 721 2087 14595
subst 14582 721 723 14585 14596
mp 14580 14581 14597
intro 14598
mp 14562 14578 14599
= 706 1
imp 14601 89
* 723 0
= 14603 706
imp 14604 89
all 14605
imp 14606 89
= 14603 8
imp 14608 89
all 14609
imp 14610 89
imp 197 14250
imp 14611 14612
spec 454 723 2087
spec 14613 706 14614
* 723 741
+ 14616 706
= 14603 14617
imp 14618 89
all 14619
imp 14620 89
= 14603 14616
imp 14622 89
all 14623
imp 14624 89
+ 14616 8
= 14603 14626
imp 14627 89
all 14628
imp 14629 89
imp 14630 14611
imp 14625 14631
= 14603 20
imp 14633 89
all 14634
imp 14635 89
= 14603 21
imp 14637 89
all 14638
imp 14639 89
imp 14640 14611
imp 14636 14641
all 14642
spec 858 723 2087
spec 14643 14616 14644
spec 14632 706 14645
= 14616 14616
spec 14623 741 2087
refl 14616
law 14649
mp 14647 14648 14650
intro 14651
mp 14625 14646 14652
= 0 14617
= 14617 0
+ 956 706
+ 956 0
= 14656 14657
refl 14656
law 14659
subst 14658 706 704 2087 14660
= 14617 2528
= 14616 0
* 721 0
= 1216 14664
refl 1216
law 14666
subst 14665 741 741 2704 14667
= 14616 2708
subst 14669 723 721 2087 14650
subst 14663 1216 1216 14668 14670
subst 14663 1216 956 2087 14671
refl 14617
law 14673
subst 14662 14616 956 14672 14674
subst 14655 14656 1562 14661 14675
subst 14655 1562 1492 2087 14676
subst 14654 14617 1492 14677 14674
subst 2100 1492 14617 14678 2306
subst 1604 0 723 2087 2087
subst 14611 1492 14617 14679 14680
mp 14621 14653 14681
mp 14607 14615 14682
nz 701
law 14684
mp 14602 14683 14685
mp 14558 14600 14686
mp 14553 14554 14687
intro 14688
spec 218 723 3814
mp 14395 14690 2087
mp 14250 14691 2087
mp 14549 14689 14692
mp 89 2087 14693
intro 14694
mp 14396 14548 14695
intro 14696
dne 14697
mp 89 2087 14698
intro 14699
mp 14255 14391 14700
intro 14701
dne 14702
intro 14703
spec 225 717 5131
mp 14245 14705 2087
mp 14250 14704 14706
mp 89 2087 14707
intro 14708
imp 10155 89
= 11 712
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
+ 717 0
= 14716 8
imp 14717 89
all 14718
imp 14719 89
= 0 717
= 14716 644
imp 14722 89
all 14723
imp 14724 89
= 3457 717
imp 14726 89
all 14727
imp 14728 89
imp 14720 5437
imp 14729 14730
spec 5456 717 5457
spec 14731 644 14732
+ 648 695
= 14734 717
spec 14727 695 2087
= 14734 0
refl 717
law 14738
subst 14721 717 715 2087 14739
+ 561 695
= 14741 2167
refl 14741
law 14743
subst 14742 695 693 2087 14744
= 14734 4211
refl 14734
law 14747
subst 14746 648 561 5468 14748
subst 14737 14741 1566 14745 14749
subst 14737 1566 715 2087 14750
subst 14737 715 717 14740 14751
mp 14735 14736 14752
intro 14753
mp 14729 14733 14754
* 717 0
= 14756 644
imp 14757 89
all 14758
imp 14759 89
= 14756 8
imp 14761 89
all 14762
imp 14763 89
imp 197 14720
imp 14764 14765
spec 454 717 2087
spec 14766 644 14767
* 717 752
+ 14769 644
= 14756 14770
imp 14771 89
all 14772
imp 14773 89
= 14756 14769
imp 14775 89
all 14776
imp 14777 89
+ 14769 8
= 14756 14779
imp 14780 89
all 14781
imp 14782 89
imp 14783 14764
imp 14778 14784
= 14756 20
imp 14786 89
all 14787
imp 14788 89
= 14756 21
imp 14790 89
all 14791
imp 14792 89
imp 14793 14764
imp 14789 14794
all 14795
spec 858 717 2087
spec 14796 14769 14797
spec 14785 644 14798
= 14769 14769
spec 14776 752 2087
refl 14769
law 14802
mp 14800 14801 14803
intro 14804
mp 14778 14799 14805
= 0 14770
= 14770 0
+ 617 644
= 14809 2336
refl 14809
law 14811
subst 14810 644 642 2087 14812
= 14770 2735
= 14769 0
* 715 0
= 1250 14816
= 752 0
+ 752 1
spec 3 752 2087
= 14819 5410
refl 14819
law 14822
subst 14821 1 1 2135 14823
= 752 2
= 751 0
= 1232 2098
subst 5904 698 699 8745 5908
subst 5896 5897 5897 5903 14828
subst 5896 5897 699 5898 14829
refl 1232
law 14831
subst 14827 699 699 14830 14832
* 0 699
= 751 14834
refl 751
law 14836
subst 14835 232 547 2087 14837
subst 14826 1232 1232 14833 14838
subst 14826 1232 752 2087 14839
subst 14825 751 752 14840 5846
subst 14818 14819 14819 14824 14841
subst 14818 14819 752 14820 14842
refl 1250
law 14844
subst 14817 752 752 14843 14845
* 0 752
= 14769 14847
subst 14848 717 715 2087 14803
subst 14815 1250 1250 14846 14849
subst 14815 1250 617 2087 14850
refl 14770
law 14852
subst 14814 14769 617 14851 14853
subst 14808 14809 1568 14813 14854
subst 14808 1568 1492 2087 14855
subst 14807 14770 1492 14856 14853
subst 2100 1492 14770 14857 2306
subst 1604 0 717 2087 2087
subst 14764 1492 14770 14858 14859
mp 14774 14806 14860
mp 14760 14768 14861
mp 5477 14862 5555
mp 14725 14755 14863
mp 5442 5443 14864
intro 14865
spec 218 717 3814
mp 14244 14867 2087
mp 14720 14868 2087
mp 14721 14866 14869
intro 14870
spec 225 712 5131
mp 14715 14872 2087
mp 14720 14871 14873
mp 89 2087 14874
intro 14875
= 0 712
= 4084 712
imp 14878 89
all 14879
imp 14880 89
imp 14566 14566
imp 14881 14882
spec 14575 712 14576
spec 14883 706 14884
+ 712 1
= 14886 712
spec 14879 1 2087
= 14886 0
subst 14877 712 710 2087 4495
= 14886 2
refl 14886
law 14892
subst 14891 712 710 10269 14893
subst 14889 6757 6757 6763 14894
subst 14889 6757 710 6758 14895
subst 14889 710 712 14890 14896
mp 14887 14888 14897
intro 14898
mp 14881 14885 14899
* 712 0
= 14901 706
imp 14902 89
all 14903
imp 14904 89
= 14901 8
imp 14906 89
all 14907
imp 14908 89
imp 197 14566
imp 14909 14910
spec 454 712 2087
spec 14911 706 14912
* 712 757
+ 14914 706
= 14901 14915
imp 14916 89
all 14917
imp 14918 89
= 14901 14914
imp 14920 89
all 14921
imp 14922 89
+ 14914 8
= 14901 14924
imp 14925 89
all 14926
imp 14927 89
imp 14928 14909
imp 14923 14929
= 14901 20
imp 14931 89
all 14932
imp 14933 89
= 14901 21
imp 14935 89
all 14936
imp 14937 89
imp 14938 14909
imp 14934 14939
all 14940
spec 858 712 2087
spec 14941 14914 14942
spec 14930 706 14943
= 14914 14914
spec 14921 757 2087
refl 14914
law 14947
mp 14945 14946 14948
intro 14949
mp 14923 14944 14950
= 0 14915
= 14915 0
= 14915 2528
= 14914 0
= 1281 10262
= 757 0
= 756 5410
refl 756
law 14959
subst 14958 57 57 2104 14960
= 757 524
subst 14962 751 752 14840 7447
subst 14957 756 756 14961 14963
subst 14957 756 757 2087 14964
refl 1281
law 14966
subst 14956 757 757 14965 14967
* 0 757
= 14914 14969
subst 14970 712 710 2087 14948
subst 14955 1281 1281 14968 14971
subst 14955 1281 956 2087 14972
refl 14915
law 14974
subst 14954 14914 956 14973 14975
subst 14953 14656 1562 14661 14976
subst 14953 1562 1492 2087 14977
subst 14952 14915 1492 14978 14975
subst 2100 1492 14915 14979 2306
subst 1604 0 712 2087 2087
subst 14909 1492 14915 14980 14981
mp 14919 14951 14982
mp 14905 14913 14983
mp 14602 14984 14685
mp 14553 14900 14985
mp 14553 14554 14986
intro 14987
spec 218 712 3814
mp 14714 14989 2087
mp 14566 14990 2087
mp 14877 14988 14991
mp 89 2087 14992
intro 14993
mp 14715 14876 14994
intro 14995
dne 14996
intro 14997
spec 225 706 5131
mp 14710 14999 2087
mp 14566 14998 15000
mp 89 2087 15001
intro 15002
= 2871 701
imp 15004 89
all 15005
imp 15006 89
spec 186 701 2087
= 2871 706
imp 15009 89
all 15010
imp 15011 89
imp 10324 10324
imp 15012 15013
= 2871 20
imp 15015 89
all 15016
imp 15017 89
imp 113 10324
imp 15018 15019
all 15020
spec 130 706 2087
spec 15021 706 15022
spec 15014 701 15023
+ 706 1
= 15025 706
spec 15010 1 2087
= 15025 0
+ 704 1
spec 3 704 2087
= 15029 2912
refl 15029
law 15032
subst 15031 1 1 2135 15033
= 15025 2
s 699
= 15036 0
spec 525 699 2087
subst 15037 703 704 2087 15038
subst 4151 701 699 2087 4199
subst 4108 15036 704 15039 15040
refl 15025
law 15042
subst 15035 706 704 15041 15043
subst 15028 15029 15029 15034 15044
subst 15028 15029 704 15030 15045
subst 15028 704 706 10341 15046
mp 15026 15027 15047
intro 15048
mp 15012 15024 15049
= 701 1
imp 15051 89
= 10357 701
imp 15053 89
all 15054
imp 15055 89
spec 10367 701 10368
* 706 768
+ 15058 701
= 10357 15059
imp 15060 89
all 15061
imp 15062 89
= 10357 15058
imp 15064 89
all 15065
imp 15066 89
+ 15058 8
= 10357 15068
imp 15069 89
all 15070
imp 15071 89
imp 15072 10365
imp 15067 15073
spec 10397 15058 10398
spec 15074 701 15075
= 15058 15058
spec 15065 768 2087
refl 15058
law 15079
mp 15077 15078 15080
intro 15081
mp 15067 15076 15082
= 0 15059
= 15059 0
+ 814 701
+ 814 0
= 15086 15087
refl 15086
law 15089
subst 15088 701 699 2087 15090
+ 0 701
= 15059 15092
= 15058 0
= 1310 10418
refl 1310
law 15096
subst 15095 768 768 8763 15097
= 15058 8767
subst 15099 706 704 2087 15080
subst 15094 1310 1310 15098 15100
subst 15094 1310 814 2087 15101
refl 15059
law 15103
subst 15093 15058 814 15102 15104
subst 15085 15086 1570 15091 15105
subst 15085 1570 1492 2087 15106
subst 15084 15059 1492 15107 15104
subst 2100 1492 15059 15108 2306
subst 1604 0 706 2087 2087
subst 10365 1492 15059 15109 15110
mp 15063 15083 15111
mp 15056 15057 15112
nz 695
law 15114
mp 15052 15113 15115
mp 15007 15050 15116
mp 15007 15008 15117
intro 15118
mp 1969 15119 10444
intro 15120
mp 10324 15121 10448
mp 89 2087 15122
intro 15123
= 10311 644
imp 15125 89
all 15126
imp 15127 89
= 3457 701
imp 15129 89
all 15130
imp 15131 89
imp 10315 5437
imp 15132 15133
spec 5456 701 5457
spec 15134 644 15135
+ 648 659
= 15137 701
spec 15130 659 2087
= 15137 0
+ 561 659
= 15141 2167
refl 15141
law 15143
subst 15142 659 657 2087 15144
= 15137 10287
refl 15137
law 15147
subst 15146 648 561 5468 15148
subst 15140 15141 1572 15145 15149
subst 15140 1572 699 2087 15150
subst 15140 699 701 10469 15151
mp 15138 15139 15152
intro 15153
mp 15132 15136 15154
= 10485 644
imp 15156 89
all 15157
imp 15158 89
spec 10495 644 10496
* 701 977
+ 15161 644
= 10485 15162
imp 15163 89
all 15164
imp 15165 89
= 10485 15161
imp 15167 89
all 15168
imp 15169 89
+ 15161 8
= 10485 15171
imp 15172 89
all 15173
imp 15174 89
imp 15175 10493
imp 15170 15176
spec 10525 15161 10526
spec 15177 644 15178
= 15161 15161
spec 15168 977 2087
refl 15161
law 15182
mp 15180 15181 15183
intro 15184
mp 15170 15179 15185
= 0 15162
= 15162 0
= 15162 2735
= 15161 0
= 1335 10545
= 977 0
+ 977 1
spec 3 977 2087
= 15193 11067
refl 15193
law 15196
subst 15195 1 1 2135 15197
= 977 2
refl 977
law 15200
subst 15199 873 977 11083 15201
subst 15192 15193 15193 15198 15202
subst 15192 15193 977 15194 15203
refl 1335
law 15205
subst 15191 977 977 15204 15206
* 0 977
= 15161 15208
subst 15209 701 699 2087 15183
subst 15190 1335 1335 15207 15210
subst 15190 1335 617 2087 15211
refl 15162
law 15213
subst 15189 15161 617 15212 15214
subst 15188 14809 1568 14813 15215
subst 15188 1568 1492 2087 15216
subst 15187 15162 1492 15217 15214
subst 2100 1492 15162 15218 2306
subst 1604 0 701 2087 2087
subst 10493 1492 15162 15219 15220
mp 15166 15186 15221
mp 15159 15160 15222
mp 5477 15223 5555
mp 15128 15155 15224
mp 5442 5443 15225
intro 15226
mp 10452 15227 10583
mp 89 2087 15228
intro 15229
mp 10320 15124 15230
intro 15231
dne 15232
mp 89 2087 15233
intro 15234
mp 14710 15003 15235
intro 15236
dne 15237
mp 89 2087 15238
intro 15239
mp 14245 14709 15240
intro 15241
dne 15242
intro 15243
mp 10315 15244 10592
mp 89 2087 15245
intro 15246
* 695 889
+ 15248 232
= 10635 15249
imp 15250 89
all 15251
imp 15252 89
= 10635 15248
imp 15254 89
all 15255
imp 15256 89
+ 15248 8
= 10635 15258
imp 15259 89
all 15260
imp 15261 89
imp 15262 10643
imp 15257 15263
spec 10675 15248 10676
spec 15264 232 15265
= 15248 15248
spec 15255 889 2087
refl 15248
law 15269
mp 15267 15268 15270
intro 15271
mp 15257 15266 15272
= 0 15249
= 15249 0
+ 635 232
+ 635 0
= 15276 15277
refl 15276
law 15279
subst 15278 232 547 2087 15280
= 15249 4656
= 15248 0
= 1580 8033
= 889 0
= 1576 9328
refl 1576
law 15287
subst 15286 57 57 2104 15288
= 889 524
= 777 0
= 1067 2098
refl 1067
law 15293
subst 15292 721 721 8556 15294
= 777 8560
refl 777
law 15297
subst 15296 232 547 2087 15298
subst 15291 1067 1067 15295 15299
subst 15291 1067 778 2087 15300
refl 889
law 15302
subst 15290 777 778 15301 15303
subst 15285 1576 1576 15289 15304
subst 15285 1576 889 2087 15305
refl 1580
law 15307
subst 15284 889 889 15306 15308
* 0 889
= 15248 15310
subst 15311 695 693 2087 15270
subst 15283 1580 1580 15309 15312
subst 15283 1580 635 2087 15313
refl 15249
law 15315
subst 15282 15248 635 15314 15316
subst 15275 15276 1582 15281 15317
subst 15275 1582 1492 2087 15318
subst 15274 15249 1492 15319 15316
subst 2100 1492 15249 15320 2306
subst 1604 0 695 2087 2087
subst 10643 1492 15249 15321 15322
mp 15253 15273 15323
mp 10639 10647 15324
mp 4537 15325 4670
mp 10606 10634 15326
mp 4512 4513 15327
intro 15328
mp 10602 15329 10731
intro 15330
mp 10601 15331 10735
mp 89 2087 15332
intro 15333
* 690 573
+ 15335 664
= 8129 15336
imp 15337 89
all 15338
imp 15339 89
= 8129 15335
imp 15341 89
all 15342
imp 15343 89
+ 15335 8
= 8129 15345
imp 15346 89
all 15347
imp 15348 89
imp 15349 8137
imp 15344 15350
spec 8169 15335 8170
spec 15351 664 15352
= 15335 15335
spec 15342 573 2087
refl 15335
law 15356
mp 15354 15355 15357
intro 15358
mp 15344 15353 15359
= 0 15336
= 15336 0
= 15336 8187
= 15335 0
= 1369 8191
refl 1369
law 15366
subst 15365 573 573 2261 15367
= 15335 2265
subst 15369 690 565 2087 15357
subst 15364 1369 1369 15368 15370
subst 15364 1369 587 2087 15371
refl 15336
law 15373
subst 15363 15335 587 15372 15374
subst 15362 14350 1554 14355 15375
subst 15362 1554 1492 2087 15376
subst 15361 15336 1492 15377 15374
subst 2100 1492 15336 15378 2306
subst 1604 0 690 2087 2087
subst 8137 1492 15336 15379 15380
mp 15340 15360 15381
mp 8133 8141 15382
mp 8128 15383 8213
mp 8088 8126 15384
mp 8088 8089 15385
intro 15386
mp 8084 15387 8220
mp 89 2087 15388
intro 15389
mp 10596 15334 15390
intro 15391
dne 15392
intro 15393
mp 8083 15394 8224
mp 89 2087 15395
intro 15396
* 664 1199
+ 15398 648
= 8254 15399
imp 15400 89
all 15401
imp 15402 89
= 8254 15398
imp 15404 89
all 15405
imp 15406 89
+ 15398 8
= 8254 15408
imp 15409 89
all 15410
imp 15411 89
imp 15412 8262
imp 15407 15413
spec 8294 15398 8295
spec 15414 648 15415
= 15398 15398
spec 15405 1199 2087
refl 15398
law 15419
mp 15417 15418 15420
intro 15421
mp 15407 15416 15422
= 0 15399
= 15399 0
+ 595 648
+ 595 0
= 15426 15427
refl 15426
law 15429
subst 15428 648 561 2087 15430
= 15399 4465
= 15398 0
= 1393 6313
refl 1393
law 15435
subst 15434 1199 1199 2719 15436
= 15398 2723
subst 15438 664 662 2087 15420
subst 15433 1393 1393 15437 15439
subst 15433 1393 595 2087 15440
refl 15399
law 15442
subst 15432 15398 595 15441 15443
subst 15425 15426 1586 15431 15444
subst 15425 1586 1492 2087 15445
subst 15424 15399 1492 15446 15443
subst 2100 1492 15399 15447 2306
subst 1604 0 664 2087 2087
subst 8262 1492 15399 15448 15449
mp 15403 15423 15450
mp 10882 10883 15451
mp 10878 15452 10940
mp 10841 10876 15453
mp 10836 10837 15454
intro 15455
mp 1986 15456 8336
intro 15457
mp 8232 15458 8340
mp 89 2087 15459
intro 15460
* 659 1263
+ 15462 653
= 6402 15463
imp 15464 89
all 15465
imp 15466 89
= 6402 15462
imp 15468 89
all 15469
imp 15470 89
+ 15462 8
= 6402 15472
imp 15473 89
all 15474
imp 15475 89
imp 15476 6410
imp 15471 15477
spec 6442 15462 6443
spec 15478 653 15479
= 15462 15462
spec 15469 1263 2087
refl 15462
law 15483
mp 15481 15482 15484
intro 15485
mp 15471 15480 15486
= 0 15463
= 15463 0
+ 590 653
+ 590 0
= 15490 15491
refl 15490
law 15493
subst 15492 653 651 2087 15494
= 15463 2322
= 15462 0
= 1413 6458
= 1263 0
= 1262 7285
refl 1262
law 15501
subst 15500 57 57 2104 15502
= 1263 524
= 947 0
= 1260 2098
refl 1260
law 15507
subst 15506 757 757 14965 15508
= 947 14969
refl 947
law 15511
subst 15510 232 547 2087 15512
subst 15505 1260 1260 15509 15513
subst 15505 1260 948 2087 15514
refl 1263
law 15516
subst 15504 947 948 15515 15517
subst 15499 1262 1262 15503 15518
subst 15499 1262 1263 2087 15519
refl 1413
law 15521
subst 15498 1263 1263 15520 15522
* 0 1263
= 15462 15524
subst 15525 659 657 2087 15484
subst 15497 1413 1413 15523 15526
subst 15497 1413 590 2087 15527
refl 15463
law 15529
subst 15496 15462 590 15528 15530
subst 15489 15490 1588 15495 15531
subst 15489 1588 1492 2087 15532
subst 15488 15463 1492 15533 15530
subst 2100 1492 15463 15534 2306
subst 1604 0 659 2087 2087
subst 6410 1492 15463 15535 15536
mp 15467 15487 15537
mp 8390 8391 15538
mp 8386 15539 8449
mp 8347 8384 15540
mp 8347 8348 15541
intro 15542
mp 6369 15543 6484
mp 89 2087 15544
intro 15545
mp 8228 15461 15546
intro 15547
dne 15548
mp 89 2087 15549
intro 15550
mp 8079 15397 15551
intro 15552
dne 15553
intro 15554
mp 6368 15555 6488
mp 89 2087 15556
intro 15557
= 2993 644
imp 15559 89
all 15560
imp 15561 89
= 3457 653
imp 15563 89
all 15564
imp 15565 89
imp 6359 5437
imp 15566 15567
spec 5456 653 5457
spec 15568 644 15569
+ 648 57
= 15571 653
spec 15564 57 2087
= 15571 0
= 15571 524
refl 15571
law 15576
subst 15575 648 561 5468 15577
subst 15574 650 650 8731 15578
subst 15574 650 651 2087 15579
subst 15574 651 653 6508 15580
mp 15572 15573 15581
intro 15582
mp 15566 15570 15583
= 6530 644
imp 15585 89
all 15586
imp 15587 89
spec 6540 644 6541
* 653 1243
+ 15590 644
= 6530 15591
imp 15592 89
all 15593
imp 15594 89
= 6530 15590
imp 15596 89
all 15597
imp 15598 89
+ 15590 8
= 6530 15600
imp 15601 89
all 15602
imp 15603 89
imp 15604 6538
imp 15599 15605
spec 6570 15590 6571
spec 15606 644 15607
= 15590 15590
spec 15597 1243 2087
refl 15590
law 15611
mp 15609 15610 15612
intro 15613
mp 15599 15608 15614
= 0 15591
= 15591 0
= 15591 2735
= 15590 0
= 1429 5391
= 1243 0
+ 1243 1
spec 3 1243 2087
+ 1243 0
= 15622 15624
refl 15622
law 15626
subst 15625 1 1 2135 15627
= 1243 2
= 1242 0
= 1327 2098
refl 1327
law 15632
subst 15631 977 977 15204 15633
= 1242 15208
refl 1242
law 15636
subst 15635 232 547 2087 15637
subst 15630 1327 1327 15634 15638
subst 15630 1327 1243 2087 15639
refl 1243
law 15641
subst 15629 1242 1243 15640 15642
subst 15621 15622 15622 15628 15643
subst 15621 15622 1243 15623 15644
refl 1429
law 15646
subst 15620 1243 1243 15645 15647
* 0 1243
= 15590 15649
subst 15650 653 651 2087 15612
subst 15619 1429 1429 15648 15651
subst 15619 1429 617 2087 15652
refl 15591
law 15654
subst 15618 15590 617 15653 15655
subst 15617 14809 1568 14813 15656
subst 15617 1568 1492 2087 15657
subst 15616 15591 1492 15658 15655
subst 2100 1492 15591 15659 2306
subst 1604 0 653 2087 2087
subst 6538 1492 15591 15660 15661
mp 15595 15615 15662
mp 15588 15589 15663
mp 5477 15664 5555
mp 15562 15584 15665
mp 5442 5443 15666
intro 15667
mp 2001 15668 6617
intro 15669
mp 6359 15670 6626
mp 89 2087 15671
intro 15672
* 648 609
+ 15674 644
= 5478 15675
imp 15676 89
all 15677
imp 15678 89
= 5478 15674
imp 15680 89
all 15681
imp 15682 89
+ 15674 8
= 5478 15684
imp 15685 89
all 15686
imp 15687 89
imp 15688 5486
imp 15683 15689
spec 5517 15674 5518
spec 15690 644 15691
= 15674 15674
spec 15681 609 2087
refl 15674
law 15695
mp 15693 15694 15696
intro 15697
mp 15683 15692 15698
= 0 15675
= 15675 0
= 15675 2735
= 15674 0
= 1443 5535
refl 1443
law 15705
subst 15704 609 609 2276 15706
= 15674 2280
subst 15708 648 561 2087 15696
subst 15703 1443 1443 15707 15709
subst 15703 1443 617 2087 15710
refl 15675
law 15712
subst 15702 15674 617 15711 15713
subst 15701 14809 1568 14813 15714
subst 15701 1568 1492 2087 15715
subst 15700 15675 1492 15716 15713
subst 2100 1492 15675 15717 2306
subst 1604 0 648 2087 2087
subst 5486 1492 15675 15718 15719
mp 15679 15699 15720
mp 5482 5490 15721
mp 5477 15722 5555
mp 5442 5475 15723
mp 5442 5443 15724
intro 15725
mp 5438 15726 5562
mp 89 2087 15727
intro 15728
mp 6355 15673 15729
intro 15730
dne 15731
intro 15732
mp 5437 15733 5566
mp 89 2087 15734
intro 15735
* 644 1591
+ 15737 232
= 4538 15738
imp 15739 89
all 15740
imp 15741 89
= 4538 15737
imp 15743 89
all 15744
imp 15745 89
+ 15737 8
= 4538 15747
imp 15748 89
all 15749
imp 15750 89
imp 15751 4546
imp 15746 15752
spec 4577 15737 4578
spec 15753 232 15754
= 15737 15737
spec 15744 1591 2087
refl 15737
law 15758
mp 15756 15757 15759
intro 15760
mp 15746 15755 15761
= 0 15738
= 15738 0
= 15738 4656
= 15737 0
= 1595 5634
= 1591 0
+ 1401 0
= 1590 15769
refl 1590
law 15771
subst 15770 57 57 2104 15772
= 1591 524
= 1400 0
= 1403 2098
refl 1403
law 15777
subst 15776 1263 1263 15520 15778
= 1400 15524
refl 1400
law 15781
subst 15780 232 547 2087 15782
subst 15775 1403 1403 15779 15783
subst 15775 1403 1401 2087 15784
refl 1591
law 15786
subst 15774 1400 1401 15785 15787
subst 15768 1590 1590 15773 15788
subst 15768 1590 1591 2087 15789
refl 1595
law 15791
subst 15767 1591 1591 15790 15792
* 0 1591
= 15737 15794
subst 15795 644 642 2087 15759
subst 15766 1595 1595 15793 15796
subst 15766 1595 635 2087 15797
refl 15738
law 15799
subst 15765 15737 635 15798 15800
subst 15764 15276 1582 15281 15801
subst 15764 1582 1492 2087 15802
subst 15763 15738 1492 15803 15800
subst 2100 1492 15738 15804 2306
subst 1604 0 644 2087 2087
subst 4546 1492 15738 15805 15806
mp 15742 15762 15807
mp 4542 4550 15808
mp 4537 15809 4670
mp 4512 8672 15810
mp 4512 4513 15811
intro 15812
mp 2016 15813 5661
intro 15814
mp 4521 15815 5665
mp 89 2087 15816
intro 15817
= 539 1492
imp 15819 89
all 15820
imp 15821 89
= 539 1488
imp 15823 89
all 15824
imp 15825 89
= 539 13906
imp 15827 89
all 15828
imp 15829 89
imp 15830 3799
imp 15826 15831
spec 5716 1488 5717
spec 15832 57 15833
= 1488 1488
spec 15824 667 2087
mp 15835 15836 2298
intro 15837
mp 15826 15834 15838
subst 2100 1492 1492 14140 2306
subst 1604 0 232 2087 2087
subst 3799 1492 1492 15840 15841
mp 15822 15839 15842
mp 5684 5688 15843
mp 5597 15844 5656
mp 3439 5680 15845
mp 3439 3440 15846
intro 15847
mp 2031 15848 3817
mp 89 2087 15849
intro 15850
mp 5570 15818 15851
intro 15852
dne 15853
mp 89 2087 15854
intro 15855
mp 5433 15736 15856
intro 15857
dne 15858
mp 89 2087 15859
intro 15860
mp 6364 15558 15861
intro 15862
dne 15863
mp 89 2087 15864
intro 15865
mp 10310 15247 15866
intro 15867
dne 15868
intro 15869
intro 15870
intro 15871
gen 15872
mp 14116 14240 15873
mp 1611 14108 15874
intro 15875
= 1595 0
* 232 1462
+ 15878 6982
= 15879 0
+ 589 642
= 15881 0
= 1593 15491
refl 1593
law 15884
subst 15883 642 642 4063 15885
= 15881 4067
= 0 590
spec 3 589 2087
refl 590
law 15890
subst 15888 590 589 15889 15891
refl 15881
law 15893
subst 15887 589 590 15892 15894
subst 15882 1593 1593 15886 15895
subst 15882 1593 635 2087 15896
+ 589 6982
+ 589 0
= 15898 15899
refl 15898
law 15901
subst 15900 6982 642 7003 15902
= 15879 7007
= 15878 539
refl 15878
law 15906
subst 15905 1462 584 2087 15907
refl 15879
law 15909
subst 15904 15878 589 15908 15910
subst 15880 15898 15881 15903 15911
subst 15880 15881 635 15897 15912
+ 1400 0
* 642 15914
+ 15878 5634
= 15915 15916
spec 6933 1263 6934
spec 15917 57 15918
subst 15877 15879 635 15913 15919
subst 15767 1591 1591 15787 15792
subst 15877 1595 635 15920 15921
mp 1596 15876 15922
intro 15923
= 1593 0
* 232 611
+ 15926 5776
= 15927 0
= 0 635
subst 15929 635 635 14149 14149
+ 616 5776
+ 616 0
= 15931 15932
refl 15931
law 15934
subst 15933 5776 57 5783 15935
= 15927 5787
= 15926 539
refl 15926
law 15939
subst 15938 611 613 2087 15940
refl 15927
law 15942
subst 15937 15926 616 15941 15943
subst 15928 15931 635 15936 15944
subst 15928 635 635 15930 15945
+ 590 3121
+ 15926 5
= 15947 15948
+ 589 8
+ 15950 3121
+ 15926 11
= 15951 15952
all 15953
+ 15950 529
+ 584 20
* 232 15956
+ 15957 11
= 15955 15958
all 15959
all 15960
spec 537 584 2087
spec 15961 57 15962
spec 15954 1 15963
spec 15949 57 15964
subst 15925 15927 635 15946 15965
= 1593 4067
subst 15967 590 590 15891 15885
subst 15925 1593 1593 15886 15968
subst 15925 1593 635 15966 15969
mp 1594 15924 15970
intro 15971
= 1590 0
+ 1401 6076
= 15974 0
+ 1263 1
* 232 15976
+ 15977 5776
= 15978 0
= 0 1591
subst 15980 1591 1591 15787 15787
+ 1400 5776
= 15982 15914
refl 15982
law 15984
subst 15983 5776 57 5783 15985
= 15978 5787
= 15977 539
spec 3 1263 2087
refl 15977
law 15990
subst 15988 15976 1263 15989 15991
refl 15978
law 15993
subst 15987 15977 1400 15992 15994
subst 15979 15982 1591 15986 15995
subst 15979 1591 1591 15981 15996
+ 1401 7777
+ 15977 5
= 15998 15999
+ 1400 8
+ 16001 7777
+ 15977 11
= 16002 16003
all 16004
+ 16001 529
+ 1263 20
* 232 16007
+ 16008 11
= 16006 16009
all 16010
all 16011
spec 537 1263 2087
spec 16012 1 16013
spec 16005 1 16014
spec 16000 57 16015
subst 15975 15978 1591 15997 16016
subst 15770 57 6076 6146 15772
= 1590 524
refl 1401
law 16020
subst 16019 1401 1401 16021 15772
subst 15973 1590 15974 16018 16022
subst 15973 15974 1591 16017 16023
mp 1592 15972 16024
intro 16025
= 1588 0
* 232 1584
+ 16028 5776
= 16029 0
subst 1605 1492 1492 2303 2303
+ 1488 5776
+ 1488 0
= 16032 16033
refl 16032
law 16035
subst 16034 5776 57 5783 16036
= 16029 5787
= 16028 539
refl 16028
law 16040
subst 16039 1584 667 2087 16041
refl 16029
law 16043
subst 16038 16028 1488 16042 16044
subst 16030 16032 1492 16037 16045
subst 16030 1492 1492 16031 16046
+ 590 5870
+ 16028 5
= 16048 16049
+ 15950 5870
+ 16028 11
= 16051 16052
all 16053
spec 15961 547 15962
spec 16054 1 16055
spec 16050 57 16056
subst 16027 16029 1492 16047 16057
= 1588 15491
refl 1588
law 16060
subst 16059 651 651 5837 16061
= 1588 5841
subst 16063 590 590 15891 16061
subst 16027 1588 1588 16062 16064
subst 16027 1588 1492 16058 16065
mp 1589 16026 16066
intro 16067
= 1586 0
+ 16028 3178
= 16070 0
+ 1488 3178
= 16072 16033
refl 16072
law 16074
subst 16073 3178 57 3182 16075
= 16070 6091
refl 16070
law 16078
subst 16077 16028 1488 16042 16079
subst 16071 16072 1492 16076 16080
subst 16071 1492 1492 16031 16081
+ 595 5870
+ 16028 300
= 16083 16084
spec 16054 57 16055
spec 16085 1 16086
subst 16069 16070 1492 16082 16087
= 1586 15427
refl 1586
law 16090
subst 16089 561 561 2213 16091
= 1586 7042
refl 595
law 16094
subst 16093 595 595 16095 16091
subst 16069 1586 1586 16092 16096
subst 16069 1586 1492 16088 16097
mp 1587 16068 16098
intro 16099
= 1584 0
* 232 608
+ 16102 3178
= 16103 0
= 0 667
subst 16105 667 667 2288 2288
+ 612 3178
= 16107 11706
refl 16107
law 16109
subst 16108 3178 57 3182 16110
= 16103 6091
= 16102 539
refl 16102
law 16114
subst 16113 608 609 2087 16115
refl 16103
law 16117
subst 16112 16102 612 16116 16118
subst 16104 16107 667 16111 16119
subst 16104 667 667 16106 16120
+ 584 3121
+ 16102 300
= 16122 16123
+ 12237 3121
+ 16102 11
= 16125 16126
all 16127
spec 12248 57 12249
spec 16128 57 16129
spec 16124 1 16130
subst 16101 16103 667 16121 16131
+ 584 0
= 1584 16133
refl 1584
law 16135
subst 16134 547 547 2198 16136
= 1584 6026
refl 584
law 16139
subst 16138 584 584 16140 16136
subst 16101 1584 1584 16137 16141
subst 16101 1584 667 16132 16142
mp 1585 16100 16143
intro 16144
= 1582 0
* 232 666
+ 16147 3178
= 16148 0
= 16148 6091
= 16147 539
refl 16147
law 16152
subst 16151 666 667 2087 16153
refl 16148
law 16155
subst 16150 16147 1488 16154 16156
subst 16149 16072 1492 16076 16157
subst 16149 1492 1492 16031 16158
+ 635 3121
+ 16147 300
= 16160 16161
+ 616 8
+ 16163 3121
+ 16147 11
= 16164 16165
all 16166
+ 16163 529
+ 613 20
* 232 16169
+ 16170 11
= 16168 16171
all 16172
all 16173
spec 537 613 2087
spec 16174 57 16175
spec 16167 57 16176
spec 16162 1 16177
subst 16146 16148 1492 16159 16178
= 1582 15277
refl 1582
law 16181
subst 16180 547 547 2198 16182
= 1582 6026
subst 16184 635 635 14149 16182
subst 16146 1582 1582 16183 16185
subst 16146 1582 1492 16179 16186
mp 1583 16145 16187
intro 16188
= 1580 0
* 232 1347
+ 16191 9516
= 16192 0
+ 813 693
= 16194 0
= 1578 14657
refl 1578
law 16197
subst 16196 693 693 2686 16198
= 16194 9525
= 0 956
spec 3 813 2087
refl 956
law 16203
subst 16201 956 813 16202 16204
refl 16194
law 16206
subst 16200 813 956 16205 16207
subst 16195 1578 1578 16199 16208
subst 16195 1578 635 2087 16209
+ 813 9516
+ 813 0
= 16211 16212
refl 16211
law 16214
subst 16213 9516 693 9539 16215
= 16192 9543
= 16191 539
refl 16191
law 16219
subst 16218 1347 808 2087 16220
refl 16192
law 16222
subst 16217 16191 813 16221 16223
subst 16193 16211 16194 16216 16224
subst 16193 16194 635 16210 16225
* 693 9345
+ 16191 8033
= 16227 16228
spec 9562 721 9563
spec 16229 57 16230
subst 16190 16192 635 16226 16231
subst 15284 889 889 15303 15308
subst 16190 1580 635 16232 16233
mp 1581 16189 16234
intro 16235
= 1578 0
* 232 962
+ 16238 5776
= 16239 0
= 16239 5787
= 16238 539
refl 16238
law 16243
subst 16242 962 613 2087 16244
refl 16239
law 16246
subst 16241 16238 616 16245 16247
subst 16240 15931 635 15936 16248
subst 16240 635 635 15930 16249
+ 956 6086
+ 16238 5
= 16251 16252
+ 813 8
+ 16254 6086
+ 16238 11
= 16255 16256
all 16257
+ 16254 529
+ 808 20
* 232 16260
+ 16261 11
= 16259 16262
all 16263
all 16264
spec 537 808 2087
spec 16265 561 16266
spec 16258 1 16267
spec 16253 57 16268
subst 16237 16239 635 16250 16269
= 1578 9525
subst 16271 956 956 16204 16198
subst 16237 1578 1578 16199 16272
subst 16237 1578 635 16270 16273
mp 1579 16236 16274
intro 16275
= 1576 0
+ 778 6076
= 16278 0
* 232 8526
+ 16280 5776
= 16281 0
= 0 889
subst 16283 889 889 15303 15303
+ 777 5776
= 16285 9345
refl 16285
law 16287
subst 16286 5776 57 5783 16288
= 16281 5787
= 16280 539
refl 16280
law 16292
subst 16291 8526 721 8527 16293
refl 16281
law 16295
subst 16290 16280 777 16294 16296
subst 16282 16285 889 16289 16297
subst 16282 889 889 16284 16298
+ 778 7777
+ 16280 5
= 16300 16301
+ 9390 7777
+ 16280 11
= 16303 16304
all 16305
spec 9401 1 9402
spec 16306 1 16307
spec 16302 57 16308
subst 16279 16281 889 16299 16309
subst 15286 57 6076 6146 15288
= 1576 524
subst 16312 778 778 9337 15288
subst 16277 1576 16278 16311 16313
subst 16277 16278 889 16310 16314
mp 1577 16276 16315
intro 16316
= 1574 0
* 232 1357
+ 16319 3178
= 16320 0
= 16320 6091
= 16319 539
refl 16319
law 16324
subst 16323 1357 561 2087 16325
refl 16320
law 16327
subst 16322 16319 564 16326 16328
subst 16321 6085 693 6090 16329
subst 16321 693 693 6084 16330
+ 642 6967
+ 16319 300
= 16332 16333
+ 6051 6967
+ 16319 11
= 16335 16336
all 16337
spec 6061 642 6062
spec 16338 57 16339
spec 16334 1 16340
subst 16318 16320 693 16331 16341
= 1574 3093
refl 1574
law 16344
subst 16343 657 657 6794 16345
= 1574 7239
subst 16347 642 642 4063 16345
subst 16318 1574 1574 16346 16348
subst 16318 1574 693 16342 16349
mp 1575 16317 16350
intro 16351
= 1572 0
* 232 1293
+ 16354 5995
= 16355 0
+ 698 5995
= 16357 5914
refl 16357
law 16359
subst 16358 5995 1 6005 16360
= 16355 6009
= 16354 539
refl 16354
law 16364
subst 16363 1293 651 2087 16365
refl 16355
law 16367
subst 16362 16354 698 16366 16368
subst 16356 16357 699 16361 16369
subst 16356 699 699 7556 16370
+ 561 6967
+ 16354 5
= 16372 16373
+ 560 8
+ 16375 6967
+ 16354 11
= 16376 16377
all 16378
+ 16375 529
+ 547 20
* 232 16381
+ 16382 11
= 16380 16383
all 16384
all 16385
spec 537 547 2087
spec 16386 642 16387
spec 16379 1 16388
spec 16374 1 16389
subst 16353 16355 699 16371 16390
= 1572 2167
refl 1572
law 16393
subst 16392 657 657 6794 16394
= 1572 7239
subst 16396 561 561 2213 16394
subst 16353 1572 1572 16395 16397
subst 16353 1572 699 16391 16398
mp 1573 16352 16399
intro 16400
= 1570 0
* 232 822
+ 16403 3178
= 16404 0
= 16404 6091
= 16403 539
refl 16403
law 16408
subst 16407 822 667 2087 16409
refl 16404
law 16411
subst 16406 16403 1488 16410 16412
subst 16405 16072 1492 16076 16413
subst 16405 1492 1492 16031 16414
+ 814 5914
+ 16403 300
= 16416 16417
+ 16254 5914
+ 16403 11
= 16419 16420
all 16421
spec 16265 651 16266
spec 16422 57 16423
spec 16418 1 16424
subst 16402 16404 1492 16415 16425
= 1570 15087
refl 1570
law 16428
subst 16427 699 699 5908 16429
+ 0 699
= 1570 16431
refl 814
law 16433
subst 16432 814 814 16434 16429
subst 16402 1570 1570 16430 16435
subst 16402 1570 1492 16426 16436
mp 1571 16401 16437
intro 16438
= 1568 0
+ 16147 5776
= 16441 0
= 16441 5787
refl 16441
law 16444
subst 16443 16147 1488 16154 16445
subst 16442 16032 1492 16037 16446
subst 16442 1492 1492 16031 16447
+ 617 3121
+ 16147 5
= 16449 16450
spec 16167 1 16176
spec 16451 57 16452
subst 16440 16441 1492 16448 16453
= 1568 2336
refl 1568
law 16456
subst 16455 642 642 4063 16457
= 1568 4067
subst 16459 617 617 2368 16457
subst 16440 1568 1568 16458 16460
subst 16440 1568 1492 16454 16461
mp 1569 16439 16462
intro 16463
= 1566 0
* 232 1564
+ 16466 5776
= 16467 0
= 0 715
subst 16469 715 715 10554 10554
+ 709 5776
= 16471 4025
refl 16471
law 16473
subst 16472 5776 57 5783 16474
= 16467 5787
= 16466 539
refl 16466
law 16478
subst 16477 1564 657 2087 16479
refl 16467
law 16481
subst 16476 16466 709 16480 16482
subst 16468 16471 715 16475 16483
subst 16468 715 715 16470 16484
+ 561 6086
+ 16466 5
= 16486 16487
+ 16375 6086
+ 16466 11
= 16489 16490
all 16491
spec 16386 561 16387
spec 16492 1 16493
spec 16488 57 16494
subst 16465 16467 715 16485 16495
= 1566 2167
refl 1566
law 16498
subst 16497 693 693 2686 16499
= 1566 9525
subst 16501 561 561 2213 16499
subst 16465 1566 1566 16500 16502
subst 16465 1566 715 16496 16503
mp 1567 16464 16504
intro 16505
= 1564 0
* 232 1190
+ 16508 5995
= 16509 0
subst 6993 657 657 6794 6794
+ 656 5995
= 16512 6967
refl 16512
law 16514
subst 16513 5995 1 6005 16515
= 16509 6009
= 16508 539
refl 16508
law 16519
subst 16518 1190 642 2087 16520
refl 16509
law 16522
subst 16517 16508 656 16521 16523
subst 16510 16512 657 16516 16524
subst 16510 657 657 16511 16525
+ 547 5870
+ 16508 5
= 16527 16528
+ 6051 5870
+ 16508 11
= 16530 16531
all 16532
spec 6061 547 6062
spec 16533 1 16534
spec 16529 1 16535
subst 16507 16509 657 16526 16536
= 1564 2178
refl 1564
law 16539
subst 16538 561 561 2213 16540
= 1564 7042
subst 16542 547 547 2198 16540
subst 16507 1564 1564 16541 16543
subst 16507 1564 657 16537 16544
mp 1565 16506 16545
intro 16546
= 1562 0
+ 16403 5776
= 16549 0
= 16549 5787
refl 16549
law 16552
subst 16551 16403 1488 16410 16553
subst 16550 16032 1492 16037 16554
subst 16550 1492 1492 16031 16555
+ 956 5914
+ 16403 5
= 16557 16558
spec 16422 1 16423
spec 16559 57 16560
subst 16548 16549 1492 16556 16561
= 1562 14657
refl 1562
law 16564
subst 16563 704 704 4070 16565
= 1562 7654
subst 16567 956 956 16204 16565
subst 16548 1562 1562 16566 16568
subst 16548 1562 1492 16562 16569
mp 1563 16547 16570
intro 16571
= 1560 0
* 232 1558
+ 16574 3178
= 16575 0
= 16575 6091
= 16574 539
refl 16574
law 16579
subst 16578 1558 667 2087 16580
refl 16575
law 16582
subst 16577 16574 1488 16581 16583
subst 16576 16072 1492 16076 16584
subst 16576 1492 1492 16031 16585
+ 1137 6086
+ 16574 300
= 16587 16588
+ 1136 8
+ 16590 6086
+ 16574 11
= 16591 16592
all 16593
+ 16590 529
+ 1045 20
* 232 16596
+ 16597 11
= 16595 16598
all 16599
all 16600
spec 537 1045 2087
spec 16601 561 16602
spec 16594 57 16603
spec 16589 1 16604
subst 16573 16575 1492 16586 16605
= 1560 14506
refl 1560
law 16608
subst 16607 565 565 2228 16609
= 1560 6128
refl 1137
law 16612
subst 16611 1137 1137 16613 16609
subst 16573 1560 1560 16610 16614
subst 16573 1560 1492 16606 16615
mp 1561 16572 16616
intro 16617
= 1558 0
* 232 820
+ 16620 3178
= 16621 0
= 16621 6091
= 16620 539
refl 16620
law 16625
subst 16624 820 609 2087 16626
refl 16621
law 16628
subst 16623 16620 612 16627 16629
subst 16622 16107 667 16111 16630
subst 16622 667 667 16106 16631
+ 1045 5870
+ 16620 300
= 16633 16634
+ 12062 5870
+ 16620 11
= 16636 16637
all 16638
spec 12073 547 12074
spec 16639 57 16640
spec 16635 1 16641
subst 16619 16621 667 16632 16642
+ 1045 0
= 1558 16644
refl 1558
law 16646
subst 16645 561 561 2213 16647
= 1558 7042
refl 1045
law 16650
subst 16649 1045 1045 16651 16647
subst 16619 1558 1558 16648 16652
subst 16619 1558 667 16643 16653
mp 1559 16618 16654
intro 16655
= 1556 0
* 232 1375
+ 16658 3178
= 16659 0
= 0 726
subst 16661 726 726 9203 9203
+ 720 3178
= 16663 4009
refl 16663
law 16665
subst 16664 3178 57 3182 16666
= 16659 6091
= 16658 539
refl 16658
law 16670
subst 16669 1375 662 2087 16671
refl 16659
law 16673
subst 16668 16658 720 16672 16674
subst 16660 16663 726 16667 16675
subst 16660 726 726 16662 16676
+ 693 6967
+ 16658 300
= 16678 16679
+ 7715 6967
+ 16658 11
= 16681 16682
all 16683
spec 7726 642 7727
spec 16684 57 16685
spec 16680 1 16686
subst 16657 16659 726 16677 16687
= 1556 7732
refl 1556
law 16690
subst 16689 657 657 6794 16691
= 1556 7239
subst 16693 693 693 2686 16691
subst 16657 1556 1556 16692 16694
subst 16657 1556 726 16688 16695
mp 1557 16656 16696
intro 16697
= 1554 0
* 232 1552
+ 16700 5776
= 16701 0
= 16701 5787
= 16700 539
refl 16700
law 16705
subst 16704 1552 667 2087 16706
refl 16701
law 16708
subst 16703 16700 1488 16707 16709
subst 16702 16032 1492 16037 16710
subst 16702 1492 1492 16031 16711
+ 587 6967
+ 16700 5
= 16713 16714
+ 586 8
+ 16716 6967
+ 16700 11
= 16717 16718
all 16719
+ 16716 529
+ 581 20
* 232 16722
+ 16723 11
= 16721 16724
all 16725
all 16726
spec 537 581 2087
spec 16727 642 16728
spec 16720 1 16729
spec 16715 57 16730
subst 16699 16701 1492 16712 16731
= 1554 14351
refl 1554
law 16734
subst 16733 662 662 7288 16735
= 1554 7292
refl 587
law 16738
subst 16737 587 587 16739 16735
subst 16699 1554 1554 16736 16740
subst 16699 1554 1492 16732 16741
mp 1555 16698 16742
intro 16743
= 1552 0
+ 16102 5776
= 16746 0
+ 612 5776
= 16748 11706
refl 16748
law 16750
subst 16749 5776 57 5783 16751
= 16746 5787
refl 16746
law 16754
subst 16753 16102 612 16116 16755
subst 16747 16748 667 16752 16756
subst 16747 667 667 16106 16757
+ 581 3121
+ 16102 5
= 16759 16760
spec 16128 1 16129
spec 16761 57 16762
subst 16745 16746 667 16758 16763
= 1552 12163
refl 1552
law 16766
subst 16765 642 642 4063 16767
= 1552 4067
subst 16769 581 581 12172 16767
subst 16745 1552 1552 16768 16770
subst 16745 1552 667 16764 16771
mp 1553 16744 16772
intro 16773
= 1550 0
* 232 1548
+ 16776 5995
= 16777 0
+ 568 5995
= 16779 6047
refl 16779
law 16781
subst 16780 5995 1 6005 16782
= 16777 6009
= 16776 539
refl 16776
law 16786
subst 16785 1548 565 2087 16787
refl 16777
law 16789
subst 16784 16776 568 16788 16790
subst 16778 16779 569 16783 16791
subst 16778 569 569 12793 16792
+ 565 6086
+ 16776 5
= 16794 16795
+ 7715 6086
+ 16776 11
= 16797 16798
all 16799
spec 7726 561 7727
spec 16800 1 16801
spec 16796 1 16802
subst 16775 16777 569 16793 16803
= 1550 2156
refl 1550
law 16806
subst 16805 565 565 2228 16807
= 1550 6128
subst 16809 565 565 2228 16807
subst 16775 1550 1550 16808 16810
subst 16775 1550 569 16804 16811
mp 1551 16774 16812
intro 16813
= 1548 0
* 232 1006
+ 16816 5995
= 16817 0
= 0 565
subst 16819 565 565 2228 2228
+ 564 5995
= 16821 6086
refl 16821
law 16823
subst 16822 5995 1 6005 16824
= 16817 6009
= 16816 539
refl 16816
law 16828
subst 16827 1006 561 2087 16829
refl 16817
law 16831
subst 16826 16816 564 16830 16832
subst 16818 16821 565 16825 16833
subst 16818 565 565 16820 16834
+ 561 5870
+ 16816 5
= 16836 16837
+ 16375 5870
+ 16816 11
= 16839 16840
all 16841
spec 16386 547 16387
spec 16842 1 16843
spec 16838 1 16844
subst 16815 16817 565 16835 16845
= 1548 2167
refl 1548
law 16848
subst 16847 561 561 2213 16849
= 1548 7042
subst 16851 561 561 2213 16849
subst 16815 1548 1548 16850 16852
subst 16815 1548 565 16846 16853
mp 1549 16814 16854
intro 16855
= 1546 0
* 232 1532
* 735 57
+ 16858 16859
= 16860 0
+ 1542 735
= 16862 0
= 1544 13726
refl 1544
law 16865
subst 16864 735 735 2464 16866
= 16862 5373
refl 16862
law 16869
subst 16868 1542 1543 13736 16870
subst 16863 1544 1544 16867 16871
subst 16863 1544 1524 2087 16872
+ 1542 16859
= 16874 13743
spec 59 735 2087
refl 16874
law 16877
subst 16875 16859 735 16876 16878
+ 0 16859
= 16860 16880
= 16858 539
refl 16858
law 16883
subst 16882 1532 1534 2087 16884
refl 16860
law 16886
subst 16881 16858 1542 16885 16887
subst 16861 16874 16862 16879 16888
subst 16861 16862 1524 16873 16889
* 735 6047
+ 16858 14174
= 16891 16892
* 735 551
* 735 8
* 232 16895
+ 16896 14174
= 16894 16897
all 16898
spec 557 735 2087
spec 16899 565 16900
spec 16893 57 16901
subst 16857 16860 1524 16890 16902
= 1546 14174
refl 1546
law 16905
subst 16904 735 735 2464 16906
subst 16857 1546 1524 16903 16907
mp 1547 16856 16908
intro 16909
= 1544 0
* 232 1540
+ 16912 5776
= 16913 0
= 0 1524
refl 1524
law 16916
subst 16915 1524 1524 16917 16917
+ 1523 5776
+ 1523 0
= 16919 16920
refl 16919
law 16922
subst 16921 5776 57 5783 16923
= 16913 5787
= 16912 539
refl 16912
law 16927
subst 16926 1540 1520 2087 16928
refl 16913
law 16930
subst 16925 16912 1523 16929 16931
subst 16914 16919 1524 16924 16932
subst 16914 1524 1524 16918 16933
+ 1543 6047
+ 16912 5
= 16935 16936
+ 13795 6047
+ 16912 11
= 16938 16939
all 16940
spec 13806 565 13807
spec 16941 1 16942
spec 16937 57 16943
subst 16911 16913 1524 16934 16944
= 1544 5373
subst 16946 1543 1543 13735 16866
subst 16911 1544 1544 16867 16947
subst 16911 1544 1524 16945 16948
mp 1545 16910 16949
intro 16950
= 1540 0
* 232 1538
+ 16953 5995
= 16954 0
= 16954 6009
= 16953 539
refl 16953
law 16958
subst 16957 1538 1378 2087 16959
refl 16954
law 16961
subst 16956 16953 1519 16960 16962
subst 16955 13192 1520 13196 16963
subst 16955 1520 1520 13191 16964
+ 1534 6086
+ 16953 5
= 16966 16967
+ 10078 6086
+ 16953 11
= 16969 16970
all 16971
spec 10089 561 10090
spec 16972 1 16973
spec 16968 1 16974
subst 16952 16954 1520 16965 16975
= 1540 2427
refl 1540
law 16978
subst 16977 565 565 2228 16979
= 1540 6128
subst 16981 1534 1534 11608 16979
subst 16952 1540 1540 16980 16982
subst 16952 1540 1520 16976 16983
mp 1541 16951 16984
intro 16985
= 1538 0
* 232 1536
+ 16988 5995
= 16989 0
+ 1377 5995
= 16991 7923
refl 16991
law 16993
subst 16992 5995 1 6005 16994
= 16989 6009
= 16988 539
refl 16988
law 16998
subst 16997 1536 1072 2087 16999
refl 16989
law 17001
subst 16996 16988 1377 17000 17002
subst 16990 16991 1378 16995 17003
subst 16990 1378 1378 9778 17004
+ 1530 5870
+ 16988 5
= 17006 17007
+ 8869 5870
+ 16988 11
= 17009 17010
all 17011
spec 8880 547 8881
spec 17012 1 17013
spec 17008 1 17014
subst 16987 16989 1378 17005 17015
= 1538 2438
refl 1538
law 17018
subst 17017 561 561 2213 17019
= 1538 7042
subst 17021 1530 1530 2494 17019
subst 16987 1538 1538 17020 17022
subst 16987 1538 1378 17016 17023
mp 1539 16986 17024
intro 17025
= 1536 0
+ 7137 5995
= 17028 0
= 17028 6009
refl 17028
law 17031
subst 17030 7137 1071 7150 17032
subst 17029 7095 1072 7099 17033
subst 17029 1072 1072 7094 17034
+ 1106 3121
+ 7137 5
= 17036 17037
spec 7163 1 7172
spec 17038 1 17039
subst 17027 17028 1072 17035 17040
= 1536 2449
refl 1536
law 17043
subst 17042 547 547 2198 17044
= 1536 6026
subst 17046 1106 1106 2479 17044
subst 17027 1536 1536 17045 17047
subst 17027 1536 1072 17041 17048
mp 1537 17026 17049
intro 17050
= 1532 0
* 232 1528
* 735 1
+ 17053 17054
= 17055 0
+ 1533 17054
= 17057 11614
spec 52 735 2087
refl 17057
law 17060
subst 17058 17054 1 17059 17061
+ 0 17054
= 17055 17063
= 17053 539
refl 17053
law 17066
subst 17065 1528 1530 2087 17067
refl 17055
law 17069
subst 17064 17053 1533 17068 17070
subst 17056 17057 1534 17062 17071
subst 17056 1534 1534 11612 17072
* 735 6086
+ 17053 14174
= 17074 17075
spec 16899 561 16900
spec 17076 1 17077
subst 17052 17055 1534 17073 17078
= 1532 14174
refl 1532
law 17081
subst 17080 565 565 2228 17082
subst 17052 1532 1534 17079 17083
mp 1535 17051 17084
intro 17085
= 1528 0
* 232 1526
+ 17088 17054
= 17089 0
+ 1529 17054
= 17091 8950
refl 17091
law 17093
subst 17092 17054 1 17059 17094
= 17089 17063
= 17088 539
refl 17088
law 17098
subst 17097 1526 1106 2087 17099
refl 17089
law 17101
subst 17096 17088 1529 17100 17102
subst 17090 17091 1530 17095 17103
subst 17090 1530 1530 13852 17104
* 735 5870
+ 17088 14174
= 17106 17107
spec 16899 547 16900
spec 17108 1 17109
subst 17087 17089 1530 17105 17110
= 1528 14174
refl 1528
law 17113
subst 17112 561 561 2213 17114
subst 17087 1528 1530 17111 17115
mp 1531 17086 17116
intro 17117
= 1526 0
* 232 16859
+ 17120 17054
= 17121 0
spec 3 1105 2087
subst 14040 1106 1105 17123 2479
subst 2454 1105 1106 17124 2479
subst 2446 2447 2447 2453 17125
subst 2446 2447 1106 2448 17126
+ 1105 17054
= 17128 7814
refl 17128
law 17130
subst 17129 17054 1 17059 17131
= 17121 17063
= 17120 539
refl 17120
law 17135
subst 17134 16859 735 16876 17136
refl 17121
law 17138
subst 17133 17120 1105 17137 17139
subst 17122 17128 1106 17132 17140
subst 17122 1106 1106 17127 17141
* 735 3121
+ 17120 14174
= 17143 17144
spec 16899 57 16900
spec 17145 1 17146
subst 17119 17121 1106 17142 17147
= 1526 14174
refl 1526
law 17150
subst 17149 547 547 2198 17151
subst 17119 1526 1106 17148 17152
mp 1527 17118 17153
intro 17154
= 1522 0
* 232 1518
+ 17157 5776
= 17158 0
= 17158 5787
= 17157 539
refl 17157
law 17162
subst 17161 1518 1520 2087 17163
refl 17158
law 17165
subst 17160 17157 1523 17164 17166
subst 17159 16919 1524 16924 17167
subst 17159 1524 1524 16918 17168
+ 682 5953
+ 17157 5
= 17170 17171
+ 681 8
+ 17173 5953
+ 17157 11
= 17174 17175
all 17176
+ 17173 529
+ 678 20
* 232 17179
+ 17180 11
= 17178 17181
all 17182
all 17183
spec 537 678 2087
spec 17184 710 17185
spec 17177 1 17186
spec 17172 57 17187
subst 17156 17158 1524 17169 17188
subst 14198 1103 1103 5950 14220
= 1522 14222
refl 682
law 17192
subst 17191 682 682 17193 14220
subst 17156 1522 1522 17190 17194
subst 17156 1522 1524 17189 17195
mp 1525 17155 17196
intro 17197
= 1518 0
* 232 1516
+ 17200 5995
= 17201 0
= 17201 6009
= 17200 539
refl 17200
law 17205
subst 17204 1516 1378 2087 17206
refl 17201
law 17208
subst 17203 17200 1519 17207 17209
subst 17202 13192 1520 13196 17210
subst 17202 1520 1520 13191 17211
+ 678 4025
+ 17200 5
= 17213 17214
+ 11393 4025
+ 17200 11
= 17216 17217
all 17218
spec 11404 657 11405
spec 17219 1 17220
spec 17215 1 17221
subst 17199 17201 1520 17212 17222
= 1518 10411
refl 1518
law 17225
subst 17224 710 710 6000 17226
= 1518 13037
subst 17228 678 678 11334 17226
subst 17199 1518 1518 17227 17229
subst 17199 1518 1520 17223 17230
mp 1521 17198 17231
intro 17232
= 1516 0
* 232 1514
+ 17235 5995
= 17236 0
= 17236 6009
= 17235 539
refl 17235
law 17240
subst 17239 1514 1072 2087 17241
refl 17236
law 17243
subst 17238 17235 1377 17242 17244
subst 17237 16991 1378 16995 17245
subst 17237 1378 1378 9778 17246
+ 674 6967
+ 17235 5
= 17248 17249
+ 8968 6967
+ 17235 11
= 17251 17252
all 17253
spec 8979 642 8980
spec 17254 1 17255
spec 17250 1 17256
subst 17234 17236 1378 17247 17257
= 1516 8421
refl 1516
law 17260
subst 17259 657 657 6794 17261
= 1516 7239
subst 17263 674 674 8910 17261
subst 17234 1516 1516 17262 17264
subst 17234 1516 1378 17258 17265
mp 1517 17233 17266
intro 17267
= 1514 0
+ 9245 545
= 17270 0
= 17270 4030
refl 17270
law 17273
subst 17272 9245 1105 9257 17274
subst 17271 13281 13267 13285 17275
subst 17271 13267 1072 13280 17276
spec 9265 57 9271
subst 17269 17270 1072 17277 17278
= 1514 9274
refl 1514
law 17281
subst 17280 642 642 4063 17282
= 1514 4067
subst 17284 670 670 9281 17282
subst 17269 1514 1514 17283 17285
subst 17269 1514 1072 17279 17286
mp 1515 17268 17287
intro 17288
= 1512 0
+ 939 6076
= 17291 0
* 232 6757
+ 17293 5776
= 17294 0
= 17294 5787
= 17293 539
refl 17293
law 17298
subst 17297 6757 710 6758 17299
refl 17294
law 17301
subst 17296 17293 938 17300 17302
subst 17295 5952 1103 5957 17303
subst 17295 1103 1103 5951 17304
+ 939 7777
+ 17293 5
= 17306 17307
+ 13093 7777
+ 17293 11
= 17309 17310
all 17311
spec 13104 1 13105
spec 17312 1 17313
spec 17308 57 17314
subst 17292 17294 1103 17305 17315
subst 14200 57 6076 6146 14202
= 1512 524
subst 17318 939 939 7402 14202
subst 17290 1512 17291 17317 17319
subst 17290 17291 1103 17316 17320
mp 1513 17289 17321
intro 17322
= 1510 0
+ 1492 6076
= 17325 0
+ 667 1
* 232 17327
+ 17328 545
= 17329 0
+ 1488 232
= 17331 0
* 232 676
+ 17333 1
= 17334 0
= 0 682
subst 17336 682 682 17193 17193
+ 681 0
= 682 17338
subst 17339 1 1 2135 17193
= 17334 2
= 17333 539
refl 17333
law 17343
subst 17342 676 678 2087 17344
refl 17334
law 17346
subst 17341 17333 681 17345 17347
subst 17335 682 682 17340 17348
subst 17335 682 682 17337 17349
spec 543 667 2087
subst 17332 17334 682 17350 17351
+ 1488 545
= 17353 16033
refl 17353
law 17355
subst 17354 545 232 3327 17356
= 17329 4030
= 17328 539
spec 3 667 2087
refl 17328
law 17361
subst 17359 17327 667 17360 17362
refl 17329
law 17364
subst 17358 17328 1488 17363 17365
subst 17330 17353 17331 17357 17366
subst 17330 17331 682 17352 17367
+ 1492 7777
+ 17328 300
= 17369 17370
+ 13906 7777
+ 17328 11
= 17372 17373
all 17374
spec 13917 1 13918
spec 17375 57 17376
spec 17371 57 17377
subst 17326 17329 682 17368 17378
= 1510 2399
refl 1510
law 17381
subst 17380 57 6076 6146 17382
= 1510 524
subst 17384 1492 1492 2303 17382
subst 17324 1510 17325 17383 17385
subst 17324 17325 682 17379 17386
mp 1511 17323 17387
intro 17388
= 1508 0
* 232 1506
+ 17391 5776
= 17392 0
= 17392 5787
= 17391 539
refl 17391
law 17396
subst 17395 1506 667 2087 17397
refl 17392
law 17399
subst 17394 17391 1488 17398 17400
subst 17393 16032 1492 16037 17401
subst 17393 1492 1492 16031 17402
+ 547 15932
+ 17391 5
= 17404 17405
+ 6051 15932
+ 17391 11
= 17407 17408
all 17409
spec 6061 613 6062
spec 17410 1 17411
spec 17406 57 17412
subst 17390 17392 1492 17403 17413
subst 14141 635 635 14149 14154
= 1508 14156
subst 17416 547 547 2198 14154
subst 17390 1508 1508 17415 17417
subst 17390 1508 1492 17414 17418
mp 1509 17389 17419
intro 17420
= 1506 0
+ 6076 613
= 17423 0
+ 1 609
* 232 17425
+ 17426 3178
= 17427 0
= 17427 6091
= 17426 539
spec 6 609 2087
refl 17426
law 17432
subst 17430 17425 609 17431 17433
refl 17427
law 17435
subst 17429 17426 612 17434 17436
subst 17428 16107 667 16111 17437
subst 17428 667 667 16106 17438
+ 6076 11706
+ 17426 300
= 17440 17441
+ 6106 11706
+ 17426 11
= 17443 17444
all 17445
spec 6117 609 6118
spec 17446 57 17447
spec 17442 1 17448
subst 17424 17427 667 17439 17449
= 17423 6123
refl 17423
law 17452
subst 17451 613 613 2353 17453
+ 0 613
= 1506 17455
refl 1506
law 17457
subst 17456 57 6076 6146 17458
subst 17422 17423 17423 17454 17459
subst 17422 17423 667 17450 17460
mp 1507 17421 17461
intro 17462
= 1504 0
* 232 1498
+ 17465 2185
= 17466 0
+ 1500 547
= 17468 0
+ 1501 0
= 1502 17470
refl 1502
law 17472
subst 17471 547 547 2198 17473
= 17468 6026
= 0 1501
spec 3 1500 2087
refl 1501
law 17478
subst 17476 1501 1500 17477 17479
refl 17468
law 17481
subst 17475 1500 1501 17480 17482
subst 17469 1502 1502 17474 17483
subst 17469 1502 1496 2087 17484
+ 1500 2185
+ 1500 0
= 17486 17487
refl 17486
law 17489
subst 17488 2185 547 2186 17490
= 17466 6181
= 17465 539
refl 17465
law 17494
subst 17493 1498 1489 2087 17495
refl 17466
law 17497
subst 17492 17465 1500 17496 17498
subst 17467 17486 17468 17491 17499
subst 17467 17468 1496 17485 17500
* 547 16033
+ 17465 2098
= 17502 17503
spec 6200 667 6201
spec 17504 57 17505
subst 17464 17466 1496 17501 17506
subst 2099 1492 1492 2303 2308
subst 17464 1504 1496 17507 17508
mp 1505 17463 17509
intro 17510
= 1502 0
* 232 1491
+ 17513 5995
= 17514 0
= 0 1496
refl 1496
law 17517
subst 17516 1496 1496 17518 17518
+ 1495 5995
+ 1495 0
= 17520 17521
refl 17520
law 17523
subst 17522 5995 1 6005 17524
= 17514 6009
= 17513 539
refl 17513
law 17528
subst 17527 1491 1492 2087 17529
refl 17514
law 17531
subst 17526 17513 1495 17530 17532
subst 17515 17520 1496 17525 17533
subst 17515 1496 1496 17519 17534
+ 1501 3121
+ 17513 5
= 17536 17537
+ 1500 8
+ 17539 3121
+ 17513 11
= 17540 17541
all 17542
+ 17539 529
+ 1489 20
* 232 17545
+ 17546 11
= 17544 17547
all 17548
all 17549
spec 537 1489 2087
spec 17550 57 17551
spec 17543 1 17552
spec 17538 1 17553
subst 17512 17514 1496 17535 17554
= 1502 6026
subst 17556 1501 1501 17479 17473
subst 17512 1502 1502 17474 17557
subst 17512 1502 1496 17555 17558
mp 1503 17511 17559
intro 17560
= 1498 0
* 232 625
+ 17563 2185
= 17564 0
+ 616 547
= 17566 0
= 1487 2336
refl 1487
law 17569
subst 17568 547 547 2198 17570
= 17566 6026
= 0 617
spec 3 616 2087
subst 17573 617 616 17574 2368
refl 17566
law 17576
subst 17572 616 617 17575 17577
subst 17567 1487 1487 17571 17578
subst 17567 1487 1489 2087 17579
+ 616 2185
= 17581 15932
refl 17581
law 17583
subst 17582 2185 547 2186 17584
= 17564 6181
= 17563 539
refl 17563
law 17588
subst 17587 625 613 2087 17589
refl 17564
law 17591
subst 17586 17563 616 17590 17592
subst 17565 17581 17566 17585 17593
subst 17565 17566 1489 17580 17594
* 547 11706
+ 17563 2098
= 17596 17597
spec 6200 609 6201
spec 17598 57 17599
subst 17562 17564 1489 17595 17600
subst 2110 667 667 2288 2293
subst 17562 1498 1489 17601 17602
mp 1499 17561 17603
intro 17604
= 1494 0
* 232 1487
+ 17607 545
= 17608 0
+ 1500 232
= 17610 0
+ 17513 1
= 17612 0
= 1496 17521
subst 17614 1 1 2135 17518
= 17612 2
refl 17612
law 17617
subst 17616 17513 1495 17530 17618
subst 17613 1496 1496 17615 17619
subst 17613 1496 1496 17519 17620
spec 543 1489 2087
subst 17611 17612 1496 17621 17622
+ 1500 545
= 17624 17487
refl 17624
law 17626
subst 17625 545 232 3327 17627
= 17608 4030
= 17607 539
refl 17607
law 17631
subst 17630 1487 1489 2087 17632
refl 17608
law 17634
subst 17629 17607 1500 17633 17635
subst 17609 17624 17610 17628 17636
subst 17609 17610 1496 17623 17637
+ 621 5870
+ 17607 300
= 17639 17640
+ 620 8
+ 17642 5870
+ 17607 11
= 17643 17644
all 17645
+ 17642 529
+ 617 20
* 232 17648
+ 17649 11
= 17647 17650
all 17651
all 17652
spec 537 617 2087
spec 17653 547 17654
spec 17646 57 17655
spec 17641 57 17656
subst 17606 17608 1496 17638 17657
= 1494 2056
refl 1494
law 17660
subst 17659 651 651 5837 17661
= 1494 5841
subst 17663 621 621 2383 17661
subst 17606 1494 1494 17662 17664
subst 17606 1494 1496 17658 17665
mp 1497 17605 17666
intro 17667
= 1491 0
+ 1489 6076
= 17670 0
+ 17328 5776
= 17672 0
= 17672 5787
refl 17672
law 17675
subst 17674 17328 1488 17363 17676
subst 17673 16032 1492 16037 17677
subst 17673 1492 1492 16031 17678
+ 1489 7777
+ 17328 5
= 17680 17681
spec 17375 1 17376
spec 17682 57 17683
subst 17671 17672 1492 17679 17684
subst 2102 57 6076 6146 2106
= 1491 524
refl 1489
law 17688
subst 17687 1489 1489 17689 2106
subst 17669 1491 17670 17686 17690
subst 17669 17670 1492 17685 17691
mp 1493 17668 17692
intro 17693
= 1487 0
+ 16147 5995
= 17696 0
= 0 1489
subst 17698 1489 1489 17689 17689
+ 1488 5995
= 17700 16033
refl 17700
law 17702
subst 17701 5995 1 6005 17703
= 17696 6009
refl 17696
law 17706
subst 17705 16147 1488 16154 17707
subst 17697 17700 1489 17704 17708
subst 17697 1489 1489 17699 17709
spec 16451 1 16452
subst 17695 17696 1489 17710 17711
= 1487 6026
subst 17713 617 617 2368 17570
subst 17695 1487 1487 17571 17714
subst 17695 1487 1489 17712 17715
mp 1490 17694 17716
intro 17717
= 11 765
imp 17719 89
all 17720
imp 17721 89
imp 1479 89
imp 17722 17723
imp 237 17724
all 17725
s 621
+ 17727 0
s 765
* 17729 17729
= 17728 17730
imp 17731 89
all 17732
imp 17733 89
= 17728 312
imp 17735 89
all 17736
imp 17737 89
imp 209 17723
imp 237 17739
all 17740
imp 17741 1486
imp 17738 17742
imp 1475 17743
spec 522 621 2087
spec 17744 765 17745
+ 232 606
= 17747 621
spec 1473 606 2087
= 17747 0
subst 1480 621 621 2386 2383
= 619 2178
= 606 0
+ 601 0
= 605 17754
refl 605
law 17756
subst 17755 57 57 2104 17757
= 606 524
= 600 0
= 603 2098
= 595 0
= 594 15491
refl 594
law 17764
subst 17763 57 57 2104 17765
= 595 524
= 589 0
= 592 2098
= 584 0
= 583 12163
refl 583
law 17772
subst 17771 57 57 2104 17773
= 584 524
= 580 0
= 579 2098
= 577 0
+ 577 1
spec 3 577 2087
= 17779 2121
refl 17779
law 17782
subst 17781 1 1 2135 17783
= 577 2
subst 17785 576 577 2271 9483
subst 17778 17779 17779 17784 17786
subst 17778 17779 577 17780 17787
refl 579
law 17789
subst 17777 577 577 17788 17790
* 0 577
= 580 17792
refl 580
law 17794
subst 17793 232 547 2087 17795
subst 17776 579 579 17791 17796
subst 17776 579 581 2087 17797
subst 17775 580 581 17798 16140
subst 17770 583 583 17774 17799
subst 17770 583 584 2087 17800
refl 592
law 17802
subst 17769 584 584 17801 17803
* 0 584
= 589 17805
refl 589
law 17807
subst 17806 232 547 2087 17808
subst 17768 592 592 17804 17809
subst 17768 592 590 2087 17810
subst 17767 589 590 17811 16095
subst 17762 594 594 17766 17812
subst 17762 594 595 2087 17813
refl 603
law 17815
subst 17761 595 595 17814 17816
* 0 595
= 600 17818
refl 600
law 17820
subst 17819 232 547 2087 17821
subst 17760 603 603 17817 17822
subst 17760 603 601 2087 17823
refl 606
law 17825
subst 17759 600 601 17824 17826
subst 17753 605 605 17758 17827
subst 17753 605 606 2087 17828
refl 619
law 17830
subst 17752 606 606 17829 17831
+ 0 606
= 17747 17833
refl 17747
law 17835
subst 17834 232 547 2087 17836
subst 17750 619 619 17832 17837
subst 17750 619 621 2087 17838
subst 17750 621 621 17751 17839
mp 17748 17749 17840
intro 17841
mp 1475 17746 17842
+ 17727 664
= 17844 17730
spec 17732 664 2087
= 17844 0
= 0 17730
= 17730 0
* 768 17729
* 768 0
= 17850 17851
= 17729 0
s 763
= 17854 0
spec 525 763 2087
subst 17855 767 768 2087 17856
= 17729 198
refl 17729
law 17859
subst 17858 765 763 2087 17860
subst 17853 17854 768 17857 17861
refl 17850
law 17863
subst 17852 17729 768 17862 17864
* 0 17729
= 17730 17866
refl 17730
law 17868
subst 17867 17729 768 17862 17869
subst 17849 17850 830 17865 17870
subst 17849 830 686 2087 17871
subst 17848 17730 686 17872 17869
+ 639 664
+ 639 0
= 17874 17875
refl 17874
law 17877
subst 17876 664 662 2087 17878
= 17844 8187
= 17727 0
spec 525 621 2087
subst 17881 637 639 2087 17882
= 17727 198
refl 17727
law 17885
subst 17884 621 621 2386 17886
subst 17881 17727 639 17883 17887
refl 17844
law 17889
subst 17880 17727 639 17888 17890
subst 17847 17874 684 17879 17891
subst 17847 684 686 2087 17892
subst 17847 686 17730 17873 17893
mp 17845 17846 17894
intro 17895
mp 17734 17843 17896
= 11 737
imp 17898 89
all 17899
imp 17900 89
imp 17901 89
+ 743 0
= 17903 8
imp 17904 89
all 17905
imp 17906 89
= 11 754
imp 17908 89
all 17909
imp 17910 89
imp 17911 89
+ 759 0
= 17913 8
imp 17914 89
all 17915
imp 17916 89
= 11 759
imp 17918 89
all 17919
imp 17920 89
imp 17921 89
+ 765 0
= 17923 8
imp 17924 89
all 17925
imp 17926 89
= 0 765
= 14256 728
imp 17929 89
all 17930
imp 17931 89
spec 186 728 2087
= 17923 728
imp 17934 89
all 17935
imp 17936 89
= 14256 765
imp 17938 89
all 17939
imp 17940 89
imp 17927 14260
imp 17941 17942
= 14256 20
imp 17944 89
all 17945
imp 17946 89
imp 113 14260
imp 17947 17948
all 17949
spec 130 732 2087
spec 17950 765 17951
spec 17943 728 17952
+ 732 659
= 17954 765
spec 17939 659 2087
= 17954 0
refl 765
law 17958
subst 17928 765 763 2087 17959
+ 569 659
= 17961 2145
refl 17961
law 17963
subst 17962 659 657 2087 17964
= 17954 10287
= 732 0
s 726
= 17968 0
spec 525 726 2087
subst 17969 730 569 2087 17970
= 732 198
subst 17972 728 726 2087 14279
subst 17967 17968 569 17971 17973
refl 17954
law 17975
subst 17966 732 569 17974 17976
subst 17957 17961 834 17965 17977
subst 17957 834 763 2087 17978
subst 17957 763 765 17960 17979
mp 17955 17956 17980
intro 17981
mp 17941 17953 17982
= 728 1
imp 17984 89
* 765 0
= 17986 728
imp 17987 89
all 17988
imp 17989 89
= 17986 8
imp 17991 89
all 17992
imp 17993 89
imp 197 17927
imp 17994 17995
spec 454 765 2087
spec 17996 728 17997
* 765 768
+ 17999 728
= 17986 18000
imp 18001 89
all 18002
imp 18003 89
= 17986 17999
imp 18005 89
all 18006
imp 18007 89
+ 17999 8
= 17986 18009
imp 18010 89
all 18011
imp 18012 89
imp 18013 17994
imp 18008 18014
= 17986 20
imp 18016 89
all 18017
imp 18018 89
= 17986 21
imp 18020 89
all 18021
imp 18022 89
imp 18023 17994
imp 18019 18024
all 18025
spec 858 765 2087
spec 18026 17999 18027
spec 18015 728 18028
= 17999 17999
spec 18006 768 2087
refl 17999
law 18032
mp 18030 18031 18033
intro 18034
mp 18008 18029 18035
= 0 18000
= 18000 0
+ 827 728
+ 827 0
= 18039 18040
refl 18039
law 18042
subst 18041 728 726 2087 18043
+ 0 728
= 18000 18045
= 17999 0
* 763 0
= 919 18048
refl 919
law 18050
subst 18049 768 768 8763 18051
= 17999 8767
subst 18053 765 763 2087 18033
subst 18047 919 919 18052 18054
subst 18047 919 827 2087 18055
refl 18000
law 18057
subst 18046 17999 827 18056 18058
subst 18038 18039 927 18044 18059
subst 18038 927 621 2087 18060
subst 18037 18000 621 18061 18058
subst 2324 621 18000 18062 2386
subst 1479 0 765 2087 2087
subst 17994 621 18000 18063 18064
mp 18004 18036 18065
mp 17990 17998 18066
nz 723
law 18068
mp 17985 18067 18069
mp 17937 17983 18070
mp 17932 17933 18071
intro 18072
spec 218 765 3814
mp 17722 18074 2087
mp 17927 18075 2087
mp 17928 18073 18076
intro 18077
spec 225 759 5131
mp 17922 18079 2087
mp 17927 18078 18080
mp 89 2087 18081
intro 18082
= 0 759
= 17903 737
imp 18085 89
all 18086
imp 18087 89
spec 186 737 2087
= 17913 737
imp 18090 89
all 18091
imp 18092 89
= 17903 759
imp 18094 89
all 18095
imp 18096 89
imp 17917 17907
imp 18097 18098
= 17903 20
imp 18100 89
all 18101
imp 18102 89
imp 113 17907
imp 18103 18104
all 18105
spec 130 743 2087
spec 18106 759 18107
spec 18099 737 18108
+ 743 644
= 18110 759
spec 18095 644 2087
= 18110 0
refl 759
law 18114
subst 18084 759 757 2087 18115
+ 741 644
= 18117 2671
refl 18117
law 18119
subst 18118 644 642 2087 18120
= 18110 2735
= 743 0
s 735
= 18124 0
spec 525 735 2087
subst 18125 739 741 2087 18126
= 743 198
refl 743
law 18129
subst 18128 737 735 2087 18130
subst 18123 18124 741 18127 18131
refl 18110
law 18133
subst 18122 743 741 18132 18134
subst 18113 18117 929 18121 18135
subst 18113 929 757 2087 18136
subst 18113 757 759 18116 18137
mp 18111 18112 18138
intro 18139
mp 18097 18109 18140
= 737 1
imp 18142 89
* 759 0
= 18144 737
imp 18145 89
all 18146
imp 18147 89
= 18144 8
imp 18149 89
all 18150
imp 18151 89
imp 197 17917
imp 18152 18153
spec 454 759 2087
spec 18154 737 18155
* 759 939
+ 18157 737
= 18144 18158
imp 18159 89
all 18160
imp 18161 89
= 18144 18157
imp 18163 89
all 18164
imp 18165 89
+ 18157 8
= 18144 18167
imp 18168 89
all 18169
imp 18170 89
imp 18171 18152
imp 18166 18172
= 18144 20
imp 18174 89
all 18175
imp 18176 89
= 18144 21
imp 18178 89
all 18179
imp 18180 89
imp 18181 18152
imp 18177 18182
all 18183
spec 858 759 2087
spec 18184 18157 18185
spec 18173 737 18186
= 18157 18157
spec 18164 939 2087
refl 18157
law 18190
mp 18188 18189 18191
intro 18192
mp 18166 18187 18193
= 0 18158
= 18158 0
+ 960 737
+ 960 0
= 18197 18198
refl 18197
law 18200
subst 18199 737 735 2087 18201
+ 0 737
= 18158 18203
= 18157 0
* 757 0
= 958 18206
= 939 0
+ 939 1
spec 3 939 2087
= 18209 13032
refl 18209
law 18212
subst 18211 1 1 2135 18213
= 939 2
subst 18215 938 939 14215 7402
subst 18208 18209 18209 18214 18216
subst 18208 18209 939 18210 18217
refl 958
law 18219
subst 18207 939 939 18218 18220
* 0 939
= 18157 18222
subst 18223 759 757 2087 18191
subst 18205 958 958 18221 18224
subst 18205 958 960 2087 18225
refl 18158
law 18227
subst 18204 18157 960 18226 18228
subst 18196 18197 966 18202 18229
subst 18196 966 621 2087 18230
subst 18195 18158 621 18231 18228
subst 2324 621 18158 18232 2386
subst 1479 0 759 2087 2087
subst 18152 621 18158 18233 18234
mp 18162 18194 18235
mp 18148 18156 18236
nz 732
law 18238
mp 18143 18237 18239
mp 18093 18141 18240
mp 18088 18089 18241
intro 18242
spec 218 759 3814
mp 17921 18244 2087
mp 17917 18245 2087
mp 18084 18243 18246
mp 89 2087 18247
intro 18248
mp 17922 18083 18249
intro 18250
dne 18251
intro 18252
spec 225 754 5131
mp 17912 18254 2087
mp 17917 18253 18255
mp 89 2087 18256
intro 18257
= 11 748
imp 18259 89
all 18260
imp 18261 89
imp 18262 89
+ 754 0
= 18264 8
imp 18265 89
all 18266
imp 18267 89
= 0 754
= 18264 57
imp 18270 89
all 18271
imp 18272 89
= 233 754
imp 18274 89
all 18275
imp 18276 89
imp 18268 237
imp 18277 18278
spec 3138 754 3139
spec 18279 57 18280
+ 232 741
= 18282 754
spec 18275 741 2087
= 18282 0
refl 754
law 18286
subst 18269 754 752 2087 18287
= 974 2178
refl 974
law 18290
subst 18289 741 741 2704 18291
+ 0 741
= 18282 18293
refl 18282
law 18295
subst 18294 232 547 5588 18296
subst 18285 974 974 18292 18297
subst 18285 974 752 2087 18298
subst 18285 752 754 18288 18299
mp 18283 18284 18300
intro 18301
mp 18277 18281 18302
* 754 0
= 18304 57
imp 18305 89
all 18306
imp 18307 89
= 18304 8
imp 18309 89
all 18310
imp 18311 89
imp 197 18268
imp 18312 18313
spec 454 754 2087
spec 18314 57 18315
* 754 977
+ 18317 57
= 18304 18318
imp 18319 89
all 18320
imp 18321 89
= 18304 18317
imp 18323 89
all 18324
imp 18325 89
+ 18317 8
= 18304 18327
imp 18328 89
all 18329
imp 18330 89
imp 18331 18312
imp 18326 18332
= 18304 20
imp 18334 89
all 18335
imp 18336 89
= 18304 21
imp 18338 89
all 18339
imp 18340 89
imp 18341 18312
imp 18337 18342
all 18343
spec 858 754 2087
spec 18344 18317 18345
spec 18333 57 18346
= 18317 18317
spec 18324 977 2087
refl 18317
law 18350
mp 18348 18349 18351
intro 18352
mp 18326 18347 18353
= 0 18318
= 18318 0
= 18318 524
= 18317 0
* 752 0
= 1004 18359
refl 1004
law 18361
subst 18360 977 977 15204 18362
= 18317 15208
subst 18364 754 752 2087 18351
subst 18358 1004 1004 18363 18365
subst 18358 1004 630 2087 18366
refl 18318
law 18368
subst 18357 18317 630 18367 18369
subst 18356 632 632 2329 18370
subst 18356 632 621 2087 18371
subst 18355 18318 621 18372 18369
subst 2324 621 18318 18373 2386
subst 1479 0 754 2087 2087
subst 18312 621 18318 18374 18375
mp 18322 18354 18376
mp 18308 18316 18377
mp 5597 18378 5656
mp 18273 18303 18379
mp 3439 3440 18380
intro 18381
spec 218 754 3814
mp 17911 18383 2087
mp 18268 18384 2087
mp 18269 18382 18385
intro 18386
spec 225 748 5131
mp 18263 18388 2087
mp 18268 18387 18389
mp 89 2087 18390
intro 18391
= 11 743
imp 18393 89
all 18394
imp 18395 89
imp 18396 89
+ 748 0
= 18398 8
imp 18399 89
all 18400
imp 18401 89
= 0 748
= 18398 690
imp 18404 89
all 18405
imp 18406 89
= 10597 748
imp 18408 89
all 18409
imp 18410 89
imp 18402 10601
imp 18411 18412
spec 14424 748 14425
spec 18413 690 18414
+ 695 701
= 18416 748
spec 18409 701 2087
= 18416 0
refl 748
law 18420
subst 18403 748 746 2087 18421
+ 693 701
= 18423 7732
refl 18423
law 18425
subst 18424 701 699 2087 18426
= 18416 15092
refl 18416
law 18429
subst 18428 695 693 8040 18430
subst 18419 18423 1010 18427 18431
subst 18419 1010 746 2087 18432
subst 18419 746 748 18422 18433
mp 18417 18418 18434
intro 18435
mp 18411 18415 18436
* 748 0
= 18438 690
imp 18439 89
all 18440
imp 18441 89
= 18438 8
imp 18443 89
all 18444
imp 18445 89
imp 197 18402
imp 18446 18447
spec 454 748 2087
spec 18448 690 18449
* 748 874
+ 18451 690
= 18438 18452
imp 18453 89
all 18454
imp 18455 89
= 18438 18451
imp 18457 89
all 18458
imp 18459 89
+ 18451 8
= 18438 18461
imp 18462 89
all 18463
imp 18464 89
imp 18465 18446
imp 18460 18466
= 18438 20
imp 18468 89
all 18469
imp 18470 89
= 18438 21
imp 18472 89
all 18473
imp 18474 89
imp 18475 18446
imp 18471 18476
all 18477
spec 858 748 2087
spec 18478 18451 18479
spec 18467 690 18480
= 18451 18451
spec 18458 874 2087
refl 18451
law 18484
mp 18482 18483 18485
intro 18486
mp 18460 18481 18487
= 0 18452
= 18452 0
+ 1055 690
+ 1055 0
= 18491 18492
refl 18491
law 18494
subst 18493 690 565 2087 18495
= 18452 14286
= 18451 0
* 746 0
= 1057 18499
refl 1057
law 18501
subst 18500 874 874 11088 18502
= 18451 11092
subst 18504 748 746 2087 18485
subst 18498 1057 1057 18503 18505
subst 18498 1057 1055 2087 18506
refl 18452
law 18508
subst 18497 18451 1055 18507 18509
subst 18490 18491 1061 18496 18510
subst 18490 1061 621 2087 18511
subst 18489 18452 621 18512 18509
subst 2324 621 18452 18513 2386
subst 1479 0 748 2087 2087
subst 18446 621 18452 18514 18515
mp 18456 18488 18516
mp 18442 18450 18517
mp 14451 18518 14534
mp 18407 18437 18519
mp 14406 14407 18520
intro 18521
spec 218 748 3814
mp 18262 18523 2087
mp 18402 18524 2087
mp 18403 18522 18525
intro 18526
spec 225 743 5131
mp 18397 18528 2087
mp 18402 18527 18529
mp 89 2087 18530
intro 18531
= 0 743
= 17903 743
imp 18534 89
all 18535
imp 18536 89
imp 17907 17907
imp 18537 18538
spec 18106 743 18107
spec 18539 737 18540
+ 743 1
= 18542 743
spec 18535 1 2087
= 18542 0
subst 18533 743 741 2087 18130
= 18542 2
refl 18542
law 18548
subst 18547 743 741 18132 18549
subst 18545 2669 2669 2675 18550
subst 18545 2669 741 2670 18551
subst 18545 741 743 18546 18552
mp 18543 18544 18553
intro 18554
mp 18537 18541 18555
* 743 0
= 18557 737
imp 18558 89
all 18559
imp 18560 89
= 18557 8
imp 18562 89
all 18563
imp 18564 89
imp 197 17907
imp 18565 18566
spec 454 743 2087
spec 18567 737 18568
* 743 778
+ 18570 737
= 18557 18571
imp 18572 89
all 18573
imp 18574 89
= 18557 18570
imp 18576 89
all 18577
imp 18578 89
+ 18570 8
= 18557 18580
imp 18581 89
all 18582
imp 18583 89
imp 18584 18565
imp 18579 18585
= 18557 20
imp 18587 89
all 18588
imp 18589 89
= 18557 21
imp 18591 89
all 18592
imp 18593 89
imp 18594 18565
imp 18590 18595
all 18596
spec 858 743 2087
spec 18597 18570 18598
spec 18586 737 18599
= 18570 18570
spec 18577 778 2087
refl 18570
law 18603
mp 18601 18602 18604
intro 18605
mp 18579 18600 18606
= 0 18571
= 18571 0
= 18571 18203
= 18570 0
* 741 0
= 1092 18612
= 778 0
+ 778 1
spec 3 778 2087
= 18615 9328
refl 18615
law 18618
subst 18617 1 1 2135 18619
= 778 2
subst 18621 777 778 15301 9337
subst 18614 18615 18615 18620 18622
subst 18614 18615 778 18616 18623
refl 1092
law 18625
subst 18613 778 778 18624 18626
* 0 778
= 18570 18628
subst 18629 743 741 2087 18604
subst 18611 1092 1092 18627 18630
subst 18611 1092 960 2087 18631
refl 18571
law 18633
subst 18610 18570 960 18632 18634
subst 18609 18197 966 18202 18635
subst 18609 966 621 2087 18636
subst 18608 18571 621 18637 18634
subst 2324 621 18571 18638 2386
subst 1479 0 743 2087 2087
subst 18565 621 18571 18639 18640
mp 18575 18607 18641
mp 18561 18569 18642
mp 18143 18643 18239
mp 18088 18556 18644
mp 18088 18089 18645
intro 18646
spec 218 743 3814
mp 18396 18648 2087
mp 17907 18649 2087
mp 18533 18647 18650
mp 89 2087 18651
intro 18652
mp 18397 18532 18653
intro 18654
dne 18655
mp 89 2087 18656
intro 18657
mp 18263 18392 18658
intro 18659
dne 18660
mp 89 2087 18661
intro 18662
mp 17912 18258 18663
intro 18664
dne 18665
intro 18666
spec 225 737 5131
mp 17902 18668 2087
mp 17907 18667 18669
mp 89 2087 18670
intro 18671
imp 14112 89
+ 737 0
= 18674 8
imp 18675 89
all 18676
imp 18677 89
= 0 737
= 18674 706
imp 18680 89
all 18681
imp 18682 89
= 4084 737
imp 18684 89
all 18685
imp 18686 89
imp 18678 14566
imp 18687 18688
spec 14575 737 14576
spec 18689 706 18690
+ 712 653
= 18692 737
spec 18685 653 2087
= 18692 0
subst 18679 737 735 2087 14183
+ 710 653
= 18697 6759
refl 18697
law 18699
subst 18698 653 651 2087 18700
= 18692 2322
refl 18692
law 18703
subst 18702 712 710 10269 18704
subst 18695 18697 1096 18701 18705
subst 18695 1096 735 2087 18706
subst 18695 735 737 18696 18707
mp 18693 18694 18708
intro 18709
mp 18687 18691 18710
* 737 0
= 18712 706
imp 18713 89
all 18714
imp 18715 89
= 18712 8
imp 18717 89
all 18718
imp 18719 89
imp 197 18678
imp 18720 18721
spec 454 737 2087
spec 18722 706 18723
* 737 794
+ 18725 706
= 18712 18726
imp 18727 89
all 18728
imp 18729 89
= 18712 18725
imp 18731 89
all 18732
imp 18733 89
+ 18725 8
= 18712 18735
imp 18736 89
all 18737
imp 18738 89
imp 18739 18720
imp 18734 18740
= 18712 20
imp 18742 89
all 18743
imp 18744 89
= 18712 21
imp 18746 89
all 18747
imp 18748 89
imp 18749 18720
imp 18745 18750
all 18751
spec 858 737 2087
spec 18752 18725 18753
spec 18741 706 18754
= 18725 18725
spec 18732 794 2087
refl 18725
law 18758
mp 18756 18757 18759
intro 18760
mp 18734 18755 18761
= 0 18726
= 18726 0
+ 1143 706
+ 1143 0
= 18765 18766
refl 18765
law 18768
subst 18767 706 704 2087 18769
= 18726 2528
= 18725 0
= 1141 14174
= 794 0
+ 794 1
spec 3 794 2087
= 18775 9072
refl 18775
law 18778
subst 18777 1 1 2135 18779
= 794 2
= 793 0
= 1098 2098
refl 1098
law 18784
subst 18783 726 726 10705 18785
= 793 10709
refl 793
law 18788
subst 18787 232 547 2087 18789
subst 18782 1098 1098 18786 18790
subst 18782 1098 794 2087 18791
subst 18781 793 794 18792 9081
subst 18774 18775 18775 18780 18793
subst 18774 18775 794 18776 18794
refl 1141
law 18796
subst 18773 794 794 18795 18797
* 0 794
= 18725 18799
subst 18800 737 735 2087 18759
subst 18772 1141 1141 18798 18801
subst 18772 1141 1143 2087 18802
refl 18726
law 18804
subst 18771 18725 1143 18803 18805
subst 18764 18765 1149 18770 18806
subst 18764 1149 621 2087 18807
subst 18763 18726 621 18808 18805
subst 2324 621 18726 18809 2386
subst 1479 0 737 2087 2087
subst 18720 621 18726 18810 18811
mp 18730 18762 18812
mp 18716 18724 18813
mp 14602 18814 14685
mp 18683 18711 18815
mp 14553 14554 18816
intro 18817
spec 218 737 3814
mp 17901 18819 2087
mp 18678 18820 2087
mp 18679 18818 18821
intro 18822
spec 225 732 5131
mp 18673 18824 2087
mp 18678 18823 18825
mp 89 2087 18826
intro 18827
= 10311 695
imp 18829 89
all 18830
imp 18831 89
spec 186 695 2087
= 14256 695
imp 18834 89
all 18835
imp 18836 89
= 10311 732
imp 18838 89
all 18839
imp 18840 89
imp 14260 10315
imp 18841 18842
= 10311 20
imp 18844 89
all 18845
imp 18846 89
imp 113 10315
imp 18847 18848
all 18849
spec 130 701 2087
spec 18850 732 18851
spec 18843 695 18852
+ 701 659
= 18854 732
spec 18839 659 2087
= 18854 0
+ 699 659
= 18858 5899
refl 18858
law 18860
subst 18859 659 657 2087 18861
= 18854 10287
s 693
= 18864 0
spec 525 693 2087
subst 18865 697 699 2087 18866
subst 4169 695 693 2087 4194
subst 4152 18864 699 18867 18868
refl 18854
law 18870
subst 18863 701 699 18869 18871
subst 18857 18858 1153 18862 18872
subst 18857 1153 569 2087 18873
subst 18857 569 732 14280 18874
mp 18855 18856 18875
intro 18876
mp 18841 18853 18877
= 695 1
imp 18879 89
= 14297 695
imp 18881 89
all 18882
imp 18883 89
spec 14307 695 14308
* 732 573
+ 18886 695
= 14297 18887
imp 18888 89
all 18889
imp 18890 89
= 14297 18886
imp 18892 89
all 18893
imp 18894 89
+ 18886 8
= 14297 18896
imp 18897 89
all 18898
imp 18899 89
imp 18900 14305
imp 18895 18901
spec 14337 18886 14338
spec 18902 695 18903
= 18886 18886
spec 18893 573 2087
refl 18886
law 18907
mp 18905 18906 18908
intro 18909
mp 18895 18904 18910
= 0 18887
= 18887 0
+ 1164 695
+ 1164 0
= 18914 18915
refl 18914
law 18917
subst 18916 695 693 2087 18918
= 18887 4211
= 18886 0
= 1163 14358
refl 1163
law 18923
subst 18922 573 573 2261 18924
= 18886 2265
subst 18926 732 569 2087 18908
subst 18921 1163 1163 18925 18927
subst 18921 1163 1164 2087 18928
refl 18887
law 18930
subst 18920 18886 1164 18929 18931
subst 18913 18914 1166 18919 18932
subst 18913 1166 621 2087 18933
subst 18912 18887 621 18934 18931
subst 2324 621 18887 18935 2386
subst 1479 0 732 2087 2087
subst 14305 621 18887 18936 18937
mp 18891 18911 18938
mp 18884 18885 18939
nz 690
law 18941
mp 18880 18940 18942
mp 18837 18878 18943
mp 18832 18833 18944
intro 18945
mp 14261 18946 14384
mp 89 2087 18947
intro 18948
mp 18673 18828 18949
intro 18950
dne 18951
intro 18952
mp 14260 18953 14388
mp 89 2087 18954
intro 18955
= 14397 706
imp 18957 89
all 18958
imp 18959 89
= 4084 728
imp 18961 89
all 18962
imp 18963 89
imp 14401 14566
imp 18964 18965
spec 14575 728 14576
spec 18966 706 18967
+ 712 644
= 18969 728
spec 18962 644 2087
= 18969 0
+ 710 644
= 18973 6759
refl 18973
law 18975
subst 18974 644 642 2087 18976
= 18969 2735
refl 18969
law 18979
subst 18978 712 710 10269 18980
subst 18972 18973 1168 18977 18981
subst 18972 1168 726 2087 18982
subst 18972 726 728 14434 18983
mp 18970 18971 18984
intro 18985
mp 18964 18968 18986
= 14452 706
imp 18988 89
all 18989
imp 18990 89
spec 14462 706 14463
* 728 1106
+ 18993 706
= 14452 18994
imp 18995 89
all 18996
imp 18997 89
= 14452 18993
imp 18999 89
all 19000
imp 19001 89
+ 18993 8
= 14452 19003
imp 19004 89
all 19005
imp 19006 89
imp 19007 14460
imp 19002 19008
spec 14492 18993 14493
spec 19009 706 19010
= 18993 18993
spec 19000 1106 2087
refl 18993
law 19014
mp 19012 19013 19015
intro 19016
mp 19002 19011 19017
= 0 18994
= 18994 0
= 18994 2528
= 18993 0
= 1188 14513
refl 1188
law 19024
subst 19023 1106 1106 2482 19025
= 18993 2486
subst 19027 728 726 2087 19015
subst 19022 1188 1188 19026 19028
subst 19022 1188 1143 2087 19029
refl 18994
law 19031
subst 19021 18993 1143 19030 19032
subst 19020 18765 1149 18770 19033
subst 19020 1149 621 2087 19034
subst 19019 18994 621 19035 19032
subst 2324 621 18994 19036 2386
subst 1479 0 728 2087 2087
subst 14460 621 18994 19037 19038
mp 18998 19018 19039
mp 18991 18992 19040
mp 14602 19041 14685
mp 18960 18987 19042
mp 14553 14554 19043
intro 19044
mp 14402 19045 14541
intro 19046
mp 14401 19047 14545
mp 89 2087 19048
intro 19049
= 14246 644
imp 19051 89
all 19052
imp 19053 89
= 3457 723
imp 19055 89
all 19056
imp 19057 89
imp 14250 5437
imp 19058 19059
spec 5456 723 5457
spec 19060 644 19061
+ 648 701
= 19063 723
spec 19056 701 2087
= 19063 0
+ 561 701
= 19067 2167
refl 19067
law 19069
subst 19068 701 699 2087 19070
= 19063 15092
refl 19063
law 19073
subst 19072 648 561 5468 19074
subst 19066 19067 1194 19071 19075
subst 19066 1194 721 2087 19076
subst 19066 721 723 14585 19077
mp 19064 19065 19078
intro 19079
mp 19058 19062 19080
= 14603 644
imp 19082 89
all 19083
imp 19084 89
spec 14613 644 14614
* 723 1199
+ 19087 644
= 14603 19088
imp 19089 89
all 19090
imp 19091 89
= 14603 19087
imp 19093 89
all 19094
imp 19095 89
+ 19087 8
= 14603 19097
imp 19098 89
all 19099
imp 19100 89
imp 19101 14611
imp 19096 19102
spec 14643 19087 14644
spec 19103 644 19104
= 19087 19087
spec 19094 1199 2087
refl 19087
law 19108
mp 19106 19107 19109
intro 19110
mp 19096 19105 19111
= 0 19088
= 19088 0
+ 601 644
= 19115 17754
refl 19115
law 19117
subst 19116 644 642 2087 19118
= 19088 2735
= 19087 0
= 1222 14664
refl 1222
law 19123
subst 19122 1199 1199 2719 19124
= 19087 2723
subst 19126 723 721 2087 19109
subst 19121 1222 1222 19125 19127
subst 19121 1222 601 2087 19128
refl 19088
law 19130
subst 19120 19087 601 19129 19131
subst 19114 19115 1226 19119 19132
subst 19114 1226 621 2087 19133
subst 19113 19088 621 19134 19131
subst 2324 621 19088 19135 2386
subst 1479 0 723 2087 2087
subst 14611 621 19088 19136 19137
mp 19092 19112 19138
mp 19085 19086 19139
mp 5477 19140 5555
mp 19054 19081 19141
mp 5442 5443 19142
intro 19143
mp 14549 19144 14692
intro 19145
mp 14250 19146 14706
mp 89 2087 19147
intro 19148
= 14716 57
imp 19150 89
all 19151
imp 19152 89
= 233 717
imp 19154 89
all 19155
imp 19156 89
imp 14720 237
imp 19157 19158
spec 3138 717 3139
spec 19159 57 19160
+ 232 706
= 19162 717
spec 19155 706 2087
= 19162 0
+ 547 706
= 19166 2178
refl 19166
law 19168
subst 19167 706 704 2087 19169
= 19162 2528
refl 19162
law 19172
subst 19171 232 547 5588 19173
subst 19165 19166 1230 19170 19174
subst 19165 1230 715 2087 19175
subst 19165 715 717 14740 19176
mp 19163 19164 19177
intro 19178
mp 19157 19161 19179
= 14756 57
imp 19181 89
all 19182
imp 19183 89
spec 14766 57 14767
* 717 984
+ 19186 57
= 14756 19187
imp 19188 89
all 19189
imp 19190 89
= 14756 19186
imp 19192 89
all 19193
imp 19194 89
+ 19186 8
= 14756 19196
imp 19197 89
all 19198
imp 19199 89
imp 19200 14764
imp 19195 19201
spec 14796 19186 14797
spec 19202 57 19203
= 19186 19186
spec 19193 984 2087
refl 19186
law 19207
mp 19205 19206 19208
intro 19209
mp 19195 19204 19210
= 0 19187
= 19187 0
= 19187 524
= 19186 0
= 1252 14816
= 984 0
+ 984 1
spec 3 984 2087
+ 984 0
= 19218 19220
refl 19218
law 19222
subst 19221 1 1 2135 19223
= 984 2
= 983 0
= 1234 2098
refl 1234
law 19228
subst 19227 752 752 14843 19229
= 983 14847
refl 983
law 19232
subst 19231 232 547 2087 19233
subst 19226 1234 1234 19230 19234
subst 19226 1234 984 2087 19235
subst 19225 983 984 19236 9697
subst 19217 19218 19218 19224 19237
subst 19217 19218 984 19219 19238
refl 1252
law 19240
subst 19216 984 984 19239 19241
* 0 984
= 19186 19243
subst 19244 717 715 2087 19208
subst 19215 1252 1252 19242 19245
subst 19215 1252 630 2087 19246
refl 19187
law 19248
subst 19214 19186 630 19247 19249
subst 19213 632 632 2329 19250
subst 19213 632 621 2087 19251
subst 19212 19187 621 19252 19249
subst 2324 621 19187 19253 2386
subst 1479 0 717 2087 2087
subst 14764 621 19187 19254 19255
mp 19191 19211 19256
mp 19184 19185 19257
mp 5597 19258 5656
mp 19153 19180 19259
mp 3439 3440 19260
intro 19261
mp 14721 19262 14869
mp 89 2087 19263
intro 19264
mp 14245 19149 19265
intro 19266
dne 19267
mp 89 2087 19268
intro 19269
mp 14396 19050 19270
intro 19271
dne 19272
mp 89 2087 19273
intro 19274
mp 14255 18956 19275
intro 19276
dne 19277
mp 89 2087 19278
intro 19279
mp 17902 18672 19280
intro 19281
dne 19282
intro 19283
mp 14720 19284 14873
mp 89 2087 19285
intro 19286
= 4084 653
imp 19288 89
all 19289
imp 19290 89
= 3538 712
imp 19292 89
all 19293
imp 19294 89
imp 14566 6368
imp 19295 19296
spec 8361 712 8362
spec 19297 653 19298
+ 659 659
= 19300 712
spec 19293 659 2087
= 19300 0
+ 657 659
= 19304 6770
refl 19304
law 19306
subst 19305 659 657 2087 19307
= 19300 10287
refl 19300
law 19310
subst 19309 659 657 8375 19311
subst 19303 19304 1256 19308 19312
subst 19303 1256 710 2087 19313
subst 19303 710 712 14890 19314
mp 19301 19302 19315
intro 19316
mp 19295 19299 19317
= 14901 653
imp 19319 89
all 19320
imp 19321 89
spec 14911 653 14912
* 712 1263
+ 19324 653
= 14901 19325
imp 19326 89
all 19327
imp 19328 89
= 14901 19324
imp 19330 89
all 19331
imp 19332 89
+ 19324 8
= 14901 19334
imp 19335 89
all 19336
imp 19337 89
imp 19338 14909
imp 19333 19339
spec 14941 19324 14942
spec 19340 653 19341
= 19324 19324
spec 19331 1263 2087
refl 19324
law 19345
mp 19343 19344 19346
intro 19347
mp 19333 19342 19348
= 0 19325
= 19325 0
+ 598 653
+ 598 0
= 19352 19353
refl 19352
law 19355
subst 19354 653 651 2087 19356
= 19325 2322
= 19324 0
= 1287 10262
refl 1287
law 19361
subst 19360 1263 1263 15520 19362
= 19324 15524
subst 19364 712 710 2087 19346
subst 19359 1287 1287 19363 19365
subst 19359 1287 598 2087 19366
refl 19325
law 19368
subst 19358 19324 598 19367 19369
subst 19351 19352 1291 19357 19370
subst 19351 1291 621 2087 19371
subst 19350 19325 621 19372 19369
subst 2324 621 19325 19373 2386
subst 1479 0 712 2087 2087
subst 14909 621 19325 19374 19375
mp 19329 19349 19376
mp 19322 19323 19377
mp 8386 19378 8449
mp 19291 19318 19379
mp 8347 8348 19380
intro 19381
mp 14877 19382 14991
intro 19383
mp 14566 19384 15000
mp 89 2087 19385
intro 19386
= 2871 648
imp 19388 89
all 19389
imp 19390 89
= 2993 706
imp 19392 89
all 19393
imp 19394 89
imp 10324 6359
imp 19395 19396
spec 10854 706 10855
spec 19397 648 19398
+ 653 659
= 19400 706
spec 19393 659 2087
= 19400 0
+ 651 659
= 19404 3033
refl 19404
law 19406
subst 19405 659 657 2087 19407
= 19400 10287
refl 19400
law 19410
subst 19409 653 651 5398 19411
subst 19403 19404 1295 19408 19412
subst 19403 1295 704 2087 19413
subst 19403 704 706 10341 19414
mp 19401 19402 19415
intro 19416
mp 19395 19399 19417
= 10357 648
imp 19419 89
all 19420
imp 19421 89
spec 10367 648 10368
* 706 1302
+ 19424 648
= 10357 19425
imp 19426 89
all 19427
imp 19428 89
= 10357 19424
imp 19430 89
all 19431
imp 19432 89
+ 19424 8
= 10357 19434
imp 19435 89
all 19436
imp 19437 89
imp 19438 10365
imp 19433 19439
spec 10397 19424 10398
spec 19440 648 19441
= 19424 19424
spec 19431 1302 2087
refl 19424
law 19445
mp 19443 19444 19446
intro 19447
mp 19433 19442 19448
= 0 19425
= 19425 0
+ 1317 648
+ 1317 0
= 19452 19453
refl 19452
law 19455
subst 19454 648 561 2087 19456
= 19425 4465
= 19424 0
= 1319 10418
= 1302 0
+ 772 0
= 1301 19462
refl 1301
law 19464
subst 19463 57 57 2104 19465
= 1302 524
= 771 0
= 1299 2098
refl 1299
law 19470
subst 19469 768 768 8763 19471
= 771 8767
refl 771
law 19474
subst 19473 232 547 2087 19475
subst 19468 1299 1299 19472 19476
subst 19468 1299 772 2087 19477
refl 1302
law 19479
subst 19467 771 772 19478 19480
subst 19461 1301 1301 19466 19481
subst 19461 1301 1302 2087 19482
refl 1319
law 19484
subst 19460 1302 1302 19483 19485
* 0 1302
= 19424 19487
subst 19488 706 704 2087 19446
subst 19459 1319 1319 19486 19489
subst 19459 1319 1317 2087 19490
refl 19425
law 19492
subst 19458 19424 1317 19491 19493
subst 19451 19452 1321 19457 19494
subst 19451 1321 621 2087 19495
subst 19450 19425 621 19496 19493
subst 2324 621 19425 19497 2386
subst 1479 0 706 2087 2087
subst 10365 621 19425 19498 19499
mp 19429 19449 19500
mp 19422 19423 19501
mp 10878 19502 10940
mp 19391 19418 19503
mp 10836 10837 19504
intro 19505
mp 1969 19506 10444
mp 89 2087 19507
intro 19508
mp 14710 19387 19509
intro 19510
dne 19511
intro 19512
mp 10324 19513 10448
mp 89 2087 19514
intro 19515
= 10311 57
imp 19517 89
all 19518
imp 19519 89
= 233 701
imp 19521 89
all 19522
imp 19523 89
imp 10315 237
imp 19524 19525
spec 3138 701 3139
spec 19526 57 19527
+ 232 690
= 19529 701
spec 19522 690 2087
= 19529 0
+ 547 690
= 19533 2178
refl 19533
law 19535
subst 19534 690 565 2087 19536
= 19529 14286
refl 19529
law 19539
subst 19538 232 547 5588 19540
subst 19532 19533 1325 19537 19541
subst 19532 1325 699 2087 19542
subst 19532 699 701 10469 19543
mp 19530 19531 19544
intro 19545
mp 19524 19528 19546
= 10485 57
imp 19548 89
all 19549
imp 19550 89
spec 10495 57 10496
* 701 1243
+ 19553 57
= 10485 19554
imp 19555 89
all 19556
imp 19557 89
= 10485 19553
imp 19559 89
all 19560
imp 19561 89
+ 19553 8
= 10485 19563
imp 19564 89
all 19565
imp 19566 89
imp 19567 10493
imp 19562 19568
spec 10525 19553 10526
spec 19569 57 19570
= 19553 19553
spec 19560 1243 2087
refl 19553
law 19574
mp 19572 19573 19575
intro 19576
mp 19562 19571 19577
= 0 19554
= 19554 0
= 19554 524
= 19553 0
= 1337 10545
refl 1337
law 19584
subst 19583 1243 1243 15645 19585
= 19553 15649
subst 19587 701 699 2087 19575
subst 19582 1337 1337 19586 19588
subst 19582 1337 630 2087 19589
refl 19554
law 19591
subst 19581 19553 630 19590 19592
subst 19580 632 632 2329 19593
subst 19580 632 621 2087 19594
subst 19579 19554 621 19595 19592
subst 2324 621 19554 19596 2386
subst 1479 0 701 2087 2087
subst 10493 621 19554 19597 19598
mp 19558 19578 19599
mp 19551 19552 19600
mp 5597 19601 5656
mp 19520 19547 19602
mp 3439 3440 19603
intro 19604
mp 10452 19605 10583
intro 19606
mp 10315 19607 10592
mp 89 2087 19608
intro 19609
= 10597 695
imp 19611 89
all 19612
imp 19613 89
imp 10601 10601
imp 19614 19615
spec 14424 695 14425
spec 19616 690 19617
+ 695 1
= 19619 695
spec 19612 1 2087
= 19619 0
+ 693 1
spec 3 693 2087
= 19623 7732
refl 19623
law 19626
subst 19625 1 1 2135 19627
= 19619 2
refl 19619
law 19630
subst 19629 695 693 8040 19631
subst 19622 19623 19623 19628 19632
subst 19622 19623 693 19624 19633
subst 19622 693 695 10619 19634
mp 19620 19621 19635
intro 19636
mp 19614 19618 19637
= 10635 690
imp 19639 89
all 19640
imp 19641 89
spec 10645 690 10646
* 695 782
+ 19644 690
= 10635 19645
imp 19646 89
all 19647
imp 19648 89
= 10635 19644
imp 19650 89
all 19651
imp 19652 89
+ 19644 8
= 10635 19654
imp 19655 89
all 19656
imp 19657 89
imp 19658 10643
imp 19653 19659
spec 10675 19644 10676
spec 19660 690 19661
= 19644 19644
spec 19651 782 2087
refl 19644
law 19665
mp 19663 19664 19666
intro 19667
mp 19653 19662 19668
= 0 19645
= 19645 0
= 19645 14286
= 19644 0
= 1355 8033
= 782 0
+ 1204 0
= 1341 19676
refl 1341
law 19678
subst 19677 57 57 2104 19679
= 782 524
= 781 0
= 1339 2098
refl 1339
law 19684
subst 19683 778 778 18624 19685
= 781 18628
refl 781
law 19688
subst 19687 232 547 2087 19689
subst 19682 1339 1339 19686 19690
subst 19682 1339 1204 2087 19691
refl 782
law 19693
subst 19681 781 1204 19692 19694
subst 19675 1341 1341 19680 19695
subst 19675 1341 782 2087 19696
refl 1355
law 19698
subst 19674 782 782 19697 19699
* 0 782
= 19644 19701
subst 19702 695 693 2087 19666
subst 19673 1355 1355 19700 19703
subst 19673 1355 1055 2087 19704
refl 19645
law 19706
subst 19672 19644 1055 19705 19707
subst 19671 18491 1061 18496 19708
subst 19671 1061 621 2087 19709
subst 19670 19645 621 19710 19707
subst 2324 621 19645 19711 2386
subst 1479 0 695 2087 2087
subst 10643 621 19645 19712 19713
mp 19649 19669 19714
mp 19642 19643 19715
mp 14451 19716 14534
mp 14406 19638 19717
mp 14406 14407 19718
intro 19719
mp 10602 19720 10731
intro 19721
mp 10601 19722 10735
mp 89 2087 19723
intro 19724
* 690 609
+ 19726 57
= 8129 19727
imp 19728 89
all 19729
imp 19730 89
= 8129 19726
imp 19732 89
all 19733
imp 19734 89
+ 19726 8
= 8129 19736
imp 19737 89
all 19738
imp 19739 89
imp 19740 8137
imp 19735 19741
spec 8169 19726 8170
spec 19742 57 19743
= 19726 19726
spec 19733 609 2087
refl 19726
law 19747
mp 19745 19746 19748
intro 19749
mp 19735 19744 19750
= 0 19727
= 19727 0
= 19727 524
= 19726 0
= 1373 8191
refl 1373
law 19757
subst 19756 609 609 2276 19758
= 19726 2280
subst 19760 690 565 2087 19748
subst 19755 1373 1373 19759 19761
subst 19755 1373 630 2087 19762
refl 19727
law 19764
subst 19754 19726 630 19763 19765
subst 19753 632 632 2329 19766
subst 19753 632 621 2087 19767
subst 19752 19727 621 19768 19765
subst 2324 621 19727 19769 2386
subst 1479 0 690 2087 2087
subst 8137 621 19727 19770 19771
mp 19731 19751 19772
mp 10773 10774 19773
mp 5597 19774 5656
mp 10742 10769 19775
mp 3439 3440 19776
intro 19777
mp 8084 19778 8220
mp 89 2087 19779
intro 19780
mp 10596 19725 19781
intro 19782
dne 19783
mp 89 2087 19784
intro 19785
mp 10310 19610 19786
intro 19787
dne 19788
mp 89 2087 19789
intro 19790
mp 10320 19516 19791
intro 19792
dne 19793
intro 19794
mp 8083 19795 8224
mp 89 2087 19796
intro 19797
= 2932 644
imp 19799 89
all 19800
imp 19801 89
= 3457 664
imp 19803 89
all 19804
imp 19805 89
imp 8232 5437
imp 19806 19807
spec 5456 664 5457
spec 19808 644 19809
+ 648 644
= 19811 664
spec 19804 644 2087
= 19811 0
+ 561 644
= 19815 2167
refl 19815
law 19817
subst 19816 644 642 2087 19818
= 19811 2735
refl 19811
law 19821
subst 19820 648 561 5468 19822
subst 19814 19815 1375 19819 19823
subst 19814 1375 662 2087 19824
subst 19814 662 664 8241 19825
mp 19812 19813 19826
intro 19827
mp 19806 19810 19828
= 8254 644
imp 19830 89
all 19831
imp 19832 89
spec 8264 644 8265
* 664 1381
+ 19835 644
= 8254 19836
imp 19837 89
all 19838
imp 19839 89
= 8254 19835
imp 19841 89
all 19842
imp 19843 89
+ 19835 8
= 8254 19845
imp 19846 89
all 19847
imp 19848 89
imp 19849 8262
imp 19844 19850
spec 8294 19835 8295
spec 19851 644 19852
= 19835 19835
spec 19842 1381 2087
refl 19835
law 19856
mp 19854 19855 19857
intro 19858
mp 19844 19853 19859
= 0 19836
= 19836 0
= 19836 2735
= 19835 0
= 1395 6313
= 1381 0
+ 1381 1
spec 3 1381 2087
+ 1381 0
= 19867 19869
refl 19867
law 19871
subst 19870 1 1 2135 19872
= 1381 2
subst 19874 1380 1381 2729 7905
subst 19866 19867 19867 19873 19875
subst 19866 19867 1381 19868 19876
refl 1395
law 19878
subst 19865 1381 1381 19877 19879
* 0 1381
= 19835 19881
subst 19882 664 662 2087 19857
subst 19864 1395 1395 19880 19883
subst 19864 1395 601 2087 19884
refl 19836
law 19886
subst 19863 19835 601 19885 19887
subst 19862 19115 1226 19119 19888
subst 19862 1226 621 2087 19889
subst 19861 19836 621 19890 19887
subst 2324 621 19836 19891 2386
subst 1479 0 664 2087 2087
subst 8262 621 19836 19892 19893
mp 19840 19860 19894
mp 19833 19834 19895
mp 5477 19896 5555
mp 19802 19829 19897
mp 5442 5443 19898
intro 19899
mp 1986 19900 8336
intro 19901
mp 8232 19902 8340
mp 89 2087 19903
intro 19904
* 659 1401
+ 19906 653
= 6402 19907
imp 19908 89
all 19909
imp 19910 89
= 6402 19906
imp 19912 89
all 19913
imp 19914 89
+ 19906 8
= 6402 19916
imp 19917 89
all 19918
imp 19919 89
imp 19920 6410
imp 19915 19921
spec 6442 19906 6443
spec 19922 653 19923
= 19906 19906
spec 19913 1401 2087
refl 19906
law 19927
mp 19925 19926 19928
intro 19929
mp 19915 19924 19930
= 0 19907
= 19907 0
= 19907 2322
= 19906 0
= 1415 6458
= 1401 0
+ 1401 1
spec 3 1401 2087
= 19938 15769
refl 19938
law 19941
subst 19940 1 1 2135 19942
= 1401 2
subst 19944 1400 1401 15785 16021
subst 19937 19938 19938 19943 19945
subst 19937 19938 1401 19939 19946
refl 1415
law 19948
subst 19936 1401 1401 19947 19949
* 0 1401
= 19906 19951
subst 19952 659 657 2087 19928
subst 19935 1415 1415 19950 19953
subst 19935 1415 598 2087 19954
refl 19907
law 19956
subst 19934 19906 598 19955 19957
subst 19933 19352 1291 19357 19958
subst 19933 1291 621 2087 19959
subst 19932 19907 621 19960 19957
subst 2324 621 19907 19961 2386
subst 1479 0 659 2087 2087
subst 6410 621 19907 19962 19963
mp 19911 19931 19964
mp 8390 8391 19965
mp 8386 19966 8449
mp 8347 8384 19967
mp 8347 8348 19968
intro 19969
mp 6369 19970 6484
intro 19971
mp 6368 19972 6488
mp 89 2087 19973
intro 19974
* 653 1419
+ 19976 57
= 6530 19977
imp 19978 89
all 19979
imp 19980 89
= 6530 19976
imp 19982 89
all 19983
imp 19984 89
+ 19976 8
= 6530 19986
imp 19987 89
all 19988
imp 19989 89
imp 19990 6538
imp 19985 19991
spec 6570 19976 6571
spec 19992 57 19993
= 19976 19976
spec 19983 1419 2087
refl 19976
law 19997
mp 19995 19996 19998
intro 19999
mp 19985 19994 20000
= 0 19977
= 19977 0
= 19977 524
= 19976 0
= 1431 5391
= 1419 0
+ 1419 1
spec 3 1419 2087
+ 1419 0
= 20008 20010
refl 20008
law 20012
subst 20011 1 1 2135 20013
= 1419 2
= 1418 0
= 1417 2098
refl 1417
law 20018
subst 20017 1243 1243 15645 20019
= 1418 15649
refl 1418
law 20022
subst 20021 232 547 2087 20023
subst 20016 1417 1417 20020 20024
subst 20016 1417 1419 2087 20025
refl 1419
law 20027
subst 20015 1418 1419 20026 20028
subst 20007 20008 20008 20014 20029
subst 20007 20008 1419 20009 20030
refl 1431
law 20032
subst 20006 1419 1419 20031 20033
* 0 1419
= 19976 20035
subst 20036 653 651 2087 19998
subst 20005 1431 1431 20034 20037
subst 20005 1431 630 2087 20038
refl 19977
law 20040
subst 20004 19976 630 20039 20041
subst 20003 632 632 2329 20042
subst 20003 632 621 2087 20043
subst 20002 19977 621 20044 20041
subst 2324 621 19977 20045 2386
subst 1479 0 653 2087 2087
subst 6538 621 19977 20046 20047
mp 19981 20001 20048
mp 8492 8493 20049
mp 5597 20050 5656
mp 8472 8488 20051
mp 3439 3440 20052
intro 20053
mp 2001 20054 6617
mp 89 2087 20055
intro 20056
mp 6364 19975 20057
intro 20058
dne 20059
mp 89 2087 20060
intro 20061
mp 8228 19905 20062
intro 20063
dne 20064
intro 20065
mp 6359 20066 6626
mp 89 2087 20067
intro 20068
* 648 613
+ 20070 57
= 5478 20071
imp 20072 89
all 20073
imp 20074 89
= 5478 20070
imp 20076 89
all 20077
imp 20078 89
+ 20070 8
= 5478 20080
imp 20081 89
all 20082
imp 20083 89
imp 20084 5486
imp 20079 20085
spec 5517 20070 5518
spec 20086 57 20087
= 20070 20070
spec 20077 613 2087
refl 20070
law 20091
mp 20089 20090 20092
intro 20093
mp 20079 20088 20094
= 0 20071
= 20071 0
= 20071 524
= 20070 0
= 1445 5535
refl 1445
law 20101
subst 20100 613 613 2356 20102
= 20070 2360
subst 20104 648 561 2087 20092
subst 20099 1445 1445 20103 20105
subst 20099 1445 630 2087 20106
refl 20071
law 20108
subst 20098 20070 630 20107 20109
subst 20097 632 632 2329 20110
subst 20097 632 621 2087 20111
subst 20096 20071 621 20112 20109
subst 2324 621 20071 20113 2386
subst 1479 0 648 2087 2087
subst 5486 621 20071 20114 20115
mp 20075 20095 20116
mp 6664 6665 20117
mp 5597 20118 5656
mp 6633 6660 20119
mp 3439 3440 20120
intro 20121
mp 5438 20122 5562
intro 20123
mp 5437 20124 5566
mp 89 2087 20125
intro 20126
* 644 1452
+ 20128 232
= 4538 20129
imp 20130 89
all 20131
imp 20132 89
= 4538 20128
imp 20134 89
all 20135
imp 20136 89
+ 20128 8
= 4538 20138
imp 20139 89
all 20140
imp 20141 89
imp 20142 4546
imp 20137 20143
spec 4577 20128 4578
spec 20144 232 20145
= 20128 20128
spec 20135 1452 2087
refl 20128
law 20149
mp 20147 20148 20150
intro 20151
mp 20137 20146 20152
= 0 20129
= 20129 0
+ 606 232
+ 606 0
= 20156 20157
refl 20156
law 20159
subst 20158 232 547 2087 20160
= 20129 4656
= 20128 0
= 1468 5634
= 1452 0
+ 1449 0
= 1451 20166
refl 1451
law 20168
subst 20167 57 57 2104 20169
= 1452 524
= 1448 0
= 1447 2098
refl 1447
law 20174
subst 20173 1401 1401 19947 20175
= 1448 19951
refl 1448
law 20178
subst 20177 232 547 2087 20179
subst 20172 1447 1447 20176 20180
subst 20172 1447 1449 2087 20181
refl 1452
law 20183
subst 20171 1448 1449 20182 20184
subst 20165 1451 1451 20170 20185
subst 20165 1451 1452 2087 20186
refl 1468
law 20188
subst 20164 1452 1452 20187 20189
* 0 1452
= 20128 20191
subst 20192 644 642 2087 20150
subst 20163 1468 1468 20190 20193
subst 20163 1468 606 2087 20194
refl 20129
law 20196
subst 20162 20128 606 20195 20197
subst 20155 20156 1470 20161 20198
subst 20155 1470 621 2087 20199
subst 20154 20129 621 20200 20197
subst 2324 621 20129 20201 2386
subst 1479 0 644 2087 2087
subst 4546 621 20129 20202 20203
mp 20133 20153 20204
mp 4542 4550 20205
mp 4537 20206 4670
mp 4512 8672 20207
mp 4512 4513 20208
intro 20209
mp 2016 20210 5661
intro 20211
mp 4521 20212 5665
mp 89 2087 20213
intro 20214
= 539 621
imp 20216 89
all 20217
imp 20218 89
= 539 620
imp 20220 89
all 20221
imp 20222 89
= 539 17642
imp 20224 89
all 20225
imp 20226 89
imp 20227 3799
imp 20223 20228
spec 5716 620 5717
spec 20229 57 20230
= 620 620
spec 20221 617 2087
mp 20232 20233 2378
intro 20234
mp 20223 20231 20235
subst 2324 621 621 17751 2386
subst 1479 0 232 2087 2087
subst 3799 621 621 20237 20238
mp 20219 20236 20239
mp 5684 5688 20240
mp 5597 20241 5656
mp 3439 5680 20242
mp 3439 3440 20243
intro 20244
mp 2031 20245 3817
mp 89 2087 20246
intro 20247
mp 5570 20215 20248
intro 20249
dne 20250
mp 89 2087 20251
intro 20252
mp 5433 20127 20253
intro 20254
dne 20255
mp 89 2087 20256
intro 20257
mp 6355 20069 20258
intro 20259
dne 20260
mp 89 2087 20261
intro 20262
mp 8079 19798 20263
intro 20264
dne 20265
mp 89 2087 20266
intro 20267
mp 14715 19287 20268
intro 20269
dne 20270
intro 20271
intro 20272
intro 20273
gen 20274
mp 17726 17897 20275
mp 1486 17718 20276
intro 20277
= 1470 0
* 232 1224
+ 20280 3178
= 20281 0
subst 1480 621 621 2383 2383
+ 620 3178
+ 620 0
= 20284 20285
refl 20284
law 20287
subst 20286 3178 57 3182 20288
= 20281 6091
= 20280 539
refl 20280
law 20292
subst 20291 1224 617 2087 20293
refl 20281
law 20295
subst 20290 20280 620 20294 20296
subst 20282 20284 621 20289 20297
subst 20282 621 621 20283 20298
+ 606 3121
+ 20280 300
= 20300 20301
+ 600 8
+ 20303 3121
+ 20280 11
= 20304 20305
all 20306
+ 20303 529
+ 595 20
* 232 20309
+ 20310 11
= 20308 20311
all 20312
all 20313
spec 537 595 2087
spec 20314 57 20315
spec 20307 57 20316
spec 20302 1 20317
subst 20279 20281 621 20299 20318
= 1470 20157
refl 1470
law 20321
subst 20320 547 547 2198 20322
= 1470 6026
subst 20324 606 606 17826 20322
subst 20279 1470 1470 20323 20325
subst 20279 1470 621 20319 20326
mp 1471 20278 20327
intro 20328
= 1468 0
* 232 1464
+ 20331 6982
= 20332 0
+ 597 642
= 20334 0
= 1466 19353
refl 1466
law 20337
subst 20336 642 642 4063 20338
= 20334 4067
= 0 598
spec 3 597 2087
refl 598
law 20343
subst 20341 598 597 20342 20344
refl 20334
law 20346
subst 20340 597 598 20345 20347
subst 20335 1466 1466 20339 20348
subst 20335 1466 606 2087 20349
+ 597 6982
+ 597 0
= 20351 20352
refl 20351
law 20354
subst 20353 6982 642 7003 20355
= 20332 7007
= 20331 539
refl 20331
law 20359
subst 20358 1464 590 2087 20360
refl 20332
law 20362
subst 20357 20331 597 20361 20363
subst 20333 20351 20334 20356 20364
subst 20333 20334 606 20350 20365
+ 1448 0
* 642 20367
+ 20331 5634
= 20368 20369
spec 6933 1401 6934
spec 20370 57 20371
subst 20330 20332 606 20366 20372
subst 20164 1452 1452 20184 20189
subst 20330 1468 606 20373 20374
mp 1469 20329 20375
intro 20376
= 1466 0
* 232 594
+ 20379 5776
= 20380 0
= 0 606
subst 20382 606 606 17826 17826
+ 600 5776
+ 600 0
= 20384 20385
refl 20384
law 20387
subst 20386 5776 57 5783 20388
= 20380 5787
= 20379 539
refl 20379
law 20392
subst 20391 594 595 2087 20393
refl 20380
law 20395
subst 20390 20379 600 20394 20396
subst 20381 20384 606 20389 20397
subst 20381 606 606 20383 20398
+ 598 3121
+ 20379 5
= 20400 20401
+ 597 8
+ 20403 3121
+ 20379 11
= 20404 20405
all 20406
+ 20403 529
+ 590 20
* 232 20409
+ 20410 11
= 20408 20411
all 20412
all 20413
spec 537 590 2087
spec 20414 57 20415
spec 20407 1 20416
spec 20402 57 20417
subst 20378 20380 606 20399 20418
= 1466 4067
subst 20420 598 598 20344 20338
subst 20378 1466 1466 20339 20421
subst 20378 1466 606 20419 20422
mp 1467 20377 20423
intro 20424
= 1464 0
+ 15878 6894
= 20427 0
= 590 0
+ 590 1
spec 3 590 2087
= 20430 15491
refl 20430
law 20433
subst 20432 1 1 2135 20434
= 590 2
subst 20436 589 590 15892 15891
subst 20429 20430 20430 20435 20437
subst 20429 20430 590 20431 20438
+ 589 6894
= 20440 15899
refl 20440
law 20442
subst 20441 6894 1 6910 20443
= 20427 6914
refl 20427
law 20446
subst 20445 15878 589 15908 20447
subst 20428 20440 590 20444 20448
subst 20428 590 590 20439 20449
spec 15917 1 15918
subst 20426 20427 590 20450 20451
= 1464 5634
refl 1464
law 20454
subst 20453 1401 1401 16021 20455
subst 20426 1464 590 20452 20456
mp 1465 20425 20457
intro 20458
= 1462 0
* 232 1460
+ 20461 6982
= 20462 0
+ 807 642
= 20464 0
= 923 11996
refl 923
law 20467
subst 20466 642 642 4063 20468
= 20464 4067
refl 20464
law 20471
subst 20470 807 808 12006 20472
subst 20465 923 923 20469 20473
subst 20465 923 584 2087 20474
+ 807 6982
= 20476 12013
refl 20476
law 20478
subst 20477 6982 642 7003 20479
= 20462 7007
= 20461 539
refl 20461
law 20483
subst 20482 1460 804 2087 20484
refl 20462
law 20486
subst 20481 20461 807 20485 20487
subst 20463 20476 20464 20480 20488
subst 20463 20464 584 20475 20489
* 642 7305
+ 20461 5634
= 20491 20492
spec 6933 757 6934
spec 20493 57 20494
subst 20460 20462 584 20490 20495
= 1462 5634
refl 1462
law 20498
subst 20497 1263 1263 15517 20499
subst 20460 1462 584 20496 20500
mp 1463 20459 20501
intro 20502
= 1460 0
* 232 1458
+ 20505 6982
= 20506 0
+ 894 642
= 20508 0
= 1180 11818
refl 1180
law 20511
subst 20510 642 642 4063 20512
= 20508 4067
refl 20508
law 20515
subst 20514 894 895 11828 20516
subst 20509 1180 1180 20513 20517
subst 20509 1180 804 2087 20518
+ 894 6982
= 20520 11835
refl 20520
law 20522
subst 20521 6982 642 7003 20523
= 20506 7007
= 20505 539
refl 20505
law 20527
subst 20526 1458 794 2087 20528
refl 20506
law 20530
subst 20525 20505 894 20529 20531
subst 20507 20520 20508 20524 20532
subst 20507 20508 804 20519 20533
* 642 5292
+ 20505 5634
= 20535 20536
spec 6933 699 6934
spec 20537 57 20538
subst 20504 20506 804 20534 20539
= 1460 5634
refl 1460
law 20542
subst 20541 757 757 7447 20543
subst 20504 1460 804 20540 20544
mp 1461 20503 20545
intro 20546
= 1458 0
+ 11451 6894
= 20549 0
subst 18781 793 794 9082 9081
subst 18774 18775 18775 18780 20551
subst 18774 18775 794 18776 20552
+ 793 6894
= 20554 9089
refl 20554
law 20556
subst 20555 6894 1 6910 20557
= 20549 6914
refl 20549
law 20560
subst 20559 11451 793 11475 20561
subst 20550 20554 794 20558 20562
subst 20550 794 794 20553 20563
spec 11483 1 11484
subst 20548 20549 794 20564 20565
= 1458 5634
refl 1458
law 20568
subst 20567 699 699 5908 20569
subst 20548 1458 794 20566 20570
mp 1459 20547 20571
intro 20572
= 1456 0
* 232 1454
+ 20575 6982
= 20576 0
+ 709 642
= 20578 0
= 1168 6759
refl 1168
law 20581
subst 20580 642 642 4063 20582
= 20578 4067
refl 20578
law 20585
subst 20584 709 710 7242 20586
subst 20579 1168 1168 20583 20587
subst 20579 1168 726 2087 20588
+ 709 6982
= 20590 4025
refl 20590
law 20592
subst 20591 6982 642 7003 20593
= 20576 7007
= 20575 539
refl 20575
law 20597
subst 20596 1454 657 2087 20598
refl 20576
law 20600
subst 20595 20575 709 20599 20601
subst 20577 20590 20578 20594 20602
subst 20577 20578 726 20589 20603
* 642 5870
+ 20575 5634
= 20605 20606
spec 6933 547 6934
spec 20607 57 20608
subst 20574 20576 726 20604 20609
= 1456 5634
refl 1456
law 20612
subst 20611 651 651 5837 20613
subst 20574 1456 726 20610 20614
mp 1457 20573 20615
intro 20616
= 1454 0
+ 6983 6894
= 20619 0
subst 6775 656 657 6995 6794
subst 6767 6768 6768 6774 20621
subst 6767 6768 657 6769 20622
+ 656 6894
= 20624 6967
refl 20624
law 20626
subst 20625 6894 1 6910 20627
= 20619 6914
refl 20619
law 20630
subst 20629 6983 656 7012 20631
subst 20620 20624 657 20628 20632
subst 20620 657 657 20623 20633
spec 7020 1 7021
subst 20618 20619 657 20634 20635
= 1454 5634
refl 1454
law 20638
subst 20637 547 547 2198 20639
subst 20618 1454 657 20636 20640
mp 1455 20617 20641
intro 20642
= 1451 0
+ 1449 6076
= 20645 0
* 232 19938
+ 20647 5776
= 20648 0
= 0 1452
subst 20650 1452 1452 20184 20184
+ 1448 5776
= 20652 20367
refl 20652
law 20654
subst 20653 5776 57 5783 20655
= 20648 5787
= 20647 539
refl 20647
law 20659
subst 20658 19938 1401 19939 20660
refl 20648
law 20662
subst 20657 20647 1448 20661 20663
subst 20649 20652 1452 20656 20664
subst 20649 1452 1452 20651 20665
+ 1449 7777
+ 20647 5
= 20667 20668
+ 1448 8
+ 20670 7777
+ 20647 11
= 20671 20672
all 20673
+ 20670 529
+ 1401 20
* 232 20676
+ 20677 11
= 20675 20678
all 20679
all 20680
spec 537 1401 2087
spec 20681 1 20682
spec 20674 1 20683
spec 20669 57 20684
subst 20646 20648 1452 20666 20685
subst 20167 57 6076 6146 20169
= 1451 524
refl 1449
law 20689
subst 20688 1449 1449 20690 20169
subst 20644 1451 20645 20687 20691
subst 20644 20645 1452 20686 20692
mp 1453 20643 20693
intro 20694
= 1447 0
* 232 1403
+ 20697 11548
= 20698 0
= 1449 0
+ 1449 1
spec 3 1449 2087
= 20701 20166
refl 20701
law 20704
subst 20703 1 1 2135 20705
= 1449 2
= 0 1449
spec 3 1448 2087
subst 20708 1449 1448 20709 20690
subst 20707 1448 1449 20710 20690
subst 20700 20701 20701 20706 20711
subst 20700 20701 1449 20702 20712
+ 1448 11548
= 20714 20367
refl 20714
law 20716
subst 20715 11548 1 11567 20717
= 20698 11571
= 20697 539
refl 20697
law 20721
subst 20720 1403 1401 2087 20722
refl 20698
law 20724
subst 20719 20697 1448 20723 20725
subst 20699 20714 1449 20718 20726
subst 20699 1449 1449 20713 20727
* 547 15914
+ 20697 2098
= 20729 20730
spec 6200 1263 6201
spec 20731 1 20732
subst 20696 20698 1449 20728 20733
subst 20173 1401 1401 16021 20175
subst 20696 1447 1449 20734 20735
mp 1450 20695 20736
intro 20737
= 1445 0
* 232 1443
+ 20740 11594
= 20741 0
= 630 0
+ 630 1
spec 3 630 2087
= 20744 2325
refl 20744
law 20747
subst 20746 1 1 2135 20748
= 630 2
= 0 630
spec 3 620 2087
refl 630
law 20753
subst 20751 630 620 20752 20754
subst 20750 620 630 20755 20754
subst 20743 20744 20744 20749 20756
subst 20743 20744 630 20745 20757
+ 620 11594
= 20759 20285
refl 20759
law 20761
subst 20760 11594 1 11616 20762
= 20741 11620
= 20740 539
refl 20740
law 20766
subst 20765 1443 617 2087 20767
refl 20741
law 20769
subst 20764 20740 620 20768 20770
subst 20742 20759 630 20763 20771
subst 20742 630 630 20758 20772
* 561 11706
+ 20740 5535
= 20774 20775
spec 7078 609 7079
spec 20776 1 20777
subst 20739 20741 630 20773 20778
subst 20100 613 613 2353 20102
subst 20739 1445 630 20779 20780
mp 1446 20738 20781
intro 20782
= 1443 0
* 232 1441
+ 20785 7033
= 20786 0
+ 586 561
= 20788 0
= 1059 14351
refl 1059
law 20791
subst 20790 561 561 2213 20792
= 20788 7042
= 0 587
spec 3 586 2087
subst 20795 587 586 20796 16739
refl 20788
law 20798
subst 20794 586 587 20797 20799
subst 20789 1059 1059 20793 20800
subst 20789 1059 617 2087 20801
+ 586 7033
+ 586 0
= 20803 20804
refl 20803
law 20806
subst 20805 7033 561 7055 20807
= 20786 7059
= 20785 539
refl 20785
law 20811
subst 20810 1441 581 2087 20812
refl 20786
law 20814
subst 20809 20785 586 20813 20815
subst 20787 20803 20788 20808 20816
subst 20787 20788 617 20802 20817
* 561 11661
+ 20785 5535
= 20819 20820
spec 7078 573 7079
spec 20821 57 20822
subst 20784 20786 617 20818 20823
subst 15704 609 609 2273 15706
subst 20784 1443 617 20824 20825
mp 1444 20783 20826
intro 20827
= 1441 0
* 232 1439
+ 20830 11594
= 20831 0
= 581 0
+ 581 1
spec 3 581 2087
= 20834 12163
refl 20834
law 20837
subst 20836 1 1 2135 20838
= 581 2
subst 20840 580 581 12173 12172
subst 20833 20834 20834 20839 20841
subst 20833 20834 581 20835 20842
+ 580 11594
= 20844 12180
refl 20844
law 20846
subst 20845 11594 1 11616 20847
= 20831 11620
= 20830 539
refl 20830
law 20851
subst 20850 1439 577 2087 20852
refl 20831
law 20854
subst 20849 20830 580 20853 20855
subst 20832 20844 581 20848 20856
subst 20832 581 581 20843 20857
* 561 7053
+ 20830 5535
= 20859 20860
spec 7078 569 7079
spec 20861 1 20862
subst 20829 20831 581 20858 20863
= 1441 5535
refl 1441
law 20866
subst 20865 573 573 2258 20867
subst 20829 1441 581 20864 20868
mp 1442 20828 20869
intro 20870
= 1439 0
+ 11642 11594
= 20873 0
subst 17785 576 577 11654 9483
subst 17778 17779 17779 17784 20875
subst 17778 17779 577 17780 20876
+ 576 11594
= 20878 11661
refl 20878
law 20880
subst 20879 11594 1 11616 20881
= 20873 11620
refl 20873
law 20884
subst 20883 11642 576 11670 20885
subst 20874 20878 577 20882 20886
subst 20874 577 577 20877 20887
spec 11678 1 11679
subst 20872 20873 577 20888 20889
= 1439 5535
refl 1439
law 20892
subst 20891 569 569 2243 20893
subst 20872 1439 577 20890 20894
mp 1440 20871 20895
intro 20896
= 1437 0
+ 7032 11594
= 20899 0
subst 2139 572 573 7046 2258
subst 2129 2130 2130 2138 20901
subst 2129 2130 573 2131 20902
+ 572 11594
= 20904 7053
refl 20904
law 20906
subst 20905 11594 1 11616 20907
= 20899 11620
refl 20899
law 20910
subst 20909 7032 572 7064 20911
subst 20900 20904 573 20908 20912
subst 20900 573 573 20903 20913
spec 7072 1 7080
subst 20898 20899 573 20914 20915
= 1437 5535
refl 1437
law 20918
subst 20917 565 565 2228 20919
subst 20898 1437 573 20916 20920
mp 1438 20897 20921
intro 20922
= 1435 0
* 232 1433
+ 20925 11594
= 20926 0
spec 3 568 2087
subst 12792 569 568 20928 2243
subst 2150 568 569 20929 2243
subst 2142 2143 2143 2149 20930
subst 2142 2143 569 2144 20931
+ 568 11594
= 20933 6047
refl 20933
law 20935
subst 20934 11594 1 11616 20936
= 20926 11620
= 20925 539
refl 20925
law 20940
subst 20939 1433 565 2087 20941
refl 20926
law 20943
subst 20938 20925 568 20942 20944
subst 20927 20933 569 20937 20945
subst 20927 569 569 20932 20946
* 561 5870
+ 20925 5535
= 20948 20949
spec 7078 547 7079
spec 20950 1 20951
subst 20924 20926 569 20947 20952
= 1435 5535
refl 1435
law 20955
subst 20954 561 561 2213 20956
subst 20924 1435 569 20953 20957
mp 1436 20923 20958
intro 20959
= 1433 0
* 232 7033
+ 20962 11594
= 20963 0
spec 3 564 2087
subst 16819 565 564 20965 2228
subst 2161 564 565 20966 2228
subst 2153 2154 2154 2160 20967
subst 2153 2154 565 2155 20968
+ 564 11594
= 20970 6086
refl 20970
law 20972
subst 20971 11594 1 11616 20973
= 20963 11620
= 20962 539
refl 20962
law 20977
subst 20976 7033 561 7055 20978
refl 20963
law 20980
subst 20975 20962 564 20979 20981
subst 20964 20970 565 20974 20982
subst 20964 565 565 20969 20983
* 561 3121
+ 20962 5535
= 20985 20986
spec 7078 57 7079
spec 20987 1 20988
subst 20961 20963 565 20984 20989
= 1433 5535
refl 1433
law 20992
subst 20991 547 547 2198 20993
subst 20961 1433 565 20990 20994
mp 1434 20960 20995
intro 20996
= 1431 0
* 232 1429
+ 20999 5893
= 21000 0
+ 620 5893
= 21002 20285
refl 21002
law 21004
subst 21003 5893 1 5916 21005
= 21000 5920
= 20999 539
refl 20999
law 21009
subst 21008 1429 617 2087 21010
refl 21000
law 21012
subst 21007 20999 620 21011 21013
subst 21001 21002 630 21006 21014
subst 21001 630 630 20758 21015
+ 1418 0
* 651 21017
+ 20999 5391
= 21018 21019
spec 5879 1243 5880
spec 21020 1 21021
subst 20998 21000 630 21016 21022
subst 20006 1419 1419 20028 20033
subst 20998 1431 630 21023 21024
mp 1432 20997 21025
intro 21026
= 1429 0
* 232 1427
+ 21029 5893
= 21030 0
subst 2341 616 617 17575 2368
subst 2333 2334 2334 2340 21032
subst 2333 2334 617 2335 21033
+ 616 5893
= 21035 15932
refl 21035
law 21037
subst 21036 5893 1 5916 21038
= 21030 5920
= 21029 539
refl 21029
law 21042
subst 21041 1427 613 2087 21043
refl 21030
law 21045
subst 21040 21029 616 21044 21046
subst 21031 21035 617 21039 21047
subst 21031 617 617 21034 21048
+ 1242 0
* 651 21050
+ 21029 5391
= 21051 21052
spec 5879 977 5880
spec 21053 1 21054
subst 21028 21030 617 21049 21055
subst 15620 1243 1243 15642 15647
subst 21028 1429 617 21056 21057
mp 1430 21027 21058
intro 21059
= 1427 0
+ 11687 5893
= 21062 0
subst 2351 612 613 11699 2353
subst 2344 2345 2345 2350 21064
subst 2344 2345 613 2346 21065
+ 612 5893
= 21067 11706
refl 21067
law 21069
subst 21068 5893 1 5916 21070
= 21062 5920
refl 21062
law 21073
subst 21072 11687 612 11715 21074
subst 21063 21067 613 21071 21075
subst 21063 613 613 21066 21076
spec 11724 1 11725
subst 21061 21062 613 21077 21078
= 1427 5391
refl 1427
law 21081
subst 21080 977 977 15201 21082
subst 21061 1427 613 21079 21083
mp 1428 21060 21084
intro 21085
= 1425 0
* 232 1423
+ 21088 5830
= 21089 0
+ 894 651
= 21091 0
= 994 11818
refl 994
law 21094
subst 21093 651 651 5837 21095
= 21091 5841
refl 21091
law 21098
subst 21097 894 895 11828 21099
subst 21092 994 994 21096 21100
subst 21092 994 609 2087 21101
+ 894 5830
= 21103 11835
refl 21103
law 21105
subst 21104 5830 651 5855 21106
= 21089 5859
= 21088 539
refl 21088
law 21110
subst 21109 1423 794 2087 21111
refl 21089
law 21113
subst 21108 21088 894 21112 21114
subst 21090 21103 21091 21107 21115
subst 21090 21091 609 21102 21116
* 651 4025
+ 21088 5391
= 21118 21119
spec 5879 657 5880
spec 21120 57 21121
subst 21087 21089 609 21117 21122
= 1425 5391
refl 1425
law 21125
subst 21124 715 715 10554 21126
subst 21087 1425 609 21123 21127
mp 1426 21086 21128
intro 21129
= 1423 0
+ 9067 5893
= 21132 0
+ 793 5893
= 21134 9089
refl 21134
law 21136
subst 21135 5893 1 5916 21137
= 21132 5920
refl 21132
law 21140
subst 21139 9067 793 9098 21141
subst 21133 21134 794 21138 21142
subst 21133 794 794 20553 21143
spec 9106 1 9107
subst 21131 21132 794 21144 21145
= 1423 5391
refl 1423
law 21148
subst 21147 657 657 6794 21149
subst 21131 1423 794 21146 21150
mp 1424 21130 21151
intro 21152
= 1421 0
+ 5892 5830
= 21155 0
+ 698 651
= 21157 0
= 943 5899
refl 943
law 21160
subst 21159 651 651 5837 21161
= 21157 5841
refl 21157
law 21164
subst 21163 698 699 5909 21165
subst 21158 943 943 21162 21166
subst 21158 943 726 2087 21167
+ 698 5830
= 21169 5914
refl 21169
law 21171
subst 21170 5830 651 5855 21172
= 21155 5859
refl 21155
law 21175
subst 21174 5892 698 5925 21176
subst 21156 21169 21157 21173 21177
subst 21156 21157 726 21168 21178
spec 5933 57 5934
subst 21154 21155 726 21179 21180
= 1421 5391
refl 1421
law 21183
subst 21182 642 642 4063 21184
subst 21154 1421 726 21181 21185
mp 1422 21153 21186
intro 21187
= 1417 0
* 232 1327
+ 21190 11548
= 21191 0
= 0 1419
spec 3 1418 2087
subst 21193 1419 1418 21194 20028
subst 20015 1418 1419 21195 20028
subst 20007 20008 20008 20014 21196
subst 20007 20008 1419 20009 21197
+ 1418 11548
= 21199 21017
refl 21199
law 21201
subst 21200 11548 1 11567 21202
= 21191 11571
= 21190 539
refl 21190
law 21206
subst 21205 1327 1243 2087 21207
refl 21191
law 21209
subst 21204 21190 1418 21208 21210
subst 21192 21199 1419 21203 21211
subst 21192 1419 1419 21198 21212
* 547 21050
+ 21190 2098
= 21214 21215
spec 6200 977 6201
spec 21216 1 21217
subst 21189 21191 1419 21213 21218
subst 20017 1243 1243 15642 20019
subst 21189 1417 1419 21219 21220
mp 1420 21188 21221
intro 21222
= 1415 0
* 232 1413
+ 21225 7188
= 21226 0
= 598 0
+ 598 1
spec 3 598 2087
= 21229 19353
refl 21229
law 21232
subst 21231 1 1 2135 21233
= 598 2
subst 21235 597 598 20345 20344
subst 21228 21229 21229 21234 21236
subst 21228 21229 598 21230 21237
+ 597 7188
= 21239 20352
refl 21239
law 21241
subst 21240 7188 1 7193 21242
= 21226 7197
= 21225 539
refl 21225
law 21246
subst 21245 1413 590 2087 21247
refl 21226
law 21249
subst 21244 21225 597 21248 21250
subst 21227 21239 598 21243 21251
subst 21227 598 598 21238 21252
* 657 15914
+ 21225 6458
= 21254 21255
spec 7216 1263 7217
spec 21256 1 21257
subst 21224 21226 598 21253 21258
subst 19936 1401 1401 16021 19949
subst 21224 1415 598 21259 21260
mp 1416 21223 21261
intro 21262
= 1413 0
* 232 1411
+ 21265 7229
= 21266 0
+ 813 657
= 21268 0
= 1283 14657
refl 1283
law 21271
subst 21270 657 657 6794 21272
= 21268 7239
refl 21268
law 21275
subst 21274 813 956 16205 21276
subst 21269 1283 1283 21273 21277
subst 21269 1283 590 2087 21278
+ 813 7229
= 21280 16212
refl 21280
law 21282
subst 21281 7229 657 7250 21283
= 21266 7254
= 21265 539
refl 21265
law 21287
subst 21286 1411 808 2087 21288
refl 21266
law 21290
subst 21285 21265 813 21289 21291
subst 21267 21280 21268 21284 21292
subst 21267 21268 590 21279 21293
* 657 7305
+ 21265 6458
= 21295 21296
spec 7216 757 7217
spec 21297 57 21298
subst 21264 21266 590 21294 21299
subst 15498 1263 1263 15517 15522
subst 21264 1413 590 21300 21301
mp 1414 21263 21302
intro 21303
= 1411 0
* 232 1409
+ 21306 7229
= 21307 0
+ 898 657
= 21309 0
+ 990 0
= 1277 21311
refl 1277
law 21313
subst 21312 657 657 6794 21314
= 21309 7239
= 0 990
spec 3 898 2087
refl 990
law 21319
subst 21317 990 898 21318 21320
refl 21309
law 21322
subst 21316 898 990 21321 21323
subst 21310 1277 1277 21315 21324
subst 21310 1277 808 2087 21325
+ 898 7229
+ 898 0
= 21327 21328
refl 21327
law 21330
subst 21329 7229 657 7250 21331
= 21307 7254
= 21306 539
refl 21306
law 21335
subst 21334 1409 895 2087 21336
refl 21307
law 21338
subst 21333 21306 898 21337 21339
subst 21308 21327 21309 21332 21340
subst 21308 21309 808 21326 21341
* 657 5292
+ 21306 6458
= 21343 21344
spec 7216 699 7217
spec 21345 57 21346
subst 21305 21307 808 21342 21347
= 1411 6458
refl 1411
law 21350
subst 21349 757 757 7447 21351
subst 21305 1411 808 21348 21352
mp 1412 21304 21353
intro 21354
= 1409 0
+ 11813 7188
= 21357 0
= 895 0
+ 895 1
spec 3 895 2087
= 21360 11818
refl 21360
law 21363
subst 21362 1 1 2135 21364
= 895 2
subst 21366 894 895 11828 11827
subst 21359 21360 21360 21365 21367
subst 21359 21360 895 21361 21368
+ 894 7188
= 21370 11835
refl 21370
law 21372
subst 21371 7188 1 7193 21373
= 21357 7197
refl 21357
law 21376
subst 21375 11813 894 11844 21377
subst 21358 21370 895 21374 21378
subst 21358 895 895 21369 21379
spec 11852 1 11853
subst 21356 21357 895 21380 21381
= 1409 6458
refl 1409
law 21384
subst 21383 699 699 5908 21385
subst 21356 1409 895 21382 21386
mp 1410 21355 21387
intro 21388
= 1407 0
* 232 1405
+ 21391 7229
= 21392 0
+ 938 657
= 21394 0
= 1267 13032
refl 1267
law 21397
subst 21396 657 657 6794 21398
= 21394 7239
refl 21394
law 21401
subst 21400 938 939 13040 21402
subst 21395 1267 1267 21399 21403
subst 21395 1267 794 2087 21404
+ 938 7229
= 21406 5953
refl 21406
law 21408
subst 21407 7229 657 7250 21409
= 21392 7254
= 21391 539
refl 21391
law 21413
subst 21412 1405 710 2087 21414
refl 21392
law 21416
subst 21411 21391 938 21415 21417
subst 21393 21406 21394 21410 21418
subst 21393 21394 794 21405 21419
* 657 5870
+ 21391 6458
= 21421 21422
spec 7216 547 7217
spec 21423 57 21424
subst 21390 21392 794 21420 21425
= 1407 6458
refl 1407
law 21428
subst 21427 651 651 5837 21429
subst 21390 1407 794 21426 21430
mp 1408 21389 21431
intro 21432
= 1405 0
+ 7230 7188
= 21435 0
subst 6764 709 710 7242 6000
subst 6756 6757 6757 6763 21437
subst 6756 6757 710 6758 21438
+ 709 7188
= 21440 4025
refl 21440
law 21442
subst 21441 7188 1 7193 21443
= 21435 7197
refl 21435
law 21446
subst 21445 7230 709 7259 21447
subst 21436 21440 710 21444 21448
subst 21436 710 710 21439 21449
spec 7267 1 7268
subst 21434 21435 710 21450 21451
= 1405 6458
refl 1405
law 21454
subst 21453 547 547 2198 21455
subst 21434 1405 710 21452 21456
mp 1406 21433 21457
intro 21458
= 1403 0
* 232 1260
+ 21461 2185
= 21462 0
+ 1397 547
= 21464 0
+ 1398 0
= 1399 21466
refl 1399
law 21468
subst 21467 547 547 2198 21469
= 21464 6026
= 0 1398
spec 3 1397 2087
refl 1398
law 21474
subst 21472 1398 1397 21473 21475
refl 21464
law 21477
subst 21471 1397 1398 21476 21478
subst 21465 1399 1399 21470 21479
subst 21465 1399 1401 2087 21480
+ 1397 2185
+ 1397 0
= 21482 21483
refl 21482
law 21485
subst 21484 2185 547 2186 21486
= 21462 6181
= 21461 539
refl 21461
law 21490
subst 21489 1260 948 2087 21491
refl 21462
law 21493
subst 21488 21461 1397 21492 21494
subst 21463 21482 21464 21487 21495
subst 21463 21464 1401 21481 21496
* 547 7305
+ 21461 2098
= 21498 21499
spec 6200 757 6201
spec 21500 57 21501
subst 21460 21462 1401 21497 21502
subst 15776 1263 1263 15517 15778
subst 21460 1403 1401 21503 21504
mp 1404 21459 21505
intro 21506
= 1399 0
* 232 1262
+ 21509 5995
= 21510 0
= 0 1401
subst 21512 1401 1401 16021 16021
+ 1400 5995
= 21514 15914
refl 21514
law 21516
subst 21515 5995 1 6005 21517
= 21510 6009
= 21509 539
refl 21509
law 21521
subst 21520 1262 1263 2087 21522
refl 21510
law 21524
subst 21519 21509 1400 21523 21525
subst 21511 21514 1401 21518 21526
subst 21511 1401 1401 21513 21527
+ 1398 3121
+ 21509 5
= 21529 21530
+ 1397 8
+ 21532 3121
+ 21509 11
= 21533 21534
all 21535
+ 21532 529
+ 948 20
* 232 21538
+ 21539 11
= 21537 21540
all 21541
all 21542
spec 537 948 2087
spec 21543 57 21544
spec 21536 1 21545
spec 21531 1 21546
subst 21508 21510 1401 21528 21547
= 1399 6026
subst 21549 1398 1398 21475 21469
subst 21508 1399 1399 21470 21550
subst 21508 1399 1401 21548 21551
mp 1402 21507 21552
intro 21553
= 1395 0
* 232 1393
+ 21556 9289
= 21557 0
= 601 0
+ 601 1
spec 3 601 2087
= 21560 17754
refl 21560
law 21563
subst 21562 1 1 2135 21564
= 601 2
= 0 601
spec 3 600 2087
refl 601
law 21569
subst 21567 601 600 21568 21570
subst 21566 600 601 21571 21570
subst 21559 21560 21560 21565 21572
subst 21559 21560 601 21561 21573
+ 600 9289
= 21575 20385
refl 21575
law 21577
subst 21576 9289 1 9294 21578
= 21557 9298
= 21556 539
refl 21556
law 21582
subst 21581 1393 595 2087 21583
refl 21557
law 21585
subst 21580 21556 600 21584 21586
subst 21558 21575 601 21579 21587
subst 21558 601 601 21574 21588
* 662 7907
+ 21556 6313
= 21590 21591
spec 7330 1199 7331
spec 21592 1 21593
subst 21555 21557 601 21589 21594
subst 19865 1381 1381 7905 19879
subst 21555 1395 601 21595 21596
mp 1396 21554 21597
intro 21598
= 1393 0
* 232 1391
+ 21601 7280
= 21602 0
+ 813 662
= 21604 0
= 1218 14657
refl 1218
law 21607
subst 21606 662 662 7288 21608
= 21604 7292
refl 21604
law 21611
subst 21610 813 956 16205 21612
subst 21605 1218 1218 21609 21613
subst 21605 1218 595 2087 21614
+ 813 7280
= 21616 16212
refl 21616
law 21618
subst 21617 7280 662 7307 21619
= 21602 7311
= 21601 539
refl 21601
law 21623
subst 21622 1391 808 2087 21624
refl 21602
law 21626
subst 21621 21601 813 21625 21627
subst 21603 21616 21604 21620 21628
subst 21603 21604 595 21615 21629
* 662 6176
+ 21601 6313
= 21631 21632
spec 7330 741 7331
spec 21633 57 21634
subst 21600 21602 595 21630 21635
subst 15434 1199 1199 2716 15436
subst 21600 1393 595 21636 21637
mp 1394 21599 21638
intro 21639
= 1391 0
+ 11991 9289
= 21642 0
= 808 0
+ 808 1
spec 3 808 2087
= 21645 11996
refl 21645
law 21648
subst 21647 1 1 2135 21649
= 808 2
subst 21651 807 808 12006 12005
subst 21644 21645 21645 21650 21652
subst 21644 21645 808 21646 21653
+ 807 9289
= 21655 12013
refl 21655
law 21657
subst 21656 9289 1 9294 21658
= 21642 9298
refl 21642
law 21661
subst 21660 11991 807 12022 21662
subst 21643 21655 808 21659 21663
subst 21643 808 808 21654 21664
spec 12030 1 12031
subst 21641 21642 808 21665 21666
= 1391 6313
refl 1391
law 21669
subst 21668 741 741 2701 21670
subst 21641 1391 808 21667 21671
mp 1392 21640 21672
intro 21673
= 1389 0
* 232 1387
+ 21676 7280
= 21677 0
+ 781 662
= 21679 0
= 1208 19676
refl 1208
law 21682
subst 21681 662 662 7288 21683
= 21679 7292
= 0 1204
spec 3 781 2087
refl 1204
law 21688
subst 21686 1204 781 21687 21689
refl 21679
law 21691
subst 21685 781 1204 21690 21692
subst 21680 1208 1208 21684 21693
subst 21680 1208 804 2087 21694
+ 781 7280
+ 781 0
= 21696 21697
refl 21696
law 21699
subst 21698 7280 662 7307 21700
= 21677 7311
= 21676 539
refl 21676
law 21704
subst 21703 1387 778 2087 21705
refl 21677
law 21707
subst 21702 21676 781 21706 21708
subst 21678 21696 21679 21701 21709
subst 21678 21679 804 21695 21710
* 662 6086
+ 21676 6313
= 21712 21713
spec 7330 561 7331
spec 21714 57 21715
subst 21675 21677 804 21711 21716
= 1389 6313
refl 1389
law 21719
subst 21718 693 693 2686 21720
subst 21675 1389 804 21717 21721
mp 1390 21674 21722
intro 21723
= 1387 0
+ 9323 9289
= 21726 0
subst 18621 777 778 9338 9337
subst 18614 18615 18615 18620 21728
subst 18614 18615 778 18616 21729
+ 777 9289
= 21731 9345
refl 21731
law 21733
subst 21732 9289 1 9294 21734
= 21726 9298
refl 21726
law 21737
subst 21736 9323 777 9354 21738
subst 21727 21731 778 21735 21739
subst 21727 778 778 21730 21740
spec 9362 1 9363
subst 21725 21726 778 21741 21742
= 1387 6313
refl 1387
law 21745
subst 21744 561 561 2213 21746
subst 21725 1387 778 21743 21747
mp 1388 21724 21748
intro 21749
= 1385 0
+ 7454 9289
= 21752 0
subst 8532 720 721 7466 4007
subst 8525 8526 8526 8531 21754
subst 8525 8526 721 8527 21755
+ 720 9289
= 21757 4009
refl 21757
law 21759
subst 21758 9289 1 9294 21760
= 21752 9298
refl 21752
law 21763
subst 21762 7454 720 7481 21764
subst 21753 21757 721 21761 21765
subst 21753 721 721 21756 21766
spec 7489 1 7490
subst 21751 21752 721 21767 21768
= 1385 6313
refl 1385
law 21771
subst 21770 547 547 2198 21772
subst 21751 1385 721 21769 21773
mp 1386 21750 21774
intro 21775
= 1383 0
* 232 1196
+ 21778 2185
= 21779 0
+ 1377 547
= 21781 0
= 1379 8052
refl 1379
law 21784
subst 21783 547 547 2198 21785
= 21781 6026
refl 21781
law 21788
subst 21787 1377 1378 9531 21789
subst 21782 1379 1379 21786 21790
subst 21782 1379 1381 2087 21791
+ 1377 2185
= 21793 7923
refl 21793
law 21795
subst 21794 2185 547 2186 21796
= 21779 6181
= 21778 539
refl 21778
law 21800
subst 21799 1196 1072 2087 21801
refl 21779
law 21803
subst 21798 21778 1377 21802 21804
subst 21780 21793 21781 21797 21805
subst 21780 21781 1381 21792 21806
* 547 6176
+ 21778 2098
= 21808 21809
spec 6200 741 6201
spec 21810 57 21811
subst 21777 21779 1381 21807 21812
subst 2658 1199 1199 2716 2721
subst 21777 1383 1381 21813 21814
mp 1384 21776 21815
intro 21816
= 1379 0
+ 7900 5995
= 21819 0
+ 1380 5995
= 21821 7907
refl 21821
law 21823
subst 21822 5995 1 6005 21824
= 21819 6009
refl 21819
law 21827
subst 21826 7900 1380 7914 21828
subst 21820 21821 1381 21825 21829
subst 21820 1381 1381 7906 21830
+ 1378 3121
+ 7900 5
= 21832 21833
+ 9668 3121
+ 7900 11
= 21835 21836
all 21837
spec 9679 57 9680
spec 21838 1 21839
spec 21834 1 21840
subst 21818 21819 1381 21831 21841
= 1379 6026
subst 21843 1378 1378 9530 21785
subst 21818 1379 1379 21786 21844
subst 21818 1379 1381 21842 21845
mp 1382 21817 21846
intro 21847
= 1375 0
* 232 641
+ 21850 5776
= 21851 0
= 0 662
subst 21853 662 662 7288 7288
+ 656 5776
= 21855 6967
refl 21855
law 21857
subst 21856 5776 57 5783 21858
= 21851 5787
= 21850 539
refl 21850
law 21862
subst 21861 641 642 2087 21863
refl 21851
law 21865
subst 21860 21850 656 21864 21866
subst 21852 21855 662 21859 21867
subst 21852 662 662 21854 21868
+ 561 3121
+ 21850 5
= 21870 21871
+ 16375 3121
+ 21850 11
= 21873 21874
all 21875
spec 16386 57 16387
spec 21876 1 21877
spec 21872 57 21878
subst 21849 21851 662 21869 21879
= 1375 2167
refl 1375
law 21882
subst 21881 642 642 4063 21883
= 1375 4067
subst 21885 561 561 2213 21883
subst 21849 1375 1375 21884 21886
subst 21849 1375 662 21880 21887
mp 1376 21848 21888
intro 21889
= 1373 0
* 232 1369
+ 21892 12158
= 21893 0
+ 1054 565
= 21895 0
= 1371 18915
refl 1371
law 21898
subst 21897 565 565 2228 21899
= 21895 6128
= 0 1164
spec 3 1054 2087
refl 1164
law 21904
subst 21902 1164 1054 21903 21905
refl 21895
law 21907
subst 21901 1054 1164 21906 21908
subst 21896 1371 1371 21900 21909
subst 21896 1371 630 2087 21910
+ 1054 12158
+ 1054 0
= 21912 21913
refl 21912
law 21915
subst 21914 12158 565 12182 21916
= 21893 12186
= 21892 539
refl 21892
law 21920
subst 21919 1369 587 2087 21921
refl 21893
law 21923
subst 21918 21892 1054 21922 21924
subst 21894 21912 21895 21917 21925
subst 21894 21895 630 21911 21926
* 565 11661
+ 21892 8191
= 21928 21929
spec 12205 573 12206
spec 21930 57 21931
subst 21891 21893 630 21927 21932
subst 19756 609 609 2273 19758
subst 21891 1373 630 21933 21934
mp 1374 21890 21935
intro 21936
= 1371 0
* 232 1059
+ 21939 5995
= 21940 0
subst 20751 630 630 20754 20754
+ 620 5995
= 21943 20285
refl 21943
law 21945
subst 21944 5995 1 6005 21946
= 21940 6009
= 21939 539
refl 21939
law 21950
subst 21949 1059 617 2087 21951
refl 21940
law 21953
subst 21948 21939 620 21952 21954
subst 21941 21943 630 21947 21955
subst 21941 630 630 21942 21956
+ 1164 6086
+ 21939 5
= 21958 21959
+ 1054 8
+ 21961 6086
+ 21939 11
= 21962 21963
all 21964
+ 21961 529
+ 587 20
* 232 21967
+ 21968 11
= 21966 21969
all 21970
all 21971
spec 537 587 2087
spec 21972 561 21973
spec 21965 1 21974
spec 21960 1 21975
subst 21938 21940 630 21957 21976
= 1371 6128
subst 21978 1164 1164 21905 21899
subst 21938 1371 1371 21900 21979
subst 21938 1371 630 21977 21980
mp 1372 21937 21981
intro 21982
= 1369 0
* 232 1367
* 565 1
+ 21985 21986
= 21987 0
= 587 0
+ 587 1
spec 3 587 2087
= 21990 14351
refl 21990
law 21993
subst 21992 1 1 2135 21994
= 587 2
subst 21996 586 587 20797 16739
subst 21989 21990 21990 21995 21997
subst 21989 21990 587 21991 21998
+ 586 21986
= 22000 20804
spec 52 565 2087
refl 22000
law 22003
subst 22001 21986 1 22002 22004
+ 0 21986
= 21987 22006
= 21985 539
refl 21985
law 22009
subst 22008 1367 581 2087 22010
refl 21987
law 22012
subst 22007 21985 586 22011 22013
subst 21988 22000 587 22005 22014
subst 21988 587 587 21999 22015
* 565 7053
+ 21985 8191
= 22017 22018
spec 12205 569 12206
spec 22019 1 22020
subst 21984 21987 587 22016 22021
subst 15365 573 573 2258 15367
subst 21984 1369 587 22022 22023
mp 1370 21983 22024
intro 22025
= 1367 0
+ 12157 21986
= 22028 0
+ 580 21986
= 22030 12180
refl 22030
law 22032
subst 22031 21986 1 22002 22033
= 22028 22006
refl 22028
law 22036
subst 22035 12157 580 12191 22037
subst 22029 22030 581 22034 22038
subst 22029 581 581 20843 22039
spec 12199 1 12207
subst 22027 22028 581 22040 22041
= 1367 8191
refl 1367
law 22044
subst 22043 569 569 2243 22045
subst 22027 1367 581 22042 22046
mp 1368 22026 22047
intro 22048
= 1365 0
* 232 1363
+ 22051 21986
= 22052 0
+ 576 21986
= 22054 11661
refl 22054
law 22056
subst 22055 21986 1 22002 22057
= 22052 22006
= 22051 539
refl 22051
law 22061
subst 22060 1363 573 2087 22062
refl 22052
law 22064
subst 22059 22051 576 22063 22065
subst 22053 22054 577 22058 22066
subst 22053 577 577 20877 22067
* 565 6086
+ 22051 8191
= 22069 22070
spec 12205 561 12206
spec 22071 1 22072
subst 22050 22052 577 22068 22073
= 1365 8191
refl 1365
law 22076
subst 22075 565 565 2228 22077
subst 22050 1365 577 22074 22078
mp 1366 22049 22079
intro 22080
= 1363 0
* 232 1361
+ 22083 21986
= 22084 0
+ 572 21986
= 22086 7053
refl 22086
law 22088
subst 22087 21986 1 22002 22089
= 22084 22006
= 22083 539
refl 22083
law 22093
subst 22092 1361 569 2087 22094
refl 22084
law 22096
subst 22091 22083 572 22095 22097
subst 22085 22086 573 22090 22098
subst 22085 573 573 20903 22099
* 565 5870
+ 22083 8191
= 22101 22102
spec 12205 547 12206
spec 22103 1 22104
subst 22082 22084 573 22100 22105
= 1363 8191
refl 1363
law 22108
subst 22107 561 561 2213 22109
subst 22082 1363 573 22106 22110
mp 1364 22081 22111
intro 22112
= 1361 0
* 232 12158
+ 22115 21986
= 22116 0
+ 568 21986
= 22118 6047
refl 22118
law 22120
subst 22119 21986 1 22002 22121
= 22116 22006
= 22115 539
refl 22115
law 22125
subst 22124 12158 565 12182 22126
refl 22116
law 22128
subst 22123 22115 568 22127 22129
subst 22117 22118 569 22122 22130
subst 22117 569 569 20932 22131
* 565 3121
+ 22115 8191
= 22133 22134
spec 12205 57 12206
spec 22135 1 22136
subst 22114 22116 569 22132 22137
= 1361 8191
refl 1361
law 22140
subst 22139 547 547 2198 22141
subst 22114 1361 569 22138 22142
mp 1362 22113 22143
intro 22144
= 1359 0
+ 16319 5995
= 22147 0
= 22147 6009
refl 22147
law 22150
subst 22149 16319 564 16326 22151
subst 22148 16821 565 16825 22152
subst 22148 565 565 16820 22153
+ 547 6967
+ 16319 5
= 22155 22156
spec 16338 1 16339
spec 22157 1 22158
subst 22146 22147 565 22154 22159
= 1359 2178
refl 1359
law 22162
subst 22161 657 657 6794 22163
= 1359 7239
subst 22165 547 547 2198 22163
subst 22146 1359 1359 22164 22166
subst 22146 1359 565 22160 22167
mp 1360 22145 22168
intro 22169
= 1357 0
+ 6076 642
= 22172 0
* 232 5776
+ 22174 545
= 22175 0
+ 546 232
= 22177 0
+ 12881 1
= 22179 0
= 0 561
subst 22181 561 561 2213 2213
= 561 5870
subst 22183 1 1 2135 2213
= 22179 2
refl 22179
law 22186
subst 22185 12881 560 12895 22187
subst 22180 561 561 22184 22188
subst 22180 561 561 22182 22189
spec 543 57 2087
subst 22178 22179 561 22190 22191
+ 546 545
= 22193 3121
refl 22193
law 22195
subst 22194 545 232 3327 22196
= 22175 4030
= 22174 539
refl 22174
law 22200
subst 22199 5776 57 5783 22201
refl 22175
law 22203
subst 22198 22174 546 22202 22204
subst 22176 22193 22177 22197 22205
subst 22176 22177 561 22192 22206
+ 6076 3121
+ 22174 300
= 22208 22209
+ 6106 3121
+ 22174 11
= 22211 22212
all 22213
spec 6117 57 6118
spec 22214 57 22215
spec 22210 57 22216
subst 22173 22175 561 22207 22217
= 22172 6123
refl 22172
law 22220
subst 22219 642 642 4063 22221
= 1357 4067
refl 1357
law 22224
subst 22223 57 6076 6146 22225
subst 22171 22172 22172 22222 22226
subst 22171 22172 561 22218 22227
mp 1358 22170 22228
intro 22229
= 1355 0
* 232 1349
+ 22232 9516
= 22233 0
+ 959 693
= 22235 0
= 1353 18198
refl 1353
law 22238
subst 22237 693 693 2686 22239
= 22235 9525
= 0 960
spec 3 959 2087
refl 960
law 22244
subst 22242 960 959 22243 22245
refl 22235
law 22247
subst 22241 959 960 22246 22248
subst 22236 1353 1353 22240 22249
subst 22236 1353 1055 2087 22250
+ 959 9516
+ 959 0
= 22252 22253
refl 22252
law 22255
subst 22254 9516 693 9539 22256
= 22233 9543
= 22232 539
refl 22232
law 22260
subst 22259 1349 956 2087 22261
refl 22233
law 22263
subst 22258 22232 959 22262 22264
subst 22234 22252 22235 22257 22265
subst 22234 22235 1055 22251 22266
* 693 21697
+ 22232 8033
= 22268 22269
spec 9562 778 9563
spec 22270 57 22271
subst 22231 22233 1055 22267 22272
subst 19674 782 782 19694 19699
subst 22231 1355 1055 22273 22274
mp 1356 22230 22275
intro 22276
= 1353 0
* 232 1351
+ 22279 5776
= 22280 0
= 0 1055
refl 1055
law 22283
subst 22282 1055 1055 22284 22284
+ 1054 5776
= 22286 21913
refl 22286
law 22288
subst 22287 5776 57 5783 22289
= 22280 5787
= 22279 539
refl 22279
law 22293
subst 22292 1351 587 2087 22294
refl 22280
law 22296
subst 22291 22279 1054 22295 22297
subst 22281 22286 1055 22290 22298
subst 22281 1055 1055 22285 22299
+ 960 6086
+ 22279 5
= 22301 22302
+ 959 8
+ 22304 6086
+ 22279 11
= 22305 22306
all 22307
+ 22304 529
+ 956 20
* 232 22310
+ 22311 11
= 22309 22312
all 22313
all 22314
spec 537 956 2087
spec 22315 561 22316
spec 22308 1 22317
spec 22303 57 22318
subst 22278 22280 1055 22300 22319
= 1353 9525
subst 22321 960 960 22245 22239
subst 22278 1353 1353 22240 22322
subst 22278 1353 1055 22320 22323
mp 1354 22277 22324
intro 22325
= 1351 0
* 232 1312
+ 22328 5995
= 22329 0
subst 20795 587 587 16739 16739
+ 586 5995
= 22332 20804
refl 22332
law 22334
subst 22333 5995 1 6005 22335
= 22329 6009
= 22328 539
refl 22328
law 22339
subst 22338 1312 581 2087 22340
refl 22329
law 22342
subst 22337 22328 586 22341 22343
subst 22330 22332 587 22336 22344
subst 22330 587 587 22331 22345
+ 956 5870
+ 22328 5
= 22347 22348
+ 16254 5870
+ 22328 11
= 22350 22351
all 22352
spec 16265 547 16266
spec 22353 1 22354
spec 22349 1 22355
subst 22327 22329 587 22346 22356
= 1351 14657
refl 1351
law 22359
subst 22358 561 561 2213 22360
= 1351 7042
subst 22362 956 956 16204 22360
subst 22327 1351 1351 22361 22363
subst 22327 1351 587 22357 22364
mp 1352 22326 22365
intro 22366
= 1349 0
+ 16191 9576
= 22369 0
= 956 0
+ 956 1
spec 3 956 2087
= 22372 14657
refl 22372
law 22375
subst 22374 1 1 2135 22376
= 956 2
subst 22378 813 956 16205 16204
subst 22371 22372 22372 22377 22379
subst 22371 22372 956 22373 22380
+ 813 9576
= 22382 16212
refl 22382
law 22384
subst 22383 9576 1 9581 22385
= 22369 9585
refl 22369
law 22388
subst 22387 16191 813 16221 22389
subst 22370 22382 956 22386 22390
subst 22370 956 956 22381 22391
spec 16229 1 16230
subst 22368 22369 956 22392 22393
= 1349 8033
refl 1349
law 22396
subst 22395 778 778 9337 22397
subst 22368 1349 956 22394 22398
mp 1350 22367 22399
intro 22400
= 1347 0
+ 12342 9576
= 22403 0
+ 807 9576
= 22405 12013
refl 22405
law 22407
subst 22406 9576 1 9581 22408
= 22403 9585
refl 22403
law 22411
subst 22410 12342 807 12366 22412
subst 22404 22405 808 22409 22413
subst 22404 808 808 21654 22414
spec 12374 1 12375
subst 22402 22403 808 22415 22416
= 1347 8033
refl 1347
law 22419
subst 22418 721 721 4007 22420
subst 22402 1347 808 22417 22421
mp 1348 22401 22422
intro 22423
= 1345 0
* 232 1343
+ 22426 9516
= 22427 0
+ 877 693
= 22429 0
+ 1074 0
= 1082 22431
refl 1082
law 22433
subst 22432 693 693 2686 22434
= 22429 9525
= 0 1074
spec 3 877 2087
refl 1074
law 22439
subst 22437 1074 877 22438 22440
refl 22429
law 22442
subst 22436 877 1074 22441 22443
subst 22430 1082 1082 22435 22444
subst 22430 1082 804 2087 22445
+ 877 9516
+ 877 0
= 22447 22448
refl 22447
law 22450
subst 22449 9516 693 9539 22451
= 22427 9543
= 22426 539
refl 22426
law 22455
subst 22454 1343 874 2087 22456
refl 22427
law 22458
subst 22453 22426 877 22457 22459
subst 22428 22447 22429 22452 22460
subst 22428 22429 804 22446 22461
* 693 6967
+ 22426 8033
= 22463 22464
spec 9562 642 9563
spec 22465 57 22466
subst 22425 22427 804 22462 22467
= 1345 8033
refl 1345
law 22470
subst 22469 662 662 7288 22471
subst 22425 1345 804 22468 22472
mp 1346 22424 22473
intro 22474
= 1343 0
+ 9610 9516
= 22477 0
+ 740 693
= 22479 0
= 1069 2671
refl 1069
law 22482
subst 22481 693 693 2686 22483
= 22479 9525
refl 22479
law 22486
subst 22485 740 741 6948 22487
subst 22480 1069 1069 22484 22488
subst 22480 1069 874 2087 22489
+ 740 9516
= 22491 5781
refl 22491
law 22493
subst 22492 9516 693 9539 22494
= 22477 9543
refl 22477
law 22497
subst 22496 9610 740 9622 22498
subst 22478 22491 22479 22495 22499
subst 22478 22479 874 22490 22500
spec 9630 57 9631
subst 22476 22477 874 22501 22502
= 1343 8033
refl 1343
law 22505
subst 22504 642 642 4063 22506
subst 22476 1343 874 22503 22507
mp 1344 22475 22508
intro 22509
= 1341 0
+ 1204 6076
= 22512 0
* 232 18615
+ 22514 5776
= 22515 0
= 0 782
subst 22517 782 782 19694 19694
+ 781 5776
= 22519 21697
refl 22519
law 22521
subst 22520 5776 57 5783 22522
= 22515 5787
= 22514 539
refl 22514
law 22526
subst 22525 18615 778 18616 22527
refl 22515
law 22529
subst 22524 22514 781 22528 22530
subst 22516 22519 782 22523 22531
subst 22516 782 782 22518 22532
+ 1204 7777
+ 22514 5
= 22534 22535
+ 781 8
+ 22537 7777
+ 22514 11
= 22538 22539
all 22540
+ 22537 529
+ 778 20
* 232 22543
+ 22544 11
= 22542 22545
all 22546
all 22547
spec 537 778 2087
spec 22548 1 22549
spec 22541 1 22550
spec 22536 57 22551
subst 22513 22515 782 22533 22552
subst 19677 57 6076 6146 19679
= 1341 524
subst 22555 1204 1204 21689 19679
subst 22511 1341 22512 22554 22556
subst 22511 22512 782 22553 22557
mp 1342 22510 22558
intro 22559
= 1339 0
* 232 1067
+ 22562 11548
= 22563 0
= 1204 0
+ 1204 1
spec 3 1204 2087
= 22566 19676
refl 22566
law 22569
subst 22568 1 1 2135 22570
= 1204 2
subst 22572 781 1204 21690 21689
subst 22565 22566 22566 22571 22573
subst 22565 22566 1204 22567 22574
+ 781 11548
= 22576 21697
refl 22576
law 22578
subst 22577 11548 1 11567 22579
= 22563 11571
= 22562 539
refl 22562
law 22583
subst 22582 1067 778 2087 22584
refl 22563
law 22586
subst 22581 22562 781 22585 22587
subst 22564 22576 1204 22580 22588
subst 22564 1204 1204 22575 22589
* 547 9345
+ 22562 2098
= 22591 22592
spec 6200 721 6201
spec 22593 1 22594
subst 22561 22563 1204 22590 22595
subst 19683 778 778 9337 19685
subst 22561 1339 1204 22596 22597
mp 1340 22560 22598
intro 22599
= 1337 0
* 232 1335
* 699 1
+ 22602 22603
= 22604 0
+ 620 22603
= 22606 20285
spec 52 699 2087
refl 22606
law 22609
subst 22607 22603 1 22608 22610
+ 0 22603
= 22604 22612
= 22602 539
refl 22602
law 22615
subst 22614 1335 617 2087 22616
refl 22604
law 22618
subst 22613 22602 620 22617 22619
subst 22605 22606 630 22611 22620
subst 22605 630 630 20758 22621
* 699 21050
+ 22602 10545
= 22623 22624
* 699 551
* 699 8
* 232 22627
+ 22628 10545
= 22626 22629
all 22630
spec 557 699 2087
spec 22631 977 22632
spec 22625 1 22633
subst 22601 22604 630 22622 22634
subst 19583 1243 1243 15642 19585
subst 22601 1337 630 22635 22636
mp 1338 22600 22637
intro 22638
= 1335 0
* 232 1333
+ 22641 22603
= 22642 0
+ 616 22603
= 22644 15932
refl 22644
law 22646
subst 22645 22603 1 22608 22647
= 22642 22612
= 22641 539
refl 22641
law 22651
subst 22650 1333 613 2087 22652
refl 22642
law 22654
subst 22649 22641 616 22653 22655
subst 22643 22644 617 22648 22656
subst 22643 617 617 21034 22657
* 699 11721
+ 22641 10545
= 22659 22660
spec 22631 715 22632
spec 22661 1 22662
subst 22640 22642 617 22658 22663
subst 15191 977 977 15201 15206
subst 22640 1335 617 22664 22665
mp 1336 22639 22666
intro 22667
= 1333 0
* 232 1331
* 699 57
+ 22670 22671
= 22672 0
+ 898 699
= 22674 0
= 996 21311
refl 996
law 22677
subst 22676 699 699 5908 22678
= 22674 16431
refl 22674
law 22681
subst 22680 898 990 21321 22682
subst 22675 996 996 22679 22683
subst 22675 996 613 2087 22684
+ 898 22671
= 22686 21328
spec 59 699 2087
refl 22686
law 22689
subst 22687 22671 699 22688 22690
+ 0 22671
= 22672 22692
= 22670 539
refl 22670
law 22695
subst 22694 1331 895 2087 22696
refl 22672
law 22698
subst 22693 22670 898 22697 22699
subst 22673 22686 22674 22691 22700
subst 22673 22674 613 22685 22701
* 699 4025
+ 22670 10545
= 22703 22704
spec 22631 657 22632
spec 22705 57 22706
subst 22669 22672 613 22702 22707
subst 10546 715 715 10554 10559
subst 22669 1333 613 22708 22709
mp 1334 22668 22710
intro 22711
= 1331 0
* 232 1329
+ 22714 22603
= 22715 0
+ 894 22603
= 22717 11835
refl 22717
law 22719
subst 22718 22603 1 22608 22720
= 22715 22612
= 22714 539
refl 22714
law 22724
subst 22723 1329 794 2087 22725
refl 22715
law 22727
subst 22722 22714 894 22726 22728
subst 22716 22717 895 22721 22729
subst 22716 895 895 21369 22730
* 699 6967
+ 22714 10545
= 22732 22733
spec 22631 642 22632
spec 22734 1 22735
subst 22713 22715 895 22731 22736
= 1331 10545
refl 1331
law 22739
subst 22738 657 657 6794 22740
subst 22713 1331 895 22737 22741
mp 1332 22712 22742
intro 22743
= 1329 0
* 232 22671
+ 22746 22671
= 22747 0
+ 751 699
= 22749 0
= 981 5410
refl 981
law 22752
subst 22751 699 699 5908 22753
= 22749 16431
refl 22749
law 22756
subst 22755 751 752 5847 22757
subst 22750 981 981 22754 22758
subst 22750 981 794 2087 22759
+ 751 22671
= 22761 5292
refl 22761
law 22763
subst 22762 22671 699 22688 22764
= 22747 22692
= 22746 539
refl 22746
law 22768
subst 22767 22671 699 22688 22769
refl 22747
law 22771
subst 22766 22746 751 22770 22772
subst 22748 22761 22749 22765 22773
subst 22748 22749 794 22760 22774
* 699 3121
+ 22746 10545
= 22776 22777
spec 22631 57 22632
spec 22778 57 22779
subst 22745 22747 794 22775 22780
= 1329 10545
refl 1329
law 22783
subst 22782 642 642 4063 22784
subst 22745 1329 794 22781 22785
mp 1330 22744 22786
intro 22787
= 1327 0
* 232 979
+ 22790 11548
= 22791 0
= 0 1243
spec 3 1242 2087
subst 22793 1243 1242 22794 15642
subst 15629 1242 1243 22795 15642
subst 15621 15622 15622 15628 22796
subst 15621 15622 1243 15623 22797
+ 1242 11548
= 22799 21050
refl 22799
law 22801
subst 22800 11548 1 11567 22802
= 22791 11571
= 22790 539
refl 22790
law 22806
subst 22805 979 977 2087 22807
refl 22791
law 22809
subst 22804 22790 1242 22808 22810
subst 22792 22799 1243 22803 22811
subst 22792 1243 1243 22798 22812
* 547 11721
+ 22790 2098
= 22814 22815
spec 6200 715 6201
spec 22816 1 22817
subst 22789 22791 1243 22813 22818
subst 15631 977 977 15201 15633
subst 22789 1327 1243 22819 22820
mp 1328 22788 22821
intro 22822
= 1325 0
* 232 1323
+ 22825 5995
= 22826 0
= 22826 6009
= 22825 539
refl 22825
law 22830
subst 22829 1323 651 2087 22831
refl 22826
law 22833
subst 22828 22825 698 22832 22834
subst 22827 16357 699 16361 22835
subst 22827 699 699 7556 22836
+ 547 6086
+ 22825 5
= 22838 22839
+ 6051 6086
+ 22825 11
= 22841 22842
all 22843
spec 6061 561 6062
spec 22844 1 22845
spec 22840 1 22846
subst 22824 22826 699 22837 22847
= 1325 2178
refl 1325
law 22850
subst 22849 565 565 2228 22851
= 1325 6128
subst 22853 547 547 2198 22851
subst 22824 1325 1325 22852 22854
subst 22824 1325 699 22848 22855
mp 1326 22823 22856
intro 22857
= 1323 0
+ 6076 561
= 22860 0
+ 1 547
* 232 22862
+ 22863 3178
= 22864 0
= 22864 6091
= 22863 539
spec 6 547 2087
refl 22863
law 22869
subst 22867 22862 547 22868 22870
refl 22864
law 22872
subst 22866 22863 560 22871 22873
subst 22865 12886 651 12890 22874
subst 22865 651 651 12885 22875
+ 6076 5870
+ 22863 300
= 22877 22878
+ 6106 5870
+ 22863 11
= 22880 22881
all 22882
spec 6117 547 6118
spec 22883 57 22884
spec 22879 1 22885
subst 22861 22864 651 22876 22886
= 22860 6123
refl 22860
law 22889
subst 22888 561 561 2213 22890
= 1323 7042
refl 1323
law 22893
subst 22892 57 6076 6146 22894
subst 22859 22860 22860 22891 22895
subst 22859 22860 651 22887 22896
mp 1324 22858 22897
intro 22898
= 1321 0
* 232 1289
+ 22901 3178
= 22902 0
= 22902 6091
= 22901 539
refl 22901
law 22906
subst 22905 1289 617 2087 22907
refl 22902
law 22909
subst 22904 22901 620 22908 22910
subst 22903 20284 621 20289 22911
subst 22903 621 621 20283 22912
+ 1317 5870
+ 22901 300
= 22914 22915
+ 20403 5870
+ 22901 11
= 22917 22918
all 22919
spec 20414 547 20415
spec 22920 57 22921
spec 22916 1 22922
subst 22900 22902 621 22913 22923
= 1321 19453
refl 1321
law 22926
subst 22925 561 561 2213 22927
= 1321 7042
refl 1317
law 22930
subst 22929 1317 1317 22931 22927
subst 22900 1321 1321 22928 22932
subst 22900 1321 621 22924 22933
mp 1322 22899 22934
intro 22935
= 1319 0
* 232 1310
+ 22938 12696
= 22939 0
+ 826 704
= 22941 0
= 1316 18040
refl 1316
law 22944
subst 22943 704 704 4070 22945
= 22941 7654
= 0 827
spec 3 826 2087
refl 827
law 22950
subst 22948 827 826 22949 22951
refl 22941
law 22953
subst 22947 826 827 22952 22954
subst 22942 1316 1316 22946 22955
subst 22942 1316 1317 2087 22956
+ 826 12696
+ 826 0
= 22958 22959
refl 22958
law 22961
subst 22960 12696 704 12716 22962
= 22939 12720
= 22938 539
refl 22938
law 22966
subst 22965 1310 814 2087 22967
refl 22939
law 22969
subst 22964 22938 826 22968 22970
subst 22940 22958 22941 22963 22971
subst 22940 22941 1317 22957 22972
+ 771 0
* 704 22974
+ 22938 10418
= 22975 22976
spec 12654 768 12655
spec 22977 57 22978
subst 22937 22939 1317 22973 22979
subst 19460 1302 1302 19480 19485
subst 22937 1319 1317 22980 22981
mp 1320 22936 22982
intro 22983
= 1316 0
* 232 1314
+ 22986 5776
= 22987 0
= 0 1317
subst 22989 1317 1317 22931 22931
+ 597 5776
= 22991 20352
refl 22991
law 22993
subst 22992 5776 57 5783 22994
= 22987 5787
= 22986 539
refl 22986
law 22998
subst 22997 1314 590 2087 22999
refl 22987
law 23001
subst 22996 22986 597 23000 23002
subst 22988 22991 1317 22995 23003
subst 22988 1317 1317 22990 23004
+ 827 5914
+ 22986 5
= 23006 23007
+ 826 8
+ 23009 5914
+ 22986 11
= 23010 23011
all 23012
+ 23009 529
+ 814 20
* 232 23015
+ 23016 11
= 23014 23017
all 23018
all 23019
spec 537 814 2087
spec 23020 651 23021
spec 23013 1 23022
spec 23008 57 23023
subst 22985 22987 1317 23005 23024
= 1316 7654
subst 23026 827 827 22951 22945
subst 22985 1316 1316 22946 23027
subst 22985 1316 1317 23025 23028
mp 1318 22984 23029
intro 23030
= 1314 0
+ 22328 545
= 23033 0
+ 586 232
= 23035 0
* 232 583
+ 23037 1
= 23038 0
subst 15888 590 590 15891 15891
= 590 15899
subst 23041 1 1 2135 15891
= 23038 2
= 23037 539
refl 23037
law 23045
subst 23044 583 584 2087 23046
refl 23038
law 23048
subst 23043 23037 589 23047 23049
subst 23039 590 590 23042 23050
subst 23039 590 590 23040 23051
spec 543 581 2087
subst 23036 23038 590 23052 23053
+ 586 545
= 23055 20804
refl 23055
law 23057
subst 23056 545 232 3327 23058
= 23033 4030
refl 23033
law 23061
subst 23060 22328 586 22341 23062
subst 23034 23055 23035 23059 23063
subst 23034 23035 590 23054 23064
+ 814 5870
+ 22328 300
= 23066 23067
spec 22353 57 22354
spec 23068 57 23069
subst 23032 23033 590 23065 23070
= 1314 15087
refl 1314
law 23073
subst 23072 651 651 5837 23074
= 1314 5841
subst 23076 814 814 16434 23074
subst 23032 1314 1314 23075 23077
subst 23032 1314 590 23071 23078
mp 1315 23031 23079
intro 23080
= 1312 0
* 232 921
+ 23083 5995
= 23084 0
subst 12169 581 581 12172 12172
+ 580 5995
= 23087 12180
refl 23087
law 23089
subst 23088 5995 1 6005 23090
= 23084 6009
= 23083 539
refl 23083
law 23094
subst 23093 921 577 2087 23095
refl 23084
law 23097
subst 23092 23083 580 23096 23098
subst 23085 23087 581 23091 23099
subst 23085 581 581 23086 23100
+ 808 3121
+ 23083 5
= 23102 23103
+ 12062 3121
+ 23083 11
= 23105 23106
all 23107
spec 12073 57 12074
spec 23108 1 23109
spec 23104 1 23110
subst 23082 23084 581 23101 23111
= 1312 11996
refl 1312
law 23114
subst 23113 547 547 2198 23115
= 1312 6026
subst 23117 808 808 12005 23115
subst 23082 1312 1312 23116 23118
subst 23082 1312 581 23112 23119
mp 1313 23081 23120
intro 23121
= 1310 0
* 232 1308
+ 23124 12696
= 23125 0
+ 904 704
= 23127 0
+ 905 0
= 913 23129
refl 913
law 23131
subst 23130 704 704 4070 23132
= 23127 7654
= 0 905
spec 3 904 2087
refl 905
law 23137
subst 23135 905 904 23136 23138
refl 23127
law 23140
subst 23134 904 905 23139 23141
subst 23128 913 913 23133 23142
subst 23128 913 814 2087 23143
+ 904 12696
+ 904 0
= 23145 23146
refl 23145
law 23148
subst 23147 12696 704 12716 23149
= 23125 12720
= 23124 539
refl 23124
law 23153
subst 23152 1308 899 2087 23154
refl 23125
law 23156
subst 23151 23124 904 23155 23157
subst 23126 23145 23127 23150 23158
subst 23126 23127 814 23144 23159
* 704 5276
+ 23124 10418
= 23161 23162
spec 12654 704 12655
spec 23163 57 23164
subst 23123 23125 814 23160 23165
subst 15095 768 768 8760 15097
subst 23123 1310 814 23166 23167
mp 1311 23122 23168
intro 23169
= 1308 0
* 232 1306
+ 23172 12696
= 23173 0
+ 883 704
= 23175 0
+ 884 0
= 897 23177
refl 897
law 23179
subst 23178 704 704 4070 23180
= 23175 7654
= 0 884
spec 3 883 2087
refl 884
law 23185
subst 23183 884 883 23184 23186
refl 23175
law 23188
subst 23182 883 884 23187 23189
subst 23176 897 897 23181 23190
subst 23176 897 899 2087 23191
+ 883 12696
+ 883 0
= 23193 23194
refl 23193
law 23196
subst 23195 12696 704 12716 23197
= 23173 12720
= 23172 539
refl 23172
law 23201
subst 23200 1306 878 2087 23202
refl 23173
law 23204
subst 23199 23172 883 23203 23205
subst 23174 23193 23175 23198 23206
subst 23174 23175 899 23192 23207
* 704 5914
+ 23172 10418
= 23209 23210
spec 12654 651 12655
spec 23211 57 23212
subst 23171 23173 899 23208 23213
= 1308 10418
refl 1308
law 23216
subst 23215 704 704 4070 23217
subst 23171 1308 899 23214 23218
mp 1309 23170 23219
intro 23220
= 1306 0
* 232 1304
+ 23223 12696
= 23224 0
+ 869 704
= 23226 0
= 876 11212
refl 876
law 23229
subst 23228 704 704 4070 23230
= 23226 7654
refl 23226
law 23233
subst 23232 869 870 11561 23234
subst 23227 876 876 23231 23235
subst 23227 876 878 2087 23236
+ 869 12696
= 23238 11357
refl 23238
law 23240
subst 23239 12696 704 12716 23241
= 23224 12720
= 23223 539
refl 23223
law 23245
subst 23244 1304 763 2087 23246
refl 23224
law 23248
subst 23243 23223 869 23247 23249
subst 23225 23238 23226 23242 23250
subst 23225 23226 878 23237 23251
* 704 5870
+ 23223 10418
= 23253 23254
spec 12654 547 12655
spec 23255 57 23256
subst 23222 23224 878 23252 23257
= 1306 10418
refl 1306
law 23260
subst 23259 651 651 5837 23261
subst 23222 1306 878 23258 23262
mp 1307 23221 23263
intro 23264
= 1304 0
+ 12697 12626
= 23267 0
subst 11003 762 763 12708 5274
subst 10996 10997 10997 11002 23269
subst 10996 10997 763 10998 23270
+ 762 12626
= 23272 5276
refl 23272
law 23274
subst 23273 12626 1 12631 23275
= 23267 12635
refl 23267
law 23278
subst 23277 12697 762 12725 23279
subst 23268 23272 763 23276 23280
subst 23268 763 763 23271 23281
spec 12733 1 12734
subst 23266 23267 763 23282 23283
= 1304 10418
refl 1304
law 23286
subst 23285 547 547 2198 23287
subst 23266 1304 763 23284 23288
mp 1305 23265 23289
intro 23290
= 1301 0
+ 772 6076
= 23293 0
+ 768 1
* 232 23295
+ 23296 5776
= 23297 0
= 0 1302
subst 23299 1302 1302 19480 19480
+ 771 5776
= 23301 22974
refl 23301
law 23303
subst 23302 5776 57 5783 23304
= 23297 5787
= 23296 539
spec 3 768 2087
refl 23296
law 23309
subst 23307 23295 768 23308 23310
refl 23297
law 23312
subst 23306 23296 771 23311 23313
subst 23298 23301 1302 23305 23314
subst 23298 1302 1302 23300 23315
+ 772 7777
+ 23296 5
= 23317 23318
+ 771 8
+ 23320 7777
+ 23296 11
= 23321 23322
all 23323
+ 23320 529
+ 768 20
* 232 23326
+ 23327 11
= 23325 23328
all 23329
all 23330
spec 537 768 2087
spec 23331 1 23332
spec 23324 1 23333
spec 23319 57 23334
subst 23294 23297 1302 23316 23335
subst 19463 57 6076 6146 19465
= 1301 524
refl 772
law 23339
subst 23338 772 772 23340 19465
subst 23292 1301 23293 23337 23341
subst 23292 23293 1302 23336 23342
mp 1303 23291 23343
intro 23344
= 1299 0
+ 11547 2185
= 23347 0
+ 869 547
= 23349 0
= 1297 11212
refl 1297
law 23352
subst 23351 547 547 2198 23353
= 23349 6026
refl 23349
law 23356
subst 23355 869 870 11561 23357
subst 23350 1297 1297 23354 23358
subst 23350 1297 772 2087 23359
+ 869 2185
= 23361 11357
refl 23361
law 23363
subst 23362 2185 547 2186 23364
= 23347 6181
refl 23347
law 23367
subst 23366 11547 869 11576 23368
subst 23348 23361 23349 23365 23369
subst 23348 23349 772 23360 23370
spec 11584 57 11585
subst 23346 23347 772 23371 23372
subst 19469 768 768 8760 19471
subst 23346 1299 772 23373 23374
mp 1300 23345 23375
intro 23376
= 1297 0
* 232 767
+ 23379 5995
= 23380 0
= 0 772
subst 23382 772 772 23340 23340
+ 771 5995
= 23384 22974
refl 23384
law 23386
subst 23385 5995 1 6005 23387
= 23380 6009
= 23379 539
refl 23379
law 23391
subst 23390 767 768 2087 23392
refl 23380
law 23394
subst 23389 23379 771 23393 23395
subst 23381 23384 772 23388 23396
subst 23381 772 772 23383 23397
+ 870 3121
+ 23379 5
= 23399 23400
+ 11520 3121
+ 23379 11
= 23402 23403
all 23404
spec 11531 57 11532
spec 23405 1 23406
spec 23401 1 23407
subst 23378 23380 772 23398 23408
= 1297 6026
subst 23410 870 870 11540 23353
subst 23378 1297 1297 23354 23411
subst 23378 1297 772 23409 23412
mp 1298 23377 23413
intro 23414
= 1295 0
+ 16354 3178
= 23417 0
= 23417 6091
refl 23417
law 23420
subst 23419 16354 698 16366 23421
subst 23418 7701 704 7705 23422
subst 23418 704 704 7700 23423
+ 651 6967
+ 16354 300
= 23425 23426
spec 16379 57 16388
spec 23427 1 23428
subst 23416 23417 704 23424 23429
= 1295 3033
refl 1295
law 23432
subst 23431 657 657 6794 23433
= 1295 7239
subst 23435 651 651 5837 23433
subst 23416 1295 1295 23434 23436
subst 23416 1295 704 23430 23437
mp 1296 23415 23438
intro 23439
= 1293 0
+ 12881 5776
= 23442 0
+ 560 5776
= 23444 5870
refl 23444
law 23446
subst 23445 5776 57 5783 23447
= 23442 5787
refl 23442
law 23450
subst 23449 12881 560 12895 23451
subst 23443 23444 651 23448 23452
subst 23443 651 651 12885 23453
+ 547 3121
+ 12881 5
= 23455 23456
spec 12907 1 12908
spec 23457 57 23458
subst 23441 23442 651 23454 23459
= 1293 2178
refl 1293
law 23462
subst 23461 642 642 4063 23463
= 1293 4067
subst 23465 547 547 2198 23463
subst 23441 1293 1293 23464 23466
subst 23441 1293 651 23460 23467
mp 1294 23440 23468
intro 23469
= 1291 0
+ 22901 5776
= 23472 0
+ 620 5776
= 23474 20285
refl 23474
law 23476
subst 23475 5776 57 5783 23477
= 23472 5787
refl 23472
law 23480
subst 23479 22901 620 22908 23481
subst 23473 23474 621 23478 23482
subst 23473 621 621 20283 23483
+ 598 5870
+ 22901 5
= 23485 23486
spec 22920 1 22921
spec 23487 57 23488
subst 23471 23472 621 23484 23489
= 1291 19353
refl 1291
law 23492
subst 23491 651 651 5837 23493
= 1291 5841
subst 23495 598 598 20344 23493
subst 23471 1291 1291 23494 23496
subst 23471 1291 621 23490 23497
mp 1292 23470 23498
intro 23499
= 1289 0
+ 15926 5995
= 23502 0
subst 17573 617 617 2368 2368
+ 616 5995
= 23505 15932
refl 23505
law 23507
subst 23506 5995 1 6005 23508
= 23502 6009
refl 23502
law 23511
subst 23510 15926 616 15941 23512
subst 23503 23505 617 23509 23513
subst 23503 617 617 23504 23514
spec 15949 1 15964
subst 23501 23502 617 23515 23516
= 1289 15491
refl 1289
law 23519
subst 23518 547 547 2198 23520
= 1289 6026
subst 23522 590 590 15891 23520
subst 23501 1289 1289 23521 23523
subst 23501 1289 617 23517 23524
mp 1290 23500 23525
intro 23526
= 1287 0
* 232 1281
+ 23529 13026
= 23530 0
+ 959 710
= 23532 0
= 1285 18198
refl 1285
law 23535
subst 23534 710 710 6000 23536
= 23532 13037
refl 23532
law 23539
subst 23538 959 960 22246 23540
subst 23533 1285 1285 23537 23541
subst 23533 1285 598 2087 23542
+ 959 13026
= 23544 22253
refl 23544
law 23546
subst 23545 13026 710 13048 23547
= 23530 13052
= 23529 539
refl 23529
law 23551
subst 23550 1281 956 2087 23552
refl 23530
law 23554
subst 23549 23529 959 23553 23555
subst 23531 23544 23532 23548 23556
subst 23531 23532 598 23543 23557
* 710 7305
+ 23529 10262
= 23559 23560
spec 12970 757 12971
spec 23561 57 23562
subst 23528 23530 598 23558 23563
subst 19360 1263 1263 15517 19362
subst 23528 1287 598 23564 23565
mp 1288 23527 23566
intro 23567
= 1285 0
* 232 1283
+ 23570 5995
= 23571 0
subst 20341 598 598 20344 20344
+ 597 5995
= 23574 20352
refl 23574
law 23576
subst 23575 5995 1 6005 23577
= 23571 6009
= 23570 539
refl 23570
law 23581
subst 23580 1283 590 2087 23582
refl 23571
law 23584
subst 23579 23570 597 23583 23585
subst 23572 23574 598 23578 23586
subst 23572 598 598 23573 23587
+ 960 4025
+ 23570 5
= 23589 23590
+ 22304 4025
+ 23570 11
= 23592 23593
all 23594
spec 22315 657 22316
spec 23595 1 23596
spec 23591 1 23597
subst 23569 23571 598 23588 23598
= 1285 13037
subst 23600 960 960 22245 23536
subst 23569 1285 1285 23537 23601
subst 23569 1285 598 23599 23602
mp 1286 23568 23603
intro 23604
= 1283 0
* 232 923
+ 23607 5995
= 23608 0
+ 589 5995
= 23610 15899
refl 23610
law 23612
subst 23611 5995 1 6005 23613
= 23608 6009
= 23607 539
refl 23607
law 23617
subst 23616 923 584 2087 23618
refl 23608
law 23620
subst 23615 23607 589 23619 23621
subst 23609 23610 590 23614 23622
subst 23609 590 590 23040 23623
+ 956 6967
+ 23607 5
= 23625 23626
+ 16254 6967
+ 23607 11
= 23628 23629
all 23630
spec 16265 642 16266
spec 23631 1 23632
spec 23627 1 23633
subst 23606 23608 590 23624 23634
= 1283 7239
subst 23636 956 956 16204 21272
subst 23606 1283 1283 21273 23637
subst 23606 1283 590 23635 23638
mp 1284 23605 23639
intro 23640
= 1281 0
* 232 1275
+ 23643 13026
= 23644 0
+ 998 710
= 23646 0
+ 999 0
= 1279 23648
refl 1279
law 23650
subst 23649 710 710 6000 23651
= 23646 13037
= 0 999
spec 3 998 2087
refl 999
law 23656
subst 23654 999 998 23655 23657
refl 23646
law 23659
subst 23653 998 999 23658 23660
subst 23647 1279 1279 23652 23661
subst 23647 1279 956 2087 23662
+ 998 13026
+ 998 0
= 23664 23665
refl 23664
law 23667
subst 23666 13026 710 13048 23668
= 23644 13052
= 23643 539
refl 23643
law 23672
subst 23671 1275 990 2087 23673
refl 23644
law 23675
subst 23670 23643 998 23674 23676
subst 23645 23664 23646 23669 23677
subst 23645 23646 956 23663 23678
* 710 5292
+ 23643 10262
= 23680 23681
spec 12970 699 12971
spec 23682 57 23683
subst 23642 23644 956 23679 23684
subst 14956 757 757 7447 14967
subst 23642 1281 956 23685 23686
mp 1282 23641 23687
intro 23688
= 1279 0
* 232 1277
+ 23691 5995
= 23692 0
subst 16201 956 956 16204 16204
+ 813 5995
= 23695 16212
refl 23695
law 23697
subst 23696 5995 1 6005 23698
= 23692 6009
= 23691 539
refl 23691
law 23702
subst 23701 1277 808 2087 23703
refl 23692
law 23705
subst 23700 23691 813 23704 23706
subst 23693 23695 956 23699 23707
subst 23693 956 956 23694 23708
+ 999 4025
+ 23691 5
= 23710 23711
+ 998 8
+ 23713 4025
+ 23691 11
= 23714 23715
all 23716
+ 23713 529
+ 990 20
* 232 23719
+ 23720 11
= 23718 23721
all 23722
all 23723
spec 537 990 2087
spec 23724 657 23725
spec 23717 1 23726
spec 23712 1 23727
subst 23690 23692 956 23709 23728
= 1279 13037
subst 23730 999 999 23657 23651
subst 23690 1279 1279 23652 23731
subst 23690 1279 956 23729 23732
mp 1280 23689 23733
intro 23734
= 1277 0
* 232 1180
+ 23737 5995
= 23738 0
subst 12002 808 808 12005 12005
+ 807 5995
= 23741 12013
refl 23741
law 23743
subst 23742 5995 1 6005 23744
= 23738 6009
= 23737 539
refl 23737
law 23748
subst 23747 1180 804 2087 23749
refl 23738
law 23751
subst 23746 23737 807 23750 23752
subst 23739 23741 808 23745 23753
subst 23739 808 808 23740 23754
+ 990 6967
+ 23737 5
= 23756 23757
+ 898 8
+ 23759 6967
+ 23737 11
= 23760 23761
all 23762
+ 23759 529
+ 895 20
* 232 23765
+ 23766 11
= 23764 23767
all 23768
all 23769
spec 537 895 2087
spec 23770 642 23771
spec 23763 1 23772
spec 23758 1 23773
subst 23736 23738 808 23755 23774
= 1277 7239
subst 23776 990 990 21320 21314
subst 23736 1277 1277 21315 23777
subst 23736 1277 808 23775 23778
mp 1278 23735 23779
intro 23780
= 1275 0
* 232 1273
+ 23783 12924
= 23784 0
= 990 0
+ 990 1
spec 3 990 2087
= 23787 21311
refl 23787
law 23790
subst 23789 1 1 2135 23791
= 990 2
subst 23793 898 990 21321 21320
subst 23786 23787 23787 23792 23794
subst 23786 23787 990 23788 23795
+ 898 12924
= 23797 21328
refl 23797
law 23799
subst 23798 12924 1 12947 23800
= 23784 12951
= 23783 539
refl 23783
law 23804
subst 23803 1273 895 2087 23805
refl 23784
law 23807
subst 23802 23783 898 23806 23808
subst 23785 23797 990 23801 23809
subst 23785 990 990 23796 23810
* 710 5914
+ 23783 10262
= 23812 23813
spec 12970 651 12971
spec 23814 1 23815
subst 23782 23784 990 23811 23816
= 1275 10262
refl 1275
law 23819
subst 23818 699 699 5908 23820
subst 23782 1275 990 23817 23821
mp 1276 23781 23822
intro 23823
= 1273 0
* 232 1265
+ 23826 13026
= 23827 0
+ 1269 710
= 23829 0
+ 1270 0
= 1271 23831
refl 1271
law 23833
subst 23832 710 710 6000 23834
= 23829 13037
= 0 1270
spec 3 1269 2087
refl 1270
law 23839
subst 23837 1270 1269 23838 23840
refl 23829
law 23842
subst 23836 1269 1270 23841 23843
subst 23830 1271 1271 23835 23844
subst 23830 1271 895 2087 23845
+ 1269 13026
= 23847 7351
refl 23847
law 23849
subst 23848 13026 710 13048 23850
= 23827 13052
= 23826 539
refl 23826
law 23854
subst 23853 1265 939 2087 23855
refl 23827
law 23857
subst 23852 23826 1269 23856 23858
subst 23828 23847 23829 23851 23859
subst 23828 23829 895 23846 23860
* 710 5870
+ 23826 10262
= 23862 23863
spec 12970 547 12971
spec 23864 57 23865
subst 23825 23827 895 23861 23866
= 1273 10262
refl 1273
law 23869
subst 23868 651 651 5837 23870
subst 23825 1273 895 23867 23871
mp 1274 23824 23872
intro 23873
= 1271 0
* 232 1267
+ 23876 5995
= 23877 0
subst 11824 895 895 11827 11827
+ 894 5995
= 23880 11835
refl 23880
law 23882
subst 23881 5995 1 6005 23883
= 23877 6009
= 23876 539
refl 23876
law 23887
subst 23886 1267 794 2087 23888
refl 23877
law 23890
subst 23885 23876 894 23889 23891
subst 23878 23880 895 23884 23892
subst 23878 895 895 23879 23893
+ 1270 4025
+ 23876 5
= 23895 23896
+ 1269 8
+ 23898 4025
+ 23876 11
= 23899 23900
all 23901
+ 23898 529
+ 939 20
* 232 23904
+ 23905 11
= 23903 23906
all 23907
all 23908
spec 537 939 2087
spec 23909 657 23910
spec 23902 1 23911
spec 23897 1 23912
subst 23875 23877 895 23894 23913
= 1271 13037
subst 23915 1270 1270 23840 23834
subst 23875 1271 1271 23835 23916
subst 23875 1271 895 23914 23917
mp 1272 23874 23918
intro 23919
= 1267 0
* 232 1168
+ 23922 5995
= 23923 0
subst 9078 794 794 9081 9081
+ 793 5995
= 23926 9089
refl 23926
law 23928
subst 23927 5995 1 6005 23929
= 23923 6009
= 23922 539
refl 23922
law 23933
subst 23932 1168 726 2087 23934
refl 23923
law 23936
subst 23931 23922 793 23935 23937
subst 23924 23926 794 23930 23938
subst 23924 794 794 23925 23939
+ 939 6967
+ 23922 5
= 23941 23942
+ 13093 6967
+ 23922 11
= 23944 23945
all 23946
spec 13104 642 13105
spec 23947 1 23948
spec 23943 1 23949
subst 23921 23923 794 23940 23950
= 1267 7239
subst 23952 939 939 7402 21398
subst 23921 1267 1267 21399 23953
subst 23921 1267 794 23951 23954
mp 1268 23920 23955
intro 23956
= 1265 0
+ 13027 12924
= 23959 0
subst 18215 938 939 13040 7402
subst 18208 18209 18209 18214 23961
subst 18208 18209 939 18210 23962
+ 938 12924
= 23964 5953
refl 23964
law 23966
subst 23965 12924 1 12947 23967
= 23959 12951
refl 23959
law 23970
subst 23969 13027 938 13057 23971
subst 23960 23964 939 23968 23972
subst 23960 939 939 23963 23973
spec 13065 1 13066
subst 23958 23959 939 23974 23975
= 1265 10262
refl 1265
law 23978
subst 23977 547 547 2198 23979
subst 23958 1265 939 23976 23980
mp 1266 23957 23981
intro 23982
= 1262 0
+ 948 6076
= 23985 0
+ 757 1
* 232 23987
+ 23988 5776
= 23989 0
= 0 1263
subst 23991 1263 1263 15517 15517
+ 947 5776
= 23993 7305
refl 23993
law 23995
subst 23994 5776 57 5783 23996
= 23989 5787
= 23988 539
spec 3 757 2087
refl 23988
law 24001
subst 23999 23987 757 24000 24002
refl 23989
law 24004
subst 23998 23988 947 24003 24005
subst 23990 23993 1263 23997 24006
subst 23990 1263 1263 23992 24007
+ 948 7777
+ 23988 5
= 24009 24010
+ 7369 7777
+ 23988 11
= 24012 24013
all 24014
spec 7380 1 7381
spec 24015 1 24016
spec 24011 57 24017
subst 23986 23989 1263 24008 24018
subst 15500 57 6076 6146 15502
= 1262 524
subst 24021 948 948 7297 15502
subst 23984 1262 23985 24020 24022
subst 23984 23985 1263 24019 24023
mp 1264 23983 24024
intro 24025
= 1260 0
* 232 1232
+ 24028 2185
= 24029 0
+ 983 547
= 24031 0
= 1258 19220
refl 1258
law 24034
subst 24033 547 547 2198 24035
= 24031 6026
spec 3 983 2087
subst 9695 984 983 24038 9697
refl 24031
law 24040
subst 24037 983 984 24039 24041
subst 24032 1258 1258 24036 24042
subst 24032 1258 948 2087 24043
+ 983 2185
= 24045 9700
refl 24045
law 24047
subst 24046 2185 547 2186 24048
= 24029 6181
= 24028 539
refl 24028
law 24052
subst 24051 1232 752 2087 24053
refl 24029
law 24055
subst 24050 24028 983 24054 24056
subst 24030 24045 24031 24049 24057
subst 24030 24031 948 24044 24058
* 547 5292
+ 24028 2098
= 24060 24061
spec 6200 699 6201
spec 24062 57 24063
subst 24027 24029 948 24059 24064
subst 15506 757 757 7447 15508
subst 24027 1260 948 24065 24066
mp 1261 24026 24067
intro 24068
= 1258 0
* 232 756
+ 24071 5995
= 24072 0
subst 7294 948 948 7297 7297
+ 947 5995
= 24075 7305
refl 24075
law 24077
subst 24076 5995 1 6005 24078
= 24072 6009
= 24071 539
refl 24071
law 24082
subst 24081 756 757 2087 24083
refl 24072
law 24085
subst 24080 24071 947 24084 24086
subst 24073 24075 948 24079 24087
subst 24073 948 948 24074 24088
+ 984 3121
+ 24071 5
= 24090 24091
+ 983 8
+ 24093 3121
+ 24071 11
= 24094 24095
all 24096
+ 24093 529
+ 752 20
* 232 24099
+ 24100 11
= 24098 24101
all 24102
all 24103
spec 537 752 2087
spec 24104 57 24105
spec 24097 1 24106
spec 24092 1 24107
subst 24070 24072 948 24089 24108
= 1258 6026
subst 24110 984 984 9697 24035
subst 24070 1258 1258 24036 24111
subst 24070 1258 948 24109 24112
mp 1259 24069 24113
intro 24114
= 1256 0
* 232 1254
+ 24117 5995
= 24118 0
= 24118 6009
= 24117 539
refl 24117
law 24122
subst 24121 1254 657 2087 24123
refl 24118
law 24125
subst 24120 24117 709 24124 24126
subst 24119 6002 710 6008 24127
subst 24119 710 710 6001 24128
+ 657 6967
+ 24117 5
= 24130 24131
+ 7589 6967
+ 24117 11
= 24133 24134
all 24135
spec 7600 642 7601
spec 24136 1 24137
spec 24132 1 24138
subst 24116 24118 710 24129 24139
= 1256 6770
refl 1256
law 24142
subst 24141 657 657 6794 24143
= 1256 7239
subst 24145 657 657 6794 24143
subst 24116 1256 1256 24144 24146
subst 24116 1256 710 24140 24147
mp 1257 24115 24148
intro 24149
= 1254 0
+ 12881 545
= 24152 0
+ 560 232
= 24154 0
+ 21850 1
= 24156 0
= 657 6967
subst 24158 1 1 2135 6794
= 24156 2
refl 24156
law 24161
subst 24160 21850 656 21864 24162
subst 24157 657 657 24159 24163
subst 24157 657 657 16511 24164
spec 543 547 2087
subst 24155 24156 657 24165 24166
+ 560 545
= 24168 5870
refl 24168
law 24170
subst 24169 545 232 3327 24171
= 24152 4030
refl 24152
law 24174
subst 24173 12881 560 12895 24175
subst 24153 24168 24154 24172 24176
subst 24153 24154 657 24167 24177
spec 12903 57 12909
subst 24151 24152 657 24178 24179
= 1254 3093
refl 1254
law 24182
subst 24181 642 642 4063 24183
= 1254 4067
subst 24185 642 642 4063 24183
subst 24151 1254 1254 24184 24186
subst 24151 1254 657 24180 24187
mp 1255 24150 24188
intro 24189
= 1252 0
* 232 1250
* 715 1
+ 24192 24193
= 24194 0
+ 620 24193
= 24196 20285
spec 52 715 2087
refl 24196
law 24199
subst 24197 24193 1 24198 24200
+ 0 24193
= 24194 24202
= 24192 539
refl 24192
law 24205
subst 24204 1250 617 2087 24206
refl 24194
law 24208
subst 24203 24192 620 24207 24209
subst 24195 24196 630 24201 24210
subst 24195 630 630 20758 24211
* 715 9700
+ 24192 14816
= 24213 24214
* 715 551
* 715 8
* 232 24217
+ 24218 14816
= 24216 24219
all 24220
spec 557 715 2087
spec 24221 752 24222
spec 24215 1 24223
subst 24191 24194 630 24212 24224
subst 19216 984 984 9697 19241
subst 24191 1252 630 24225 24226
mp 1253 24190 24227
intro 24228
= 1250 0
* 232 1248
+ 24231 24193
= 24232 0
+ 616 24193
= 24234 15932
refl 24234
law 24236
subst 24235 24193 1 24198 24237
= 24232 24202
= 24231 539
refl 24231
law 24241
subst 24240 1248 613 2087 24242
refl 24232
law 24244
subst 24239 24231 616 24243 24245
subst 24233 24234 617 24238 24246
subst 24233 617 617 21034 24247
* 715 5292
+ 24231 14816
= 24249 24250
spec 24221 699 24222
spec 24251 1 24252
subst 24230 24232 617 24248 24253
subst 14817 752 752 5846 14845
subst 24230 1250 617 24254 24255
mp 1251 24229 24256
intro 24257
= 1248 0
* 232 1246
+ 24260 24193
= 24261 0
+ 612 24193
= 24263 11706
refl 24263
law 24265
subst 24264 24193 1 24198 24266
= 24261 24202
= 24260 539
refl 24260
law 24270
subst 24269 1246 609 2087 24271
refl 24261
law 24273
subst 24268 24260 612 24272 24274
subst 24262 24263 613 24267 24275
subst 24262 613 613 21066 24276
* 715 5914
+ 24260 14816
= 24278 24279
spec 24221 651 24222
spec 24280 1 24281
subst 24259 24261 613 24277 24282
= 1248 14816
refl 1248
law 24285
subst 24284 699 699 5908 24286
subst 24259 1248 613 24283 24287
mp 1249 24258 24288
intro 24289
= 1246 0
* 232 1236
* 715 57
+ 24292 24293
= 24294 0
+ 1242 715
= 24296 0
= 1244 15624
refl 1244
law 24299
subst 24298 715 715 10554 24300
+ 0 715
= 24296 24302
refl 24296
law 24304
subst 24303 1242 1243 22795 24305
subst 24297 1244 1244 24301 24306
subst 24297 1244 609 2087 24307
+ 1242 24293
= 24309 21050
spec 59 715 2087
refl 24309
law 24312
subst 24310 24293 715 24311 24313
+ 0 24293
= 24294 24315
= 24292 539
refl 24292
law 24318
subst 24317 1236 977 2087 24319
refl 24294
law 24321
subst 24316 24292 1242 24320 24322
subst 24295 24309 24296 24314 24323
subst 24295 24296 609 24308 24324
* 715 5870
+ 24292 14816
= 24326 24327
spec 24221 547 24222
spec 24328 57 24329
subst 24291 24294 609 24325 24330
= 1246 14816
refl 1246
law 24333
subst 24332 651 651 5837 24334
subst 24291 1246 609 24331 24335
mp 1247 24290 24336
intro 24337
= 1244 0
* 232 1240
+ 24340 5776
= 24341 0
= 0 609
subst 24343 609 609 2273 2273
+ 576 5776
= 24345 11661
refl 24345
law 24347
subst 24346 5776 57 5783 24348
= 24341 5787
= 24340 539
refl 24340
law 24352
subst 24351 1240 573 2087 24353
refl 24341
law 24355
subst 24350 24340 576 24354 24356
subst 24342 24345 609 24349 24357
subst 24342 609 609 24344 24358
+ 1243 4025
+ 24340 5
= 24360 24361
+ 1242 8
+ 24363 4025
+ 24340 11
= 24364 24365
all 24366
+ 24363 529
+ 977 20
* 232 24369
+ 24370 11
= 24368 24371
all 24372
all 24373
spec 537 977 2087
spec 24374 657 24375
spec 24367 1 24376
spec 24362 57 24377
subst 24339 24341 609 24359 24378
= 1244 24302
subst 24380 1243 1243 15642 24300
subst 24339 1244 1244 24301 24381
subst 24339 1244 609 24379 24382
mp 1245 24338 24383
intro 24384
= 1240 0
* 232 1238
+ 24387 5995
= 24388 0
subst 7044 573 573 2258 2258
+ 572 5995
= 24391 7053
refl 24391
law 24393
subst 24392 5995 1 6005 24394
= 24388 6009
= 24387 539
refl 24387
law 24398
subst 24397 1238 569 2087 24399
refl 24388
law 24401
subst 24396 24387 572 24400 24402
subst 24389 24391 573 24395 24403
subst 24389 573 573 24390 24404
+ 977 6967
+ 24387 5
= 24406 24407
+ 873 8
+ 24409 6967
+ 24387 11
= 24410 24411
all 24412
+ 24409 529
+ 715 20
* 232 24415
+ 24416 11
= 24414 24417
all 24418
all 24419
spec 537 715 2087
spec 24420 642 24421
spec 24413 1 24422
spec 24408 1 24423
subst 24386 24388 573 24405 24424
= 1240 11067
refl 1240
law 24427
subst 24426 657 657 6794 24428
= 1240 7239
subst 24430 977 977 15201 24428
subst 24386 1240 1240 24429 24431
subst 24386 1240 573 24425 24432
mp 1241 24385 24433
intro 24434
= 1238 0
+ 4002 545
= 24437 0
= 24437 4030
refl 24437
law 24440
subst 24439 4002 720 4016 24441
subst 24438 12804 12788 12808 24442
subst 24438 12788 569 12803 24443
+ 715 3121
+ 4002 300
= 24445 24446
+ 13138 3121
+ 4002 11
= 24448 24449
all 24450
spec 13149 57 13150
spec 24451 57 24452
spec 24447 57 24453
subst 24436 24437 569 24444 24454
+ 715 0
= 1238 24456
refl 1238
law 24458
subst 24457 642 642 4063 24459
= 1238 4067
subst 24461 715 715 10554 24459
subst 24436 1238 1238 24460 24462
subst 24436 1238 569 24455 24463
mp 1239 24435 24464
intro 24465
= 1236 0
* 232 24293
+ 24468 24193
= 24469 0
= 0 977
spec 3 873 2087
subst 24471 977 873 24472 15201
subst 15199 873 977 24473 15201
subst 15192 15193 15193 15198 24474
subst 15192 15193 977 15194 24475
+ 873 24193
= 24477 11721
refl 24477
law 24479
subst 24478 24193 1 24198 24480
= 24469 24202
= 24468 539
refl 24468
law 24484
subst 24483 24293 715 24311 24485
refl 24469
law 24487
subst 24482 24468 873 24486 24488
subst 24470 24477 977 24481 24489
subst 24470 977 977 24476 24490
* 715 3121
+ 24468 14816
= 24492 24493
spec 24221 57 24222
spec 24494 1 24495
subst 24467 24469 977 24491 24496
= 1236 14816
refl 1236
law 24499
subst 24498 547 547 2198 24500
subst 24467 1236 977 24497 24501
mp 1237 24466 24502
intro 24503
= 1234 0
+ 24028 11548
= 24506 0
subst 19225 983 984 24039 9697
subst 19217 19218 19218 19224 24508
subst 19217 19218 984 19219 24509
+ 983 11548
= 24511 9700
refl 24511
law 24513
subst 24512 11548 1 11567 24514
= 24506 11571
refl 24506
law 24517
subst 24516 24028 983 24054 24518
subst 24507 24511 984 24515 24519
subst 24507 984 984 24510 24520
spec 24062 1 24063
subst 24505 24506 984 24521 24522
subst 19227 752 752 5846 19229
subst 24505 1234 984 24523 24524
mp 1235 24504 24525
intro 24526
= 1232 0
* 232 862
+ 24529 11548
= 24530 0
subst 14825 751 752 5847 5846
subst 14818 14819 14819 14824 24532
subst 14818 14819 752 14820 24533
+ 751 11548
= 24535 5292
refl 24535
law 24537
subst 24536 11548 1 11567 24538
= 24530 11571
= 24529 539
refl 24529
law 24542
subst 24541 862 699 2087 24543
refl 24530
law 24545
subst 24540 24529 751 24544 24546
subst 24531 24535 752 24539 24547
subst 24531 752 752 24534 24548
* 547 5914
+ 24529 2098
= 24550 24551
spec 6200 651 6201
spec 24552 1 24553
subst 24528 24530 752 24549 24554
subst 14827 699 699 5908 14832
subst 24528 1232 752 24555 24556
mp 1233 24527 24557
intro 24558
= 1230 0
* 232 1228
+ 24561 5776
= 24562 0
= 24562 5787
= 24561 539
refl 24561
law 24566
subst 24565 1228 657 2087 24567
refl 24562
law 24569
subst 24564 24561 709 24568 24570
subst 24563 16471 715 16475 24571
subst 24563 715 715 16470 24572
+ 547 5914
+ 24561 5
= 24574 24575
+ 6051 5914
+ 24561 11
= 24577 24578
all 24579
spec 6061 651 6062
spec 24580 1 24581
spec 24576 57 24582
subst 24560 24562 715 24573 24583
= 1230 2178
refl 1230
law 24586
subst 24585 704 704 4070 24587
= 1230 7654
subst 24589 547 547 2198 24587
subst 24560 1230 1230 24588 24590
subst 24560 1230 715 24584 24591
mp 1231 24559 24592
intro 24593
= 1228 0
+ 6076 651
= 24596 0
+ 22863 545
= 24598 0
= 24598 4030
refl 24598
law 24601
subst 24600 22863 560 22871 24602
subst 24599 24168 24154 24172 24603
subst 24599 24154 657 24167 24604
spec 22879 57 22885
subst 24597 24598 657 24605 24606
= 24596 6123
refl 24596
law 24609
subst 24608 651 651 5837 24610
= 1228 5841
refl 1228
law 24613
subst 24612 57 6076 6146 24614
subst 24595 24596 24596 24611 24615
subst 24595 24596 657 24607 24616
mp 1229 24594 24617
intro 24618
= 1226 0
+ 20280 5776
= 24621 0
= 24621 5787
refl 24621
law 24624
subst 24623 20280 620 20294 24625
subst 24622 23474 621 23478 24626
subst 24622 621 621 20283 24627
+ 601 3121
+ 20280 5
= 24629 24630
spec 20307 1 20316
spec 24631 57 24632
subst 24620 24621 621 24628 24633
= 1226 17754
refl 1226
law 24636
subst 24635 642 642 4063 24637
= 1226 4067
subst 24639 601 601 21570 24637
subst 24620 1226 1226 24638 24640
subst 24620 1226 621 24634 24641
mp 1227 24619 24642
intro 24643
= 1224 0
+ 595 6076
= 24646 0
+ 584 1
* 232 24648
+ 24649 545
= 24650 0
+ 589 232
= 24652 0
+ 15926 1
= 24654 0
= 617 15932
subst 24656 1 1 2135 2368
= 24654 2
refl 24654
law 24659
subst 24658 15926 616 15941 24660
subst 24655 617 617 24657 24661
subst 24655 617 617 23504 24662
spec 543 584 2087
subst 24653 24654 617 24663 24664
+ 589 545
= 24666 15899
refl 24666
law 24668
subst 24667 545 232 3327 24669
= 24650 4030
= 24649 539
spec 3 584 2087
refl 24649
law 24674
subst 24672 24648 584 24673 24675
refl 24650
law 24677
subst 24671 24649 589 24676 24678
subst 24651 24666 24652 24670 24679
subst 24651 24652 617 24665 24680
+ 595 7777
+ 24649 300
= 24682 24683
+ 15950 7777
+ 24649 11
= 24685 24686
all 24687
spec 15961 1 15962
spec 24688 57 24689
spec 24684 57 24690
subst 24647 24650 617 24681 24691
= 1224 15427
refl 1224
law 24694
subst 24693 57 6076 6146 24695
= 1224 524
subst 24697 595 595 16095 24695
subst 24645 1224 24646 24696 24698
subst 24645 24646 617 24692 24699
mp 1225 24644 24700
intro 24701
= 1222 0
* 232 1216
* 721 57
+ 24704 24705
= 24706 0
+ 959 721
= 24708 0
= 1220 18198
refl 1220
law 24711
subst 24710 721 721 4007 24712
+ 0 721
= 24708 24714
refl 24708
law 24716
subst 24715 959 960 22246 24717
subst 24709 1220 1220 24713 24718
subst 24709 1220 601 2087 24719
+ 959 24705
= 24721 22253
spec 59 721 2087
refl 24721
law 24724
subst 24722 24705 721 24723 24725
+ 0 24705
= 24706 24727
= 24704 539
refl 24704
law 24730
subst 24729 1216 956 2087 24731
refl 24706
law 24733
subst 24728 24704 959 24732 24734
subst 24707 24721 24708 24726 24735
subst 24707 24708 601 24720 24736
* 721 6176
+ 24704 14664
= 24738 24739
* 721 551
* 721 8
* 232 24742
+ 24743 14664
= 24741 24744
all 24745
spec 557 721 2087
spec 24746 741 24747
spec 24740 57 24748
subst 24703 24706 601 24737 24749
subst 19122 1199 1199 2716 19124
subst 24703 1222 601 24750 24751
mp 1223 24702 24752
intro 24753
= 1220 0
* 232 1218
+ 24756 5995
= 24757 0
subst 21567 601 601 21570 21570
+ 600 5995
= 24760 20385
refl 24760
law 24762
subst 24761 5995 1 6005 24763
= 24757 6009
= 24756 539
refl 24756
law 24767
subst 24766 1218 595 2087 24768
refl 24757
law 24770
subst 24765 24756 600 24769 24771
subst 24758 24760 601 24764 24772
subst 24758 601 601 24759 24773
+ 960 4009
+ 24756 5
= 24775 24776
+ 22304 4009
+ 24756 11
= 24778 24779
all 24780
spec 22315 662 22316
spec 24781 1 24782
spec 24777 1 24783
subst 24755 24757 601 24774 24784
= 1220 24714
subst 24786 960 960 22245 24712
subst 24755 1220 1220 24713 24787
subst 24755 1220 601 24785 24788
mp 1221 24754 24789
intro 24790
= 1218 0
+ 23607 5776
= 24793 0
= 0 595
subst 24795 595 595 16095 16095
+ 589 5776
= 24797 15899
refl 24797
law 24799
subst 24798 5776 57 5783 24800
= 24793 5787
refl 24793
law 24803
subst 24802 23607 589 23619 24804
subst 24794 24797 595 24801 24805
subst 24794 595 595 24796 24806
spec 23627 57 23633
subst 24792 24793 595 24807 24808
= 1218 7292
subst 24810 956 956 16204 21608
subst 24792 1218 1218 21609 24811
subst 24792 1218 595 24809 24812
mp 1219 24791 24813
intro 24814
= 1216 0
* 232 1214
* 721 1
+ 24817 24818
= 24819 0
+ 813 24818
= 24821 16212
spec 52 721 2087
refl 24821
law 24824
subst 24822 24818 1 24823 24825
+ 0 24818
= 24819 24827
= 24817 539
refl 24817
law 24830
subst 24829 1214 808 2087 24831
refl 24819
law 24833
subst 24828 24817 813 24832 24834
subst 24820 24821 956 24826 24835
subst 24820 956 956 22381 24836
* 721 5781
+ 24817 14664
= 24838 24839
spec 24746 693 24747
spec 24840 1 24841
subst 24816 24819 956 24837 24842
subst 14665 741 741 2701 14667
subst 24816 1216 956 24843 24844
mp 1217 24815 24845
intro 24846
= 1214 0
* 232 1203
+ 24849 24705
= 24850 0
+ 1210 721
= 24852 0
+ 1211 0
= 1212 24854
refl 1212
law 24856
subst 24855 721 721 4007 24857
= 24852 24714
= 0 1211
spec 3 1210 2087
refl 1211
law 24862
subst 24860 1211 1210 24861 24863
refl 24852
law 24865
subst 24859 1210 1211 24864 24866
subst 24853 1212 1212 24858 24867
subst 24853 1212 808 2087 24868
+ 1210 24705
+ 1210 0
= 24870 24871
refl 24870
law 24873
subst 24872 24705 721 24723 24874
= 24850 24727
= 24849 539
refl 24849
law 24878
subst 24877 1203 1204 2087 24879
refl 24850
law 24881
subst 24876 24849 1210 24880 24882
subst 24851 24870 24852 24875 24883
subst 24851 24852 808 24869 24884
* 721 6086
+ 24849 14664
= 24886 24887
spec 24746 561 24747
spec 24888 57 24889
subst 24848 24850 808 24885 24890
= 1214 14664
refl 1214
law 24893
subst 24892 693 693 2686 24894
subst 24848 1214 808 24891 24895
mp 1215 24847 24896
intro 24897
= 1212 0
* 232 1208
+ 24900 5995
= 24901 0
= 24901 6009
= 24900 539
refl 24900
law 24905
subst 24904 1208 804 2087 24906
refl 24901
law 24908
subst 24903 24900 807 24907 24909
subst 24902 23741 808 23745 24910
subst 24902 808 808 23740 24911
+ 1211 4009
+ 24900 5
= 24913 24914
+ 1210 8
+ 24916 4009
+ 24900 11
= 24917 24918
all 24919
+ 24916 529
+ 1204 20
* 232 24922
+ 24923 11
= 24921 24924
all 24925
all 24926
spec 537 1204 2087
spec 24927 662 24928
spec 24920 1 24929
spec 24915 1 24930
subst 24899 24901 808 24912 24931
= 1212 24714
subst 24933 1211 1211 24863 24857
subst 24899 1212 1212 24858 24934
subst 24899 1212 808 24932 24935
mp 1213 24898 24936
intro 24937
= 1208 0
* 232 1206
+ 24940 5776
= 24941 0
= 0 804
subst 24943 804 804 12150 12150
+ 800 5776
+ 800 0
= 24945 24946
refl 24945
law 24948
subst 24947 5776 57 5783 24949
= 24941 5787
= 24940 539
refl 24940
law 24953
subst 24952 1206 797 2087 24954
refl 24941
law 24956
subst 24951 24940 800 24955 24957
subst 24942 24945 804 24950 24958
subst 24942 804 804 24944 24959
+ 1204 6967
+ 24940 5
= 24961 24962
+ 22537 6967
+ 24940 11
= 24964 24965
all 24966
spec 22548 642 22549
spec 24967 1 24968
spec 24963 57 24969
subst 24939 24941 804 24960 24970
= 1208 7292
subst 24972 1204 1204 21689 21683
subst 24939 1208 1208 21684 24973
subst 24939 1208 804 24971 24974
mp 1209 24938 24975
intro 24976
= 1206 0
* 232 725
+ 24979 5776
= 24980 0
= 0 797
subst 24982 797 797 12482 12482
+ 793 5776
= 24984 9089
refl 24984
law 24986
subst 24985 5776 57 5783 24987
= 24980 5787
= 24979 539
refl 24979
law 24991
subst 24990 725 726 2087 24992
refl 24980
law 24994
subst 24989 24979 793 24993 24995
subst 24981 24984 797 24988 24996
subst 24981 797 797 24983 24997
+ 778 3121
+ 24979 5
= 24999 25000
+ 9390 3121
+ 24979 11
= 25002 25003
all 25004
spec 9401 57 9402
spec 25005 1 25006
spec 25001 57 25007
subst 24978 24980 797 24998 25008
= 1206 9328
refl 1206
law 25011
subst 25010 642 642 4063 25012
= 1206 4067
subst 25014 778 778 9337 25012
subst 24978 1206 1206 25013 25015
subst 24978 1206 797 25009 25016
mp 1207 24977 25017
intro 25018
= 1203 0
* 232 1201
+ 25021 24818
= 25022 0
+ 781 24818
= 25024 21697
refl 25024
law 25026
subst 25025 24818 1 24823 25027
= 25022 24827
= 25021 539
refl 25021
law 25031
subst 25030 1201 778 2087 25032
refl 25022
law 25034
subst 25029 25021 781 25033 25035
subst 25023 25024 1204 25028 25036
subst 25023 1204 1204 22575 25037
* 721 5870
+ 25021 14664
= 25039 25040
spec 24746 547 24747
spec 25041 1 25042
subst 25020 25022 1204 25038 25043
= 1203 14664
refl 1203
law 25046
subst 25045 561 561 2213 25047
subst 25020 1203 1204 25044 25048
mp 1205 25019 25049
intro 25050
= 1201 0
* 232 24705
+ 25053 24818
= 25054 0
+ 777 24818
= 25056 9345
refl 25056
law 25058
subst 25057 24818 1 24823 25059
= 25054 24827
= 25053 539
refl 25053
law 25063
subst 25062 24705 721 24723 25064
refl 25054
law 25066
subst 25061 25053 777 25065 25067
subst 25055 25056 778 25060 25068
subst 25055 778 778 21730 25069
* 721 3121
+ 25053 14664
= 25071 25072
spec 24746 57 24747
spec 25073 1 25074
subst 25052 25054 778 25070 25075
= 1201 14664
refl 1201
law 25078
subst 25077 547 547 2198 25079
subst 25052 1201 778 25076 25080
mp 1202 25051 25081
intro 25082
= 1198 0
+ 1072 6076
= 25085 0
+ 7745 5776
= 25087 0
= 25087 5787
refl 25087
law 25090
subst 25089 7745 1071 7771 25091
subst 25088 7799 1199 7803 25092
subst 25088 1199 1199 7140 25093
+ 1072 7777
+ 7745 5
= 25095 25096
spec 7784 1 7785
spec 25097 57 25098
subst 25086 25087 1199 25094 25099
subst 2661 57 6076 6146 2663
= 1198 524
subst 25102 1072 1072 6168 2663
subst 25084 1198 25085 25101 25103
subst 25084 25085 1199 25100 25104
mp 1200 25083 25105
intro 25106
= 1196 0
+ 6155 11548
= 25109 0
+ 1071 11548
= 25111 6176
refl 25111
law 25113
subst 25112 11548 1 11567 25114
= 25109 11571
refl 25109
law 25117
subst 25116 6155 1071 6186 25118
subst 25110 25111 1072 25115 25119
subst 25110 1072 1072 6907 25120
spec 6194 1 6202
subst 25108 25109 1072 25121 25122
subst 2667 741 741 2701 2706
subst 25108 1196 1072 25123 25124
mp 1197 25107 25125
intro 25126
= 1194 0
* 232 1192
+ 25129 5995
= 25130 0
+ 720 5995
= 25132 4009
refl 25132
law 25134
subst 25133 5995 1 6005 25135
= 25130 6009
= 25129 539
refl 25129
law 25139
subst 25138 1192 662 2087 25140
refl 25130
law 25142
subst 25137 25129 720 25141 25143
subst 25131 25132 721 25136 25144
subst 25131 721 721 4008 25145
+ 561 5914
+ 25129 5
= 25147 25148
+ 16375 5914
+ 25129 11
= 25150 25151
all 25152
spec 16386 651 16387
spec 25153 1 25154
spec 25149 1 25155
subst 25128 25130 721 25146 25156
= 1194 2167
refl 1194
law 25159
subst 25158 699 699 5908 25160
= 1194 16431
subst 25162 561 561 2213 25160
subst 25128 1194 1194 25161 25163
subst 25128 1194 721 25157 25164
mp 1195 25127 25165
intro 25166
= 1192 0
+ 16508 5776
= 25169 0
= 25169 5787
refl 25169
law 25172
subst 25171 16508 656 16521 25173
subst 25170 21855 662 21859 25174
subst 25170 662 662 21854 25175
spec 16529 57 16535
subst 25168 25169 662 25176 25177
= 1192 2178
refl 1192
law 25180
subst 25179 651 651 5837 25181
= 1192 5841
subst 25183 547 547 2198 25181
subst 25168 1192 1192 25182 25184
subst 25168 1192 662 25178 25185
mp 1193 25167 25186
intro 25187
= 1190 0
+ 6076 547
= 25190 0
+ 22174 3178
= 25192 0
= 0 642
subst 25194 642 642 4063 4063
+ 546 3178
= 25196 3121
refl 25196
law 25198
subst 25197 3178 57 3182 25199
= 25192 6091
refl 25192
law 25202
subst 25201 22174 546 22202 25203
subst 25193 25196 642 25200 25204
subst 25193 642 642 25195 25205
spec 22210 1 22216
subst 25191 25192 642 25206 25207
= 25190 6123
refl 25190
law 25210
subst 25209 547 547 2198 25211
= 1190 6026
refl 1190
law 25214
subst 25213 57 6076 6146 25215
subst 25189 25190 25190 25212 25216
subst 25189 25190 642 25208 25217
mp 1191 25188 25218
intro 25219
= 1188 0
* 232 1186
* 726 1
+ 25222 25223
= 25224 0
= 1143 0
+ 1143 1
spec 3 1143 2087
= 25227 18766
refl 25227
law 25230
subst 25229 1 1 2135 25231
= 1143 2
= 0 1143
spec 3 1142 2087
refl 1143
law 25236
subst 25234 1143 1142 25235 25237
subst 25233 1142 1143 25238 25237
subst 25226 25227 25227 25232 25239
subst 25226 25227 1143 25228 25240
+ 1142 25223
+ 1142 0
= 25242 25243
spec 52 726 2087
refl 25242
law 25246
subst 25244 25223 1 25245 25247
+ 0 25223
= 25224 25249
= 25222 539
refl 25222
law 25252
subst 25251 1186 1137 2087 25253
refl 25224
law 25255
subst 25250 25222 1142 25254 25256
subst 25225 25242 1143 25248 25257
subst 25225 1143 1143 25241 25258
* 726 7814
+ 25222 14513
= 25260 25261
* 726 551
* 726 8
* 232 25264
+ 25265 14513
= 25263 25266
all 25267
spec 557 726 2087
spec 25268 735 25269
spec 25262 1 25270
subst 25221 25224 1143 25259 25271
subst 19023 1106 1106 2479 19025
subst 25221 1188 1143 25272 25273
mp 1189 25220 25274
intro 25275
= 1186 0
* 232 1178
* 726 57
+ 25278 25279
= 25280 0
+ 998 726
= 25282 0
= 1184 23648
refl 1184
law 25285
subst 25284 726 726 9203 25286
+ 0 726
= 25282 25288
refl 25282
law 25290
subst 25289 998 999 23658 25291
subst 25283 1184 1184 25287 25292
subst 25283 1184 1137 2087 25293
+ 998 25279
= 25295 23665
spec 59 726 2087
refl 25295
law 25298
subst 25296 25279 726 25297 25299
+ 0 25279
= 25280 25301
= 25278 539
refl 25278
law 25304
subst 25303 1178 990 2087 25305
refl 25280
law 25307
subst 25302 25278 998 25306 25308
subst 25281 25295 25282 25300 25309
subst 25281 25282 1137 25294 25310
* 726 6047
+ 25278 14513
= 25312 25313
spec 25268 565 25269
spec 25314 57 25315
subst 25277 25280 1137 25311 25316
subst 14514 735 735 2464 14516
subst 25277 1186 1137 25317 25318
mp 1187 25276 25319
intro 25320
= 1184 0
* 232 1182
+ 25323 5776
= 25324 0
= 0 1137
subst 25326 1137 1137 16613 16613
+ 1136 5776
+ 1136 0
= 25328 25329
refl 25328
law 25331
subst 25330 5776 57 5783 25332
= 25324 5787
= 25323 539
refl 25323
law 25336
subst 25335 1182 1045 2087 25337
refl 25324
law 25339
subst 25334 25323 1136 25338 25340
subst 25325 25328 1137 25333 25341
subst 25325 1137 1137 25327 25342
+ 999 4009
+ 25323 5
= 25344 25345
+ 23713 4009
+ 25323 11
= 25347 25348
all 25349
spec 23724 662 23725
spec 25350 1 25351
spec 25346 57 25352
subst 25322 25324 1137 25343 25353
= 1184 25288
subst 25355 999 999 23657 25286
subst 25322 1184 1184 25287 25356
subst 25322 1184 1137 25354 25357
mp 1185 25321 25358
intro 25359
= 1182 0
+ 23737 5776
= 25362 0
= 0 1045
subst 25364 1045 1045 16651 16651
+ 807 5776
= 25366 12013
refl 25366
law 25368
subst 25367 5776 57 5783 25369
= 25362 5787
refl 25362
law 25372
subst 25371 23737 807 23750 25373
subst 25363 25366 1045 25370 25374
subst 25363 1045 1045 25365 25375
spec 23758 57 23773
subst 25361 25362 1045 25376 25377
= 1182 21311
refl 1182
law 25380
subst 25379 662 662 7288 25381
= 1182 7292
subst 25383 990 990 21320 25381
subst 25361 1182 1182 25382 25384
subst 25361 1182 1045 25378 25385
mp 1183 25360 25386
intro 25387
= 1180 0
* 232 796
+ 25390 5776
= 25391 0
= 25391 5787
= 25390 539
refl 25390
law 25395
subst 25394 796 797 2087 25396
refl 25391
law 25398
subst 25393 25390 800 25397 25399
subst 25392 24945 804 24950 25400
subst 25392 804 804 24944 25401
+ 895 3121
+ 25390 5
= 25403 25404
+ 11886 3121
+ 25390 11
= 25406 25407
all 25408
spec 11897 57 11898
spec 25409 1 25410
spec 25405 57 25411
subst 25389 25391 804 25402 25412
= 1180 4067
subst 25414 895 895 11827 20512
subst 25389 1180 1180 20513 25415
subst 25389 1180 804 25413 25416
mp 1181 25388 25417
intro 25418
= 1178 0
* 232 1176
+ 25421 25223
= 25422 0
+ 898 25223
= 25424 21328
refl 25424
law 25426
subst 25425 25223 1 25245 25427
= 25422 25249
= 25421 539
refl 25421
law 25431
subst 25430 1176 895 2087 25432
refl 25422
law 25434
subst 25429 25421 898 25433 25435
subst 25423 25424 990 25428 25436
subst 25423 990 990 23796 25437
* 726 6086
+ 25421 14513
= 25439 25440
spec 25268 561 25269
spec 25441 1 25442
subst 25420 25422 990 25438 25443
= 1178 14513
refl 1178
law 25446
subst 25445 565 565 2228 25447
subst 25420 1178 990 25444 25448
mp 1179 25419 25449
intro 25450
= 1176 0
* 232 1174
+ 25453 25223
= 25454 0
+ 894 25223
= 25456 11835
refl 25456
law 25458
subst 25457 25223 1 25245 25459
= 25454 25249
= 25453 539
refl 25453
law 25463
subst 25462 1174 794 2087 25464
refl 25454
law 25466
subst 25461 25453 894 25465 25467
subst 25455 25456 895 25460 25468
subst 25455 895 895 21369 25469
* 726 5870
+ 25453 14513
= 25471 25472
spec 25268 547 25269
spec 25473 1 25474
subst 25452 25454 895 25470 25475
= 1176 14513
refl 1176
law 25478
subst 25477 561 561 2213 25479
subst 25452 1176 895 25476 25480
mp 1177 25451 25481
intro 25482
= 1174 0
* 232 25279
+ 25485 25223
= 25486 0
+ 793 25223
= 25488 9089
refl 25488
law 25490
subst 25489 25223 1 25245 25491
= 25486 25249
= 25485 539
refl 25485
law 25495
subst 25494 25279 726 25297 25496
refl 25486
law 25498
subst 25493 25485 793 25497 25499
subst 25487 25488 794 25492 25500
subst 25487 794 794 20553 25501
* 726 3121
+ 25485 14513
= 25503 25504
spec 25268 57 25269
spec 25505 1 25506
subst 25484 25486 794 25502 25507
= 1174 14513
refl 1174
law 25510
subst 25509 547 547 2198 25511
subst 25484 1174 794 25508 25512
mp 1175 25483 25513
intro 25514
= 1172 0
* 232 567
+ 25517 2185
= 25518 0
+ 572 547
= 25520 0
= 1170 2132
refl 1170
law 25523
subst 25522 547 547 2198 25524
= 25520 6026
refl 25520
law 25527
subst 25526 572 573 7046 25528
subst 25521 1170 1170 25525 25529
subst 25521 1170 1106 2087 25530
+ 572 2185
= 25532 7053
refl 25532
law 25534
subst 25533 2185 547 2186 25535
= 25518 6181
= 25517 539
refl 25517
law 25539
subst 25538 567 569 2087 25540
refl 25518
law 25542
subst 25537 25517 572 25541 25543
subst 25519 25532 25520 25536 25544
subst 25519 25520 1106 25531 25545
* 547 6047
+ 25517 2098
= 25547 25548
spec 6200 565 6201
spec 25549 57 25550
subst 25516 25518 1106 25546 25551
subst 2456 735 735 2464 2469
subst 25516 1172 1106 25552 25553
mp 1173 25515 25554
intro 25555
= 1170 0
+ 9245 5995
= 25558 0
+ 1105 5995
= 25560 7814
refl 25560
law 25562
subst 25561 5995 1 6005 25563
= 25558 6009
refl 25558
law 25566
subst 25565 9245 1105 9257 25567
subst 25559 25560 1106 25564 25568
subst 25559 1106 1106 14041 25569
spec 9500 1 9501
subst 25557 25558 1106 25570 25571
= 1170 6026
subst 25573 573 573 2258 25524
subst 25557 1170 1170 25525 25574
subst 25557 1170 1106 25572 25575
mp 1171 25556 25576
intro 25577
= 1168 0
+ 4002 5776
= 25580 0
+ 720 5776
= 25582 4009
refl 25582
law 25584
subst 25583 5776 57 5783 25585
= 25580 5787
refl 25580
law 25588
subst 25587 4002 720 4016 25589
subst 25581 25582 726 25586 25590
subst 25581 726 726 16662 25591
+ 710 3121
+ 4002 5
= 25593 25594
spec 24451 1 24452
spec 25595 57 25596
subst 25579 25580 726 25592 25597
= 1168 4067
subst 25599 710 710 6000 20582
subst 25579 1168 1168 20583 25600
subst 25579 1168 726 25598 25601
mp 1169 25578 25602
intro 25603
= 1166 0
+ 21939 5776
= 25606 0
= 25606 5787
refl 25606
law 25609
subst 25608 21939 620 21952 25610
subst 25607 23474 621 23478 25611
subst 25607 621 621 20283 25612
spec 21960 57 21975
subst 25605 25606 621 25613 25614
= 1166 18915
refl 1166
law 25617
subst 25616 693 693 2686 25618
= 1166 9525
subst 25620 1164 1164 21905 25618
subst 25605 1166 1166 25619 25621
subst 25605 1166 621 25615 25622
mp 1167 25604 25623
intro 25624
= 1163 0
* 232 1161
* 569 1
+ 25627 25628
= 25629 0
= 1164 0
+ 1164 1
spec 3 1164 2087
= 25632 18915
refl 25632
law 25635
subst 25634 1 1 2135 25636
= 1164 2
subst 25638 1054 1164 21906 21905
subst 25631 25632 25632 25637 25639
subst 25631 25632 1164 25633 25640
+ 1054 25628
= 25642 21913
spec 52 569 2087
refl 25642
law 25645
subst 25643 25628 1 25644 25646
+ 0 25628
= 25629 25648
= 25627 539
refl 25627
law 25651
subst 25650 1161 587 2087 25652
refl 25629
law 25654
subst 25649 25627 1054 25653 25655
subst 25630 25642 1164 25647 25656
subst 25630 1164 1164 25641 25657
* 569 7053
+ 25627 14358
= 25659 25660
* 569 551
* 569 8
* 232 25663
+ 25664 14358
= 25662 25665
all 25666
spec 557 569 2087
spec 25667 569 25668
spec 25661 1 25669
subst 25626 25629 1164 25658 25670
subst 18922 573 573 2258 18924
subst 25626 1163 1164 25671 25672
mp 1165 25625 25673
intro 25674
= 1161 0
* 232 1159
+ 25677 25628
= 25678 0
+ 586 25628
= 25680 20804
refl 25680
law 25682
subst 25681 25628 1 25644 25683
= 25678 25648
= 25677 539
refl 25677
law 25687
subst 25686 1159 581 2087 25688
refl 25678
law 25690
subst 25685 25677 586 25689 25691
subst 25679 25680 587 25684 25692
subst 25679 587 587 21999 25693
* 569 6047
+ 25677 14358
= 25695 25696
spec 25667 565 25668
spec 25697 1 25698
subst 25676 25678 587 25694 25699
subst 14359 569 569 2243 14361
subst 25676 1161 587 25700 25701
mp 1162 25675 25702
intro 25703
= 1159 0
* 232 1157
+ 25706 25628
= 25707 0
+ 580 25628
= 25709 12180
refl 25709
law 25711
subst 25710 25628 1 25644 25712
= 25707 25648
= 25706 539
refl 25706
law 25716
subst 25715 1157 577 2087 25717
refl 25707
law 25719
subst 25714 25706 580 25718 25720
subst 25708 25709 581 25713 25721
subst 25708 581 581 20843 25722
* 569 6086
+ 25706 14358
= 25724 25725
spec 25667 561 25668
spec 25726 1 25727
subst 25705 25707 581 25723 25728
= 1159 14358
refl 1159
law 25731
subst 25730 565 565 2228 25732
subst 25705 1159 581 25729 25733
mp 1160 25704 25734
intro 25735
= 1157 0
* 232 1155
+ 25738 25628
= 25739 0
+ 576 25628
= 25741 11661
refl 25741
law 25743
subst 25742 25628 1 25644 25744
= 25739 25648
= 25738 539
refl 25738
law 25748
subst 25747 1155 573 2087 25749
refl 25739
law 25751
subst 25746 25738 576 25750 25752
subst 25740 25741 577 25745 25753
subst 25740 577 577 20877 25754
* 569 5870
+ 25738 14358
= 25756 25757
spec 25667 547 25668
spec 25758 1 25759
subst 25737 25739 577 25755 25760
= 1157 14358
refl 1157
law 25763
subst 25762 561 561 2213 25764
subst 25737 1157 577 25761 25765
mp 1158 25736 25766
intro 25767
= 1155 0
* 569 57
* 232 25770
+ 25771 25628
= 25772 0
+ 572 25628
= 25774 7053
refl 25774
law 25776
subst 25775 25628 1 25644 25777
= 25772 25648
= 25771 539
spec 59 569 2087
refl 25771
law 25782
subst 25780 25770 569 25781 25783
refl 25772
law 25785
subst 25779 25771 572 25784 25786
subst 25773 25774 573 25778 25787
subst 25773 573 573 20903 25788
* 569 3121
+ 25771 14358
= 25790 25791
spec 25667 57 25668
spec 25792 1 25793
subst 25769 25772 573 25789 25794
= 1155 14358
refl 1155
law 25797
subst 25796 547 547 2198 25798
subst 25769 1155 573 25795 25799
mp 1156 25768 25800
intro 25801
= 1153 0
* 232 1151
+ 25804 5995
= 25805 0
= 25805 6009
= 25804 539
refl 25804
law 25809
subst 25808 1151 565 2087 25810
refl 25805
law 25812
subst 25807 25804 568 25811 25813
subst 25806 16779 569 16783 25814
subst 25806 569 569 12793 25815
+ 699 6967
+ 25804 5
= 25817 25818
+ 4044 6967
+ 25804 11
= 25820 25821
all 25822
spec 4055 642 4056
spec 25823 1 25824
spec 25819 1 25825
subst 25803 25805 569 25816 25826
= 1153 5899
refl 1153
law 25829
subst 25828 657 657 6794 25830
= 1153 7239
subst 25832 699 699 5908 25830
subst 25803 1153 1153 25831 25833
subst 25803 1153 569 25827 25834
mp 1154 25802 25835
intro 25836
= 1151 0
+ 21850 545
= 25839 0
+ 656 232
= 25841 0
+ 7548 1
= 25843 0
= 565 6086
subst 25845 1 1 2135 2228
= 25843 2
refl 25843
law 25848
subst 25847 7548 564 7580 25849
subst 25844 565 565 25846 25850
subst 25844 565 565 16820 25851
spec 543 642 2087
subst 25842 25843 565 25852 25853
+ 656 545
= 25855 6967
refl 25855
law 25857
subst 25856 545 232 3327 25858
= 25839 4030
refl 25839
law 25861
subst 25860 21850 656 21864 25862
subst 25840 25855 25841 25859 25863
subst 25840 25841 565 25854 25864
+ 651 3121
+ 21850 300
= 25866 25867
spec 21876 57 21877
spec 25868 57 25869
subst 25838 25839 565 25865 25870
= 1151 3033
refl 1151
law 25873
subst 25872 642 642 4063 25874
= 1151 4067
subst 25876 651 651 5837 25874
subst 25838 1151 1151 25875 25877
subst 25838 1151 565 25871 25878
mp 1152 25837 25879
intro 25880
= 1149 0
* 232 1147
+ 25883 5776
= 25884 0
= 25884 5787
= 25883 539
refl 25883
law 25888
subst 25887 1147 617 2087 25889
refl 25884
law 25891
subst 25886 25883 620 25890 25892
subst 25885 23474 621 23478 25893
subst 25885 621 621 20283 25894
+ 1143 5914
+ 25883 5
= 25896 25897
+ 1142 8
+ 25899 5914
+ 25883 11
= 25900 25901
all 25902
+ 25899 529
+ 1137 20
* 232 25905
+ 25906 11
= 25904 25907
all 25908
all 25909
spec 537 1137 2087
spec 25910 651 25911
spec 25903 1 25912
spec 25898 57 25913
subst 25882 25884 621 25895 25914
= 1149 18766
refl 1149
law 25917
subst 25916 704 704 4070 25918
= 1149 7654
subst 25920 1143 1143 25237 25918
subst 25882 1149 1149 25919 25921
subst 25882 1149 621 25915 25922
mp 1150 25881 25923
intro 25924
= 1147 0
* 232 1145
+ 25927 545
= 25928 0
= 25928 4030
= 25927 539
refl 25927
law 25932
subst 25931 1145 584 2087 25933
refl 25928
law 25935
subst 25930 25927 589 25934 25936
subst 25929 24666 24652 24670 25937
subst 25929 24652 617 24665 25938
+ 1137 5870
+ 25927 300
= 25940 25941
+ 16590 5870
+ 25927 11
= 25943 25944
all 25945
spec 16601 547 16602
spec 25946 57 25947
spec 25942 57 25948
subst 25926 25928 617 25939 25949
= 1147 14506
refl 1147
law 25952
subst 25951 651 651 5837 25953
= 1147 5841
subst 25955 1137 1137 16613 25953
subst 25926 1147 1147 25954 25956
subst 25926 1147 617 25950 25957
mp 1148 25925 25958
intro 25959
= 1145 0
+ 23083 3178
= 25962 0
= 0 584
subst 25964 584 584 16140 16140
+ 580 3178
= 25966 12180
refl 25966
law 25968
subst 25967 3178 57 3182 25969
= 25962 6091
refl 25962
law 25972
subst 25971 23083 580 23096 25973
subst 25963 25966 584 25970 25974
subst 25963 584 584 25965 25975
+ 1045 3121
+ 23083 300
= 25977 25978
spec 23108 57 23109
spec 25979 1 25980
subst 25961 25962 584 25976 25981
= 1145 16644
refl 1145
law 25984
subst 25983 547 547 2198 25985
= 1145 6026
subst 25987 1045 1045 16651 25985
subst 25961 1145 1145 25986 25988
subst 25961 1145 584 25982 25989
mp 1146 25960 25990
intro 25991
= 1141 0
* 232 1139
+ 25994 17054
= 25995 0
+ 1142 17054
= 25997 25243
refl 25997
law 25999
subst 25998 17054 1 17059 26000
= 25995 17063
= 25994 539
refl 25994
law 26004
subst 26003 1139 1137 2087 26005
refl 25995
law 26007
subst 26002 25994 1142 26006 26008
subst 25996 25997 1143 26001 26009
subst 25996 1143 1143 25241 26010
* 735 9089
+ 25994 14174
= 26012 26013
spec 16899 726 16900
spec 26014 1 26015
subst 25993 25995 1143 26011 26016
subst 18773 794 794 9081 18797
subst 25993 1141 1143 26017 26018
mp 1144 25992 26019
intro 26020
= 1139 0
* 232 1125
+ 26023 16859
= 26024 0
+ 1133 735
= 26026 0
+ 1134 0
= 1135 26028
refl 1135
law 26030
subst 26029 735 735 2464 26031
= 26026 5373
= 0 1134
spec 3 1133 2087
refl 1134
law 26036
subst 26034 1134 1133 26035 26037
refl 26026
law 26039
subst 26033 1133 1134 26038 26040
subst 26027 1135 1135 26032 26041
subst 26027 1135 1137 2087 26042
+ 1133 16859
+ 1133 0
= 26044 26045
refl 26044
law 26047
subst 26046 16859 735 16876 26048
= 26024 16880
= 26023 539
refl 26023
law 26052
subst 26051 1125 1123 2087 26053
refl 26024
law 26055
subst 26050 26023 1133 26054 26056
subst 26025 26044 26026 26049 26057
subst 26025 26026 1137 26043 26058
* 735 4009
+ 26023 14174
= 26060 26061
spec 16899 662 16900
spec 26062 57 26063
subst 26022 26024 1137 26059 26064
= 1139 14174
refl 1139
law 26067
subst 26066 726 726 9203 26068
subst 26022 1139 1137 26065 26069
mp 1140 26021 26070
intro 26071
= 1135 0
* 232 1131
+ 26074 5776
= 26075 0
= 26075 5787
= 26074 539
refl 26074
law 26079
subst 26078 1131 1045 2087 26080
refl 26075
law 26082
subst 26077 26074 1136 26081 26083
subst 26076 25328 1137 25333 26084
subst 26076 1137 1137 25327 26085
+ 1134 6047
+ 26074 5
= 26087 26088
+ 1133 8
+ 26090 6047
+ 26074 11
= 26091 26092
all 26093
+ 26090 529
+ 1123 20
* 232 26096
+ 26097 11
= 26095 26098
all 26099
all 26100
spec 537 1123 2087
spec 26101 565 26102
spec 26094 1 26103
spec 26089 57 26104
subst 26073 26075 1137 26086 26105
= 1135 5373
subst 26107 1134 1134 26037 26031
subst 26073 1135 1135 26032 26108
subst 26073 1135 1137 26106 26109
mp 1138 26072 26110
intro 26111
= 1131 0
* 232 1129
+ 26114 3178
= 26115 0
+ 807 3178
= 26117 12013
refl 26117
law 26119
subst 26118 3178 57 3182 26120
= 26115 6091
= 26114 539
refl 26114
law 26124
subst 26123 1129 804 2087 26125
refl 26115
law 26127
subst 26122 26114 807 26126 26128
subst 26116 26117 1045 26121 26129
subst 26116 1045 1045 25365 26130
+ 1123 6086
+ 26114 300
= 26132 26133
+ 1122 8
+ 26135 6086
+ 26114 11
= 26136 26137
all 26138
+ 26135 529
+ 1117 20
* 232 26141
+ 26142 11
= 26140 26143
all 26144
all 26145
spec 537 1117 2087
spec 26146 561 26147
spec 26139 57 26148
spec 26134 1 26149
subst 26113 26115 1045 26131 26150
+ 1123 0
= 1131 26152
refl 1131
law 26154
subst 26153 565 565 2228 26155
= 1131 6128
refl 1123
law 26158
subst 26157 1123 1123 26159 26155
subst 26113 1131 1131 26156 26160
subst 26113 1131 1045 26151 26161
mp 1132 26112 26162
intro 26163
= 1129 0
* 232 1127
+ 26166 3178
= 26167 0
+ 800 3178
= 26169 24946
refl 26169
law 26171
subst 26170 3178 57 3182 26172
= 26167 6091
= 26166 539
refl 26166
law 26176
subst 26175 1127 797 2087 26177
refl 26167
law 26179
subst 26174 26166 800 26178 26180
subst 26168 26169 804 26173 26181
subst 26168 804 804 24944 26182
+ 1117 5870
+ 26166 300
= 26184 26185
+ 1116 8
+ 26187 5870
+ 26166 11
= 26188 26189
all 26190
+ 26187 529
+ 889 20
* 232 26193
+ 26194 11
= 26192 26195
all 26196
all 26197
spec 537 889 2087
spec 26198 547 26199
spec 26191 57 26200
spec 26186 1 26201
subst 26165 26167 804 26183 26202
+ 1117 0
= 1129 26204
refl 1129
law 26206
subst 26205 561 561 2213 26207
= 1129 7042
refl 1117
law 26210
subst 26209 1117 1117 26211 26207
subst 26165 1129 1129 26208 26212
subst 26165 1129 804 26203 26213
mp 1130 26164 26214
intro 26215
= 1127 0
+ 24979 3178
= 26218 0
+ 793 3178
= 26220 9089
refl 26220
law 26222
subst 26221 3178 57 3182 26223
= 26218 6091
refl 26218
law 26226
subst 26225 24979 793 24993 26227
subst 26219 26220 797 26224 26228
subst 26219 797 797 24983 26229
+ 889 3121
+ 24979 300
= 26231 26232
spec 25005 57 25006
spec 26233 1 26234
subst 26217 26218 797 26230 26235
+ 889 0
= 1127 26237
refl 1127
law 26239
subst 26238 547 547 2198 26240
= 1127 6026
subst 26242 889 889 15303 26240
subst 26217 1127 1127 26241 26243
subst 26217 1127 797 26236 26244
mp 1128 26216 26245
intro 26246
= 1125 0
* 232 1111
+ 26249 16859
= 26250 0
+ 1119 735
= 26252 0
+ 1120 0
= 1121 26254
refl 1121
law 26256
subst 26255 735 735 2464 26257
= 26252 5373
= 0 1120
spec 3 1119 2087
refl 1120
law 26262
subst 26260 1120 1119 26261 26263
refl 26252
law 26265
subst 26259 1119 1120 26264 26266
subst 26253 1121 1121 26258 26267
subst 26253 1121 1123 2087 26268
+ 1119 16859
+ 1119 0
= 26270 26271
refl 26270
law 26273
subst 26272 16859 735 16876 26274
= 26250 16880
= 26249 539
refl 26249
law 26278
subst 26277 1111 1109 2087 26279
refl 26250
law 26281
subst 26276 26249 1119 26280 26282
subst 26251 26270 26252 26275 26283
subst 26251 26252 1123 26269 26284
* 735 6967
+ 26249 14174
= 26286 26287
spec 16899 642 16900
spec 26288 57 26289
subst 26248 26250 1123 26285 26290
= 1125 14174
refl 1125
law 26293
subst 26292 662 662 7288 26294
subst 26248 1125 1123 26291 26295
mp 1126 26247 26296
intro 26297
= 1121 0
* 232 1115
+ 26300 5776
= 26301 0
= 0 1123
subst 26303 1123 1123 26159 26159
+ 1122 5776
+ 1122 0
= 26305 26306
refl 26305
law 26308
subst 26307 5776 57 5783 26309
= 26301 5787
= 26300 539
refl 26300
law 26313
subst 26312 1115 1117 2087 26314
refl 26301
law 26316
subst 26311 26300 1122 26315 26317
subst 26302 26305 1123 26310 26318
subst 26302 1123 1123 26304 26319
+ 1120 6047
+ 26300 5
= 26321 26322
+ 1119 8
+ 26324 6047
+ 26300 11
= 26325 26326
all 26327
+ 26324 529
+ 1109 20
* 232 26330
+ 26331 11
= 26329 26332
all 26333
all 26334
spec 537 1109 2087
spec 26335 565 26336
spec 26328 1 26337
spec 26323 57 26338
subst 26299 26301 1123 26320 26339
= 1121 5373
subst 26341 1120 1120 26263 26257
subst 26299 1121 1121 26258 26342
subst 26299 1121 1123 26340 26343
mp 1124 26298 26344
intro 26345
= 1115 0
* 232 1113
+ 26348 3178
= 26349 0
= 0 1117
subst 26351 1117 1117 26211 26211
+ 1116 3178
+ 1116 0
= 26353 26354
refl 26353
law 26356
subst 26355 3178 57 3182 26357
= 26349 6091
= 26348 539
refl 26348
law 26361
subst 26360 1113 889 2087 26362
refl 26349
law 26364
subst 26359 26348 1116 26363 26365
subst 26350 26353 1117 26358 26366
subst 26350 1117 1117 26352 26367
+ 1109 6086
+ 26348 300
= 26369 26370
+ 1108 8
+ 26372 6086
+ 26348 11
= 26373 26374
all 26375
+ 26372 529
+ 1103 20
* 232 26378
+ 26379 11
= 26377 26380
all 26381
all 26382
spec 537 1103 2087
spec 26383 561 26384
spec 26376 57 26385
spec 26371 1 26386
subst 26347 26349 1117 26368 26387
+ 1109 0
= 1115 26389
refl 1115
law 26391
subst 26390 565 565 2228 26392
= 1115 6128
refl 1109
law 26395
subst 26394 1109 1109 26396 26392
subst 26347 1115 1115 26393 26397
subst 26347 1115 1117 26388 26398
mp 1118 26346 26399
intro 26400
= 1113 0
* 232 1063
+ 26403 3178
= 26404 0
+ 777 3178
= 26406 9345
refl 26406
law 26408
subst 26407 3178 57 3182 26409
= 26404 6091
= 26403 539
refl 26403
law 26413
subst 26412 1063 721 2087 26414
refl 26404
law 26416
subst 26411 26403 777 26415 26417
subst 26405 26406 889 26410 26418
subst 26405 889 889 16284 26419
+ 1103 5870
+ 26403 300
= 26421 26422
+ 13093 5870
+ 26403 11
= 26424 26425
all 26426
spec 13104 547 13105
spec 26427 57 26428
spec 26423 1 26429
subst 26402 26404 889 26420 26430
+ 1103 0
= 1113 26432
refl 1113
law 26434
subst 26433 561 561 2213 26435
= 1113 7042
subst 26437 1103 1103 5950 26435
subst 26402 1113 1113 26436 26438
subst 26402 1113 889 26431 26439
mp 1114 26401 26440
intro 26441
= 1111 0
+ 17120 16859
= 26444 0
+ 1105 735
= 26446 0
= 1107 2449
refl 1107
law 26449
subst 26448 735 735 2464 26450
= 26446 5373
refl 26446
law 26453
subst 26452 1105 1106 17124 26454
subst 26447 1107 1107 26451 26455
subst 26447 1107 1109 2087 26456
+ 1105 16859
= 26458 7814
refl 26458
law 26460
subst 26459 16859 735 16876 26461
= 26444 16880
refl 26444
law 26464
subst 26463 17120 1105 17137 26465
subst 26445 26458 26446 26462 26466
subst 26445 26446 1109 26457 26467
spec 17145 57 17146
subst 26443 26444 1109 26468 26469
= 1111 14174
refl 1111
law 26472
subst 26471 642 642 4063 26473
subst 26443 1111 1109 26470 26474
mp 1112 26442 26475
intro 26476
= 1107 0
* 232 1102
+ 26479 5776
= 26480 0
= 0 1109
subst 26482 1109 1109 26396 26396
+ 1108 5776
+ 1108 0
= 26484 26485
refl 26484
law 26487
subst 26486 5776 57 5783 26488
= 26480 5787
= 26479 539
refl 26479
law 26492
subst 26491 1102 1103 2087 26493
refl 26480
law 26495
subst 26490 26479 1108 26494 26496
subst 26481 26484 1109 26489 26497
subst 26481 1109 1109 26483 26498
+ 1106 6047
+ 26479 5
= 26500 26501
+ 7159 6047
+ 26479 11
= 26503 26504
all 26505
spec 7170 565 7171
spec 26506 1 26507
spec 26502 57 26508
subst 26478 26480 1109 26499 26509
= 1107 5373
subst 26511 1106 1106 2479 26450
subst 26478 1107 1107 26451 26512
subst 26478 1107 1109 26510 26513
mp 1110 26477 26514
intro 26515
= 1102 0
* 232 1100
+ 26518 3178
= 26519 0
+ 938 3178
= 26521 5953
refl 26521
law 26523
subst 26522 3178 57 3182 26524
= 26519 6091
= 26518 539
refl 26518
law 26528
subst 26527 1100 710 2087 26529
refl 26519
law 26531
subst 26526 26518 938 26530 26532
subst 26520 26521 1103 26525 26533
subst 26520 1103 1103 5951 26534
+ 735 6086
+ 26518 300
= 26536 26537
+ 5801 6086
+ 26518 11
= 26539 26540
all 26541
spec 5812 561 5813
spec 26542 57 26543
spec 26538 1 26544
subst 26517 26519 1103 26535 26545
+ 735 0
= 1102 26547
refl 1102
law 26549
subst 26548 565 565 2228 26550
= 1102 6128
subst 26552 735 735 2464 26550
subst 26517 1102 1102 26551 26553
subst 26517 1102 1103 26546 26554
mp 1104 26516 26555
intro 26556
= 1100 0
* 232 931
+ 26559 5995
= 26560 0
= 26560 6009
= 26559 539
refl 26559
law 26564
subst 26563 931 657 2087 26565
refl 26560
law 26567
subst 26562 26559 709 26566 26568
subst 26561 6002 710 6008 26569
subst 26561 710 710 6001 26570
+ 565 5870
+ 26559 5
= 26572 26573
+ 7715 5870
+ 26559 11
= 26575 26576
all 26577
spec 7726 547 7727
spec 26578 1 26579
spec 26574 1 26580
subst 26558 26560 710 26571 26581
= 1100 2156
refl 1100
law 26584
subst 26583 561 561 2213 26585
= 1100 7042
subst 26587 565 565 2228 26585
subst 26558 1100 1100 26586 26588
subst 26558 1100 710 26582 26589
mp 1101 26557 26590
intro 26591
= 1098 0
* 232 1065
+ 26594 2185
= 26595 0
+ 777 547
= 26597 0
= 792 9328
refl 792
law 26600
subst 26599 547 547 2198 26601
= 26597 6026
refl 26597
law 26604
subst 26603 777 778 9338 26605
subst 26598 792 792 26602 26606
subst 26598 792 794 2087 26607
+ 777 2185
= 26609 9345
refl 26609
law 26611
subst 26610 2185 547 2186 26612
= 26595 6181
= 26594 539
refl 26594
law 26616
subst 26615 1065 721 2087 26617
refl 26595
law 26619
subst 26614 26594 777 26618 26620
subst 26596 26609 26597 26613 26621
subst 26596 26597 794 26608 26622
* 547 4009
+ 26594 2098
= 26624 26625
spec 6200 662 6201
spec 26626 57 26627
subst 26593 26595 794 26623 26628
subst 18783 726 726 9203 18785
subst 26593 1098 794 26629 26630
mp 1099 26592 26631
intro 26632
= 1096 0
* 232 1094
+ 26635 5776
= 26636 0
= 26636 5787
= 26635 539
refl 26635
law 26640
subst 26639 1094 565 2087 26641
refl 26636
law 26643
subst 26638 26635 568 26642 26644
subst 26637 9416 735 9420 26645
subst 26637 735 735 9169 26646
+ 710 5870
+ 26635 5
= 26648 26649
+ 13138 5870
+ 26635 11
= 26651 26652
all 26653
spec 13149 547 13150
spec 26654 1 26655
spec 26650 57 26656
subst 26634 26636 735 26647 26657
= 1096 6759
refl 1096
law 26660
subst 26659 651 651 5837 26661
= 1096 5841
subst 26663 710 710 6000 26661
subst 26634 1096 1096 26662 26664
subst 26634 1096 735 26658 26665
mp 1097 26633 26666
intro 26667
= 1094 0
+ 7548 5995
= 26670 0
= 26670 6009
refl 26670
law 26673
subst 26672 7548 564 7580 26674
subst 26671 16821 565 16825 26675
subst 26671 565 565 16820 26676
spec 13177 1 13178
subst 26669 26670 565 26677 26678
= 1094 6770
refl 1094
law 26681
subst 26680 547 547 2198 26682
= 1094 6026
subst 26684 657 657 6794 26682
subst 26669 1094 1094 26683 26685
subst 26669 1094 565 26679 26686
mp 1095 26668 26687
intro 26688
= 1092 0
* 232 1090
* 741 1
+ 26691 26692
= 26693 0
= 960 0
+ 960 1
spec 3 960 2087
= 26696 18198
refl 26696
law 26699
subst 26698 1 1 2135 26700
= 960 2
subst 26702 959 960 22246 22245
subst 26695 26696 26696 26701 26703
subst 26695 26696 960 26697 26704
+ 959 26692
= 26706 22253
spec 52 741 2087
refl 26706
law 26709
subst 26707 26692 1 26708 26710
+ 0 26692
= 26693 26712
= 26691 539
refl 26691
law 26715
subst 26714 1090 956 2087 26716
refl 26693
law 26718
subst 26713 26691 959 26717 26719
subst 26694 26706 960 26711 26720
subst 26694 960 960 26705 26721
* 741 9345
+ 26691 18612
= 26723 26724
* 741 551
* 741 8
* 232 26727
+ 26728 18612
= 26726 26729
all 26730
spec 557 741 2087
spec 26731 721 26732
spec 26725 1 26733
subst 26690 26693 960 26722 26734
subst 18613 778 778 9337 18626
subst 26690 1092 960 26735 26736
mp 1093 26689 26737
intro 26738
= 1090 0
* 232 1088
+ 26741 26692
= 26742 0
+ 813 26692
= 26744 16212
refl 26744
law 26746
subst 26745 26692 1 26708 26747
= 26742 26712
= 26741 539
refl 26741
law 26751
subst 26750 1088 808 2087 26752
refl 26742
law 26754
subst 26749 26741 813 26753 26755
subst 26743 26744 956 26748 26756
subst 26743 956 956 22381 26757
* 741 4009
+ 26741 18612
= 26759 26760
spec 26731 662 26732
spec 26761 1 26762
subst 26740 26742 956 26758 26763
= 1090 18612
refl 1090
law 26766
subst 26765 721 721 4007 26767
subst 26740 1090 956 26764 26768
mp 1091 26739 26769
intro 26770
= 1088 0
* 232 1076
* 741 57
+ 26773 26774
= 26775 0
+ 1084 741
= 26777 0
+ 1085 0
= 1086 26779
refl 1086
law 26781
subst 26780 741 741 2701 26782
= 26777 18293
= 0 1085
spec 3 1084 2087
refl 1085
law 26787
subst 26785 1085 1084 26786 26788
refl 26777
law 26790
subst 26784 1084 1085 26789 26791
subst 26778 1086 1086 26783 26792
subst 26778 1086 808 2087 26793
+ 1084 26774
+ 1084 0
= 26795 26796
spec 59 741 2087
refl 26795
law 26799
subst 26797 26774 741 26798 26800
+ 0 26774
= 26775 26802
= 26773 539
refl 26773
law 26805
subst 26804 1076 1074 2087 26806
refl 26775
law 26808
subst 26803 26773 1084 26807 26809
subst 26776 26795 26777 26801 26810
subst 26776 26777 808 26794 26811
* 741 6967
+ 26773 18612
= 26813 26814
spec 26731 642 26732
spec 26815 57 26816
subst 26772 26775 808 26812 26817
= 1088 18612
refl 1088
law 26820
subst 26819 662 662 7288 26821
subst 26772 1088 808 26818 26822
mp 1089 26771 26823
intro 26824
= 1086 0
* 232 1082
+ 26827 5995
= 26828 0
= 26828 6009
= 26827 539
refl 26827
law 26832
subst 26831 1082 804 2087 26833
refl 26828
law 26835
subst 26830 26827 807 26834 26836
subst 26829 23741 808 23745 26837
subst 26829 808 808 23740 26838
+ 1085 5781
+ 26827 5
= 26840 26841
+ 1084 8
+ 26843 5781
+ 26827 11
= 26844 26845
all 26846
+ 26843 529
+ 1074 20
* 232 26849
+ 26850 11
= 26848 26851
all 26852
all 26853
spec 537 1074 2087
spec 26854 693 26855
spec 26847 1 26856
spec 26842 1 26857
subst 26826 26828 808 26839 26858
= 1086 18293
subst 26860 1085 1085 26788 26782
subst 26826 1086 1086 26783 26861
subst 26826 1086 808 26859 26862
mp 1087 26825 26863
intro 26864
= 1082 0
* 232 1080
+ 26867 5776
= 26868 0
= 26868 5787
= 26867 539
refl 26867
law 26872
subst 26871 1080 797 2087 26873
refl 26868
law 26875
subst 26870 26867 800 26874 26876
subst 26869 24945 804 24950 26877
subst 26869 804 804 24944 26878
+ 1074 6086
+ 26867 5
= 26880 26881
+ 877 8
+ 26883 6086
+ 26867 11
= 26884 26885
all 26886
+ 26883 529
+ 874 20
* 232 26889
+ 26890 11
= 26888 26891
all 26892
all 26893
spec 537 874 2087
spec 26894 561 26895
spec 26887 1 26896
spec 26882 57 26897
subst 26866 26868 804 26879 26898
= 1082 9525
subst 26900 1074 1074 22440 22434
subst 26866 1082 1082 22435 26901
subst 26866 1082 804 26899 26902
mp 1083 26865 26903
intro 26904
= 1080 0
* 232 1078
+ 26907 3178
= 26908 0
= 26908 6091
= 26907 539
refl 26907
law 26912
subst 26911 1078 726 2087 26913
refl 26908
law 26915
subst 26910 26907 793 26914 26916
subst 26909 26220 797 26224 26917
subst 26909 797 797 24983 26918
+ 874 5870
+ 26907 300
= 26920 26921
+ 24409 5870
+ 26907 11
= 26923 26924
all 26925
spec 24420 547 24421
spec 26926 57 26927
spec 26922 1 26928
subst 26906 26908 797 26919 26929
+ 874 0
= 1080 26931
refl 1080
law 26933
subst 26932 561 561 2213 26934
= 1080 7042
subst 26936 874 874 11085 26934
subst 26906 1080 1080 26935 26937
subst 26906 1080 797 26930 26938
mp 1081 26905 26939
intro 26940
= 1078 0
+ 4002 3178
= 26943 0
= 26943 6091
refl 26943
law 26946
subst 26945 4002 720 4016 26947
subst 26944 16663 726 16667 26948
subst 26944 726 726 16662 26949
spec 24447 1 24453
subst 26942 26943 726 26950 26951
= 1078 24456
refl 1078
law 26954
subst 26953 547 547 2198 26955
= 1078 6026
subst 26957 715 715 10554 26955
subst 26942 1078 1078 26956 26958
subst 26942 1078 726 26952 26959
mp 1079 26941 26960
intro 26961
= 1076 0
* 232 26774
+ 26964 26774
= 26965 0
+ 1071 741
= 26967 0
= 1073 2660
refl 1073
law 26970
subst 26969 741 741 2701 26971
= 26967 18293
refl 26967
law 26974
subst 26973 1071 1072 6169 26975
subst 26968 1073 1073 26972 26976
subst 26968 1073 1074 2087 26977
+ 1071 26774
= 26979 6176
refl 26979
law 26981
subst 26980 26774 741 26798 26982
= 26965 26802
= 26964 539
refl 26964
law 26986
subst 26985 26774 741 26798 26987
refl 26965
law 26989
subst 26984 26964 1071 26988 26990
subst 26966 26979 26967 26983 26991
subst 26966 26967 1074 26978 26992
* 741 3121
+ 26964 18612
= 26994 26995
spec 26731 57 26732
spec 26996 57 26997
subst 26963 26965 1074 26993 26998
= 1076 18612
refl 1076
law 27001
subst 27000 642 642 4063 27002
subst 26963 1076 1074 26999 27003
mp 1077 26962 27004
intro 27005
= 1073 0
* 232 1069
+ 27008 5995
= 27009 0
subst 22437 1074 1074 22440 22440
+ 877 5995
= 27012 22448
refl 27012
law 27014
subst 27013 5995 1 6005 27015
= 27009 6009
= 27008 539
refl 27008
law 27019
subst 27018 1069 874 2087 27020
refl 27009
law 27022
subst 27017 27008 877 27021 27023
subst 27010 27012 1074 27016 27024
subst 27010 1074 1074 27011 27025
+ 1072 5781
+ 27008 5
= 27027 27028
+ 6236 5781
+ 27008 11
= 27030 27031
all 27032
spec 6247 693 6248
spec 27033 1 27034
spec 27029 1 27035
subst 27007 27009 1074 27026 27036
= 1073 18293
subst 27038 1072 1072 6168 26971
subst 27007 1073 1073 26972 27039
subst 27007 1073 1074 27037 27040
mp 1075 27006 27041
intro 27042
= 1069 0
* 232 1014
+ 27045 5776
= 27046 0
= 0 874
subst 27048 874 874 11085 11085
+ 873 5776
= 27050 11721
refl 27050
law 27052
subst 27051 5776 57 5783 27053
= 27046 5787
= 27045 539
refl 27045
law 27057
subst 27056 1014 715 2087 27058
refl 27046
law 27060
subst 27055 27045 873 27059 27061
subst 27047 27050 874 27054 27062
subst 27047 874 874 27049 27063
+ 741 6086
+ 27045 5
= 27065 27066
+ 5310 6086
+ 27045 11
= 27068 27069
all 27070
spec 5321 561 5322
spec 27071 1 27072
spec 27067 57 27073
subst 27044 27046 874 27064 27074
= 1069 9525
subst 27076 741 741 2701 22483
subst 27044 1069 1069 22484 27077
subst 27044 1069 874 27075 27078
mp 1070 27043 27079
intro 27080
= 1067 0
+ 26594 11548
= 27083 0
+ 777 11548
= 27085 9345
refl 27085
law 27087
subst 27086 11548 1 11567 27088
= 27083 11571
refl 27083
law 27091
subst 27090 26594 777 26618 27092
subst 27084 27085 778 27089 27093
subst 27084 778 778 21730 27094
spec 26626 1 26627
subst 27082 27083 778 27095 27096
subst 15292 721 721 4007 15294
subst 27082 1067 778 27097 27098
mp 1068 27081 27099
intro 27100
= 1065 0
* 232 933
+ 27103 2185
= 27104 0
+ 709 547
= 27106 0
= 1063 6759
refl 1063
law 27109
subst 27108 547 547 2198 27110
= 27106 6026
refl 27106
law 27113
subst 27112 709 710 7242 27114
subst 27107 1063 1063 27111 27115
subst 27107 1063 721 2087 27116
+ 709 2185
= 27118 4025
refl 27118
law 27120
subst 27119 2185 547 2186 27121
= 27104 6181
= 27103 539
refl 27103
law 27125
subst 27124 933 657 2087 27126
refl 27104
law 27128
subst 27123 27103 709 27127 27129
subst 27105 27118 27106 27122 27130
subst 27105 27106 721 27117 27131
* 547 6967
+ 27103 2098
= 27133 27134
spec 6200 642 6201
spec 27135 57 27136
subst 27102 27104 721 27132 27137
subst 8534 662 662 7288 8545
subst 27102 1065 721 27138 27139
mp 1066 27101 27140
intro 27141
= 1063 0
+ 4002 5995
= 27144 0
= 27144 6009
refl 27144
law 27147
subst 27146 4002 720 4016 27148
subst 27145 25132 721 25136 27149
subst 27145 721 721 4008 27150
spec 25595 1 25596
subst 27143 27144 721 27151 27152
= 1063 6026
subst 27154 710 710 6000 27110
subst 27143 1063 1063 27111 27155
subst 27143 1063 721 27153 27156
mp 1064 27142 27157
intro 27158
= 1061 0
+ 21939 3178
= 27161 0
= 27161 6091
refl 27161
law 27164
subst 27163 21939 620 21952 27165
subst 27162 20284 621 20289 27166
subst 27162 621 621 20283 27167
+ 1055 6086
+ 21939 300
= 27169 27170
spec 21965 57 21974
spec 27171 1 27172
subst 27160 27161 621 27168 27173
= 1061 18492
refl 1061
law 27176
subst 27175 565 565 2228 27177
= 1061 6128
subst 27179 1055 1055 22284 27177
subst 27160 1061 1061 27178 27180
subst 27160 1061 621 27174 27181
mp 1062 27159 27182
intro 27183
= 1059 0
* 232 623
+ 27186 5995
= 27187 0
= 27187 6009
= 27186 539
refl 27186
law 27191
subst 27190 623 613 2087 27192
refl 27187
law 27194
subst 27189 27186 616 27193 27195
subst 27188 23505 617 23509 27196
subst 27188 617 617 23504 27197
+ 587 5870
+ 27186 5
= 27199 27200
+ 16716 5870
+ 27186 11
= 27202 27203
all 27204
spec 16727 547 16728
spec 27205 1 27206
spec 27201 1 27207
subst 27185 27187 617 27198 27208
= 1059 7042
subst 27210 587 587 16739 20792
subst 27185 1059 1059 20793 27211
subst 27185 1059 617 27209 27212
mp 1060 27184 27213
intro 27214
= 1057 0
* 232 1040
* 746 57
+ 27217 27218
= 27219 0
+ 1051 746
= 27221 0
+ 1052 0
= 1053 27223
refl 1053
law 27225
subst 27224 746 746 2782 27226
+ 0 746
= 27221 27228
= 0 1052
spec 3 1051 2087
refl 1052
law 27232
subst 27230 1052 1051 27231 27233
refl 27221
law 27235
subst 27229 1051 1052 27234 27236
subst 27222 1053 1053 27227 27237
subst 27222 1053 1055 2087 27238
+ 1051 27218
+ 1051 0
= 27240 27241
spec 59 746 2087
refl 27240
law 27244
subst 27242 27218 746 27243 27245
+ 0 27218
= 27219 27247
= 27217 539
refl 27217
law 27250
subst 27249 1040 1038 2087 27251
refl 27219
law 27253
subst 27248 27217 1051 27252 27254
subst 27220 27240 27221 27246 27255
subst 27220 27221 1055 27239 27256
* 746 11721
+ 27217 18499
= 27258 27259
* 746 551
* 746 8
* 232 27262
+ 27263 18499
= 27261 27264
all 27265
spec 557 746 2087
spec 27266 715 27267
spec 27260 57 27268
subst 27216 27219 1055 27257 27269
subst 18500 874 874 11085 18502
subst 27216 1057 1055 27270 27271
mp 1058 27215 27272
intro 27273
= 1053 0
* 232 1049
+ 27276 5776
= 27277 0
= 27277 5787
= 27276 539
refl 27276
law 27281
subst 27280 1049 587 2087 27282
refl 27277
law 27284
subst 27279 27276 1054 27283 27285
subst 27278 22286 1055 22290 27286
subst 27278 1055 1055 22285 27287
+ 1052 5781
+ 27276 5
= 27289 27290
+ 1051 8
+ 27292 5781
+ 27276 11
= 27293 27294
all 27295
+ 27292 529
+ 1038 20
* 232 27298
+ 27299 11
= 27297 27300
all 27301
all 27302
spec 537 1038 2087
spec 27303 693 27304
spec 27296 1 27305
spec 27291 57 27306
subst 27275 27277 1055 27288 27307
= 1053 27228
subst 27309 1052 1052 27233 27226
subst 27275 1053 1053 27227 27310
subst 27275 1053 1055 27308 27311
mp 1056 27274 27312
intro 27313
= 1049 0
* 232 1044
+ 27316 545
= 27317 0
+ 1136 232
= 27319 0
* 232 1047
+ 27321 1
= 27322 0
= 587 20804
subst 27324 1 1 2135 16739
= 27322 2
= 27321 539
refl 27321
law 27328
subst 27327 1047 581 2087 27329
refl 27322
law 27331
subst 27326 27321 586 27330 27332
subst 27323 587 587 27325 27333
subst 27323 587 587 22331 27334
spec 543 1045 2087
subst 27320 27322 587 27335 27336
+ 1136 545
= 27338 25329
refl 27338
law 27340
subst 27339 545 232 3327 27341
= 27317 4030
= 27316 539
refl 27316
law 27345
subst 27344 1044 1045 2087 27346
refl 27317
law 27348
subst 27343 27316 1136 27347 27349
subst 27318 27338 27319 27342 27350
subst 27318 27319 587 27337 27351
+ 1038 6086
+ 27316 300
= 27353 27354
+ 1037 8
+ 27356 6086
+ 27316 11
= 27357 27358
all 27359
+ 27356 529
+ 1032 20
* 232 27362
+ 27363 11
= 27361 27364
all 27365
all 27366
spec 537 1032 2087
spec 27367 561 27368
spec 27360 57 27369
spec 27355 57 27370
subst 27315 27317 587 27352 27371
+ 1038 0
= 1049 27373
refl 1049
law 27375
subst 27374 693 693 2686 27376
= 1049 9525
refl 1038
law 27379
subst 27378 1038 1038 27380 27376
subst 27315 1049 1049 27377 27381
subst 27315 1049 587 27372 27382
mp 1050 27314 27383
intro 27384
= 1047 0
+ 1045 6076
= 27387 0
+ 804 1
* 232 27389
+ 27390 545
= 27391 0
+ 807 232
= 27393 0
+ 23083 1
= 27395 0
= 581 12180
subst 27397 1 1 2135 12172
= 27395 2
refl 27395
law 27400
subst 27399 23083 580 23096 27401
subst 27396 581 581 27398 27402
subst 27396 581 581 23086 27403
spec 543 804 2087
subst 27394 27395 581 27404 27405
+ 807 545
= 27407 12013
refl 27407
law 27409
subst 27408 545 232 3327 27410
= 27391 4030
= 27390 539
spec 3 804 2087
refl 27390
law 27415
subst 27413 27389 804 27414 27416
refl 27391
law 27418
subst 27412 27390 807 27417 27419
subst 27392 27407 27393 27411 27420
subst 27392 27393 581 27406 27421
+ 1045 7777
+ 27390 300
= 27423 27424
+ 12062 7777
+ 27390 11
= 27426 27427
all 27428
spec 12073 1 12074
spec 27429 57 27430
spec 27425 57 27431
subst 27388 27391 581 27422 27432
= 1047 16644
refl 1047
law 27435
subst 27434 57 6076 6146 27436
= 1047 524
subst 27438 1045 1045 16651 27436
subst 27386 1047 27387 27437 27439
subst 27386 27387 581 27433 27440
mp 1048 27385 27441
intro 27442
= 1044 0
* 232 1042
+ 27445 3178
= 27446 0
= 27446 6091
= 27445 539
refl 27445
law 27450
subst 27449 1042 804 2087 27451
refl 27446
law 27453
subst 27448 27445 807 27452 27454
subst 27447 26117 1045 26121 27455
subst 27447 1045 1045 25365 27456
+ 1032 5870
+ 27445 300
= 27458 27459
+ 1031 8
+ 27461 5870
+ 27445 11
= 27462 27463
all 27464
+ 27461 529
+ 1028 20
* 232 27467
+ 27468 11
= 27466 27469
all 27470
all 27471
spec 537 1028 2087
spec 27472 547 27473
spec 27465 57 27474
spec 27460 1 27475
subst 27444 27446 1045 27457 27476
+ 1032 0
= 1044 27478
refl 1044
law 27480
subst 27479 561 561 2213 27481
= 1044 7042
refl 1032
law 27484
subst 27483 1032 1032 27485 27481
subst 27444 1044 1044 27482 27486
subst 27444 1044 1045 27477 27487
mp 1046 27443 27488
intro 27489
= 1042 0
+ 25390 3178
= 27492 0
= 27492 6091
refl 27492
law 27495
subst 27494 25390 800 25397 27496
subst 27493 26169 804 26173 27497
subst 27493 804 804 24944 27498
+ 1028 3121
+ 25390 300
= 27500 27501
spec 25409 57 25410
spec 27502 1 27503
subst 27491 27492 804 27499 27504
+ 1028 0
= 1042 27506
refl 1042
law 27508
subst 27507 547 547 2198 27509
= 1042 6026
refl 1028
law 27512
subst 27511 1028 1028 27513 27509
subst 27491 1042 1042 27510 27514
subst 27491 1042 804 27505 27515
mp 1043 27490 27516
intro 27517
= 1040 0
* 232 1024
+ 27520 27218
= 27521 0
+ 1034 746
= 27523 0
+ 1035 0
= 1036 27525
refl 1036
law 27527
subst 27526 746 746 2782 27528
= 27523 27228
= 0 1035
spec 3 1034 2087
refl 1035
law 27533
subst 27531 1035 1034 27532 27534
refl 27523
law 27536
subst 27530 1034 1035 27535 27537
subst 27524 1036 1036 27529 27538
subst 27524 1036 1038 2087 27539
+ 1034 27218
+ 1034 0
= 27541 27542
refl 27541
law 27544
subst 27543 27218 746 27243 27545
= 27521 27247
= 27520 539
refl 27520
law 27549
subst 27548 1024 1025 2087 27550
refl 27521
law 27552
subst 27547 27520 1034 27551 27553
subst 27522 27541 27523 27546 27554
subst 27522 27523 1038 27540 27555
* 746 4025
+ 27520 18499
= 27557 27558
spec 27266 657 27267
spec 27559 57 27560
subst 27519 27521 1038 27556 27561
= 1040 18499
refl 1040
law 27564
subst 27563 715 715 10554 27565
subst 27519 1040 1038 27562 27566
mp 1041 27518 27567
intro 27568
= 1036 0
* 232 1030
+ 27571 5776
= 27572 0
= 0 1038
subst 27574 1038 1038 27380 27380
+ 1037 5776
+ 1037 0
= 27576 27577
refl 27576
law 27579
subst 27578 5776 57 5783 27580
= 27572 5787
= 27571 539
refl 27571
law 27584
subst 27583 1030 1032 2087 27585
refl 27572
law 27587
subst 27582 27571 1037 27586 27588
subst 27573 27576 1038 27581 27589
subst 27573 1038 1038 27575 27590
+ 1035 5781
+ 27571 5
= 27592 27593
+ 1034 8
+ 27595 5781
+ 27571 11
= 27596 27597
all 27598
+ 27595 529
+ 1025 20
* 232 27601
+ 27602 11
= 27600 27603
all 27604
all 27605
spec 537 1025 2087
spec 27606 693 27607
spec 27599 1 27608
spec 27594 57 27609
subst 27570 27572 1038 27591 27610
= 1036 27228
subst 27612 1035 1035 27534 27528
subst 27570 1036 1036 27529 27613
subst 27570 1036 1038 27611 27614
mp 1039 27569 27615
intro 27616
= 1030 0
* 232 1027
+ 27619 5776
= 27620 0
= 0 1032
subst 27622 1032 1032 27485 27485
+ 1031 5776
+ 1031 0
= 27624 27625
refl 27624
law 27627
subst 27626 5776 57 5783 27628
= 27620 5787
= 27619 539
refl 27619
law 27632
subst 27631 1027 1028 2087 27633
refl 27620
law 27635
subst 27630 27619 1031 27634 27636
subst 27621 27624 1032 27629 27637
subst 27621 1032 1032 27623 27638
+ 1025 6086
+ 27619 5
= 27640 27641
+ 787 8
+ 27643 6086
+ 27619 11
= 27644 27645
all 27646
+ 27643 529
+ 782 20
* 232 27649
+ 27650 11
= 27648 27651
all 27652
all 27653
spec 537 782 2087
spec 27654 561 27655
spec 27647 1 27656
spec 27642 57 27657
subst 27618 27620 1032 27639 27658
+ 1025 0
= 1030 27660
refl 1030
law 27662
subst 27661 693 693 2686 27663
= 1030 9525
refl 1025
law 27666
subst 27665 1025 1025 27667 27663
subst 27618 1030 1030 27664 27668
subst 27618 1030 1032 27659 27669
mp 1033 27617 27670
intro 27671
= 1027 0
* 232 792
+ 27674 3178
= 27675 0
= 0 1028
subst 27677 1028 1028 27513 27513
+ 894 3178
= 27679 11835
refl 27679
law 27681
subst 27680 3178 57 3182 27682
= 27675 6091
= 27674 539
refl 27674
law 27686
subst 27685 792 794 2087 27687
refl 27675
law 27689
subst 27684 27674 894 27688 27690
subst 27676 27679 1028 27683 27691
subst 27676 1028 1028 27678 27692
+ 782 5870
+ 27674 300
= 27694 27695
+ 22537 5870
+ 27674 11
= 27697 27698
all 27699
spec 22548 547 22549
spec 27700 57 27701
spec 27696 1 27702
subst 27673 27675 1028 27693 27703
+ 782 0
= 1027 27705
refl 1027
law 27707
subst 27706 561 561 2213 27708
= 1027 7042
subst 27710 782 782 19694 27708
subst 27673 1027 1027 27709 27711
subst 27673 1027 1028 27704 27712
mp 1029 27672 27713
intro 27714
= 1024 0
* 232 1022
* 746 1
+ 27717 27718
= 27719 0
= 1025 0
+ 1025 1
spec 3 1025 2087
= 27722 27660
refl 27722
law 27725
subst 27724 1 1 2135 27726
= 1025 2
= 0 1025
spec 3 787 2087
subst 27729 1025 787 27730 27667
subst 27728 787 1025 27731 27667
subst 27721 27722 27722 27727 27732
subst 27721 27722 1025 27723 27733
+ 787 27718
+ 787 0
= 27735 27736
spec 52 746 2087
refl 27735
law 27739
subst 27737 27718 1 27738 27740
+ 0 27718
= 27719 27742
= 27717 539
refl 27717
law 27745
subst 27744 1022 782 2087 27746
refl 27719
law 27748
subst 27743 27717 787 27747 27749
subst 27720 27735 1025 27741 27750
subst 27720 1025 1025 27734 27751
* 746 6967
+ 27717 18499
= 27753 27754
spec 27266 642 27267
spec 27755 1 27756
subst 27716 27719 1025 27752 27757
= 1024 18499
refl 1024
law 27760
subst 27759 657 657 6794 27761
subst 27716 1024 1025 27758 27762
mp 1026 27715 27763
intro 27764
= 1022 0
* 232 27218
+ 27767 27218
= 27768 0
+ 1018 746
= 27770 0
= 1020 6332
refl 1020
law 27773
subst 27772 746 746 2782 27774
= 27770 27228
spec 3 1018 2087
subst 6213 1019 1018 27777 6215
refl 27770
law 27779
subst 27776 1018 1019 27778 27780
subst 27771 1020 1020 27775 27781
subst 27771 1020 782 2087 27782
+ 1018 27218
= 27784 6218
refl 27784
law 27786
subst 27785 27218 746 27243 27787
= 27768 27247
= 27767 539
refl 27767
law 27791
subst 27790 27218 746 27243 27792
refl 27768
law 27794
subst 27789 27767 1018 27793 27795
subst 27769 27784 27770 27788 27796
subst 27769 27770 782 27783 27797
* 746 3121
+ 27767 18499
= 27799 27800
spec 27266 57 27267
spec 27801 57 27802
subst 27766 27768 782 27798 27803
= 1022 18499
refl 1022
law 27806
subst 27805 642 642 4063 27807
subst 27766 1022 782 27804 27808
mp 1023 27765 27809
intro 27810
= 1020 0
* 232 1016
+ 27813 5776
= 27814 0
= 27814 5787
= 27813 539
refl 27813
law 27818
subst 27817 1016 778 2087 27819
refl 27814
law 27821
subst 27816 27813 781 27820 27822
subst 27815 22519 782 22523 27823
subst 27815 782 782 22518 27824
+ 1019 5781
+ 27813 5
= 27826 27827
+ 7633 5781
+ 27813 11
= 27829 27830
all 27831
spec 7644 693 7645
spec 27832 1 27833
spec 27828 57 27834
subst 27812 27814 782 27825 27835
= 1020 27228
subst 27837 1019 1019 6215 27774
subst 27812 1020 1020 27775 27838
subst 27812 1020 782 27836 27839
mp 1021 27811 27840
intro 27841
= 1016 0
+ 27045 545
= 27844 0
+ 873 232
= 27846 0
* 232 719
+ 27848 1
= 27849 0
subst 9334 778 778 9337 9337
= 778 9345
subst 27852 1 1 2135 9337
= 27849 2
= 27848 539
refl 27848
law 27856
subst 27855 719 721 2087 27857
refl 27849
law 27859
subst 27854 27848 777 27858 27860
subst 27850 778 778 27853 27861
subst 27850 778 778 27851 27862
spec 543 715 2087
subst 27847 27849 778 27863 27864
+ 873 545
= 27866 11721
refl 27866
law 27868
subst 27867 545 232 3327 27869
= 27844 4030
refl 27844
law 27872
subst 27871 27045 873 27059 27873
subst 27845 27866 27846 27870 27874
subst 27845 27846 778 27865 27875
+ 746 6086
+ 27045 300
= 27877 27878
spec 27071 57 27072
spec 27879 57 27880
subst 27843 27844 778 27876 27881
= 1016 2814
refl 1016
law 27884
subst 27883 693 693 2686 27885
= 1016 9525
subst 27887 746 746 2782 27885
subst 27843 1016 1016 27886 27888
subst 27843 1016 778 27882 27889
mp 1017 27842 27890
intro 27891
= 1014 0
+ 26559 3178
= 27894 0
+ 709 3178
= 27896 4025
refl 27896
law 27898
subst 27897 3178 57 3182 27899
= 27894 6091
refl 27894
law 27902
subst 27901 26559 709 26566 27903
subst 27895 27896 715 27900 27904
subst 27895 715 715 16470 27905
+ 693 5870
+ 26559 300
= 27907 27908
spec 26578 57 26579
spec 27909 1 27910
subst 27893 27894 715 27906 27911
= 1014 7732
refl 1014
law 27914
subst 27913 561 561 2213 27915
= 1014 7042
subst 27917 693 693 2686 27915
subst 27893 1014 1014 27916 27918
subst 27893 1014 715 27912 27919
mp 1015 27892 27920
intro 27921
= 1012 0
+ 977 6076
= 27924 0
+ 715 1
* 232 27926
+ 27927 5776
= 27928 0
= 27928 5787
= 27927 539
spec 3 715 2087
refl 27927
law 27933
subst 27931 27926 715 27932 27934
refl 27928
law 27936
subst 27930 27927 873 27935 27937
subst 27929 27050 874 27054 27938
subst 27929 874 874 27049 27939
+ 977 7777
+ 27927 5
= 27941 27942
+ 24409 7777
+ 27927 11
= 27944 27945
all 27946
spec 24420 1 24421
spec 27947 1 27948
spec 27943 57 27949
subst 27925 27928 874 27940 27950
subst 11068 57 6076 6146 11070
= 1012 524
subst 27953 977 977 15201 11070
subst 27923 1012 27924 27952 27954
subst 27923 27924 874 27951 27955
mp 1013 27922 27956
intro 27957
= 1010 0
* 232 1008
+ 27960 3178
= 27961 0
+ 740 3178
= 27963 5781
refl 27963
law 27965
subst 27964 3178 57 3182 27966
= 27961 6091
= 27960 539
refl 27960
law 27970
subst 27969 1008 693 2087 27971
refl 27961
law 27973
subst 27968 27960 740 27972 27974
subst 27962 27963 746 27967 27975
subst 27962 746 746 5779 27976
+ 693 5914
+ 27960 300
= 27978 27979
+ 7715 5914
+ 27960 11
= 27981 27982
all 27983
spec 7726 651 7727
spec 27984 57 27985
spec 27980 1 27986
subst 27959 27961 746 27977 27987
= 1010 7732
refl 1010
law 27990
subst 27989 699 699 5908 27991
= 1010 16431
subst 27993 693 693 2686 27991
subst 27959 1010 1010 27992 27994
subst 27959 1010 746 27988 27995
mp 1011 27958 27996
intro 27997
= 1008 0
+ 16816 5776
= 28000 0
= 28000 5787
refl 28000
law 28003
subst 28002 16816 564 16830 28004
subst 28001 13164 693 13168 28005
subst 28001 693 693 6084 28006
spec 16838 57 16844
subst 27999 28000 693 28007 28008
= 1008 2167
refl 1008
law 28011
subst 28010 651 651 5837 28012
= 1008 5841
subst 28014 561 561 2213 28012
subst 27999 1008 1008 28013 28015
subst 27999 1008 693 28009 28016
mp 1009 27998 28017
intro 28018
= 1006 0
+ 12881 5995
= 28021 0
+ 560 5995
= 28023 5870
refl 28023
law 28025
subst 28024 5995 1 6005 28026
= 28021 6009
refl 28021
law 28029
subst 28028 12881 560 12895 28030
subst 28022 28023 561 28027 28031
subst 28022 561 561 22182 28032
spec 23457 1 23458
subst 28020 28021 561 28033 28034
= 1006 2178
refl 1006
law 28037
subst 28036 547 547 2198 28038
= 1006 6026
subst 28040 547 547 2198 28038
subst 28020 1006 1006 28039 28041
subst 28020 1006 561 28035 28042
mp 1007 28019 28043
intro 28044
= 1004 0
* 232 1002
* 752 1
+ 28047 28048
= 28049 0
+ 620 28048
= 28051 20285
spec 52 752 2087
refl 28051
law 28054
subst 28052 28048 1 28053 28055
+ 0 28048
= 28049 28057
= 28047 539
refl 28047
law 28060
subst 28059 1002 617 2087 28061
refl 28049
law 28063
subst 28058 28047 620 28062 28064
subst 28050 28051 630 28056 28065
subst 28050 630 630 20758 28066
* 752 11721
+ 28047 18359
= 28068 28069
* 752 551
* 752 8
* 232 28072
+ 28073 18359
= 28071 28074
all 28075
spec 557 752 2087
spec 28076 715 28077
spec 28070 1 28078
subst 28046 28049 630 28067 28079
subst 18360 977 977 15201 18362
subst 28046 1004 630 28080 28081
mp 1005 28045 28082
intro 28083
= 1002 0
* 232 989
* 752 57
+ 28086 28087
= 28088 0
+ 998 752
= 28090 0
= 1000 23648
refl 1000
law 28093
subst 28092 752 752 5846 28094
+ 0 752
= 28090 28096
refl 28090
law 28098
subst 28097 998 999 23658 28099
subst 28091 1000 1000 28095 28100
subst 28091 1000 617 2087 28101
+ 998 28087
= 28103 23665
spec 59 752 2087
refl 28103
law 28106
subst 28104 28087 752 28105 28107
+ 0 28087
= 28088 28109
= 28086 539
refl 28086
law 28112
subst 28111 989 990 2087 28113
refl 28088
law 28115
subst 28110 28086 998 28114 28116
subst 28089 28103 28090 28108 28117
subst 28089 28090 617 28102 28118
* 752 4025
+ 28086 18359
= 28120 28121
spec 28076 657 28077
spec 28122 57 28123
subst 28085 28088 617 28119 28124
= 1002 18359
refl 1002
law 28127
subst 28126 715 715 10554 28128
subst 28085 1002 617 28125 28129
mp 1003 28084 28130
intro 28131
= 1000 0
* 232 996
+ 28134 5995
= 28135 0
= 28135 6009
= 28134 539
refl 28134
law 28139
subst 28138 996 613 2087 28140
refl 28135
law 28142
subst 28137 28134 616 28141 28143
subst 28136 23505 617 23509 28144
subst 28136 617 617 23504 28145
+ 999 5292
+ 28134 5
= 28147 28148
+ 23713 5292
+ 28134 11
= 28150 28151
all 28152
spec 23724 699 23725
spec 28153 1 28154
spec 28149 1 28155
subst 28133 28135 617 28146 28156
= 1000 28096
subst 28158 999 999 23657 28094
subst 28133 1000 1000 28095 28159
subst 28133 1000 617 28157 28160
mp 1001 28132 28161
intro 28162
= 996 0
* 232 994
+ 28165 5995
= 28166 0
subst 11697 613 613 2353 2353
+ 612 5995
= 28169 11706
refl 28169
law 28171
subst 28170 5995 1 6005 28172
= 28166 6009
= 28165 539
refl 28165
law 28176
subst 28175 994 609 2087 28177
refl 28166
law 28179
subst 28174 28165 612 28178 28180
subst 28167 28169 613 28173 28181
subst 28167 613 613 28168 28182
+ 990 5914
+ 28165 5
= 28184 28185
+ 23759 5914
+ 28165 11
= 28187 28188
all 28189
spec 23770 651 23771
spec 28190 1 28191
spec 28186 1 28192
subst 28164 28166 613 28183 28193
= 996 16431
subst 28195 990 990 21320 22678
subst 28164 996 996 22679 28196
subst 28164 996 613 28194 28197
mp 997 28163 28198
intro 28199
= 994 0
* 232 992
+ 28202 5776
= 28203 0
= 28203 5787
= 28202 539
refl 28202
law 28207
subst 28206 992 573 2087 28208
refl 28203
law 28210
subst 28205 28202 576 28209 28211
subst 28204 24345 609 24349 28212
subst 28204 609 609 24344 28213
+ 895 5870
+ 28202 5
= 28215 28216
+ 11886 5870
+ 28202 11
= 28218 28219
all 28220
spec 11897 547 11898
spec 28221 1 28222
spec 28217 57 28223
subst 28201 28203 609 28214 28224
= 994 5841
subst 28226 895 895 11827 21095
subst 28201 994 994 21096 28227
subst 28201 994 609 28225 28228
mp 995 28200 28229
intro 28230
= 992 0
+ 11910 5995
= 28233 0
= 28233 6009
refl 28233
law 28236
subst 28235 11910 572 11924 28237
subst 28234 24391 573 24395 28238
subst 28234 573 573 24390 28239
spec 11932 1 11938
subst 28232 28233 573 28240 28241
= 992 9072
refl 992
law 28244
subst 28243 547 547 2198 28245
= 992 6026
subst 28247 794 794 9081 28245
subst 28232 992 992 28246 28248
subst 28232 992 573 28242 28249
mp 993 28231 28250
intro 28251
= 989 0
* 232 987
+ 28254 28048
= 28255 0
+ 898 28048
= 28257 21328
refl 28257
law 28259
subst 28258 28048 1 28053 28260
= 28255 28057
= 28254 539
refl 28254
law 28264
subst 28263 987 895 2087 28265
refl 28255
law 28267
subst 28262 28254 898 28266 28268
subst 28256 28257 990 28261 28269
subst 28256 990 990 23796 28270
* 752 6967
+ 28254 18359
= 28272 28273
spec 28076 642 28077
spec 28274 1 28275
subst 28253 28255 990 28271 28276
= 989 18359
refl 989
law 28279
subst 28278 657 657 6794 28280
subst 28253 989 990 28277 28281
mp 991 28252 28282
intro 28283
= 987 0
* 232 28087
+ 28286 28087
= 28287 0
+ 983 752
= 28289 0
= 985 19220
refl 985
law 28292
subst 28291 752 752 5846 28293
= 28289 28096
refl 28289
law 28296
subst 28295 983 984 24039 28297
subst 28290 985 985 28294 28298
subst 28290 985 895 2087 28299
+ 983 28087
= 28301 9700
refl 28301
law 28303
subst 28302 28087 752 28105 28304
= 28287 28109
= 28286 539
refl 28286
law 28308
subst 28307 28087 752 28105 28309
refl 28287
law 28311
subst 28306 28286 983 28310 28312
subst 28288 28301 28289 28305 28313
subst 28288 28289 895 28300 28314
* 752 3121
+ 28286 18359
= 28316 28317
spec 28076 57 28077
spec 28318 57 28319
subst 28285 28287 895 28315 28320
= 987 18359
refl 987
law 28323
subst 28322 642 642 4063 28324
subst 28285 987 895 28321 28325
mp 988 28284 28326
intro 28327
= 985 0
* 232 981
+ 28330 5995
= 28331 0
= 28331 6009
= 28330 539
refl 28330
law 28335
subst 28334 981 794 2087 28336
refl 28331
law 28338
subst 28333 28330 894 28337 28339
subst 28332 23880 895 23884 28340
subst 28332 895 895 23879 28341
+ 984 5292
+ 28330 5
= 28343 28344
+ 24093 5292
+ 28330 11
= 28346 28347
all 28348
spec 24104 699 24105
spec 28349 1 28350
spec 28345 1 28351
subst 28329 28331 895 28342 28352
= 985 28096
subst 28354 984 984 9697 28293
subst 28329 985 985 28294 28355
subst 28329 985 895 28353 28356
mp 986 28328 28357
intro 28358
= 981 0
* 232 943
+ 28361 5995
= 28362 0
= 28362 6009
= 28361 539
refl 28361
law 28366
subst 28365 943 726 2087 28367
refl 28362
law 28369
subst 28364 28361 793 28368 28370
subst 28363 23926 794 23930 28371
subst 28363 794 794 23925 28372
+ 752 5914
+ 28361 5
= 28374 28375
+ 5971 5914
+ 28361 11
= 28377 28378
all 28379
spec 5982 651 5983
spec 28380 1 28381
spec 28376 1 28382
subst 28360 28362 794 28373 28383
= 981 16431
subst 28385 752 752 5846 22753
subst 28360 981 981 22754 28386
subst 28360 981 794 28384 28387
mp 982 28359 28388
intro 28389
= 979 0
* 232 935
+ 28392 2185
= 28393 0
+ 938 547
= 28395 0
= 976 13032
refl 976
law 28398
subst 28397 547 547 2198 28399
= 28395 6026
refl 28395
law 28402
subst 28401 938 939 13040 28403
subst 28396 976 976 28400 28404
subst 28396 976 977 2087 28405
+ 938 2185
= 28407 5953
refl 28407
law 28409
subst 28408 2185 547 2186 28410
= 28393 6181
= 28392 539
refl 28392
law 28414
subst 28413 935 710 2087 28415
refl 28393
law 28417
subst 28412 28392 938 28416 28418
subst 28394 28407 28395 28411 28419
subst 28394 28395 977 28406 28420
* 547 4025
+ 28392 2098
= 28422 28423
spec 6200 657 6201
spec 28424 57 28425
subst 28391 28393 977 28421 28426
subst 11074 715 715 10554 11076
subst 28391 979 977 28427 28428
mp 980 28390 28429
intro 28430
= 976 0
* 232 714
+ 28433 5995
= 28434 0
subst 24471 977 977 15201 15201
+ 873 5995
= 28437 11721
refl 28437
law 28439
subst 28438 5995 1 6005 28440
= 28434 6009
= 28433 539
refl 28433
law 28444
subst 28443 714 715 2087 28445
refl 28434
law 28447
subst 28442 28433 873 28446 28448
subst 28435 28437 977 28441 28449
subst 28435 977 977 28436 28450
+ 939 3121
+ 28433 5
= 28452 28453
+ 13093 3121
+ 28433 11
= 28455 28456
all 28457
spec 13104 57 13105
spec 28458 1 28459
spec 28454 1 28460
subst 28432 28434 977 28451 28461
= 976 6026
subst 28463 939 939 7402 28399
subst 28432 976 976 28400 28464
subst 28432 976 977 28462 28465
mp 978 28431 28466
intro 28467
= 974 0
* 232 972
+ 28470 5995
= 28471 0
= 28471 6009
= 28470 539
refl 28470
law 28475
subst 28474 972 699 2087 28476
refl 28471
law 28478
subst 28473 28470 751 28477 28479
subst 28472 9740 752 9744 28480
subst 28472 752 752 9739 28481
+ 547 5781
+ 28470 5
= 28483 28484
+ 6051 5781
+ 28470 11
= 28486 28487
all 28488
spec 6061 693 6062
spec 28489 1 28490
spec 28485 1 28491
subst 28469 28471 752 28482 28492
subst 18289 741 741 2701 18291
= 974 18293
subst 28495 547 547 2198 18291
subst 28469 974 974 28494 28496
subst 28469 974 752 28493 28497
mp 975 28468 28498
intro 28499
= 972 0
+ 6076 693
= 28502 0
+ 6080 545
= 28504 0
= 28504 4030
refl 28504
law 28507
subst 28506 6080 564 6097 28508
subst 28505 7571 7551 7575 28509
subst 28505 7551 699 7570 28510
spec 6105 57 6120
subst 28503 28504 699 28511 28512
= 28502 6123
refl 28502
law 28515
subst 28514 693 693 2686 28516
= 972 9525
refl 972
law 28519
subst 28518 57 6076 6146 28520
subst 28501 28502 28502 28517 28521
subst 28501 28502 699 28513 28522
mp 973 28500 28523
intro 28524
= 970 0
* 232 563
+ 28527 2185
= 28528 0
+ 568 547
= 28530 0
= 968 2145
refl 968
law 28533
subst 28532 547 547 2198 28534
= 28530 6026
refl 28530
law 28537
subst 28536 568 569 20929 28538
subst 28531 968 968 28535 28539
subst 28531 968 741 2087 28540
+ 568 2185
= 28542 6047
refl 28542
law 28544
subst 28543 2185 547 2186 28545
= 28528 6181
= 28527 539
refl 28527
law 28549
subst 28548 563 565 2087 28550
refl 28528
law 28552
subst 28547 28527 568 28551 28553
subst 28529 28542 28530 28546 28554
subst 28529 28530 741 28541 28555
* 547 6086
+ 28527 2098
= 28557 28558
spec 6200 561 6201
spec 28559 57 28560
subst 28526 28528 741 28556 28561
subst 2678 693 693 2686 2691
subst 28526 970 741 28562 28563
mp 971 28525 28564
intro 28565
= 968 0
+ 5775 5995
= 28568 0
= 28568 6009
refl 28568
law 28571
subst 28570 5775 740 5792 28572
subst 28569 13120 741 13124 28573
subst 28569 741 741 7844 28574
spec 5800 1 5815
subst 28567 28568 741 28575 28576
= 968 6026
subst 28578 569 569 2243 28534
subst 28567 968 968 28535 28579
subst 28567 968 741 28577 28580
mp 969 28566 28581
intro 28582
= 966 0
* 232 964
+ 28585 5776
= 28586 0
= 28586 5787
= 28585 539
refl 28585
law 28590
subst 28589 964 617 2087 28591
refl 28586
law 28593
subst 28588 28585 620 28592 28594
subst 28587 23474 621 23478 28595
subst 28587 621 621 20283 28596
+ 960 6047
+ 28585 5
= 28598 28599
+ 22304 6047
+ 28585 11
= 28601 28602
all 28603
spec 22315 565 22316
spec 28604 1 28605
spec 28600 57 28606
subst 28584 28586 621 28597 28607
= 966 18198
refl 966
law 28610
subst 28609 735 735 2464 28611
= 966 5373
subst 28613 960 960 22245 28611
subst 28584 966 966 28612 28614
subst 28584 966 621 28608 28615
mp 967 28583 28616
intro 28617
= 964 0
+ 16238 5995
= 28620 0
= 28620 6009
refl 28620
law 28623
subst 28622 16238 616 16245 28624
subst 28621 23505 617 23509 28625
subst 28621 617 617 23504 28626
spec 16253 1 16268
subst 28619 28620 617 28627 28628
= 964 14657
refl 964
law 28631
subst 28630 565 565 2228 28632
= 964 6128
subst 28634 956 956 16204 28632
subst 28619 964 964 28633 28635
subst 28619 964 617 28629 28636
mp 965 28618 28637
intro 28638
= 962 0
+ 16620 5995
= 28641 0
= 28641 6009
refl 28641
law 28644
subst 28643 16620 612 16627 28645
subst 28642 28169 613 28173 28646
subst 28642 613 613 28168 28647
+ 808 5870
+ 16620 5
= 28649 28650
spec 16639 1 16640
spec 28651 1 28652
subst 28640 28641 613 28648 28653
= 962 11996
refl 962
law 28656
subst 28655 561 561 2213 28657
= 962 7042
subst 28659 808 808 12005 28657
subst 28640 962 962 28658 28660
subst 28640 962 613 28654 28661
mp 963 28639 28662
intro 28663
= 958 0
* 232 955
* 757 1
+ 28666 28667
= 28668 0
+ 959 28667
= 28670 22253
spec 52 757 2087
refl 28670
law 28673
subst 28671 28667 1 28672 28674
+ 0 28667
= 28668 28676
= 28666 539
refl 28666
law 28679
subst 28678 955 956 2087 28680
refl 28668
law 28682
subst 28677 28666 959 28681 28683
subst 28669 28670 960 28675 28684
subst 28669 960 960 26705 28685
* 757 5953
+ 28666 18206
= 28687 28688
* 757 551
* 757 8
* 232 28691
+ 28692 18206
= 28690 28693
all 28694
spec 557 757 2087
spec 28695 710 28696
spec 28689 1 28697
subst 28665 28668 960 28686 28698
subst 18207 939 939 7402 18220
subst 28665 958 960 28699 28700
mp 961 28664 28701
intro 28702
= 955 0
* 232 953
+ 28705 28667
= 28706 0
+ 813 28667
= 28708 16212
refl 28708
law 28710
subst 28709 28667 1 28672 28711
= 28706 28676
= 28705 539
refl 28705
law 28715
subst 28714 953 808 2087 28716
refl 28706
law 28718
subst 28713 28705 813 28717 28719
subst 28707 28708 956 28712 28720
subst 28707 956 956 22381 28721
* 757 4025
+ 28705 18206
= 28723 28724
spec 28695 657 28696
spec 28725 1 28726
subst 28704 28706 956 28722 28727
= 955 18206
refl 955
law 28730
subst 28729 710 710 6000 28731
subst 28704 955 956 28728 28732
mp 957 28703 28733
intro 28734
= 953 0
* 232 951
+ 28737 28667
= 28738 0
+ 807 28667
= 28740 12013
refl 28740
law 28742
subst 28741 28667 1 28672 28743
= 28738 28676
= 28737 539
refl 28737
law 28747
subst 28746 951 804 2087 28748
refl 28738
law 28750
subst 28745 28737 807 28749 28751
subst 28739 28740 808 28744 28752
subst 28739 808 808 21654 28753
* 757 6967
+ 28737 18206
= 28755 28756
spec 28695 642 28696
spec 28757 1 28758
subst 28736 28738 808 28754 28759
= 953 18206
refl 953
law 28762
subst 28761 657 657 6794 28763
subst 28736 953 808 28760 28764
mp 954 28735 28765
intro 28766
= 951 0
* 757 57
* 232 28769
+ 28770 28769
= 28771 0
+ 947 757
= 28773 0
= 949 7285
refl 949
law 28776
subst 28775 757 757 7447 28777
+ 0 757
= 28773 28779
refl 28773
law 28781
subst 28780 947 948 7298 28782
subst 28774 949 949 28778 28783
subst 28774 949 804 2087 28784
+ 947 28769
= 28786 7305
spec 59 757 2087
refl 28786
law 28789
subst 28787 28769 757 28788 28790
+ 0 28769
= 28771 28792
= 28770 539
refl 28770
law 28795
subst 28794 28769 757 28788 28796
refl 28771
law 28798
subst 28793 28770 947 28797 28799
subst 28772 28786 28773 28791 28800
subst 28772 28773 804 28785 28801
* 757 3121
+ 28770 18206
= 28803 28804
spec 28695 57 28696
spec 28805 57 28806
subst 28768 28771 804 28802 28807
= 951 18206
refl 951
law 28810
subst 28809 642 642 4063 28811
subst 28768 951 804 28808 28812
mp 952 28767 28813
intro 28814
= 949 0
* 232 945
+ 28817 5776
= 28818 0
= 28818 5787
= 28817 539
refl 28817
law 28822
subst 28821 945 797 2087 28823
refl 28818
law 28825
subst 28820 28817 800 28824 28826
subst 28819 24945 804 24950 28827
subst 28819 804 804 24944 28828
+ 948 5292
+ 28817 5
= 28830 28831
+ 7369 5292
+ 28817 11
= 28833 28834
all 28835
spec 7380 699 7381
spec 28836 1 28837
spec 28832 57 28838
subst 28816 28818 804 28829 28839
= 949 28779
subst 28841 948 948 7297 28777
subst 28816 949 949 28778 28842
subst 28816 949 804 28840 28843
mp 950 28815 28844
intro 28845
= 945 0
+ 28361 3178
= 28848 0
= 28848 6091
refl 28848
law 28851
subst 28850 28361 793 28368 28852
subst 28849 26220 797 26224 28853
subst 28849 797 797 24983 28854
+ 757 5914
+ 28361 300
= 28856 28857
spec 28380 57 28381
spec 28858 1 28859
subst 28847 28848 797 28855 28860
= 945 7440
refl 945
law 28863
subst 28862 699 699 5908 28864
= 945 16431
subst 28866 757 757 7447 28864
subst 28847 945 945 28865 28867
subst 28847 945 797 28861 28868
mp 946 28846 28869
intro 28870
= 943 0
+ 12785 5776
= 28873 0
= 28873 5787
refl 28873
law 28876
subst 28875 12785 720 12813 28877
subst 28874 25582 726 25586 28878
subst 28874 726 726 16662 28879
+ 699 5870
+ 12785 5
= 28881 28882
spec 12825 1 12826
spec 28883 57 28884
subst 28872 28873 726 28880 28885
= 943 5841
subst 28887 699 699 5908 21161
subst 28872 943 943 21162 28888
subst 28872 943 726 28886 28889
mp 944 28871 28890
intro 28891
= 941 0
+ 21850 3178
= 28894 0
+ 656 3178
= 28896 6967
refl 28896
law 28898
subst 28897 3178 57 3182 28899
= 28894 6091
refl 28894
law 28902
subst 28901 21850 656 21864 28903
subst 28895 28896 662 28900 28904
subst 28895 662 662 21854 28905
spec 25868 1 25869
subst 28893 28894 662 28906 28907
= 941 3033
refl 941
law 28910
subst 28909 547 547 2198 28911
= 941 6026
subst 28913 651 651 5837 28911
subst 28893 941 941 28912 28914
subst 28893 941 662 28908 28915
mp 942 28892 28916
intro 28917
= 937 0
+ 28392 11548
= 28920 0
+ 938 11548
= 28922 5953
refl 28922
law 28924
subst 28923 11548 1 11567 28925
= 28920 11571
refl 28920
law 28928
subst 28927 28392 938 28416 28929
subst 28921 28922 939 28926 28930
subst 28921 939 939 23963 28931
spec 28424 1 28425
subst 28919 28920 939 28932 28933
subst 14206 710 710 6000 14208
subst 28919 937 939 28934 28935
mp 940 28918 28936
intro 28937
= 935 0
+ 27103 11548
= 28940 0
+ 709 11548
= 28942 4025
refl 28942
law 28944
subst 28943 11548 1 11567 28945
= 28940 11571
refl 28940
law 28948
subst 28947 27103 709 27127 28949
subst 28941 28942 710 28946 28950
subst 28941 710 710 21439 28951
spec 27135 1 27136
subst 28939 28940 710 28952 28953
subst 6766 657 657 6794 6799
subst 28939 935 710 28954 28955
mp 936 28938 28956
intro 28957
= 933 0
* 232 2185
+ 28960 2185
= 28961 0
+ 560 547
= 28963 0
= 931 2167
refl 931
law 28966
subst 28965 547 547 2198 28967
= 28963 6026
spec 3 560 2087
subst 22181 561 560 28970 2213
refl 28963
law 28972
subst 28969 560 561 28971 28973
subst 28964 931 931 28968 28974
subst 28964 931 657 2087 28975
+ 560 2185
= 28977 5870
refl 28977
law 28979
subst 28978 2185 547 2186 28980
= 28961 6181
= 28960 539
refl 28960
law 28984
subst 28983 2185 547 2186 28985
refl 28961
law 28987
subst 28982 28960 560 28986 28988
subst 28962 28977 28963 28981 28989
subst 28962 28963 657 28976 28990
* 547 3121
+ 28960 2098
= 28992 28993
spec 6200 57 6201
spec 28994 57 28995
subst 28959 28961 657 28991 28996
subst 6777 642 642 4063 6784
subst 28959 933 657 28997 28998
mp 934 28958 28999
intro 29000
= 931 0
+ 21850 5995
= 29003 0
= 29003 6009
refl 29003
law 29006
subst 29005 21850 656 21864 29007
subst 29004 16512 657 16516 29008
subst 29004 657 657 16511 29009
spec 21872 1 21878
subst 29002 29003 657 29010 29011
= 931 6026
subst 29013 561 561 2213 28967
subst 29002 931 931 28968 29014
subst 29002 931 657 29012 29015
mp 932 29001 29016
intro 29017
= 929 0
+ 5264 5776
= 29020 0
= 29020 5787
refl 29020
law 29023
subst 29022 5264 751 5301 29024
subst 29021 7506 757 7510 29025
subst 29021 757 757 7505 29026
spec 9753 57 9754
subst 29019 29020 757 29027 29028
= 929 2671
refl 929
law 29031
subst 29030 642 642 4063 29032
= 929 4067
subst 29034 741 741 2701 29032
subst 29019 929 929 29033 29035
subst 29019 929 757 29029 29036
mp 930 29018 29037
intro 29038
= 927 0
* 232 925
+ 29041 5776
= 29042 0
= 29042 5787
= 29041 539
refl 29041
law 29046
subst 29045 925 617 2087 29047
refl 29042
law 29049
subst 29044 29041 620 29048 29050
subst 29043 23474 621 23478 29051
subst 29043 621 621 20283 29052
+ 827 4009
+ 29041 5
= 29054 29055
+ 23009 4009
+ 29041 11
= 29057 29058
all 29059
spec 23020 662 23021
spec 29060 1 29061
spec 29056 57 29062
subst 29040 29042 621 29053 29063
= 927 18040
refl 927
law 29066
subst 29065 726 726 9203 29067
= 927 25288
subst 29069 827 827 22951 29067
subst 29040 927 927 29068 29070
subst 29040 927 621 29064 29071
mp 928 29039 29072
intro 29073
= 925 0
+ 23607 545
= 29076 0
= 29076 4030
refl 29076
law 29079
subst 29078 23607 589 23619 29080
subst 29077 24666 24652 24670 29081
subst 29077 24652 617 24665 29082
+ 814 6967
+ 23607 300
= 29084 29085
spec 23631 57 23632
spec 29086 57 29087
subst 29075 29076 617 29083 29088
= 925 15087
refl 925
law 29091
subst 29090 662 662 7288 29092
= 925 7292
subst 29094 814 814 16434 29092
subst 29075 925 925 29093 29095
subst 29075 925 617 29089 29096
mp 926 29074 29097
intro 29098
= 923 0
+ 23083 5776
= 29101 0
+ 580 5776
= 29103 12180
refl 29103
law 29105
subst 29104 5776 57 5783 29106
= 29101 5787
refl 29101
law 29109
subst 29108 23083 580 23096 29110
subst 29102 29103 584 29107 29111
subst 29102 584 584 25965 29112
spec 23104 57 23110
subst 29100 29101 584 29113 29114
= 923 4067
subst 29116 808 808 12005 20468
subst 29100 923 923 20469 29117
subst 29100 923 584 29115 29118
mp 924 29099 29119
intro 29120
= 921 0
+ 804 6076
= 29123 0
+ 797 1
* 232 29125
+ 29126 545
= 29127 0
+ 800 232
= 29129 0
+ 12086 1
= 29131 0
subst 11652 577 577 9483 9483
= 577 11661
subst 29134 1 1 2135 9483
= 29131 2
refl 29131
law 29137
subst 29136 12086 576 12117 29138
subst 29132 577 577 29135 29139
subst 29132 577 577 29133 29140
spec 543 797 2087
subst 29130 29131 577 29141 29142
+ 800 545
= 29144 24946
refl 29144
law 29146
subst 29145 545 232 3327 29147
= 29127 4030
= 29126 539
spec 3 797 2087
refl 29126
law 29152
subst 29150 29125 797 29151 29153
refl 29127
law 29155
subst 29149 29126 800 29154 29156
subst 29128 29144 29129 29148 29157
subst 29128 29129 577 29143 29158
+ 804 7777
+ 29126 300
= 29160 29161
+ 12126 7777
+ 29126 11
= 29163 29164
all 29165
spec 12137 1 12138
spec 29166 57 29167
spec 29162 57 29168
subst 29124 29127 577 29159 29169
= 921 12143
refl 921
law 29172
subst 29171 57 6076 6146 29173
= 921 524
subst 29175 804 804 12150 29173
subst 29122 921 29123 29174 29176
subst 29122 29123 577 29170 29177
mp 922 29121 29178
intro 29179
= 919 0
* 232 907
* 763 57
+ 29182 29183
= 29184 0
+ 915 763
= 29186 0
+ 916 0
= 917 29188
refl 917
law 29190
subst 29189 763 763 5274 29191
+ 0 763
= 29186 29193
= 0 916
spec 3 915 2087
refl 916
law 29197
subst 29195 916 915 29196 29198
refl 29186
law 29200
subst 29194 915 916 29199 29201
subst 29187 917 917 29192 29202
subst 29187 917 827 2087 29203
+ 915 29183
+ 915 0
= 29205 29206
spec 59 763 2087
refl 29205
law 29209
subst 29207 29183 763 29208 29210
+ 0 29183
= 29184 29212
= 29182 539
refl 29182
law 29215
subst 29214 907 905 2087 29216
refl 29184
law 29218
subst 29213 29182 915 29217 29219
subst 29185 29205 29186 29211 29220
subst 29185 29186 827 29204 29221
* 763 5276
+ 29182 18048
= 29223 29224
* 763 551
* 763 8
* 232 29227
+ 29228 18048
= 29226 29229
all 29230
spec 557 763 2087
spec 29231 704 29232
spec 29225 57 29233
subst 29181 29184 827 29222 29234
subst 18049 768 768 8760 18051
subst 29181 919 827 29235 29236
mp 920 29180 29237
intro 29238
= 917 0
* 232 913
+ 29241 5995
= 29242 0
subst 22948 827 827 22951 22951
+ 826 5995
= 29245 22959
refl 29245
law 29247
subst 29246 5995 1 6005 29248
= 29242 6009
= 29241 539
refl 29241
law 29252
subst 29251 913 814 2087 29253
refl 29242
law 29255
subst 29250 29241 826 29254 29256
subst 29243 29245 827 29249 29257
subst 29243 827 827 29244 29258
+ 916 5276
+ 29241 5
= 29260 29261
+ 915 8
+ 29263 5276
+ 29241 11
= 29264 29265
all 29266
+ 29263 529
+ 905 20
* 232 29269
+ 29270 11
= 29268 29271
all 29272
all 29273
spec 537 905 2087
spec 29274 704 29275
spec 29267 1 29276
spec 29262 1 29277
subst 29240 29242 827 29259 29278
= 917 29193
subst 29280 916 916 29198 29191
subst 29240 917 917 29192 29281
subst 29240 917 827 29279 29282
mp 918 29239 29283
intro 29284
= 913 0
* 232 911
+ 29287 5776
= 29288 0
= 0 814
subst 29290 814 814 16434 16434
+ 813 5776
= 29292 16212
refl 29292
law 29294
subst 29293 5776 57 5783 29295
= 29288 5787
= 29287 539
refl 29287
law 29299
subst 29298 911 808 2087 29300
refl 29288
law 29302
subst 29297 29287 813 29301 29303
subst 29289 29292 814 29296 29304
subst 29289 814 814 29291 29305
+ 905 5914
+ 29287 5
= 29307 29308
+ 904 8
+ 29310 5914
+ 29287 11
= 29311 29312
all 29313
+ 29310 529
+ 899 20
* 232 29316
+ 29317 11
= 29315 29318
all 29319
all 29320
spec 537 899 2087
spec 29321 651 29322
spec 29314 1 29323
spec 29309 57 29324
subst 29286 29288 814 29306 29325
= 913 7654
subst 29327 905 905 23138 23132
subst 29286 913 913 23133 29328
subst 29286 913 814 29326 29329
mp 914 29285 29330
intro 29331
= 911 0
* 232 909
+ 29334 545
= 29335 0
* 232 801
+ 29337 232
= 29338 0
* 232 803
+ 29340 1
= 29341 0
= 808 12013
subst 29343 1 1 2135 12005
= 29341 2
= 29340 539
refl 29340
law 29347
subst 29346 803 804 2087 29348
refl 29341
law 29350
subst 29345 29340 807 29349 29351
subst 29342 808 808 29344 29352
subst 29342 808 808 23740 29353
spec 543 801 2087
subst 29339 29341 808 29354 29355
+ 29337 545
+ 29337 0
= 29357 29358
refl 29357
law 29360
subst 29359 545 232 3327 29361
= 29335 4030
= 29334 539
refl 29334
law 29365
subst 29364 909 801 2087 29366
refl 29335
law 29368
subst 29363 29334 29337 29367 29369
subst 29336 29357 29338 29362 29370
subst 29336 29338 808 29356 29371
+ 899 5870
+ 29334 300
= 29373 29374
+ 23759 5870
+ 29334 11
= 29376 29377
all 29378
spec 23770 547 23771
spec 29379 57 29380
spec 29375 57 29381
subst 29333 29335 808 29372 29382
+ 899 0
= 911 29384
refl 911
law 29386
subst 29385 651 651 5837 29387
= 911 5841
refl 899
law 29390
subst 29389 899 899 29391 29387
subst 29333 911 911 29388 29392
subst 29333 911 808 29383 29393
mp 912 29332 29394
intro 29395
= 909 0
+ 25390 5995
= 29398 0
= 0 801
refl 801
law 29401
subst 29400 801 801 29402 29402
+ 800 5995
= 29404 24946
refl 29404
law 29406
subst 29405 5995 1 6005 29407
= 29398 6009
refl 29398
law 29410
subst 29409 25390 800 25397 29411
subst 29399 29404 801 29408 29412
subst 29399 801 801 29403 29413
spec 25405 1 25411
subst 29397 29398 801 29414 29415
= 909 11818
refl 909
law 29418
subst 29417 547 547 2198 29419
= 909 6026
subst 29421 895 895 11827 29419
subst 29397 909 909 29420 29422
subst 29397 909 801 29416 29423
mp 910 29396 29424
intro 29425
= 907 0
* 232 886
+ 29428 29183
= 29429 0
+ 901 763
= 29431 0
+ 902 0
= 903 29433
refl 903
law 29435
subst 29434 763 763 5274 29436
= 29431 29193
= 0 902
spec 3 901 2087
refl 902
law 29441
subst 29439 902 901 29440 29442
refl 29431
law 29444
subst 29438 901 902 29443 29445
subst 29432 903 903 29437 29446
subst 29432 903 905 2087 29447
+ 901 29183
+ 901 0
= 29449 29450
refl 29449
law 29452
subst 29451 29183 763 29208 29453
= 29429 29212
= 29428 539
refl 29428
law 29457
subst 29456 886 884 2087 29458
refl 29429
law 29460
subst 29455 29428 901 29459 29461
subst 29430 29449 29431 29454 29462
subst 29430 29431 905 29448 29463
* 763 5914
+ 29428 18048
= 29465 29466
spec 29231 651 29232
spec 29467 57 29468
subst 29427 29429 905 29464 29469
= 907 18048
refl 907
law 29472
subst 29471 704 704 4070 29473
subst 29427 907 905 29470 29474
mp 908 29426 29475
intro 29476
= 903 0
* 232 897
+ 29479 5995
= 29480 0
subst 23135 905 905 23138 23138
+ 904 5995
= 29483 23146
refl 29483
law 29485
subst 29484 5995 1 6005 29486
= 29480 6009
= 29479 539
refl 29479
law 29490
subst 29489 897 899 2087 29491
refl 29480
law 29493
subst 29488 29479 904 29492 29494
subst 29481 29483 905 29487 29495
subst 29481 905 905 29482 29496
+ 902 5276
+ 29479 5
= 29498 29499
+ 901 8
+ 29501 5276
+ 29479 11
= 29502 29503
all 29504
+ 29501 529
+ 884 20
* 232 29507
+ 29508 11
= 29506 29509
all 29510
all 29511
spec 537 884 2087
spec 29512 704 29513
spec 29505 1 29514
spec 29500 1 29515
subst 29478 29480 905 29497 29516
= 903 29193
subst 29518 902 902 29442 29436
subst 29478 903 903 29437 29519
subst 29478 903 905 29517 29520
mp 906 29477 29521
intro 29522
= 897 0
* 232 893
+ 29525 5776
= 29526 0
= 0 899
subst 29528 899 899 29391 29391
+ 898 5776
= 29530 21328
refl 29530
law 29532
subst 29531 5776 57 5783 29533
= 29526 5787
= 29525 539
refl 29525
law 29537
subst 29536 893 895 2087 29538
refl 29526
law 29540
subst 29535 29525 898 29539 29541
subst 29527 29530 899 29534 29542
subst 29527 899 899 29529 29543
+ 884 5914
+ 29525 5
= 29545 29546
+ 883 8
+ 29548 5914
+ 29525 11
= 29549 29550
all 29551
+ 29548 529
+ 878 20
* 232 29554
+ 29555 11
= 29553 29556
all 29557
all 29558
spec 537 878 2087
spec 29559 651 29560
spec 29552 1 29561
spec 29547 57 29562
subst 29524 29526 899 29544 29563
= 897 7654
subst 29565 884 884 23186 23180
subst 29524 897 897 23181 29566
subst 29524 897 899 29564 29567
mp 900 29523 29568
intro 29569
= 893 0
* 232 888
+ 29572 545
= 29573 0
+ 1116 232
= 29575 0
* 232 891
+ 29577 1
= 29578 0
= 895 11835
subst 29580 1 1 2135 11827
= 29578 2
= 29577 539
refl 29577
law 29584
subst 29583 891 794 2087 29585
refl 29578
law 29587
subst 29582 29577 894 29586 29588
subst 29579 895 895 29581 29589
subst 29579 895 895 23879 29590
spec 543 889 2087
subst 29576 29578 895 29591 29592
+ 1116 545
= 29594 26354
refl 29594
law 29596
subst 29595 545 232 3327 29597
= 29573 4030
= 29572 539
refl 29572
law 29601
subst 29600 888 889 2087 29602
refl 29573
law 29604
subst 29599 29572 1116 29603 29605
subst 29574 29594 29575 29598 29606
subst 29574 29575 895 29593 29607
+ 878 5870
+ 29572 300
= 29609 29610
+ 26883 5870
+ 29572 11
= 29612 29613
all 29614
spec 26894 547 26895
spec 29615 57 29616
spec 29611 57 29617
subst 29571 29573 895 29608 29618
+ 878 0
= 893 29620
refl 893
law 29622
subst 29621 651 651 5837 29623
= 893 5841
refl 878
law 29626
subst 29625 878 878 29627 29623
subst 29571 893 893 29624 29628
subst 29571 893 895 29619 29629
mp 896 29570 29630
intro 29631
= 891 0
+ 889 6076
= 29634 0
+ 16280 545
= 29636 0
+ 777 232
= 29638 0
+ 24979 1
= 29640 0
= 794 9089
subst 29642 1 1 2135 9081
= 29640 2
refl 29640
law 29645
subst 29644 24979 793 24993 29646
subst 29641 794 794 29643 29647
subst 29641 794 794 23925 29648
spec 543 721 2087
subst 29639 29640 794 29649 29650
+ 777 545
= 29652 9345
refl 29652
law 29654
subst 29653 545 232 3327 29655
= 29636 4030
refl 29636
law 29658
subst 29657 16280 777 16294 29659
subst 29637 29652 29638 29656 29660
subst 29637 29638 794 29651 29661
+ 889 7777
+ 16280 300
= 29663 29664
spec 16306 57 16307
spec 29665 57 29666
subst 29635 29636 794 29662 29667
= 891 26237
refl 891
law 29670
subst 29669 57 6076 6146 29671
= 891 524
subst 29673 889 889 15303 29671
subst 29633 891 29634 29672 29674
subst 29633 29634 794 29668 29675
mp 892 29632 29676
intro 29677
= 888 0
+ 27848 3178
= 29680 0
= 29680 6091
refl 29680
law 29683
subst 29682 27848 777 27858 29684
subst 29681 26406 889 26410 29685
subst 29681 889 889 16284 29686
+ 874 3121
+ 27848 300
= 29688 29689
+ 24409 3121
+ 27848 11
= 29691 29692
all 29693
spec 24420 57 24421
spec 29694 57 29695
spec 29690 1 29696
subst 29679 29680 889 29687 29697
= 888 26931
refl 888
law 29700
subst 29699 547 547 2198 29701
= 888 6026
subst 29703 874 874 11085 29701
subst 29679 888 888 29702 29704
subst 29679 888 889 29698 29705
mp 890 29678 29706
intro 29707
= 886 0
* 232 868
+ 29710 29183
= 29711 0
+ 880 763
= 29713 0
+ 881 0
= 882 29715
refl 882
law 29717
subst 29716 763 763 5274 29718
= 29713 29193
= 0 881
spec 3 880 2087
refl 881
law 29723
subst 29721 881 880 29722 29724
refl 29713
law 29726
subst 29720 880 881 29725 29727
subst 29714 882 882 29719 29728
subst 29714 882 884 2087 29729
+ 880 29183
+ 880 0
= 29731 29732
refl 29731
law 29734
subst 29733 29183 763 29208 29735
= 29711 29212
= 29710 539
refl 29710
law 29739
subst 29738 868 870 2087 29740
refl 29711
law 29742
subst 29737 29710 880 29741 29743
subst 29712 29731 29713 29736 29744
subst 29712 29713 884 29730 29745
* 763 5870
+ 29710 18048
= 29747 29748
spec 29231 547 29232
spec 29749 57 29750
subst 29709 29711 884 29746 29751
= 886 18048
refl 886
law 29754
subst 29753 651 651 5837 29755
subst 29709 886 884 29752 29756
mp 887 29708 29757
intro 29758
= 882 0
* 232 876
+ 29761 5995
= 29762 0
subst 23183 884 884 23186 23186
+ 883 5995
= 29765 23194
refl 29765
law 29767
subst 29766 5995 1 6005 29768
= 29762 6009
= 29761 539
refl 29761
law 29772
subst 29771 876 878 2087 29773
refl 29762
law 29775
subst 29770 29761 883 29774 29776
subst 29763 29765 884 29769 29777
subst 29763 884 884 29764 29778
+ 881 5276
+ 29761 5
= 29780 29781
+ 880 8
+ 29783 5276
+ 29761 11
= 29784 29785
all 29786
+ 29783 529
+ 870 20
* 232 29789
+ 29790 11
= 29788 29791
all 29792
all 29793
spec 537 870 2087
spec 29794 704 29795
spec 29787 1 29796
spec 29782 1 29797
subst 29760 29762 884 29779 29798
= 882 29193
subst 29800 881 881 29724 29718
subst 29760 882 882 29719 29801
subst 29760 882 884 29799 29802
mp 885 29759 29803
intro 29804
= 876 0
* 232 872
+ 29807 5776
= 29808 0
= 0 878
subst 29810 878 878 29627 29627
+ 877 5776
= 29812 22448
refl 29812
law 29814
subst 29813 5776 57 5783 29815
= 29808 5787
= 29807 539
refl 29807
law 29819
subst 29818 872 874 2087 29820
refl 29808
law 29822
subst 29817 29807 877 29821 29823
subst 29809 29812 878 29816 29824
subst 29809 878 878 29811 29825
+ 870 5914
+ 29807 5
= 29827 29828
+ 11520 5914
+ 29807 11
= 29830 29831
all 29832
spec 11531 651 11532
spec 29833 1 29834
spec 29829 57 29835
subst 29806 29808 878 29826 29836
= 876 7654
subst 29838 870 870 11540 23230
subst 29806 876 876 23231 29839
subst 29806 876 878 29837 29840
mp 879 29805 29841
intro 29842
= 872 0
* 232 774
+ 29845 5776
= 29846 0
= 29846 5787
= 29845 539
refl 29845
law 29850
subst 29849 774 715 2087 29851
refl 29846
law 29853
subst 29848 29845 873 29852 29854
subst 29847 27050 874 27054 29855
subst 29847 874 874 27049 29856
+ 763 5870
+ 29845 5
= 29858 29859
+ 12761 5870
+ 29845 11
= 29861 29862
all 29863
spec 12772 547 12773
spec 29864 1 29865
spec 29860 57 29866
subst 29844 29846 874 29857 29867
= 872 8711
refl 872
law 29870
subst 29869 651 651 5837 29871
= 872 5841
subst 29873 763 763 5274 29871
subst 29844 872 872 29872 29874
subst 29844 872 874 29868 29875
mp 875 29843 29876
intro 29877
= 868 0
* 232 29183
* 763 1
+ 29880 29881
= 29882 0
+ 869 29881
= 29884 11357
spec 52 763 2087
refl 29884
law 29887
subst 29885 29881 1 29886 29888
+ 0 29881
= 29882 29890
= 29880 539
refl 29880
law 29893
subst 29892 29183 763 29208 29894
refl 29882
law 29896
subst 29891 29880 869 29895 29897
subst 29883 29884 870 29889 29898
subst 29883 870 870 11564 29899
* 763 3121
+ 29880 18048
= 29901 29902
spec 29231 57 29232
spec 29903 1 29904
subst 29879 29882 870 29900 29905
= 868 18048
refl 868
law 29908
subst 29907 547 547 2198 29909
subst 29879 868 870 29906 29910
mp 871 29878 29911
intro 29912
= 866 0
+ 24529 2185
= 29915 0
+ 751 547
= 29917 0
= 864 5410
refl 864
law 29920
subst 29919 547 547 2198 29921
= 29917 6026
refl 29917
law 29924
subst 29923 751 752 5847 29925
subst 29918 864 864 29922 29926
subst 29918 864 763 2087 29927
+ 751 2185
= 29929 5292
refl 29929
law 29931
subst 29930 2185 547 2186 29932
= 29915 6181
refl 29915
law 29935
subst 29934 24529 751 24544 29936
subst 29916 29929 29917 29933 29937
subst 29916 29917 763 29928 29938
spec 24552 57 24553
subst 29914 29915 763 29939 29940
subst 8718 704 704 4070 8750
subst 29914 866 763 29941 29942
mp 867 29913 29943
intro 29944
= 864 0
+ 5269 5995
= 29947 0
+ 762 5995
= 29949 5276
refl 29949
law 29951
subst 29950 5995 1 6005 29952
= 29947 6009
refl 29947
law 29955
subst 29954 5269 762 5283 29956
subst 29948 29949 763 29953 29957
subst 29948 763 763 5275 29958
+ 752 3121
+ 5269 5
= 29960 29961
spec 7435 1 7436
spec 29962 1 29963
subst 29946 29947 763 29959 29964
= 864 6026
subst 29966 752 752 5846 29921
subst 29946 864 864 29922 29967
subst 29946 864 763 29965 29968
mp 865 29945 29969
intro 29970
= 862 0
* 232 559
+ 29973 2185
= 29974 0
+ 564 547
= 29976 0
= 860 2156
refl 860
law 29979
subst 29978 547 547 2198 29980
= 29976 6026
refl 29976
law 29983
subst 29982 564 565 20966 29984
subst 29977 860 860 29981 29985
subst 29977 860 699 2087 29986
+ 564 2185
= 29988 6086
refl 29988
law 29990
subst 29989 2185 547 2186 29991
= 29974 6181
= 29973 539
refl 29973
law 29995
subst 29994 559 561 2087 29996
refl 29974
law 29998
subst 29993 29973 564 29997 29999
subst 29975 29988 29976 29992 30000
subst 29975 29976 699 29987 30001
* 547 5870
+ 29973 2098
= 30003 30004
spec 6200 547 6201
spec 30005 57 30006
subst 29972 29974 699 30002 30007
subst 8726 651 651 5837 8737
subst 29972 862 699 30008 30009
mp 863 29971 30010
intro 30011
= 860 0
+ 7553 5995
= 30014 0
= 30014 6009
refl 30014
law 30017
subst 30016 7553 698 7563 30018
subst 30015 16357 699 16361 30019
subst 30015 699 699 7556 30020
+ 565 3121
+ 7553 5
= 30022 30023
spec 7719 1 7728
spec 30024 1 30025
subst 30013 30014 699 30021 30026
= 860 6026
subst 30028 565 565 2228 29980
subst 30013 860 860 29981 30029
subst 30013 860 699 30027 30030
mp 861 30012 30031
intro 30032
* 132 0
= 30034 20
imp 30035 89
all 30036
imp 30037 89
= 30034 531
imp 30039 89
all 30040
v n5
* 30042 0
= 30043 117
imp 30044 89
all 30045
imp 30046 89
+ 132 117
+ 30048 0
= 30049 132
imp 30050 89
all 30051
imp 30052 89
= 20 1
v n6
* 30055 0
= 30056 8
imp 30057 89
all 30058
imp 30059 89
= 0 117
refl 20
law 30062
subst 30061 20 1 2087 30063
spec 92 132 2087
subst 30060 1 20 30064 30065
intro 30066
= 118 1
imp 30068 89
all 30069
imp 30070 89
spec 840 20 2087
+ 117 132
+ 30073 0
+ 1 132
= 30074 30075
imp 30076 89
all 30077
imp 30078 89
+ 132 8
+ 30080 0
+ 1 8
= 30081 30082
imp 30083 89
all 30084
imp 30085 89
= 133 1
imp 30087 89
all 30088
imp 30089 89
imp 30086 30090
+ 30042 8
+ 30092 0
= 30093 21
imp 30094 89
all 30095
imp 30096 89
+ 30042 0
= 30098 20
imp 30099 89
all 30100
imp 30101 89
imp 30097 30102
all 30103
spec 171 20 2087
spec 30104 1 30105
spec 30091 117 30106
= 30049 30075
imp 30108 89
all 30109
imp 30110 89
= 30074 30048
imp 30112 89
all 30113
imp 30114 89
+ 132 30042
+ 30116 0
+ 30042 132
= 30117 30118
imp 30119 89
all 30120
imp 30121 89
+ 30118 0
= 30123 8
imp 30124 89
all 30125
imp 30126 89
= 30117 8
imp 30128 89
all 30129
imp 30130 89
imp 30127 30131
imp 30122 30132
+ 1 117
+ 30042 30055
+ 30135 0
= 30136 20
imp 30137 89
all 30138
imp 30139 89
= 30136 8
imp 30141 89
all 30142
imp 30143 89
imp 113 30144
imp 30140 30145
all 30146
+ 20 117
spec 130 30148 2087
spec 30147 531 30149
spec 30133 30134 30150
= 30148 531
= 30073 0
imp 30153 30131
spec 115 30148 2087
spec 30154 531 30155
= 0 30048
+ 0 132
= 133 30158
spec 18 117 2087
spec 30159 20 30160
refl 531
law 30162
subst 30157 531 30148 30161 30163
mp 30152 30156 30164
mp 30115 30151 30165
= 133 30075
imp 30167 89
all 30168
imp 30169 89
= 30123 30042
imp 30171 89
all 30172
imp 30173 89
= 30098 8
imp 30175 89
all 30176
imp 30177 89
imp 30178 30127
imp 30174 30179
+ 30055 30042
+ 30181 0
= 30182 20
imp 30183 89
all 30184
imp 30185 89
= 30182 8
imp 30187 89
all 30188
imp 30189 89
imp 113 30190
imp 30186 30191
all 30192
spec 130 531 2087
spec 30193 117 30194
spec 30180 30134 30195
mp 30053 30196 2087
= 117 30134
= 132 0
imp 30199 30178
spec 115 117 2087
spec 30200 30134 30201
= 0 30075
spec 6 117 2087
refl 30134
law 30205
subst 30203 30134 117 30204 30206
mp 30198 30202 30207
mp 30170 30197 30208
mp 30111 30166 30209
mp 30079 30107 30210
mp 30071 30072 30211
mp 30054 30067 30212
intro 30213
* 30042 8
+ 30215 0
= 30216 132
imp 30217 89
all 30218
imp 30219 89
= 30049 30215
imp 30221 89
all 30222
imp 30223 89
* 30055 20
= 30123 30225
imp 30226 89
all 30227
imp 30228 89
+ 30225 0
= 30230 8
imp 30231 89
all 30232
imp 30233 89
imp 30234 30127
imp 30229 30235
spec 30193 30034 30194
spec 30236 117 30237
= 531 30034
= 30048 0
imp 30240 30127
spec 115 531 2087
spec 30241 30034 30242
= 0 30215
refl 30034
law 30245
subst 30244 30034 531 2087 30246
mp 30239 30243 30247
mp 30224 30238 30248
* 30042 20
+ 30250 0
= 30251 132
imp 30252 89
all 30253
imp 30254 89
= 30216 30250
imp 30256 89
all 30257
imp 30258 89
* 30055 117
= 30230 30260
imp 30261 89
all 30262
imp 30263 89
+ 30260 0
= 30265 8
imp 30266 89
all 30267
imp 30268 89
imp 30269 30234
imp 30264 30270
v n7
* 30272 117
+ 30273 0
= 30274 20
imp 30275 89
all 30276
imp 30277 89
= 30274 8
imp 30279 89
all 30280
imp 30281 89
imp 113 30282
imp 30278 30283
all 30284
* 132 8
spec 130 30034 2087
spec 30285 30286 30287
spec 30271 117 30288
= 30098 30042
imp 30290 89
all 30291
imp 30292 89
+ 30055 0
= 30294 30055
imp 30295 89
all 30296
imp 30297 89
* 30055 8
= 30230 30299
imp 30300 89
all 30301
imp 30302 89
imp 113 30303
imp 30298 30304
+ 30272 0
= 30306 30272
imp 30307 89
all 30308
imp 30309 89
* 30272 20
+ 30311 0
* 30272 8
= 30312 30313
imp 30314 89
all 30315
imp 30316 89
imp 113 30317
imp 30310 30318
all 30319
v n8
+ 30321 0
= 30322 117
imp 30323 89
all 30324
imp 30325 89
* 30321 20
+ 30327 0
= 30328 153
imp 30329 89
all 30330
imp 30331 89
imp 113 30332
imp 30326 30333
all 30334
all 30335
spec 162 132 2087
spec 30336 132 30337
spec 30320 0 30338
spec 30305 8 30339
spec 97 132 2087
mp 30293 30340 30341
imp 126 89
= 11 117
imp 30344 89
all 30345
imp 30346 89
imp 30343 30347
spec 211 8 2087
spec 30348 0 30349
mp 205 30350 2087
mp 209 30342 30351
mp 30259 30289 30352
= 30286 117
= 30250 0
imp 30355 30269
spec 115 30286 2087
spec 30356 117 30357
mp 30354 30358 2087
mp 30255 30353 30359
mp 30220 30249 30360
mp 30053 30214 30361
mp 30047 2087 30362
intro 30363
= 30056 132
imp 30365 89
all 30366
imp 30367 89
spec 30366 0 2087
+ 132 30043
= 30370 30048
+ 0 30299
= 30372 30158
= 30299 132
imp 30373 30374
+ 0 30311
= 30376 16
= 30311 8
imp 30377 30378
all 30379
spec 49 30043 2087
spec 30380 117 30381
spec 30375 132 30382
+ 30042 30299
= 30384 0
+ 30250 30043
+ 30260 30299
= 30387 0
* 30042 28
* 30055 140
= 30390 0
= 30390 30056
refl 30389
law 30393
subst 30392 28 8 2087 30394
subst 30391 30215 30048 2087 30395
= 0 30390
* 30055 118
+ 30260 30056
= 30398 30399
* 30272 11
* 30272 0
+ 30313 30402
= 30401 30403
all 30404
spec 80 30042 2087
spec 30405 20 30406
spec 30400 0 30407
subst 30397 30389 30386 30408 30394
subst 30388 30389 30048 30396 30409
= 30384 30372
= 0 30260
refl 30250
law 30413
subst 30412 30250 132 2087 30414
refl 30370
law 30416
subst 30411 132 30250 30415 30417
subst 30385 30386 30048 30410 30418
mp 30371 30383 30419
mp 30044 30369 30420
intro 30421
mp 30368 2087 30422
intro 30423
gen 30424
mp 112 2087 30425
intro 30426
dne 30427
mp 30047 2087 30428
intro 30429
mp 205 30364 30430
intro 30431
dne 30432
mp 30047 2087 30433
intro 30434
gen 30435
mp 30041 2087 30436
intro 30437
dne 30438
mp 30038 2087 30439
intro 30440
gen 30441
mp 845 2087 30442
intro 30443
dne 30444
intro 30445
intro 30446
gen 30447
gen 30448
gen 30449
mp 859 30033 30450
intro 30451
spec 218 1 3814
mp 839 30453 2087
spec 102 0 2087
mp 102 30454 30455
intro 30456
gen 30457
mp 841 30452 30458
intro 30459
= 834 0
* 232 832
+ 30462 5995
= 30463 0
= 30463 6009
= 30462 539
refl 30462
law 30467
subst 30466 832 704 2087 30468
refl 30463
law 30470
subst 30465 30462 762 30469 30471
subst 30464 29949 763 29953 30472
subst 30464 763 763 5275 30473
+ 569 6967
+ 30462 5
= 30475 30476
+ 5801 6967
+ 30462 11
= 30478 30479
all 30480
spec 5812 642 5813
spec 30481 1 30482
spec 30477 1 30483
subst 30461 30463 763 30474 30484
= 834 2145
refl 834
law 30487
subst 30486 657 657 6794 30488
= 834 7239
subst 30490 569 569 2243 30488
subst 30461 834 834 30489 30491
subst 30461 834 763 30485 30492
mp 835 30460 30493
intro 30494
= 832 0
+ 7553 5776
= 30497 0
= 30497 5787
refl 30497
law 30500
subst 30499 7553 698 7563 30501
subst 30498 12844 704 12848 30502
subst 30498 704 704 7700 30503
spec 30024 57 30025
subst 30496 30497 704 30504 30505
= 832 2156
refl 832
law 30508
subst 30507 642 642 4063 30509
= 832 4067
subst 30511 565 565 2228 30509
subst 30496 832 832 30510 30512
subst 30496 832 704 30506 30513
mp 833 30495 30514
intro 30515
= 830 0
* 232 816
* 768 57
+ 30518 30519
= 30520 0
+ 826 768
= 30522 0
= 828 18040
refl 828
law 30525
subst 30524 768 768 8760 30526
+ 0 768
= 30522 30528
refl 30522
law 30530
subst 30529 826 827 22952 30531
subst 30523 828 828 30527 30532
subst 30523 828 686 2087 30533
+ 826 30519
= 30535 22959
spec 59 768 2087
refl 30535
law 30538
subst 30536 30519 768 30537 30539
+ 0 30519
= 30520 30541
= 30518 539
refl 30518
law 30544
subst 30543 816 814 2087 30545
refl 30520
law 30547
subst 30542 30518 826 30546 30548
subst 30521 30535 30522 30540 30549
subst 30521 30522 686 30534 30550
* 768 5276
+ 30518 17851
= 30552 30553
* 768 551
* 768 8
* 232 30556
+ 30557 17851
= 30555 30558
all 30559
spec 557 768 2087
spec 30560 704 30561
spec 30554 57 30562
subst 30517 30520 686 30551 30563
= 830 17851
refl 830
law 30566
subst 30565 768 768 8760 30567
subst 30517 830 686 30564 30568
mp 831 30516 30569
intro 30570
= 828 0
* 232 824
+ 30573 5776
= 30574 0
= 0 686
refl 686
law 30577
subst 30576 686 686 30578 30578
+ 685 5776
+ 685 0
= 30580 30581
refl 30580
law 30583
subst 30582 5776 57 5783 30584
= 30574 5787
= 30573 539
refl 30573
law 30588
subst 30587 824 682 2087 30589
refl 30574
law 30591
subst 30586 30573 685 30590 30592
subst 30575 30580 686 30585 30593
subst 30575 686 686 30579 30594
+ 827 5276
+ 30573 5
= 30596 30597
+ 23009 5276
+ 30573 11
= 30599 30600
all 30601
spec 23020 704 23021
spec 30602 1 30603
spec 30598 57 30604
subst 30572 30574 686 30595 30605
= 828 30528
subst 30607 827 827 22951 30526
subst 30572 828 828 30527 30608
subst 30572 828 686 30606 30609
mp 829 30571 30610
intro 30611
= 824 0
+ 16403 545
= 30614 0
= 30614 4030
refl 30614
law 30617
subst 30616 16403 1488 16410 30618
subst 30615 17353 17331 17357 30619
subst 30615 17331 682 17352 30620
spec 16418 57 16424
subst 30613 30614 682 30621 30622
= 824 15087
refl 824
law 30625
subst 30624 704 704 4070 30626
= 824 7654
subst 30628 814 814 16434 30626
subst 30613 824 824 30627 30629
subst 30613 824 682 30623 30630
mp 825 30612 30631
intro 30632
= 822 0
+ 16620 5776
= 30635 0
= 30635 5787
refl 30635
law 30638
subst 30637 16620 612 16627 30639
subst 30636 16748 667 16752 30640
subst 30636 667 667 16106 30641
spec 28651 57 28652
subst 30634 30635 667 30642 30643
= 822 11996
refl 822
law 30646
subst 30645 651 651 5837 30647
= 822 5841
subst 30649 808 808 12005 30647
subst 30634 822 822 30648 30650
subst 30634 822 667 30644 30651
mp 823 30633 30652
intro 30653
= 820 0
+ 12086 3178
= 30656 0
+ 576 3178
= 30658 11661
refl 30658
law 30660
subst 30659 3178 57 3182 30661
= 30656 6091
refl 30656
law 30664
subst 30663 12086 576 12117 30665
subst 30657 30658 609 30662 30666
subst 30657 609 609 24344 30667
spec 12125 1 12140
subst 30655 30656 609 30668 30669
= 820 12143
refl 820
law 30672
subst 30671 547 547 2198 30673
= 820 6026
subst 30675 804 804 12150 30673
subst 30655 820 820 30674 30676
subst 30655 820 609 30670 30677
mp 821 30654 30678
intro 30679
= 818 0
+ 797 6076
= 30682 0
+ 726 1
* 232 30684
+ 30685 545
= 30686 0
+ 793 232
= 30688 0
+ 11910 1
= 30690 0
= 573 7053
subst 30692 1 1 2135 2258
= 30690 2
refl 30690
law 30695
subst 30694 11910 572 11924 30696
subst 30691 573 573 30693 30697
subst 30691 573 573 24390 30698
spec 543 726 2087
subst 30689 30690 573 30699 30700
+ 793 545
= 30702 9089
refl 30702
law 30704
subst 30703 545 232 3327 30705
= 30686 4030
= 30685 539
spec 3 726 2087
refl 30685
law 30710
subst 30708 30684 726 30709 30711
refl 30686
law 30713
subst 30707 30685 793 30712 30714
subst 30687 30702 30688 30706 30715
subst 30687 30688 573 30701 30716
+ 797 7777
+ 30685 300
= 30718 30719
+ 9141 7777
+ 30685 11
= 30721 30722
all 30723
spec 9152 1 9153
spec 30724 57 30725
spec 30720 57 30726
subst 30683 30686 573 30717 30727
= 818 12475
refl 818
law 30730
subst 30729 57 6076 6146 30731
= 818 524
subst 30733 797 797 12482 30731
subst 30681 818 30682 30732 30734
subst 30681 30682 573 30728 30735
mp 819 30680 30736
intro 30737
= 816 0
* 232 790
+ 30740 30519
= 30741 0
+ 810 768
= 30743 0
+ 811 0
= 812 30745
refl 812
law 30747
subst 30746 768 768 8760 30748
= 30743 30528
= 0 811
spec 3 810 2087
refl 811
law 30753
subst 30751 811 810 30752 30754
refl 30743
law 30756
subst 30750 810 811 30755 30757
subst 30744 812 812 30749 30758
subst 30744 812 814 2087 30759
+ 810 30519
+ 810 0
= 30761 30762
refl 30761
law 30764
subst 30763 30519 768 30537 30765
= 30741 30541
= 30740 539
refl 30740
law 30769
subst 30768 790 788 2087 30770
refl 30741
law 30772
subst 30767 30740 810 30771 30773
subst 30742 30761 30743 30766 30774
subst 30742 30743 814 30760 30775
* 768 5914
+ 30740 17851
= 30777 30778
spec 30560 651 30561
spec 30779 57 30780
subst 30739 30741 814 30776 30781
= 816 17851
refl 816
law 30784
subst 30783 704 704 4070 30785
subst 30739 816 814 30782 30786
mp 817 30738 30787
intro 30788
= 812 0
* 232 806
+ 30791 5776
= 30792 0
= 30792 5787
= 30791 539
refl 30791
law 30796
subst 30795 806 808 2087 30797
refl 30792
law 30799
subst 30794 30791 813 30798 30800
subst 30793 29292 814 29296 30801
subst 30793 814 814 29291 30802
+ 811 5276
+ 30791 5
= 30804 30805
+ 810 8
+ 30807 5276
+ 30791 11
= 30808 30809
all 30810
+ 30807 529
+ 788 20
* 232 30813
+ 30814 11
= 30812 30815
all 30816
all 30817
spec 537 788 2087
spec 30818 704 30819
spec 30811 1 30820
spec 30806 57 30821
subst 30790 30792 814 30803 30822
= 812 30528
subst 30824 811 811 30754 30748
subst 30790 812 812 30749 30825
subst 30790 812 814 30823 30826
mp 815 30789 30827
intro 30828
= 806 0
* 232 799
+ 30831 545
= 30832 0
= 30832 4030
= 30831 539
refl 30831
law 30836
subst 30835 799 801 2087 30837
refl 30832
law 30839
subst 30834 30831 29337 30838 30840
subst 30833 29357 29338 29362 30841
subst 30833 29338 808 29356 30842
+ 788 5914
+ 30831 300
= 30844 30845
+ 27643 5914
+ 30831 11
= 30847 30848
all 30849
spec 27654 651 27655
spec 30850 57 30851
spec 30846 57 30852
subst 30830 30832 808 30843 30853
+ 788 0
= 806 30855
refl 806
law 30857
subst 30856 704 704 4070 30858
= 806 7654
refl 788
law 30861
subst 30860 788 788 30862 30858
subst 30830 806 806 30859 30863
subst 30830 806 808 30854 30864
mp 809 30829 30865
intro 30866
= 803 0
+ 801 6076
= 30869 0
+ 29126 5776
= 30871 0
= 30871 5787
refl 30871
law 30874
subst 30873 29126 800 29154 30875
subst 30872 24945 804 24950 30876
subst 30872 804 804 24944 30877
+ 801 7777
+ 29126 5
= 30879 30880
spec 29166 1 29167
spec 30881 57 30882
subst 30870 30871 804 30878 30883
+ 801 0
= 803 30885
refl 803
law 30887
subst 30886 57 6076 6146 30888
= 803 524
subst 30890 801 801 29402 30888
subst 30868 803 30869 30889 30891
subst 30868 30869 804 30884 30892
mp 805 30867 30893
intro 30894
= 799 0
+ 27674 545
= 30897 0
+ 894 232
= 30899 0
+ 25390 1
= 30901 0
= 801 24946
subst 30903 1 1 2135 29402
= 30901 2
refl 30901
law 30906
subst 30905 25390 800 25397 30907
subst 30902 801 801 30904 30908
subst 30902 801 801 29403 30909
spec 543 794 2087
subst 30900 30901 801 30910 30911
+ 894 545
= 30913 11835
refl 30913
law 30915
subst 30914 545 232 3327 30916
= 30897 4030
refl 30897
law 30919
subst 30918 27674 894 27688 30920
subst 30898 30913 30899 30917 30921
subst 30898 30899 801 30912 30922
spec 27696 57 27702
subst 30896 30897 801 30923 30924
= 799 27705
refl 799
law 30927
subst 30926 651 651 5837 30928
= 799 5841
subst 30930 782 782 19694 30928
subst 30896 799 799 30929 30931
subst 30896 799 801 30925 30932
mp 802 30895 30933
intro 30934
= 796 0
+ 794 6076
= 30937 0
+ 30685 5776
= 30939 0
= 30939 5787
refl 30939
law 30942
subst 30941 30685 793 30712 30943
subst 30940 24984 797 24988 30944
subst 30940 797 797 24983 30945
+ 794 7777
+ 30685 5
= 30947 30948
spec 30724 1 30725
spec 30949 57 30950
subst 30938 30939 797 30946 30951
= 796 9072
refl 796
law 30954
subst 30953 57 6076 6146 30955
= 796 524
subst 30957 794 794 9081 30955
subst 30936 796 30937 30956 30958
subst 30936 30937 797 30952 30959
mp 798 30935 30960
intro 30961
= 792 0
+ 24979 5995
= 30964 0
= 30964 6009
refl 30964
law 30967
subst 30966 24979 793 24993 30968
subst 30965 23926 794 23930 30969
subst 30965 794 794 23925 30970
spec 25001 1 25007
subst 30963 30964 794 30971 30972
= 792 6026
subst 30974 778 778 9337 26601
subst 30963 792 792 26602 30975
subst 30963 792 794 30973 30976
mp 795 30962 30977
intro 30978
= 790 0
* 232 770
+ 30981 30519
= 30982 0
+ 784 768
= 30984 0
+ 785 0
= 786 30986
refl 786
law 30988
subst 30987 768 768 8760 30989
= 30984 30528
= 0 785
spec 3 784 2087
refl 785
law 30994
subst 30992 785 784 30993 30995
refl 30984
law 30997
subst 30991 784 785 30996 30998
subst 30985 786 786 30990 30999
subst 30985 786 788 2087 31000
+ 784 30519
+ 784 0
= 31002 31003
refl 31002
law 31005
subst 31004 30519 768 30537 31006
= 30982 30541
= 30981 539
refl 30981
law 31010
subst 31009 770 772 2087 31011
refl 30982
law 31013
subst 31008 30981 784 31012 31014
subst 30983 31002 30984 31007 31015
subst 30983 30984 788 31001 31016
* 768 5870
+ 30981 17851
= 31018 31019
spec 30560 547 30561
spec 31020 57 31021
subst 30980 30982 788 31017 31022
= 790 17851
refl 790
law 31025
subst 31024 651 651 5837 31026
subst 30980 790 788 31023 31027
mp 791 30979 31028
intro 31029
= 786 0
* 232 780
+ 31032 5776
= 31033 0
= 0 788
subst 31035 788 788 30862 30862
+ 787 5776
= 31037 27736
refl 31037
law 31039
subst 31038 5776 57 5783 31040
= 31033 5787
= 31032 539
refl 31032
law 31044
subst 31043 780 782 2087 31045
refl 31033
law 31047
subst 31042 31032 787 31046 31048
subst 31034 31037 788 31041 31049
subst 31034 788 788 31036 31050
+ 785 5276
+ 31032 5
= 31052 31053
+ 784 8
+ 31055 5276
+ 31032 11
= 31056 31057
all 31058
+ 31055 529
+ 772 20
* 232 31061
+ 31062 11
= 31060 31063
all 31064
all 31065
spec 537 772 2087
spec 31066 704 31067
spec 31059 1 31068
spec 31054 57 31069
subst 31031 31033 788 31051 31070
= 786 30528
subst 31072 785 785 30995 30989
subst 31031 786 786 30990 31073
subst 31031 786 788 31071 31074
mp 789 31030 31075
intro 31076
= 780 0
* 232 776
+ 31079 5776
= 31080 0
= 31080 5787
= 31079 539
refl 31079
law 31084
subst 31083 776 778 2087 31085
refl 31080
law 31087
subst 31082 31079 781 31086 31088
subst 31081 22519 782 22523 31089
subst 31081 782 782 22518 31090
+ 772 5914
+ 31079 5
= 31092 31093
+ 23320 5914
+ 31079 11
= 31095 31096
all 31097
spec 23331 651 23332
spec 31098 1 31099
spec 31094 57 31100
subst 31078 31080 782 31091 31101
= 780 19462
refl 780
law 31104
subst 31103 704 704 4070 31105
= 780 7654
subst 31107 772 772 23340 31105
subst 31078 780 780 31106 31108
subst 31078 780 782 31102 31109
mp 783 31077 31110
intro 31111
= 776 0
+ 29845 545
= 31114 0
= 31114 4030
refl 31114
law 31117
subst 31116 29845 873 29852 31118
subst 31115 27866 27846 27870 31119
subst 31115 27846 778 27865 31120
+ 768 5870
+ 29845 300
= 31122 31123
spec 29864 57 29865
spec 31124 57 31125
subst 31113 31114 778 31121 31126
+ 768 0
= 776 31128
refl 776
law 31130
subst 31129 651 651 5837 31131
= 776 5841
subst 31133 768 768 8760 31131
subst 31113 776 776 31132 31134
subst 31113 776 778 31127 31135
mp 779 31112 31136
intro 31137
= 774 0
+ 3997 3178
= 31140 0
= 31140 6091
refl 31140
law 31143
subst 31142 3997 709 4035 31144
subst 31141 27896 715 27900 31145
subst 31141 715 715 16470 31146
spec 4043 1 4058
subst 31139 31140 715 31147 31148
= 774 2912
refl 774
law 31151
subst 31150 547 547 2198 31152
= 774 6026
subst 31154 704 704 4070 31152
subst 31139 774 774 31153 31155
subst 31139 774 715 31149 31156
mp 775 31138 31157
intro 31158
= 770 0
* 232 30519
* 768 1
+ 31161 31162
= 31163 0
= 772 0
+ 772 1
spec 3 772 2087
= 31166 19462
refl 31166
law 31169
subst 31168 1 1 2135 31170
= 772 2
spec 3 771 2087
subst 23382 772 771 31173 23340
subst 31172 771 772 31174 23340
subst 31165 31166 31166 31171 31175
subst 31165 31166 772 31167 31176
+ 771 31162
= 31178 22974
spec 52 768 2087
refl 31178
law 31181
subst 31179 31162 1 31180 31182
+ 0 31162
= 31163 31184
= 31161 539
refl 31161
law 31187
subst 31186 30519 768 30537 31188
refl 31163
law 31190
subst 31185 31161 771 31189 31191
subst 31164 31178 772 31183 31192
subst 31164 772 772 31177 31193
* 768 3121
+ 31161 17851
= 31195 31196
spec 30560 57 30561
spec 31197 1 31198
subst 31160 31163 772 31194 31199
= 770 17851
refl 770
law 31202
subst 31201 547 547 2198 31203
subst 31160 770 772 31200 31204
mp 773 31159 31205
intro 31206
= 767 0
+ 763 6076
= 31209 0
* 232 15029
+ 31211 5776
= 31212 0
= 0 768
subst 31214 768 768 8760 8760
+ 762 5776
= 31216 5276
refl 31216
law 31218
subst 31217 5776 57 5783 31219
= 31212 5787
= 31211 539
refl 31211
law 31223
subst 31222 15029 704 15030 31224
refl 31212
law 31226
subst 31221 31211 762 31225 31227
subst 31213 31216 768 31220 31228
subst 31213 768 768 31215 31229
+ 763 7777
+ 31211 5
= 31231 31232
+ 12761 7777
+ 31211 11
= 31234 31235
all 31236
spec 12772 1 12773
spec 31237 1 31238
spec 31233 57 31239
subst 31210 31212 768 31230 31240
subst 8712 57 6076 6146 8714
= 767 524
subst 31243 763 763 5274 8714
subst 31208 767 31209 31242 31244
subst 31208 31209 768 31241 31245
mp 769 31207 31246
intro 31247
= 765 0
s 757
= 31250 0
spec 525 757 2087
subst 31251 761 763 2087 31252
= 765 198
subst 31254 759 757 2087 17959
subst 31249 31250 763 31253 31255
mp 766 31248 31256
intro 31257
= 761 0
+ 757 6076
= 31260 0
* 232 5897
+ 31262 545
= 31263 0
= 31263 4030
= 31262 539
refl 31262
law 31267
subst 31266 5897 699 5898 31268
refl 31263
law 31270
subst 31265 31262 751 31269 31271
subst 31264 5291 5267 5296 31272
subst 31264 5267 763 5290 31273
+ 757 7777
+ 31262 300
= 31275 31276
+ 5971 7777
+ 31262 11
= 31278 31279
all 31280
spec 5982 1 5983
spec 31281 57 31282
spec 31277 57 31283
subst 31261 31263 763 31274 31284
= 761 7440
refl 761
law 31287
subst 31286 57 6076 6146 31288
= 761 524
subst 31290 757 757 7447 31288
subst 31259 761 31260 31289 31291
subst 31259 31260 763 31285 31292
mp 764 31258 31293
intro 31294
= 759 0
s 752
= 31297 0
spec 525 752 2087
subst 31298 756 757 2087 31299
= 759 198
subst 31301 754 752 2087 18115
subst 31296 31297 757 31300 31302
mp 760 31295 31303
intro 31304
= 756 0
+ 752 6076
= 31307 0
+ 31262 5776
= 31309 0
= 31309 5787
refl 31309
law 31312
subst 31311 31262 751 31269 31313
subst 31310 7506 757 7510 31314
subst 31310 757 757 7505 31315
+ 752 7777
+ 31262 5
= 31317 31318
spec 31281 1 31282
spec 31319 57 31320
subst 31308 31309 757 31316 31321
subst 14958 57 6076 6146 14960
= 756 524
subst 31324 752 752 5846 14960
subst 31306 756 31307 31323 31325
subst 31306 31307 757 31322 31326
mp 758 31305 31327
intro 31328
= 754 0
= 754 198
subst 31331 748 746 2087 18287
subst 31330 5345 752 5418 31332
mp 755 31329 31333
intro 31334
= 750 0
+ 746 6076
= 31337 0
* 232 19623
+ 31339 545
= 31340 0
+ 740 232
= 31342 0
+ 5264 1
= 31344 0
= 752 5292
subst 31346 1 1 2135 5846
= 31344 2
refl 31344
law 31349
subst 31348 5264 751 5301 31350
subst 31345 752 752 31347 31351
subst 31345 752 752 9739 31352
spec 543 693 2087
subst 31343 31344 752 31353 31354
+ 740 545
= 31356 5781
refl 31356
law 31358
subst 31357 545 232 3327 31359
= 31340 4030
= 31339 539
refl 31339
law 31363
subst 31362 19623 693 19624 31364
refl 31340
law 31366
subst 31361 31339 740 31365 31367
subst 31341 31356 31342 31360 31368
subst 31341 31342 752 31355 31369
+ 746 7777
+ 31339 300
= 31371 31372
+ 5310 7777
+ 31339 11
= 31374 31375
all 31376
spec 5321 1 5322
spec 31377 57 31378
spec 31373 57 31379
subst 31338 31340 752 31370 31380
= 750 2814
refl 750
law 31383
subst 31382 57 6076 6146 31384
= 750 524
subst 31386 746 746 2782 31384
subst 31336 750 31337 31385 31387
subst 31336 31337 752 31381 31388
mp 753 31335 31389
intro 31390
= 748 0
s 741
= 31393 0
spec 525 741 2087
subst 31394 745 746 2087 31395
= 748 198
subst 31397 743 741 2087 18421
subst 31392 31393 746 31396 31398
mp 749 31391 31399
intro 31400
= 745 0
+ 741 6076
= 31403 0
+ 31339 5776
= 31405 0
= 31405 5787
refl 31405
law 31408
subst 31407 31339 740 31365 31409
subst 31406 5780 746 5786 31410
subst 31406 746 746 5779 31411
+ 741 7777
+ 31339 5
= 31413 31414
spec 31377 1 31378
spec 31415 57 31416
subst 31404 31405 746 31412 31417
subst 2776 57 6076 6146 2778
= 745 524
subst 31420 741 741 2701 2778
subst 31402 745 31403 31419 31421
subst 31402 31403 746 31418 31422
mp 747 31401 31423
intro 31424
mp 744 31425 18132
intro 31426
= 739 0
+ 735 6076
= 31429 0
* 232 2154
+ 31431 545
= 31432 0
= 31432 4030
= 31431 539
refl 31431
law 31436
subst 31435 2154 565 2155 31437
refl 31432
law 31439
subst 31434 31431 568 31438 31440
subst 31433 7855 7840 7859 31441
subst 31433 7840 741 7854 31442
+ 735 7777
+ 31431 300
= 31444 31445
+ 5801 7777
+ 31431 11
= 31447 31448
all 31449
spec 5812 1 5813
spec 31450 57 31451
spec 31446 57 31452
subst 31430 31432 741 31443 31453
= 739 26547
refl 739
law 31456
subst 31455 57 6076 6146 31457
= 739 524
subst 31459 735 735 2464 31457
subst 31428 739 31429 31458 31460
subst 31428 31429 741 31454 31461
mp 742 31427 31462
intro 31463
mp 738 31464 14185
intro 31465
= 734 0
+ 569 6076
= 31468 0
+ 31431 5776
= 31470 0
= 31470 5787
refl 31470
law 31473
subst 31472 31431 568 31438 31474
subst 31471 9416 735 9420 31475
subst 31471 735 735 9169 31476
+ 569 7777
+ 31431 5
= 31478 31479
spec 31450 1 31451
spec 31480 57 31481
subst 31469 31470 735 31477 31482
subst 2458 57 6076 6146 2460
= 734 524
subst 31485 569 569 2243 2460
subst 31467 734 31468 31484 31486
subst 31467 31468 735 31483 31487
mp 736 31466 31488
intro 31489
mp 733 31490 17974
intro 31491
= 730 0
+ 726 6076
= 31494 0
+ 662 1
* 232 31496
+ 31497 545
= 31498 0
= 31498 4030
= 31497 539
spec 3 662 2087
refl 31497
law 31503
subst 31501 31496 662 31502 31504
refl 31498
law 31506
subst 31500 31497 720 31505 31507
subst 31499 12804 12788 12808 31508
subst 31499 12788 569 12803 31509
+ 726 7777
+ 31497 300
= 31511 31512
+ 7524 7777
+ 31497 11
= 31514 31515
all 31516
spec 7535 1 7536
spec 31517 57 31518
spec 31513 57 31519
subst 31495 31498 569 31510 31520
= 730 9196
refl 730
law 31523
subst 31522 57 6076 6146 31524
= 730 524
subst 31526 726 726 9203 31524
subst 31493 730 31494 31525 31527
subst 31493 31494 569 31521 31528
mp 731 31492 31529
intro 31530
= 728 0
s 721
= 31533 0
spec 525 721 2087
subst 31534 725 726 2087 31535
= 728 198
subst 31537 723 721 2087 14433
subst 31532 31533 726 31536 31538
mp 729 31531 31539
intro 31540
= 725 0
+ 721 6076
= 31543 0
+ 31497 5776
= 31545 0
= 31545 5787
refl 31545
law 31548
subst 31547 31497 720 31505 31549
subst 31546 25582 726 25586 31550
subst 31546 726 726 16662 31551
+ 721 7777
+ 31497 5
= 31553 31554
spec 31517 1 31518
spec 31555 57 31556
subst 31544 31545 726 31552 31557
subst 10698 57 6076 6146 10700
= 725 524
subst 31560 721 721 4007 10700
subst 31542 725 31543 31559 31561
subst 31542 31543 726 31558 31562
mp 727 31541 31563
intro 31564
= 723 0
s 715
= 31567 0
spec 525 715 2087
subst 31568 719 721 2087 31569
= 723 198
subst 31571 717 715 2087 14584
subst 31566 31567 721 31570 31572
mp 724 31565 31573
intro 31574
= 719 0
+ 715 6076
= 31577 0
* 232 6768
+ 31579 545
= 31580 0
= 31580 4030
= 31579 539
refl 31579
law 31584
subst 31583 6768 657 6769 31585
refl 31580
law 31587
subst 31582 31579 709 31586 31588
subst 31581 4024 4000 4029 31589
subst 31581 4000 721 4023 31590
+ 715 7777
+ 31579 300
= 31592 31593
+ 13138 7777
+ 31579 11
= 31595 31596
all 31597
spec 13149 1 13150
spec 31598 57 31599
spec 31594 57 31600
subst 31578 31580 721 31591 31601
= 719 24456
refl 719
law 31604
subst 31603 57 6076 6146 31605
= 719 524
subst 31607 715 715 10554 31605
subst 31576 719 31577 31606 31608
subst 31576 31577 721 31602 31609
mp 722 31575 31610
intro 31611
= 717 0
s 710
= 31614 0
spec 525 710 2087
subst 31615 714 715 2087 31616
= 717 198
subst 31618 712 710 2087 14739
subst 31613 31614 715 31617 31619
mp 718 31612 31620
intro 31621
= 714 0
+ 710 6076
= 31624 0
+ 31579 5776
= 31626 0
= 31626 5787
refl 31626
law 31629
subst 31628 31579 709 31586 31630
subst 31627 16471 715 16475 31631
subst 31627 715 715 16470 31632
+ 710 7777
+ 31579 5
= 31634 31635
spec 31598 1 31599
spec 31636 57 31637
subst 31625 31626 715 31633 31638
subst 10548 57 6076 6146 10550
= 714 524
subst 31641 710 710 6000 10550
subst 31623 714 31624 31640 31642
subst 31623 31624 715 31639 31643
mp 716 31622 31644
intro 31645
mp 713 31646 10269
intro 31647
= 708 0
+ 704 6076
= 31650 0
+ 651 1
* 232 31652
+ 31653 545
= 31654 0
+ 698 232
= 31656 0
+ 3997 1
= 31658 0
= 710 4025
subst 31660 1 1 2135 6000
= 31658 2
refl 31658
law 31663
subst 31662 3997 709 4035 31664
subst 31659 710 710 31661 31665
subst 31659 710 710 6001 31666
spec 543 651 2087
subst 31657 31658 710 31667 31668
+ 698 545
= 31670 5914
refl 31670
law 31672
subst 31671 545 232 3327 31673
= 31654 4030
= 31653 539
spec 3 651 2087
refl 31653
law 31678
subst 31676 31652 651 31677 31679
refl 31654
law 31681
subst 31675 31653 698 31680 31682
subst 31655 31670 31656 31674 31683
subst 31655 31656 710 31669 31684
+ 704 7777
+ 31653 300
= 31686 31687
+ 4044 7777
+ 31653 11
= 31689 31690
all 31691
spec 4055 1 4056
spec 31692 57 31693
spec 31688 57 31694
subst 31651 31654 710 31685 31695
= 708 2912
refl 708
law 31698
subst 31697 57 6076 6146 31699
= 708 524
subst 31701 704 704 4070 31699
subst 31649 708 31650 31700 31702
subst 31649 31650 710 31696 31703
mp 711 31648 31704
intro 31705
mp 707 31706 15041
intro 31707
= 703 0
+ 699 6076
= 31710 0
+ 31653 5776
= 31712 0
= 31712 5787
refl 31712
law 31715
subst 31714 31653 698 31680 31716
subst 31713 12844 704 12848 31717
subst 31713 704 704 7700 31718
+ 699 7777
+ 31653 5
= 31720 31721
spec 31692 1 31693
spec 31722 57 31723
subst 31711 31712 704 31719 31724
subst 8720 57 6076 6146 8722
= 703 524
subst 31727 699 699 5908 8722
subst 31709 703 31710 31726 31728
subst 31709 31710 704 31725 31729
mp 705 31708 31730
intro 31731
mp 702 31732 18869
intro 31733
= 697 0
+ 693 6076
= 31736 0
* 232 2165
+ 31738 545
= 31739 0
= 31739 4030
= 31738 539
refl 31738
law 31743
subst 31742 2165 561 2166 31744
refl 31739
law 31746
subst 31741 31738 564 31745 31747
subst 31740 7571 7551 7575 31748
subst 31740 7551 699 7570 31749
+ 693 7777
+ 31738 300
= 31751 31752
+ 7715 7777
+ 31738 11
= 31754 31755
all 31756
spec 7726 1 7727
spec 31757 57 31758
spec 31753 57 31759
subst 31737 31739 699 31750 31760
= 697 7732
refl 697
law 31763
subst 31762 57 6076 6146 31764
= 697 524
subst 31766 693 693 2686 31764
subst 31735 697 31736 31765 31767
subst 31735 31736 699 31761 31768
mp 700 31734 31769
intro 31770
mp 696 31771 8040
intro 31772
= 692 0
+ 565 6076
= 31775 0
+ 31738 5776
= 31777 0
= 31777 5787
refl 31777
law 31780
subst 31779 31738 564 31745 31781
subst 31778 13164 693 13168 31782
subst 31778 693 693 6084 31783
+ 565 7777
+ 31738 5
= 31785 31786
spec 31757 1 31758
spec 31787 57 31788
subst 31776 31777 693 31784 31789
subst 2680 57 6076 6146 2682
= 692 524
subst 31792 565 565 2228 2682
subst 31774 692 31775 31791 31793
subst 31774 31775 693 31790 31794
mp 694 31773 31795
intro 31796
mp 691 31797 8117
intro 31798
= 688 0
+ 662 6076
= 31801 0
* 232 8657
+ 31803 545
= 31804 0
= 31804 4030
= 31803 539
refl 31803
law 31808
subst 31807 8657 642 8658 31809
refl 31804
law 31811
subst 31806 31803 656 31810 31812
subst 31805 25855 25841 25859 31813
subst 31805 25841 565 25854 31814
+ 662 7777
+ 31803 300
= 31816 31817
+ 7589 7777
+ 31803 11
= 31819 31820
all 31821
spec 7600 1 7601
spec 31822 57 31823
spec 31818 57 31824
subst 31802 31804 565 31815 31825
= 688 2973
refl 688
law 31828
subst 31827 57 6076 6146 31829
= 688 524
subst 31831 662 662 7288 31829
subst 31800 688 31801 31830 31832
subst 31800 31801 565 31826 31833
mp 689 31799 31834
intro 31835
= 684 0
* 232 680
+ 31838 5776
= 31839 0
= 31839 5787
= 31838 539
refl 31838
law 31843
subst 31842 680 682 2087 31844
refl 31839
law 31846
subst 31841 31838 685 31845 31847
subst 31840 30580 686 30585 31848
subst 31840 686 686 30579 31849
+ 639 6967
+ 31838 5
= 31851 31852
+ 638 8
+ 31854 6967
+ 31838 11
= 31855 31856
all 31857
+ 31854 529
+ 635 20
* 232 31860
+ 31861 11
= 31859 31862
all 31863
all 31864
spec 537 635 2087
spec 31865 642 31866
spec 31858 1 31867
spec 31853 57 31868
subst 31837 31839 686 31850 31869
= 684 17875
refl 684
law 31872
subst 31871 662 662 7288 31873
= 684 7292
refl 639
law 31876
subst 31875 639 639 31877 31873
subst 31837 684 684 31874 31878
subst 31837 684 686 31870 31879
mp 687 31836 31880
intro 31881
= 680 0
+ 16147 545
= 31884 0
= 31884 4030
refl 31884
law 31887
subst 31886 16147 1488 16154 31888
subst 31885 17353 17331 17357 31889
subst 31885 17331 682 17352 31890
spec 16162 57 16177
subst 31883 31884 682 31891 31892
= 680 15277
refl 680
law 31895
subst 31894 642 642 4063 31896
= 680 4067
subst 31898 635 635 14149 31896
subst 31883 680 680 31897 31899
subst 31883 680 682 31893 31900
mp 683 31882 31901
intro 31902
= 676 0
+ 667 6076
= 31905 0
+ 609 1
* 232 31907
+ 31908 545
= 31909 0
+ 612 232
= 31911 0
* 232 672
+ 31913 1
= 31914 0
subst 11331 678 678 11334 11334
= 678 11342
subst 31917 1 1 2135 11334
= 31914 2
= 31913 539
refl 31913
law 31921
subst 31920 672 674 2087 31922
refl 31914
law 31924
subst 31919 31913 677 31923 31925
subst 31915 678 678 31918 31926
subst 31915 678 678 31916 31927
spec 543 609 2087
subst 31912 31914 678 31928 31929
+ 612 545
= 31931 11706
refl 31931
law 31933
subst 31932 545 232 3327 31934
= 31909 4030
= 31908 539
spec 3 609 2087
refl 31908
law 31939
subst 31937 31907 609 31938 31940
refl 31909
law 31942
subst 31936 31908 612 31941 31943
subst 31910 31931 31911 31935 31944
subst 31910 31911 678 31930 31945
+ 667 7777
+ 31908 300
= 31947 31948
+ 11749 7777
+ 31908 11
= 31950 31951
all 31952
spec 11760 1 11761
spec 31953 57 31954
spec 31949 57 31955
subst 31906 31909 678 31946 31956
= 676 13991
refl 676
law 31959
subst 31958 57 6076 6146 31960
= 676 524
subst 31962 667 667 2288 31960
subst 31904 676 31905 31961 31963
subst 31904 31905 678 31957 31964
mp 679 31903 31965
intro 31966
= 672 0
+ 609 6076
= 31969 0
* 232 2130
+ 31971 545
= 31972 0
= 31972 4030
= 31971 539
refl 31971
law 31976
subst 31975 2130 573 2131 31977
refl 31972
law 31979
subst 31974 31971 576 31978 31980
subst 31973 12108 12089 12112 31981
subst 31973 12089 674 12107 31982
+ 609 7777
+ 31971 300
= 31984 31985
+ 9460 7777
+ 31971 11
= 31987 31988
all 31989
spec 9471 1 9472
spec 31990 57 31991
spec 31986 57 31992
subst 31970 31972 674 31983 31993
= 672 12567
refl 672
law 31996
subst 31995 57 6076 6146 31997
= 672 524
subst 31999 609 609 2273 31997
subst 31968 672 31969 31998 32000
subst 31968 31969 674 31994 32001
mp 675 31967 32002
intro 32003
= 669 0
+ 573 6076
= 32006 0
+ 14033 5776
= 32008 0
= 32008 5787
refl 32008
law 32011
subst 32010 14033 572 14061 32012
subst 32009 11915 670 11919 32013
subst 32009 670 670 11914 32014
+ 573 7777
+ 14033 5
= 32016 32017
spec 14073 1 14074
spec 32018 57 32019
subst 32007 32008 670 32015 32020
subst 10203 57 6076 6146 10205
= 669 524
subst 32023 573 573 2258 10205
subst 32005 669 32006 32022 32024
subst 32005 32006 670 32021 32025
mp 671 32004 32026
intro 32027
= 666 0
+ 613 6076
= 32030 0
+ 31908 5776
= 32032 0
= 32032 5787
refl 32032
law 32035
subst 32034 31908 612 31941 32036
subst 32033 16748 667 16752 32037
subst 32033 667 667 16106 32038
+ 613 7777
+ 31908 5
= 32040 32041
spec 31953 1 31954
spec 32042 57 32043
subst 32031 32032 667 32039 32044
subst 2113 57 6076 6146 2115
= 666 524
subst 32047 613 613 2353 2115
subst 32029 666 32030 32046 32048
subst 32029 32030 667 32045 32049
mp 668 32028 32050
intro 32051
mp 665 32052 6320
intro 32053
= 661 0
+ 657 6076
= 32056 0
+ 31803 5776
= 32058 0
= 32058 5787
refl 32058
law 32061
subst 32060 31803 656 31810 32062
subst 32059 21855 662 21859 32063
subst 32059 662 662 21854 32064
+ 657 7777
+ 31803 5
= 32066 32067
spec 31822 1 31823
spec 32068 57 32069
subst 32057 32058 662 32065 32070
subst 8536 57 6076 6146 8538
= 661 524
subst 32073 657 657 6794 8538
subst 32055 661 32056 32072 32074
subst 32055 32056 662 32071 32075
mp 663 32054 32076
intro 32077
mp 660 32078 8375
intro 32079
= 655 0
+ 651 6076
= 32082 0
* 232 2176
+ 32084 545
= 32085 0
= 32085 4030
= 32084 539
refl 32084
law 32089
subst 32088 2176 547 2177 32090
refl 32085
law 32092
subst 32087 32084 560 32091 32093
subst 32086 24168 24154 24172 32094
subst 32086 24154 657 24167 32095
+ 651 7777
+ 32084 300
= 32097 32098
+ 16375 7777
+ 32084 11
= 32100 32101
all 32102
spec 16386 1 16387
spec 32103 57 32104
spec 32099 57 32105
subst 32083 32085 657 32096 32106
subst 3034 57 6076 6146 3036
= 655 524
subst 32109 651 651 5837 3036
subst 32081 655 32082 32108 32110
subst 32081 32082 657 32107 32111
mp 658 32080 32112
intro 32113
mp 654 32114 5398
intro 32115
= 650 0
+ 561 6076
= 32118 0
+ 32084 5776
= 32120 0
= 32120 5787
refl 32120
law 32123
subst 32122 32084 560 32091 32124
subst 32121 23444 651 23448 32125
subst 32121 651 651 12885 32126
+ 561 7777
+ 32084 5
= 32128 32129
spec 32103 1 32104
spec 32130 57 32131
subst 32119 32120 651 32127 32132
subst 8728 57 6076 6146 8730
= 650 524
subst 32135 561 561 2213 8730
subst 32117 650 32118 32134 32136
subst 32117 32118 651 32133 32137
mp 652 32116 32138
intro 32139
mp 649 32140 5468
intro 32141
= 646 0
+ 642 6076
= 32144 0
* 232 3178
+ 32146 545
= 32147 0
= 32147 4030
= 32146 539
spec 3 57 2087
refl 32146
law 32152
subst 32150 3178 57 32151 32153
refl 32147
law 32155
subst 32149 32146 546 32154 32156
subst 32148 22193 22177 22197 32157
subst 32148 22177 561 22192 32158
+ 642 7777
+ 32146 300
= 32160 32161
+ 6051 7777
+ 32146 11
= 32163 32164
all 32165
spec 6061 1 6062
spec 32166 57 32167
spec 32162 57 32168
subst 32145 32147 561 32159 32169
subst 3094 57 6076 6146 3096
= 646 524
subst 32172 642 642 4063 3096
subst 32143 646 32144 32171 32173
subst 32143 32144 561 32170 32174
mp 647 32142 32175
intro 32176
mp 645 32177 6520
intro 32178
= 641 0
+ 547 6076
= 32181 0
+ 32146 5776
= 32183 0
+ 546 5776
= 32185 3121
refl 32185
law 32187
subst 32186 5776 57 5783 32188
= 32183 5787
refl 32183
law 32191
subst 32190 32146 546 32154 32192
subst 32184 32185 642 32189 32193
subst 32184 642 642 25195 32194
+ 547 7777
+ 32146 5
= 32196 32197
spec 32166 1 32167
spec 32198 57 32199
subst 32182 32183 642 32195 32200
subst 5580 57 6076 6146 5582
= 641 524
subst 32203 547 547 2198 5582
subst 32180 641 32181 32202 32204
subst 32180 32181 642 32201 32205
mp 643 32179 32206
intro 32207
= 637 0
+ 621 6076
= 32210 0
* 232 2334
+ 32212 545
= 32213 0
+ 620 232
= 32215 0
* 232 634
+ 32217 1
= 32218 0
= 0 639
subst 32220 639 639 31877 31877
+ 638 0
= 639 32222
subst 32223 1 1 2135 31877
= 32218 2
= 32217 539
refl 32217
law 32227
subst 32226 634 635 2087 32228
refl 32218
law 32230
subst 32225 32217 638 32229 32231
subst 32219 639 639 32224 32232
subst 32219 639 639 32221 32233
spec 543 617 2087
subst 32216 32218 639 32234 32235
+ 620 545
= 32237 20285
refl 32237
law 32239
subst 32238 545 232 3327 32240
= 32213 4030
= 32212 539
refl 32212
law 32244
subst 32243 2334 617 2335 32245
refl 32213
law 32247
subst 32242 32212 620 32246 32248
subst 32214 32237 32215 32241 32249
subst 32214 32215 639 32236 32250
+ 621 7777
+ 32212 300
= 32252 32253
+ 17642 7777
+ 32212 11
= 32255 32256
all 32257
spec 17653 1 17654
spec 32258 57 32259
spec 32254 57 32260
subst 32211 32213 639 32251 32261
= 637 2056
refl 637
law 32264
subst 32263 57 6076 6146 32265
= 637 524
subst 32267 621 621 2383 32265
subst 32209 637 32210 32266 32268
subst 32209 32210 639 32262 32269
mp 640 32208 32270
intro 32271
= 634 0
+ 617 6076
= 32274 0
* 232 2345
+ 32276 5776
= 32277 0
= 32277 5787
= 32276 539
refl 32276
law 32281
subst 32280 2345 613 2346 32282
refl 32277
law 32284
subst 32279 32276 616 32283 32285
subst 32278 15931 635 15936 32286
subst 32278 635 635 15930 32287
+ 617 7777
+ 32276 5
= 32289 32290
+ 16163 7777
+ 32276 11
= 32292 32293
all 32294
spec 16174 1 16175
spec 32295 1 32296
spec 32291 57 32297
subst 32275 32277 635 32288 32298
subst 14143 57 6076 6146 14145
= 634 524
subst 32301 617 617 2368 14145
subst 32273 634 32274 32300 32302
subst 32273 32274 635 32299 32303
mp 636 32272 32304
intro 32305
= 632 0
+ 630 6076
= 32308 0
+ 32212 5776
= 32310 0
= 32310 5787
refl 32310
law 32313
subst 32312 32212 620 32246 32314
subst 32311 23474 621 23478 32315
subst 32311 621 621 20283 32316
+ 630 7777
+ 32212 5
= 32318 32319
spec 32258 1 32259
spec 32320 57 32321
subst 32309 32310 621 32317 32322
subst 2326 57 6076 6146 2328
= 632 524
subst 32325 630 630 20754 2328
subst 32307 632 32308 32324 32326
subst 32307 32308 621 32323 32327
mp 633 32306 32328
intro 32329
= 629 0
* 232 627
+ 32332 11548
= 32333 0
+ 620 11548
= 32335 20285
refl 32335
law 32337
subst 32336 11548 1 11567 32338
= 32333 11571
= 32332 539
refl 32332
law 32342
subst 32341 627 617 2087 32343
refl 32333
law 32345
subst 32340 32332 620 32344 32346
subst 32334 32335 630 32339 32347
subst 32334 630 630 20758 32348
* 547 15932
+ 32332 2098
= 32350 32351
spec 6200 613 6201
spec 32352 1 32353
subst 32331 32333 630 32349 32354
subst 2332 617 617 2368 2373
subst 32331 629 630 32355 32356
mp 631 32330 32357
intro 32358
= 627 0
+ 17563 11548
= 32361 0
+ 616 11548
= 32363 15932
refl 32363
law 32365
subst 32364 11548 1 11567 32366
= 32361 11571
refl 32361
law 32369
subst 32368 17563 616 17590 32370
subst 32362 32363 617 32367 32371
subst 32362 617 617 21034 32372
spec 17598 1 17599
subst 32360 32361 617 32373 32374
subst 2343 613 613 2353 2358
subst 32360 627 617 32375 32376
mp 628 32359 32377
intro 32378
= 625 0
* 232 575
+ 32381 2185
= 32382 0
+ 580 547
= 32384 0
= 623 12163
refl 623
law 32387
subst 32386 547 547 2198 32388
= 32384 6026
refl 32384
law 32391
subst 32390 580 581 12173 32392
subst 32385 623 623 32389 32393
subst 32385 623 613 2087 32394
+ 580 2185
= 32396 12180
refl 32396
law 32398
subst 32397 2185 547 2186 32399
= 32382 6181
= 32381 539
refl 32381
law 32403
subst 32402 575 577 2087 32404
refl 32382
law 32406
subst 32401 32381 580 32405 32407
subst 32383 32396 32384 32400 32408
subst 32383 32384 613 32395 32409
* 547 11661
+ 32381 2098
= 32411 32412
spec 6200 573 6201
spec 32413 57 32414
subst 32380 32382 613 32410 32415
subst 2119 609 609 2273 2278
subst 32380 625 613 32416 32417
mp 626 32379 32418
intro 32419
= 623 0
+ 16102 5995
= 32422 0
= 32422 6009
refl 32422
law 32425
subst 32424 16102 612 16116 32426
subst 32423 28169 613 28173 32427
subst 32423 613 613 28168 32428
spec 16761 1 16762
subst 32421 32422 613 32429 32430
= 623 6026
subst 32432 581 581 12172 32388
subst 32421 623 623 32389 32433
subst 32421 623 613 32431 32434
mp 624 32420 32435
intro 32436
= 619 0
* 232 615
+ 32439 5776
= 32440 0
= 32440 5787
= 32439 539
refl 32439
law 32444
subst 32443 615 617 2087 32445
refl 32440
law 32447
subst 32442 32439 620 32446 32448
subst 32441 23474 621 23478 32449
subst 32441 621 621 20283 32450
+ 547 20385
+ 32439 5
= 32452 32453
+ 6051 20385
+ 32439 11
= 32455 32456
all 32457
spec 6061 595 6062
spec 32458 1 32459
spec 32454 57 32460
subst 32438 32440 621 32451 32461
subst 17752 606 606 17826 17831
= 619 17833
subst 32464 547 547 2198 17831
subst 32438 619 619 32463 32465
subst 32438 619 621 32462 32466
mp 622 32437 32467
intro 32468
= 615 0
+ 6076 595
= 32471 0
+ 1 584
* 232 32473
+ 32474 545
= 32475 0
= 32475 4030
= 32474 539
spec 6 584 2087
refl 32474
law 32480
subst 32478 32473 584 32479 32481
refl 32475
law 32483
subst 32477 32474 589 32482 32484
subst 32476 24666 24652 24670 32485
subst 32476 24652 617 24665 32486
+ 6076 15899
+ 32474 300
= 32488 32489
+ 6106 15899
+ 32474 11
= 32491 32492
all 32493
spec 6117 584 6118
spec 32494 57 32495
spec 32490 57 32496
subst 32472 32475 617 32487 32497
= 32471 6123
refl 32471
law 32500
subst 32499 595 595 16095 32501
+ 0 595
= 615 32503
refl 615
law 32505
subst 32504 57 6076 6146 32506
subst 32470 32471 32471 32502 32507
subst 32470 32471 617 32498 32508
mp 618 32469 32509
intro 32510
= 611 0
+ 584 6076
= 32513 0
* 232 17779
+ 32515 545
= 32516 0
+ 580 232
= 32518 0
+ 16102 1
= 32520 0
= 613 11706
subst 32522 1 1 2135 2353
= 32520 2
refl 32520
law 32525
subst 32524 16102 612 16116 32526
subst 32521 613 613 32523 32527
subst 32521 613 613 28168 32528
spec 543 577 2087
subst 32519 32520 613 32529 32530
+ 580 545
= 32532 12180
refl 32532
law 32534
subst 32533 545 232 3327 32535
= 32516 4030
= 32515 539
refl 32515
law 32539
subst 32538 17779 577 17780 32540
refl 32516
law 32542
subst 32537 32515 580 32541 32543
subst 32517 32532 32518 32536 32544
subst 32517 32518 613 32531 32545
+ 584 7777
+ 32515 300
= 32547 32548
+ 12237 7777
+ 32515 11
= 32550 32551
all 32552
spec 12248 1 12249
spec 32553 57 32554
spec 32549 57 32555
subst 32514 32516 613 32546 32556
= 611 16133
refl 611
law 32559
subst 32558 57 6076 6146 32560
= 611 524
subst 32562 584 584 16140 32560
subst 32512 611 32513 32561 32563
subst 32512 32513 613 32557 32564
mp 614 32511 32565
intro 32566
= 608 0
+ 577 6076
= 32569 0
+ 31971 5776
= 32571 0
= 32571 5787
refl 32571
law 32574
subst 32573 31971 576 31978 32575
subst 32572 24345 609 24349 32576
subst 32572 609 609 24344 32577
+ 577 7777
+ 31971 5
= 32579 32580
spec 31990 1 31991
spec 32581 57 32582
subst 32570 32571 609 32578 32583
subst 2122 57 6076 6146 2124
= 608 524
subst 32586 577 577 9483 2124
subst 32568 608 32569 32585 32587
subst 32568 32569 609 32584 32588
mp 610 32567 32589
intro 32590
= 605 0
+ 601 6076
= 32593 0
+ 595 1
* 232 32595
+ 32596 5776
= 32597 0
= 32597 5787
= 32596 539
spec 3 595 2087
refl 32596
law 32602
subst 32600 32595 595 32601 32603
refl 32597
law 32605
subst 32599 32596 600 32604 32606
subst 32598 20384 606 20389 32607
subst 32598 606 606 20383 32608
+ 601 7777
+ 32596 5
= 32610 32611
+ 20303 7777
+ 32596 11
= 32613 32614
all 32615
spec 20314 1 20315
spec 32616 1 32617
spec 32612 57 32618
subst 32594 32597 606 32609 32619
subst 17755 57 6076 6146 17757
= 605 524
subst 32622 601 601 21570 17757
subst 32592 605 32593 32621 32623
subst 32592 32593 606 32620 32624
mp 607 32591 32625
intro 32626
= 603 0
* 232 592
+ 32629 2185
= 32630 0
+ 597 547
= 32632 0
= 599 19353
refl 599
law 32635
subst 32634 547 547 2198 32636
= 32632 6026
refl 32632
law 32639
subst 32638 597 598 20345 32640
subst 32633 599 599 32637 32641
subst 32633 599 601 2087 32642
+ 597 2185
= 32644 20352
refl 32644
law 32646
subst 32645 2185 547 2186 32647
= 32630 6181
= 32629 539
refl 32629
law 32651
subst 32650 592 590 2087 32652
refl 32630
law 32654
subst 32649 32629 597 32653 32655
subst 32631 32644 32632 32648 32656
subst 32631 32632 601 32643 32657
* 547 15899
+ 32629 2098
= 32659 32660
spec 6200 584 6201
spec 32661 57 32662
subst 32628 32630 601 32658 32663
subst 17761 595 595 16095 17816
subst 32628 603 601 32664 32665
mp 604 32627 32666
intro 32667
= 599 0
+ 20379 5995
= 32670 0
= 32670 6009
refl 32670
law 32673
subst 32672 20379 600 20394 32674
subst 32671 24760 601 24764 32675
subst 32671 601 601 24759 32676
spec 20402 1 20417
subst 32669 32670 601 32677 32678
= 599 6026
subst 32680 598 598 20344 32636
subst 32669 599 599 32637 32681
subst 32669 599 601 32679 32682
mp 602 32668 32683
intro 32684
= 594 0
+ 590 6076
= 32687 0
+ 24649 5776
= 32689 0
= 32689 5787
refl 32689
law 32692
subst 32691 24649 589 24676 32693
subst 32690 24797 595 24801 32694
subst 32690 595 595 24796 32695
+ 590 7777
+ 24649 5
= 32697 32698
spec 24688 1 24689
spec 32699 57 32700
subst 32688 32689 595 32696 32701
subst 17763 57 6076 6146 17765
= 594 524
subst 32704 590 590 15891 17765
subst 32686 594 32687 32703 32705
subst 32686 32687 595 32702 32706
mp 596 32685 32707
intro 32708
= 592 0
* 232 579
+ 32711 2185
= 32712 0
+ 586 547
= 32714 0
= 588 14351
refl 588
law 32717
subst 32716 547 547 2198 32718
= 32714 6026
refl 32714
law 32721
subst 32720 586 587 20797 32722
subst 32715 588 588 32719 32723
subst 32715 588 590 2087 32724
+ 586 2185
= 32726 20804
refl 32726
law 32728
subst 32727 2185 547 2186 32729
= 32712 6181
= 32711 539
refl 32711
law 32733
subst 32732 579 581 2087 32734
refl 32712
law 32736
subst 32731 32711 586 32735 32737
subst 32713 32726 32714 32730 32738
subst 32713 32714 590 32725 32739
* 547 12180
+ 32711 2098
= 32741 32742
spec 6200 577 6201
spec 32743 57 32744
subst 32710 32712 590 32740 32745
subst 17769 584 584 16140 17803
subst 32710 592 590 32746 32747
mp 593 32709 32748
intro 32749
= 588 0
+ 23037 5995
= 32752 0
= 32752 6009
refl 32752
law 32755
subst 32754 23037 589 23047 32756
subst 32753 23610 590 23614 32757
subst 32753 590 590 23040 32758
+ 587 3121
+ 23037 5
= 32760 32761
+ 16716 3121
+ 23037 11
= 32763 32764
all 32765
spec 16727 57 16728
spec 32766 1 32767
spec 32762 1 32768
subst 32751 32752 590 32759 32769
= 588 6026
subst 32771 587 587 16739 32718
subst 32751 588 588 32719 32772
subst 32751 588 590 32770 32773
mp 591 32750 32774
intro 32775
= 583 0
+ 581 6076
= 32778 0
+ 32515 5776
= 32780 0
= 32780 5787
refl 32780
law 32783
subst 32782 32515 580 32541 32784
subst 32781 29103 584 29107 32785
subst 32781 584 584 25965 32786
+ 581 7777
+ 32515 5
= 32788 32789
spec 32553 1 32554
spec 32790 57 32791
subst 32779 32780 584 32787 32792
subst 17771 57 6076 6146 17773
= 583 524
subst 32795 581 581 12172 17773
subst 32777 583 32778 32794 32796
subst 32777 32778 584 32793 32797
mp 585 32776 32798
intro 32799
= 579 0
+ 32381 11548
= 32802 0
+ 580 11548
= 32804 12180
refl 32804
law 32806
subst 32805 11548 1 11567 32807
= 32802 11571
refl 32802
law 32810
subst 32809 32381 580 32405 32811
subst 32803 32804 581 32808 32812
subst 32803 581 581 20843 32813
spec 32413 1 32414
subst 32801 32802 581 32814 32815
subst 17777 577 577 9483 17790
subst 32801 579 581 32816 32817
mp 582 32800 32818
intro 32819
= 575 0
+ 13659 11548
= 32822 0
+ 576 11548
= 32824 11661
refl 32824
law 32826
subst 32825 11548 1 11567 32827
= 32822 11571
refl 32822
law 32830
subst 32829 13659 576 13683 32831
subst 32823 32824 577 32828 32832
subst 32823 577 577 20877 32833
spec 13691 1 13692
subst 32821 32822 577 32834 32835
subst 2128 573 573 2258 2263
subst 32821 575 577 32836 32837
mp 578 32820 32838
intro 32839
= 571 0
+ 25517 11548
= 32842 0
+ 572 11548
= 32844 7053
refl 32844
law 32846
subst 32845 11548 1 11567 32847
= 32842 11571
refl 32842
law 32850
subst 32849 25517 572 25541 32851
subst 32843 32844 573 32848 32852
subst 32843 573 573 20903 32853
spec 25549 1 25550
subst 32841 32842 573 32854 32855
subst 2141 569 569 2243 2248
subst 32841 571 573 32856 32857
mp 574 32840 32858
intro 32859
= 567 0
+ 28527 11548
= 32862 0
+ 568 11548
= 32864 6047
refl 32864
law 32866
subst 32865 11548 1 11567 32867
= 32862 11571
refl 32862
law 32870
subst 32869 28527 568 28551 32871
subst 32863 32864 569 32868 32872
subst 32863 569 569 20932 32873
spec 28559 1 28560
subst 32861 32862 569 32874 32875
subst 2152 565 565 2228 2233
subst 32861 567 569 32876 32877
mp 570 32860 32878
intro 32879
= 563 0
+ 29973 11548
= 32882 0
+ 564 11548
= 32884 6086
refl 32884
law 32886
subst 32885 11548 1 11567 32887
= 32882 11571
refl 32882
law 32890
subst 32889 29973 564 29997 32891
subst 32883 32884 565 32888 32892
subst 32883 565 565 20969 32893
spec 30005 1 30006
subst 32881 32882 565 32894 32895
subst 2163 561 561 2213 2218
subst 32881 563 565 32896 32897
mp 566 32880 32898
intro 32899
= 559 0
+ 28960 11548
= 32902 0
subst 2172 560 561 28971 2213
subst 2164 2165 2165 2171 32904
subst 2164 2165 561 2166 32905
+ 560 11548
= 32907 5870
refl 32907
law 32909
subst 32908 11548 1 11567 32910
= 32902 11571
refl 32902
law 32913
subst 32912 28960 560 28986 32914
subst 32903 32907 561 32911 32915
subst 32903 561 561 32906 32916
spec 28994 1 28995
subst 32901 32902 561 32917 32918
subst 2174 547 547 2198 2203
subst 32901 559 561 32919 32920
mp 562 32900 32921
intro 32922
+ 251 8
* 117 32924
= 32925 0
* 8 20
+ 32927 32927
+ 5074 32928
* 117 20
* 232 32930
+ 32931 153
= 0 32932
= 32932 0
+ 32928 5074
* 20 117
+ 32936 32936
* 8 117
+ 32937 32938
= 32939 0
+ 5074 32927
+ 32927 32941
+ 32938 0
+ 32936 32943
+ 32936 0
+ 32938 32945
= 32944 32946
* 117 132
+ 32948 11
+ 32948 0
+ 8 32950
= 32949 32951
all 32952
spec 37 32927 2087
spec 32953 5074 32954
spec 32947 32927 32955
+ 32927 5074
+ 32927 32957
+ 32936 32938
+ 32936 32959
= 32960 32945
+ 0 32936
= 32945 32962
spec 18 32927 2087
spec 32963 5074 32964
refl 32958
law 32966
subst 32961 32957 32941 32965 32967
+ 32937 0
+ 32936 32945
= 32969 32970
+ 32948 8
+ 32972 0
= 32973 32949
all 32974
spec 26 32927 2087
spec 32975 32927 32976
spec 32971 5074 32977
subst 32940 32958 32942 32968 32978
subst 32940 32942 32929 32956 32979
+ 32928 76
+ 32937 153
= 32982 32969
* 0 117
= 842 32984
spec 72 20 2087
spec 32985 0 32986
refl 32981
law 32988
subst 32983 76 5074 32987 32989
+ 0 153
= 32932 32991
= 32931 0
* 545 32927
* 545 32936
= 32995 0
* 57 32927
+ 32997 32997
* 57 32936
+ 32999 32999
= 33000 0
+ 32927 32997
+ 32936 32999
= 33003 32945
spec 62 32927 2087
refl 33002
law 33006
subst 33004 32997 32927 33005 33007
+ 0 32999
= 33000 33009
refl 32998
law 33011
subst 33010 32997 32927 33005 33012
subst 33001 33002 32928 33008 33013
spec 3166 32927 3173
subst 32996 32998 32928 33014 33015
* 545 75
* 545 32930
= 33018 3164
spec 32985 8 32986
refl 33017
law 33021
subst 33019 75 32927 33020 33022
* 0 32930
= 32931 33024
refl 553
law 33026
subst 33025 232 545 3191 33027
subst 32993 33017 32994 33023 33028
subst 32993 32994 32928 33016 33029
refl 554
law 33031
subst 32992 553 32928 33030 33032
subst 32934 32981 32935 32990 33033
subst 32934 32935 32929 32980 33034
subst 32933 554 32929 33035 33032
+ 0 4883
* 20 33037
+ 8 4998
* 117 33039
= 33040 0
* 20 4883
+ 76 33042
* 117 4998
+ 153 33044
= 33045 0
+ 5074 33042
+ 32938 33044
= 33048 32943
= 33044 0
+ 75 75
+ 32930 32930
= 33052 0
+ 32927 75
+ 32936 32930
= 33055 32945
refl 33054
law 33057
subst 33056 75 32927 33020 33058
+ 0 32930
= 33052 33060
refl 33051
law 33062
subst 33061 75 32927 33020 33063
subst 33053 33054 32928 33059 33064
* 117 28
+ 32930 842
= 33066 33067
* 132 11
+ 30286 30034
= 33069 33070
all 33071
spec 80 20 2087
spec 33072 8 33073
spec 33068 8 33074
subst 33050 33051 32928 33065 33075
refl 33047
law 33077
subst 33049 33042 32928 33076 33078
+ 0 33044
= 33045 33080
refl 33043
law 33082
subst 33081 76 5074 32987 33083
subst 33046 33047 32929 33079 33084
* 117 11
+ 153 842
= 33086 33087
spec 33072 0 33073
spec 33088 4883 33089
subst 33041 33043 32929 33085 33090
= 32925 842
= 32924 0
+ 4883 0
+ 4998 8
= 33095 0
+ 8 16
spec 4906 0 4907
spec 35 8 33098
+ 8 11
+ 20 21
= 33101 28
spec 4963 0 4964
refl 33100
law 33104
subst 33102 11 16 33103 33105
spec 5016 0 5020
subst 33096 33100 33097 33106 33107
subst 33096 33097 33037 33099 33108
= 32924 16
refl 551
law 33111
subst 33110 550 4883 5079 33112
subst 33093 33094 33037 33109 33113
refl 552
law 33115
subst 33092 551 33037 33114 33116
subst 32926 33038 32929 33091 33117
subst 32926 32929 554 33036 33118
gen 33119
gen 33120
gen 33121
mp 558 32923 33122
intro 33123
mp 549 33124 5588
intro 33125
+ 6076 6076
= 33127 0
* 232 5995
+ 33129 545
= 33130 0
+ 6075 232
= 33132 0
+ 22174 1
= 33134 0
= 0 547
subst 33136 547 547 2198 2198
= 547 3121
subst 33138 1 1 2135 2198
= 33134 2
refl 33134
law 33141
subst 33140 22174 546 22202 33142
subst 33135 547 547 33139 33143
subst 33135 547 547 33137 33144
spec 543 1 2087
subst 33133 33134 547 33145 33146
+ 6075 545
= 33148 7777
refl 33148
law 33150
subst 33149 545 232 3327 33151
= 33130 4030
= 33129 539
spec 6 1 2087
refl 33129
law 33156
subst 33154 5995 1 33155 33157
refl 33130
law 33159
subst 33153 33129 6075 33158 33160
subst 33131 33148 33132 33152 33161
subst 33131 33132 547 33147 33162
+ 6076 7777
+ 33129 300
= 33164 33165
+ 6106 7777
+ 33129 11
= 33167 33168
all 33169
spec 6117 1 6118
spec 33170 57 33171
spec 33166 57 33172
subst 33128 33130 547 33163 33173
+ 6076 57
= 33175 6123
refl 33175
law 33177
subst 33176 57 6076 6146 33178
= 545 524
subst 33180 57 6076 6146 3190
subst 3177 33175 33127 33179 33181
subst 3177 33127 547 33174 33182
mp 548 33126 33183
intro 33184
+ 550 232
= 33186 0
+ 0 0
+ 57 33188
+ 57 33189
* 232 4962
+ 33191 1
= 0 33192
= 33192 0
+ 33190 1
add0 33190
law 33196
= 33192 2
= 33191 0
* 545 300
= 4888 0
+ 300 300
= 4892 0
+ 0 300
+ 57 33204
= 4896 300
+ 8 300
= 33207 3349
spec 37 0 2087
spec 36 57 33209
spec 33208 0 33210
refl 33205
law 33212
subst 33206 33204 33189 33211 33213
spec 3351 0 3352
spec 3350 300 33215
subst 33203 33205 33190 33214 33216
+ 3361 3361
= 4919 0
+ 300 3361
= 4923 3348
= 4918 0
= 4927 0
+ 57 61
= 4931 300
spec 62 0 2087
refl 33224
law 33227
subst 33225 61 0 33226 33228
+ 0 3365
= 4927 33230
refl 3362
law 33232
subst 33231 301 57 3154 33233
subst 33223 33224 300 33229 33234
spec 3363 0 3370
subst 33222 3362 300 33235 33236
refl 33220
law 33238
subst 33221 3361 300 33237 33239
+ 0 4918
= 4919 33241
refl 33218
law 33243
subst 33242 3361 300 33237 33244
subst 33219 33220 33202 33240 33245
spec 3166 300 3173
subst 33201 33218 33202 33246 33247
subst 33201 33202 33190 33217 33248
* 545 524
* 545 4962
= 33251 3164
spec 18 0 2087
spec 17 57 33253
refl 33250
law 33255
subst 33252 524 300 33254 33256
* 0 4962
= 33191 33258
refl 541
law 33260
subst 33259 232 545 3191 33261
subst 33199 33250 33200 33257 33262
subst 33199 33200 33190 33249 33263
refl 542
law 33265
subst 33198 541 33190 33264 33266
subst 33194 33195 33190 33197 33267
subst 33193 542 33190 33268 33266
+ 33188 545
+ 4883 545
= 33271 0
+ 0 3346
+ 57 3167
+ 8 33274
= 33275 0
spec 33208 300 33210
subst 33276 33205 33190 33214 33277
+ 0 4030
+ 8 545
+ 8 33280
= 33281 11
= 33280 0
+ 57 524
+ 57 4962
= 33285 300
refl 33284
law 33287
subst 33286 524 300 33254 33288
spec 33208 57 33210
subst 33283 33284 3346 33289 33290
refl 33279
law 33292
subst 33282 4030 3346 33291 33293
= 33094 33100
spec 26 0 2087
spec 25 0 33296
spec 33295 545 33297
subst 33272 33279 33273 33294 33298
subst 33272 33273 33190 33278 33299
+ 33188 232
+ 4883 232
= 33302 33094
refl 33301
law 33304
subst 33303 232 545 3191 33305
= 33186 4656
= 5055 0
= 5058 0
+ 0 61
= 5061 11
refl 33310
law 33312
subst 33311 61 0 33226 33313
= 5058 33230
refl 3165
law 33316
subst 33315 61 0 33226 33317
subst 33309 33310 33188 33314 33318
spec 3166 0 3173
subst 33308 3165 33188 33319 33320
= 550 70
subst 33322 232 545 3191 3257
subst 3252 3164 33188 33321 33323
refl 540
law 33325
subst 33307 539 33188 33324 33326
subst 33187 33301 33270 33306 33327
subst 33187 33270 33190 33300 33328
subst 33187 33190 542 33269 33329
gen 33330
mp 544 33185 33331
intro 33332
+ 268 20
+ 33334 528
= 33335 0
+ 117 117
+ 20 33337
+ 20 33338
+ 8 33339
+ 0 33340
* 232 30048
+ 33342 21
= 0 33343
= 33343 0
+ 33339 16
+ 132 132
+ 117 33347
+ 117 33348
+ 8 20
+ 33349 33350
= 33351 0
+ 8 33338
+ 0 33353
+ 20 33354
+ 20 33348
+ 8 33356
+ 117 33357
= 33358 0
+ 20 33353
+ 0 33360
+ 117 33356
+ 8 33362
= 33363 11
+ 117 28
+ 20 118
= 33365 33366
+ 132 11
+ 8 133
= 33368 33369
all 33370
spec 37 20 2087
spec 33371 8 33372
spec 33367 33338 33373
refl 33361
law 33375
subst 33364 33360 33340 33374 33376
spec 33371 0 33372
spec 4905 33353 33378
subst 33359 33361 33341 33377 33379
+ 33338 16
+ 20 33381
+ 33348 33350
+ 117 33383
= 33384 118
= 33383 0
+ 8 33337
+ 0 33387
+ 20 33388
+ 20 33347
+ 8 33390
+ 117 33391
= 33392 0
+ 20 33387
+ 0 33394
+ 117 33390
+ 8 33396
= 33397 11
spec 33367 33337 33373
refl 33395
law 33400
subst 33398 33394 33353 33399 33401
spec 4905 33387 33378
subst 33393 33395 33354 33402 33403
+ 33337 16
+ 20 33405
+ 33347 33350
+ 117 33407
= 33408 118
= 33407 0
+ 8 117
+ 0 33411
+ 117 33412
+ 20 132
+ 8 33414
+ 132 33415
= 33416 0
+ 117 33411
+ 0 33418
+ 132 33414
+ 8 33420
= 33421 11
+ 132 28
+ 20 133
= 33423 33424
+ 30042 11
+ 8 30098
= 33426 33427
all 33428
spec 37 117 2087
spec 33429 8 33430
spec 33425 117 33431
refl 33419
law 33433
subst 33422 33418 33387 33432 33434
spec 33429 0 33430
spec 33370 33411 33436
subst 33417 33419 33388 33435 33437
+ 117 16
+ 117 33439
+ 132 33350
+ 132 33441
= 33442 133
= 33441 0
+ 0 140
+ 8 138
= 33446 11
spec 30159 8 30160
refl 33445
law 33449
subst 33447 140 33411 33448 33450
spec 33370 8 33436
subst 33444 33445 33412 33451 33452
refl 33440
law 33454
subst 33443 33439 33412 33453 33455
+ 33347 0
+ 132 133
= 33457 33458
= 30093 33426
all 33460
spec 26 117 2087
spec 33461 117 33462
spec 33459 16 33463
subst 33410 33440 33413 33456 33464
subst 33410 33413 33388 33438 33465
refl 33406
law 33467
subst 33409 33405 33388 33466 33468
+ 33348 0
+ 117 33457
= 33470 33471
= 30081 33368
all 33473
spec 26 20 2087
spec 33474 33337 33475
spec 33472 16 33476
subst 33386 33406 33389 33469 33477
subst 33386 33389 33354 33404 33478
refl 33382
law 33480
subst 33385 33381 33354 33479 33481
+ 33349 0
+ 117 33470
= 33483 33484
spec 33474 33338 33475
spec 33485 16 33486
subst 33352 33382 33355 33482 33487
subst 33352 33355 33341 33380 33488
+ 33339 11
+ 33349 21
= 33491 33483
refl 33490
law 33493
subst 33492 11 16 33103 33494
+ 0 21
= 33343 33496
= 33342 0
* 545 30148
* 545 30073
= 33500 0
+ 30148 30148
+ 30073 30073
= 33503 0
+ 117 30148
+ 20 33505
+ 132 30073
+ 117 33507
= 33508 118
+ 132 118
+ 117 133
= 33510 33511
spec 33429 20 33430
spec 33512 117 33513
refl 33506
law 33515
subst 33509 33505 33338 33514 33516
= 30074 33511
spec 33474 117 33475
spec 33518 30148 33519
subst 33504 33506 33339 33517 33520
* 57 30148
+ 33522 33522
* 57 30073
+ 33524 33524
= 33525 0
+ 30148 33522
+ 30073 33524
= 33528 30074
= 33524 0
* 57 117
+ 4928 33531
* 57 132
+ 33531 33533
= 33534 0
+ 20 33531
+ 117 33533
= 33537 118
spec 62 117 2087
refl 33536
law 33540
subst 33538 33531 117 33539 33541
+ 0 33533
= 33534 33543
spec 62 20 2087
refl 33532
law 33546
subst 33544 4928 20 33545 33547
subst 33535 33536 30148 33542 33548
* 57 118
+ 33531 61
= 33550 33551
spec 3368 20 3369
spec 33552 117 33553
subst 33530 33532 30148 33549 33554
refl 33527
law 33556
subst 33529 33522 30148 33555 33557
+ 0 33524
= 33525 33559
refl 33523
law 33561
subst 33560 33522 30148 33555 33562
subst 33526 33527 33502 33558 33563
spec 3166 30148 3173
subst 33501 33523 33502 33564 33565
subst 33501 33502 33339 33521 33566
* 545 531
* 545 30048
= 33569 3164
refl 33568
law 33571
subst 33570 531 30148 30161 33572
* 0 30048
= 33342 33574
refl 532
law 33576
subst 33575 232 545 3191 33577
subst 33498 33568 33499 33573 33578
subst 33498 33499 33339 33567 33579
refl 533
law 33581
subst 33497 532 33339 33580 33582
subst 33345 33490 33346 33495 33583
subst 33345 33346 33341 33489 33584
subst 33344 533 33341 33585 33582
+ 0 4998
+ 33387 33587
+ 33390 33387
= 33589 0
+ 0 33339
+ 8 33591
spec 35 33339 33098
+ 33337 33587
+ 8 33594
+ 33347 33387
+ 20 33596
= 33597 28
= 33596 0
+ 20 30148
+ 0 33600
+ 117 33601
+ 117 30073
+ 8 33603
+ 132 33604
= 33605 0
+ 117 33600
+ 0 33607
+ 132 33603
+ 8 33609
= 33610 11
= 33609 0
spec 33512 30148 33513
subst 33612 33506 33339 33517 33613
refl 33608
law 33615
subst 33611 33607 33339 33614 33616
spec 33370 33600 33436
subst 33606 33608 33591 33617 33618
+ 117 33587
+ 117 33620
+ 132 33387
+ 132 33622
= 33623 133
= 33622 0
+ 117 4998
+ 0 33626
+ 132 33337
+ 8 33628
= 33629 11
= 33628 0
+ 20 531
+ 117 30048
= 33633 118
refl 33632
law 33635
subst 33634 531 30148 30161 33636
spec 33512 20 33513
subst 33631 33632 33600 33637 33638
refl 33627
law 33640
subst 33630 33626 33600 33639 33641
spec 33370 4998 33436
subst 33625 33627 33601 33642 33643
refl 33621
law 33645
subst 33624 33620 33601 33644 33646
spec 33459 33587 33463
subst 33599 33621 33602 33647 33648
subst 33599 33602 33591 33619 33649
refl 33595
law 33651
subst 33598 33594 33591 33650 33652
+ 33390 0
+ 20 33457
= 33654 33655
spec 5018 33337 5019
spec 33656 33587 33657
subst 33590 33595 33592 33653 33658
subst 33590 33592 33341 33593 33659
+ 33387 529
+ 33390 528
= 33662 33654
= 528 0
+ 33337 8
= 33665 0
+ 20 45
spec 4905 20 33378
+ 117 140
= 33669 118
+ 0 117
= 118 33671
spec 18 20 2087
spec 33672 0 33673
refl 5015
law 33675
subst 33670 28 45 33674 33676
+ 33337 0
+ 117 118
= 33678 33679
spec 33474 20 33475
spec 33680 0 33681
subst 33666 5015 33667 33677 33682
subst 33666 33667 33587 33668 33683
= 528 16
= 527 0
* 545 117
= 33687 0
+ 33531 33531
= 33689 0
+ 117 33531
= 33691 118
refl 5062
law 33693
subst 33692 4928 20 33545 33694
+ 0 33531
= 33689 33696
refl 5059
law 33698
subst 33697 4928 20 33545 33699
subst 33690 5062 4998 33695 33700
spec 3166 20 3173
subst 33688 5059 4998 33701 33702
= 527 32984
refl 251
law 33705
subst 33704 232 545 3191 33706
subst 33686 5056 4998 33703 33707
refl 529
law 33709
subst 33685 251 4998 33708 33710
subst 33664 5014 33587 33684 33711
refl 33661
law 33713
subst 33663 529 33587 33712 33714
+ 0 528
= 33335 33716
= 33334 0
+ 33347 20
= 33719 0
+ 132 138
= 33721 133
refl 33669
law 33723
subst 33722 140 33411 33448 33724
spec 33459 8 33463
subst 33720 33669 33418 33725 33726
subst 33720 33418 33387 33432 33727
= 33334 45
= 268 0
* 545 132
= 33731 0
+ 33533 33533
= 33733 0
+ 132 33533
= 33735 133
refl 33691
law 33737
subst 33736 33531 117 33539 33738
= 33733 33543
refl 33689
law 33741
subst 33740 33531 117 33539 33742
subst 33734 33691 33337 33739 33743
spec 3166 117 3173
subst 33732 33689 33337 33744 33745
* 0 132
= 268 33747
refl 527
law 33749
subst 33748 232 545 3191 33750
subst 33730 33687 33337 33746 33751
refl 528
law 33753
subst 33729 527 33337 33752 33754
subst 33718 33665 33387 33728 33755
refl 530
law 33757
subst 33717 528 33387 33756 33758
subst 33336 33661 33588 33715 33759
subst 33336 33588 33341 33660 33760
subst 33336 33341 533 33586 33761
gen 33762
gen 33763
gen 33764
gen 33765
mp 538 33333 33766
intro 33767
= 9 0
= 0 4962
refl 524
law 33771
subst 33770 524 300 33254 33772
= 4962 0
s 2
= 4970 198
add0 0
law 33777
refl 33775
law 33779
subst 33776 2 0 33778 33780
addS 0 1
law 33782
subst 33774 33775 198 33781 33783
subst 33770 524 198 33784 33772
subst 33769 524 300 33254 33785
subst 33769 300 524 33773 33786
gen 33787
mp 526 33768 33788
intro 33789
= 318 132
imp 33791 89
all 33792
imp 33793 89
= 263 312
imp 33795 89
all 33796
imp 33797 89
imp 33798 89
imp 33794 33799
imp 33800 89
imp 33801 113
all 33802
imp 33803 508
imp 237 33804
all 33805
imp 33806 89
imp 376 33807
imp 33808 89
imp 518 33809
imp 33809 518
imp 33811 89
imp 33810 33812
spec 502 8 2087
mp 33811 2087 2087
intro 33815
intro 33816
mp 33813 33814 33817
intro 33818
dne 33819
mp 376 2087 2087
= 65 132
imp 33822 89
all 33823
imp 33824 89
imp 33825 89
imp 30347 33826
imp 237 33827
spec 33828 0 2087
mp 237 33829 2087
imp 286 89
imp 33831 30347
spec 230 8 2087
spec 33832 0 33833
imp 33801 89
all 33835
spec 359 20 2087
= 263 132
imp 33838 89
all 33839
imp 33840 89
spec 186 117 2087
* 256 256
+ 33843 0
= 33844 132
imp 33845 89
all 33846
imp 33847 89
= 263 33843
imp 33849 89
all 33850
imp 33851 89
s 30042
+ 33853 0
* 262 262
= 33854 33855
imp 33856 89
all 33857
imp 33858 89
+ 33855 0
= 33860 8
imp 33861 89
all 33862
imp 33863 89
= 33854 8
imp 33865 89
all 33866
imp 33867 89
imp 33864 33868
imp 33859 33869
s 30055
+ 33871 0
= 33872 20
imp 33873 89
all 33874
imp 33875 89
= 33872 8
imp 33877 89
all 33878
imp 33879 89
imp 113 33880
imp 33876 33881
all 33882
* 173 173
spec 130 256 2087
spec 33883 33884 33885
spec 33870 117 33886
mp 33852 33887 2087
= 33844 309
imp 33889 89
all 33890
imp 33891 89
= 33860 468
imp 33893 89
all 33894
imp 33895 89
= 469 8
imp 33897 89
all 33898
imp 33899 89
imp 33900 33864
imp 33896 33901
* 33853 33853
+ 33903 0
= 33904 20
imp 33905 89
all 33906
imp 33907 89
= 33904 8
imp 33909 89
all 33910
imp 33911 89
imp 113 33912
imp 33908 33913
all 33914
* 0 0
spec 130 33884 2087
spec 33915 33916 33917
spec 33902 117 33918
= 263 20
imp 33920 89
all 33921
imp 33922 89
= 33860 75
imp 33924 89
all 33925
imp 33926 89
imp 267 33927
imp 33923 33928
= 33854 117
imp 33930 89
all 33931
imp 33932 89
* 33853 20
+ 33934 0
= 33935 153
imp 33936 89
all 33937
imp 33938 89
imp 113 33939
imp 33933 33940
all 33941
= 33872 117
imp 33943 89
all 33944
imp 33945 89
* 33871 20
+ 33947 0
= 33948 153
imp 33949 89
all 33950
imp 33951 89
imp 113 33952
imp 33946 33953
all 33954
all 33955
spec 162 173 2087
spec 33956 0 33957
spec 33942 173 33958
spec 33929 0 33959
imp 126 267
imp 385 33961
= 33854 20
imp 33963 89
all 33964
imp 33965 89
imp 113 33868
imp 33966 33967
all 33968
spec 130 173 2087
spec 33969 8 33970
spec 33962 0 33971
mp 261 33972 2087
= 318 30042
imp 33974 89
all 33975
imp 33976 89
= 33854 312
imp 33978 89
all 33979
imp 33980 89
imp 33981 89
imp 33977 33982
imp 33983 89
imp 33984 126
spec 33985 0 2087
mp 33801 33986 2087
mp 113 33973 33987
mp 286 33960 33988
mp 286 33989 33988
mp 33892 33919 33990
mp 33794 2087 2087
intro 33992
intro 33993
mp 33800 2087 33994
intro 33995
dne 33996
mp 33794 33991 33997
mp 33848 33888 33998
mp 33841 33842 33999
mp 89 2087 34000
intro 34001
gen 34002
mp 33836 33837 34003
intro 34004
dne 34005
intro 34006
mp 228 33834 34007
mp 209 33830 34008
mp 507 34009 2087
intro 34010
intro 34011
intro 34012
gen 34013
mp 33806 33821 34014
intro 34015
mp 33809 33820 34016
intro 34017
intro 34018
intro 34019
gen 34020
gen 34021
mp 523 33790 34022
intro 34023
mp 237 2087 2087
intro 34025
intro 34026
mp 249 2087 34027
intro 34028
dne 34029
mp 237 2087 34030
imp 484 89
all 34032
spec 359 8 2087
imp 243 30061
imp 33825 34035
all 34036
imp 34037 89
imp 3234 34038
imp 34039 89
= 174 117
imp 34041 89
all 34042
imp 34043 89
= 76 117
imp 34045 89
all 34046
imp 34047 89
imp 286 367
imp 3234 34049
imp 854 34050
spec 380 8 2087
spec 34051 20 34052
mp 34048 34053 2087
mp 376 34054 2087
= 10 117
imp 34056 89
all 34057
imp 34058 89
= 257 173
imp 34060 89
all 34061
imp 34062 89
imp 191 286
imp 34063 34064
imp 113 267
imp 33923 34066
all 34067
spec 130 9 2087
spec 34068 198 34069
spec 34065 20 34070
= 257 9
imp 34072 89
all 34073
imp 34074 89
imp 126 34075
spec 180 8 2087
spec 34076 0 34077
imp 33801 126
spec 34079 0 2087
mp 484 34080 2087
mp 113 34078 34081
mp 178 34071 34082
= 10 132
imp 34084 89
all 34085
imp 34086 89
imp 33801 34087
spec 414 20 2087
mp 3234 2087 2087
intro 34090
intro 34091
mp 34039 2087 34092
intro 34093
dne 34094
mp 3234 34089 34095
spec 34088 0 34096
mp 484 34097 2087
mp 34059 34083 34098
mp 34044 34055 34099
mp 34040 34100 2087
mp 89 2087 34101
intro 34102
gen 34103
mp 34033 34034 34104
intro 34105
dne 34106
intro 34107
intro 34108
intro 34109
gen 34110
mp 494 34031 34111
intro 34112
intro 34113
mp 498 2087 34114
spec 466 0 2087
mp 237 34116 2087
mp 367 34117 2087
imp 33984 113
all 34119
imp 34120 33826
imp 237 34121
spec 34122 0 2087
= 57 0
imp 34124 89
imp 34125 237
imp 444 34126
spec 215 57 2087
spec 34127 0 34128
= 1 0
imp 34130 89
imp 34131 444
imp 102 34132
spec 215 1 2087
spec 34133 0 34134
mp 102 34135 30455
imp 30054 89
spec 439 0 2087
spec 438 20 34138
= 70 20
spec 505 8 2087
= 32927 0
= 0 75
= 76 5074
spec 72 8 2087
spec 34144 0 34145
refl 65
law 34147
subst 34143 65 70 34146 34148
subst 34142 65 20 2087 34149
mp 34140 34141 34150
intro 34151
mp 507 34139 34152
= 1 20
= 300 117
imp 34155 89
all 34156
imp 34157 89
imp 444 34131
spec 194 1 2087
spec 34159 20 34160
= 300 232
imp 34162 89
all 34163
imp 34164 89
imp 237 444
imp 34165 34166
imp 113 444
imp 389 34168
all 34169
spec 130 57 2087
spec 34170 232 34171
spec 34167 20 34172
spec 107 57 2087
mp 34165 34173 34174
mp 3234 34175 2087
mp 34158 34161 34176
mp 34154 34177 30064
intro 34178
mp 34137 34153 34179
subst 196 1 0 2087 2135
mp 196 34180 34181
intro 34182
mp 34131 34136 34183
mp 444 34129 34184
= 8 20
= 20 0
imp 34187 89
imp 286 34188
spec 194 8 2087
spec 34189 20 34190
mp 34044 34191 2087
= 76 20
refl 0
law 34194
subst 244 0 57 2087 34195
spec 59 8 2087
subst 34193 57 0 34196 34197
subst 34143 65 8 34198 34148
subst 34187 65 20 2087 34199
mp 34186 34192 34200
intro 34201
subst 242 57 0 2087 2104
mp 242 34202 34203
intro 34204
mp 34125 34185 34205
mp 237 34123 34206
= 469 132
imp 34208 89
all 34209
imp 34210 89
* 117 117
+ 34212 0
= 34213 30042
imp 34214 89
all 34215
imp 34216 89
imp 34217 33985
= 469 30055
imp 34219 89
all 34220
imp 34221 89
= 318 30055
imp 34223 89
all 34224
imp 34225 89
= 33872 312
imp 34227 89
all 34228
imp 34229 89
imp 34230 89
imp 34226 34231
imp 34232 89
imp 34233 113
imp 34222 34234
all 34235
spec 488 117 2087
spec 34236 8 34237
spec 34218 0 34238
+ 32930 0
= 34240 132
imp 34241 89
all 34242
imp 34243 89
= 469 32930
imp 34245 89
all 34246
imp 34247 89
* 132 117
= 34213 34249
imp 34250 89
all 34251
imp 34252 89
+ 34249 0
= 34254 8
imp 34255 89
all 34256
imp 34257 89
= 34213 8
imp 34259 89
all 34260
imp 34261 89
imp 34258 34262
imp 34253 34263
* 132 132
+ 34265 0
= 34266 20
imp 34267 89
all 34268
imp 34269 89
= 34266 8
imp 34271 89
all 34272
imp 34273 89
imp 113 34274
imp 34270 34275
all 34276
spec 130 309 2087
spec 34277 75 34278
spec 34264 117 34279
= 28 20
imp 34281 89
all 34282
imp 34283 89
= 28 117
imp 34285 89
all 34286
imp 34287 89
= 118 132
imp 34289 89
all 34290
imp 34291 89
= 34213 30286
imp 34293 89
all 34294
imp 34295 89
imp 126 34296
imp 34292 34297
= 133 30042
imp 34299 89
all 34300
imp 34301 89
= 152 30215
imp 34303 89
all 34304
imp 34305 89
imp 113 34306
imp 34302 34307
all 34308
= 30098 117
imp 34310 89
all 34311
imp 34312 89
= 30251 153
imp 34314 89
all 34315
imp 34316 89
imp 113 34317
imp 34313 34318
all 34319
all 34320
spec 162 8 2087
spec 34321 20 34322
spec 34309 8 34323
spec 34298 8 34324
imp 122 89
= 133 8
imp 34327 89
all 34328
imp 34329 89
imp 34330 89
= 11 132
imp 34332 89
all 34333
imp 34334 89
imp 34331 34335
spec 211 20 2087
spec 34336 8 34337
mp 34326 34338 2087
mp 34288 34325 34339
spec 97 8 2087
mp 34284 34340 34341
mp 34248 34280 34342
= 75 117
= 32930 0
imp 34345 34258
spec 115 75 2087
spec 34346 117 34347
mp 34344 34348 2087
mp 34244 34343 34349
mp 34211 34239 34350
mp 33801 34351 2087
intro 34352
gen 34353
mp 33803 34207 34354
mp 507 34355 34152
mp 89 2087 34356
intro 34357
all 34079
spec 34122 8 2087
mp 376 34360 2087
= 34213 132
imp 34362 89
all 34363
imp 34364 89
= 34266 30042
imp 34366 89
all 34367
imp 34368 89
imp 33984 34330
imp 34369 34370
spec 34236 20 34237
spec 34371 0 34372
= 34213 32930
imp 34374 89
all 34375
imp 34376 89
= 34266 34249
imp 34378 89
all 34379
imp 34380 89
imp 34258 34274
imp 34381 34382
* 30042 30042
+ 34384 0
= 34385 20
imp 34386 89
all 34387
imp 34388 89
= 34385 8
imp 34390 89
all 34391
imp 34392 89
imp 113 34393
imp 34389 34394
all 34395
spec 130 468 2087
spec 34396 75 34397
spec 34383 117 34398
= 118 117
imp 34400 89
all 34401
imp 34402 89
= 133 132
imp 34404 89
all 34405
imp 34406 89
= 34266 30286
imp 34408 89
all 34409
imp 34410 89
imp 34330 34411
imp 34407 34412
= 30251 30215
imp 34414 89
all 34415
imp 34416 89
imp 113 34417
imp 30293 34418
all 34419
= 30294 117
imp 34421 89
all 34422
imp 34423 89
= 30230 153
imp 34425 89
all 34426
imp 34427 89
imp 113 34428
imp 34424 34429
all 34430
all 34431
spec 162 20 2087
spec 34432 20 34433
spec 34420 20 34434
spec 34413 8 34435
spec 97 20 2087
mp 34403 34436 34437
mp 122 34438 2087
mp 34377 34399 34439
mp 34244 34440 34349
mp 34365 34373 34441
mp 33801 34442 2087
intro 34443
gen 34444
mp 34359 34361 34445
mp 34048 34446 2087
mp 89 2087 34447
intro 34448
mp 205 34358 34449
intro 34450
dne 34451
mp 89 2087 34452
intro 34453
gen 34454
mp 240 2087 34455
intro 34456
dne 34457
intro 34458
mp 224 2087 2087
intro 34460
intro 34461
mp 457 2087 34462
intro 34463
dne 34464
mp 224 34459 34465
intro 34466
mp 457 2087 34027
intro 34468
dne 34469
mp 237 34467 34470
intro 34471
mp 458 2087 2087
intro 34473
intro 34474
mp 460 2087 34475
intro 34476
dne 34477
mp 458 34472 34478
intro 34479
mp 241 2087 2087
intro 34481
intro 34482
mp 460 2087 34483
intro 34484
dne 34485
mp 241 34480 34486
intro 34487
mp 461 34488 2087
mp 89 2087 34489
intro 34490
gen 34491
mp 463 34118 34492
intro 34493
dne 34494
intro 34495
dne 34496
intro 34497
mp 494 2087 2087
intro 34499
intro 34500
mp 496 2087 34501
intro 34502
dne 34503
mp 494 34498 34504
intro 34505
mp 496 2087 34027
intro 34507
dne 34508
mp 237 34506 34509
intro 34510
mp 497 34511 2087
intro 34512
mp 499 34115 34513
intro 34514
gen 34515
mp 503 34024 34516
intro 34517
spec 230 0 2087
spec 229 8 34519
= 257 117
imp 34521 89
all 34522
imp 34523 89
spec 186 20 2087
+ 312 0
= 34526 117
imp 34527 89
all 34528
imp 34529 89
= 263 33884
imp 34531 89
all 34532
imp 34533 89
+ 33884 0
= 34535 8
imp 34536 89
all 34537
imp 34538 89
imp 34539 267
imp 34534 34540
* 198 198
spec 33969 34542 33970
spec 34541 20 34543
mp 481 2087 2087
intro 34545
intro 34546
mp 483 2087 34547
intro 34548
dne 34549
mp 481 34544 34550
= 34526 468
imp 34552 89
all 34553
imp 34554 89
= 34535 34212
imp 34556 89
all 34557
imp 34558 89
imp 34262 34539
imp 34559 34560
= 33844 20
imp 34562 89
all 34563
imp 34564 89
= 33844 8
imp 34566 89
all 34567
imp 34568 89
imp 113 34569
imp 34565 34570
all 34571
spec 130 34542 2087
spec 34572 309 34573
spec 34561 20 34574
= 34535 153
imp 34576 89
all 34577
imp 34578 89
imp 191 34579
imp 34044 34580
= 257 132
imp 34582 89
all 34583
imp 34584 89
* 256 20
+ 34586 0
= 34587 30286
imp 34588 89
all 34589
imp 34590 89
imp 113 34591
imp 34585 34592
all 34593
* 262 20
+ 34595 0
= 34596 153
imp 34597 89
all 34598
imp 34599 89
imp 113 34600
imp 385 34601
all 34602
all 34603
spec 162 198 2087
spec 34604 8 34605
spec 34594 198 34606
spec 34581 8 34607
mp 224 34608 2087
mp 224 34609 2087
mp 34555 34575 34610
mp 473 34611 2087
mp 34530 34551 34612
mp 34524 34525 34613
intro 34614
mp 456 34520 34615
intro 34616
intro 34617
gen 34618
gen 34619
gen 34620
mp 489 34518 34621
intro 34622
spec 427 0 2087
mp 237 34624 2087
mp 367 34625 2087
imp 34059 89
imp 237 34627
imp 34628 89
imp 34629 89
imp 507 34630
imp 34631 89
imp 34632 89
all 34633
imp 34634 89
spec 34633 0 2087
spec 438 8 34138
mp 241 34637 2087
= 1 8
spec 34159 8 34160
spec 34167 8 34172
mp 34165 34641 34174
mp 376 34642 2087
mp 389 34640 34643
refl 8
law 34645
subst 512 8 1 2087 34646
mp 34639 34644 34647
intro 34648
mp 436 34638 34649
mp 196 34650 34181
intro 34651
mp 34131 34136 34652
mp 444 34129 34653
mp 242 2087 34203
intro 34655
mp 34125 34654 34656
mp 237 2087 34657
spec 215 0 2087
spec 214 8 34659
spec 454 0 2087
spec 453 8 34661
mp 241 34662 2087
mp 436 34663 34649
mp 209 34660 34664
mp 416 34665 2087
mp 224 34658 34666
intro 34667
mp 458 34481 34668
intro 34669
mp 461 34636 34670
intro 34671
intro 34672
mp 416 2087 2087
intro 34674
intro 34675
mp 418 2087 34676
intro 34677
dne 34678
mp 416 34673 34679
intro 34680
mp 243 2087 2087
intro 34682
intro 34683
mp 418 2087 34684
intro 34685
dne 34686
mp 243 34681 34687
intro 34688
mp 419 2087 2087
intro 34690
intro 34691
mp 421 2087 34692
intro 34693
dne 34694
mp 419 34689 34695
intro 34696
mp 421 2087 34483
intro 34698
dne 34699
mp 241 34697 34700
intro 34701
mp 422 34702 2087
mp 34635 2087 34703
intro 34704
gen 34705
mp 424 34626 34706
intro 34707
dne 34708
intro 34709
intro 34710
gen 34711
mp 467 34623 34712
intro 34713
+ 153 0
= 34715 20
imp 34716 89
all 34717
imp 34718 89
= 118 153
imp 34720 89
all 34721
imp 34722 89
= 133 151
imp 34724 89
all 34725
imp 34726 89
= 152 8
imp 34728 89
all 34729
imp 34730 89
imp 34731 34330
imp 34727 34732
imp 113 30178
imp 30102 34734
all 34735
spec 130 20 2087
spec 34736 76 34737
spec 34733 8 34738
= 133 30286
imp 34740 89
all 34741
imp 34742 89
imp 444 34743
spec 450 20 2087
spec 34744 0 34745
mp 196 2087 34181
intro 34747
mp 34131 34136 34748
mp 444 34746 34749
mp 34723 34739 34750
= 153 0
imp 34752 34731
spec 115 76 2087
spec 34753 8 34754
mp 361 34755 2087
mp 34719 34751 34756
intro 34757
* 20 1
mul0 20
law 34760
= 153 842
refl 76
law 34763
subst 34762 0 1 2087 34764
subst 34752 34759 1 34761 34765
= 0 153
subst 34767 76 8 2087 34764
subst 34187 76 1 34766 34768
mp 435 2087 34769
intro 34770
mp 197 34758 34771
mp 122 2087 34772
intro 34773
gen 34774
mp 363 2087 34775
intro 34776
dne 34777
intro 34778
intro 34779
gen 34780
gen 34781
mp 455 34714 34782
intro 34783
* 20 57
+ 34785 0
= 34786 75
imp 34787 89
all 34788
imp 34789 89
= 28 34785
imp 34791 89
all 34792
imp 34793 89
* 117 57
= 118 34795
imp 34796 89
all 34797
imp 34798 89
+ 34795 0
= 34800 8
imp 34801 89
all 34802
imp 34803 89
imp 34804 126
imp 34799 34805
= 133 20
imp 34807 89
all 34808
imp 34809 89
imp 113 34330
imp 34810 34811
all 34812
* 8 57
spec 130 8 2087
spec 34813 34814 34815
spec 34806 65 34816
= 8 34814
imp 34187 126
spec 115 8 2087
spec 34819 34814 34820
= 0 34785
refl 34814
law 34823
subst 34822 34814 8 34197 34824
mp 34818 34821 34825
mp 34794 34817 34826
= 34800 153
imp 34828 89
all 34829
imp 34830 89
imp 444 34831
imp 34403 34832
= 152 30286
imp 34834 89
all 34835
imp 34836 89
imp 113 34837
imp 34407 34838
all 34839
spec 34321 8 34322
spec 34840 57 34841
spec 34833 0 34842
mp 34284 34843 34341
mp 444 34844 2087
mp 34790 34827 34845
intro 34846
gen 34847
gen 34848
mp 451 34784 34849
intro 34850
spec 433 0 2087
subst 241 8 1 2087 2087
mp 432 34852 34853
mp 196 2087 34854
intro 34855
intro 34856
intro 34857
gen 34858
gen 34859
mp 440 34851 34860
intro 34861
spec 55 0 2087
* 1 8
= 0 34864
refl 54
law 34866
subst 34865 54 8 2087 34867
subst 34187 54 1 34863 34868
mp 435 2087 34869
intro 34870
gen 34871
mp 431 2087 34872
intro 34873
dne 34874
intro 34875
gen 34876
mp 434 34862 34877
intro 34878
imp 512 89
imp 34880 89
imp 243 34881
imp 34882 89
imp 34883 89
imp 507 34884
imp 34885 89
imp 34886 89
all 34887
imp 34888 89
spec 34887 0 2087
mp 416 34682 2087
intro 34891
mp 419 34481 34892
intro 34893
mp 422 34890 34894
intro 34895
mp 34889 2087 34896
intro 34897
dne 34898
intro 34899
intro 34900
gen 34901
mp 247 34025 34902
intro 34903
mp 250 2087 34904
intro 34905
dne 34906
intro 34907
intro 34908
gen 34909
mp 428 34879 34910
intro 34911
imp 484 34059
imp 3234 34913
spec 411 8 2087
spec 34914 0 34915
mp 376 34916 2087
mp 337 34917 2087
intro 34918
gen 34919
intro 34920
gen 34921
mp 415 34912 34922
intro 34923
imp 30343 34059
spec 226 8 2087
spec 34925 0 34926
= 174 20
imp 34928 89
all 34929
imp 34930 89
spec 186 8 2087
= 469 20
imp 34933 89
all 34934
imp 34935 89
= 174 468
imp 34937 89
all 34938
imp 34939 89
= 257 34212
imp 34941 89
all 34942
imp 34943 89
imp 34262 286
imp 34944 34945
spec 34068 309 34069
spec 34946 8 34947
spec 407 8 2087
mp 376 34949 2087
mp 34940 34948 34950
= 469 309
imp 34952 89
all 34953
imp 34954 89
= 34213 468
imp 34956 89
all 34957
imp 34958 89
imp 33900 34262
imp 34959 34960
spec 34277 33916 34278
spec 34961 8 34962
= 34213 75
imp 34964 89
all 34965
imp 34966 89
imp 126 34967
imp 122 34968
spec 34321 0 34322
spec 160 8 34970
spec 34969 0 34971
mp 113 34972 2087
mp 113 34973 2087
mp 34955 34963 34974
mp 330 2087 2087
intro 34976
intro 34977
mp 336 2087 34978
intro 34979
dne 34980
mp 330 34975 34981
mp 34936 34951 34982
mp 34931 34932 34983
intro 34984
mp 205 34927 34985
intro 34986
intro 34987
gen 34988
gen 34989
mp 412 34924 34990
intro 34991
s 3365
+ 34993 0
= 34994 309
imp 34995 89
all 34996
imp 34997 89
= 10 34993
imp 34999 89
all 35000
imp 35001 89
s 4928
= 174 35003
imp 35004 89
all 35005
imp 35006 89
+ 35003 0
= 35008 8
imp 35009 89
all 35010
imp 35011 89
imp 35012 191
imp 35007 35013
imp 113 286
imp 261 35015
all 35016
s 61
spec 130 198 2087
spec 35017 35018 35019
spec 35014 33916 35020
= 198 35018
imp 33769 191
spec 115 198 2087
spec 35023 35018 35024
= 0 34993
= 34993 0
= 34993 198
refl 35018
law 35029
subst 35028 61 0 33226 35030
subst 35027 198 524 33785 35031
subst 35027 524 300 33254 35032
subst 35026 35018 300 35033 35030
subst 33769 300 35018 35034 33786
mp 35022 35025 35035
mp 35002 35021 35036
= 35008 468
imp 35038 89
all 35039
imp 35040 89
imp 33900 35012
imp 35041 35042
s 33531
+ 35044 0
= 35045 20
imp 35046 89
all 35047
imp 35048 89
= 35045 8
imp 35050 89
all 35051
imp 35052 89
imp 113 35053
imp 35049 35054
all 35055
spec 130 35018 2087
spec 35056 33916 35057
spec 35043 33916 35058
= 35008 75
imp 35060 89
all 35061
imp 35062 89
imp 113 35063
imp 389 35064
imp 376 35065
= 35008 153
imp 35067 89
all 35068
imp 35069 89
imp 113 35070
imp 389 35071
imp 3234 35072
all 35073
all 35074
spec 401 57 2087
spec 35075 0 35076
spec 35074 0 35077
spec 35066 0 35078
mp 237 35079 2087
spec 34167 0 34172
mp 34165 35081 34174
mp 237 35082 2087
mp 444 35080 35083
spec 97 0 2087
mp 97 35084 35085
mp 34998 35059 35086
= 33916 33916
= 309 0
imp 35089 33900
spec 115 33916 2087
spec 35090 33916 35091
refl 33916
law 35093
mp 35088 35092 35094
mp 322 35087 35095
mp 34998 35037 35096
intro 35097
gen 35098
mp 408 34992 35099
intro 35100
= 391 34595
imp 35102 89
all 35103
imp 35104 89
* 30042 117
s 35106
+ 35107 0
* 33853 117
= 35108 35109
imp 35110 89
all 35111
imp 35112 89
+ 35109 0
= 35114 8
imp 35115 89
all 35116
imp 35117 89
= 35108 8
imp 35119 89
all 35120
imp 35121 89
imp 35118 35122
imp 35113 35123
* 30055 132
s 35125
+ 35126 0
= 35127 20
imp 35128 89
all 35129
imp 35130 89
= 35127 8
imp 35132 89
all 35133
imp 35134 89
imp 113 35135
imp 35131 35136
all 35137
* 256 8
s 153
spec 130 35140 2087
spec 35138 35139 35141
spec 35124 76 35142
+ 151 57
+ 35144 0
= 35145 34595
imp 35146 89
all 35147
imp 35148 89
= 391 35144
imp 35150 89
all 35151
imp 35152 89
+ 35106 57
= 35108 35154
imp 35155 89
all 35156
imp 35157 89
+ 35154 0
= 35159 8
imp 35160 89
all 35161
imp 35162 89
imp 35163 35122
imp 35158 35164
+ 153 57
spec 35138 35166 35141
spec 35165 35139 35167
= 35140 35166
= 390 0
imp 35170 35122
spec 115 35140 2087
spec 35171 35166 35172
+ 57 32938
= 0 35144
= 35144 0
+ 32938 57
* 20 132
+ 35178 0
+ 0 35178
= 35179 35180
spec 18 32938 2087
spec 35181 57 35182
= 35144 524
= 30034 33747
spec 72 117 2087
spec 35185 8 35186
refl 35166
law 35188
subst 35184 153 32938 35187 35189
subst 35176 35177 35174 35183 35190
subst 35175 35166 35174 35191 35189
s 32938
+ 35178 57
= 0 35194
= 35194 0
+ 32938 1
s 35197
+ 35178 1
s 35199
= 35200 198
add0 32938
law 35202
refl 35198
law 35204
subst 35201 35197 32938 35203 35205
addS 32938 1
law 35207
subst 35196 35198 35193 35206 35208
refl 35177
law 35210
subst 35195 35177 35193 35209 35211
= 390 198
refl 35140
law 35214
subst 35213 153 32938 35187 35215
subst 35170 35193 35177 35212 35216
subst 35170 35177 35174 35183 35217
subst 35170 35174 35166 35192 35218
mp 35169 35173 35219
mp 35153 35168 35220
+ 151 20
+ 35222 0
= 35223 34595
imp 35224 89
all 35225
imp 35226 89
= 35145 35222
imp 35228 89
all 35229
imp 35230 89
+ 35106 117
= 35159 35232
imp 35233 89
all 35234
imp 35235 89
+ 35232 0
= 35237 8
imp 35238 89
all 35239
imp 35240 89
imp 35241 35163
imp 35236 35242
+ 35125 57
+ 35244 0
= 35245 20
imp 35246 89
all 35247
imp 35248 89
= 35245 8
imp 35250 89
all 35251
imp 35252 89
imp 113 35253
imp 35249 35254
all 35255
+ 153 8
spec 130 35166 2087
spec 35256 35257 35258
spec 35243 35139 35259
= 152 151
imp 35261 89
all 35262
imp 35263 89
+ 35106 0
= 35265 35106
imp 35266 89
all 35267
imp 35268 89
+ 35106 8
= 35159 35270
imp 35271 89
all 35272
imp 35273 89
imp 444 35274
imp 35269 35275
+ 35125 0
= 35277 35125
imp 35278 89
all 35279
imp 35280 89
+ 35125 20
+ 35282 0
+ 35125 8
= 35283 35284
imp 35285 89
all 35286
imp 35287 89
imp 113 35288
imp 35281 35289
all 35290
* 30272 30042
+ 35292 0
= 35293 117
imp 35294 89
all 35295
imp 35296 89
+ 35292 20
+ 35298 0
= 35299 140
imp 35300 89
all 35301
imp 35302 89
imp 113 35303
imp 35297 35304
all 35305
all 35306
spec 149 153 2087
spec 35307 153 35308
spec 35291 57 35309
spec 35276 8 35310
spec 97 153 2087
mp 35264 35311 35312
mp 389 35313 2087
mp 35231 35260 35314
= 35257 35139
= 35222 0
imp 35317 35241
spec 115 35257 2087
spec 35318 35139 35319
+ 8 32938
= 0 34595
= 34595 0
+ 57 117
* 35324 8
+ 57 132
* 35326 20
= 35327 0
+ 3365 153
+ 4928 151
= 35330 0
+ 8 153
+ 20 151
= 35333 28
refl 35332
law 35335
subst 35334 153 32938 35187 35336
+ 0 151
= 35330 35338
refl 35329
law 35340
subst 35339 3365 8 4934 35341
subst 35331 35332 35321 35337 35342
* 35326 0
+ 61 30034
= 35344 35345
spec 3171 117 3172
spec 35346 8 35347
subst 35328 35329 35321 35343 35348
= 34595 5074
= 262 0
+ 117 57
spec 30159 57 30160
+ 132 57
= 0 35354
= 35354 0
+ 117 1
s 35357
+ 132 1
s 35359
= 35360 198
add0 117
law 35362
refl 35358
law 35364
subst 35361 35357 117 35363 35365
addS 117 1
law 35367
subst 35356 35358 256 35366 35368
refl 35352
law 35370
subst 35355 35352 256 35369 35371
subst 35351 35352 35324 35353 35372
refl 35139
law 35374
subst 35350 256 35324 35373 35375
subst 35323 35325 35321 35349 35376
subst 35322 35139 35321 35377 35375
+ 32938 8
spec 35181 8 35182
= 35222 45
refl 35257
law 35382
subst 35381 153 32938 35187 35383
subst 35317 35379 35321 35380 35384
subst 35317 35321 35139 35378 35385
mp 35316 35320 35386
mp 35227 35315 35387
mp 35149 35221 35388
mp 35105 35143 35389
= 33854 132
imp 35391 89
all 35392
imp 35393 89
= 35114 30286
imp 35395 89
all 35396
imp 35397 89
imp 126 35398
imp 35394 35399
= 33872 30042
imp 35401 89
all 35402
imp 35403 89
= 33948 30215
imp 35405 89
all 35406
imp 35407 89
imp 113 35408
imp 35404 35409
all 35410
s 30272
+ 35412 0
= 35413 117
imp 35414 89
all 35415
imp 35416 89
* 35412 20
+ 35418 0
= 35419 153
imp 35420 89
all 35421
imp 35422 89
imp 113 35423
imp 35417 35424
all 35425
all 35426
spec 162 256 2087
spec 35427 20 35428
spec 35411 8 35429
spec 35400 0 35430
mp 385 35431 2087
mp 113 35432 2087
mp 34600 35390 35433
intro 35434
intro 35435
intro 35436
gen 35437
gen 35438
gen 35439
gen 35440
mp 402 35101 35441
intro 35442
= 20 57
imp 35444 89
imp 34188 367
imp 35445 35446
imp 854 35447
spec 371 8 2087
spec 35448 0 35449
mp 364 35450 2087
= 57 8
imp 237 34125
spec 194 57 2087
spec 35453 8 35454
mp 376 35455 2087
subst 512 8 57 2087 34646
mp 35452 35456 35457
intro 35458
mp 366 35451 35459
spec 34189 0 34190
mp 191 35461 2087
mp 192 35460 35462
intro 35463
intro 35464
intro 35465
gen 35466
gen 35467
mp 381 35443 35468
intro 35469
mp 247 2087 2087
intro 35471
intro 35472
mp 249 2087 35473
intro 35474
dne 35475
spec 246 8 35476
mp 364 35477 2087
mp 366 35478 2087
mp 109 2087 35479
intro 35480
intro 35481
intro 35482
intro 35483
gen 35484
gen 35485
mp 372 35470 35486
intro 35487
= 318 173
imp 35489 89
all 35490
imp 35491 89
s 173
+ 35493 0
= 35494 312
imp 35495 89
all 35496
imp 35497 89
imp 35498 89
imp 35492 35499
imp 35500 89
imp 35501 89
all 35502
imp 35503 89
imp 359 35504
all 35505
= 318 1
imp 35507 89
all 35508
imp 35509 89
= 300 312
imp 35511 89
all 35512
imp 35513 89
imp 35514 89
imp 35510 35515
imp 35516 89
imp 35517 89
all 35518
imp 35519 89
ind 359
spec 35518 1 2087
mp 308 35522 2087
intro 35523
mp 35520 35521 35524
= 318 262
imp 35526 89
all 35527
imp 35528 89
s 262
+ 35530 0
= 35531 312
imp 35532 89
all 35533
imp 35534 89
imp 35535 89
imp 35529 35536
imp 35537 89
imp 35538 89
all 35539
imp 35540 89
imp 484 35541
spec 355 8 2087
spec 35542 0 35543
mp 337 35544 2087
mp 353 2087 35545
intro 35546
gen 35547
mp 358 2087 35548
intro 35549
dne 35550
intro 35551
gen 35552
mp 35506 35525 35553
mp 360 35488 35554
intro 35555
= 34526 173
imp 35557 89
all 35558
imp 35559 89
s 9
* 35561 35561
= 35494 35562
imp 35563 89
all 35564
imp 35565 89
imp 35566 89
imp 35560 35567
imp 35568 89
spec 351 198 2087
* 35493 35493
= 10 35571
imp 35572 89
all 35573
imp 35574 89
imp 35575 89
imp 34539 35576
imp 35577 89
= 11 33884
imp 35579 89
all 35580
imp 35581 89
= 312 0
imp 35582 35583
imp 34539 35584
spec 219 34542 2087
spec 35585 9 35586
= 343 8
imp 35588 89
all 35589
imp 35590 89
imp 35591 89
= 11 256
imp 35593 89
all 35594
imp 35595 89
imp 35592 35596
spec 230 9 2087
spec 35597 34542 35598
mp 35499 35599 2087
mp 35560 35587 35600
mp 334 2087 2087
intro 35602
intro 35603
mp 336 2087 35604
intro 35605
dne 35606
mp 334 35601 35607
spec 325 198 2087
subst 35578 34542 9 35608 35609
mp 35569 35570 35610
intro 35611
mp 353 2087 35612
intro 35613
spec 351 0 2087
= 28 173
imp 35616 89
all 35617
imp 35618 89
imp 126 33900
imp 473 35620
= 34213 20
imp 35622 89
all 35623
imp 35624 89
imp 113 34262
imp 35625 35626
all 35627
spec 130 33916 2087
spec 35628 8 35629
spec 35621 9 35630
mp 330 35631 34981
spec 107 8 2087
mp 35619 35632 35633
mp 35492 2087 35634
mp 35498 35635 2087
intro 35636
mp 35501 35615 35637
intro 35638
mp 353 2087 35639
intro 35640
mp 35499 35614 35641
intro 35642
dne 35643
intro 35644
gen 35645
gen 35646
mp 356 35556 35647
intro 35648
spec 97 33916 2087
mp 322 2087 35650
spec 316 0 2087
mp 316 35651 35652
intro 35653
gen 35654
mp 326 35649 35655
intro 35656
s 33916
+ 35658 33188
= 35659 34542
spec 314 33188 2087
+ 310 4883
= 35662 0
+ 0 33916
+ 0 35664
+ 57 35665
= 0 312
* 300 300
* 3167 3167
= 35669 0
+ 300 35664
spec 3350 35664 33215
* 0 300
+ 3361 35673
* 8 3167
+ 4918 35675
= 35676 0
+ 300 35673
+ 3167 35675
= 35679 3348
= 35675 0
+ 58 33916
+ 34814 309
+ 0 309
= 35683 35684
spec 59 0 2087
refl 35682
law 35687
subst 35685 58 0 35686 35688
* 8 300
+ 34814 65
= 35690 35691
spec 80 0 2087
spec 79 57 35693
spec 35692 0 35694
subst 35681 35682 35664 35689 35695
refl 35678
law 35697
subst 35680 35673 35664 35696 35698
+ 0 35675
= 35676 35700
refl 35674
law 35702
subst 35701 3361 300 33237 35703
subst 35677 35678 35671 35699 35704
spec 3171 0 3172
spec 3170 300 35706
subst 35670 35674 35671 35705 35707
subst 35670 35671 35666 35672 35708
* 300 198
* 3167 9
= 35711 3168
refl 35710
law 35713
subst 35712 198 300 33786 35714
* 0 9
= 312 35716
refl 34542
law 35718
subst 35717 198 300 33786 35719
subst 35583 35710 35668 35715 35720
subst 35583 35668 35666 35709 35721
subst 35667 34542 35666 35722 35719
+ 57 33916
+ 35724 33188
+ 57 309
+ 35726 4883
= 35727 0
+ 33916 33188
+ 57 35729
+ 309 4883
+ 57 35731
= 35732 300
= 35731 0
+ 33916 0
+ 0 35735
+ 309 8
+ 8 35737
= 35738 11
= 318 35684
spec 18 33916 2087
spec 35740 0 35741
refl 35736
law 35743
subst 35739 35735 35664 35742 35744
+ 309 11
+ 8 318
= 35746 35747
+ 468 11
+ 8 469
= 35749 35750
all 35751
spec 37 33916 2087
spec 35752 0 35753
spec 35748 0 35754
subst 35734 35736 35665 35745 35755
refl 35730
law 35757
subst 35733 35729 35665 35756 35758
+ 35726 0
+ 57 318
= 35760 35761
spec 3351 33916 3352
spec 35762 33188 35763
subst 35728 35730 35666 35759 35764
= 35662 33037
= 310 0
+ 33916 57
spec 35740 57 35741
+ 309 57
= 0 35770
= 35770 0
+ 33916 1
s 35773
+ 309 1
s 35775
= 35776 198
add0 33916
law 35778
refl 35774
law 35780
subst 35777 35773 33916 35779 35781
addS 33916 1
law 35783
subst 35772 35774 35658 35782 35784
refl 35768
law 35786
subst 35771 35768 35658 35785 35787
subst 35767 35768 35724 35769 35788
refl 35659
law 35790
subst 35766 35658 35724 35789 35791
subst 35663 35725 35666 35765 35792
subst 35663 35666 34542 35723 35793
mp 35660 35661 35794
intro 35795
gen 35796
mp 317 35657 35797
intro 35798
+ 294 1
= 35800 1
spec 297 1 2087
= 35800 0
= 35800 2
mul0 1
law 35805
refl 35800
law 35807
subst 35804 294 1 35806 35808
subst 35803 5995 1 6005 35809
mp 35801 35802 35810
intro 35811
mp 299 2087 35812
= 3178 301
spec 303 1 2087
= 3178 0
= 0 301
refl 301
law 35818
subst 35817 301 57 3154 35819
subst 35816 57 301 35820 3182
mp 35814 35815 35821
intro 35822
mp 305 35813 35823
intro 35824
mp 308 35799 35825
intro 35826
imp 261 89
spec 279 0 2087
mp 250 2087 2087
mp 286 2087 2087
= 529 527
imp 35832 89
all 35833
imp 35834 89
= 28 527
imp 35836 89
all 35837
imp 35838 89
imp 5167 113
imp 35839 35840
spec 130 0 2087
spec 129 550 35842
spec 35841 251 35843
mp 255 35844 2087
= 5163 550
imp 35846 89
all 35847
imp 35848 89
imp 126 35849
imp 2026 35850
spec 3230 8 3244
spec 35851 20 35852
mp 2026 35853 3247
imp 267 89
imp 35855 34335
spec 230 20 2087
spec 35856 8 35857
mp 35828 35858 2087
mp 34288 35854 35859
mp 35835 35845 35860
mp 2072 35831 35861
intro 35862
mp 2075 35830 35863
intro 35864
mp 2078 35829 35865
intro 35866
mp 281 2087 35867
intro 35868
mp 261 2087 2087
mp 281 2087 35870
intro 35871
mp 35828 35869 35872
intro 35873
dne 35874
intro 35875
intro 35876
intro 35877
intro 35878
gen 35879
gen 35880
gen 35881
mp 293 35827 35882
intro 35883
mp 191 2087 5133
intro 35885
dne 35886
intro 35887
gen 35888
gen 35889
mp 231 35884 35890
intro 35891
mp 209 34660 30351
spec 34819 0 34820
subst 244 0 8 2087 34195
mp 109 35894 35895
mp 113 2087 35896
intro 35897
mp 416 35893 35898
intro 35899
gen 35900
gen 35901
mp 227 35892 35902
intro 35903
spec 34068 0 34069
spec 35016 8 35905
imp 34188 286
imp 126 35907
spec 215 8 2087
spec 35908 0 35909
mp 113 35910 2087
mp 192 35911 2087
mp 191 35906 35912
mp 209 35913 2087
mp 34931 34932 35914
intro 35915
dne 35916
intro 35917
intro 35918
gen 35919
gen 35920
mp 220 35904 35921
intro 35922
spec 203 0 2087
mp 197 35924 2087
spec 383 0 2087
+ 262 8
= 35927 0
= 0 138
refl 140
law 35930
subst 35929 140 20 2087 35931
subst 30061 20 140 35932 30063
= 35927 133
subst 512 8 198 2087 34646
+ 57 33671
+ 117 198
+ 132 9
= 0 35938
= 35938 0
+ 117 300
+ 132 3167
= 35942 0
+ 57 118
+ 57 30080
= 35945 300
spec 30159 0 30160
refl 35944
law 35948
subst 35946 118 33671 35947 35949
+ 132 300
+ 57 133
= 35951 35952
spec 33429 57 33430
spec 35953 0 35954
subst 35943 35944 35936 35950 35955
= 35938 133
refl 35937
law 35958
subst 35957 198 300 33786 35959
subst 35940 35941 35936 35956 35960
subst 35939 35937 35936 35961 35959
+ 35324 0
+ 35326 8
= 35964 0
+ 35326 0
= 35966 35952
spec 3351 117 3352
spec 35967 0 35968
subst 35965 35944 35936 35950 35969
= 35927 16
refl 257
law 35972
subst 35971 256 35324 35373 35973
subst 35928 35963 35936 35970 35974
subst 35928 35936 35937 35962 35975
subst 35934 198 8 35935 35976
subst 35928 140 20 35933 35977
mp 258 35926 35978
intro 35979
mp 385 2087 35980
intro 35981
gen 35982
mp 201 35925 35983
intro 35984
dne 35985
mp 261 2087 35986
intro 35987
= 117 0
= 117 118
subst 244 0 1 2087 34195
= 0 35357
add0 20
law 35993
refl 4971
law 35995
subst 35992 4971 20 35994 35996
subst 35990 1 0 35991 35997
subst 35989 28 8 2087 35998
mp 40 2087 35999
intro 36000
dne 36001
mp 261 2087 36002
intro 36003
mp 197 35988 36004
intro 36005
dne 36006
mp 261 2087 36007
intro 36008
gen 36009
mp 112 2087 36010
intro 36011
dne 36012
intro 36013
intro 36014
gen 36015
gen 36016
mp 216 35923 36017
intro 36018
= 11 173
imp 36020 89
all 36021
imp 36022 89
imp 228 36023
all 36024
imp 211 36025
all 36026
imp 102 89
imp 36028 839
all 36029
ind 211
mp 102 2087 30455
intro 36032
dne 36033
intro 36034
gen 36035
mp 36030 36031 36036
= 28 256
imp 36038 89
all 36039
imp 36040 89
= 11 262
imp 36042 89
all 36043
imp 36044 89
spec 180 0 2087
spec 179 20 36046
spec 34336 0 2087
= 263 9
imp 36049 89
all 36050
imp 36051 89
imp 34330 36052
spec 180 20 2087
spec 36053 0 36054
mp 126 36055 2087
subst 267 198 8 35935 36056
mp 261 2087 36057
intro 36058
mp 30343 36048 36059
mp 30347 36047 36060
subst 36045 198 8 35935 36061
mp 36041 2087 36062
intro 36063
gen 36064
mp 201 35925 36065
intro 36066
dne 36067
mp 36023 2087 36068
intro 36069
spec 102 9 2087
subst 35596 1 0 35991 36071
mp 36023 2087 36072
intro 36073
mp 197 36070 36074
intro 36075
dne 36076
intro 36077
gen 36078
intro 36079
gen 36080
mp 36027 36037 36081
mp 212 36019 36082
intro 36083
= 198 1
imp 36085 89
= 9 198
imp 36087 89
all 36088
imp 36089 89
imp 36086 36090
imp 203 36091
all 36092
= 1 1
imp 36094 89
= 1 198
imp 36096 89
all 36097
imp 36098 89
imp 36095 36099
ind 203
mp 36094 2087 2135
intro 36102
dne 36103
intro 36104
mp 36100 36101 36105
= 198 198
spec 36088 0 2087
refl 198
law 36109
mp 36107 36108 36110
intro 36111
intro 36112
intro 36113
gen 36114
mp 36093 36106 36115
mp 204 36084 36116
intro 36117
mp 191 35906 2087
spec 115 0 2087
spec 114 8 36120
subst 512 8 0 2087 34646
mp 244 36121 36122
mp 209 36119 36123
mp 34931 34932 36124
intro 36125
intro 36126
gen 36127
gen 36128
mp 195 36118 36129
intro 36130
nz 0
law 36132
+ 8 198
= 36134 4969
+ 0 9
= 36136 2
= 9 1
imp 36137 36138
+ 0 173
= 36140 16
= 173 8
imp 36141 36142
all 36143
spec 49 198 2087
spec 36144 1 36145
spec 36139 8 36146
+ 20 9
= 36148 0
+ 173 8
= 36150 0
= 0 4971
refl 4969
law 36153
subst 36152 4969 8 4975 36154
subst 36151 8 4969 36155 2087
+ 57 16
= 0 36150
+ 4889 8
= 36159 0
+ 57 21
= 36161 300
refl 3349
law 36163
subst 36162 11 16 33103 36164
spec 4914 0 4915
subst 36160 3349 36157 36165 36166
= 36150 16
refl 10
law 36169
subst 36168 9 3167 4985 36170
subst 36151 3348 36157 36167 36171
subst 36158 10 36157 36172 36170
+ 20 3167
= 36174 0
spec 4902 0 4908
subst 36175 3349 36157 36165 36176
= 36148 28
refl 36134
law 36179
subst 36178 198 300 33786 36180
subst 36149 33207 36157 36177 36181
subst 36149 36157 10 36173 36182
subst 36149 10 4969 36156 36183
mp 36135 36147 36184
mp 36085 36133 36185
mp 89 2087 36186
intro 36187
gen 36188
mp 184 2087 36189
intro 36190
dne 36191
intro 36192
gen 36193
mp 187 36131 36194
intro 36195
spec 34061 0 2087
+ 256 8
= 36198 198
= 0 140
refl 28
law 36201
subst 36200 28 8 2087 36202
subst 512 8 28 36203 34646
= 36198 0
+ 57 45
s 28
s 140
= 0 36208
= 36208 0
+ 45 57
+ 33411 57
= 36212 0
+ 0 4889
spec 33208 20 33210
+ 0 4966
+ 8 35352
= 36217 11
spec 33672 57 33673
refl 36216
law 36220
subst 36218 4966 4889 36219 36221
+ 33411 0
= 36223 4904
spec 25 20 33296
spec 36224 57 36225
subst 36213 36216 36214 36222 36226
subst 36213 36214 36206 36215 36227
s 45
= 0 36212
+ 45 1
s 36231
+ 33411 1
s 36233
= 36234 198
add0 45
law 36236
refl 36232
law 36238
subst 36235 36231 45 36237 36239
addS 45 1
law 36241
subst 36213 36232 36229 36240 36242
refl 36211
law 36244
subst 36230 36211 36229 36243 36245
= 36208 198
refl 36207
law 36248
subst 36247 28 45 33674 36249
subst 36210 36229 36211 36246 36250
subst 36210 36211 36206 36228 36251
subst 36209 36207 36206 36252 36249
+ 35324 8
= 36254 0
+ 57 140
= 36256 300
refl 4901
law 36258
subst 36257 28 45 33674 36259
= 35963 35944
spec 3351 20 3352
spec 36261 0 36262
subst 36255 4901 36206 36260 36263
= 36198 16
= 256 0
= 0 35352
= 35352 0
= 35358 198
refl 4972
law 36270
subst 36269 4971 20 35994 36271
addS 20 1
law 36273
subst 36268 4972 173 36272 36274
refl 4966
law 36276
subst 36267 4966 173 36275 36277
subst 36266 4966 4889 36219 36278
refl 174
law 36280
subst 36265 173 4889 36279 36281
subst 36205 4913 36206 36264 36282
subst 36205 36206 36207 36253 36283
subst 36199 28 8 36204 36284
mp 175 36197 36285
intro 36286
mp 34063 2087 36287
intro 36288
gen 36289
mp 112 2087 36290
intro 36291
dne 36292
intro 36293
gen 36294
gen 36295
mp 181 36196 36296
intro 36297
spec 135 0 2087
+ 118 8
= 36300 21
= 30081 118
= 30080 117
imp 36302 36303
+ 30042 20
+ 36305 0
= 36306 11
= 36305 8
imp 36307 36308
all 36309
spec 43 118 2087
spec 36310 20 36311
spec 36304 8 36312
+ 30080 20
= 36314 0
+ 138 8
= 0 36316
= 36316 0
+ 33414 8
= 36319 0
+ 8 33671
spec 35 117 33098
+ 20 30080
= 36323 28
refl 4904
law 36325
subst 36324 118 33671 35947 36326
+ 33414 0
= 36328 33424
spec 5018 117 5019
spec 36329 0 36330
subst 36320 4904 36321 36327 36331
subst 36320 36321 33412 36322 36332
= 36316 16
refl 164
law 36335
subst 36334 140 33411 33448 36336
subst 36318 36223 33412 36333 36337
subst 36317 164 33412 36338 36336
+ 33671 8
+ 8 132
+ 36341 20
= 36342 0
+ 36341 0
= 36344 33369
spec 25 117 33296
spec 36345 8 36346
subst 36343 33445 33412 33451 36347
= 36314 45
refl 36300
law 36350
subst 36349 118 33671 35947 36351
subst 36315 36340 33412 36348 36352
subst 36315 33412 164 36339 36353
subst 36315 164 21 2087 36354
mp 36301 36313 36355
mp 119 36299 36356
intro 36357
mp 137 2087 36358
intro 36359
gen 36360
mp 167 2087 36361
intro 36362
dne 36363
intro 36364
gen 36365
gen 36366
gen 36367
mp 172 36298 36368
intro 36369
= 35265 151
imp 36371 89
all 36372
imp 36373 89
= 35277 35106
imp 36375 89
all 36376
imp 36377 89
+ 32938 30034
+ 35106 36379
= 36380 151
spec 36376 36379 2087
+ 35178 70
+ 35125 36383
= 36384 32984
= 0 30042
+ 30055 20
= 0 36387
refl 30092
law 36389
subst 36388 30092 132 2087 36390
refl 132
law 36392
subst 36386 132 30092 36391 36393
* 36387 8
+ 35178 36395
+ 35125 36396
* 36387 0
= 36397 36398
= 0 30080
refl 118
law 36401
subst 36400 118 20 2087 36402
subst 30061 20 118 36403 30063
= 36397 0
* 0 30042
* 117 30042
+ 32938 36407
+ 36406 36408
+ 70 36409
* 30092 118
* 36387 30080
= 0 36412
= 36412 0
+ 8 30042
* 36415 33671
+ 20 30055
* 36417 36341
= 36418 0
+ 70 32938
+ 36406 36407
+ 36420 36421
+ 32927 35178
* 8 30055
* 132 30055
+ 36424 36425
+ 36423 36426
= 36427 0
+ 32938 36421
+ 70 36429
+ 35178 36426
+ 32927 36431
+ 32927 0
= 36432 36433
+ 36424 0
+ 35178 36435
+ 36424 35179
= 36436 36437
+ 36407 11
+ 36407 0
+ 8 36440
= 36439 36441
all 36442
spec 37 32938 2087
spec 36443 36406 36444
spec 36438 36407 36445
refl 36430
law 36447
subst 36434 36429 36409 36446 36448
+ 36423 0
+ 32927 35179
= 36450 36451
+ 32936 8
+ 36453 0
+ 32936 11
= 36454 36455
all 36456
spec 26 70 2087
spec 36457 32938 36458
spec 36452 36421 36459
subst 36428 36430 36410 36449 36460
* 8 33671
* 30042 33671
+ 36462 36463
* 20 36341
* 30055 36341
+ 36465 36466
= 36467 0
+ 36420 36463
+ 36423 36466
= 36470 36450
= 36466 0
+ 30043 35106
+ 30299 35125
= 36474 0
+ 36406 35106
+ 36424 35125
= 36477 36435
* 0 30055
= 30056 36479
spec 72 30042 2087
spec 36480 117 36481
refl 36476
law 36483
subst 36478 35106 36407 36482 36484
+ 0 35125
= 36474 36486
spec 36480 0 36481
refl 36473
law 36489
subst 36487 30043 36406 36488 36490
subst 36475 36476 36421 36485 36491
* 30055 11
+ 30299 30056
= 36493 36494
spec 30405 0 30406
spec 36495 117 36496
subst 36472 36473 36421 36492 36497
refl 36469
law 36499
subst 36471 36463 36421 36498 36500
+ 0 36466
= 36467 36502
= 36465 0
+ 65 32938
+ 75 35178
= 36506 35180
refl 36505
law 36508
subst 36507 65 70 34146 36509
all 33088
spec 80 8 2087
spec 36511 0 36512
spec 78 117 36513
subst 36504 36505 36420 36510 36514
refl 36464
law 36516
subst 36503 36462 36420 36515 36517
subst 36468 36469 36422 36501 36518
* 36417 0
+ 76 30056
= 36520 36521
* 140 0
+ 842 65
= 36523 36524
all 36525
spec 86 8 2087
spec 36526 30042 36527
spec 36522 33671 36528
subst 36419 36464 36422 36519 36529
subst 36419 36422 36410 36461 36530
* 36415 118
* 36417 30080
= 36533 36520
refl 36532
law 36535
subst 36534 118 33671 35947 36536
* 0 30080
= 36412 36538
+ 0 30055
= 30294 36540
spec 18 30042 2087
spec 36541 8 36542
refl 36411
law 36544
subst 36539 30092 36415 36543 36545
subst 36414 36532 36416 36537 36546
subst 36414 36416 36410 36531 36547
subst 36413 36411 36410 36548 36545
+ 36406 32938
+ 70 36550
+ 36407 36551
+ 36424 35178
+ 32927 36553
+ 36425 36554
= 36555 0
+ 36407 36550
+ 70 36557
+ 36425 36553
+ 32927 36559
= 36560 36433
= 36559 0
+ 36407 32938
+ 36406 36563
+ 36425 35178
+ 36424 36565
= 36566 36435
+ 36425 0
+ 0 36425
= 36568 36569
spec 18 36407 2087
spec 36570 32938 36571
refl 36564
law 36573
subst 36567 36563 36408 36572 36574
+ 36425 36435
+ 36424 36568
= 36576 36577
* 30042 30272
+ 36579 11
+ 36579 0
+ 8 36581
= 36580 36582
all 36583
spec 37 36407 2087
spec 36584 36406 36585
spec 36578 32938 36586
subst 36562 36564 36409 36575 36587
refl 36558
law 36589
subst 36561 36557 36409 36588 36590
+ 36425 36433
+ 32927 36568
= 36592 36593
spec 36584 70 36585
spec 36594 36550 36595
subst 36556 36558 36410 36591 36596
* 30092 0
+ 32938 36598
+ 36407 36599
+ 36425 36396
= 36601 36568
= 36396 0
+ 70 36406
+ 32938 36604
+ 32927 36424
+ 35178 36606
= 36607 0
+ 32938 36406
+ 70 36609
+ 35178 36424
+ 32927 36611
= 36612 36433
spec 35181 36406 35182
refl 36610
law 36615
subst 36613 36609 36550 36614 36616
+ 35178 36433
= 36618 36451
spec 36443 70 36444
spec 36619 36406 36620
subst 36608 36610 36551 36617 36621
= 36396 35179
= 36395 0
* 36415 0
* 36417 8
= 36626 0
+ 65 30043
+ 75 30299
= 36629 0
+ 70 30043
+ 32927 30299
= 36632 36433
refl 36631
law 36634
subst 36633 30043 36406 36488 36635
= 36629 30372
refl 36628
law 36638
subst 36637 65 70 34146 36639
subst 36630 36631 36604 36636 36640
spec 36522 0 36528
subst 36627 36628 36604 36641 36642
= 36395 70
refl 36598
law 36645
subst 36644 30092 36415 36543 36646
subst 36624 36625 36604 36643 36647
refl 36599
law 36649
subst 36623 36598 36604 36648 36650
subst 36603 36605 36551 36622 36651
refl 36600
law 36653
subst 36602 36599 36551 36652 36654
+ 0 36396
= 36397 36656
+ 35106 36599
refl 36658
law 36659
subst 36657 35106 36407 36482 36660
subst 36405 36600 36552 36655 36661
subst 36405 36552 36410 36597 36662
subst 36405 36410 36411 36549 36663
subst 36399 118 20 36404 36664
subst 36385 30092 132 36394 36665
mp 36381 36382 36666
intro 36667
mp 36378 2087 36668
intro 36669
gen 36670
mp 121 2087 36671
intro 36672
dne 36673
mp 36374 2087 36674
intro 36675
gen 36676
mp 136 2087 36677
intro 36678
dne 36679
intro 36680
intro 36681
gen 36682
gen 36683
gen 36684
gen 36685
mp 163 36370 36686
intro 36687
+ 30042 117
+ 36689 0
= 36690 138
imp 36691 89
all 36692
imp 36693 89
+ 30055 132
+ 36695 0
= 36696 36689
imp 36697 89
all 36698
imp 36699 89
+ 36689 11
= 36701 138
spec 36698 11 2087
+ 36695 21
= 36704 33671
+ 36387 0
= 36704 36706
= 36704 0
+ 117 30042
+ 8 36709
+ 0 36710
+ 30092 118
+ 36387 30080
= 0 36713
= 36713 0
+ 36415 33671
+ 36417 36341
= 36717 0
+ 0 36709
+ 8 36719
spec 35 36709 33098
+ 30042 33671
+ 8 36722
+ 30055 36341
+ 20 36724
= 36725 28
= 36724 0
+ 0 36689
+ 8 36695
= 36729 11
spec 36541 117 36542
refl 36728
law 36732
subst 36730 36689 36709 36731 36733
+ 30055 11
+ 8 30294
= 36735 36736
+ 30272 11
+ 8 30306
= 36738 36739
all 36740
spec 37 30042 2087
spec 36741 0 36742
spec 36737 117 36743
subst 36727 36728 36719 36734 36744
refl 36723
law 36746
subst 36726 36722 36719 36745 36747
+ 36417 0
+ 20 30294
= 36749 36750
spec 5018 30042 5019
spec 36751 33671 36752
subst 36718 36723 36720 36748 36753
subst 36718 36720 36711 36721 36754
+ 36415 118
+ 36417 30080
= 36757 36749
refl 36756
law 36759
subst 36758 118 33671 35947 36760
+ 0 30080
= 36713 36762
refl 36712
law 36764
subst 36763 30092 36415 36543 36765
subst 36715 36756 36716 36761 36766
subst 36715 36716 36711 36755 36767
subst 36714 36712 36711 36768 36765
+ 36709 16
+ 132 30055
+ 36771 33350
= 36772 0
+ 0 36415
+ 117 36774
+ 8 36417
+ 132 36776
= 36777 0
+ 117 36415
+ 0 36779
+ 132 36417
+ 8 36781
= 36782 11
spec 33425 30042 33431
refl 36780
law 36785
subst 36783 36779 36710 36784 36786
spec 33370 36415 33436
subst 36778 36780 36711 36787 36788
+ 30042 16
+ 117 36790
+ 30055 33350
+ 132 36792
= 36793 133
= 36792 0
+ 0 30092
+ 8 36387
= 36797 11
refl 36796
law 36799
subst 36798 30092 36415 36543 36800
spec 36737 8 36743
subst 36795 36796 36774 36801 36802
refl 36791
law 36804
subst 36794 36790 36774 36803 36805
+ 36771 0
+ 132 30294
= 36807 36808
spec 33461 30042 33462
spec 36809 16 36810
subst 36773 36791 36775 36806 36811
subst 36773 36775 36711 36789 36812
+ 36709 11
+ 36771 21
= 36815 36807
refl 36814
law 36817
subst 36816 11 16 33103 36818
= 36704 33496
refl 36701
law 36821
subst 36820 36689 36709 36731 36822
subst 36708 36814 36770 36819 36823
subst 36708 36770 36711 36813 36824
subst 36708 36711 36712 36769 36825
subst 36707 118 20 36404 36826
subst 36705 30092 132 36394 36827
mp 36702 36703 36828
intro 36829
mp 36700 2087 36830
intro 36831
gen 36832
mp 121 2087 36833
intro 36834
dne 36835
mp 36694 2087 36836
intro 36837
gen 36838
mp 136 2087 36839
intro 36840
dne 36841
intro 36842
intro 36843
gen 36844
gen 36845
gen 36846
gen 36847
mp 150 36688 36848
intro 36849
= 33368 20
spec 34311 11 2087
+ 30042 21
= 36853 0
= 36853 16
= 0 132
= 0 36305
refl 30080
law 36858
subst 36857 30080 117 2087 36859
refl 117
law 36861
subst 36856 117 30080 36860 36862
+ 0 36341
+ 36305 8
= 0 36865
= 36865 0
+ 20 30042
+ 36868 8
= 36869 0
+ 8 30158
spec 35 132 33098
+ 20 30092
= 36873 28
+ 0 30042
= 30098 36875
spec 18 132 2087
spec 36876 0 36877
refl 33369
law 36879
subst 36874 133 30158 36878 36880
+ 36868 0
+ 20 30098
= 36882 36883
spec 5018 132 5019
spec 36884 0 36885
subst 36870 33369 36871 36881 36886
subst 36870 36871 36864 36872 36887
= 36865 16
spec 36876 8 36877
refl 30081
law 36891
subst 36889 30080 36341 36890 36892
subst 36867 36344 36864 36888 36893
subst 36866 30081 36864 36894 36892
+ 132 16
+ 30042 33350
= 36897 0
+ 8 36305
= 36899 11
refl 36762
law 36901
subst 36900 30080 36341 36890 36902
all 36737
spec 37 132 2087
spec 36904 0 36905
spec 33428 8 36906
subst 36898 36762 36864 36903 36907
= 36853 30098
refl 33368
law 36910
subst 36909 11 16 33103 36911
subst 36854 36896 36864 36908 36912
subst 36854 36864 30081 36895 36913
subst 36855 30080 117 36863 36914
subst 36854 118 20 36404 36915
mp 36851 36852 36916
intro 36917
mp 34313 2087 36918
intro 36919
gen 36920
mp 121 2087 36921
intro 36922
dne 36923
mp 34810 2087 36924
intro 36925
gen 36926
mp 121 2087 36927
intro 36928
dne 36929
intro 36930
intro 36931
gen 36932
gen 36933
gen 36934
mp 131 36850 36935
intro 36936
= 4969 0
spec 111 1 2087
= 4971 0
subst 36940 8 0 2087 4975
mp 36938 36939 36941
intro 36942
intro 36943
gen 36944
gen 36945
mp 116 36937 36946
intro 36947
= 524 198
spec 105 57 2087
= 0 9
subst 36951 198 300 33786 36110
subst 33774 300 198 36952 33254
mp 36949 36950 36953
intro 36954
gen 36955
mp 108 36948 36956
intro 36957
spec 100 0 2087
spec 6 0 2087
mp 6 36959 36960
intro 36961
gen 36962
mp 103 36958 36963
intro 36964
spec 95 1 2087
mp 3 36966 33778
intro 36967
gen 36968
mp 98 36965 36969
intro 36970
spec 90 1 2087
mul0 0
law 36973
mp 52 36972 36974
intro 36975
gen 36976
mp 93 36971 36977
intro 36978
* 531 8
= 36980 0
* 0 21
* 8 531
= 36983 0
+ 5074 70
+ 32938 32927
= 36986 0
+ 76 70
+ 153 32927
= 36989 34715
spec 72 0 2087
spec 71 8 36991
refl 36988
law 36993
subst 36990 70 65 36992 36994
+ 0 32927
= 36986 36996
spec 71 20 36991
refl 36985
law 36999
subst 36997 5074 76 36998 37000
subst 36987 36988 83 36995 37001
* 8 118
+ 32938 65
= 37003 37004
spec 79 20 35693
spec 37005 8 37006
subst 36984 36985 83 37002 37007
* 531 0
* 0 531
= 37009 37010
spec 72 21 2087
spec 37011 0 37012
subst 36981 36982 83 37008 37013
gen 37014
gen 37015
gen 37016
mp 87 36979 37017
intro 37018
* 20 36134
* 20 198
+ 75 37021
= 37020 37022
imp 78 37023
all 37024
* 8 2
* 8 1
+ 65 37027
= 37026 37028
ind 78
* 20 4969
= 37031 0
= 75 0
+ 65 1
+ 75 1
+ 75 0
= 37035 37036
= 0 34759
mul0 8
law 37039
refl 37027
law 37041
subst 37038 37027 1 37040 37042
refl 37034
law 37044
subst 37037 1 37027 37043 37045
= 0 37035
add0 65
law 37048
subst 37047 37034 65 37049 37045
subst 37033 37034 37028 37046 37050
= 37031 76
refl 37026
law 37053
subst 37052 2 0 33778 37054
subst 37032 65 37028 37051 37055
mp 37029 37030 37056
* 117 36148
= 37058 0
* 20 12
s 21
* 117 37061
= 37062 0
+ 74 20
* 117 21
+ 37065 117
= 37066 0
+ 77 20
+ 32930 153
+ 37069 117
= 37070 0
+ 76 20
+ 75 37072
+ 153 117
+ 32930 37074
= 37075 34240
* 117 9
= 0 37077
mulS 20 0
law 37079
refl 37021
law 37081
subst 37078 37021 37072 37080 37082
refl 37073
law 37084
subst 37076 37072 37021 37083 37085
+ 37069 0
+ 32930 34715
= 37087 37088
+ 34249 8
+ 37090 0
+ 34249 11
= 37091 37092
all 37093
spec 26 75 2087
spec 37094 76 37095
spec 37089 20 37096
subst 37071 37073 37022 37086 37097
= 37066 33671
refl 37064
law 37100
subst 37099 74 77 2087 37101
subst 37067 37068 37022 37098 37102
mulS 20 11
law 37104
subst 37063 37064 37022 37103 37105
= 37058 842
addS 8 0
law 37108
refl 37020
law 37110
subst 37107 36134 12 37109 37111
subst 37059 37060 37022 37106 37112
intro 37113
gen 37114
mp 37025 37057 37115
gen 37116
gen 37117
mp 81 37019 37118
intro 37119
* 8 198
* 198 8
= 37121 37122
imp 71 37123
all 37124
= 51 54
ind 71
= 37027 0
subst 34865 54 1 34863 34867
subst 37128 1 54 37129 36974
mp 37126 37127 37130
* 20 9
= 37132 0
+ 65 8
+ 75 20
= 37135 0
+ 70 8
* 9 20
= 0 37138
spec 68 0 2087
spec 67 8 37140
refl 37122
law 37142
subst 37139 37122 37137 37141 37143
= 37135 45
refl 37134
law 37146
subst 37145 65 70 2087 37147
subst 37136 37137 37122 37144 37148
mulS 8 0
law 37150
subst 37133 37134 37122 37149 37151
intro 37152
gen 37153
mp 37125 37131 37154
gen 37155
mp 73 37120 37156
intro 37157
* 9 198
+ 37121 198
= 37159 37160
imp 67 37161
all 37162
* 198 1
+ 51 1
= 37164 37165
ind 67
* 9 1
= 37168 0
+ 37027 1
= 0 37170
add0 51
law 37172
refl 37165
law 37174
subst 37171 37165 51 37173 37175
= 0 37027
refl 51
law 37178
subst 37177 51 1 36974 37179
subst 34130 51 37165 37176 37180
mul0 198
law 37182
subst 37169 1 37165 37181 37183
mp 37166 37167 37184
* 173 9
= 37186 0
+ 64 9
* 173 8
+ 37189 173
= 37190 0
+ 66 9
+ 75 8
+ 37193 173
= 37194 0
+ 66 8
s 37196
+ 37193 20
s 37198
= 37199 0
+ 37134 0
s 37201
+ 37135 8
s 37203
= 37204 0
+ 37134 198
+ 37135 9
= 37207 36136
= 0 37132
refl 37121
law 37210
subst 37209 37121 37134 37151 37211
refl 37206
law 37213
subst 37208 37134 37121 37212 37214
= 0 37207
addS 37134 0
law 37217
subst 37216 37206 37202 37218 37214
subst 37205 37206 37160 37215 37219
= 37199 198
+ 37193 0
+ 37036 8
= 37222 37223
+ 32930 8
+ 37225 0
+ 34240 8
= 37226 37227
all 37228
spec 32 65 2087
spec 37229 0 37230
spec 37224 8 37231
refl 37197
law 37233
subst 37221 37196 37201 37232 37234
subst 37200 37202 37160 37220 37235
addS 66 8
law 37237
subst 37195 37197 37160 37236 37238
= 37190 36140
refl 37188
law 37241
subst 37240 64 66 2087 37242
subst 37191 37192 37160 37239 37243
mulS 9 0
law 37245
subst 37187 37188 37160 37244 37246
intro 37247
gen 37248
mp 37163 37185 37249
gen 37250
mp 69 37158 37251
intro 37252
* 57 198
= 37254 198
imp 62 37255
all 37256
* 57 1
= 37258 1
ind 62
mul0 57
law 37261
mp 37259 37260 37262
* 57 9
= 37264 0
+ 61 57
+ 3365 57
= 37267 0
+ 61 1
s 37269
+ 3365 1
s 37271
= 37272 0
subst 35028 61 0 2087 35030
= 37272 198
add0 61
law 37276
refl 37270
law 37278
subst 37275 37269 61 37277 37279
subst 37273 35018 198 37274 37280
addS 61 1
law 37282
subst 37268 37270 198 37281 37283
mulS 57 0
law 37285
subst 37265 37266 198 37284 37286
intro 37287
gen 37288
mp 37257 37263 37289
mp 63 37253 37290
intro 37291
= 34814 0
+ 51 0
+ 37027 8
= 37295 0
= 37295 16
refl 37294
law 37298
subst 37297 51 1 36974 37299
subst 37296 5 0 36960 37300
mulS 0 1
law 37302
subst 37293 37294 0 37301 37303
gen 37304
mp 60 37292 37305
intro 37306
* 1 198
= 37308 1
imp 55 37309
all 37310
= 294 1
ind 55
mp 37312 37313 35806
* 1 9
= 37315 0
+ 54 1
+ 34864 1
= 37318 0
add0 54
law 37320
subst 37319 54 1 2087 37321
mulS 1 0
law 37323
subst 37316 37317 1 37322 37324
intro 37325
gen 37326
mp 37311 37314 37327
mp 56 37307 37328
intro 37329
gen 36974
mp 53 37330 37331
intro 37332
= 118 28
= 117 20
imp 37334 37335
= 133 11
= 132 8
imp 37337 37338
all 37339
spec 43 20 2087
spec 37340 8 37341
spec 37336 0 37342
= 140 0
= 33411 0
spec 17 8 33253
subst 37345 16 11 37346 2087
subst 37344 45 11 37347 33674
mp 39 37343 37348
intro 37349
gen 37350
gen 37351
gen 37352
mp 50 37333 37353
intro 37354
+ 20 198
= 37356 36134
imp 37357 40
imp 41 37358
all 37359
= 4969 2
imp 37361 109
ind 41
subst 36940 2 0 33778 2087
subst 34187 4969 0 37364 36155
intro 37365
mp 37362 37363 37366
= 36207 12
inj 28 11
law 37369
+ 117 9
= 37371 0
subst 37372 36134 12 37109 2087
= 0 37371
addS 20 0
law 37375
refl 37356
law 37377
subst 37374 37356 36207 37376 37378
subst 36210 37356 12 37373 37379
mp 37368 37370 37380
mp 39 2087 37381
intro 37382
intro 37383
gen 37384
mp 37360 37367 37385
gen 37386
gen 37387
mp 44 37355 37388
intro 37389
+ 117 21
= 37391 0
+ 531 8
= 37393 0
+ 33350 0
+ 30148 0
= 37396 33366
spec 5018 20 5019
spec 37397 0 37398
= 37393 16
spec 33672 8 33673
refl 22
law 37402
subst 37400 21 33350 37401 37403
subst 37394 37395 34 37399 37404
= 0 37393
+ 531 0
= 37407 33365
spec 33474 8 33475
spec 37408 0 37409
subst 37406 22 23 37410 37403
subst 37392 22 34 37405 37411
gen 37412
gen 37413
gen 37414
mp 38 37390 37415
intro 37416
+ 20 16
+ 140 20
= 0 37419
spec 33474 0 33475
spec 5017 8 37421
refl 29
law 37423
subst 37420 29 37418 37422 37424
= 37391 118
refl 23
law 37427
subst 37426 11 16 33103 37428
subst 37392 37418 29 37425 37429
subst 37394 23 29 37430 37410
gen 37431
gen 37432
gen 37433
mp 33 37417 37434
intro 37435
+ 21 198
+ 20 36134
= 37437 37438
imp 24 37439
all 37440
+ 11 1
+ 8 2
= 37442 37443
ind 24
+ 21 1
= 37446 0
= 21 28
= 0 4969
refl 2
law 37450
subst 37449 2 0 33778 37451
refl 11
law 37453
subst 37448 0 2 37452 37454
add0 11
law 37456
subst 37447 11 37443 37455 37457
mp 37444 37445 37458
+ 531 9
= 37460 0
s 22
s 37393
= 37463 0
s 23
s 37391
= 37466 0
+ 20 12
+ 117 37061
= 37469 118
= 0 36148
subst 37471 36134 12 37109 36180
refl 37468
law 37473
subst 37470 12 36134 37472 37474
= 0 37469
addS 20 11
law 37477
subst 37476 37468 37465 37478 37474
subst 37467 37468 37438 37475 37479
= 37463 198
refl 37462
law 37482
subst 37481 22 23 2087 37483
subst 37464 37465 37438 37480 37484
addS 21 0
law 37486
subst 37461 37462 37438 37485 37487
intro 37488
gen 37489
mp 37441 37459 37490
gen 37491
gen 37492
mp 27 37436 37493
intro 37494
+ 198 8
= 36134 37496
imp 17 37497
all 37498
= 2 5
ind 17
= 0 30082
refl 5
law 37503
subst 37502 5 0 36960 37504
subst 36938 0 5 37505 33778
mp 37500 37501 37506
= 37061 0
s 16
+ 9 20
= 0 37510
spec 14 0 2087
spec 13 8 37512
refl 37496
law 37514
subst 37511 37496 37509 37513 37515
= 37061 198
refl 12
law 37518
subst 37517 11 16 2087 37519
subst 37508 37509 37496 37516 37520
subst 36149 12 37496 37521 37109
intro 37522
gen 37523
mp 37499 37507 37524
gen 37525
mp 19 37495 37526
intro 37527
+ 9 198
s 36134
= 37529 37530
imp 13 37531
all 37532
+ 198 1
= 37534 33775
ind 13
+ 9 1
= 37537 0
subst 36087 0 2 37452 36110
add0 198
law 37540
subst 37538 198 33775 37539 37541
mp 37535 37536 37542
+ 173 9
= 37544 0
s 10
s 36150
= 37547 0
s 12
s 37061
= 37550 198
refl 37549
law 37552
subst 37551 12 36134 37472 37553
= 37547 198
refl 37546
law 37556
subst 37555 10 12 2087 37557
subst 37548 37549 37530 37554 37558
addS 9 0
law 37560
subst 37545 37546 37530 37559 37561
intro 37562
gen 37563
mp 37533 37543 37564
gen 37565
mp 15 37528 37566
intro 37567
+ 1 198
= 37569 198
imp 6 37570
all 37571
= 5995 1
ind 6
mp 37573 37574 6005
+ 1 9
= 37576 0
s 5
s 30082
= 37579 198
refl 37578
law 37581
subst 37580 5 0 2087 37582
addS 1 0
law 37584
subst 37577 37578 198 37583 37585
intro 37586
gen 37587
mp 37572 37575 37588
mp 7 37568 37589
intro 37590
gen 33778
mp 4 37591 37592"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (((∀ n1 : Nat, ((((Nat.succ n0) + n1) = (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + (Nat.succ 0))) + 0)) + 0)) + (Nat.succ 0))) → False)) → False) → ((∀ n1 : Nat, (((((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False) → (((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → ((∃ n1 : Nat, (((Nat.succ n0) + n1) = (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + (Nat.succ 0))) + 0)) + 0)) + (Nat.succ 0)))) → (∃ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))) ∧ ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) ∧ (∃ n2 : Nat, ((n1 + n2) = ((Nat.succ (Nat.succ 0)) * n0))))))))) :=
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
