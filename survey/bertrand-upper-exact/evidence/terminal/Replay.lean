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
v n3
s 23
+ 24 3
v n4
s 26
* 27 5
s 28
= 25 29
imp 30 9
all 31
imp 32 9
* 3 29
+ 34 23
= 13 35
imp 36 9
all 37
imp 38 9
imp 39 9
imp 33 40
imp 41 9
s 13
+ 43 3
v n6
= 44 45
imp 46 9
all 47
imp 48 9
s 5
+ 50 3
* 43 23
s 52
= 51 53
imp 54 9
all 55
imp 56 9
* 3 53
+ 58 5
= 26 59
imp 60 9
all 61
imp 62 9
imp 63 9
imp 57 64
imp 65 9
= 4 26
imp 67 9
all 68
imp 69 9
* 5 3
v n5
= 71 72
imp 73 9
all 74
imp 75 9
= 3 1
imp 77 9
= 3 26
imp 78 79
imp 76 80
all 81
imp 82 9
imp 70 83
imp 84 9
+ 72 3
= 86 1
imp 87 9
all 88
imp 89 9
= 13 0
imp 90 91
v n9
= 93 0
imp 94 91
v n8
= 44 96
imp 97 9
all 98
imp 99 9
v n10
* 5 101
s 102
+ 103 3
s 43
* 105 23
s 106
= 104 107
imp 108 9
all 109
imp 110 9
* 3 107
+ 112 102
= 26 113
imp 114 9
all 115
imp 116 9
imp 117 9
imp 111 118
imp 119 9
imp 66 120
imp 100 121
all 122
all 123
s 45
* 125 5
s 126
= 25 127
imp 128 9
all 129
imp 130 9
* 3 127
+ 132 23
= 13 133
imp 134 9
all 135
imp 136 9
imp 137 9
imp 131 138
imp 139 9
imp 140 9
imp 124 141
imp 142 9
imp 143 9
imp 22 144
imp 145 9
imp 146 9
all 147
imp 148 9
imp 149 9
all 150
imp 151 9
* 3 5
= 153 101
imp 154 9
imp 152 155
imp 156 9
imp 157 9
all 158
imp 159 9
= 4 72
imp 161 9
all 162
imp 163 9
imp 94 9
* 72 3
= 166 5
imp 167 9
all 168
imp 169 9
imp 170 9
imp 165 171
imp 164 172
imp 173 9
imp 160 174
imp 175 9
imp 176 9
imp 95 177
imp 178 9
imp 179 9
imp 92 180
imp 181 9
imp 182 9
all 183
imp 184 9
imp 85 185
imp 85 9
= 5 0
imp 187 188
imp 189 9
imp 186 190
imp 191 9
* 5 96
s 193
+ 194 3
= 195 107
imp 196 9
all 197
imp 198 9
+ 112 193
= 26 200
imp 201 9
all 202
imp 203 9
imp 204 9
imp 199 205
imp 206 9
imp 66 207
imp 49 208
all 209
all 210
imp 42 9
imp 211 212
imp 213 9
imp 214 9
imp 22 215
imp 216 9
imp 217 9
all 218
imp 219 9
imp 220 9
all 221
imp 222 9
* 23 5
s 224
+ 225 3
s 27
* 227 72
s 228
= 226 229
imp 230 9
all 231
imp 232 9
* 3 229
+ 234 224
= 45 235
imp 236 9
all 237
imp 238 9
imp 239 9
imp 233 240
imp 241 9
imp 242 9
imp 223 243
imp 244 9
imp 245 9
imp 192 246
imp 247 9
imp 248 9
all 249
imp 250 9
imp 251 9
all 252
imp 253 9
imp 66 254
imp 49 255
all 256
all 257
imp 258 9
imp 42 259
imp 260 9
imp 261 9
imp 22 262
imp 263 9
imp 264 9
all 265
imp 266 9
imp 267 9
all 268
imp 269 9
imp 270 9
all 271
imp 272 9
all 273
all 274
v n7
= 25 276
imp 277 9
all 278
imp 279 9
* 24 26
s 281
= 44 282
imp 283 9
all 284
imp 285 9
* 3 282
+ 287 13
= 72 288
imp 289 9
all 290
imp 291 9
imp 292 9
imp 286 293
imp 294 9
s 24
* 296 26
s 297
= 51 298
imp 299 9
all 300
imp 301 9
* 3 298
+ 303 5
= 72 304
imp 305 9
all 306
imp 307 9
imp 308 9
imp 302 309
imp 310 9
+ 96 23
s 312
= 4 313
imp 314 9
all 315
imp 316 9
+ 93 26
s 318
= 71 319
imp 320 9
all 321
imp 322 9
= 3 313
imp 78 324
imp 323 325
all 326
imp 327 9
imp 317 328
imp 329 9
+ 276 13
s 331
* 5 332
= 3 333
imp 330 334
imp 330 9
= 3 5
imp 336 337
imp 338 9
imp 335 339
imp 340 9
imp 311 341
imp 295 342
imp 280 343
all 344
all 345
all 346
imp 347 9
imp 42 348
imp 349 9
imp 350 9
imp 22 351
imp 352 9
imp 353 9
all 354
imp 355 9
imp 356 9
all 357
imp 358 9
imp 359 9
all 360
imp 361 9
all 362
all 363
= 4 24
imp 365 9
all 366
imp 367 9
= 71 27
imp 369 9
all 370
imp 371 9
= 3 24
imp 78 373
imp 372 374
all 375
imp 376 9
imp 368 377
imp 378 9
* 5 43
= 3 380
imp 379 381
imp 379 9
imp 383 337
imp 384 9
imp 382 385
imp 386 9
imp 311 387
imp 295 388
imp 280 389
all 390
all 391
all 392
imp 393 9
imp 42 394
imp 395 9
imp 396 9
imp 22 397
imp 398 9
imp 399 9
all 400
imp 401 9
imp 402 9
all 403
imp 404 9
imp 405 9
all 406
imp 407 9
all 408
imp 409 9
imp 364 410
imp 411 9
imp 412 9
imp 275 413
imp 414 9
s 2
+ 416 3
= 417 26
imp 418 9
all 419
imp 420 9
= 4 5
imp 422 9
all 423
imp 424 9
= 71 13
imp 426 9
all 427
imp 428 9
imp 78 337
imp 429 430
all 431
imp 432 9
imp 425 433
imp 434 9
s 72
+ 436 3
= 437 5
imp 438 9
all 439
imp 440 9
* 2 72
s 442
+ 443 3
= 444 5
imp 445 9
all 446
imp 447 9
imp 441 448
imp 435 449
all 450
= 416 0
imp 452 91
+ 1 3
= 454 416
imp 455 9
all 456
imp 457 9
= 51 416
imp 459 9
all 460
imp 461 9
* 416 23
+ 463 3
* 2 26
= 464 465
imp 466 9
imp 462 467
imp 468 9
imp 469 9
all 470
imp 471 9
imp 458 472
imp 473 9
imp 453 474
imp 475 9
s 465
+ 477 3
= 478 26
imp 479 9
all 480
imp 481 9
imp 482 188
+ 26 3
= 484 465
imp 485 9
all 486
imp 487 9
+ 276 23
* 2 276
= 489 490
v n12
* 2 492
= 44 493
imp 494 9
all 495
imp 496 9
* 43 5
s 498
+ 499 3
= 500 107
imp 501 9
all 502
imp 503 9
+ 112 498
= 26 505
imp 506 9
all 507
imp 508 9
imp 509 9
imp 504 510
imp 511 9
imp 66 512
imp 497 513
all 514
all 515
* 2 101
s 517
* 518 5
s 519
= 437 520
imp 521 9
all 522
imp 523 9
* 3 520
+ 525 72
= 13 526
imp 527 9
all 528
imp 529 9
imp 530 9
imp 524 531
imp 532 9
imp 533 9
imp 516 534
imp 535 9
imp 536 9
imp 22 537
imp 538 9
imp 539 9
all 540
imp 541 9
imp 542 9
all 543
imp 544 9
= 44 492
imp 546 9
all 547
imp 548 9
imp 549 513
all 550
all 551
+ 27 3
s 101
* 554 5
s 555
= 553 556
imp 557 9
all 558
imp 559 9
* 3 556
+ 561 26
= 13 562
imp 563 9
all 564
imp 565 9
imp 566 9
imp 560 567
imp 568 9
imp 569 9
imp 552 570
imp 571 9
imp 572 9
imp 22 573
imp 574 9
imp 575 9
all 576
imp 577 9
imp 578 9
all 579
imp 580 9
imp 100 513
all 582
all 583
imp 584 141
imp 585 9
imp 586 9
imp 22 587
imp 588 9
imp 589 9
all 590
imp 591 9
imp 592 9
all 593
imp 594 9
* 71 72
= 596 13
imp 597 9
imp 595 598
imp 599 9
imp 600 9
imp 581 601
imp 602 9
imp 603 9
imp 545 604
imp 605 9
imp 606 9
imp 491 607
imp 608 9
imp 609 9
all 610
imp 611 9
imp 612 9
all 613
imp 614 9
imp 615 9
all 616
imp 617 9
imp 618 9
all 619
imp 620 9
imp 488 621
imp 622 9
imp 483 623
imp 624 9
s 436
* 626 5
s 627
= 25 628
imp 629 9
all 630
imp 631 9
* 3 628
+ 633 23
= 13 634
imp 635 9
all 636
imp 637 9
imp 638 9
imp 632 639
imp 640 9
s 276
= 44 642
imp 643 9
all 644
imp 645 9
= 96 0
imp 647 91
= 153 93
imp 649 9
imp 152 650
imp 651 9
imp 652 9
all 653
imp 654 9
imp 647 9
imp 656 171
imp 164 657
imp 658 9
imp 655 659
imp 660 9
imp 661 9
imp 648 662
imp 663 9
imp 664 9
imp 92 665
imp 666 9
imp 667 9
all 668
imp 669 9
imp 85 670
imp 671 190
imp 672 9
imp 673 246
imp 674 9
imp 675 9
all 676
imp 677 9
imp 678 9
all 679
imp 680 9
imp 66 681
imp 646 682
all 683
all 684
imp 685 9
imp 641 686
imp 687 9
imp 688 9
imp 22 689
imp 690 9
imp 691 9
all 692
imp 693 9
imp 694 9
all 695
imp 696 9
= 5 3
imp 697 698
imp 625 699
imp 476 700
imp 451 701
imp 421 702
all 703
all 704
all 705
all 706
v n11
= 454 708
imp 709 9
all 710
imp 711 9
* 101 101
+ 713 3
* 2 708
= 714 715
imp 716 9
all 717
imp 718 9
s 715
+ 720 3
* 554 554
= 721 722
imp 723 9
all 724
imp 725 9
imp 726 9
imp 719 727
imp 728 9
= 721 708
imp 730 9
all 731
imp 732 9
= 276 0
imp 733 734
+ 708 3
= 736 715
imp 737 9
all 738
imp 739 9
v n14
+ 741 23
* 2 741
= 742 743
v n19
* 2 745
= 44 746
imp 747 9
all 748
imp 749 9
imp 750 513
all 751
all 752
v n17
* 2 754
s 755
* 756 5
s 757
= 437 758
imp 759 9
all 760
imp 761 9
* 3 758
+ 763 72
= 13 764
imp 765 9
all 766
imp 767 9
imp 768 9
imp 762 769
imp 770 9
imp 771 9
imp 753 772
imp 773 9
imp 774 9
imp 22 775
imp 776 9
imp 777 9
all 778
imp 779 9
imp 780 9
all 781
imp 782 9
= 44 745
imp 784 9
all 785
imp 786 9
imp 787 513
all 788
all 789
s 754
* 791 5
s 792
= 553 793
imp 794 9
all 795
imp 796 9
* 3 793
+ 798 26
= 13 799
imp 800 9
all 801
imp 802 9
imp 803 9
imp 797 804
imp 805 9
imp 806 9
imp 790 807
imp 808 9
imp 809 9
imp 22 810
imp 811 9
imp 812 9
all 813
imp 814 9
imp 815 9
all 816
imp 817 9
* 71 708
= 819 13
imp 820 9
imp 595 821
imp 822 9
imp 823 9
imp 818 824
imp 825 9
imp 826 9
imp 783 827
imp 828 9
imp 829 9
imp 744 830
imp 831 9
imp 832 9
all 833
imp 834 9
imp 835 9
all 836
imp 837 9
imp 838 9
all 839
imp 840 9
imp 841 9
all 842
imp 843 9
imp 740 844
imp 845 9
imp 735 846
imp 847 9
= 44 741
imp 849 9
all 850
imp 851 9
v n15
* 2 853
* 5 854
s 855
+ 856 3
= 857 107
imp 858 9
all 859
imp 860 9
+ 112 855
= 26 862
imp 863 9
all 864
imp 865 9
imp 866 9
imp 861 867
imp 868 9
imp 66 869
imp 852 870
all 871
all 872
s 93
+ 874 3
s 492
* 876 5
s 877
= 875 878
imp 879 9
all 880
imp 881 9
* 3 878
+ 883 93
= 13 884
imp 885 9
all 886
imp 887 9
imp 888 9
imp 882 889
imp 890 9
imp 891 9
imp 873 892
imp 893 9
imp 894 9
imp 22 895
imp 896 9
imp 897 9
all 898
imp 899 9
imp 900 9
all 901
imp 902 9
* 1 72
s 904
= 4 905
imp 906 9
all 907
imp 908 9
* 3 905
+ 910 1
= 45 911
imp 912 9
all 913
imp 914 9
imp 915 9
imp 909 916
imp 917 9
s 874
* 919 72
s 920
= 553 921
imp 922 9
all 923
imp 924 9
* 3 921
+ 926 26
= 45 927
imp 928 9
all 929
imp 930 9
imp 931 9
imp 925 932
imp 933 9
s 708
= 44 935
imp 936 9
all 937
imp 938 9
* 43 276
s 940
= 51 941
imp 942 9
all 943
imp 944 9
* 3 941
+ 946 5
= 96 947
imp 948 9
all 949
imp 950 9
imp 951 9
imp 945 952
imp 953 9
= 492 0
imp 955 91
v n13
= 153 957
imp 958 9
imp 152 959
imp 960 9
imp 961 9
all 962
imp 963 9
imp 955 9
imp 965 171
imp 164 966
imp 967 9
imp 964 968
imp 969 9
imp 970 9
imp 956 971
imp 972 9
imp 973 9
imp 92 974
imp 975 9
imp 976 9
all 977
imp 978 9
imp 85 979
imp 980 190
imp 981 9
* 227 93
s 983
= 226 984
imp 985 9
all 986
imp 987 9
* 3 984
+ 989 224
= 101 990
imp 991 9
all 992
imp 993 9
imp 994 9
imp 988 995
imp 996 9
imp 997 9
imp 223 998
imp 999 9
imp 1000 9
imp 982 1001
imp 1002 9
imp 1003 9
all 1004
imp 1005 9
imp 1006 9
all 1007
imp 1008 9
imp 954 1009
imp 939 1010
all 1011
all 1012
* 1 13
s 1014
= 4 1015
imp 1016 9
all 1017
imp 1018 9
* 3 1015
+ 1020 1
= 23 1021
imp 1022 9
all 1023
imp 1024 9
imp 1025 9
imp 1019 1026
imp 1027 9
* 874 13
s 1029
= 51 1030
imp 1031 9
all 1032
imp 1033 9
* 3 1030
+ 1035 5
= 23 1036
imp 1037 9
all 1038
imp 1039 9
imp 1040 9
imp 1034 1041
imp 1042 9
= 25 492
imp 1044 9
all 1045
imp 1046 9
* 24 72
s 1048
= 44 1049
imp 1050 9
all 1051
imp 1052 9
* 3 1049
+ 1054 13
= 45 1055
imp 1056 9
all 1057
imp 1058 9
imp 1059 9
imp 1053 1060
imp 1061 9
* 296 72
s 1063
= 51 1064
imp 1065 9
all 1066
imp 1067 9
* 3 1064
+ 1069 5
= 45 1070
imp 1071 9
all 1072
imp 1073 9
imp 1074 9
imp 1068 1075
imp 1076 9
imp 1077 387
imp 1062 1078
imp 1047 1079
all 1080
all 1081
all 1082
* 276 5
= 484 1084
imp 1085 9
all 1086
imp 1087 9
imp 1083 1088
imp 1043 1089
imp 1028 1090
imp 1013 1091
imp 934 1092
imp 918 1093
imp 903 1094
imp 848 1095
imp 729 1096
imp 712 1097
all 1098
all 1099
all 1100
all 1101
all 1102
all 1103
all 1104
all 1105
all 1106
all 1107
all 1108
= 4 23
imp 1110 9
all 1111
imp 1112 9
* 1 26
s 1114
= 4 1115
imp 1116 9
all 1117
imp 1118 9
* 3 1115
+ 1120 1
= 72 1121
imp 1122 9
all 1123
imp 1124 9
imp 1125 9
imp 1119 1126
imp 1127 9
= 25 45
imp 1129 9
all 1130
imp 1131 9
* 24 276
s 1133
= 44 1134
imp 1135 9
all 1136
imp 1137 9
* 3 1134
+ 1139 13
= 96 1140
imp 1141 9
all 1142
imp 1143 9
imp 1144 9
imp 1138 1145
imp 1146 9
* 296 276
s 1148
= 51 1149
imp 1150 9
all 1151
imp 1152 9
* 3 1149
+ 1154 5
= 96 1155
imp 1156 9
all 1157
imp 1158 9
imp 1159 9
imp 1153 1160
imp 1161 9
imp 1162 387
imp 1147 1163
imp 1132 1164
all 1165
all 1166
all 1167
= 44 276
imp 1169 9
all 1170
imp 1171 9
s 416
* 5 1173
s 1174
+ 1175 3
= 1176 107
imp 1177 9
all 1178
imp 1179 9
+ 112 1174
= 26 1181
imp 1182 9
all 1183
imp 1184 9
imp 1185 9
imp 1180 1186
imp 1187 9
imp 66 1188
imp 1172 1189
all 1190
all 1191
* 436 5
s 1193
= 25 1194
imp 1195 9
all 1196
imp 1197 9
* 3 1194
+ 1199 23
= 13 1200
imp 1201 9
all 1202
imp 1203 9
imp 1204 9
imp 1198 1205
imp 1206 9
imp 1207 9
imp 1192 1208
imp 1209 9
imp 1210 9
imp 22 1211
imp 1212 9
imp 1213 9
all 1214
imp 1215 9
imp 1216 9
all 1217
imp 1218 9
+ 13 3
= 1220 5
imp 1221 9
all 1222
imp 1223 9
imp 1219 1224
imp 1168 1225
imp 295 1226
imp 1128 1227
imp 1113 1228
all 1229
all 1230
all 1231
all 1232
all 1233
= 417 45
imp 1235 9
all 1236
imp 1237 9
+ 642 3
= 1239 5
imp 1240 9
all 1241
imp 1242 9
s 490
+ 1244 3
= 1245 5
imp 1246 9
all 1247
imp 1248 9
imp 1243 1249
imp 435 1250
all 1251
* 72 72
+ 1253 3
* 2 45
= 1254 1255
imp 1256 9
all 1257
imp 1258 9
s 1255
+ 1260 3
* 436 436
= 1261 1262
imp 1263 9
all 1264
imp 1265 9
imp 1266 9
imp 1259 1267
imp 1268 9
= 23 0
imp 452 1270
* 416 26
+ 1272 3
= 1273 1255
imp 1274 9
imp 462 1275
imp 1276 9
imp 1277 9
all 1278
imp 1279 9
imp 458 1280
imp 1281 9
imp 1271 1282
imp 1283 9
= 1261 45
imp 1285 9
all 1286
imp 1287 9
imp 1288 91
+ 45 3
= 1290 1255
imp 1291 9
all 1292
imp 1293 9
+ 93 23
* 2 93
= 1295 1296
= 44 743
imp 1298 9
all 1299
imp 1300 9
imp 1301 513
all 1302
all 1303
s 493
* 1305 5
s 1306
= 437 1307
imp 1308 9
all 1309
imp 1310 9
* 3 1307
+ 1312 72
= 13 1313
imp 1314 9
all 1315
imp 1316 9
imp 1317 9
imp 1311 1318
imp 1319 9
imp 1320 9
imp 1304 1321
imp 1322 9
imp 1323 9
imp 22 1324
imp 1325 9
imp 1326 9
all 1327
imp 1328 9
imp 1329 9
all 1330
imp 1331 9
imp 852 513
all 1333
all 1334
= 553 878
imp 1336 9
all 1337
imp 1338 9
+ 883 26
= 13 1340
imp 1341 9
all 1342
imp 1343 9
imp 1344 9
imp 1339 1345
imp 1346 9
imp 1347 9
imp 1335 1348
imp 1349 9
imp 1350 9
imp 22 1351
imp 1352 9
imp 1353 9
all 1354
imp 1355 9
imp 1356 9
all 1357
imp 1358 9
* 71 45
= 1360 13
imp 1361 9
imp 595 1362
imp 1363 9
imp 1364 9
imp 1359 1365
imp 1366 9
imp 1367 9
imp 1332 1368
imp 1369 9
imp 1370 9
imp 1297 1371
imp 1372 9
imp 1373 9
all 1374
imp 1375 9
imp 1376 9
all 1377
imp 1378 9
imp 1379 9
all 1380
imp 1381 9
imp 1382 9
all 1383
imp 1384 9
imp 1294 1385
imp 1386 9
imp 1289 1387
imp 1388 9
= 44 93
imp 1390 9
all 1391
imp 1392 9
* 5 517
s 1394
+ 1395 3
= 1396 107
imp 1397 9
all 1398
imp 1399 9
+ 112 1394
= 26 1401
imp 1402 9
all 1403
imp 1404 9
imp 1405 9
imp 1400 1406
imp 1407 9
imp 66 1408
imp 1393 1409
all 1410
all 1411
* 642 5
s 1413
= 553 1414
imp 1415 9
all 1416
imp 1417 9
* 3 1414
+ 1419 26
= 13 1420
imp 1421 9
all 1422
imp 1423 9
imp 1424 9
imp 1418 1425
imp 1426 9
imp 1427 9
imp 1412 1428
imp 1429 9
imp 1430 9
imp 22 1431
imp 1432 9
imp 1433 9
all 1434
imp 1435 9
imp 1436 9
all 1437
imp 1438 9
imp 100 1189
all 1440
all 1441
imp 1442 141
imp 1443 9
imp 1444 9
imp 22 1445
imp 1446 9
imp 1447 9
all 1448
imp 1449 9
imp 1450 9
all 1451
imp 1452 9
+ 23 3
* 13 5
= 1454 1455
imp 1456 9
all 1457
imp 1458 9
imp 1453 1459
imp 1439 1460
imp 1389 1461
imp 1284 1462
imp 1269 1463
imp 1252 1464
imp 1238 1465
all 1466
all 1467
all 1468
all 1469
all 1470
all 1471
imp 1234 1472
imp 1109 1473
imp 707 1474
imp 415 1475"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 5 1
= 25 5
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 1
= 102 17
imp 103 83
all 104
imp 105 83
= 102 5
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 1
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 17
+ 122 1
+ 101 5
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
* 116 17
+ 135 1
* 101 5
= 136 137
imp 138 83
all 139
imp 140 83
imp 97 141
imp 121 142
all 143
all 144
all 145
all 146
s 17
+ 148 1
= 149 6
imp 150 83
all 151
imp 152 83
imp 97 153
all 154
all 155
= 7 5
imp 157 83
all 158
imp 159 83
imp 160 83
all 161
= 149 5
imp 163 83
all 164
imp 165 83
imp 93 83
imp 166 167
all 168
all 169
= 1 0
imp 171 83
s 1
= 5 173
imp 174 83
all 175
imp 176 83
imp 172 177
all 178
imp 97 83
= 8 17
imp 181 83
all 182
imp 183 83
imp 180 184
all 185
all 186
imp 167 166
imp 97 188
all 189
all 190
imp 184 93
imp 97 192
all 193
all 194
+ 51 1
= 196 5
imp 197 83
all 198
imp 199 83
imp 200 177
all 201
= 196 6
imp 203 83
all 204
imp 205 83
all 206
s 101
= 7 208
imp 209 83
all 210
imp 211 83
* 208 1
+ 213 5
= 214 17
imp 215 83
all 216
imp 217 83
imp 218 83
imp 212 219
imp 220 83
imp 221 83
all 222
imp 223 83
all 224
all 225
= 7 101
imp 227 83
all 228
imp 229 83
+ 69 1
= 231 101
imp 232 83
imp 230 233
imp 234 83
imp 235 83
all 236
imp 237 83
imp 238 83
all 239
imp 240 83
imp 200 241
all 242
all 243
= 17 0
= 1 101
imp 245 246
= 196 101
imp 248 83
all 249
imp 250 83
* 101 1
+ 252 5
= 253 116
imp 254 83
all 255
imp 256 83
imp 257 83
imp 230 258
imp 259 83
imp 251 260
imp 261 83
imp 247 262
imp 263 83
imp 235 264
all 265
all 266
all 267
all 268
= 5 0
= 1 17
imp 270 271
= 196 17
imp 273 83
all 274
imp 275 83
= 7 17
imp 277 83
all 278
imp 279 83
+ 70 5
= 281 101
imp 282 83
all 283
imp 284 83
imp 285 83
imp 280 286
imp 287 83
imp 276 288
imp 289 83
imp 272 290
imp 291 83
imp 292 83
all 293
imp 294 83
all 295
all 296
imp 180 280
all 298
all 299
s 116
+ 301 1
v n5
s 303
= 302 304
imp 305 83
all 306
imp 307 83
* 301 5
+ 309 101
= 310 303
* 301 1
+ 312 17
= 313 303
imp 314 184
imp 311 315
imp 308 316
all 317
all 318
all 319
all 320
all 321
all 322
+ 208 1
= 324 303
imp 325 83
all 326
imp 327 83
* 116 101
+ 329 17
= 330 303
imp 331 83
imp 328 332
imp 333 83
= 7 303
imp 335 83
all 336
imp 337 83
* 116 5
+ 339 1
= 340 303
imp 341 83
imp 338 342
imp 343 83
= 101 5
= 17 1
imp 346 83
imp 345 347
imp 348 83
imp 344 349
imp 334 350
all 351
all 352
all 353
all 354
all 355
all 356
imp 245 270
= 7 116
imp 359 83
all 360
imp 361 83
* 101 17
+ 363 1
= 364 116
imp 365 83
imp 362 366
imp 367 83
imp 368 83
all 369
imp 370 83
imp 251 371
imp 372 83
imp 358 373
imp 374 83
imp 264 235
imp 375 376
imp 251 377
all 378
all 379
all 380
all 381
imp 264 232
imp 375 383
all 384
all 385
all 386
all 387
imp 270 171
imp 276 238
imp 390 83
imp 389 391
imp 392 83
all 233
imp 394 83
imp 393 395
all 396
all 397
all 398
= 302 101
imp 400 83
all 401
imp 402 83
s 122
+ 404 1
= 405 124
imp 406 83
all 407
imp 408 83
imp 97 409
imp 403 410
all 411
all 412
all 413
all 414
* 17 6
= 324 416
imp 417 83
all 418
imp 419 83
imp 393 420
imp 276 421
all 422
all 423
all 424
+ 137 1
= 426 116
imp 427 83
all 428
imp 429 83
imp 184 430
imp 430 184
imp 432 83
imp 431 433
imp 434 83
imp 375 435
imp 251 436
all 437
all 438
all 439
all 440
s 51
+ 442 1
* 51 5
s 444
= 443 445
imp 446 83
all 447
imp 448 83
* 1 445
+ 450 51
= 17 451
imp 452 83
all 453
imp 454 83
imp 455 83
imp 449 456
imp 457 83
s 309
= 324 459
imp 460 83
all 461
imp 462 83
* 1 459
+ 464 101
= 17 465
imp 466 83
all 467
imp 468 83
imp 469 83
imp 463 470
imp 471 83
v n6
= 149 473
imp 474 83
all 475
imp 476 83
* 148 101
s 478
= 7 479
imp 480 83
all 481
imp 482 83
* 1 479
+ 484 5
= 116 485
imp 486 83
all 487
imp 488 83
imp 489 83
imp 483 490
imp 491 83
= 443 116
imp 493 83
all 494
imp 495 83
= 59 303
imp 497 83
all 498
imp 499 83
= 1 51
imp 501 83
= 1 116
imp 502 503
imp 500 504
all 505
imp 506 83
imp 496 507
imp 508 83
+ 303 1
= 510 51
imp 511 83
all 512
imp 513 83
imp 514 245
v n9
= 516 0
imp 517 245
v n8
= 149 519
imp 520 83
all 521
imp 522 83
v n10
* 5 524
s 525
+ 526 1
s 148
* 528 101
s 529
= 527 530
imp 531 83
all 532
imp 533 83
* 1 530
+ 535 525
= 116 536
imp 537 83
all 538
imp 539 83
imp 540 83
imp 534 541
imp 542 83
imp 492 543
imp 523 544
all 545
all 546
s 473
* 548 5
s 549
= 324 550
imp 551 83
all 552
imp 553 83
* 1 550
+ 555 101
= 17 556
imp 557 83
all 558
imp 559 83
imp 560 83
imp 554 561
imp 562 83
imp 563 83
imp 547 564
imp 565 83
imp 566 83
imp 458 567
imp 568 83
imp 569 83
all 570
imp 571 83
imp 572 83
all 573
imp 574 83
= 64 524
imp 576 83
imp 575 577
imp 578 83
imp 579 83
all 580
imp 581 83
= 443 303
imp 583 83
all 584
imp 585 83
imp 517 83
* 303 1
= 588 5
imp 589 83
all 590
imp 591 83
imp 592 83
imp 587 593
imp 586 594
imp 595 83
imp 582 596
imp 597 83
imp 598 83
imp 518 599
imp 600 83
imp 601 83
imp 515 602
imp 603 83
imp 604 83
all 605
imp 606 83
imp 509 607
imp 509 83
imp 609 270
imp 610 83
imp 608 611
imp 612 83
* 5 519
s 614
+ 615 1
= 616 530
imp 617 83
all 618
imp 619 83
+ 535 614
= 116 621
imp 622 83
all 623
imp 624 83
imp 625 83
imp 620 626
imp 627 83
imp 492 628
imp 477 629
all 630
all 631
imp 472 83
imp 632 633
imp 634 83
imp 635 83
imp 458 636
imp 637 83
imp 638 83
all 639
imp 640 83
imp 641 83
all 642
imp 643 83
s 137
+ 645 1
s 301
* 647 303
s 648
= 646 649
imp 650 83
all 651
imp 652 83
* 1 649
+ 654 137
= 473 655
imp 656 83
all 657
imp 658 83
imp 659 83
imp 653 660
imp 661 83
imp 662 83
imp 644 663
imp 664 83
imp 665 83
imp 613 666
imp 667 83
imp 668 83
all 669
imp 670 83
imp 671 83
all 672
imp 673 83
imp 492 674
imp 477 675
all 676
all 677
imp 678 83
imp 472 679
imp 680 83
imp 681 83
imp 458 682
imp 683 83
imp 684 83
all 685
imp 686 83
imp 687 83
all 688
imp 689 83
imp 690 83
all 691
imp 692 83
all 693
all 694
v n7
= 324 696
imp 697 83
all 698
imp 699 83
* 208 116
s 701
= 149 702
imp 703 83
all 704
imp 705 83
* 1 702
+ 707 17
= 303 708
imp 709 83
all 710
imp 711 83
imp 712 83
imp 706 713
imp 714 83
s 208
* 716 116
s 717
= 7 718
imp 719 83
all 720
imp 721 83
* 1 718
+ 723 5
= 303 724
imp 725 83
all 726
imp 727 83
imp 728 83
imp 722 729
imp 730 83
+ 519 101
s 732
= 443 733
imp 734 83
all 735
imp 736 83
+ 516 116
s 738
= 59 739
imp 740 83
all 741
imp 742 83
= 1 733
imp 502 744
imp 743 745
all 746
imp 747 83
imp 737 748
imp 749 83
+ 696 17
s 751
* 5 752
= 1 753
imp 750 754
imp 750 83
= 1 5
imp 756 757
imp 758 83
imp 755 759
imp 760 83
imp 731 761
imp 715 762
imp 700 763
all 764
all 765
all 766
imp 767 83
imp 472 768
imp 769 83
imp 770 83
imp 458 771
imp 772 83
imp 773 83
all 774
imp 775 83
imp 776 83
all 777
imp 778 83
imp 779 83
all 780
imp 781 83
all 782
all 783
= 443 208
imp 785 83
all 786
imp 787 83
= 59 301
imp 789 83
all 790
imp 791 83
= 1 208
imp 502 793
imp 792 794
all 795
imp 796 83
imp 788 797
imp 798 83
* 5 148
= 1 800
imp 799 801
imp 799 83
imp 803 757
imp 804 83
imp 802 805
imp 806 83
imp 731 807
imp 715 808
imp 700 809
all 810
all 811
all 812
imp 813 83
imp 472 814
imp 815 83
imp 816 83
imp 458 817
imp 818 83
imp 819 83
all 820
imp 821 83
imp 822 83
all 823
imp 824 83
imp 825 83
all 826
imp 827 83
all 828
imp 829 83
imp 784 830
imp 831 83
imp 832 83
imp 695 833
imp 834 83
s 442
+ 836 1
= 837 116
imp 838 83
all 839
imp 840 83
= 443 5
imp 842 83
all 843
imp 844 83
= 59 17
imp 846 83
all 847
imp 848 83
imp 502 757
imp 849 850
all 851
imp 852 83
imp 845 853
imp 854 83
+ 304 1
= 856 5
imp 857 83
all 858
imp 859 83
* 442 303
s 861
+ 862 1
= 863 5
imp 864 83
all 865
imp 866 83
imp 860 867
imp 855 868
all 869
= 836 0
imp 871 245
= 196 836
imp 873 83
all 874
imp 875 83
= 7 836
imp 877 83
all 878
imp 879 83
* 836 101
+ 881 1
* 442 116
= 882 883
imp 884 83
imp 880 885
imp 886 83
imp 887 83
all 888
imp 889 83
imp 876 890
imp 891 83
imp 872 892
imp 893 83
s 883
+ 895 1
= 896 116
imp 897 83
all 898
imp 899 83
imp 900 270
= 117 883
imp 902 83
all 903
imp 904 83
+ 696 101
* 442 696
= 906 907
v n12
* 442 909
= 149 910
imp 911 83
all 912
imp 913 83
* 148 5
s 915
+ 916 1
= 917 530
imp 918 83
all 919
imp 920 83
+ 535 915
= 116 922
imp 923 83
all 924
imp 925 83
imp 926 83
imp 921 927
imp 928 83
imp 492 929
imp 914 930
all 931
all 932
* 442 524
s 934
* 935 5
s 936
= 856 937
imp 938 83
all 939
imp 940 83
* 1 937
+ 942 303
= 17 943
imp 944 83
all 945
imp 946 83
imp 947 83
imp 941 948
imp 949 83
imp 950 83
imp 933 951
imp 952 83
imp 953 83
imp 458 954
imp 955 83
imp 956 83
all 957
imp 958 83
imp 959 83
all 960
imp 961 83
= 149 909
imp 963 83
all 964
imp 965 83
imp 966 930
all 967
all 968
s 524
* 970 5
s 971
= 302 972
imp 973 83
all 974
imp 975 83
* 1 972
+ 977 116
= 17 978
imp 979 83
all 980
imp 981 83
imp 982 83
imp 976 983
imp 984 83
imp 985 83
imp 969 986
imp 987 83
imp 988 83
imp 458 989
imp 990 83
imp 991 83
all 992
imp 993 83
imp 994 83
all 995
imp 996 83
imp 523 930
all 998
all 999
imp 1000 564
imp 1001 83
imp 1002 83
imp 458 1003
imp 1004 83
imp 1005 83
all 1006
imp 1007 83
imp 1008 83
all 1009
imp 1010 83
* 59 303
= 1012 17
imp 1013 83
imp 1011 1014
imp 1015 83
imp 1016 83
imp 997 1017
imp 1018 83
imp 1019 83
imp 962 1020
imp 1021 83
imp 1022 83
imp 908 1023
imp 1024 83
imp 1025 83
all 1026
imp 1027 83
imp 1028 83
all 1029
imp 1030 83
imp 1031 83
all 1032
imp 1033 83
imp 1034 83
all 1035
imp 1036 83
imp 905 1037
imp 1038 83
imp 901 1039
imp 1040 83
s 304
* 1042 5
s 1043
= 324 1044
imp 1045 83
all 1046
imp 1047 83
* 1 1044
+ 1049 101
= 17 1050
imp 1051 83
all 1052
imp 1053 83
imp 1054 83
imp 1048 1055
imp 1056 83
s 696
= 149 1058
imp 1059 83
all 1060
imp 1061 83
= 519 0
imp 1063 245
= 64 516
imp 1065 83
imp 575 1066
imp 1067 83
imp 1068 83
all 1069
imp 1070 83
imp 1063 83
imp 1072 593
imp 586 1073
imp 1074 83
imp 1071 1075
imp 1076 83
imp 1077 83
imp 1064 1078
imp 1079 83
imp 1080 83
imp 515 1081
imp 1082 83
imp 1083 83
all 1084
imp 1085 83
imp 509 1086
imp 1087 611
imp 1088 83
imp 1089 666
imp 1090 83
imp 1091 83
all 1092
imp 1093 83
imp 1094 83
all 1095
imp 1096 83
imp 492 1097
imp 1062 1098
all 1099
all 1100
imp 1101 83
imp 1057 1102
imp 1103 83
imp 1104 83
imp 458 1105
imp 1106 83
imp 1107 83
all 1108
imp 1109 83
imp 1110 83
all 1111
imp 1112 83
imp 1113 93
imp 1041 1114
imp 894 1115
imp 870 1116
imp 841 1117
all 1118
all 1119
all 1120
all 1121
v n11
= 196 1123
imp 1124 83
all 1125
imp 1126 83
* 524 524
+ 1128 1
* 442 1123
= 1129 1130
imp 1131 83
all 1132
imp 1133 83
s 1130
+ 1135 1
* 970 970
= 1136 1137
imp 1138 83
all 1139
imp 1140 83
imp 1141 83
imp 1134 1142
imp 1143 83
= 1136 1123
imp 1145 83
all 1146
imp 1147 83
= 696 0
imp 1148 1149
+ 1123 1
= 1151 1130
imp 1152 83
all 1153
imp 1154 83
v n14
+ 1156 101
* 442 1156
= 1157 1158
v n19
* 442 1160
= 149 1161
imp 1162 83
all 1163
imp 1164 83
imp 1165 930
all 1166
all 1167
v n17
* 442 1169
s 1170
* 1171 5
s 1172
= 856 1173
imp 1174 83
all 1175
imp 1176 83
* 1 1173
+ 1178 303
= 17 1179
imp 1180 83
all 1181
imp 1182 83
imp 1183 83
imp 1177 1184
imp 1185 83
imp 1186 83
imp 1168 1187
imp 1188 83
imp 1189 83
imp 458 1190
imp 1191 83
imp 1192 83
all 1193
imp 1194 83
imp 1195 83
all 1196
imp 1197 83
= 149 1160
imp 1199 83
all 1200
imp 1201 83
imp 1202 930
all 1203
all 1204
s 1169
* 1206 5
s 1207
= 302 1208
imp 1209 83
all 1210
imp 1211 83
* 1 1208
+ 1213 116
= 17 1214
imp 1215 83
all 1216
imp 1217 83
imp 1218 83
imp 1212 1219
imp 1220 83
imp 1221 83
imp 1205 1222
imp 1223 83
imp 1224 83
imp 458 1225
imp 1226 83
imp 1227 83
all 1228
imp 1229 83
imp 1230 83
all 1231
imp 1232 83
* 59 1123
= 1234 17
imp 1235 83
imp 1011 1236
imp 1237 83
imp 1238 83
imp 1233 1239
imp 1240 83
imp 1241 83
imp 1198 1242
imp 1243 83
imp 1244 83
imp 1159 1245
imp 1246 83
imp 1247 83
all 1248
imp 1249 83
imp 1250 83
all 1251
imp 1252 83
imp 1253 83
all 1254
imp 1255 83
imp 1256 83
all 1257
imp 1258 83
imp 1155 1259
imp 1260 83
imp 1150 1261
imp 1262 83
= 149 1156
imp 1264 83
all 1265
imp 1266 83
v n15
* 442 1268
* 5 1269
s 1270
+ 1271 1
= 1272 530
imp 1273 83
all 1274
imp 1275 83
+ 535 1270
= 116 1277
imp 1278 83
all 1279
imp 1280 83
imp 1281 83
imp 1276 1282
imp 1283 83
imp 492 1284
imp 1267 1285
all 1286
all 1287
s 516
+ 1289 1
s 909
* 1291 5
s 1292
= 1290 1293
imp 1294 83
all 1295
imp 1296 83
* 1 1293
+ 1298 516
= 17 1299
imp 1300 83
all 1301
imp 1302 83
imp 1303 83
imp 1297 1304
imp 1305 83
imp 1306 83
imp 1288 1307
imp 1308 83
imp 1309 83
imp 458 1310
imp 1311 83
imp 1312 83
all 1313
imp 1314 83
imp 1315 83
all 1316
imp 1317 83
* 51 303
s 1319
= 443 1320
imp 1321 83
all 1322
imp 1323 83
* 1 1320
+ 1325 51
= 473 1326
imp 1327 83
all 1328
imp 1329 83
imp 1330 83
imp 1324 1331
imp 1332 83
s 1289
* 1334 303
s 1335
= 302 1336
imp 1337 83
all 1338
imp 1339 83
* 1 1336
+ 1341 116
= 473 1342
imp 1343 83
all 1344
imp 1345 83
imp 1346 83
imp 1340 1347
imp 1348 83
s 1123
= 149 1350
imp 1351 83
all 1352
imp 1353 83
* 148 696
s 1355
= 7 1356
imp 1357 83
all 1358
imp 1359 83
* 1 1356
+ 1361 5
= 519 1362
imp 1363 83
all 1364
imp 1365 83
imp 1366 83
imp 1360 1367
imp 1368 83
= 909 0
imp 1370 245
v n13
= 64 1372
imp 1373 83
imp 575 1374
imp 1375 83
imp 1376 83
all 1377
imp 1378 83
imp 1370 83
imp 1380 593
imp 586 1381
imp 1382 83
imp 1379 1383
imp 1384 83
imp 1385 83
imp 1371 1386
imp 1387 83
imp 1388 83
imp 515 1389
imp 1390 83
imp 1391 83
all 1392
imp 1393 83
imp 509 1394
imp 1395 611
imp 1396 83
* 647 516
s 1398
= 646 1399
imp 1400 83
all 1401
imp 1402 83
* 1 1399
+ 1404 137
= 524 1405
imp 1406 83
all 1407
imp 1408 83
imp 1409 83
imp 1403 1410
imp 1411 83
imp 1412 83
imp 644 1413
imp 1414 83
imp 1415 83
imp 1397 1416
imp 1417 83
imp 1418 83
all 1419
imp 1420 83
imp 1421 83
all 1422
imp 1423 83
imp 1369 1424
imp 1354 1425
all 1426
all 1427
* 51 17
s 1429
= 443 1430
imp 1431 83
all 1432
imp 1433 83
* 1 1430
+ 1435 51
= 101 1436
imp 1437 83
all 1438
imp 1439 83
imp 1440 83
imp 1434 1441
imp 1442 83
* 1289 17
s 1444
= 7 1445
imp 1446 83
all 1447
imp 1448 83
* 1 1445
+ 1450 5
= 101 1451
imp 1452 83
all 1453
imp 1454 83
imp 1455 83
imp 1449 1456
imp 1457 83
= 324 909
imp 1459 83
all 1460
imp 1461 83
* 208 303
s 1463
= 149 1464
imp 1465 83
all 1466
imp 1467 83
* 1 1464
+ 1469 17
= 473 1470
imp 1471 83
all 1472
imp 1473 83
imp 1474 83
imp 1468 1475
imp 1476 83
* 716 303
s 1478
= 7 1479
imp 1480 83
all 1481
imp 1482 83
* 1 1479
+ 1484 5
= 473 1485
imp 1486 83
all 1487
imp 1488 83
imp 1489 83
imp 1483 1490
imp 1491 83
imp 1492 807
imp 1477 1493
imp 1462 1494
all 1495
all 1496
all 1497
* 696 5
= 117 1499
imp 1500 83
all 1501
imp 1502 83
imp 1498 1503
imp 1458 1504
imp 1443 1505
imp 1428 1506
imp 1349 1507
imp 1333 1508
imp 1318 1509
imp 1263 1510
imp 1144 1511
imp 1127 1512
all 1513
all 1514
all 1515
all 1516
all 1517
all 1518
all 1519
all 1520
all 1521
all 1522
all 1523
= 443 101
imp 1525 83
all 1526
imp 1527 83
* 51 116
s 1529
= 443 1530
imp 1531 83
all 1532
imp 1533 83
* 1 1530
+ 1535 51
= 303 1536
imp 1537 83
all 1538
imp 1539 83
imp 1540 83
imp 1534 1541
imp 1542 83
= 324 473
imp 1544 83
all 1545
imp 1546 83
* 208 696
s 1548
= 149 1549
imp 1550 83
all 1551
imp 1552 83
* 1 1549
+ 1554 17
= 519 1555
imp 1556 83
all 1557
imp 1558 83
imp 1559 83
imp 1553 1560
imp 1561 83
* 716 696
s 1563
= 7 1564
imp 1565 83
all 1566
imp 1567 83
* 1 1564
+ 1569 5
= 519 1570
imp 1571 83
all 1572
imp 1573 83
imp 1574 83
imp 1568 1575
imp 1576 83
imp 1577 807
imp 1562 1578
imp 1547 1579
all 1580
all 1581
all 1582
= 149 696
imp 1584 83
all 1585
imp 1586 83
s 836
* 5 1588
s 1589
+ 1590 1
= 1591 530
imp 1592 83
all 1593
imp 1594 83
+ 535 1589
= 116 1596
imp 1597 83
all 1598
imp 1599 83
imp 1600 83
imp 1595 1601
imp 1602 83
imp 492 1603
imp 1587 1604
all 1605
all 1606
* 304 5
s 1608
= 324 1609
imp 1610 83
all 1611
imp 1612 83
* 1 1609
+ 1614 101
= 17 1615
imp 1616 83
all 1617
imp 1618 83
imp 1619 83
imp 1613 1620
imp 1621 83
imp 1622 83
imp 1607 1623
imp 1624 83
imp 1625 83
imp 458 1626
imp 1627 83
imp 1628 83
all 1629
imp 1630 83
imp 1631 83
all 1632
imp 1633 83
imp 1634 97
imp 1583 1635
imp 715 1636
imp 1543 1637
imp 1528 1638
all 1639
all 1640
all 1641
all 1642
all 1643
= 837 473
imp 1645 83
all 1646
imp 1647 83
+ 1058 1
= 1649 5
imp 1650 83
all 1651
imp 1652 83
s 907
+ 1654 1
= 1655 5
imp 1656 83
all 1657
imp 1658 83
imp 1653 1659
imp 855 1660
all 1661
* 303 303
+ 1663 1
* 442 473
= 1664 1665
imp 1666 83
all 1667
imp 1668 83
s 1665
+ 1670 1
* 304 304
= 1671 1672
imp 1673 83
all 1674
imp 1675 83
imp 1676 83
imp 1669 1677
imp 1678 83
= 101 0
imp 871 1680
* 836 116
+ 1682 1
= 1683 1665
imp 1684 83
imp 880 1685
imp 1686 83
imp 1687 83
all 1688
imp 1689 83
imp 876 1690
imp 1691 83
imp 1681 1692
imp 1693 83
= 1671 473
imp 1695 83
all 1696
imp 1697 83
imp 1698 245
+ 473 1
= 1700 1665
imp 1701 83
all 1702
imp 1703 83
+ 516 101
* 442 516
= 1705 1706
= 149 1158
imp 1708 83
all 1709
imp 1710 83
imp 1711 930
all 1712
all 1713
s 910
* 1715 5
s 1716
= 856 1717
imp 1718 83
all 1719
imp 1720 83
* 1 1717
+ 1722 303
= 17 1723
imp 1724 83
all 1725
imp 1726 83
imp 1727 83
imp 1721 1728
imp 1729 83
imp 1730 83
imp 1714 1731
imp 1732 83
imp 1733 83
imp 458 1734
imp 1735 83
imp 1736 83
all 1737
imp 1738 83
imp 1739 83
all 1740
imp 1741 83
imp 1267 930
all 1743
all 1744
= 302 1293
imp 1746 83
all 1747
imp 1748 83
+ 1298 116
= 17 1750
imp 1751 83
all 1752
imp 1753 83
imp 1754 83
imp 1749 1755
imp 1756 83
imp 1757 83
imp 1745 1758
imp 1759 83
imp 1760 83
imp 458 1761
imp 1762 83
imp 1763 83
all 1764
imp 1765 83
imp 1766 83
all 1767
imp 1768 83
* 59 473
= 1770 17
imp 1771 83
imp 1011 1772
imp 1773 83
imp 1774 83
imp 1769 1775
imp 1776 83
imp 1777 83
imp 1742 1778
imp 1779 83
imp 1780 83
imp 1707 1781
imp 1782 83
imp 1783 83
all 1784
imp 1785 83
imp 1786 83
all 1787
imp 1788 83
imp 1789 83
all 1790
imp 1791 83
imp 1792 83
all 1793
imp 1794 83
imp 1704 1795
imp 1796 83
imp 1699 1797
imp 1798 83
= 149 516
imp 1800 83
all 1801
imp 1802 83
* 5 934
s 1804
+ 1805 1
= 1806 530
imp 1807 83
all 1808
imp 1809 83
+ 535 1804
= 116 1811
imp 1812 83
all 1813
imp 1814 83
imp 1815 83
imp 1810 1816
imp 1817 83
imp 492 1818
imp 1803 1819
all 1820
all 1821
* 1058 5
s 1823
= 302 1824
imp 1825 83
all 1826
imp 1827 83
* 1 1824
+ 1829 116
= 17 1830
imp 1831 83
all 1832
imp 1833 83
imp 1834 83
imp 1828 1835
imp 1836 83
imp 1837 83
imp 1822 1838
imp 1839 83
imp 1840 83
imp 458 1841
imp 1842 83
imp 1843 83
all 1844
imp 1845 83
imp 1846 83
all 1847
imp 1848 83
imp 523 1604
all 1850
all 1851
imp 1852 564
imp 1853 83
imp 1854 83
imp 458 1855
imp 1856 83
imp 1857 83
all 1858
imp 1859 83
imp 1860 83
all 1861
imp 1862 83
= 102 69
imp 1864 83
all 1865
imp 1866 83
imp 1863 1867
imp 1849 1868
imp 1799 1869
imp 1694 1870
imp 1679 1871
imp 1662 1872
imp 1648 1873
imp 1644 1874
imp 1524 1875
imp 1122 1876
imp 835 1877
all 1878
all 1879
all 1880
all 1881
all 1882
all 1883
= 837 696
imp 1885 83
all 1886
imp 1887 83
s 519
+ 1889 1
= 1890 5
imp 1891 83
all 1892
imp 1893 83
* 442 519
s 1895
+ 1896 1
= 1897 5
imp 1898 83
all 1899
imp 1900 83
imp 1894 1901
imp 855 1902
all 1903
* 473 473
+ 1905 1
= 1906 907
imp 1907 83
all 1908
imp 1909 83
* 548 548
= 1655 1911
imp 1912 83
all 1913
imp 1914 83
imp 1915 83
imp 1910 1916
imp 1917 83
= 116 0
imp 871 1919
* 836 303
+ 1921 1
= 1922 907
imp 1923 83
imp 880 1924
imp 1925 83
imp 1926 83
all 1927
imp 1928 83
imp 876 1929
imp 1930 83
imp 1920 1931
imp 1932 83
= 1655 696
imp 1934 83
all 1935
imp 1936 83
imp 1937 1680
+ 696 1
= 1939 907
imp 1940 83
all 1941
imp 1942 83
+ 524 101
= 1944 934
= 149 1269
imp 1946 83
all 1947
imp 1948 83
imp 1949 930
all 1950
all 1951
* 442 1372
s 1953
* 1954 5
s 1955
= 856 1956
imp 1957 83
all 1958
imp 1959 83
* 1 1956
+ 1961 303
= 17 1962
imp 1963 83
all 1964
imp 1965 83
imp 1966 83
imp 1960 1967
imp 1968 83
imp 1969 83
imp 1952 1970
imp 1971 83
imp 1972 83
imp 458 1973
imp 1974 83
imp 1975 83
all 1976
imp 1977 83
imp 1978 83
all 1979
imp 1980 83
= 149 1268
imp 1982 83
all 1983
imp 1984 83
imp 1985 930
all 1986
all 1987
s 1372
* 1989 5
s 1990
= 302 1991
imp 1992 83
all 1993
imp 1994 83
* 1 1991
+ 1996 116
= 17 1997
imp 1998 83
all 1999
imp 2000 83
imp 2001 83
imp 1995 2002
imp 2003 83
imp 2004 83
imp 1988 2005
imp 2006 83
imp 2007 83
imp 458 2008
imp 2009 83
imp 2010 83
all 2011
imp 2012 83
imp 2013 83
all 2014
imp 2015 83
* 59 696
= 2017 17
imp 2018 83
imp 1011 2019
imp 2020 83
imp 2021 83
imp 2016 2022
imp 2023 83
imp 2024 83
imp 1981 2025
imp 2026 83
imp 2027 83
imp 1945 2028
imp 2029 83
imp 2030 83
all 2031
imp 2032 83
imp 2033 83
all 2034
imp 2035 83
imp 2036 83
all 2037
imp 2038 83
imp 2039 83
all 2040
imp 2041 83
imp 1943 2042
imp 2043 83
imp 1938 2044
imp 2045 83
= 149 524
imp 2047 83
all 2048
imp 2049 83
* 5 1130
s 2051
+ 2052 1
= 2053 530
imp 2054 83
all 2055
imp 2056 83
+ 535 2051
= 116 2058
imp 2059 83
all 2060
imp 2061 83
imp 2062 83
imp 2057 2063
imp 2064 83
imp 492 2065
imp 2050 2066
all 2067
all 2068
* 1889 5
s 2070
= 856 2071
imp 2072 83
all 2073
imp 2074 83
* 1 2071
+ 2076 303
= 17 2077
imp 2078 83
all 2079
imp 2080 83
imp 2081 83
imp 2075 2082
imp 2083 83
imp 2084 83
imp 2069 2085
imp 2086 83
imp 2087 83
imp 458 2088
imp 2089 83
imp 2090 83
all 2091
imp 2092 83
imp 2093 83
all 2094
imp 2095 83
imp 1803 1604
all 2097
all 2098
= 324 1824
imp 2100 83
all 2101
imp 2102 83
+ 1829 101
= 17 2104
imp 2105 83
all 2106
imp 2107 83
imp 2108 83
imp 2103 2109
imp 2110 83
imp 2111 83
imp 2099 2112
imp 2113 83
imp 2114 83
imp 458 2115
imp 2116 83
imp 2117 83
all 2118
imp 2119 83
imp 2120 83
all 2121
imp 2122 83
= 117 137
imp 2124 83
all 2125
imp 2126 83
imp 2123 2127
imp 2096 2128
imp 2046 2129
imp 1933 2130
imp 1918 2131
imp 1904 2132
imp 1888 2133
imp 1644 2134
imp 1524 2135
imp 1122 2136
imp 835 2137
= 837 519
imp 2139 83
all 2140
imp 2141 83
= 1290 5
imp 2143 83
all 2144
imp 2145 83
s 1706
+ 2147 1
= 2148 5
imp 2149 83
all 2150
imp 2151 83
imp 2146 2152
imp 855 2153
all 2154
* 696 696
+ 2156 1
= 2157 1895
imp 2158 83
all 2159
imp 2160 83
* 1058 1058
= 1897 2162
imp 2163 83
all 2164
imp 2165 83
imp 2166 83
imp 2161 2167
imp 2168 83
= 303 0
imp 871 2170
* 836 473
+ 2172 1
= 2173 1895
imp 2174 83
imp 880 2175
imp 2176 83
imp 2177 83
all 2178
imp 2179 83
imp 876 2180
imp 2181 83
imp 2171 2182
imp 2183 83
= 1897 519
imp 2185 83
all 2186
imp 2187 83
imp 2188 1919
+ 519 1
= 2190 1895
imp 2191 83
all 2192
imp 2193 83
+ 1123 101
= 2195 1130
v n16
* 442 2197
= 149 2198
imp 2199 83
all 2200
imp 2201 83
imp 2202 930
all 2203
all 2204
s 1158
* 2206 5
s 2207
= 856 2208
imp 2209 83
all 2210
imp 2211 83
* 1 2208
+ 2213 303
= 17 2214
imp 2215 83
all 2216
imp 2217 83
imp 2218 83
imp 2212 2219
imp 2220 83
imp 2221 83
imp 2205 2222
imp 2223 83
imp 2224 83
imp 458 2225
imp 2226 83
imp 2227 83
all 2228
imp 2229 83
imp 2230 83
all 2231
imp 2232 83
= 149 2197
imp 2234 83
all 2235
imp 2236 83
imp 2237 930
all 2238
all 2239
s 1156
* 2241 5
s 2242
= 302 2243
imp 2244 83
all 2245
imp 2246 83
* 1 2243
+ 2248 116
= 17 2249
imp 2250 83
all 2251
imp 2252 83
imp 2253 83
imp 2247 2254
imp 2255 83
imp 2256 83
imp 2240 2257
imp 2258 83
imp 2259 83
imp 458 2260
imp 2261 83
imp 2262 83
all 2263
imp 2264 83
imp 2265 83
all 2266
imp 2267 83
* 59 519
= 2269 17
imp 2270 83
imp 1011 2271
imp 2272 83
imp 2273 83
imp 2268 2274
imp 2275 83
imp 2276 83
imp 2233 2277
imp 2278 83
imp 2279 83
imp 2196 2280
imp 2281 83
imp 2282 83
all 2283
imp 2284 83
imp 2285 83
all 2286
imp 2287 83
imp 2288 83
all 2289
imp 2290 83
imp 2291 83
all 2292
imp 2293 83
imp 2194 2294
imp 2295 83
imp 2189 2296
imp 2297 83
= 149 1123
imp 2299 83
all 2300
imp 2301 83
* 5 910
s 2303
+ 2304 1
= 2305 530
imp 2306 83
all 2307
imp 2308 83
+ 535 2303
= 116 2310
imp 2311 83
all 2312
imp 2313 83
imp 2314 83
imp 2309 2315
imp 2316 83
imp 492 2317
imp 2302 2318
all 2319
all 2320
* 1289 5
s 2322
= 302 2323
imp 2324 83
all 2325
imp 2326 83
* 1 2323
+ 2328 116
= 17 2329
imp 2330 83
all 2331
imp 2332 83
imp 2333 83
imp 2327 2334
imp 2335 83
imp 2336 83
imp 2321 2337
imp 2338 83
imp 2339 83
imp 458 2340
imp 2341 83
imp 2342 83
all 2343
imp 2344 83
imp 2345 83
all 2346
imp 2347 83
imp 2050 1604
all 2349
all 2350
= 324 2071
imp 2352 83
all 2353
imp 2354 83
+ 2076 101
= 17 2356
imp 2357 83
all 2358
imp 2359 83
imp 2360 83
imp 2355 2361
imp 2362 83
imp 2363 83
imp 2351 2364
imp 2365 83
imp 2366 83
imp 458 2367
imp 2368 83
imp 2369 83
all 2370
imp 2371 83
imp 2372 83
all 2373
imp 2374 83
= 510 69
imp 2376 83
all 2377
imp 2378 83
imp 2375 2379
imp 2348 2380
imp 2298 2381
imp 2184 2382
imp 2169 2383
imp 2155 2384
imp 2142 2385
imp 1644 2386
imp 1524 2387
imp 1122 2388
imp 835 2389
all 2390
= 837 516
imp 2392 83
all 2393
imp 2394 83
+ 970 1
= 2396 5
imp 2397 83
all 2398
imp 2399 83
+ 935 1
= 2401 5
imp 2402 83
all 2403
imp 2404 83
imp 2400 2405
imp 855 2406
all 2407
* 519 519
+ 2409 1
= 2410 1706
imp 2411 83
all 2412
imp 2413 83
* 1889 1889
= 2148 2415
imp 2416 83
all 2417
imp 2418 83
imp 2419 83
imp 2414 2420
imp 2421 83
= 473 0
imp 871 2423
* 836 696
+ 2425 1
= 2426 1706
imp 2427 83
imp 880 2428
imp 2429 83
imp 2430 83
all 2431
imp 2432 83
imp 876 2433
imp 2434 83
imp 2424 2435
imp 2436 83
= 2148 516
imp 2438 83
all 2439
imp 2440 83
imp 2441 245
+ 516 1
= 2443 1706
imp 2444 83
all 2445
imp 2446 83
+ 909 101
= 2448 910
= 149 1170
imp 2450 83
all 2451
imp 2452 83
imp 2453 930
all 2454
all 2455
s 1269
* 2457 5
s 2458
= 856 2459
imp 2460 83
all 2461
imp 2462 83
* 1 2459
+ 2464 303
= 17 2465
imp 2466 83
all 2467
imp 2468 83
imp 2469 83
imp 2463 2470
imp 2471 83
imp 2472 83
imp 2456 2473
imp 2474 83
imp 2475 83
imp 458 2476
imp 2477 83
imp 2478 83
all 2479
imp 2480 83
imp 2481 83
all 2482
imp 2483 83
= 149 1169
imp 2485 83
all 2486
imp 2487 83
imp 2488 930
all 2489
all 2490
s 1268
* 2492 5
s 2493
= 302 2494
imp 2495 83
all 2496
imp 2497 83
* 1 2494
+ 2499 116
= 17 2500
imp 2501 83
all 2502
imp 2503 83
imp 2504 83
imp 2498 2505
imp 2506 83
imp 2507 83
imp 2491 2508
imp 2509 83
imp 2510 83
imp 458 2511
imp 2512 83
imp 2513 83
all 2514
imp 2515 83
imp 2516 83
all 2517
imp 2518 83
imp 2519 1775
imp 2520 83
imp 2521 83
imp 2484 2522
imp 2523 83
imp 2524 83
imp 2449 2525
imp 2526 83
imp 2527 83
all 2528
imp 2529 83
imp 2530 83
all 2531
imp 2532 83
imp 2533 83
all 2534
imp 2535 83
imp 2536 83
all 2537
imp 2538 83
imp 2447 2539
imp 2540 83
imp 2442 2541
imp 2542 83
* 5 1953
s 2544
+ 2545 1
= 2546 530
imp 2547 83
all 2548
imp 2549 83
+ 535 2544
= 116 2551
imp 2552 83
all 2553
imp 2554 83
imp 2555 83
imp 2550 2556
imp 2557 83
imp 492 2558
imp 966 2559
all 2560
all 2561
imp 2562 986
imp 2563 83
imp 2564 83
imp 458 2565
imp 2566 83
imp 2567 83
all 2568
imp 2569 83
imp 2570 83
all 2571
imp 2572 83
imp 2302 1604
all 2574
all 2575
= 324 2323
imp 2577 83
all 2578
imp 2579 83
+ 2328 101
= 17 2581
imp 2582 83
all 2583
imp 2584 83
imp 2585 83
imp 2580 2586
imp 2587 83
imp 2588 83
imp 2576 2589
imp 2590 83
imp 2591 83
imp 458 2592
imp 2593 83
imp 2594 83
all 2595
imp 2596 83
imp 2597 83
all 2598
imp 2599 83
imp 2600 1867
imp 2573 2601
imp 2543 2602
imp 2437 2603
imp 2422 2604
imp 2408 2605
imp 2395 2606
imp 1644 2607
imp 1524 2608
imp 1122 2609
imp 835 2610
all 2611
all 2612
= 837 524
imp 2614 83
all 2615
imp 2616 83
+ 1350 1
= 2618 5
imp 2619 83
all 2620
imp 2621 83
= 1136 5
imp 2623 83
all 2624
imp 2625 83
imp 2622 2626
imp 855 2627
all 2628
* 516 516
+ 2630 1
= 2631 934
imp 2632 83
all 2633
imp 2634 83
* 1289 1289
= 2401 2636
imp 2637 83
all 2638
imp 2639 83
imp 2640 83
imp 2635 2641
imp 2642 83
= 1683 934
imp 2644 83
imp 880 2645
imp 2646 83
imp 2647 83
all 2648
imp 2649 83
imp 876 2650
imp 2651 83
imp 1681 2652
imp 2653 83
= 2401 524
imp 2655 83
all 2656
imp 2657 83
imp 2658 245
+ 524 1
= 2660 934
imp 2661 83
all 2662
imp 2663 83
+ 1372 101
= 2665 1953
v n18
* 442 2667
= 149 2668
imp 2669 83
all 2670
imp 2671 83
imp 2672 930
all 2673
all 2674
s 2198
* 2676 5
s 2677
= 856 2678
imp 2679 83
all 2680
imp 2681 83
* 1 2678
+ 2683 303
= 17 2684
imp 2685 83
all 2686
imp 2687 83
imp 2688 83
imp 2682 2689
imp 2690 83
imp 2691 83
imp 2675 2692
imp 2693 83
imp 2694 83
imp 458 2695
imp 2696 83
imp 2697 83
all 2698
imp 2699 83
imp 2700 83
all 2701
imp 2702 83
= 149 2667
imp 2704 83
all 2705
imp 2706 83
imp 2707 930
all 2708
all 2709
s 2197
* 2711 5
s 2712
= 302 2713
imp 2714 83
all 2715
imp 2716 83
* 1 2713
+ 2718 116
= 17 2719
imp 2720 83
all 2721
imp 2722 83
imp 2723 83
imp 2717 2724
imp 2725 83
imp 2726 83
imp 2710 2727
imp 2728 83
imp 2729 83
imp 458 2730
imp 2731 83
imp 2732 83
all 2733
imp 2734 83
imp 2735 83
all 2736
imp 2737 83
imp 2738 1775
imp 2739 83
imp 2740 83
imp 2703 2741
imp 2742 83
imp 2743 83
imp 2666 2744
imp 2745 83
imp 2746 83
all 2747
imp 2748 83
imp 2749 83
all 2750
imp 2751 83
imp 2752 83
all 2753
imp 2754 83
imp 2755 83
all 2756
imp 2757 83
imp 2664 2758
imp 2759 83
imp 2659 2760
imp 2761 83
= 149 1372
imp 2763 83
all 2764
imp 2765 83
* 5 1158
s 2767
+ 2768 1
= 2769 530
imp 2770 83
all 2771
imp 2772 83
+ 535 2767
= 116 2774
imp 2775 83
all 2776
imp 2777 83
imp 2778 83
imp 2773 2779
imp 2780 83
imp 492 2781
imp 2766 2782
all 2783
all 2784
* 1350 5
s 2786
= 302 2787
imp 2788 83
all 2789
imp 2790 83
* 1 2787
+ 2792 116
= 17 2793
imp 2794 83
all 2795
imp 2796 83
imp 2797 83
imp 2791 2798
imp 2799 83
imp 2800 83
imp 2785 2801
imp 2802 83
imp 2803 83
imp 458 2804
imp 2805 83
imp 2806 83
all 2807
imp 2808 83
imp 2809 83
all 2810
imp 2811 83
imp 2812 1868
imp 2762 2813
imp 2654 2814
imp 2643 2815
imp 2629 2816
imp 2617 2817
imp 1644 2818
imp 1524 2819
imp 1122 2820
imp 835 2821
all 2822
all 2823
all 2824
= 837 1123
imp 2826 83
all 2827
imp 2828 83
+ 1291 1
= 2830 5
imp 2831 83
all 2832
imp 2833 83
+ 1715 1
= 2835 5
imp 2836 83
all 2837
imp 2838 83
imp 2834 2839
imp 855 2840
all 2841
= 1664 1130
imp 2843 83
all 2844
imp 2845 83
= 1136 1672
imp 2847 83
all 2848
imp 2849 83
imp 2850 83
imp 2846 2851
imp 2852 83
= 1683 1130
imp 2854 83
imp 880 2855
imp 2856 83
imp 2857 83
all 2858
imp 2859 83
imp 876 2860
imp 2861 83
imp 1681 2862
imp 2863 83
imp 1148 245
imp 1233 1775
imp 2866 83
imp 2867 83
imp 1198 2868
imp 2869 83
imp 2870 83
imp 1159 2871
imp 2872 83
imp 2873 83
all 2874
imp 2875 83
imp 2876 83
all 2877
imp 2878 83
imp 2879 83
all 2880
imp 2881 83
imp 2882 83
all 2883
imp 2884 83
imp 1155 2885
imp 2886 83
imp 2865 2887
imp 2888 83
imp 1803 1285
all 2890
all 2891
imp 2892 1838
imp 2893 83
imp 2894 83
imp 458 2895
imp 2896 83
imp 2897 83
all 2898
imp 2899 83
imp 2900 83
all 2901
imp 2902 83
imp 2903 1868
imp 2889 2904
imp 2864 2905
imp 2853 2906
imp 2842 2907
imp 2829 2908
imp 1644 2909
imp 1524 2910
imp 1122 2911
imp 835 2912
all 2913
all 2914
all 2915
all 2916
hyp
spec 1883 303 2918
spec 2917 116 2919
spec 2825 101 2920
spec 2613 17 2921
spec 2391 5 2922
spec 2138 1 2923
mp 835 2924 2918
mp 1122 2925 2918
mp 1524 2926 2918
mp 1644 2927 2918
mp 1648 2928 2918
mp 1662 2929 2918
mp 1679 2930 2918
mp 1694 2931 2918
mp 1799 2932 2918
mp 1849 2933 2918
mp 1863 2934 2918
intro 2935
intro 2936
intro 2937
intro 2938
intro 2939
intro 2940
intro 2941
gen 2942
gen 2943
gen 2944
gen 2945
gen 2946
gen 2947
intro 2948
intro 2949
intro 2950
intro 2951
intro 2952
s 1058
* 2954 5
s 2955
= 324 2956
imp 2957 83
all 2958
imp 2959 83
* 1 2956
+ 2961 101
= 17 2962
imp 2963 83
all 2964
imp 2965 83
imp 2966 83
imp 2960 2967
imp 2968 83
= 149 1289
imp 2970 83
all 2971
imp 2972 83
= 524 0
imp 2974 245
= 64 1123
imp 2976 83
imp 575 2977
imp 2978 83
imp 2979 83
all 2980
imp 2981 83
imp 2974 83
imp 2983 593
imp 586 2984
imp 2985 83
imp 2982 2986
imp 2987 83
imp 2988 83
imp 2975 2989
imp 2990 83
imp 2991 83
imp 515 2992
imp 2993 83
imp 2994 83
all 2995
imp 2996 83
imp 509 2997
imp 2998 611
imp 2999 83
imp 3000 666
imp 3001 83
imp 3002 83
all 3003
imp 3004 83
imp 3005 83
all 3006
imp 3007 83
imp 492 3008
imp 2973 3009
all 3010
all 3011
imp 3012 83
imp 2969 3013
imp 3014 83
imp 3015 83
imp 458 3016
imp 3017 83
imp 3018 83
all 3019
imp 3020 83
imp 3021 83
all 3022
imp 3023 83
imp 3024 83
all 3025
= 1123 0
imp 3027 245
= 64 909
imp 3029 83
imp 575 3030
imp 3031 83
imp 3032 83
all 3033
imp 3034 83
imp 3027 83
imp 3036 593
imp 586 3037
imp 3038 83
imp 3035 3039
imp 3040 83
imp 3041 83
imp 3028 3042
imp 3043 83
imp 3044 83
imp 515 3045
imp 3046 83
imp 3047 83
all 3048
imp 3049 83
imp 509 3050
imp 3051 611
imp 3052 83
imp 3053 666
imp 3054 83
imp 3055 83
all 3056
imp 3057 83
imp 3058 83
all 3059
imp 3060 83
imp 492 3061
imp 477 3062
all 3063
all 3064
imp 3065 83
imp 472 3066
imp 3067 83
imp 3068 83
imp 458 3069
imp 3070 83
imp 3071 83
all 3072
imp 3073 83
imp 3074 83
all 3075
imp 3076 83
imp 3077 83
all 3078
imp 3079 83
mp 695 2918 2918
intro 3081
intro 3082
mp 834 2918 3083
intro 3084
dne 3085
spec 694 17 3086
spec 3080 208 3087
= 117 363
imp 3089 83
all 3090
imp 3091 83
= 510 329
imp 3093 83
all 3094
imp 3095 83
* 303 116
= 1700 3097
imp 3098 83
all 3099
imp 3100 83
= 324 972
imp 3102 83
all 3103
imp 3104 83
+ 977 101
= 17 3106
imp 3107 83
all 3108
imp 3109 83
imp 3110 83
imp 3105 3111
imp 3112 83
= 324 1372
imp 3114 83
all 3115
imp 3116 83
imp 3117 809
all 3118
all 3119
all 3120
imp 3121 83
imp 3113 3122
imp 3123 83
imp 3124 83
imp 458 3125
imp 3126 83
imp 3127 83
all 3128
imp 3129 83
imp 3130 83
all 3131
imp 3132 83
imp 3133 83
all 3134
mp 832 2918 2918
intro 3136
intro 3137
mp 834 2918 3138
intro 3139
dne 3140
mp 829 2918 2918
intro 3142
intro 3143
mp 831 3141 3144
intro 3145
dne 3146
spec 828 473 3147
* 473 303
= 1939 3149
imp 3150 83
all 3151
imp 3152 83
* 696 473
= 2190 3154
imp 3155 83
all 3156
imp 3157 83
* 519 696
= 2443 3159
imp 3160 83
all 3161
imp 3162 83
* 516 519
= 8 3164
imp 3165 83
all 3166
imp 3167 83
= 1 516
s 1291
* 3170 5
s 3171
= 1890 3172
imp 3173 83
all 3174
imp 3175 83
* 1 3172
+ 3177 519
= 17 3178
imp 3179 83
all 3180
imp 3181 83
imp 3182 83
imp 3176 3183
imp 3184 83
= 149 2241
imp 3186 83
all 3187
imp 3188 83
= 1268 0
imp 3190 245
= 64 2197
imp 3192 83
imp 575 3193
imp 3194 83
imp 3195 83
all 3196
imp 3197 83
imp 3190 83
imp 3199 593
imp 586 3200
imp 3201 83
imp 3198 3202
imp 3203 83
imp 3204 83
imp 3191 3205
imp 3206 83
imp 3207 83
imp 515 3208
imp 3209 83
imp 3210 83
all 3211
imp 3212 83
imp 509 3213
imp 3214 611
imp 3215 83
imp 3216 666
imp 3217 83
imp 3218 83
all 3219
imp 3220 83
imp 3221 83
all 3222
imp 3223 83
imp 492 3224
imp 3189 3225
all 3226
all 3227
imp 3228 83
imp 3185 3229
imp 3230 83
imp 3231 83
imp 458 3232
imp 3233 83
imp 3234 83
all 3235
imp 3236 83
imp 3237 83
all 3238
imp 3239 83
= 2835 909
imp 3241 83
all 3242
imp 3243 83
imp 3244 1063
+ 909 1
= 3246 910
imp 3247 83
all 3248
imp 3249 83
+ 1268 101
= 3251 1269
v n20
* 442 3253
= 149 3254
imp 3255 83
all 3256
imp 3257 83
imp 3258 930
all 3259
all 3260
s 2668
* 3262 5
s 3263
= 856 3264
imp 3265 83
all 3266
imp 3267 83
* 1 3264
+ 3269 303
= 17 3270
imp 3271 83
all 3272
imp 3273 83
imp 3274 83
imp 3268 3275
imp 3276 83
imp 3277 83
imp 3261 3278
imp 3279 83
imp 3280 83
imp 458 3281
imp 3282 83
imp 3283 83
all 3284
imp 3285 83
imp 3286 83
all 3287
imp 3288 83
= 149 3253
imp 3290 83
all 3291
imp 3292 83
imp 3293 930
all 3294
all 3295
s 2667
* 3297 5
s 3298
= 302 3299
imp 3300 83
all 3301
imp 3302 83
* 1 3299
+ 3304 116
= 17 3305
imp 3306 83
all 3307
imp 3308 83
imp 3309 83
imp 3303 3310
imp 3311 83
imp 3312 83
imp 3296 3313
imp 3314 83
imp 3315 83
imp 458 3316
imp 3317 83
imp 3318 83
all 3319
imp 3320 83
imp 3321 83
all 3322
imp 3323 83
* 59 909
= 3325 17
imp 3326 83
imp 1011 3327
imp 3328 83
imp 3329 83
imp 3324 3330
imp 3331 83
imp 3332 83
imp 3289 3333
imp 3334 83
imp 3335 83
imp 3252 3336
imp 3337 83
imp 3338 83
all 3339
imp 3340 83
imp 3341 83
all 3342
imp 3343 83
imp 3344 83
all 3345
imp 3346 83
imp 3347 83
all 3348
imp 3349 83
imp 3250 3350
imp 3351 83
imp 3245 3352
imp 3353 83
imp 871 517
* 836 524
+ 3356 1
= 3357 910
imp 3358 83
imp 880 3359
imp 3360 83
imp 3361 83
all 3362
imp 3363 83
imp 876 3364
imp 3365 83
imp 3355 3366
imp 3367 83
+ 1989 1
= 3369 5
imp 3370 83
all 3371
imp 3372 83
+ 1954 1
= 3374 5
imp 3375 83
all 3376
imp 3377 83
imp 3373 3378
imp 855 3379
all 3380
= 837 909
imp 3382 83
all 3383
imp 3384 83
= 837 1372
imp 3386 83
all 3387
imp 3388 83
+ 2241 1
= 3390 5
imp 3391 83
all 3392
imp 3393 83
+ 2206 1
= 3395 5
imp 3396 83
all 3397
imp 3398 83
imp 3394 3399
imp 855 3400
all 3401
imp 871 2974
* 836 1123
+ 3404 1
= 3405 1953
imp 3406 83
imp 880 3407
imp 3408 83
imp 3409 83
all 3410
imp 3411 83
imp 876 3412
imp 3413 83
imp 3403 3414
imp 3415 83
= 3374 1372
imp 3417 83
all 3418
imp 3419 83
imp 3420 517
+ 1372 1
= 3422 1953
imp 3423 83
all 3424
imp 3425 83
+ 2197 101
= 3427 2198
v n21
* 442 3429
= 149 3430
imp 3431 83
all 3432
imp 3433 83
imp 3434 930
all 3435
all 3436
s 1161
* 3438 5
s 3439
= 856 3440
imp 3441 83
all 3442
imp 3443 83
* 1 3440
+ 3445 303
= 17 3446
imp 3447 83
all 3448
imp 3449 83
imp 3450 83
imp 3444 3451
imp 3452 83
imp 3453 83
imp 3437 3454
imp 3455 83
imp 3456 83
imp 458 3457
imp 3458 83
imp 3459 83
all 3460
imp 3461 83
imp 3462 83
all 3463
imp 3464 83
= 149 3429
imp 3466 83
all 3467
imp 3468 83
imp 3469 930
all 3470
all 3471
s 1160
* 3473 5
s 3474
= 302 3475
imp 3476 83
all 3477
imp 3478 83
* 1 3475
+ 3480 116
= 17 3481
imp 3482 83
all 3483
imp 3484 83
imp 3485 83
imp 3479 3486
imp 3487 83
imp 3488 83
imp 3472 3489
imp 3490 83
imp 3491 83
imp 458 3492
imp 3493 83
imp 3494 83
all 3495
imp 3496 83
imp 3497 83
all 3498
imp 3499 83
* 59 1372
= 3501 17
imp 3502 83
imp 1011 3503
imp 3504 83
imp 3505 83
imp 3500 3506
imp 3507 83
imp 3508 83
imp 3465 3509
imp 3510 83
imp 3511 83
imp 3428 3512
imp 3513 83
imp 3514 83
all 3515
imp 3516 83
imp 3517 83
all 3518
imp 3519 83
imp 3520 83
all 3521
imp 3522 83
imp 3523 83
all 3524
imp 3525 83
imp 3426 3526
imp 3527 83
imp 3421 3528
imp 3529 83
s 1989
* 3531 5
s 3532
= 324 3533
imp 3534 83
all 3535
imp 3536 83
* 1 3533
+ 3538 101
= 17 3539
imp 3540 83
all 3541
imp 3542 83
imp 3543 83
imp 3537 3544
imp 3545 83
= 149 2492
imp 3547 83
all 3548
imp 3549 83
= 2197 0
imp 3551 245
= 64 1169
imp 3553 83
imp 575 3554
imp 3555 83
imp 3556 83
all 3557
imp 3558 83
imp 3551 83
imp 3560 593
imp 586 3561
imp 3562 83
imp 3559 3563
imp 3564 83
imp 3565 83
imp 3552 3566
imp 3567 83
imp 3568 83
imp 515 3569
imp 3570 83
imp 3571 83
all 3572
imp 3573 83
imp 509 3574
imp 3575 611
imp 3576 83
imp 3577 666
imp 3578 83
imp 3579 83
all 3580
imp 3581 83
imp 3582 83
all 3583
imp 3584 83
imp 492 3585
imp 3550 3586
all 3587
all 3588
imp 3589 83
imp 3546 3590
imp 3591 83
imp 3592 83
imp 458 3593
imp 3594 83
imp 3595 83
all 3596
imp 3597 83
imp 3598 83
all 3599
imp 3600 83
= 516 1
imp 3601 3602
imp 3530 3603
imp 3416 3604
imp 3402 3605
imp 3389 3606
= 837 1156
imp 3608 83
all 3609
imp 3610 83
+ 2492 1
= 3612 5
imp 3613 83
all 3614
imp 3615 83
+ 2457 1
= 3617 5
imp 3618 83
all 3619
imp 3620 83
imp 3616 3621
imp 855 3622
all 3623
imp 871 3027
* 836 909
+ 3626 1
= 3627 1158
imp 3628 83
imp 880 3629
imp 3630 83
imp 3631 83
all 3632
imp 3633 83
imp 876 3634
imp 3635 83
imp 3625 3636
imp 3637 83
= 3395 1156
imp 3639 83
all 3640
imp 3641 83
imp 3642 270
+ 1156 1
= 3644 1158
imp 3645 83
all 3646
imp 3647 83
+ 1169 101
= 3649 1170
v n22
* 442 3651
= 149 3652
imp 3653 83
all 3654
imp 3655 83
imp 3656 930
all 3657
all 3658
s 3254
* 3660 5
s 3661
= 856 3662
imp 3663 83
all 3664
imp 3665 83
* 1 3662
+ 3667 303
= 17 3668
imp 3669 83
all 3670
imp 3671 83
imp 3672 83
imp 3666 3673
imp 3674 83
imp 3675 83
imp 3659 3676
imp 3677 83
imp 3678 83
imp 458 3679
imp 3680 83
imp 3681 83
all 3682
imp 3683 83
imp 3684 83
all 3685
imp 3686 83
= 149 3651
imp 3688 83
all 3689
imp 3690 83
imp 3691 930
all 3692
all 3693
s 3253
* 3695 5
s 3696
= 302 3697
imp 3698 83
all 3699
imp 3700 83
* 1 3697
+ 3702 116
= 17 3703
imp 3704 83
all 3705
imp 3706 83
imp 3707 83
imp 3701 3708
imp 3709 83
imp 3710 83
imp 3694 3711
imp 3712 83
imp 3713 83
imp 458 3714
imp 3715 83
imp 3716 83
all 3717
imp 3718 83
imp 3719 83
all 3720
imp 3721 83
imp 3722 1017
imp 3723 83
imp 3724 83
imp 3687 3725
imp 3726 83
imp 3727 83
imp 3650 3728
imp 3729 83
imp 3730 83
all 3731
imp 3732 83
imp 3733 83
all 3734
imp 3735 83
imp 3736 83
all 3737
imp 3738 83
imp 3739 83
all 3740
imp 3741 83
imp 3648 3742
imp 3743 83
imp 3643 3744
imp 3745 83
s 2241
* 3747 5
s 3748
= 324 3749
imp 3750 83
all 3751
imp 3752 83
* 1 3749
+ 3754 101
= 17 3755
imp 3756 83
all 3757
imp 3758 83
imp 3759 83
imp 3753 3760
imp 3761 83
= 149 2711
imp 3763 83
all 3764
imp 3765 83
imp 3766 1098
all 3767
all 3768
imp 3769 83
imp 3762 3770
imp 3771 83
imp 3772 83
imp 458 3773
imp 3774 83
imp 3775 83
all 3776
imp 3777 83
imp 3778 83
all 3779
imp 3780 83
imp 3781 93
imp 3746 3782
imp 3638 3783
imp 3624 3784
imp 3611 3785
all 3786
= 837 1268
imp 3788 83
all 3789
imp 3790 83
+ 2711 1
= 3792 5
imp 3793 83
all 3794
imp 3795 83
+ 2676 1
= 3797 5
imp 3798 83
all 3799
imp 3800 83
imp 3796 3801
imp 855 3802
all 3803
= 882 1269
imp 3805 83
imp 880 3806
imp 3807 83
imp 3808 83
all 3809
imp 3810 83
imp 876 3811
imp 3812 83
imp 872 3813
imp 3814 83
= 3617 1268
imp 3816 83
all 3817
imp 3818 83
imp 3819 270
+ 1268 1
= 3821 1269
imp 3822 83
all 3823
imp 3824 83
+ 2667 101
= 3826 2668
v n23
* 442 3828
= 149 3829
imp 3830 83
all 3831
imp 3832 83
imp 3833 930
all 3834
all 3835
s 3430
* 3837 5
s 3838
= 856 3839
imp 3840 83
all 3841
imp 3842 83
* 1 3839
+ 3844 303
= 17 3845
imp 3846 83
all 3847
imp 3848 83
imp 3849 83
imp 3843 3850
imp 3851 83
imp 3852 83
imp 3836 3853
imp 3854 83
imp 3855 83
imp 458 3856
imp 3857 83
imp 3858 83
all 3859
imp 3860 83
imp 3861 83
all 3862
imp 3863 83
= 149 3828
imp 3865 83
all 3866
imp 3867 83
imp 3868 930
all 3869
all 3870
s 3429
* 3872 5
s 3873
= 302 3874
imp 3875 83
all 3876
imp 3877 83
* 1 3874
+ 3879 116
= 17 3880
imp 3881 83
all 3882
imp 3883 83
imp 3884 83
imp 3878 3885
imp 3886 83
imp 3887 83
imp 3871 3888
imp 3889 83
imp 3890 83
imp 458 3891
imp 3892 83
imp 3893 83
all 3894
imp 3895 83
imp 3896 83
all 3897
imp 3898 83
imp 3899 1017
imp 3900 83
imp 3901 83
imp 3864 3902
imp 3903 83
imp 3904 83
imp 3827 3905
imp 3906 83
imp 3907 83
all 3908
imp 3909 83
imp 3910 83
all 3911
imp 3912 83
imp 3913 83
all 3914
imp 3915 83
imp 3916 83
all 3917
imp 3918 83
imp 3825 3919
imp 3920 83
imp 3820 3921
imp 3922 83
imp 3923 1114
imp 3815 3924
imp 3804 3925
imp 3791 3926
all 3927
all 3928
spec 1121 1123 2918
spec 3929 516 3930
spec 3787 519 3931
spec 3607 303 3932
mp 3385 3933 2918
mp 3381 3934 2918
mp 3368 3935 2918
mp 3354 3936 2918
mp 3240 3937 2918
refl 519
law 3939
subst 3169 519 303 3938 3940
* 519 101
+ 3942 1
= 3943 3159
imp 3944 83
all 3945
imp 3946 83
= 1700 3942
imp 3948 83
all 3949
imp 3950 83
* 516 116
= 1939 3952
imp 3953 83
all 3954
imp 3955 83
+ 3952 1
= 3957 5
imp 3958 83
all 3959
imp 3960 83
= 1939 5
imp 3962 83
all 3963
imp 3964 83
imp 3961 3965
imp 3956 3966
= 2190 17
imp 3968 83
all 3969
imp 3970 83
= 2190 5
imp 3972 83
all 3973
imp 3974 83
imp 97 3975
imp 3971 3976
all 3977
* 696 17
spec 114 303 2918
spec 3978 3979 3980
spec 3967 3154 3981
= 149 1291
imp 3983 83
all 3984
imp 3985 83
* 148 473
s 3987
= 7 3988
imp 3989 83
all 3990
imp 3991 83
* 1 3988
+ 3993 5
= 696 3994
imp 3995 83
all 3996
imp 3997 83
imp 3998 83
imp 3992 3999
imp 4000 83
= 1372 0
imp 4002 245
= 64 1156
imp 4004 83
imp 575 4005
imp 4006 83
imp 4007 83
all 4008
imp 4009 83
imp 4002 83
imp 4011 593
imp 586 4012
imp 4013 83
imp 4010 4014
imp 4015 83
imp 4016 83
imp 4003 4017
imp 4018 83
imp 4019 83
imp 515 4020
imp 4021 83
imp 4022 83
all 4023
imp 4024 83
imp 509 4025
imp 4026 611
imp 4027 83
* 647 519
s 4029
= 646 4030
imp 4031 83
all 4032
imp 4033 83
* 1 4030
+ 4035 137
= 516 4036
imp 4037 83
all 4038
imp 4039 83
imp 4040 83
imp 4034 4041
imp 4042 83
imp 4043 83
imp 644 4044
imp 4045 83
imp 4046 83
imp 4028 4047
imp 4048 83
imp 4049 83
all 4050
imp 4051 83
imp 4052 83
all 4053
imp 4054 83
imp 4001 4055
imp 3986 4056
all 4057
all 4058
+ 548 1
s 970
* 4061 116
s 4062
= 4060 4063
imp 4064 83
all 4065
imp 4066 83
* 1 4063
+ 4068 473
= 303 4069
imp 4070 83
all 4071
imp 4072 83
imp 4073 83
imp 4067 4074
imp 4075 83
* 5 2198
s 4077
+ 4078 1
= 4079 530
imp 4080 83
all 4081
imp 4082 83
+ 535 4077
= 116 4084
imp 4085 83
all 4086
imp 4087 83
imp 4088 83
imp 4083 4089
imp 4090 83
imp 492 4091
imp 1985 4092
all 4093
all 4094
= 2396 1991
imp 4096 83
all 4097
imp 4098 83
+ 1996 524
= 17 4100
imp 4101 83
all 4102
imp 4103 83
imp 4104 83
imp 4099 4105
imp 4106 83
imp 4107 83
imp 4095 4108
imp 4109 83
imp 4110 83
imp 458 4111
imp 4112 83
imp 4113 83
all 4114
imp 4115 83
imp 4116 83
all 4117
imp 4118 83
* 1123 1123
+ 4120 1
= 4121 910
imp 4122 83
all 4123
imp 4124 83
* 1350 1350
= 2835 4126
imp 4127 83
all 4128
imp 4129 83
imp 4130 83
imp 4125 4131
imp 4132 83
= 196 909
imp 4134 83
all 4135
imp 4136 83
= 196 1372
imp 4138 83
all 4139
imp 4140 83
* 909 909
+ 4142 1
= 4143 1953
imp 4144 83
all 4145
imp 4146 83
* 1291 1291
= 3374 4148
imp 4149 83
all 4150
imp 4151 83
imp 4152 83
imp 4147 4153
imp 4154 83
* 5 1170
s 4156
+ 4157 1
= 4158 530
imp 4159 83
all 4160
imp 4161 83
+ 535 4156
= 116 4163
imp 4164 83
all 4165
imp 4166 83
imp 4167 83
imp 4162 4168
imp 4169 83
imp 492 4170
imp 2237 4171
all 4172
all 4173
= 2618 2243
imp 4175 83
all 4176
imp 4177 83
+ 2248 1123
= 17 4179
imp 4180 83
all 4181
imp 4182 83
imp 4183 83
imp 4178 4184
imp 4185 83
imp 4186 83
imp 4174 4187
imp 4188 83
imp 4189 83
imp 458 4190
imp 4191 83
imp 4192 83
all 4193
imp 4194 83
imp 4195 83
all 4196
imp 4197 83
s 1350
* 4199 303
s 4200
= 1649 4201
imp 4202 83
all 4203
imp 4204 83
* 1 4201
+ 4206 696
= 473 4207
imp 4208 83
all 4209
imp 4210 83
imp 4211 83
imp 4205 4212
imp 4213 83
= 149 1989
imp 4215 83
all 4216
imp 4217 83
= 1156 0
imp 4219 245
= 64 1268
imp 4221 83
imp 575 4222
imp 4223 83
imp 4224 83
all 4225
imp 4226 83
imp 4219 83
imp 4228 593
imp 586 4229
imp 4230 83
imp 4227 4231
imp 4232 83
imp 4233 83
imp 4220 4234
imp 4235 83
imp 4236 83
imp 515 4237
imp 4238 83
imp 4239 83
all 4240
imp 4241 83
imp 509 4242
imp 4243 611
imp 4244 83
imp 4245 1416
imp 4246 83
imp 4247 83
all 4248
imp 4249 83
imp 4250 83
all 4251
imp 4252 83
imp 1369 4253
imp 4218 4254
all 4255
all 4256
* 1350 17
s 4258
= 7 4259
imp 4260 83
all 4261
imp 4262 83
* 1 4259
+ 4264 5
= 101 4265
imp 4266 83
all 4267
imp 4268 83
imp 4269 83
imp 4263 4270
imp 4271 83
= 324 1156
imp 4273 83
all 4274
imp 4275 83
imp 4276 1494
all 4277
all 4278
all 4279
* 516 5
= 1939 4281
imp 4282 83
all 4283
imp 4284 83
imp 4280 4285
imp 4272 4286
imp 1443 4287
imp 4257 4288
imp 4214 4289
imp 1333 4290
imp 4198 4291
imp 3530 4292
imp 4155 4293
imp 4141 4294
= 196 1156
imp 4296 83
all 4297
imp 4298 83
* 1372 1372
+ 4300 1
= 4301 1158
imp 4302 83
all 4303
imp 4304 83
* 1989 1989
= 3395 4306
imp 4307 83
all 4308
imp 4309 83
imp 4310 83
imp 4305 4311
imp 4312 83
imp 3642 2974
* 59 1156
= 4315 17
imp 4316 83
imp 1011 4317
imp 4318 83
imp 4319 83
imp 3722 4320
imp 4321 83
imp 4322 83
imp 3687 4323
imp 4324 83
imp 4325 83
imp 3650 4326
imp 4327 83
imp 4328 83
all 4329
imp 4330 83
imp 4331 83
all 4332
imp 4333 83
imp 4334 83
all 4335
imp 4336 83
imp 4337 83
all 4338
imp 4339 83
imp 3648 4340
imp 4341 83
imp 4314 4342
imp 4343 83
* 5 2668
s 4345
+ 4346 1
= 4347 530
imp 4348 83
all 4349
imp 4350 83
+ 535 4345
= 116 4352
imp 4353 83
all 4354
imp 4355 83
imp 4356 83
imp 4351 4357
imp 4358 83
imp 492 4359
imp 2488 4360
all 4361
all 4362
= 2830 2494
imp 4364 83
all 4365
imp 4366 83
+ 2499 909
= 17 4368
imp 4369 83
all 4370
imp 4371 83
imp 4372 83
imp 4367 4373
imp 4374 83
imp 4375 83
imp 4363 4376
imp 4377 83
imp 4378 83
imp 458 4379
imp 4380 83
imp 4381 83
all 4382
imp 4383 83
imp 4384 83
all 4385
imp 4386 83
* 51 473
s 4388
= 443 4389
imp 4390 83
all 4391
imp 4392 83
* 1 4389
+ 4394 51
= 696 4395
imp 4396 83
all 4397
imp 4398 83
imp 4399 83
imp 4393 4400
imp 4401 83
* 3170 473
s 4403
= 1890 4404
imp 4405 83
all 4406
imp 4407 83
* 1 4404
+ 4409 519
= 696 4410
imp 4411 83
all 4412
imp 4413 83
imp 4414 83
imp 4408 4415
imp 4416 83
* 148 519
s 4418
= 7 4419
imp 4420 83
all 4421
imp 4422 83
* 1 4419
+ 4424 5
= 516 4425
imp 4426 83
all 4427
imp 4428 83
imp 4429 83
imp 4423 4430
imp 4431 83
* 647 524
s 4433
= 646 4434
imp 4435 83
all 4436
imp 4437 83
* 1 4434
+ 4439 137
= 1123 4440
imp 4441 83
all 4442
imp 4443 83
imp 4444 83
imp 4438 4445
imp 4446 83
imp 4447 83
imp 644 4448
imp 4449 83
imp 4450 83
imp 3216 4451
imp 4452 83
imp 4453 83
all 4454
imp 4455 83
imp 4456 83
all 4457
imp 4458 83
imp 4432 4459
imp 3189 4460
all 4461
all 4462
= 116 1436
imp 4464 83
all 4465
imp 4466 83
imp 4467 83
imp 1434 4468
imp 4469 83
* 1291 17
s 4471
= 7 4472
imp 4473 83
all 4474
imp 4475 83
* 1 4472
+ 4477 5
= 116 4478
imp 4479 83
all 4480
imp 4481 83
imp 4482 83
imp 4476 4483
imp 4484 83
= 324 1268
imp 4486 83
all 4487
imp 4488 83
= 696 1470
imp 4490 83
all 4491
imp 4492 83
imp 4493 83
imp 1468 4494
imp 4495 83
= 696 1485
imp 4497 83
all 4498
imp 4499 83
imp 4500 83
imp 1483 4501
imp 4502 83
imp 4503 807
imp 4496 4504
imp 4489 4505
all 4506
all 4507
all 4508
* 524 5
= 2190 4510
imp 4511 83
all 4512
imp 4513 83
imp 4509 4514
imp 4485 4515
imp 4470 4516
imp 4463 4517
imp 4417 4518
imp 4402 4519
imp 4387 4520
imp 4344 4521
imp 4313 4522
imp 4299 4523
all 4524
= 196 1268
imp 4526 83
all 4527
imp 4528 83
* 1156 1156
+ 4530 1
= 4531 1269
imp 4532 83
all 4533
imp 4534 83
* 2241 2241
= 3617 4536
imp 4537 83
all 4538
imp 4539 83
imp 4540 83
imp 4535 4541
imp 4542 83
imp 3819 3027
* 59 1268
= 4545 17
imp 4546 83
imp 1011 4547
imp 4548 83
imp 4549 83
imp 3899 4550
imp 4551 83
imp 4552 83
imp 3864 4553
imp 4554 83
imp 4555 83
imp 3827 4556
imp 4557 83
imp 4558 83
all 4559
imp 4560 83
imp 4561 83
all 4562
imp 4563 83
imp 4564 83
all 4565
imp 4566 83
imp 4567 83
all 4568
imp 4569 83
imp 3825 4570
imp 4571 83
imp 4544 4572
imp 4573 83
* 5 1161
s 4575
+ 4576 1
= 4577 530
imp 4578 83
all 4579
imp 4580 83
+ 535 4575
= 116 4582
imp 4583 83
all 4584
imp 4585 83
imp 4586 83
imp 4581 4587
imp 4588 83
imp 492 4589
imp 2707 4590
all 4591
all 4592
= 3369 2713
imp 4594 83
all 4595
imp 4596 83
+ 2718 1372
= 17 4598
imp 4599 83
all 4600
imp 4601 83
imp 4602 83
imp 4597 4603
imp 4604 83
imp 4605 83
imp 4593 4606
imp 4607 83
imp 4608 83
imp 458 4609
imp 4610 83
imp 4611 83
all 4612
imp 4613 83
imp 4614 83
all 4615
imp 4616 83
* 51 696
s 4618
= 443 4619
imp 4620 83
all 4621
imp 4622 83
* 1 4619
+ 4624 51
= 519 4625
imp 4626 83
all 4627
imp 4628 83
imp 4629 83
imp 4623 4630
imp 4631 83
* 3531 696
s 4633
= 1290 4634
imp 4635 83
all 4636
imp 4637 83
* 1 4634
+ 4639 516
= 519 4640
imp 4641 83
all 4642
imp 4643 83
imp 4644 83
imp 4638 4645
imp 4646 83
* 148 516
s 4648
= 7 4649
imp 4650 83
all 4651
imp 4652 83
* 1 4649
+ 4654 5
= 524 4655
imp 4656 83
all 4657
imp 4658 83
imp 4659 83
imp 4653 4660
imp 4661 83
* 647 1123
s 4663
= 646 4664
imp 4665 83
all 4666
imp 4667 83
* 1 4664
+ 4669 137
= 909 4670
imp 4671 83
all 4672
imp 4673 83
imp 4674 83
imp 4668 4675
imp 4676 83
imp 4677 83
imp 644 4678
imp 4679 83
imp 4680 83
imp 3577 4681
imp 4682 83
imp 4683 83
all 4684
imp 4685 83
imp 4686 83
all 4687
imp 4688 83
imp 4662 4689
imp 3550 4690
all 4691
all 4692
* 1989 17
s 4694
= 7 4695
imp 4696 83
all 4697
imp 4698 83
* 1 4695
+ 4700 5
= 101 4701
imp 4702 83
all 4703
imp 4704 83
imp 4705 83
imp 4699 4706
imp 4707 83
= 324 2197
imp 4709 83
all 4710
imp 4711 83
imp 4712 1494
all 4713
all 4714
all 4715
* 1123 5
= 2443 4717
imp 4718 83
all 4719
imp 4720 83
imp 4716 4721
imp 4708 4722
imp 1443 4723
imp 4693 4724
imp 4647 4725
imp 4632 4726
imp 4617 4727
imp 4574 4728
imp 4543 4729
imp 4529 4730
all 4731
all 4732
= 196 2197
imp 4734 83
all 4735
imp 4736 83
* 1268 1268
+ 4738 1
= 4739 2198
imp 4740 83
all 4741
imp 4742 83
* 2492 2492
= 3797 4744
imp 4745 83
all 4746
imp 4747 83
imp 4748 83
imp 4743 4749
imp 4750 83
= 3797 2197
imp 4752 83
all 4753
imp 4754 83
imp 4755 1370
+ 2197 1
= 4757 2198
imp 4758 83
all 4759
imp 4760 83
+ 1160 101
= 4762 1161
v n24
* 442 4764
= 149 4765
imp 4766 83
all 4767
imp 4768 83
imp 4769 930
all 4770
all 4771
s 3652
* 4773 5
s 4774
= 856 4775
imp 4776 83
all 4777
imp 4778 83
* 1 4775
+ 4780 303
= 17 4781
imp 4782 83
all 4783
imp 4784 83
imp 4785 83
imp 4779 4786
imp 4787 83
imp 4788 83
imp 4772 4789
imp 4790 83
imp 4791 83
imp 458 4792
imp 4793 83
imp 4794 83
all 4795
imp 4796 83
imp 4797 83
all 4798
imp 4799 83
= 149 4764
imp 4801 83
all 4802
imp 4803 83
imp 4804 930
all 4805
all 4806
s 3651
* 4808 5
s 4809
= 302 4810
imp 4811 83
all 4812
imp 4813 83
* 1 4810
+ 4815 116
= 17 4816
imp 4817 83
all 4818
imp 4819 83
imp 4820 83
imp 4814 4821
imp 4822 83
imp 4823 83
imp 4807 4824
imp 4825 83
imp 4826 83
imp 458 4827
imp 4828 83
imp 4829 83
all 4830
imp 4831 83
imp 4832 83
all 4833
imp 4834 83
* 59 2197
= 4836 17
imp 4837 83
imp 1011 4838
imp 4839 83
imp 4840 83
imp 4835 4841
imp 4842 83
imp 4843 83
imp 4800 4844
imp 4845 83
imp 4846 83
imp 4763 4847
imp 4848 83
imp 4849 83
all 4850
imp 4851 83
imp 4852 83
all 4853
imp 4854 83
imp 4855 83
all 4856
imp 4857 83
imp 4858 83
all 4859
imp 4860 83
imp 4761 4861
imp 4862 83
imp 4756 4863
imp 4864 83
* 5 3254
s 4866
+ 4867 1
= 4868 530
imp 4869 83
all 4870
imp 4871 83
+ 535 4866
= 116 4873
imp 4874 83
all 4875
imp 4876 83
imp 4877 83
imp 4872 4878
imp 4879 83
imp 492 4880
imp 1202 4881
all 4882
all 4883
= 3390 1208
imp 4885 83
all 4886
imp 4887 83
+ 1213 1156
= 17 4889
imp 4890 83
all 4891
imp 4892 83
imp 4893 83
imp 4888 4894
imp 4895 83
imp 4896 83
imp 4884 4897
imp 4898 83
imp 4899 83
imp 458 4900
imp 4901 83
imp 4902 83
all 4903
imp 4904 83
imp 4905 83
all 4906
imp 4907 83
* 51 519
s 4909
= 443 4910
imp 4911 83
all 4912
imp 4913 83
* 1 4910
+ 4915 51
= 516 4916
imp 4917 83
all 4918
imp 4919 83
imp 4920 83
imp 4914 4921
imp 4922 83
* 3747 519
s 4924
= 302 4925
imp 4926 83
all 4927
imp 4928 83
* 1 4925
+ 4930 116
= 516 4931
imp 4932 83
all 4933
imp 4934 83
imp 4935 83
imp 4929 4936
imp 4937 83
* 148 524
s 4939
= 7 4940
imp 4941 83
all 4942
imp 4943 83
* 1 4940
+ 4945 5
= 1123 4946
imp 4947 83
all 4948
imp 4949 83
imp 4950 83
imp 4944 4951
imp 4952 83
= 1169 0
imp 4954 245
= 64 2667
imp 4956 83
imp 575 4957
imp 4958 83
imp 4959 83
all 4960
imp 4961 83
imp 4954 83
imp 4963 593
imp 586 4964
imp 4965 83
imp 4962 4966
imp 4967 83
imp 4968 83
imp 4955 4969
imp 4970 83
imp 4971 83
imp 515 4972
imp 4973 83
imp 4974 83
all 4975
imp 4976 83
imp 509 4977
imp 4978 611
imp 4979 83
* 647 909
s 4981
= 646 4982
imp 4983 83
all 4984
imp 4985 83
* 1 4982
+ 4987 137
= 1372 4988
imp 4989 83
all 4990
imp 4991 83
imp 4992 83
imp 4986 4993
imp 4994 83
imp 4995 83
imp 644 4996
imp 4997 83
imp 4998 83
imp 4980 4999
imp 5000 83
imp 5001 83
all 5002
imp 5003 83
imp 5004 83
all 5005
imp 5006 83
imp 4953 5007
imp 3766 5008
all 5009
all 5010
* 2241 17
s 5012
= 7 5013
imp 5014 83
all 5015
imp 5016 83
* 1 5013
+ 5018 5
= 101 5019
imp 5020 83
all 5021
imp 5022 83
imp 5023 83
imp 5017 5024
imp 5025 83
= 324 1169
imp 5027 83
all 5028
imp 5029 83
imp 5030 1494
all 5031
all 5032
all 5033
* 909 5
= 117 5035
imp 5036 83
all 5037
imp 5038 83
imp 5034 5039
imp 5026 5040
imp 1443 5041
imp 5011 5042
imp 4938 5043
imp 4923 5044
imp 4908 5045
imp 4865 5046
imp 4751 5047
imp 4737 5048
all 5049
all 5050
all 5051
= 196 1169
imp 5053 83
all 5054
imp 5055 83
* 2197 2197
+ 5057 1
= 5058 1170
imp 5059 83
all 5060
imp 5061 83
+ 1171 1
* 2711 2711
= 5063 5064
imp 5065 83
all 5066
imp 5067 83
imp 5068 83
imp 5062 5069
imp 5070 83
= 5063 1169
imp 5072 83
all 5073
imp 5074 83
imp 5075 4002
+ 1169 1
= 5077 1170
imp 5078 83
all 5079
imp 5080 83
+ 3253 101
= 5082 3254
v n25
* 442 5084
= 149 5085
imp 5086 83
all 5087
imp 5088 83
imp 5089 930
all 5090
all 5091
s 3829
* 5093 5
s 5094
= 856 5095
imp 5096 83
all 5097
imp 5098 83
* 1 5095
+ 5100 303
= 17 5101
imp 5102 83
all 5103
imp 5104 83
imp 5105 83
imp 5099 5106
imp 5107 83
imp 5108 83
imp 5092 5109
imp 5110 83
imp 5111 83
imp 458 5112
imp 5113 83
imp 5114 83
all 5115
imp 5116 83
imp 5117 83
all 5118
imp 5119 83
= 149 5084
imp 5121 83
all 5122
imp 5123 83
imp 5124 930
all 5125
all 5126
s 3828
* 5128 5
s 5129
= 302 5130
imp 5131 83
all 5132
imp 5133 83
* 1 5130
+ 5135 116
= 17 5136
imp 5137 83
all 5138
imp 5139 83
imp 5140 83
imp 5134 5141
imp 5142 83
imp 5143 83
imp 5127 5144
imp 5145 83
imp 5146 83
imp 458 5147
imp 5148 83
imp 5149 83
all 5150
imp 5151 83
imp 5152 83
all 5153
imp 5154 83
* 59 1169
= 5156 17
imp 5157 83
imp 1011 5158
imp 5159 83
imp 5160 83
imp 5155 5161
imp 5162 83
imp 5163 83
imp 5120 5164
imp 5165 83
imp 5166 83
imp 5083 5167
imp 5168 83
imp 5169 83
all 5170
imp 5171 83
imp 5172 83
all 5173
imp 5174 83
imp 5175 83
all 5176
imp 5177 83
imp 5178 83
all 5179
imp 5180 83
imp 5081 5181
imp 5182 83
imp 5076 5183
imp 5184 83
* 5 3430
s 5186
+ 5187 1
= 5188 530
imp 5189 83
all 5190
imp 5191 83
+ 535 5186
= 116 5193
imp 5194 83
all 5195
imp 5196 83
imp 5197 83
imp 5192 5198
imp 5199 83
imp 492 5200
imp 3293 5201
all 5202
all 5203
= 3612 3299
imp 5205 83
all 5206
imp 5207 83
+ 3304 1268
= 17 5209
imp 5210 83
all 5211
imp 5212 83
imp 5213 83
imp 5208 5214
imp 5215 83
imp 5216 83
imp 5204 5217
imp 5218 83
imp 5219 83
imp 458 5220
imp 5221 83
imp 5222 83
all 5223
imp 5224 83
imp 5225 83
all 5226
imp 5227 83
= 524 1326
imp 5229 83
all 5230
imp 5231 83
imp 5232 83
imp 1324 5233
imp 5234 83
s 2492
* 5236 303
s 5237
= 302 5238
imp 5239 83
all 5240
imp 5241 83
* 1 5238
+ 5243 116
= 524 5244
imp 5245 83
all 5246
imp 5247 83
imp 5248 83
imp 5242 5249
imp 5250 83
= 149 1206
imp 5252 83
all 5253
imp 5254 83
= 909 1362
imp 5256 83
all 5257
imp 5258 83
imp 5259 83
imp 1360 5260
imp 5261 83
= 2667 0
imp 5263 245
= 64 1160
imp 5265 83
imp 575 5266
imp 5267 83
imp 5268 83
all 5269
imp 5270 83
imp 5263 83
imp 5272 593
imp 586 5273
imp 5274 83
imp 5271 5275
imp 5276 83
imp 5277 83
imp 5264 5278
imp 5279 83
imp 5280 83
imp 515 5281
imp 5282 83
imp 5283 83
all 5284
imp 5285 83
imp 509 5286
imp 5287 611
imp 5288 83
= 1156 1405
imp 5290 83
all 5291
imp 5292 83
imp 5293 83
imp 1403 5294
imp 5295 83
imp 5296 83
imp 644 5297
imp 5298 83
imp 5299 83
imp 5289 5300
imp 5301 83
imp 5302 83
all 5303
imp 5304 83
imp 5305 83
all 5306
imp 5307 83
imp 5262 5308
imp 5255 5309
all 5310
all 5311
* 2492 17
s 5313
= 7 5314
imp 5315 83
all 5316
imp 5317 83
* 1 5314
+ 5319 5
= 101 5320
imp 5321 83
all 5322
imp 5323 83
imp 5324 83
imp 5318 5325
imp 5326 83
= 324 2667
imp 5328 83
all 5329
imp 5330 83
imp 5331 1494
all 5332
all 5333
all 5334
* 1372 5
= 117 5336
imp 5337 83
all 5338
imp 5339 83
imp 5335 5340
imp 5327 5341
imp 1443 5342
imp 5312 5343
imp 5251 5344
imp 5235 5345
imp 5228 5346
imp 5185 5347
imp 5071 5348
imp 5056 5349
all 5350
all 5351
all 5352
all 5353
= 196 2667
imp 5355 83
all 5356
imp 5357 83
* 1169 1169
+ 5359 1
= 5360 2668
imp 5361 83
all 5362
imp 5363 83
+ 3262 1
* 1206 1206
= 5365 5366
imp 5367 83
all 5368
imp 5369 83
imp 5370 83
imp 5364 5371
imp 5372 83
= 5365 2667
imp 5374 83
all 5375
imp 5376 83
imp 5377 4219
+ 2667 1
= 5379 2668
imp 5380 83
all 5381
imp 5382 83
+ 3429 101
= 5384 3430
v n26
* 442 5386
= 149 5387
imp 5388 83
all 5389
imp 5390 83
imp 5391 930
all 5392
all 5393
s 4765
* 5395 5
s 5396
= 856 5397
imp 5398 83
all 5399
imp 5400 83
* 1 5397
+ 5402 303
= 17 5403
imp 5404 83
all 5405
imp 5406 83
imp 5407 83
imp 5401 5408
imp 5409 83
imp 5410 83
imp 5394 5411
imp 5412 83
imp 5413 83
imp 458 5414
imp 5415 83
imp 5416 83
all 5417
imp 5418 83
imp 5419 83
all 5420
imp 5421 83
= 149 5386
imp 5423 83
all 5424
imp 5425 83
imp 5426 930
all 5427
all 5428
s 4764
* 5430 5
s 5431
= 302 5432
imp 5433 83
all 5434
imp 5435 83
* 1 5432
+ 5437 116
= 17 5438
imp 5439 83
all 5440
imp 5441 83
imp 5442 83
imp 5436 5443
imp 5444 83
imp 5445 83
imp 5429 5446
imp 5447 83
imp 5448 83
imp 458 5449
imp 5450 83
imp 5451 83
all 5452
imp 5453 83
imp 5454 83
all 5455
imp 5456 83
* 59 2667
= 5458 17
imp 5459 83
imp 1011 5460
imp 5461 83
imp 5462 83
imp 5457 5463
imp 5464 83
imp 5465 83
imp 5422 5466
imp 5467 83
imp 5468 83
imp 5385 5469
imp 5470 83
imp 5471 83
all 5472
imp 5473 83
imp 5474 83
all 5475
imp 5476 83
imp 5477 83
all 5478
imp 5479 83
imp 5480 83
all 5481
imp 5482 83
imp 5383 5483
imp 5484 83
imp 5378 5485
imp 5486 83
* 5 3652
s 5488
+ 5489 1
= 5490 530
imp 5491 83
all 5492
imp 5493 83
+ 535 5488
= 116 5495
imp 5496 83
all 5497
imp 5498 83
imp 5499 83
imp 5494 5500
imp 5501 83
imp 492 5502
imp 3469 5503
all 5504
all 5505
= 3792 3475
imp 5507 83
all 5508
imp 5509 83
+ 3480 2197
= 17 5511
imp 5512 83
all 5513
imp 5514 83
imp 5515 83
imp 5510 5516
imp 5517 83
imp 5518 83
imp 5506 5519
imp 5520 83
imp 5521 83
imp 458 5522
imp 5523 83
imp 5524 83
all 5525
imp 5526 83
imp 5527 83
all 5528
imp 5529 83
s 2711
* 5531 303
s 5532
= 302 5533
imp 5534 83
all 5535
imp 5536 83
* 1 5533
+ 5538 116
= 473 5539
imp 5540 83
all 5541
imp 5542 83
imp 5543 83
imp 5537 5544
imp 5545 83
= 149 3297
imp 5547 83
all 5548
imp 5549 83
= 1160 0
imp 5551 245
= 64 3253
imp 5553 83
imp 575 5554
imp 5555 83
imp 5556 83
all 5557
imp 5558 83
imp 5551 83
imp 5560 593
imp 586 5561
imp 5562 83
imp 5559 5563
imp 5564 83
imp 5565 83
imp 5552 5566
imp 5567 83
imp 5568 83
imp 515 5569
imp 5570 83
imp 5571 83
all 5572
imp 5573 83
imp 509 5574
imp 5575 611
imp 5576 83
imp 5577 1416
imp 5578 83
imp 5579 83
all 5580
imp 5581 83
imp 5582 83
all 5583
imp 5584 83
imp 1369 5585
imp 5550 5586
all 5587
all 5588
* 2711 17
s 5590
= 7 5591
imp 5592 83
all 5593
imp 5594 83
* 1 5591
+ 5596 5
= 101 5597
imp 5598 83
all 5599
imp 5600 83
imp 5601 83
imp 5595 5602
imp 5603 83
= 324 1160
imp 5605 83
all 5606
imp 5607 83
imp 5608 1494
all 5609
all 5610
all 5611
* 1156 5
= 117 5613
imp 5614 83
all 5615
imp 5616 83
imp 5612 5617
imp 5604 5618
imp 1443 5619
imp 5589 5620
imp 5546 5621
imp 1333 5622
imp 5530 5623
imp 5487 5624
imp 5373 5625
imp 5358 5626
all 5627
all 5628
all 5629
all 5630
all 5631
= 196 1160
imp 5633 83
all 5634
imp 5635 83
* 2667 2667
+ 5637 1
= 5638 1161
imp 5639 83
all 5640
imp 5641 83
+ 3438 1
* 3297 3297
= 5643 5644
imp 5645 83
all 5646
imp 5647 83
imp 5648 83
imp 5642 5649
imp 5650 83
= 5643 1160
imp 5652 83
all 5653
imp 5654 83
imp 5655 3190
+ 1160 1
= 5657 1161
imp 5658 83
all 5659
imp 5660 83
+ 3651 101
= 5662 3652
v n27
* 442 5664
= 149 5665
imp 5666 83
all 5667
imp 5668 83
imp 5669 930
all 5670
all 5671
s 5085
* 5673 5
s 5674
= 856 5675
imp 5676 83
all 5677
imp 5678 83
* 1 5675
+ 5680 303
= 17 5681
imp 5682 83
all 5683
imp 5684 83
imp 5685 83
imp 5679 5686
imp 5687 83
imp 5688 83
imp 5672 5689
imp 5690 83
imp 5691 83
imp 458 5692
imp 5693 83
imp 5694 83
all 5695
imp 5696 83
imp 5697 83
all 5698
imp 5699 83
= 149 5664
imp 5701 83
all 5702
imp 5703 83
imp 5704 930
all 5705
all 5706
s 5084
* 5708 5
s 5709
= 302 5710
imp 5711 83
all 5712
imp 5713 83
* 1 5710
+ 5715 116
= 17 5716
imp 5717 83
all 5718
imp 5719 83
imp 5720 83
imp 5714 5721
imp 5722 83
imp 5723 83
imp 5707 5724
imp 5725 83
imp 5726 83
imp 458 5727
imp 5728 83
imp 5729 83
all 5730
imp 5731 83
imp 5732 83
all 5733
imp 5734 83
* 59 1160
= 5736 17
imp 5737 83
imp 1011 5738
imp 5739 83
imp 5740 83
imp 5735 5741
imp 5742 83
imp 5743 83
imp 5700 5744
imp 5745 83
imp 5746 83
imp 5663 5747
imp 5748 83
imp 5749 83
all 5750
imp 5751 83
imp 5752 83
all 5753
imp 5754 83
imp 5755 83
all 5756
imp 5757 83
imp 5758 83
all 5759
imp 5760 83
imp 5661 5761
imp 5762 83
imp 5656 5763
imp 5764 83
* 5 3829
s 5766
+ 5767 1
= 5768 530
imp 5769 83
all 5770
imp 5771 83
+ 535 5766
= 116 5773
imp 5774 83
all 5775
imp 5776 83
imp 5777 83
imp 5772 5778
imp 5779 83
imp 492 5780
imp 3691 5781
all 5782
all 5783
= 1290 3697
imp 5785 83
all 5786
imp 5787 83
+ 3702 516
= 17 5789
imp 5790 83
all 5791
imp 5792 83
imp 5793 83
imp 5788 5794
imp 5795 83
imp 5796 83
imp 5784 5797
imp 5798 83
imp 5799 83
imp 458 5800
imp 5801 83
imp 5802 83
all 5803
imp 5804 83
imp 5805 83
all 5806
imp 5807 83
s 1206
* 5809 303
s 5810
= 302 5811
imp 5812 83
all 5813
imp 5814 83
* 1 5811
+ 5816 116
= 473 5817
imp 5818 83
all 5819
imp 5820 83
imp 5821 83
imp 5815 5822
imp 5823 83
= 149 3473
imp 5825 83
all 5826
imp 5827 83
= 3253 0
imp 5829 245
= 64 3429
imp 5831 83
imp 575 5832
imp 5833 83
imp 5834 83
all 5835
imp 5836 83
imp 5829 83
imp 5838 593
imp 586 5839
imp 5840 83
imp 5837 5841
imp 5842 83
imp 5843 83
imp 5830 5844
imp 5845 83
imp 5846 83
imp 515 5847
imp 5848 83
imp 5849 83
all 5850
imp 5851 83
imp 509 5852
imp 5853 611
imp 5854 83
imp 5855 1416
imp 5856 83
imp 5857 83
all 5858
imp 5859 83
imp 5860 83
all 5861
imp 5862 83
imp 1369 5863
imp 5828 5864
all 5865
all 5866
* 1206 17
s 5868
= 7 5869
imp 5870 83
all 5871
imp 5872 83
* 1 5869
+ 5874 5
= 101 5875
imp 5876 83
all 5877
imp 5878 83
imp 5879 83
imp 5873 5880
imp 5881 83
= 324 3253
imp 5883 83
all 5884
imp 5885 83
imp 5886 1494
all 5887
all 5888
all 5889
imp 5890 1503
imp 5882 5891
imp 1443 5892
imp 5867 5893
imp 5824 5894
imp 1333 5895
imp 5808 5896
imp 5765 5897
imp 5651 5898
imp 5636 5899
all 5900
all 5901
all 5902
all 5903
all 5904
all 5905
= 196 3253
imp 5907 83
all 5908
imp 5909 83
* 1160 1160
+ 5911 1
= 5912 3254
imp 5913 83
all 5914
imp 5915 83
+ 3660 1
* 3473 3473
= 5917 5918
imp 5919 83
all 5920
imp 5921 83
imp 5922 83
imp 5916 5923
imp 5924 83
= 5917 3253
imp 5926 83
all 5927
imp 5928 83
imp 5929 1149
+ 3253 1
= 5931 3254
imp 5932 83
all 5933
imp 5934 83
+ 3828 101
= 5936 3829
v n28
* 442 5938
= 149 5939
imp 5940 83
all 5941
imp 5942 83
imp 5943 930
all 5944
all 5945
s 5387
* 5947 5
s 5948
= 856 5949
imp 5950 83
all 5951
imp 5952 83
* 1 5949
+ 5954 303
= 17 5955
imp 5956 83
all 5957
imp 5958 83
imp 5959 83
imp 5953 5960
imp 5961 83
imp 5962 83
imp 5946 5963
imp 5964 83
imp 5965 83
imp 458 5966
imp 5967 83
imp 5968 83
all 5969
imp 5970 83
imp 5971 83
all 5972
imp 5973 83
= 149 5938
imp 5975 83
all 5976
imp 5977 83
imp 5978 930
all 5979
all 5980
s 5386
* 5982 5
s 5983
= 302 5984
imp 5985 83
all 5986
imp 5987 83
* 1 5984
+ 5989 116
= 17 5990
imp 5991 83
all 5992
imp 5993 83
imp 5994 83
imp 5988 5995
imp 5996 83
imp 5997 83
imp 5981 5998
imp 5999 83
imp 6000 83
imp 458 6001
imp 6002 83
imp 6003 83
all 6004
imp 6005 83
imp 6006 83
all 6007
imp 6008 83
imp 6009 1239
imp 6010 83
imp 6011 83
imp 5974 6012
imp 6013 83
imp 6014 83
imp 5937 6015
imp 6016 83
imp 6017 83
all 6018
imp 6019 83
imp 6020 83
all 6021
imp 6022 83
imp 6023 83
all 6024
imp 6025 83
imp 6026 83
all 6027
imp 6028 83
imp 5935 6029
imp 6030 83
imp 5930 6031
imp 6032 83
* 5 4765
s 6034
+ 6035 1
= 6036 530
imp 6037 83
all 6038
imp 6039 83
+ 535 6034
= 116 6041
imp 6042 83
all 6043
imp 6044 83
imp 6045 83
imp 6040 6046
imp 6047 83
imp 492 6048
imp 3868 6049
all 6050
all 6051
= 1290 3874
imp 6053 83
all 6054
imp 6055 83
+ 3879 516
= 17 6057
imp 6058 83
all 6059
imp 6060 83
imp 6061 83
imp 6056 6062
imp 6063 83
imp 6064 83
imp 6052 6065
imp 6066 83
imp 6067 83
imp 458 6068
imp 6069 83
imp 6070 83
all 6071
imp 6072 83
imp 6073 83
all 6074
imp 6075 83
s 3297
* 6077 303
s 6078
= 302 6079
imp 6080 83
all 6081
imp 6082 83
* 1 6079
+ 6084 116
= 473 6085
imp 6086 83
all 6087
imp 6088 83
imp 6089 83
imp 6083 6090
imp 6091 83
= 149 3695
imp 6093 83
all 6094
imp 6095 83
imp 6096 1425
all 6097
all 6098
* 3297 17
s 6100
= 7 6101
imp 6102 83
all 6103
imp 6104 83
* 1 6101
+ 6106 5
= 101 6107
imp 6108 83
all 6109
imp 6110 83
imp 6111 83
imp 6105 6112
imp 6113 83
= 324 3429
imp 6115 83
all 6116
imp 6117 83
imp 6118 1494
all 6119
all 6120
all 6121
imp 6122 1503
imp 6114 6123
imp 1443 6124
imp 6099 6125
imp 6092 6126
imp 1333 6127
imp 6076 6128
imp 6033 6129
imp 5925 6130
imp 5910 6131
all 6132
all 6133
all 6134
all 6135
all 6136
all 6137
all 6138
= 196 3429
imp 6140 83
all 6141
imp 6142 83
* 3253 3253
+ 6144 1
= 6145 3430
imp 6146 83
all 6147
imp 6148 83
+ 3837 1
* 3695 3695
= 6150 6151
imp 6152 83
all 6153
imp 6154 83
imp 6155 83
imp 6149 6156
imp 6157 83
= 6150 3429
imp 6159 83
all 6160
imp 6161 83
imp 6162 1149
+ 3429 1
= 6164 3430
imp 6165 83
all 6166
imp 6167 83
+ 4764 101
= 6169 4765
v n29
* 442 6171
= 149 6172
imp 6173 83
all 6174
imp 6175 83
imp 6176 930
all 6177
all 6178
s 5665
* 6180 5
s 6181
= 856 6182
imp 6183 83
all 6184
imp 6185 83
* 1 6182
+ 6187 303
= 17 6188
imp 6189 83
all 6190
imp 6191 83
imp 6192 83
imp 6186 6193
imp 6194 83
imp 6195 83
imp 6179 6196
imp 6197 83
imp 6198 83
imp 458 6199
imp 6200 83
imp 6201 83
all 6202
imp 6203 83
imp 6204 83
all 6205
imp 6206 83
= 149 6171
imp 6208 83
all 6209
imp 6210 83
imp 6211 930
all 6212
all 6213
s 5664
* 6215 5
s 6216
= 302 6217
imp 6218 83
all 6219
imp 6220 83
* 1 6217
+ 6222 116
= 17 6223
imp 6224 83
all 6225
imp 6226 83
imp 6227 83
imp 6221 6228
imp 6229 83
imp 6230 83
imp 6214 6231
imp 6232 83
imp 6233 83
imp 458 6234
imp 6235 83
imp 6236 83
all 6237
imp 6238 83
imp 6239 83
all 6240
imp 6241 83
imp 6242 1239
imp 6243 83
imp 6244 83
imp 6207 6245
imp 6246 83
imp 6247 83
imp 6170 6248
imp 6249 83
imp 6250 83
all 6251
imp 6252 83
imp 6253 83
all 6254
imp 6255 83
imp 6256 83
all 6257
imp 6258 83
imp 6259 83
all 6260
imp 6261 83
imp 6168 6262
imp 6263 83
imp 6163 6264
imp 6265 83
* 5 5085
s 6267
+ 6268 1
= 6269 530
imp 6270 83
all 6271
imp 6272 83
+ 535 6267
= 116 6274
imp 6275 83
all 6276
imp 6277 83
imp 6278 83
imp 6273 6279
imp 6280 83
imp 492 6281
imp 4804 6282
all 6283
all 6284
= 1290 4810
imp 6286 83
all 6287
imp 6288 83
+ 4815 516
= 17 6290
imp 6291 83
all 6292
imp 6293 83
imp 6294 83
imp 6289 6295
imp 6296 83
imp 6297 83
imp 6285 6298
imp 6299 83
imp 6300 83
imp 458 6301
imp 6302 83
imp 6303 83
all 6304
imp 6305 83
imp 6306 83
all 6307
imp 6308 83
imp 6309 1509
imp 6266 6310
imp 6158 6311
imp 6143 6312
all 6313
all 6314
all 6315
all 6316
all 6317
all 6318
all 6319
all 6320
= 196 3651
imp 6322 83
all 6323
imp 6324 83
= 1129 3652
imp 6326 83
all 6327
imp 6328 83
+ 4773 1
= 6330 1137
imp 6331 83
all 6332
imp 6333 83
imp 6334 83
imp 6329 6335
imp 6336 83
= 6330 3651
imp 6338 83
all 6339
imp 6340 83
imp 6341 1149
+ 3651 1
= 6343 3652
imp 6344 83
all 6345
imp 6346 83
+ 5084 101
= 6348 5085
v n30
* 442 6350
= 149 6351
imp 6352 83
all 6353
imp 6354 83
imp 6355 930
all 6356
all 6357
s 5939
* 6359 5
s 6360
= 856 6361
imp 6362 83
all 6363
imp 6364 83
* 1 6361
+ 6366 303
= 17 6367
imp 6368 83
all 6369
imp 6370 83
imp 6371 83
imp 6365 6372
imp 6373 83
imp 6374 83
imp 6358 6375
imp 6376 83
imp 6377 83
imp 458 6378
imp 6379 83
imp 6380 83
all 6381
imp 6382 83
imp 6383 83
all 6384
imp 6385 83
= 149 6350
imp 6387 83
all 6388
imp 6389 83
imp 6390 930
all 6391
all 6392
s 5938
* 6394 5
s 6395
= 302 6396
imp 6397 83
all 6398
imp 6399 83
* 1 6396
+ 6401 116
= 17 6402
imp 6403 83
all 6404
imp 6405 83
imp 6406 83
imp 6400 6407
imp 6408 83
imp 6409 83
imp 6393 6410
imp 6411 83
imp 6412 83
imp 458 6413
imp 6414 83
imp 6415 83
all 6416
imp 6417 83
imp 6418 83
all 6419
imp 6420 83
imp 6421 1239
imp 6422 83
imp 6423 83
imp 6386 6424
imp 6425 83
imp 6426 83
imp 6349 6427
imp 6428 83
imp 6429 83
all 6430
imp 6431 83
imp 6432 83
all 6433
imp 6434 83
imp 6435 83
all 6436
imp 6437 83
imp 6438 83
all 6439
imp 6440 83
imp 6347 6441
imp 6442 83
imp 6342 6443
imp 6444 83
* 5 5387
s 6446
+ 6447 1
= 6448 530
imp 6449 83
all 6450
imp 6451 83
+ 535 6446
= 116 6453
imp 6454 83
all 6455
imp 6456 83
imp 6457 83
imp 6452 6458
imp 6459 83
imp 492 6460
imp 1267 6461
all 6462
all 6463
imp 6464 1307
imp 6465 83
imp 6466 83
imp 458 6467
imp 6468 83
imp 6469 83
all 6470
imp 6471 83
imp 6472 83
all 6473
imp 6474 83
imp 6475 1509
imp 6445 6476
imp 6337 6477
imp 6325 6478
all 6479
all 6480
all 6481
all 6482
all 6483
all 6484
all 6485
all 6486
all 6487
spec 1523 1123 2918
spec 6488 524 6489
spec 6321 516 6490
spec 6139 519 6491
spec 5906 696 6492
spec 5632 116 6493
spec 5354 101 6494
spec 5052 303 6495
spec 4733 5 6496
spec 4525 1 6497
spec 4295 17 6498
= 837 5
imp 6500 83
all 6501
imp 6502 83
imp 6503 200
imp 876 6504
imp 97 200
imp 276 6506
all 6507
spec 114 51 2918
spec 6508 836 6509
spec 6505 1123 6510
+ 51 442
= 6512 836
spec 874 442 2918
= 6512 1
+ 51 51
+ 51 6516
= 1 836
= 836 1
+ 6516 51
+ 6516 1
+ 51 196
= 6521 6522
+ 51 5
+ 6524 1
+ 51 8
= 6525 6526
all 6527
spec 23 51 2918
spec 6528 51 6529
spec 6523 51 6530
s 6516
= 1 6520
= 6520 1
+ 6516 0
s 6535
= 6536 173
add0 6516
law 6538
refl 6536
law 6540
subst 6537 6535 6516 6539 6541
addS 6516 0
law 6543
subst 6534 6536 6532 6542 6544
refl 6520
law 6546
subst 6533 6520 6532 6545 6547
= 836 173
= 1 6516
= 6516 1
+ 51 0
s 6552
= 6553 173
add0 51
law 6555
refl 6553
law 6557
subst 6554 6552 51 6556 6558
addS 51 0
law 6560
subst 6551 6553 442 6559 6561
refl 6516
law 6563
subst 6550 6516 442 6562 6564
refl 836
law 6566
subst 6549 442 6516 6565 6567
subst 6519 6532 6520 6548 6568
subst 6519 6520 6517 6531 6569
subst 6518 836 6517 6570 6567
= 6512 196
refl 6512
law 6573
subst 6572 442 6516 6565 6574
subst 6515 6517 836 6571 6575
mp 6513 6514 6576
intro 6577
mp 876 6511 6578
mp 3385 6579 2918
mp 4137 6499 6580
mp 4133 6581 2918
mp 3354 6582 2918
mp 4119 6583 2918
mp 1543 6584 2918
mp 4076 6585 2918
mp 4059 6586 2918
mp 458 6587 2918
mp 3113 6588 2918
mp 3121 6589 2918
mp 3951 3982 6590
= 102 696
imp 6592 83
all 6593
imp 6594 83
= 2190 519
imp 6596 83
all 6597
imp 6598 83
= 2443 516
imp 6600 83
all 6601
imp 6602 83
= 117 5
imp 6604 83
all 6605
imp 6606 83
= 3957 4281
imp 6608 83
all 6609
imp 6610 83
imp 6607 6611
imp 6603 6612
= 2660 524
imp 6614 83
all 6615
imp 6616 83
* 524 17
+ 6618 1
= 6619 4510
imp 6620 83
all 6621
imp 6622 83
imp 97 6623
imp 6617 6624
all 6625
= 1151 101
imp 6627 83
all 6628
imp 6629 83
* 1123 17
+ 6631 1
= 6632 137
imp 6633 83
all 6634
imp 6635 83
imp 97 6636
imp 6630 6637
all 6638
all 6639
spec 146 696 2918
spec 6640 696 6641
spec 6626 17 6642
spec 6613 473 6643
spec 86 696 2918
mp 6599 6644 6645
imp 1267 1604
all 6647
all 6648
imp 6649 1307
imp 6650 83
imp 6651 83
imp 458 6652
imp 6653 83
imp 6654 83
all 6655
imp 6656 83
imp 6657 83
all 6658
imp 6659 83
= 443 524
imp 6661 83
all 6662
imp 6663 83
= 443 1123
imp 6665 83
all 6666
imp 6667 83
= 302 4259
imp 6669 83
all 6670
imp 6671 83
+ 4264 116
= 101 6673
imp 6674 83
all 6675
imp 6676 83
imp 6677 83
imp 6672 6678
imp 6679 83
imp 1985 1604
all 6681
all 6682
= 324 1991
imp 6684 83
all 6685
imp 6686 83
+ 1996 101
= 17 6688
imp 6689 83
all 6690
imp 6691 83
imp 6692 83
imp 6687 6693
imp 6694 83
imp 6695 83
imp 6683 6696
imp 6697 83
imp 6698 83
imp 458 6699
imp 6700 83
imp 6701 83
all 6702
imp 6703 83
imp 6704 83
all 6705
imp 6706 83
imp 6707 6607
imp 4280 6708
imp 6680 6709
imp 1443 6710
imp 6668 6711
= 443 909
imp 6713 83
all 6714
imp 6715 83
* 51 101
s 6717
= 443 6718
imp 6719 83
all 6720
imp 6721 83
* 1 6718
+ 6723 51
= 116 6724
imp 6725 83
all 6726
imp 6727 83
imp 6728 83
imp 6722 6729
imp 6730 83
* 1291 101
s 6732
= 149 6733
imp 6734 83
all 6735
imp 6736 83
* 1 6733
+ 6738 17
= 116 6739
imp 6740 83
all 6741
imp 6742 83
imp 6743 83
imp 6737 6744
imp 6745 83
* 208 473
s 6747
= 149 6748
imp 6749 83
all 6750
imp 6751 83
* 1 6748
+ 6753 17
= 696 6754
imp 6755 83
all 6756
imp 6757 83
imp 6758 83
imp 6752 6759
imp 6760 83
* 716 473
s 6762
= 7 6763
imp 6764 83
all 6765
imp 6766 83
* 1 6763
+ 6768 5
= 696 6769
imp 6770 83
all 6771
imp 6772 83
imp 6773 83
imp 6767 6774
imp 6775 83
imp 6776 807
imp 6761 6777
imp 4489 6778
all 6779
all 6780
all 6781
imp 2237 1604
all 6783
all 6784
= 324 2243
imp 6786 83
all 6787
imp 6788 83
+ 2248 101
= 17 6790
imp 6791 83
all 6792
imp 6793 83
imp 6794 83
imp 6789 6795
imp 6796 83
imp 6797 83
imp 6785 6798
imp 6799 83
imp 6800 83
imp 458 6801
imp 6802 83
imp 6803 83
all 6804
imp 6805 83
imp 6806 83
all 6807
imp 6808 83
imp 6809 97
imp 6782 6810
imp 6746 6811
imp 6731 6812
imp 6716 6813
all 6814
= 473 1536
imp 6816 83
all 6817
imp 6818 83
imp 6819 83
imp 1534 6820
imp 6821 83
= 473 708
imp 6823 83
all 6824
imp 6825 83
imp 6826 83
imp 706 6827
imp 6828 83
= 516 1555
imp 6830 83
all 6831
imp 6832 83
imp 6833 83
imp 1553 6834
imp 6835 83
= 516 1570
imp 6837 83
all 6838
imp 6839 83
imp 6840 83
imp 1568 6841
imp 6842 83
imp 6843 807
imp 6836 6844
imp 1547 6845
all 6846
all 6847
all 6848
imp 6849 1635
imp 6829 6850
imp 6822 6851
imp 1528 6852
all 6853
all 6854
all 6855
spec 1643 5 2918
spec 6856 1 6857
spec 1641 516 6858
spec 6815 17 6859
spec 6712 473 6860
* 836 442
+ 6862 1
= 6863 910
imp 6864 83
all 6865
imp 6866 83
imp 6664 6867
imp 6867 6664
imp 6869 83
imp 6868 6870
= 8 1123
imp 6872 83
all 6873
imp 6874 83
* 836 5
+ 6876 1
= 6877 1953
imp 6878 83
all 6879
imp 6880 83
imp 6875 6881
imp 6881 6875
imp 6883 83
imp 6882 6884
imp 6885 83
imp 3416 6886
imp 876 6887
imp 871 270
* 836 17
+ 6890 1
= 6891 1158
imp 6892 83
imp 880 6893
imp 6894 83
imp 6895 83
all 6896
imp 6897 83
imp 876 6898
imp 6899 83
imp 6889 6900
imp 6901 83
= 6877 1158
imp 6903 83
all 6904
imp 6905 83
imp 184 6906
imp 6906 184
imp 6908 83
imp 6907 6909
imp 6910 83
imp 6902 6911
imp 876 6912
all 6913
= 364 1269
imp 6915 83
imp 362 6916
imp 6917 83
imp 6918 83
all 6919
imp 6920 83
imp 251 6921
imp 6922 83
imp 358 6923
imp 6924 83
= 426 1269
imp 6926 83
all 6927
imp 6928 83
imp 184 6929
imp 6929 184
imp 6931 83
imp 6930 6932
imp 6933 83
imp 6925 6934
imp 251 6935
all 6936
all 6937
spec 440 1130 2918
spec 6938 836 6939
spec 6914 516 6940
spec 6888 442 6941
spec 206 442 2918
mp 876 6942 6943
mp 3368 6944 2918
mp 6869 2918 2918
intro 6946
intro 6947
mp 6871 6945 6948
intro 6949
dne 6950
* 442 836
+ 6952 1
= 6953 910
imp 6954 83
all 6955
imp 6956 83
= 6863 6952
imp 6958 83
all 6959
imp 6960 83
= 6953 5
imp 6962 83
all 6963
imp 6964 83
= 6863 5
imp 6966 83
all 6967
imp 6968 83
imp 6965 6969
imp 6961 6970
= 6863 17
imp 6972 83
all 6973
imp 6974 83
imp 97 6969
imp 6975 6976
all 6977
spec 114 6862 2918
spec 6978 6952 6979
spec 6971 1130 6980
= 6862 6952
= 6862 1
imp 6983 6969
spec 99 6862 2918
spec 6984 6952 6985
+ 51 6517
+ 51 6987
+ 51 6988
= 1 6952
= 6952 1
* 6516 6517
= 6992 1
+ 6517 6517
= 6994 1
+ 6516 6517
+ 51 6996
= 6997 196
spec 6523 6517 6530
refl 6997
law 7000
subst 6998 6996 6988 6999 7001
+ 6517 1
+ 51 6521
= 7003 7004
spec 6528 6516 6529
spec 7005 6517 7006
subst 6995 6997 6989 7002 7007
* 51 6517
+ 7009 7009
= 7010 1
+ 6517 7009
= 7012 7003
= 7009 1
* 51 51
* 51 6516
+ 7015 7016
= 7017 1
+ 51 7016
= 7019 196
= 7016 1
+ 7015 7015
= 7022 1
+ 51 7015
= 7024 196
spec 56 51 2918
refl 7024
law 7027
subst 7025 7015 51 7026 7028
+ 1 7015
= 7022 7030
refl 7022
law 7032
subst 7031 7015 51 7026 7033
subst 7023 7024 6516 7029 7034
* 51 196
+ 7015 55
= 7036 7037
* 51 8
+ 444 55
= 7039 7040
all 7041
spec 74 51 2918
spec 7042 51 7043
spec 7038 51 7044
subst 7021 7022 6516 7035 7045
refl 7019
law 7047
subst 7020 7016 6516 7046 7048
+ 1 7016
= 7017 7050
refl 7017
law 7052
subst 7051 7015 51 7026 7053
subst 7018 7019 6517 7049 7054
spec 7038 6516 7044
subst 7014 7017 6517 7055 7056
refl 7012
law 7058
subst 7013 7009 6517 7057 7059
+ 1 7009
= 7010 7061
refl 7010
law 7063
subst 7062 7009 6517 7057 7064
subst 7011 7012 6994 7060 7065
* 6516 1
+ 55 55
= 7067 7068
* 6524 1
+ 55 59
= 7070 7071
all 7072
spec 80 51 2918
spec 7073 51 7074
spec 7069 6517 7075
subst 6993 7010 6994 7066 7076
subst 6993 6994 6989 7008 7077
* 6516 836
= 7079 7067
refl 7079
law 7081
subst 7080 836 6517 6570 7082
* 1 836
= 6952 7084
refl 6952
law 7086
subst 7085 442 6516 6565 7087
subst 6991 7079 6992 7083 7088
subst 6991 6992 6989 7078 7089
subst 6990 6952 6989 7090 7087
* 6517 6516
= 7092 1
+ 6516 6987
spec 6523 6987 6530
* 6516 6516
+ 7016 7096
= 7097 1
+ 6516 7096
= 7099 6521
= 7096 1
+ 6516 6516
spec 6523 6516 6530
+ 7016 7016
= 7104 1
+ 6516 7016
= 7106 6521
refl 7106
law 7108
subst 7107 7016 6516 7046 7109
= 7104 7050
refl 7104
law 7112
subst 7111 7016 6516 7046 7113
subst 7105 7106 7102 7110 7114
spec 7069 6516 7075
subst 7101 7104 7102 7115 7116
subst 7101 7102 6987 7103 7117
refl 7099
law 7119
subst 7100 7096 6987 7118 7120
+ 1 7096
= 7097 7122
refl 7097
law 7124
subst 7123 7016 6516 7046 7125
subst 7098 7099 7094 7121 7126
* 6517 1
+ 55 7067
= 7128 7129
spec 7073 6516 7074
spec 7130 6516 7131
subst 7093 7097 7094 7127 7132
subst 7093 7094 6989 7095 7133
* 6517 442
= 7135 7128
refl 7135
law 7137
subst 7136 442 6516 6565 7138
* 1 442
= 6862 7140
refl 6862
law 7142
subst 7141 836 6517 6570 7143
subst 6983 7135 7092 7139 7144
subst 6983 7092 6989 7134 7145
subst 6983 6989 6952 7091 7146
mp 6982 6986 7147
mp 6961 6981 7148
+ 910 1
= 7150 910
imp 7151 83
all 7152
imp 7153 83
= 6953 1953
imp 7155 83
all 7156
imp 7157 83
+ 1953 1
= 7159 5
imp 7160 83
all 7161
imp 7162 83
imp 7163 6965
imp 7158 7164
= 6953 17
imp 7166 83
all 7167
imp 7168 83
imp 97 6965
imp 7169 7170
all 7171
spec 114 6952 2918
spec 7172 1130 7173
spec 7165 1130 7174
= 443 442
imp 7176 83
all 7177
imp 7178 83
* 442 5
= 6953 7180
imp 7181 83
all 7182
imp 7183 83
imp 6503 7184
imp 7179 7185
* 442 17
+ 7187 1
= 7188 7180
imp 7189 83
all 7190
imp 7191 83
imp 97 7192
imp 7179 7193
all 7194
= 7188 137
imp 7196 83
all 7197
imp 7198 83
imp 97 7199
imp 1528 7200
all 7201
all 7202
spec 146 442 2918
spec 7203 442 7204
spec 7195 836 7205
spec 7186 1123 7206
spec 86 442 2918
mp 7179 7207 7208
mp 3385 7209 2918
mp 6957 7175 7210
= 1130 1130
= 910 1
imp 7213 7163
spec 99 1130 2918
spec 7214 1130 7215
refl 1130
law 7217
mp 7212 7216 7218
mp 7154 7211 7219
mp 6957 7149 7220
mp 6867 6951 7221
mp 6664 6861 7222
mp 458 7223 2918
mp 3113 7224 2918
mp 3121 7225 2918
mp 6660 7226 2918
mp 6595 6646 7227
mp 3947 6591 7228
subst 3168 303 519 3941 7229
intro 7230
mp 3121 2918 2918
intro 7232
intro 7233
mp 3123 2918 7234
intro 7235
dne 7236
mp 3121 7231 7237
intro 7238
mp 3113 2918 2918
intro 7240
intro 7241
mp 3123 2918 7242
intro 7243
dne 7244
mp 3113 7239 7245
intro 7246
mp 3124 2918 2918
intro 7248
intro 7249
mp 3126 2918 7250
intro 7251
dne 7252
mp 3124 7247 7253
intro 7254
mp 458 2918 2918
intro 7256
intro 7257
mp 3126 2918 7258
intro 7259
dne 7260
mp 458 7255 7261
intro 7262
mp 3127 7263 2918
mp 3163 2918 7264
intro 7265
gen 7266
mp 3129 2918 7267
intro 7268
dne 7269
mp 3158 2918 7270
intro 7271
gen 7272
mp 3132 2918 7273
intro 7274
dne 7275
mp 3153 2918 7276
intro 7277
gen 7278
mp 3135 3148 7279
intro 7280
dne 7281
intro 7282
mp 3012 2918 2918
intro 7284
intro 7285
mp 3014 2918 7286
intro 7287
dne 7288
mp 3012 7283 7289
intro 7290
mp 2969 2918 2918
intro 7292
intro 7293
mp 3014 2918 7294
intro 7295
dne 7296
mp 2969 7291 7297
intro 7298
mp 3015 2918 2918
intro 7300
intro 7301
mp 3017 2918 7302
intro 7303
dne 7304
mp 3015 7299 7305
intro 7306
mp 3017 2918 7258
intro 7308
dne 7309
mp 458 7307 7310
intro 7311
mp 3018 7312 2918
mp 3101 2918 7313
intro 7314
gen 7315
mp 3020 2918 7316
intro 7317
dne 7318
mp 3096 2918 7319
intro 7320
gen 7321
mp 3023 2918 7322
intro 7323
dne 7324
mp 3092 2918 7325
intro 7326
gen 7327
mp 3026 3088 7328
intro 7329
dne 7330
intro 7331
intro 7332
intro 7333
intro 7334
intro 7335
intro 7336
intro 7337
intro 7338
intro 7339
intro 7340
intro 7341
gen 7342
gen 7343
gen 7344
gen 7345
gen 7346
gen 7347
mp 1884 2953 7348
intro 7349
all 366
imp 7351 83
= 426 363
imp 7353 83
all 7354
imp 7355 83
= 136 329
imp 7357 83
all 7358
imp 7359 83
+ 329 1
= 7361 5
imp 7362 83
all 7363
imp 7364 83
= 136 5
imp 7366 83
all 7367
imp 7368 83
imp 7365 7369
imp 7360 7370
* 303 101
+ 7372 1
= 7373 17
imp 7374 83
all 7375
imp 7376 83
= 7373 5
imp 7378 83
all 7379
imp 7380 83
imp 97 7381
imp 7377 7382
all 7383
spec 114 70 2918
spec 7384 69 7385
spec 7371 101 7386
= 102 101
imp 7388 83
all 7389
imp 7390 83
= 117 116
imp 7392 83
all 7393
imp 7394 83
= 136 339
imp 7396 83
all 7397
imp 7398 83
imp 97 7399
imp 7395 7400
= 510 303
imp 7402 83
all 7403
imp 7404 83
* 303 17
+ 7406 1
* 303 5
= 7407 7408
imp 7409 83
all 7410
imp 7411 83
imp 97 7412
imp 7405 7413
all 7414
= 1700 101
imp 7416 83
all 7417
imp 7418 83
* 473 17
+ 7420 1
= 7421 137
imp 7422 83
all 7423
imp 7424 83
imp 97 7425
imp 7419 7426
all 7427
all 7428
spec 146 17 2918
spec 7429 17 7430
spec 7415 1 7431
spec 7401 5 7432
spec 86 17 2918
mp 7391 7433 7434
mp 184 7435 2918
mp 7356 7387 7436
imp 1680 171
= 196 116
imp 7439 83
all 7440
imp 7441 83
imp 344 83
all 7443
imp 7444 83
imp 7442 7445
imp 7446 83
imp 7438 7447
imp 7448 83
all 342
imp 7450 83
imp 7449 7451
= 231 473
imp 7453 83
imp 230 7454
imp 7455 83
imp 7456 83
all 7457
imp 7458 83
imp 276 7459
imp 7460 83
imp 389 7461
imp 7462 83
all 7454
imp 7464 83
imp 7463 7465
all 7466
spec 398 101 2918
spec 7467 17 7468
spec 7452 5 7469
mp 375 7470 2918
mp 7352 7437 7471
intro 7472
mp 431 2918 7473
= 302 116
imp 7475 83
all 7476
imp 7477 83
spec 161 101 2918
= 302 137
imp 7480 83
all 7481
imp 7482 83
= 856 135
imp 7484 83
all 7485
imp 7486 83
imp 7369 860
imp 7487 7488
= 4060 17
imp 7490 83
all 7491
imp 7492 83
= 4060 5
imp 7494 83
all 7495
imp 7496 83
imp 97 7497
imp 7493 7498
all 7499
spec 114 208 2918
spec 7500 70 7501
spec 7489 101 7502
* 101 148
+ 7504 1
= 7505 137
imp 7506 83
all 7507
imp 7508 83
= 302 7504
imp 7510 83
all 7511
imp 7512 83
* 116 208
= 856 7514
imp 7515 83
all 7516
imp 7517 83
+ 7514 1
= 7519 5
imp 7520 83
all 7521
imp 7522 83
imp 7523 860
imp 7518 7524
spec 7500 416 7501
spec 7525 70 7526
* 116 6
= 856 7528
imp 7529 83
all 7530
imp 7531 83
imp 7449 7532
imp 7442 7533
= 4060 416
imp 7535 83
all 7536
imp 7537 83
imp 7463 7538
imp 276 7539
all 7540
spec 424 101 2918
spec 7541 17 7542
spec 7534 5 7543
mp 251 7544 2918
mp 375 7545 2918
mp 7513 7527 7546
= 324 5
imp 7548 83
all 7549
imp 7550 83
= 7519 339
imp 7552 83
all 7553
imp 7554 83
imp 7551 7555
imp 7395 7556
spec 7415 6 7431
spec 7557 1 7558
mp 7391 7559 7434
imp 184 83
spec 299 1 2918
spec 298 5 7562
mp 7561 7563 2918
mp 166 7560 7564
mp 7509 7547 7565
mp 7483 7503 7566
mp 430 7567 2918
mp 7478 7479 7568
intro 7569
dne 7570
intro 7571
mp 432 7474 7572
intro 7573
intro 7574
intro 7575
gen 7576
gen 7577
gen 7578
gen 7579
mp 441 7350 7580
intro 7581
mp 390 2918 2918
intro 7583
intro 7584
mp 392 2918 7585
intro 7586
dne 7587
mp 276 7588 2918
+ 5 363
s 7590
+ 7591 1
= 7592 7504
imp 7593 83
all 7594
imp 7595 83
= 302 7591
imp 7597 83
all 7598
imp 7599 83
+ 17 329
s 7601
= 856 7602
imp 7603 83
all 7604
imp 7605 83
+ 7602 1
= 7607 5
imp 7608 83
all 7609
imp 7610 83
imp 7611 860
imp 7606 7612
+ 1 69
s 7614
spec 7500 7615 7501
spec 7613 416 7616
= 208 7615
= 301 1
imp 7619 860
spec 99 208 2918
spec 7620 7615 7621
= 301 173
= 116 1
+ 363 5
= 7625 1
* 5 17
+ 1 7627
= 1 7590
= 7590 8
* 1 101
= 252 7631
spec 66 17 2918
spec 7632 5 7633
refl 7614
law 7635
subst 7630 69 7627 7634 7636
subst 7629 7614 7628 7637 7636
+ 7627 1
* 17 101
+ 7640 1
+ 1 7640
= 7641 7642
spec 15 7627 2918
spec 7643 1 7644
= 7625 13
refl 231
law 7647
subst 7646 69 7627 7634 7648
subst 7626 7639 7628 7645 7649
subst 7626 7628 7614 7638 7650
= 1 7625
subst 7652 231 101 2918 7648
subst 7624 231 7614 7651 7653
refl 208
law 7655
subst 7623 101 7614 7654 7656
mp 7618 7622 7657
mp 7600 7617 7658
+ 101 363
+ 7660 1
= 7661 7504
imp 7662 83
all 7663
imp 7664 83
= 7592 7660
imp 7666 83
all 7667
imp 7668 83
+ 116 329
= 7607 7670
imp 7671 83
all 7672
imp 7673 83
+ 7670 1
= 7675 5
imp 7676 83
all 7677
imp 7678 83
imp 7679 7611
imp 7674 7680
+ 101 3097
s 7682
+ 7683 1
= 7684 17
imp 7685 83
all 7686
imp 7687 83
= 7684 5
imp 7689 83
all 7690
imp 7691 83
imp 97 7692
imp 7688 7693
all 7694
+ 17 69
spec 114 7615 2918
spec 7695 7696 7697
spec 7681 416 7698
= 364 363
imp 7700 83
all 7701
imp 7702 83
= 149 116
imp 7704 83
all 7705
imp 7706 83
+ 116 5
= 7607 7708
imp 7709 83
all 7710
imp 7711 83
imp 7365 7712
imp 7707 7713
+ 101 17
s 7715
+ 7716 1
+ 303 5
= 7717 7718
imp 7719 83
all 7720
imp 7721 83
imp 97 7722
imp 328 7723
all 7724
spec 414 1 2918
spec 413 17 7726
spec 7725 69 7727
spec 7714 69 7728
mp 230 7729 2918
spec 86 69 2918
mp 7703 7730 7731
mp 7669 7699 7732
= 7696 416
= 7660 1
imp 7735 7679
spec 99 7696 2918
spec 7736 416 7737
+ 7627 17
= 1 7504
= 7504 1
* 17 6524
+ 51 17
* 101 7743
= 7744 1
+ 17 7627
+ 1 101
= 102 7747
spec 15 17 2918
spec 7748 7627 7749
* 17 51
+ 7751 69
* 101 51
+ 7753 363
= 7754 1
= 7660 102
refl 7696
law 7757
subst 7756 69 7627 7634 7758
+ 1 363
= 7754 7760
spec 53 17 2918
refl 7752
law 7763
subst 7761 7751 17 7762 7764
subst 7755 7696 7746 7759 7765
* 101 196
+ 7753 252
= 7767 7768
* 116 8
* 116 1
+ 339 7771
= 7770 7772
all 7773
spec 74 17 2918
spec 7774 51 7775
spec 7769 5 7776
subst 7745 7752 7746 7766 7777
subst 7745 7746 7739 7750 7778
= 7504 252
= 148 1
+ 5 51
= 25 42
spec 15 5 2918
spec 7783 51 7784
+ 17 51
= 1 7786
= 7786 1
+ 5 0
s 7789
+ 17 0
s 7791
= 7792 173
add0 5
law 7794
refl 7790
law 7796
subst 7793 7789 5 7795 7797
addS 5 0
law 7799
subst 7788 7790 6 7798 7800
refl 7782
law 7802
subst 7787 7782 6 7801 7803
subst 7781 7782 6524 7785 7804
refl 416
law 7806
subst 7780 6 6524 7805 7807
subst 7741 7742 7739 7779 7808
subst 7740 416 7739 7809 7807
subst 7735 7746 7739 7750 7759
subst 7735 7739 416 7810 7811
mp 7734 7738 7812
mp 7665 7733 7813
mp 7596 7659 7814
intro 7815
mp 232 2918 2918
intro 7817
intro 7818
mp 234 2918 7819
intro 7820
dne 7821
mp 232 7816 7822
intro 7823
mp 230 2918 2918
intro 7825
intro 7826
mp 234 2918 7827
intro 7828
dne 7829
mp 230 7824 7830
intro 7831
mp 235 7832 2918
mp 7513 2918 7833
intro 7834
gen 7835
mp 237 7589 7836
intro 7837
dne 7838
intro 7839
intro 7840
gen 7841
gen 7842
gen 7843
mp 425 7582 7844
intro 7845
+ 301 17
+ 7847 1
= 7848 124
imp 7849 83
all 7850
imp 7851 83
= 405 7847
imp 7853 83
all 7854
imp 7855 83
+ 303 101
s 7857
+ 7858 1
+ 304 101
= 7859 7860
imp 7861 83
all 7862
imp 7863 83
+ 7860 1
= 7865 5
imp 7866 83
all 7867
imp 7868 83
= 7859 5
imp 7870 83
all 7871
imp 7872 83
imp 7869 7873
imp 7864 7874
+ 473 116
s 7876
+ 7877 1
= 7878 17
imp 7879 83
all 7880
imp 7881 83
= 7878 5
imp 7883 83
all 7884
imp 7885 83
imp 97 7886
imp 7882 7887
all 7888
+ 208 5
s 124
spec 114 7891 2918
spec 7889 7890 7892
spec 7875 25 7893
= 7891 7890
= 404 1
imp 7896 7873
spec 99 7891 2918
spec 7897 7890 7898
= 1 7847
s 117
= 302 7901
spec 11 101 2918
spec 7902 5 7903
refl 7890
law 7905
subst 7900 7890 7891 7904 7906
mp 7895 7899 7907
mp 7856 7894 7908
= 856 116
imp 7910 83
all 7911
imp 7912 83
= 7865 7708
imp 7914 83
all 7915
imp 7916 83
imp 110 7917
imp 7913 7918
= 4060 303
imp 7920 83
all 7921
imp 7922 83
+ 548 17
+ 7924 1
= 7925 7718
imp 7926 83
all 7927
imp 7928 83
imp 97 7929
imp 7923 7930
all 7931
= 1649 101
imp 7933 83
all 7934
imp 7935 83
+ 1058 17
+ 7937 1
= 7938 124
imp 7939 83
all 7940
imp 7941 83
imp 97 7942
imp 7936 7943
all 7944
all 7945
spec 133 208 2918
spec 7946 17 7947
spec 7932 5 7948
spec 7919 1 7949
mp 403 7950 2918
mp 97 7951 2918
mp 7852 7909 7952
intro 7953
intro 7954
gen 7955
gen 7956
gen 7957
gen 7958
mp 415 7846 7959
intro 7960
imp 264 83
all 7962
imp 270 503
= 281 303
imp 7965 83
all 7966
imp 7967 83
imp 7968 83
imp 280 7969
imp 7970 83
imp 276 7971
imp 7972 83
imp 7964 7973
imp 7974 83
imp 7975 83
all 7976
imp 7977 83
spec 296 17 2918
spec 7978 5 7979
spec 366 1 2918
imp 1680 245
= 7361 303
imp 7983 83
imp 338 7984
imp 7985 83
imp 7986 83
all 7987
imp 7988 83
imp 7442 7989
imp 7990 83
imp 7982 7991
imp 7992 83
imp 1680 503
+ 7771 5
= 7995 303
imp 7996 83
all 7997
imp 7998 83
imp 7999 83
imp 362 8000
imp 8001 83
imp 7442 8002
imp 8003 83
imp 7994 8004
imp 8005 83
imp 8006 365
imp 7993 8007
imp 1919 270
= 196 303
imp 8010 83
all 8011
imp 8012 83
= 7 473
imp 8014 83
all 8015
imp 8016 83
= 7407 473
imp 8018 83
imp 8017 8019
imp 8020 83
imp 8021 83
all 8022
imp 8023 83
imp 8013 8024
imp 8025 83
imp 8009 8026
imp 8027 83
= 1 303
imp 1919 8029
+ 588 5
= 8031 473
imp 8032 83
all 8033
imp 8034 83
imp 8035 83
imp 338 8036
imp 8037 83
imp 8013 8038
imp 8039 83
imp 8030 8040
imp 8041 83
imp 8042 341
imp 8028 8043
all 8044
= 364 696
imp 8046 83
imp 362 8047
imp 8048 83
imp 8049 83
all 8050
imp 8051 83
imp 251 8052
imp 8053 83
imp 358 8054
imp 8055 83
= 1 473
imp 245 8057
= 253 696
imp 8059 83
all 8060
imp 8061 83
imp 8062 83
imp 230 8063
imp 8064 83
imp 251 8065
imp 8066 83
imp 8058 8067
imp 8068 83
imp 8069 7453
imp 8056 8070
all 8071
all 8072
spec 387 101 2918
spec 8073 17 8074
spec 8045 5 8075
spec 8008 1 8076
mp 375 8077 2918
mp 264 8078 2918
mp 232 7981 8079
intro 8080
mp 7352 2918 8081
intro 8082
gen 8083
mp 7963 7980 8084
intro 8085
dne 8086
intro 8087
gen 8088
gen 8089
gen 8090
mp 399 7961 8091
intro 8092
imp 245 83
imp 8006 368
imp 7993 8095
imp 7442 8096
imp 8042 344
imp 8028 8098
imp 8013 8099
all 8100
imp 8069 7456
imp 8056 8102
imp 251 8103
all 8104
all 8105
spec 381 101 2918
spec 8106 17 8107
spec 8101 5 8108
spec 8097 1 8109
= 0 17
imp 8111 83
= 2 101
imp 8113 83
all 8114
imp 8115 83
= 0 1
imp 8117 83
imp 8118 200
imp 91 8119
spec 190 0 2918
spec 8120 17 8121
spec 91 17 2918
mp 8116 8122 8123
refl 0
law 8125
subst 171 0 17 2918 8126
mp 245 2918 8127
intro 8128
mp 8112 8124 8129
mp 251 8110 8130
mp 375 8131 2918
mp 264 8132 2918
mp 234 8133 7819
intro 8134
dne 8135
mp 232 2918 8136
intro 8137
mp 247 2918 2918
intro 8139
intro 8140
mp 263 2918 8141
intro 8142
dne 8143
mp 245 8144 2918
spec 3 1 2918
= 363 1
* 0 5
spec 49 5 2918
* 1 17
= 363 8150
refl 69
law 8152
subst 8151 17 0 2918 8153
subst 8147 8148 0 8149 8154
subst 7646 69 0 8155 7648
subst 7626 2 1 8146 8156
subst 7626 1 101 8145 8157
mp 232 2918 8158
intro 8159
mp 8094 8138 8160
intro 8161
dne 8162
intro 8163
intro 8164
gen 8165
gen 8166
gen 8167
gen 8168
mp 388 8093 8169
intro 8170
mp 372 2918 2918
intro 8172
intro 8173
mp 374 2918 8174
intro 8175
dne 8176
mp 251 8177 2918
= 7625 116
imp 8179 83
imp 7707 8180
imp 8181 83
+ 7771 17
= 8183 303
imp 8184 83
all 8185
imp 8186 83
imp 8187 83
imp 7707 8188
imp 8189 83
imp 328 8185
imp 8191 83
+ 3097 1
= 8193 473
imp 8194 83
imp 8017 8195
imp 8196 83
= 101 1
= 5 17
imp 8199 83
imp 8198 8200
= 149 303
imp 8202 83
all 8203
imp 8204 83
+ 329 5
= 8206 303
imp 8207 83
imp 8205 8208
imp 8209 83
+ 3097 17
= 8211 473
imp 8212 83
imp 1547 8213
imp 8214 83
+ 7408 1
= 8216 473
imp 8217 83
imp 8017 8218
imp 8219 83
= 116 5
imp 8221 347
imp 8222 83
imp 8220 8223
imp 8215 8224
= 302 696
imp 8226 83
all 8227
imp 8228 83
+ 3149 101
= 8230 696
imp 8231 83
imp 8229 8232
imp 8233 83
= 7 696
imp 8235 83
all 8236
imp 8237 83
* 473 5
+ 8239 1
= 8240 696
imp 8241 83
imp 8238 8242
imp 8243 83
= 303 5
imp 8198 83
imp 8245 8246
imp 8247 83
imp 8244 8248
imp 8234 8249
all 8250
= 324 519
imp 8252 83
all 8253
imp 8254 83
+ 3154 17
= 8256 519
imp 8257 83
imp 8255 8258
imp 8259 83
= 7 519
imp 8261 83
all 8262
imp 8263 83
+ 1499 1
= 8265 519
imp 8266 83
imp 8264 8267
imp 8268 83
= 473 5
imp 8270 347
imp 8271 83
imp 8269 8272
imp 8260 8273
all 8274
all 8275
= 324 516
imp 8277 83
all 8278
imp 8279 83
+ 3942 17
= 8281 516
imp 8282 83
imp 8280 8283
imp 8284 83
= 7 516
imp 8286 83
all 8287
imp 8288 83
* 519 5
+ 8290 1
= 8291 516
imp 8292 83
imp 8289 8293
imp 8294 83
imp 8295 349
imp 8285 8296
all 8297
all 8298
all 8299
= 330 524
imp 8301 83
imp 328 8302
imp 8303 83
= 340 524
imp 8305 83
imp 338 8306
imp 8307 83
imp 8308 349
imp 8304 8309
all 8310
all 8311
all 8312
all 8313
spec 356 303 2918
spec 8314 116 8315
spec 8300 101 8316
spec 8276 5 8317
spec 8251 1 8318
spec 8225 17 8319
mp 8210 8320 2918
mp 8192 8321 2918
mp 8199 2918 2918
intro 8323
intro 8324
mp 8201 8322 8325
intro 8326
dne 8327
subst 8197 5 17 8328 2918
intro 8329
mp 328 2918 2918
mp 8184 8331 2918
intro 8332
mp 8192 8330 8333
mp 334 2918 8334
intro 8335
gen 8336
mp 8186 2918 8337
intro 8338
dne 8339
intro 8340
mp 8187 2918 2918
intro 8342
intro 8343
mp 8189 2918 8344
intro 8345
dne 8346
mp 8187 8341 8347
intro 8348
mp 7707 2918 2918
intro 8350
intro 8351
mp 8189 2918 8352
intro 8353
dne 8354
mp 7707 8349 8355
intro 8356
= 5 116
imp 1680 8358
imp 7442 8190
imp 8360 83
imp 8359 8361
mp 8360 2918 2918
intro 8363
intro 8364
mp 8362 2918 8365
intro 8366
dne 8367
mp 7442 8368 2918
mp 8190 8357 8369
intro 8370
mp 365 2918 2918
intro 8372
intro 8373
mp 367 2918 8374
intro 8375
dne 8376
mp 365 8371 8377
intro 8378
mp 362 2918 2918
intro 8380
intro 8381
mp 367 2918 8382
intro 8383
dne 8384
mp 362 8379 8385
intro 8386
mp 368 8387 2918
mp 8182 2918 8388
intro 8389
gen 8390
mp 370 8178 8391
intro 8392
dne 8393
intro 8394
intro 8395
intro 8396
gen 8397
gen 8398
gen 8399
gen 8400
mp 382 8171 8401
intro 8402
= 303 173
imp 8404 83
all 8405
spec 201 116 2918
= 196 208
imp 8408 83
all 8409
imp 8410 83
= 196 301
imp 8412 83
all 8413
imp 8414 83
= 302 5
imp 8416 83
all 8417
imp 8418 83
imp 8419 200
imp 8415 8420
spec 6508 148 6509
spec 8421 116 8422
imp 91 206
spec 155 0 2918
spec 8424 17 8425
mp 8116 8426 8123
mp 8411 8423 8427
intro 8331
intro 8429
mp 333 2918 8430
intro 8431
dne 8432
mp 328 8428 8433
mp 8013 8407 8434
= 116 17
imp 345 83
imp 8436 8437
imp 8438 83
= 302 6
imp 8440 83
all 8441
imp 8442 83
* 173 116
+ 8444 101
= 8445 473
imp 8446 83
imp 8443 8447
imp 8448 83
* 173 17
+ 8450 5
= 8451 473
imp 8452 83
imp 153 8453
imp 8454 83
= 102 303
imp 8456 83
all 8457
imp 8458 83
= 510 101
imp 8460 83
all 8461
imp 8462 83
= 1700 5
imp 8464 83
all 8465
imp 8466 83
= 8 473
imp 8468 83
all 8469
imp 8470 83
= 303 1
imp 8471 8472
imp 8467 8473
spec 194 116 2918
spec 8474 17 8475
= 324 148
imp 8477 83
all 8478
imp 8479 83
* 6 101
+ 8481 17
= 8482 696
+ 58 116
= 8484 696
= 8 116
imp 8486 83
all 8487
imp 8488 83
imp 8485 8489
imp 8483 8490
imp 8480 8491
= 302 208
imp 8493 83
all 8494
imp 8495 83
+ 915 101
= 8497 519
* 148 1
+ 8499 303
= 8500 519
imp 8501 184
imp 8498 8502
imp 8496 8503
all 8504
= 856 301
imp 8506 83
all 8507
imp 8508 83
* 208 5
+ 8510 116
= 8511 516
+ 213 17
= 8513 516
imp 8514 184
imp 8512 8515
imp 8509 8516
all 8517
all 8518
= 310 524
= 313 524
imp 8521 184
imp 8520 8522
imp 308 8523
all 8524
all 8525
all 8526
= 310 1123
= 313 1123
imp 8529 184
imp 8528 8530
imp 308 8531
all 8532
all 8533
all 8534
all 8535
spec 322 473 2918
spec 8536 1 8537
spec 8527 5 8538
spec 8519 101 8539
spec 8505 17 8540
spec 8492 116 8541
mp 153 8542 2918
mp 8452 8543 2918
mp 8446 8544 2918
mp 8463 8476 8545
= 856 148
imp 8547 83
all 8548
imp 8549 83
* 6 303
+ 8551 116
= 8552 696
+ 58 17
= 8554 696
imp 8555 8471
imp 8553 8556
imp 8550 8557
= 4060 208
imp 8559 83
all 8560
imp 8561 83
+ 915 303
= 8563 519
+ 8499 101
= 8565 519
imp 8566 184
imp 8564 8567
imp 8562 8568
all 8569
= 1649 301
imp 8571 83
all 8572
imp 8573 83
+ 8510 473
= 8575 516
imp 8576 8515
imp 8574 8577
all 8578
all 8579
spec 8527 101 8538
spec 8580 5 8581
spec 8570 116 8582
spec 8558 17 8583
mp 8443 8584 2918
mp 8446 8585 2918
mp 8452 8586 2918
mp 8459 8546 8587
mp 8436 2918 8588
+ 8444 5
= 8445 8590
+ 1 116
= 8592 42
imp 8593 8436
+ 1 303
= 8595 13
imp 8596 8245
all 8597
spec 46 101 2918
spec 8598 5 8599
spec 8594 8444 8600
= 8552 1
= 696 1
= 8482 8554
refl 116
law 8605
subst 8029 116 17 8588 8606
refl 8451
law 8608
subst 8604 17 116 8607 8609
= 1 8482
subst 8611 8451 473 2918 8609
subst 8603 8451 8590 8610 8612
subst 8602 473 8590 8613 2918
mp 8591 8601 8614
mp 345 8589 8615
intro 8616
intro 8617
mp 8452 2918 2918
intro 8619
intro 8620
mp 8454 2918 8621
intro 8622
dne 8623
mp 8452 8618 8624
intro 8625
mp 153 2918 2918
intro 8627
intro 8628
mp 8454 2918 8629
intro 8630
dne 8631
mp 153 8626 8632
intro 8633
+ 7631 17
= 8635 696
imp 8636 83
imp 7551 8637
imp 8638 83
subst 8639 303 173 2918 2918
mp 8455 8634 8640
intro 8641
mp 8446 2918 2918
intro 8643
intro 8644
mp 8448 2918 8645
intro 8646
dne 8647
mp 8446 8642 8648
intro 8649
mp 8443 2918 2918
intro 8651
intro 8652
mp 8448 2918 8653
intro 8654
dne 8655
mp 8443 8650 8656
intro 8657
* 1 303
+ 8659 116
= 8660 696
imp 8661 83
imp 860 8662
imp 8663 83
subst 8664 303 173 2918 2918
mp 8449 8658 8665
mp 8439 2918 8666
intro 8667
gen 8668
mp 8406 8435 8669
intro 8670
dne 8671
intro 8672
intro 8673
gen 8674
gen 8675
gen 8676
gen 8677
gen 8678
gen 8679
mp 357 8403 8680
intro 8681
* 304 17
+ 8683 116
s 8684
+ 8685 1
= 8686 8684
imp 8687 83
all 8688
imp 8689 83
spec 161 310 2918
+ 1608 101
+ 8692 1
= 8693 8684
imp 8694 83
all 8695
imp 8696 83
= 8686 8692
imp 8698 83
all 8699
imp 8700 83
* 548 101
+ 8702 303
s 8703
+ 8704 1
* 548 17
+ 8706 116
= 8705 8707
imp 8708 83
all 8709
imp 8710 83
+ 8707 1
= 8712 5
imp 8713 83
all 8714
imp 8715 83
= 8705 5
imp 8717 83
all 8718
imp 8719 83
imp 8716 8720
imp 8711 8721
* 1058 116
+ 8723 473
s 8724
+ 8725 1
= 8726 17
imp 8727 83
all 8728
imp 8729 83
= 8726 5
imp 8731 83
all 8732
imp 8733 83
imp 97 8734
imp 8730 8735
all 8736
s 310
spec 114 8738 2918
spec 8737 313 8739
spec 8722 310 8740
+ 8683 304
+ 8742 1
= 8743 8692
imp 8744 83
all 8745
imp 8746 83
= 8686 8742
imp 8748 83
all 8749
imp 8750 83
+ 8702 548
= 8705 8752
imp 8753 83
all 8754
imp 8755 83
+ 8752 1
= 8757 5
imp 8758 83
all 8759
imp 8760 83
imp 8761 8720
imp 8756 8762
+ 309 301
spec 8737 8764 8739
spec 8763 313 8765
+ 8683 301
+ 8767 1
= 8768 8742
imp 8769 83
all 8770
imp 8771 83
= 8686 8767
imp 8773 83
all 8774
imp 8775 83
+ 8702 304
= 8705 8777
imp 8778 83
all 8779
imp 8780 83
+ 8777 1
= 8782 5
imp 8783 83
all 8784
imp 8785 83
imp 8786 8720
imp 8781 8787
+ 309 208
spec 8737 8789 8739
spec 8788 8764 8790
= 8738 8789
= 8685 1
imp 8793 8720
spec 99 8738 2918
spec 8794 8789 8795
= 1 8767
addS 309 101
law 8798
refl 8789
law 8800
subst 8797 8789 8738 8799 8801
mp 8792 8796 8802
mp 8776 8791 8803
+ 8683 1
= 8805 8683
imp 8806 83
all 8807
imp 8808 83
+ 8702 1
= 8810 8702
imp 8811 83
all 8812
imp 8813 83
+ 8702 5
= 8782 8815
imp 8816 83
all 8817
imp 8818 83
imp 860 8819
imp 8814 8820
+ 8723 1
= 8822 8723
imp 8823 83
all 8824
imp 8825 83
+ 8723 17
+ 8827 1
+ 8723 5
= 8828 8829
imp 8830 83
all 8831
imp 8832 83
imp 97 8833
imp 8826 8834
all 8835
* 1889 303
+ 8837 1
= 8838 101
imp 8839 83
all 8840
imp 8841 83
+ 8837 17
+ 8843 1
= 8844 124
imp 8845 83
all 8846
imp 8847 83
imp 97 8848
imp 8842 8849
all 8850
all 8851
spec 133 309 2918
spec 8852 309 8853
spec 8836 208 8854
spec 8821 301 8855
spec 86 309 2918
mp 8809 8856 8857
mp 308 8858 2918
mp 8772 8804 8859
mp 8751 8766 8860
+ 1608 1
= 8862 8692
imp 8863 83
all 8864
imp 8865 83
= 8743 1608
imp 8867 83
all 8868
imp 8869 83
= 8757 8706
imp 8871 83
all 8872
imp 8873 83
+ 8706 1
= 8875 5
imp 8876 83
all 8877
imp 8878 83
imp 8879 8761
imp 8874 8880
+ 8723 1058
+ 8882 1
= 8883 17
imp 8884 83
all 8885
imp 8886 83
= 8883 5
imp 8888 83
all 8889
imp 8890 83
imp 97 8891
imp 8887 8892
all 8893
spec 114 8764 2918
spec 8894 312 8895
spec 8881 313 8896
* 304 148
+ 8898 1
= 8899 1608
imp 8900 83
all 8901
imp 8902 83
= 8743 8898
imp 8904 83
all 8905
imp 8906 83
* 548 208
= 8757 8908
imp 8909 83
all 8910
imp 8911 83
+ 8908 1
= 8913 5
imp 8914 83
all 8915
imp 8916 83
imp 8917 8761
imp 8912 8918
* 301 6
spec 8894 8920 8895
spec 8919 312 8921
= 8764 8920
= 8742 1
imp 8924 8761
spec 99 8764 2918
spec 8925 8920 8926
= 1 8898
mulS 301 5
law 8929
refl 8920
law 8931
subst 8928 8920 8764 8930 8932
mp 8923 8927 8933
mp 8907 8922 8934
= 856 304
imp 8936 83
all 8937
imp 8938 83
= 4060 548
imp 8940 83
all 8941
imp 8942 83
= 8913 549
imp 8944 83
all 8945
imp 8946 83
imp 7551 8947
imp 8943 8948
= 1649 1058
imp 8950 83
all 8951
imp 8952 83
* 1058 17
+ 8954 1
= 8955 1823
imp 8956 83
all 8957
imp 8958 83
imp 97 8959
imp 8953 8960
all 8961
= 1890 101
imp 8963 83
all 8964
imp 8965 83
* 1889 17
+ 8967 1
= 8968 137
imp 8969 83
all 8970
imp 8971 83
imp 97 8972
imp 8966 8973
all 8974
all 8975
spec 146 301 2918
spec 8976 301 8977
spec 8962 6 8978
spec 8949 1 8979
spec 86 301 2918
mp 8939 8980 8981
mp 166 8982 2918
mp 8903 8935 8983
mp 8870 8897 8984
= 313 313
spec 8864 17 2918
refl 313
law 8988
mp 8986 8987 8989
intro 8990
mp 8866 8985 8991
mp 8747 8861 8992
mp 8701 8741 8993
= 313 310
= 8692 1
imp 8996 8716
spec 99 313 2918
spec 8997 310 8998
= 1 8684
refl 310
law 9001
subst 9000 310 303 2918 9002
subst 8996 303 310 9003 2918
mp 8995 8999 9004
mp 8697 8994 9005
mp 8690 8691 9006
intro 9007
mp 166 9008 7564
intro 9009
dne 9010
intro 9011
intro 9012
intro 9013
gen 9014
gen 9015
gen 9016
gen 9017
gen 9018
gen 9019
mp 323 8682 9020
intro 9021
imp 757 83
spec 190 1 2918
spec 189 5 9024
imp 110 83
= 8 101
imp 9027 83
all 9028
imp 9029 83
imp 9026 9030
spec 186 5 2918
spec 9031 1 9032
mp 180 9033 2918
mp 184 9025 9034
imp 346 110
spec 99 5 2918
spec 9036 1 9037
refl 1
law 9039
subst 757 1 5 2918 9040
mp 93 9038 9041
mp 97 2918 9042
intro 9043
mp 9023 9035 9044
intro 9045
gen 9046
gen 9047
mp 300 9022 9048
intro 9049
= 231 116
imp 9051 83
imp 230 9052
imp 9053 83
imp 9054 83
all 9055
imp 9056 83
imp 9057 83
all 9058
imp 9059 83
imp 200 9060
spec 243 5 2918
spec 9061 1 9062
spec 8120 1 8121
spec 91 1 2918
mp 91 9064 9065
subst 171 0 1 2918 8126
mp 171 2918 9067
intro 9068
mp 8118 9066 9069
mp 200 9063 9070
imp 7963 83
imp 8006 83
all 9073
imp 9074 83
spec 9073 1 2918
imp 368 8006
imp 344 8042
all 9078
imp 7456 8069
all 9080
all 9081
spec 268 101 2918
spec 9082 17 9083
spec 9079 5 9084
spec 9077 1 9085
mp 235 9086 2918
mp 264 9076 9087
intro 9088
mp 9075 2918 9089
intro 9090
gen 9091
mp 237 2918 9092
intro 9093
dne 9094
mp 9072 2918 9095
intro 9096
gen 9097
mp 240 9071 9098
intro 9099
dne 9100
mp 295 2918 9101
intro 9102
= 5 5
imp 171 9104
+ 59 17
= 9106 17
imp 9107 83
all 9108
imp 9109 83
imp 9110 83
imp 166 9111
imp 9112 83
imp 200 9113
imp 9114 83
imp 9105 9115
imp 9116 83
spec 293 5 2918
refl 5
law 9119
intro 9120
mp 9105 2918 9121
imp 200 8118
spec 169 0 2918
spec 9123 1 9124
mp 200 9125 2918
subst 757 1 0 2918 9040
mp 8117 9126 9127
intro 9128
dne 9129
intro 9130
mp 9114 9122 9131
intro 9132
mp 9117 9118 9133
intro 9134
mp 295 2918 9135
intro 9136
mp 172 9103 9137
intro 9138
dne 9139
gen 9140
gen 9141
mp 297 9050 9142
intro 9143
spec 9123 17 9124
= 196 148
imp 9146 83
all 9147
imp 9148 83
imp 166 200
imp 9149 9150
spec 6508 173 6509
spec 9151 17 9152
spec 8424 1 8425
mp 91 9154 9065
mp 206 9153 9155
mp 230 9156 7830
mp 251 9145 9157
refl 17
law 9159
subst 246 17 0 2918 9160
mp 8111 9158 9161
intro 9162
dne 9163
intro 9164
mp 247 2918 9165
mp 230 2918 7830
spec 255 5 2918
mp 232 9168 7822
intro 9169
mp 257 9167 9170
intro 9171
intro 9172
mp 261 9166 9173
intro 9174
intro 9175
gen 9176
gen 9177
gen 9178
gen 9179
mp 269 9144 9180
intro 9181
spec 201 1 2918
mp 200 9183 2918
imp 362 428
imp 9185 83
imp 9186 83
all 9187
imp 9188 83
imp 9189 83
all 9190
imp 9191 83
= 231 303
imp 9193 83
imp 230 9194
imp 9195 83
imp 9196 83
all 9197
imp 9198 83
imp 9199 83
all 9200
imp 9201 83
subst 271 5 173 2918 9120
= 7 148
imp 9204 83
all 9205
imp 9206 83
+ 8499 5
= 9208 116
imp 9209 83
all 9210
imp 9211 83
imp 9212 83
imp 9207 9213
imp 9214 83
imp 9215 83
all 9216
spec 225 1 2918
spec 224 17 9218
= 7 301
imp 9220 83
all 9221
imp 9222 83
+ 8510 1
= 9224 303
imp 9225 83
imp 9223 9226
imp 9227 83
imp 9228 83
all 9229
imp 9230 83
imp 9231 83
all 9232
imp 9233 83
= 7 304
imp 9235 83
all 9236
imp 9237 83
+ 309 1
= 9239 473
imp 9240 83
imp 9238 9241
imp 9242 83
imp 9243 83
all 9244
imp 9245 83
imp 9246 83
all 9247
imp 9248 83
spec 9247 1 2918
= 149 208
imp 9251 83
all 9252
imp 9253 83
imp 9254 9210
imp 9255 83
spec 9229 5 2918
mp 9254 2918 2918
mp 9209 9258 2918
intro 9259
mp 9256 9257 9260
intro 9261
mp 9231 9250 9262
intro 9263
mp 9249 2918 9264
intro 9265
gen 9266
mp 9211 2918 9267
intro 9268
dne 9269
intro 9270
mp 9212 2918 2918
intro 9272
intro 9273
mp 9214 2918 9274
intro 9275
dne 9276
mp 9212 9271 9277
intro 9278
mp 9207 2918 2918
intro 9280
intro 9281
mp 9214 2918 9282
intro 9283
dne 9284
mp 9207 9279 9285
intro 9286
mp 9215 9287 2918
mp 9234 2918 9288
intro 9289
gen 9290
mp 9217 9219 9291
intro 9292
dne 9293
subst 9202 173 5 9203 9294
mp 9192 2918 9295
intro 9296
gen 9297
mp 176 9184 9298
intro 9299
dne 9300
intro 9301
gen 9302
gen 9303
mp 244 9182 9304
intro 9305
= 214 148
imp 9307 83
all 9308
imp 9309 83
imp 9310 83
imp 212 9311
imp 9312 83
imp 9313 83
all 9314
imp 9315 83
imp 224 9316
all 9317
= 9208 0
imp 9319 83
all 9320
imp 9321 83
imp 9322 83
imp 9207 9323
imp 9324 83
imp 9325 83
all 9326
imp 9327 83
ind 224
+ 58 0
= 9330 0
imp 9331 83
all 9332
imp 9333 83
imp 9334 83
imp 206 9335
imp 9336 83
spec 9326 0 2918
spec 206 1 2918
mp 206 2918 9339
* 173 0
+ 9341 0
= 9342 0
spec 9332 0 2918
* 6 0
+ 9345 0
= 9346 1
mul0 173
law 9348
add0 9341
law 9350
subst 9347 9341 0 9349 9351
mp 9343 9344 9352
intro 9353
mp 9334 9340 9354
intro 9355
mp 9337 9338 9356
intro 9357
mp 9328 9329 9358
+ 312 5
= 9360 208
imp 9361 83
all 9362
imp 9363 83
imp 9364 83
imp 9223 9365
imp 9366 83
imp 9367 83
all 9368
imp 9369 83
mp 218 2918 2918
intro 9371
intro 9372
mp 220 2918 9373
intro 9374
dne 9375
* 304 1
+ 9377 5
= 9378 301
imp 9379 83
all 9380
imp 9381 83
imp 9382 83
imp 9238 9383
imp 9384 83
imp 9385 83
all 9386
imp 9387 83
= 6 208
imp 9389 83
+ 528 1
= 9391 301
imp 9392 83
all 9393
imp 9394 83
+ 312 148
= 9396 208
imp 9397 83
all 9398
imp 9399 83
imp 9400 83
imp 9395 9401
imp 9402 83
spec 9386 6 2918
= 149 301
imp 9405 83
all 9406
imp 9407 83
imp 7781 83
+ 716 1
= 9410 5
imp 9411 83
all 9412
imp 9413 83
imp 9409 9414
imp 7551 9415
spec 190 6 2918
spec 9416 208 9417
mp 9408 9418 2918
mp 9390 9419 2918
mp 9395 2918 9420
+ 213 6
= 9422 148
spec 9398 1 2918
+ 309 148
= 9425 1
s 214
+ 309 17
s 9428
= 9429 173
refl 9427
law 9431
subst 9430 214 17 2918 9432
addS 213 5
law 9434
subst 9426 9427 148 9433 9435
mp 9423 9424 9436
intro 9437
mp 9400 9421 9438
intro 9439
mp 9403 9404 9440
intro 9441
mp 9388 2918 9442
intro 9443
+ 312 0
= 9445 208
imp 9446 83
all 9447
imp 9448 83
imp 9449 83
imp 8415 9450
imp 9451 83
spec 9386 0 2918
spec 206 101 2918
mp 8415 2918 9454
* 208 173
+ 9456 0
= 9457 148
spec 9447 173 2918
+ 8920 0
= 9460 1
+ 213 208
= 8764 1
+ 64 1
+ 64 148
= 9464 9465
= 1 301
= 1 148
refl 6
law 9469
subst 9468 6 208 2918 9470
subst 9467 208 6 9471 7656
+ 58 6
refl 9473
law 9474
subst 9466 6 208 9472 9475
subst 9463 9422 148 9436 9476
mulS 208 1
law 9478
add0 9456
law 9480
subst 9461 9456 9462 9479 9481
subst 9461 9462 148 9477 9482
mp 9458 9459 9483
intro 9484
mp 9449 9455 9485
intro 9486
mp 9452 9453 9487
intro 9488
mp 9388 2918 9489
intro 9490
mp 9390 9444 9491
intro 9492
dne 9493
mp 9388 2918 9494
intro 9495
gen 9496
mp 217 9376 9497
intro 9498
dne 9499
intro 9500
mp 212 2918 2918
intro 9502
intro 9503
mp 220 2918 9504
intro 9505
dne 9506
mp 212 9501 9507
mp 9370 2918 9508
intro 9509
gen 9510
mp 223 2918 9511
intro 9512
dne 9513
intro 9514
gen 9515
mp 9318 9359 9516
gen 9517
mp 226 9306 9518
intro 9519
gen 9155
mp 207 9520 9521
intro 9522
spec 178 1 2918
mp 172 9524 9129
intro 9525
gen 9526
mp 202 9523 9527
intro 9528
= 149 17
imp 9530 83
all 9531
imp 9532 83
spec 161 5 2918
= 324 17
imp 9535 83
all 9536
imp 9537 83
imp 97 7551
imp 9538 9539
= 302 17
imp 9541 83
all 9542
imp 9543 83
imp 97 8419
imp 9544 9545
all 9546
spec 114 6 2918
spec 9547 1 9548
spec 9540 5 9549
imp 347 7551
imp 110 9551
spec 190 5 2918
spec 9552 1 9553
mp 97 9554 2918
mp 167 9555 2918
mp 166 9550 9556
mp 184 9557 2918
mp 9533 9534 9558
intro 9559
dne 9560
intro 9561
intro 9562
gen 9563
gen 9564
mp 195 9529 9565
intro 9566
mp 172 9524 2918
spec 401 1 2918
+ 301 5
= 9570 1
= 1 122
refl 124
law 9573
subst 9572 124 17 2918 9574
subst 246 17 124 9575 9160
= 9570 117
+ 51 7747
+ 101 173
+ 116 6
= 1 9580
= 9580 1
+ 101 196
+ 116 6524
= 9584 1
+ 51 102
+ 51 7708
= 9587 196
= 117 8592
spec 15 101 2918
spec 9589 1 9590
refl 9586
law 9592
subst 9588 102 7747 9591 9593
+ 116 196
+ 51 117
= 9595 9596
+ 303 8
+ 5 510
= 9598 9599
all 9600
spec 34 101 2918
spec 9601 51 9602
spec 9597 1 9603
subst 9585 9586 9578 9594 9604
= 9580 117
= 6 1
+ 1 51
spec 15 1 2918
spec 14 51 9609
= 1 7782
= 7782 1
+ 1 0
s 9613
= 7790 173
add0 1
law 9616
refl 9614
law 9618
subst 9615 9613 1 9617 9619
addS 1 0
law 9621
subst 9612 9614 173 9620 9622
refl 9608
law 9624
subst 9611 9608 173 9623 9625
subst 9607 9608 196 9610 9626
refl 9579
law 9628
subst 9606 173 196 9627 9629
subst 9582 9583 9578 9605 9630
subst 9581 9579 9578 9631 9629
+ 51 101
+ 9633 1
+ 51 116
+ 9635 5
= 9636 1
+ 9635 1
= 9638 9596
spec 6528 101 6529
spec 9639 1 9640
subst 9637 9586 9578 9594 9641
= 9570 13
+ 101 51
spec 9589 51 9590
+ 116 51
= 1 9646
= 9646 1
+ 101 0
s 9649
+ 116 0
s 9651
= 9652 173
add0 101
law 9654
refl 9650
law 9656
subst 9653 9649 101 9655 9657
addS 101 0
law 9659
subst 9648 9650 208 9658 9660
refl 9644
law 9662
subst 9647 9644 208 9661 9663
subst 7619 9644 9633 9645 9664
refl 324
law 9666
subst 9643 208 9633 9665 9667
subst 9571 9634 9578 9642 9668
subst 9571 9578 9579 9632 9669
subst 9577 173 5 9203 9670
subst 9571 124 17 9576 9671
mp 9535 9569 9672
intro 9673
mp 403 2918 9674
intro 9675
gen 9676
mp 176 9568 9677
intro 9678
dne 9679
mp 9538 2918 9680
intro 9681
= 101 102
= 1 9649
add0 17
law 9685
refl 7791
law 9687
subst 9684 7791 17 9686 9688
subst 9683 0 1 9127 9689
subst 8198 25 5 2918 9690
mp 37 2918 9691
intro 9692
dne 9693
mp 9538 2918 9694
intro 9695
mp 172 9682 9696
intro 9697
dne 9698
mp 9538 2918 9699
intro 9700
gen 9701
mp 96 2918 9702
intro 9703
dne 9704
intro 9705
intro 9706
gen 9707
gen 9708
mp 191 9567 9709
intro 9710
imp 166 83
= 8 148
imp 9713 83
all 9714
imp 9715 83
imp 9712 9716
all 9717
imp 186 9718
all 9719
imp 91 83
= 8 0
imp 9722 83
all 9723
imp 9724 83
imp 9721 9725
all 9726
ind 186
mp 91 2918 9065
intro 9729
dne 9730
intro 9731
gen 9732
mp 9727 9728 9733
= 25 208
imp 9735 83
all 9736
imp 9737 83
= 8 301
imp 9739 83
all 9740
imp 9741 83
spec 155 1 2918
spec 154 17 9743
imp 6607 83
imp 9745 8489
spec 9746 1 2918
imp 6607 8443
spec 155 17 2918
spec 9748 1 9749
mp 110 9750 2918
subst 8419 173 5 9203 9751
mp 9538 2918 9752
intro 9753
mp 9026 9747 9754
mp 9030 9744 9755
subst 9742 173 5 9203 9756
mp 9738 2918 9757
intro 9758
gen 9759
mp 176 9568 9760
intro 9761
dne 9762
mp 9716 2918 9763
intro 9764
= 8 208
imp 9766 83
all 9767
imp 9768 83
spec 91 6 2918
subst 9769 0 1 9127 9770
mp 9716 2918 9771
intro 9772
mp 172 9765 9773
intro 9774
dne 9775
intro 9776
gen 9777
intro 9778
gen 9779
mp 9720 9734 9780
mp 187 9711 9781
intro 9782
= 173 0
imp 9784 83
= 6 173
imp 9786 83
all 9787
imp 9788 83
imp 9785 9789
imp 178 9790
all 9791
= 0 0
imp 9793 83
= 0 173
imp 9795 83
all 9796
imp 9797 83
imp 9794 9798
ind 178
mp 9793 2918 8126
intro 9801
dne 9802
intro 9803
mp 9799 9800 9804
= 173 173
spec 9787 1 2918
refl 173
law 9808
mp 9806 9807 9809
intro 9810
intro 9811
intro 9812
gen 9813
mp 9792 9805 9814
mp 179 9783 9815
intro 9816
mp 166 9550 2918
spec 99 1 2918
spec 98 5 9819
subst 271 5 1 2918 9120
mp 757 9820 9821
mp 184 9818 9822
mp 9533 9534 9823
intro 9824
intro 9825
gen 9826
gen 9827
mp 170 9817 9828
intro 9829
nz 1
law 9831
+ 5 173
= 9833 7789
+ 1 6
= 9835 9613
= 6 0
imp 9836 9837
+ 1 148
= 9839 13
= 148 5
imp 9840 9841
all 9842
spec 46 173 2918
spec 9843 0 9844
spec 9838 5 9845
+ 17 6
= 9847 1
+ 148 5
= 9849 1
= 1 7791
refl 7789
law 9852
subst 9851 7789 5 7795 9853
subst 9850 5 7789 9854 2918
+ 51 13
= 1 9849
+ 7743 5
= 9858 1
+ 51 18
= 9860 196
spec 7783 1 7784
refl 6526
law 9863
subst 9861 8 13 9862 9864
+ 7743 1
+ 51 25
= 9866 9867
spec 6528 5 6529
spec 9868 1 9869
subst 9859 6526 9856 9865 9870
= 9849 13
refl 7
law 9873
subst 9872 6 6524 7805 9874
subst 9850 6525 9856 9871 9875
subst 9857 7 9856 9876 9874
+ 5 196
+ 17 6524
= 9879 1
+ 17 196
= 9881 9867
+ 101 8
+ 5 102
= 9883 9884
all 9885
spec 34 5 2918
spec 9886 51 9887
spec 9882 1 9888
subst 9880 6526 9856 9865 9889
= 9847 25
refl 9833
law 9892
subst 9891 173 196 9627 9893
subst 9848 9878 9856 9890 9894
subst 9848 9856 7 9877 9895
subst 9848 7 7789 9855 9896
mp 9834 9846 9897
mp 9784 9832 9898
mp 83 2918 9899
intro 9900
gen 9901
mp 159 2918 9902
intro 9903
dne 9904
intro 9905
gen 9906
mp 162 9830 9907
intro 9908
spec 8478 1 2918
= 7890 173
= 1 124
refl 25
law 9913
subst 9912 25 5 2918 9914
subst 271 5 25 9915 9120
= 7890 1
+ 51 42
s 25
= 1 7891
= 7891 1
+ 42 51
+ 5 101
+ 9923 51
= 9924 1
+ 1 7743
= 9878 6526
spec 34 1 2918
spec 33 51 9928
spec 9927 17 9929
+ 1 7786
+ 5 9644
= 9932 8
spec 7748 51 7749
refl 9931
law 9935
subst 9933 7786 7743 9934 9936
+ 9923 1
= 9938 9884
spec 23 1 2918
spec 22 17 9940
spec 9939 51 9941
subst 9925 9931 9926 9937 9942
subst 9925 9926 9918 9930 9943
s 42
= 1 9924
+ 42 0
s 9947
+ 9923 0
s 9949
= 9950 173
add0 42
law 9952
refl 9948
law 9954
subst 9951 9947 42 9953 9955
addS 42 0
law 9957
subst 9925 9948 9945 9956 9958
refl 9922
law 9960
subst 9946 9922 9945 9959 9961
= 7891 173
spec 7748 1 7749
refl 9919
law 9965
subst 9963 25 42 9964 9966
subst 9921 9945 9922 9962 9967
subst 9921 9922 9918 9944 9968
subst 9920 9919 9918 9969 9966
+ 9633 5
= 9971 1
+ 51 124
= 9973 196
refl 9867
law 9975
subst 9974 25 42 9964 9976
= 9634 9586
spec 6528 17 6529
spec 9978 1 9979
subst 9972 9867 9918 9977 9980
= 7890 13
= 208 1
= 1 9644
= 9644 1
= 9650 173
refl 7792
law 9987
subst 9986 7791 17 9686 9988
addS 17 0
law 9990
subst 9985 7792 148 9989 9991
refl 7786
law 9993
subst 9984 7786 148 9992 9994
subst 9983 7786 7743 9934 9995
refl 149
law 9997
subst 9982 148 7743 9996 9998
subst 9917 9866 9918 9981 9999
subst 9917 9918 9919 9970 10000
subst 9911 25 5 9916 10001
mp 150 9910 10002
intro 10003
mp 8480 2918 10004
intro 10005
gen 10006
mp 96 2918 10007
intro 10008
dne 10009
intro 10010
gen 10011
gen 10012
mp 156 9909 10013
intro 10014
= 7373 135
imp 10016 83
all 10017
imp 10018 83
* 473 116
+ 10020 1
= 10021 7372
imp 10022 83
all 10023
imp 10024 83
* 5 101
+ 10026 7771
+ 7372 10027
= 10028 135
spec 10023 10027 2918
* 17 116
+ 10031 64
+ 10020 10032
= 10033 7631
+ 473 17
= 1 10035
refl 7718
law 10037
subst 10036 7718 116 2918 10038
subst 8029 116 7718 10039 8606
* 10035 5
+ 10031 10041
+ 10020 10042
* 10035 1
= 10043 10044
= 1 7708
refl 102
law 10047
subst 10046 102 17 2918 10048
subst 246 17 102 10049 9160
= 10043 1
* 101 303
+ 10026 10052
+ 8659 10053
+ 64 10054
* 7718 102
* 10035 7708
= 1 10057
= 10057 1
+ 5 303
* 10060 7747
+ 17 473
+ 5 116
* 10062 10063
= 10064 1
+ 64 10026
+ 8659 10052
+ 10066 10067
+ 7627 10031
* 5 473
* 116 473
+ 10070 10071
+ 10069 10072
= 10073 1
+ 10026 10067
+ 64 10075
+ 10031 10072
+ 7627 10077
= 10078 7639
+ 10070 1
+ 10031 10080
+ 10031 1
+ 10070 10082
= 10081 10083
+ 10052 8
+ 10052 1
+ 5 10086
= 10085 10087
all 10088
spec 34 10026 2918
spec 10089 8659 10090
spec 10084 10052 10091
refl 10076
law 10093
subst 10079 10075 10054 10092 10094
+ 10069 1
+ 7627 10082
= 10096 10097
+ 7640 5
+ 10099 1
+ 7640 8
= 10100 10101
all 10102
spec 23 64 2918
spec 10103 10026 10104
spec 10098 10067 10105
subst 10074 10076 10055 10095 10106
* 5 7747
* 303 7747
+ 10108 10109
* 17 10063
* 473 10063
+ 10111 10112
= 10113 1
+ 10066 10109
+ 10069 10112
= 10116 10096
= 10112 1
+ 588 7372
+ 8239 10020
= 10120 1
+ 8659 7372
+ 10070 10020
= 10123 10080
* 473 1
* 1 473
= 10125 10126
spec 66 303 2918
spec 10127 101 10128
refl 10122
law 10130
subst 10124 7372 10052 10129 10131
+ 1 10020
= 10120 10133
spec 10127 1 10128
refl 10119
law 10136
subst 10134 588 8659 10135 10137
subst 10121 10122 10067 10132 10138
* 473 8
+ 8239 10125
= 10140 10141
* 696 8
* 696 1
+ 1499 10144
= 10143 10145
all 10146
spec 74 303 2918
spec 10147 1 10148
spec 10142 101 10149
subst 10118 10119 10067 10139 10150
refl 10115
law 10152
subst 10117 10109 10067 10151 10153
+ 1 10112
= 10113 10155
= 10111 1
+ 59 10026
+ 69 10031
+ 1 10031
= 10159 10160
= 70 8150
spec 66 5 2918
spec 10162 1 10163
refl 10158
law 10165
subst 10161 59 64 10164 10166
* 101 8
+ 137 252
= 10168 10169
all 10170
spec 74 5 2918
spec 10171 1 10172
spec 72 101 10173
subst 10157 10158 10066 10167 10174
refl 10110
law 10176
subst 10156 10108 10066 10175 10177
subst 10114 10115 10068 10154 10178
* 10062 1
+ 70 10125
= 10180 10181
* 124 1
+ 252 59
= 10183 10184
all 10185
spec 80 5 2918
spec 10186 303 10187
spec 10182 7747 10188
subst 10065 10110 10068 10179 10189
subst 10065 10068 10055 10107 10190
* 10060 102
* 10062 7708
= 10193 10180
refl 10192
law 10195
subst 10194 102 7747 9591 10196
* 1 7708
= 10057 10198
+ 1 473
= 1700 10200
spec 15 303 2918
spec 10201 5 10202
refl 10056
law 10204
subst 10199 7718 10060 10203 10205
subst 10059 10192 10061 10197 10206
subst 10059 10061 10055 10191 10207
subst 10058 10056 10055 10208 10205
+ 8659 10026
+ 64 10210
+ 10052 10211
+ 10070 10031
+ 7627 10213
+ 10071 10214
= 10215 1
+ 10052 10210
+ 64 10217
+ 10071 10213
+ 7627 10219
= 10220 7639
= 10219 1
+ 10052 10026
+ 8659 10223
+ 10071 10031
+ 10070 10225
= 10226 10080
+ 10071 1
+ 1 10071
= 10228 10229
spec 15 10052 2918
spec 10230 10026 10231
refl 10224
law 10233
subst 10227 10223 10053 10232 10234
+ 10071 10080
+ 10070 10228
= 10236 10237
* 303 696
+ 10239 8
+ 10239 1
+ 5 10241
= 10240 10242
all 10243
spec 34 10052 2918
spec 10244 8659 10245
spec 10238 10026 10246
subst 10222 10224 10054 10235 10247
refl 10218
law 10249
subst 10221 10217 10054 10248 10250
+ 10071 7639
+ 7627 10228
= 10252 10253
spec 10244 64 10245
spec 10254 10210 10255
subst 10216 10218 10055 10251 10256
* 7718 1
+ 10026 10258
+ 10052 10259
+ 10071 10042
= 10261 10228
= 10042 1
+ 64 8659
+ 10026 10264
+ 7627 10070
+ 10031 10266
= 10267 1
+ 10026 8659
+ 64 10269
+ 10031 10070
+ 7627 10271
= 10272 7639
= 10082 10160
spec 15 10026 2918
spec 10274 8659 10275
refl 10270
law 10277
subst 10273 10269 10210 10276 10278
+ 10031 7639
= 10280 10097
spec 10089 64 10090
spec 10281 8659 10282
subst 10268 10270 10211 10279 10283
= 10042 10082
= 10041 1
* 10060 1
* 10062 5
= 10288 1
+ 59 588
+ 69 8239
= 10291 1
+ 64 588
+ 7627 8239
= 10294 7639
refl 10293
law 10296
subst 10295 588 8659 10135 10297
+ 1 8239
= 10291 10299
refl 10290
law 10301
subst 10300 59 64 10164 10302
subst 10292 10293 10264 10298 10303
spec 10182 1 10188
subst 10289 10290 10264 10304 10305
= 10041 64
refl 10258
law 10308
subst 10307 7718 10060 10203 10309
subst 10286 10287 10264 10306 10310
refl 10259
law 10312
subst 10285 10258 10264 10311 10313
subst 10263 10265 10211 10284 10314
refl 10260
law 10316
subst 10262 10259 10211 10315 10317
+ 1 10042
= 10043 10319
+ 7372 10259
refl 10321
law 10322
subst 10320 7372 10052 10129 10323
subst 10051 10260 10212 10318 10324
subst 10051 10212 10055 10257 10325
subst 10051 10055 10056 10209 10326
subst 10045 102 17 10050 10327
subst 10034 7718 116 10040 10328
mp 10029 10030 10329
intro 10330
mp 10025 2918 10331
intro 10332
gen 10333
mp 105 2918 10334
intro 10335
dne 10336
mp 10019 2918 10337
intro 10338
gen 10339
mp 120 2918 10340
intro 10341
dne 10342
intro 10343
intro 10344
gen 10345
gen 10346
gen 10347
gen 10348
mp 147 10015 10349
intro 10350
+ 7857 1
= 10352 122
imp 10353 83
all 10354
imp 10355 83
+ 7876 1
= 10357 7857
imp 10358 83
all 10359
imp 10360 83
+ 7857 8
= 10362 122
spec 10359 8 2918
+ 7876 18
= 10365 7747
+ 10035 1
= 10365 10367
= 10365 1
+ 101 303
+ 5 10370
+ 1 10371
+ 7718 102
+ 10035 7708
= 1 10374
= 10374 1
+ 10060 7747
+ 10062 10063
= 10378 1
+ 1 10370
+ 5 10380
spec 9886 1 9887
spec 32 10370 10382
+ 303 7747
+ 5 10384
+ 473 10063
+ 17 10386
= 10387 25
= 10386 1
+ 1 7857
+ 5 7876
= 10391 8
spec 10201 101 10202
refl 10390
law 10394
subst 10392 7857 10370 10393 10395
+ 473 8
+ 5 1700
= 10397 10398
+ 696 8
+ 5 1939
= 10400 10401
all 10402
spec 34 303 2918
spec 10403 1 10404
spec 10399 101 10405
subst 10389 10390 10380 10396 10406
refl 10385
law 10408
subst 10388 10384 10380 10407 10409
+ 10062 1
+ 17 1700
= 10411 10412
+ 124 1
= 10414 9883
all 10415
spec 23 5 2918
spec 10416 303 10417
spec 10413 7747 10418
subst 10379 10385 10381 10410 10419
subst 10379 10381 10372 10383 10420
+ 10060 102
+ 10062 7708
= 10423 10411
refl 10422
law 10425
subst 10424 102 7747 9591 10426
+ 1 7708
= 10374 10428
refl 10373
law 10430
subst 10429 7718 10060 10203 10431
subst 10376 10422 10377 10427 10432
subst 10376 10377 10372 10421 10433
subst 10375 10373 10372 10434 10431
+ 10370 13
+ 116 473
+ 5 17
+ 10437 10438
= 10439 1
+ 1 10060
+ 101 10441
+ 5 10062
+ 116 10443
= 10444 1
+ 101 10060
+ 1 10446
+ 116 10062
+ 5 10448
= 10449 8
+ 116 25
+ 17 117
= 10451 10452
spec 9601 5 9602
spec 10453 303 10454
refl 10447
law 10456
subst 10450 10446 10371 10455 10457
+ 116 8
+ 5 117
= 10459 10460
spec 9601 1 9602
spec 10461 10060 10462
subst 10445 10447 10372 10458 10463
+ 303 13
+ 101 10465
+ 473 10438
+ 116 10467
= 10468 117
= 10467 1
+ 1 7718
+ 5 10035
= 10472 8
refl 10471
law 10474
subst 10473 7718 10060 10203 10475
spec 10399 5 10405
subst 10470 10471 10441 10476 10477
refl 10466
law 10479
subst 10469 10465 10441 10478 10480
+ 10437 1
+ 116 1700
= 10482 10483
+ 7718 1
= 10485 9598
all 10486
spec 23 101 2918
spec 10487 303 10488
spec 10484 13 10489
subst 10440 10466 10442 10481 10490
subst 10440 10442 10372 10464 10491
+ 10370 8
+ 10437 18
= 10494 10482
refl 10493
law 10496
subst 10495 8 13 9862 10497
+ 1 18
= 10365 10499
refl 10362
law 10501
subst 10500 7857 10370 10393 10502
subst 10369 10493 10436 10498 10503
subst 10369 10436 10372 10492 10504
subst 10369 10372 10373 10435 10505
subst 10368 102 17 10050 10506
subst 10366 7718 116 10040 10507
mp 10363 10364 10508
intro 10509
mp 10361 2918 10510
intro 10511
gen 10512
mp 105 2918 10513
intro 10514
dne 10515
mp 10356 2918 10516
intro 10517
gen 10518
mp 120 2918 10519
intro 10520
dne 10521
intro 10522
intro 10523
gen 10524
gen 10525
gen 10526
gen 10527
mp 134 10351 10528
intro 10529
= 117 17
imp 10531 83
all 10532
imp 10533 83
= 10459 17
spec 8461 8 2918
+ 303 18
= 10537 1
= 10537 13
+ 303 17
= 1 10540
refl 7708
law 10542
subst 10541 7708 101 2918 10543
refl 101
law 10545
subst 503 101 7708 10544 10546
+ 1 10063
+ 7708 1
+ 10540 5
= 1 10550
= 10550 1
+ 10063 1
+ 17 303
+ 10554 5
= 10555 1
+ 5 8592
spec 32 116 10382
+ 17 7718
= 10559 25
= 510 8595
spec 15 116 2918
spec 10561 1 10562
refl 10460
law 10564
subst 10560 117 8592 10563 10565
+ 10554 1
+ 17 510
= 10567 10568
spec 10416 116 10417
spec 10569 1 10570
subst 10556 10460 10557 10566 10571
subst 10556 10557 10548 10558 10572
= 10550 13
spec 10561 5 10562
refl 10549
law 10576
subst 10574 7708 10063 10575 10577
subst 10552 10553 10548 10573 10578
subst 10551 10549 10548 10579 10577
+ 116 13
+ 303 10438
= 10582 1
+ 5 10540
= 10584 8
refl 10428
law 10586
subst 10585 7708 10063 10575 10587
all 10399
spec 34 116 2918
spec 10589 1 10590
spec 9600 5 10591
subst 10583 10428 10548 10588 10592
= 10537 510
refl 10459
law 10595
subst 10594 8 13 9862 10596
subst 10538 10581 10548 10593 10597
subst 10538 10548 10549 10580 10598
subst 10539 7708 101 10547 10599
subst 10538 102 17 10050 10600
mp 10535 10536 10601
intro 10602
mp 8463 2918 10603
intro 10604
gen 10605
mp 105 2918 10606
intro 10607
dne 10608
mp 10534 2918 10609
intro 10610
gen 10611
mp 105 2918 10612
intro 10613
dne 10614
intro 10615
intro 10616
gen 10617
gen 10618
gen 10619
mp 115 10530 10620
intro 10621
= 7789 1
spec 95 0 2918
= 7791 1
subst 10625 5 1 2918 7795
mp 10623 10624 10626
intro 10627
intro 10628
gen 10629
gen 10630
mp 100 10622 10631
intro 10632
spec 89 1 2918
mp 3 10634 8146
intro 10635
gen 10636
mp 92 10633 10637
intro 10638
= 9613 1
spec 84 0 2918
mp 10640 10641 9617
intro 10642
gen 10643
mp 87 10639 10644
intro 10645
* 7715 5
= 10647 1
* 1 18
* 5 7715
= 10650 1
+ 8150 64
+ 10026 7627
= 10653 1
+ 70 64
+ 137 7627
= 10656 426
spec 66 1 2918
spec 65 5 10658
refl 10655
law 10660
subst 10657 64 59 10659 10661
= 10653 7628
spec 65 17 10658
refl 10652
law 10665
subst 10663 8150 70 10664 10666
subst 10654 10655 77 10662 10667
* 5 102
+ 10026 59
= 10669 10670
spec 74 1 2918
spec 73 17 10672
spec 10671 5 10673
subst 10651 10652 77 10668 10674
* 7715 1
* 1 7715
= 10676 10677
spec 66 18 2918
spec 10678 1 10679
subst 10648 10649 77 10675 10680
gen 10681
gen 10682
gen 10683
mp 81 10646 10684
intro 10685
* 17 9833
* 17 173
+ 69 10688
= 10687 10689
imp 72 10690
all 10691
* 5 9613
* 5 0
+ 59 10694
= 10693 10695
ind 72
* 17 7789
= 10698 1
= 69 1
+ 59 0
+ 69 0
= 10702 231
* 17 0
= 1 10704
mul0 5
law 10706
refl 10694
law 10708
subst 10705 10694 0 10707 10709
refl 10701
law 10711
subst 10703 0 10694 10710 10712
= 1 10702
add0 59
law 10715
subst 10714 10701 59 10716 10712
subst 10700 10701 10695 10713 10717
= 10698 70
refl 10693
law 10720
subst 10719 9613 1 9617 10721
subst 10699 59 10695 10718 10722
mp 10696 10697 10723
* 101 9847
= 10725 1
* 17 9
s 18
* 101 10728
= 10729 1
+ 68 17
* 101 18
+ 10732 101
= 10733 1
+ 71 17
+ 363 137
+ 10736 101
= 10737 1
+ 70 17
+ 69 10739
+ 137 101
+ 363 10741
= 10742 364
* 101 6
= 1 10744
mulS 17 1
law 10746
refl 10688
law 10748
subst 10745 10688 10739 10747 10749
refl 10740
law 10751
subst 10743 10739 10688 10750 10752
+ 10736 1
+ 363 426
= 10754 10755
+ 8206 1
+ 329 8
= 10757 10758
all 10759
spec 23 69 2918
spec 10760 70 10761
spec 10756 17 10762
subst 10738 10740 10689 10753 10763
= 10733 7747
refl 10731
law 10766
subst 10765 68 71 2918 10767
subst 10734 10735 10689 10764 10768
mulS 17 8
law 10770
subst 10730 10731 10689 10769 10771
= 10725 252
addS 5 1
law 10774
refl 10687
law 10776
subst 10773 9833 9 10775 10777
subst 10726 10727 10689 10772 10778
intro 10779
gen 10780
mp 10692 10724 10781
gen 10782
gen 10783
mp 75 10686 10784
intro 10785
* 5 173
* 173 5
= 10787 10788
imp 65 10789
all 10790
* 1 0
= 10792 48
ind 65
= 10694 1
= 1 8148
spec 49 1 2918
refl 48
law 10798
subst 10796 48 0 10797 10799
mul0 1
law 10801
subst 10795 0 48 10800 10802
mp 10793 10794 10803
= 416 1
+ 59 5
+ 69 17
= 10807 1
+ 64 5
* 6 17
= 1 10810
spec 62 1 2918
spec 61 5 10812
refl 10788
law 10814
subst 10811 10788 10809 10813 10815
= 10807 42
refl 10806
law 10818
subst 10817 59 64 2918 10819
subst 10808 10809 10788 10816 10820
mulS 5 1
law 10822
subst 10805 10806 10788 10821 10823
intro 10824
gen 10825
mp 10791 10804 10826
gen 10827
mp 67 10786 10828
intro 10829
* 6 173
+ 10787 173
= 10831 10832
imp 61 10833
all 10834
+ 10792 0
= 9341 10836
ind 61
= 9345 1
+ 10694 0
= 1 10840
add0 10792
law 10842
refl 10836
law 10844
subst 10841 10836 10792 10843 10845
= 1 10694
refl 10792
law 10848
subst 10847 10792 0 10802 10849
subst 8117 10792 10836 10846 10850
subst 10839 0 10836 10851 9349
mp 10837 10838 10852
* 148 6
= 10854 1
+ 915 148
= 10856 1
+ 60 6
+ 69 5
+ 10859 148
= 10860 1
+ 60 5
s 10862
+ 10859 17
s 10864
= 10865 1
+ 10806 1
s 10867
+ 10807 5
s 10869
= 10870 1
+ 10806 173
+ 10807 6
= 10873 9835
= 1 416
refl 10787
law 10876
subst 10875 10787 10806 10823 10877
refl 10872
law 10879
subst 10874 10806 10787 10878 10880
= 1 10873
addS 10806 1
law 10883
subst 10882 10872 10868 10884 10880
subst 10871 10872 10832 10881 10885
= 10865 173
+ 10859 1
+ 231 5
= 10888 10889
+ 7625 1
+ 364 5
= 10891 10892
all 10893
spec 29 59 2918
spec 10894 1 10895
spec 10890 5 10896
refl 10863
law 10898
subst 10887 10862 10867 10897 10899
subst 10866 10868 10832 10886 10900
addS 60 5
law 10902
subst 10861 10863 10832 10901 10903
= 10856 9839
subst 10905 58 60 2918 9475
subst 10857 10858 10832 10904 10906
mulS 6 1
law 10908
subst 10855 9473 10832 10907 10909
intro 10910
gen 10911
mp 10835 10853 10912
gen 10913
mp 63 10830 10914
intro 10915
* 51 173
= 10917 173
imp 56 10918
all 10919
* 51 0
= 10921 0
ind 56
mul0 51
law 10924
mp 10922 10923 10925
* 51 6
= 10927 1
+ 55 51
+ 444 51
= 10930 1
+ 55 0
s 10932
+ 444 0
s 10934
= 10935 1
s 55
= 445 173
refl 10937
law 10939
subst 10938 55 1 2918 10940
= 10935 173
add0 55
law 10943
refl 10933
law 10945
subst 10942 10932 55 10944 10946
subst 10936 10937 173 10941 10947
addS 55 0
law 10949
subst 10931 10933 173 10948 10950
mulS 51 1
law 10952
subst 10928 10929 173 10951 10953
intro 10954
gen 10955
mp 10920 10926 10956
mp 57 10916 10957
intro 10958
* 5 51
= 10960 1
+ 10792 1
+ 10694 5
= 10963 1
= 10963 13
refl 10962
law 10966
subst 10965 10792 0 10802 10967
subst 10964 2 1 8146 10968
mulS 1 0
law 10970
subst 10961 10962 1 10969 10971
gen 10972
mp 54 10959 10973
intro 10974
* 0 173
= 10976 0
imp 49 10977
all 10978
* 0 0
= 10980 0
ind 49
mul0 0
law 10983
mp 10981 10982 10984
* 0 6
= 10986 1
+ 48 0
+ 8148 0
= 10989 1
add0 48
law 10991
subst 10990 48 0 2918 10992
mulS 0 1
law 10994
subst 10987 10988 0 10993 10995
intro 10996
gen 10997
mp 10979 10985 10998
mp 50 10975 10999
intro 11000
= 102 25
= 101 17
imp 11002 11003
= 117 8
imp 11005 8221
all 11006
spec 40 17 2918
spec 11007 5 11008
spec 11004 1 11009
= 124 1
= 9923 1
spec 14 5 9609
subst 11012 13 8 11013 2918
subst 11011 42 8 11014 9964
mp 36 11010 11015
intro 11016
gen 11017
gen 11018
gen 11019
mp 47 11001 11020
intro 11021
+ 17 173
= 11023 9833
imp 11024 37
imp 38 11025
all 11026
= 7789 9613
imp 11028 93
ind 38
subst 10625 9613 1 9617 2918
subst 346 7789 1 11031 9854
intro 11032
mp 11029 11030 11033
= 9919 9
inj 25 8
law 11036
+ 101 6
= 11038 1
subst 11039 9833 9 10775 2918
= 1 11038
addS 17 1
law 11042
refl 11023
law 11044
subst 11041 11023 9919 11043 11045
subst 9921 11023 9 11040 11046
mp 11035 11037 11047
mp 36 2918 11048
intro 11049
intro 11050
gen 11051
mp 11027 11034 11052
gen 11053
gen 11054
mp 41 11022 11055
intro 11056
+ 101 18
= 11058 1
+ 7715 5
= 11060 1
+ 10438 1
+ 17 101
+ 11063 1
+ 17 102
= 11064 11065
spec 10416 17 10417
spec 11066 1 11067
= 11060 13
spec 7748 5 7749
refl 19
law 11071
subst 11069 18 10438 11070 11072
subst 11061 11062 31 11068 11073
= 1 11060
+ 7715 1
+ 101 25
= 11076 11077
= 10549 10459
all 11079
spec 23 17 2918
spec 11080 5 11081
spec 11078 1 11082
subst 11075 19 20 11083 11072
subst 11059 19 31 11074 11084
gen 11085
gen 11086
gen 11087
mp 35 11057 11088
intro 11089
+ 17 13
+ 124 17
= 1 11092
spec 11080 1 11081
spec 10415 5 11094
refl 26
law 11096
subst 11093 26 11091 11095 11097
= 11058 102
refl 20
law 11100
subst 11099 8 13 9862 11101
subst 11059 11091 26 11098 11102
subst 11061 20 26 11103 11083
gen 11104
gen 11105
gen 11106
mp 30 11090 11107
intro 11108
+ 18 173
+ 17 9833
= 11110 11111
imp 21 11112
all 11113
+ 8 0
+ 5 9613
= 11115 11116
ind 21
+ 18 0
= 11119 1
= 18 25
= 1 7789
refl 9613
law 11123
subst 11122 9613 1 9617 11124
refl 8
law 11126
subst 11121 1 9613 11125 11127
add0 8
law 11129
subst 11120 8 11116 11128 11130
mp 11117 11118 11131
+ 7715 6
= 11133 1
s 19
s 11060
= 11136 1
s 20
s 11058
= 11139 1
+ 17 9
+ 101 10728
= 11142 102
= 1 9847
subst 11144 9833 9 10775 9893
refl 11141
law 11146
subst 11143 9 9833 11145 11147
= 1 11142
addS 17 8
law 11150
subst 11149 11141 11138 11151 11147
subst 11140 11141 11111 11148 11152
= 11136 173
refl 11135
law 11155
subst 11154 19 20 2918 11156
subst 11137 11138 11111 11153 11157
addS 18 1
law 11159
subst 11134 11135 11111 11158 11160
intro 11161
gen 11162
mp 11114 11132 11163
gen 11164
gen 11165
mp 24 11109 11166
intro 11167
+ 173 5
= 9833 11169
imp 14 11170
all 11171
= 9613 2
ind 14
+ 0 5
= 1 11175
refl 2
law 11177
subst 11176 2 1 8146 11178
subst 10623 1 2 11179 9617
mp 11173 11174 11180
= 10728 1
s 13
+ 6 17
= 1 11184
spec 11 1 2918
spec 10 5 11186
refl 11169
law 11188
subst 11185 11169 11183 11187 11189
= 10728 173
refl 9
law 11192
subst 11191 8 13 2918 11193
subst 11182 11183 11169 11190 11194
subst 9848 9 11169 11195 10775
intro 11196
gen 11197
mp 11172 11181 11198
gen 11199
mp 16 11168 11200
intro 11201
+ 6 173
s 9833
= 11203 11204
imp 10 11205
all 11206
+ 173 0
= 11208 9614
ind 10
+ 6 0
= 11211 1
subst 9786 1 9613 11125 9809
add0 173
law 11214
subst 11212 173 9614 11213 11215
mp 11209 11210 11216
+ 148 6
= 11218 1
s 7
s 9849
= 11221 1
s 9
s 10728
= 11224 173
refl 11223
law 11226
subst 11225 9 9833 11145 11227
= 11221 173
refl 11220
law 11230
subst 11229 7 9 2918 11231
subst 11222 11223 11204 11228 11232
addS 6 1
law 11234
subst 11219 11220 11204 11233 11235
intro 11236
gen 11237
mp 11207 11217 11238
gen 11239
mp 12 11202 11240
intro 11241
+ 0 173
= 11243 173
imp 3 11244
all 11245
+ 0 0
= 11247 0
ind 3
add0 0
law 11250
mp 11248 11249 11251
+ 0 6
= 11253 1
s 2
s 11175
= 11256 173
refl 11255
law 11258
subst 11257 2 1 2918 11259
addS 0 1
law 11261
subst 11254 11255 173 11260 11262
intro 11263
gen 11264
mp 11246 11252 11265
mp 4 11242 11266"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n5) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n5) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n5)))) → False)) → False) → ((∀ n9 : Nat, ((((((∀ n10 : Nat, (((n5 + n10) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → (((((n0 = 0) → (n7 = 0)) → (((((∀ n10 : Nat, (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * n5)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n10 * n9) = n0) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n5) → False)) → False) → (((n0 = 0) → False) → (((∀ n10 : Nat, (((n5 * n10) = n9) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = n5) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n5) → False)) → False) → (((n9 = (Nat.succ 0)) → False) → (n9 = n5)))) → False)) → False) → False) → (n7 = 0)) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n7) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * n5)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n6 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n9 : Nat, ((n3 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (n0 + n5))) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (Nat.succ (n0 + n5))) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ (n0 + n5)))))) → False)) → False) → (n7 = (n6 * (Nat.succ (n0 + n5))))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (n0 + n5))) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (Nat.succ (n0 + n5))) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ (n0 + n5)))))) → False)) → False) → False) → (n7 = n6)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n4) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = (Nat.succ n4)) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4))))) → False)) → False) → (n6 = (n5 * (Nat.succ n4)))) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = (Nat.succ n4)) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4))))) → False)) → False) → False) → (n6 = n5)) → False)) → False))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4)))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n5) = n4) → False)) → False)))) → ((((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n1 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((Nat.succ (Nat.succ (Nat.succ 0))) * n1) + n4) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n4) = n0) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n0 + n4) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n0 + n4) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n6) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n6) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n6)))) → False)) → False) → ((∀ n10 : Nat, ((((((∀ n11 : Nat, (((n6 + n11) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → (((((n2 = 0) → (n8 = 0)) → (((((∀ n11 : Nat, (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (n15 * n6)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n11 * n10) = n2) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n6) → False)) → False) → (((n2 = 0) → False) → (((∀ n11 : Nat, (((n6 * n11) = n10) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = n6) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((n10 * n11) = n6) → False)) → False) → (((n10 = (Nat.succ 0)) → False) → (n10 = n6)))) → False)) → False) → False) → (n8 = 0)) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n6)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n8) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n7 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n10 : Nat, ((n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((n1 * n1) + n11) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n11) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n11) = n0) → False)) → False) → (n3 = 0)) → ((((∀ n11 : Nat, (((n0 + n11) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n0 + n11) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n0) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n3) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * ((Nat.succ (Nat.succ 0)) * n0))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * ((Nat.succ (Nat.succ 0)) * n0)))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n4) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n11 : Nat, ((n5 = ((n11 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) → False)) → False) → (((∀ n11 : Nat, ((n5 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n7)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ n2)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n6))) → False)) → False) → (((∀ n13 : Nat, ((n5 = ((n13 * (Nat.succ ((Nat.succ n11) * n6))) + n12)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = n11) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((n15 * n16) = n11) → False)) → False) → (((n15 = (Nat.succ 0)) → False) → (n15 = n11)))) → False)) → False) → ((∀ n15 : Nat, ((((((∀ n16 : Nat, (((n11 + n16) = (Nat.succ 0)) → False)) → False) → (n13 = 0)) → (((((n3 = 0) → (n13 = 0)) → (((((∀ n16 : Nat, (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ (n20 * n11)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * n11))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n16 * n15) = n3) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = n11) → False)) → False) → (((n3 = 0) → False) → (((∀ n16 : Nat, (((n11 * n16) = n15) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = n11) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((n15 * n16) = n11) → False)) → False) → (((n15 = (Nat.succ 0)) → False) → (n15 = n11)))) → False)) → False) → False) → (n13 = 0)) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n13) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * n11)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * n11))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n13) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n13) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n12 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n6))) → False)) → False) → (((∀ n15 : Nat, ((n5 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n6))) + (n12 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n11 : Nat, ((n8 = ((n11 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n11 : Nat, ((n8 = ((n11 * (Nat.succ ((Nat.succ n2) * n9))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n9))) → False)) → False) → (((∀ n14 : Nat, ((n8 = ((n14 * (Nat.succ ((Nat.succ n11) * n9))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n9))) → False)) → False) → (((∀ n14 : Nat, ((n8 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n9))) + n13)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ n11)) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((n14 * n15) = (Nat.succ n11)) → False)) → False) → (((n14 = (Nat.succ 0)) → False) → (n14 = (Nat.succ n11))))) → False)) → False) → (n13 = (n12 * (Nat.succ n11)))) → (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ n11)) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((n14 * n15) = (Nat.succ n11)) → False)) → False) → (((n14 = (Nat.succ 0)) → False) → (n14 = (Nat.succ n11))))) → False)) → False) → False) → (n13 = n12)) → False)) → False))))))) → ((∀ n11 : Nat, (((n7 + n11) = (n4 * n10)) → False)) → False)))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n5) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (Nat.succ n5)) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5))))) → False)) → False) → (n7 = (n6 * (Nat.succ n5)))) → (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = (Nat.succ n5)) → False)) → False) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5))))) → False)) → False) → False) → (n7 = n6)) → False)) → False))))))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n6) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6)))) → False)) → False) → (((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n6) → False)) → False) → ((∀ n7 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n7) = n6) → False)) → False)))) → (((((∀ n6 : Nat, ((((n1 * n1) + n6) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n2 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + n6) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = n0) → False)) → False) → (n3 = 0)) → ((((∀ n6 : Nat, (((n0 + n6) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n0 + n6) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n3) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * ((Nat.succ (Nat.succ 0)) * n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * ((Nat.succ (Nat.succ 0)) * n0)))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n3 + n6) = (n4 * n5)) → False)) → False)))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (∃ n7 : Nat, (∃ n8 : Nat, (((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n5)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n5)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n5))))) → (∃ n9 : Nat, (((∃ n10 : Nat, ((n5 + n10) = (Nat.succ 0))) → (n7 = 0)) ∧ (((n0 = 0) → (n7 = 0)) ∧ ((∃ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * n5)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * n5))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ ((n10 * n9) = n0))) ∧ ((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n5)) → (((n0 = 0) → False) → ((∃ n10 : Nat, ((n5 * n10) = n9)) → False)))))))) ∧ ((((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = n5)) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n5)) → (((n9 = (Nat.succ 0)) → False) → (n9 = n5))))) → False) → (n7 = 0))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n7)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * n5)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * n5))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n7) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n7) * n10))) + n8)))))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n6 * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n9 : Nat, (n3 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n8)))))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))) ∧ (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (n0 + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (Nat.succ (n0 + n5)))) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ (n0 + n5))))))) → (n7 = (n6 * (Nat.succ (n0 + n5))))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ (n0 + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (Nat.succ (n0 + n5)))) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ (n0 + n5))))))) → False) → (n7 = n6)))))))))))))))) ∧ (∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ (((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))) ∧ (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n4) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = (Nat.succ n4))) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4)))))) → (n6 = (n5 * (Nat.succ n4)))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ n4))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = (Nat.succ n4))) → (((n7 = (Nat.succ 0)) → False) → (n7 = (Nat.succ n4)))))) → False) → (n6 = n5))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n0)) → ((∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n4)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n4))))) → ((∃ n5 : Nat, (((Nat.succ n0) + n5) = n4)) → (∃ n5 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n5) = n4))))) → (((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n1 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ ((((Nat.succ (Nat.succ (Nat.succ 0))) * n1) + n4) = ((Nat.succ (Nat.succ 0)) * n0)))))) → ((((∃ n4 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n4) = n0)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n0 + n4) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (∃ n8 : Nat, (∃ n9 : Nat, (((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n6)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n6)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n6))))) → (∃ n10 : Nat, (((∃ n11 : Nat, ((n6 + n11) = (Nat.succ 0))) → (n8 = 0)) ∧ (((n2 = 0) → (n8 = 0)) ∧ ((∃ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ (n15 * n6)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 * n6))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ ((n11 * n10) = n2))) ∧ ((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n6)) → (((n2 = 0) → False) → ((∃ n11 : Nat, ((n6 * n11) = n10)) → False)))))))) ∧ ((((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = n6)) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, ((n10 * n11) = n6)) → (((n10 = (Nat.succ 0)) → False) → (n10 = n6))))) → False) → (n8 = 0))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n6)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n6))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n8) * n11))) + n9)))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n7 * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n10 : Nat, (n4 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n9))))))))))))))))) → (n2 = n3)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n0)) → (((∃ n11 : Nat, (((n1 * n1) + n11) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n11 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n11) = ((Nat.succ n1) * (Nat.succ n1))))) → ((((∃ n11 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n11) = n0)) → (n3 = 0)) ∧ ((∃ n11 : Nat, ((n0 + n11) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n0 + n11) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n0)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n3) = n12))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * ((Nat.succ (Nat.succ 0)) * n0))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * ((Nat.succ (Nat.succ 0)) * n0)))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n4) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n4)))))))) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n11 : Nat, (n5 = ((n11 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6)))) ∧ (∃ n11 : Nat, (n5 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n7)))) → ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ n2))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n6)))) ∧ (∃ n13 : Nat, (n5 = ((n13 * (Nat.succ ((Nat.succ n11) * n6))) + n12)))) → (∃ n13 : Nat, (∃ n14 : Nat, (((((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = n11)) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, ((n15 * n16) = n11)) → (((n15 = (Nat.succ 0)) → False) → (n15 = n11))))) → (∃ n15 : Nat, (((∃ n16 : Nat, ((n11 + n16) = (Nat.succ 0))) → (n13 = 0)) ∧ (((n3 = 0) → (n13 = 0)) ∧ ((∃ n16 : Nat, ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ (n20 * n11)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * n11))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ ((n16 * n15) = n3))) ∧ ((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = n11)) → (((n3 = 0) → False) → ((∃ n16 : Nat, ((n11 * n16) = n15)) → False)))))))) ∧ ((((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = n11)) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, ((n15 * n16) = n11)) → (((n15 = (Nat.succ 0)) → False) → (n15 = n11))))) → False) → (n13 = 0))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n13)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * n11)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * n11))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n13) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n13) * n16))) + n14)))))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n12 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n6)))) ∧ (∃ n15 : Nat, (n5 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n6))) + (n12 * n14))))))))))))) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n11 : Nat, (n8 = ((n11 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n11 : Nat, (n8 = ((n11 * (Nat.succ ((Nat.succ n2) * n9))) + n10)))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n9)))) ∧ (∃ n14 : Nat, (n8 = ((n14 * (Nat.succ ((Nat.succ n11) * n9))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n9)))) ∧ (∃ n14 : Nat, (n8 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n9))) + n13)))) → ((((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ n11))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, ((n14 * n15) = (Nat.succ n11))) → (((n14 = (Nat.succ 0)) → False) → (n14 = (Nat.succ n11)))))) → (n13 = (n12 * (Nat.succ n11)))) ∧ ((((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ n11))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, ((n14 * n15) = (Nat.succ n11))) → (((n14 = (Nat.succ 0)) → False) → (n14 = (Nat.succ n11)))))) → False) → (n13 = n12))))))))) → (∃ n11 : Nat, ((n7 + n11) = (n4 * n10)))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) → (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + (Nat.succ 0))))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ n2) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ n2) * n1))) + n3)))) → ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n5) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n5) * n1))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n1))) + n7)))) → ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (Nat.succ n5))) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5)))))) → (n7 = (n6 * (Nat.succ n5)))) ∧ ((((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ n5))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = (Nat.succ n5))) → (((n8 = (Nat.succ 0)) → False) → (n8 = (Nat.succ n5)))))) → False) → (n7 = n6))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n6) = n0)) → ((∀ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n6)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n6)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n6))))) → ((∃ n7 : Nat, (((Nat.succ n0) + n7) = n6)) → (∃ n7 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n7) = n6))))) → (((∃ n6 : Nat, (((n1 * n1) + n6) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n6 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = ((Nat.succ n1) * (Nat.succ n1))))) → (((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ ((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + n6) = ((Nat.succ (Nat.succ 0)) * n0)))))) → ((((∃ n6 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = n0)) → (n3 = 0)) ∧ ((∃ n6 : Nat, ((n0 + n6) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n0 + n6) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n3) = n7))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * ((Nat.succ (Nat.succ 0)) * n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * ((Nat.succ (Nat.succ 0)) * n0)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) → (∃ n6 : Nat, ((n3 + n6) = (n4 * n5)))))))))))))))))))) :=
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
