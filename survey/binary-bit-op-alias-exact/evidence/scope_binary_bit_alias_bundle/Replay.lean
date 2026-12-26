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
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n7
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
imp 102 9
all 103
imp 104 9
all 105
all 106
v n12
= 24 108
imp 109 9
all 110
imp 111 9
* 5 2
s 113
+ 114 3
= 115 55
imp 116 9
all 117
imp 118 9
+ 60 113
= 39 120
imp 121 9
all 122
imp 123 9
imp 124 9
imp 119 125
imp 126 9
imp 48 127
imp 112 128
all 129
all 130
v n9
s 132
+ 133 3
v n10
s 135
* 136 5
s 137
= 134 138
imp 139 9
all 140
imp 141 9
* 3 138
+ 143 132
= 13 144
imp 145 9
all 146
imp 147 9
imp 148 9
imp 142 149
imp 150 9
imp 151 9
imp 131 152
imp 153 9
imp 154 9
imp 22 155
imp 156 9
imp 157 9
all 158
imp 159 9
imp 160 9
all 161
imp 162 9
= 25 0
v n5
= 165 0
imp 164 166
+ 1 3
= 168 49
imp 169 9
all 170
imp 171 9
v n8
= 31 173
imp 174 9
all 175
imp 176 9
* 49 25
+ 178 3
= 179 108
imp 180 9
imp 177 181
imp 182 9
imp 183 9
all 184
imp 185 9
imp 172 186
imp 187 9
imp 167 188
imp 189 9
= 39 0
imp 164 191
* 49 165
+ 193 3
v n11
= 194 195
imp 196 9
imp 177 197
imp 198 9
imp 199 9
all 200
imp 201 9
imp 172 202
imp 203 9
imp 192 204
imp 205 9
= 32 0
imp 164 207
* 49 39
+ 209 3
= 210 135
imp 211 9
imp 177 212
imp 213 9
imp 214 9
all 215
imp 216 9
imp 172 217
imp 218 9
imp 208 219
imp 220 9
= 2 0
= 13 165
imp 222 223
= 168 2
imp 225 9
all 226
imp 227 9
= 74 2
imp 229 9
all 230
imp 231 9
* 2 3
+ 233 32
= 234 25
imp 235 9
all 236
imp 237 9
imp 238 9
imp 232 239
imp 240 9
imp 228 241
imp 242 9
imp 224 243
imp 244 9
= 5 39
imp 222 246
= 24 2
imp 248 9
all 249
imp 250 9
+ 233 13
= 252 165
imp 253 9
all 254
imp 255 9
imp 256 9
imp 251 257
imp 258 9
imp 228 259
imp 260 9
imp 247 261
imp 262 9
= 3 32
imp 222 264
= 31 2
imp 266 9
all 267
imp 268 9
+ 233 5
= 270 39
imp 271 9
all 272
imp 273 9
imp 274 9
imp 269 275
imp 276 9
imp 228 277
imp 278 9
imp 265 279
imp 280 9
v n14
* 282 5
= 3 283
imp 166 284
v n13
* 286 13
= 3 287
imp 191 288
imp 166 9
imp 191 9
= 13 0
= 5 0
v n15
= 3 294
imp 293 295
imp 292 296
imp 291 297
imp 290 298
= 5 1
= 3 282
imp 300 301
imp 292 302
imp 291 303
imp 290 304
= 13 1
= 3 286
imp 293 307
imp 306 308
imp 291 309
imp 290 310
= 3 108
imp 300 312
imp 306 313
imp 291 314
imp 290 315
imp 316 9
imp 311 317
imp 318 9
imp 319 9
imp 305 320
imp 321 9
imp 322 9
imp 299 323
imp 324 9
imp 325 9
imp 289 326
imp 327 9
imp 328 9
imp 285 329
imp 330 9
imp 281 331
imp 263 332
imp 245 333
imp 221 334
imp 206 335
imp 190 336
imp 163 337
all 338
all 339
all 340
all 341
all 342
all 343
all 344
all 345
= 210 132
imp 347 9
imp 177 348
imp 349 9
imp 350 9
all 351
imp 352 9
imp 172 353
imp 354 9
imp 208 355
imp 356 9
imp 357 334
imp 206 358
imp 190 359
imp 163 360
all 361
all 362
all 363
all 364
all 365
all 366
all 367
all 368
= 5 3
imp 369 370
imp 346 371
all 372
all 373
all 374
all 375
all 376
all 377
all 378
all 379
+ 233 0
+ 3 3
= 381 382
imp 383 9
imp 228 384
imp 385 9
all 386
= 4 2
imp 388 9
all 389
imp 390 9
+ 233 1
+ 382 1
= 392 393
imp 394 9
imp 391 395
imp 396 9
all 397
imp 398 9
imp 387 399
imp 400 9
imp 401 9
imp 380 402
imp 403 9
imp 404 9
imp 107 405
imp 406 9"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
+ 69 1
= 894 112
imp 895 89
imp 480 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 302 904
all 905
all 906
= 17 0
= 5 0
imp 908 909
= 7 127
imp 911 89
all 912
imp 913 89
+ 406 1
= 915 127
imp 916 89
imp 914 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 550 922
imp 923 89
imp 910 924
imp 925 89
imp 898 926
all 927
all 928
all 929
all 930
imp 909 191
imp 298 901
imp 933 89
imp 932 934
imp 935 89
imp 936 89
all 937
imp 938 89
all 939
all 940
= 1 112
imp 908 942
+ 311 5
= 944 127
imp 945 89
all 946
imp 947 89
imp 948 89
imp 480 949
imp 950 89
imp 550 951
imp 952 89
imp 943 953
imp 954 89
imp 898 955
all 956
all 957
all 958
all 959
= 1 17
imp 909 961
+ 70 5
= 963 112
imp 964 89
all 965
imp 966 89
imp 967 89
imp 436 968
imp 969 89
imp 298 970
imp 971 89
imp 962 972
imp 973 89
imp 974 89
all 975
imp 976 89
all 977
all 978
= 722 252
imp 980 89
all 981
imp 982 89
* 127 112
+ 984 17
= 985 252
imp 986 89
imp 983 987
imp 988 89
= 7 252
imp 990 89
all 991
imp 992 89
* 127 5
+ 994 1
= 995 252
imp 996 89
imp 993 997
imp 998 89
= 112 5
= 17 1
imp 1001 89
imp 1000 1002
imp 1003 89
imp 999 1004
imp 989 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
imp 955 898
imp 926 1013
imp 550 1014
all 1015
all 1016
all 1017
all 1018
imp 955 895
imp 926 1020
all 1021
all 1022
all 1023
all 1024
= 619 112
imp 1026 89
all 1027
imp 1028 89
s 146
+ 1030 1
= 1031 148
imp 1032 89
all 1033
imp 1034 89
imp 108 1035
imp 298 1036
imp 1029 1037
all 1038
all 1039
all 1040
all 1041
all 896
imp 1043 89
imp 936 1044
all 1045
all 1046
all 1047
= 5 112
imp 908 1049
+ 311 17
= 1051 127
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 797 1056
imp 1057 89
imp 550 1058
imp 1059 89
imp 1050 1060
imp 1061 89
imp 955 104
imp 1062 1063
all 1064
all 1065
all 1066
all 1067
imp 908 191
+ 148 1
= 1070 127
imp 1071 89
imp 914 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 550 1077
imp 1078 89
imp 1069 1079
imp 1080 89
imp 1081 104
imp 926 1082
all 1083
all 1084
all 1085
all 1086
* 5 569
s 1088
+ 1089 1
= 1090 258
imp 1091 89
all 1092
imp 1093 89
+ 263 1088
= 127 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1094 1100
imp 1101 89
imp 251 1102
imp 236 1103
all 1104
all 1105
= 722 219
imp 1107 89
all 1108
imp 1109 89
+ 224 112
= 17 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
imp 1110 1116
imp 1117 89
imp 1118 89
imp 1106 1119
imp 1120 89
imp 1121 89
imp 232 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
= 1 51
imp 1130 1131
all 1132
all 1133
= 722 859
imp 1135 89
all 1136
imp 1137 89
+ 864 112
= 17 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 1138 1144
imp 1145 89
imp 1146 89
imp 853 1147
imp 1148 89
imp 1149 89
imp 232 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
= 169 576
imp 1159 89
all 1160
imp 1161 89
* 5 747
s 1163
+ 1164 1
= 1165 258
imp 1166 89
all 1167
imp 1168 89
+ 263 1163
= 127 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
imp 1169 1175
imp 1176 89
imp 251 1177
imp 1162 1178
all 1179
all 1180
* 620 5
s 1182
= 722 1183
imp 1184 89
all 1185
imp 1186 89
* 1 1183
+ 1188 112
= 17 1189
imp 1190 89
all 1191
imp 1192 89
imp 1193 89
imp 1187 1194
imp 1195 89
imp 1196 89
imp 1181 1197
imp 1198 89
imp 1199 89
imp 232 1200
imp 1201 89
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
* 1 112
= 5 1209
imp 1210 89
imp 1208 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1158 1216
all 1217
all 1218
all 1219
= 619 1183
imp 1221 89
all 1222
imp 1223 89
+ 1188 127
= 17 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
imp 1224 1230
imp 1231 89
imp 1232 89
imp 1181 1233
imp 1234 89
imp 1235 89
imp 232 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1208 104
imp 1244 1245
all 1246
all 1247
all 1248
all 1249
* 5 780
s 1251
+ 1252 1
= 1253 258
imp 1254 89
all 1255
imp 1256 89
+ 263 1251
= 127 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 1257 1263
imp 1264 89
imp 251 1265
imp 740 1266
all 1267
all 1268
imp 1269 834
imp 1270 89
imp 1271 89
imp 232 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
all 1278
imp 1279 89
+ 747 569
= 169 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 1266
all 1286
all 1287
* 252 112
s 1289
+ 1290 1
+ 569 127
s 1292
* 1293 5
s 1294
= 1291 1295
imp 1296 89
all 1297
imp 1298 89
* 1 1295
+ 1300 1289
= 17 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1299 1306
imp 1307 89
imp 1308 89
imp 1288 1309
imp 1310 89
imp 1311 89
imp 232 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1280 1320
all 1321
all 1322
imp 845 1323
all 1324
all 1325
all 1326
= 112 0
imp 1328 909
= 147 252
imp 1330 89
imp 993 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 417 1336
imp 1337 89
imp 1329 1338
imp 1339 89
= 1070 17
imp 1341 89
imp 914 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 550 1347
imp 1348 89
imp 1069 1349
imp 1350 89
= 406 0
imp 1352 191
= 289 984
imp 1354 89
all 1355
imp 1356 89
* 252 127
= 7 1358
imp 1359 89
all 1360
imp 1361 89
* 984 5
+ 1363 1
= 1364 252
imp 1365 89
imp 1362 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1357 1371
imp 1372 89
imp 1353 1373
imp 1374 89
imp 1351 1375
imp 1340 1376
imp 550 1377
imp 417 1378
all 1379
all 1380
all 1381
all 1382
all 1383
imp 845 302
all 1385
all 1386
imp 302 1387
all 1388
v n12
= 169 1390
imp 1391 89
all 1392
imp 1393 89
* 5 216
s 1395
+ 1396 1
= 1397 258
imp 1398 89
all 1399
imp 1400 89
+ 263 1395
= 127 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1401 1407
imp 1408 89
imp 251 1409
imp 1394 1410
all 1411
all 1412
s 747
+ 1414 1
v n10
s 1416
* 1417 5
s 1418
= 1415 1419
imp 1420 89
all 1421
imp 1422 89
* 1 1419
+ 1424 747
= 17 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1423 1430
imp 1431 89
imp 1432 89
imp 1413 1433
imp 1434 89
imp 1435 89
imp 232 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
= 252 0
= 127 0
imp 1445 1446
= 289 569
imp 1448 89
all 1449
imp 1450 89
= 7 576
imp 1452 89
all 1453
imp 1454 89
* 569 252
+ 1456 1
= 1457 780
imp 1458 89
imp 1455 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1451 1464
imp 1465 89
imp 1447 1466
imp 1467 89
v n11
= 169 1469
imp 1470 89
all 1471
imp 1472 89
imp 1473 1410
all 1474
all 1475
+ 846 1
s 780
* 1478 5
s 1479
= 1477 1480
imp 1481 89
all 1482
imp 1483 89
* 1 1480
+ 1485 569
= 17 1486
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
imp 1484 1491
imp 1492 89
imp 1493 89
imp 1476 1494
imp 1495 89
imp 1496 89
imp 232 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1328 908
+ 984 1
= 1507 252
imp 1508 89
imp 993 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 417 1514
imp 1515 89
imp 1506 1516
imp 1517 89
+ 1390 1469
= 169 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 1410
all 1524
all 1525
+ 1416 780
s 1527
* 1528 5
s 1529
= 619 1530
imp 1531 89
all 1532
imp 1533 89
* 1 1530
+ 1535 127
= 17 1536
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
imp 1534 1541
imp 1542 89
imp 1543 89
imp 1526 1544
imp 1545 89
imp 1546 89
imp 232 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
= 894 780
imp 1556 89
imp 480 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 298 1562
imp 1563 89
imp 932 1564
imp 1565 89
imp 1566 1001
imp 1555 1567
imp 1518 1568
imp 1505 1569
imp 1468 1570
imp 1444 1571
all 1572
all 1573
all 1574
all 1575
all 1576
all 1577
all 1578
all 1579
all 1580
= 169 747
imp 1582 89
all 1583
imp 1584 89
imp 1585 1410
all 1586
all 1587
+ 620 1
* 846 5
s 1590
= 1589 1591
imp 1592 89
all 1593
imp 1594 89
* 1 1591
+ 1596 252
= 17 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1595 1602
imp 1603 89
imp 1604 89
imp 1588 1605
imp 1606 89
imp 1607 89
imp 232 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
= 915 569
imp 1617 89
imp 914 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 550 1623
imp 1624 89
imp 910 1625
imp 1626 89
= 1070 252
imp 1628 89
imp 914 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 550 1634
imp 1635 89
imp 1069 1636
imp 1637 89
v n15
+ 1639 1469
= 169 1640
imp 1641 89
all 1642
imp 1643 89
imp 1644 1410
all 1645
all 1646
v n13
+ 1648 780
s 1649
* 1650 5
s 1651
= 1415 1652
imp 1653 89
all 1654
imp 1655 89
* 1 1652
+ 1657 747
= 17 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 1656 1663
imp 1664 89
imp 1665 89
imp 1647 1666
imp 1667 89
imp 1668 89
imp 232 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
= 1457 1648
imp 1678 89
imp 1455 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1451 1684
imp 1685 89
imp 1447 1686
imp 1687 89
= 216 0
= 112 127
imp 1689 1690
= 289 216
imp 1692 89
all 1693
imp 1694 89
= 619 216
imp 1696 89
all 1697
imp 1698 89
* 216 1
+ 1700 127
= 1701 252
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1699 1706
imp 1707 89
imp 1695 1708
imp 1709 89
imp 1691 1710
imp 1711 89
= 1589 1652
imp 1713 89
all 1714
imp 1715 89
+ 1657 252
= 17 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1716 1722
imp 1723 89
imp 1724 89
imp 1647 1725
imp 1726 89
imp 1727 89
imp 232 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
= 915 1390
imp 1737 89
imp 914 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 550 1743
imp 1744 89
imp 910 1745
imp 1746 89
= 1 5
imp 1689 1748
= 7 216
imp 1750 89
all 1751
imp 1752 89
+ 1700 5
= 1754 17
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 1753 1759
imp 1760 89
imp 1695 1761
imp 1762 89
imp 1749 1763
imp 1764 89
= 112 1
imp 1765 1766
imp 1747 1767
imp 1736 1768
imp 1712 1769
imp 1688 1770
imp 1677 1771
all 1772
all 1773
all 1774
all 1775
all 1776
all 1777
all 1778
= 1415 1480
imp 1780 89
all 1781
imp 1782 89
+ 1485 747
= 17 1784
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1783 1789
imp 1790 89
imp 1791 89
imp 1476 1792
imp 1793 89
imp 1794 89
imp 232 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
= 1589 1480
imp 1804 89
all 1805
imp 1806 89
+ 1485 252
= 17 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1807 1813
imp 1814 89
imp 1815 89
imp 1476 1816
imp 1817 89
imp 1818 89
imp 232 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
= 915 747
imp 1828 89
imp 914 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 550 1834
imp 1835 89
imp 910 1836
imp 1837 89
imp 1838 1767
imp 1827 1839
imp 1712 1840
imp 1468 1841
imp 1803 1842
all 1843
all 1844
all 1845
all 1846
all 1847
all 1848
all 1849
imp 1779 1850
imp 1638 1851
imp 1627 1852
imp 1616 1853
all 1854
all 1855
all 1856
all 1857
all 1858
all 1859
= 169 51
imp 1861 89
all 1862
imp 1863 89
imp 1864 272
all 1865
all 1866
* 216 5
s 1868
= 722 1869
imp 1870 89
all 1871
imp 1872 89
* 1 1869
+ 1874 112
= 17 1875
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 1873 1880
imp 1881 89
imp 1882 89
imp 1867 1883
imp 1884 89
imp 1885 89
imp 232 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
all 1894
= 25 51
imp 1896 89
all 1897
imp 1898 89
= 0 0
imp 1899 1900
imp 191 1900
= 217 17
imp 1903 89
all 1904
imp 1905 89
imp 236 830
all 1907
all 1908
imp 1909 1119
imp 1910 89
imp 1911 89
imp 232 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
* 5 112
= 169 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 204 1926
imp 1927 89
imp 1928 89
imp 1920 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 302 1934
imp 1906 1935
imp 1936 89
imp 1902 1937
imp 1938 89
imp 1939 89
imp 1901 1940
imp 1941 89
imp 436 1942
all 1943
all 1944
= 217 112
imp 1946 89
all 1947
imp 1948 89
= 113 51
imp 1950 89
all 1951
imp 1952 89
imp 1953 191
imp 740 1178
all 1955
all 1956
imp 1957 834
imp 1958 89
imp 1959 89
imp 232 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
* 5 127
= 722 1969
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 337 1974
imp 1975 89
imp 1976 89
imp 1968 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 298 1982
imp 1949 1983
imp 1984 89
imp 932 1985
imp 1986 89
imp 1987 89
imp 1954 1988
imp 1989 89
imp 1990 1982
imp 298 1991
imp 1949 1992
all 1993
all 1994
all 1995
imp 186 89
imp 1997 204
all 1998
all 1999
= 217 127
imp 2001 89
all 2002
imp 2003 89
= 128 51
imp 2005 89
all 2006
imp 2007 89
imp 2008 909
imp 1162 1266
all 2010
all 2011
imp 2012 1197
imp 2013 89
imp 2014 89
imp 232 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
= 619 253
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 421 2028
imp 2029 89
imp 2030 89
imp 2023 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 550 2036
imp 2004 2037
imp 2038 89
imp 910 2039
imp 2040 89
imp 2041 89
imp 2009 2042
imp 2043 89
imp 1973 2044
imp 337 2045
imp 1968 2046
imp 550 2047
imp 2004 2048
all 2049
all 2050
all 2051
all 2052
imp 1953 909
imp 191 909
= 169 1969
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
imp 204 2060
imp 2061 89
imp 2062 89
imp 1208 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 302 2068
imp 1949 2069
imp 2070 89
imp 2055 2071
imp 2072 89
imp 2073 89
imp 2054 2074
imp 2075 89
imp 845 2076
imp 1949 2077
all 2078
all 2079
all 2080
= 217 5
imp 2082 89
all 2083
imp 2084 89
= 6 0
imp 2086 191
= 289 168
imp 2088 89
all 2089
imp 2090 89
= 8 356
imp 2092 89
all 2093
imp 2094 89
s 356
+ 2096 1
= 2097 1969
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 2095 2102
imp 2103 89
imp 2104 89
imp 1968 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2091 2110
imp 1949 2111
imp 2112 89
imp 2087 2113
imp 2114 89
imp 2115 89
imp 1954 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
all 2121
imp 2085 2122
all 2123
= 8 51
imp 2125 89
all 2126
imp 2127 89
imp 2128 1900
imp 1900 1900
= 289 0
imp 2131 89
all 2132
imp 2133 89
= 8 0
imp 2135 89
all 2136
imp 2137 89
* 5 17
= 289 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2138 2144
imp 2145 89
imp 2146 89
imp 1130 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2134 2152
imp 2085 2153
imp 2154 89
imp 2130 2155
imp 2156 89
imp 2157 89
imp 2129 2158
imp 2159 89
all 2160
imp 1899 1942
all 2162
all 2163
imp 1990 89
all 2165
imp 2166 89
all 2167
all 2168
imp 1689 1131
= 1754 51
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
imp 1753 2175
imp 2176 89
imp 1695 2177
imp 2178 89
imp 2170 2179
imp 2180 89
imp 2181 1131
all 2182
= 70 5
imp 2184 89
all 2185
imp 2186 89
imp 192 108
imp 2187 2188
all 2189
all 2190
imp 1585 1266
all 2192
all 2193
= 619 1591
imp 2195 89
all 2196
imp 2197 89
+ 1596 127
= 17 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2198 2204
imp 2205 89
imp 2206 89
imp 2194 2207
imp 2208 89
imp 2209 89
imp 232 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2023 2187
imp 2218 2219
imp 132 2220
all 2221
all 2222
all 2223
all 2224
all 2225
= 289 252
imp 2227 89
all 2228
imp 2229 89
imp 2023 108
imp 2218 2231
imp 132 2232
imp 2230 2233
all 2234
all 2235
all 2236
all 2237
all 2238
= 217 252
imp 2240 89
all 2241
imp 2242 89
+ 252 1
= 2244 51
imp 2245 89
all 2246
imp 2247 89
imp 2248 908
* 5 1416
s 2250
+ 2251 1
= 2252 258
imp 2253 89
all 2254
imp 2255 89
+ 263 2250
= 127 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2256 2262
imp 2263 89
imp 251 2264
imp 1585 2265
all 2266
all 2267
= 722 1591
imp 2269 89
all 2270
imp 2271 89
+ 1596 112
= 17 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
imp 2272 2278
imp 2279 89
imp 2280 89
imp 2268 2281
imp 2282 89
imp 2283 89
imp 232 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
= 8 252
imp 2293 89
all 2294
imp 2295 89
= 1589 1088
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
imp 2296 2301
imp 2302 89
imp 2303 89
imp 2292 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 417 2309
imp 2243 2310
imp 2311 89
imp 1506 2312
imp 2313 89
imp 2314 89
imp 2249 2315
imp 2316 89
= 722 17
imp 2318 89
all 2319
imp 2320 89
= 619 5
imp 2322 89
all 2323
imp 2324 89
imp 1280 2325
imp 2321 2326
imp 2317 2327
imp 417 2328
imp 2243 2329
all 2330
all 2331
all 2332
all 2333
all 2334
imp 421 432
imp 1280 2336
imp 2317 2337
imp 2243 2338
all 2339
all 2340
all 2341
all 2342
all 2343
imp 2243 2328
all 2345
all 2346
all 2347
all 2348
all 2349
s 133
+ 2351 1
= 2352 135
imp 2353 89
all 2354
imp 2355 89
imp 108 2356
imp 1029 2357
all 2358
all 2359
all 2360
all 2361
* 17 6
= 722 2363
imp 2364 89
all 2365
imp 2366 89
imp 936 2367
imp 298 2368
all 2369
all 2370
all 2371
all 1072
imp 2373 89
imp 204 2374
imp 2374 204
imp 2376 89
imp 2375 2377
imp 2378 89
imp 926 2379
imp 550 2380
all 2381
all 2382
all 2383
all 2384
imp 1280 421
imp 432 2386
imp 2317 2387
imp 417 2388
imp 2243 2389
all 2390
all 2391
all 2392
all 2393
all 2394
imp 2138 191
all 2396
imp 1990 191
imp 1953 2398
all 2399
all 2400
all 2401
all 2389
all 2403
all 2404
all 2405
all 2406
imp 909 89
= 217 51
imp 2409 89
all 2410
imp 2411 89
imp 2412 191
= 217 216
imp 2414 89
all 2415
imp 2416 89
imp 740 1410
all 2418
all 2419
imp 2420 834
imp 2421 89
imp 2422 89
imp 232 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
= 722 1395
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 337 2436
imp 2437 89
imp 2438 89
imp 2431 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 298 2444
imp 2417 2445
imp 2446 89
imp 932 2447
imp 2448 89
imp 2449 89
imp 2413 2450
imp 2451 89
= 915 252
imp 2453 89
imp 914 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 550 2459
imp 2460 89
imp 910 2461
imp 2462 89
imp 1765 1131
imp 2463 2464
imp 1616 2465
all 2466
all 2467
all 2468
imp 2452 2469
imp 2408 2470
all 2471
all 2472
imp 1765 191
imp 2463 2474
imp 1616 2475
all 2476
all 2477
all 2478
all 2479
imp 2480 191
all 2481
= 963 0
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 436 2487
imp 2488 89
imp 298 2489
imp 2490 89
imp 932 2491
imp 2492 89
imp 2493 191
all 2494
all 2495
= 894 0
imp 2497 89
imp 480 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 298 2503
imp 2504 89
imp 932 2505
imp 2506 89
imp 2507 191
all 2508
all 2509
= 1457 0
imp 2511 89
imp 1455 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 1451 2517
imp 2518 89
imp 1447 2519
imp 2520 89
imp 2521 1841
imp 1803 2522
all 2523
all 2524
all 2525
all 2526
all 2527
all 2528
all 2529
= 0 1
imp 2530 2531
all 2532
imp 1850 104
all 2534
all 2535
* 747 17
= 5 2537
imp 1445 2538
* 576 112
= 5 2540
imp 1446 2541
imp 1445 89
imp 1446 89
= 5 780
imp 908 2545
imp 1328 2546
imp 2544 2547
imp 2543 2548
= 17 51
= 5 747
imp 2550 2551
imp 1328 2552
imp 2544 2553
imp 2543 2554
= 112 51
= 5 576
imp 908 2557
imp 2556 2558
imp 2544 2559
imp 2543 2560
= 5 569
imp 2550 2562
imp 2556 2563
imp 2544 2564
imp 2543 2565
imp 2566 89
imp 2561 2567
imp 2568 89
imp 2569 89
imp 2555 2570
imp 2571 89
imp 2572 89
imp 2549 2573
imp 2574 89
imp 2575 89
imp 2542 2576
imp 2577 89
imp 2578 89
imp 2539 2579
imp 2580 89
= 1 2537
imp 1445 2582
= 1 2540
imp 1446 2584
= 1 780
imp 908 2586
imp 1328 2587
imp 2544 2588
imp 2543 2589
= 1 747
imp 2550 2591
imp 1328 2592
imp 2544 2593
imp 2543 2594
= 1 576
imp 908 2596
imp 2556 2597
imp 2544 2598
imp 2543 2599
= 1 569
imp 2550 2601
imp 2556 2602
imp 2544 2603
imp 2543 2604
imp 2605 89
imp 2600 2606
imp 2607 89
imp 2608 89
imp 2595 2609
imp 2610 89
imp 2611 89
imp 2590 2612
imp 2613 89
imp 2614 89
imp 2585 2615
imp 2616 89
imp 2617 89
imp 2583 2618
imp 2619 89
imp 2620 104
imp 2581 2621
imp 1953 2622
imp 2008 2623
all 2624
all 2625
all 2626
all 2627
all 2628
all 2629
all 2630
all 2631
all 2632
all 2633
+ 1478 1
= 2635 1419
imp 2636 89
all 2637
imp 2638 89
+ 1424 780
= 17 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 2639 2645
imp 2646 89
imp 2647 89
imp 1413 2648
imp 2649 89
imp 2650 89
imp 232 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
= 569 0
imp 2660 1445
= 289 576
imp 2662 89
all 2663
imp 2664 89
= 7 747
imp 2666 89
all 2667
imp 2668 89
* 576 569
+ 2670 1
= 2671 1390
imp 2672 89
imp 2669 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2665 2678
imp 2679 89
imp 2661 2680
imp 2681 89
imp 2660 1446
* 576 252
+ 2684 1
= 2685 1469
imp 2686 89
imp 2669 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2665 2692
imp 2693 89
imp 2683 2694
imp 2695 89
imp 2660 1328
* 576 127
+ 2698 1
= 2699 1416
imp 2700 89
imp 2669 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2665 2706
imp 2707 89
imp 2697 2708
imp 2709 89
= 17 252
imp 1689 2711
= 722 216
imp 2713 89
all 2714
imp 2715 89
+ 1700 112
= 2717 569
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 2716 2722
imp 2723 89
imp 1695 2724
imp 2725 89
imp 2712 2726
imp 2727 89
= 5 127
imp 1689 2729
= 169 216
imp 2731 89
all 2732
imp 2733 89
+ 1700 17
= 2735 252
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2734 2740
imp 2741 89
imp 1695 2742
imp 2743 89
imp 2730 2744
imp 2745 89
imp 1689 942
= 1754 127
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
imp 1753 2752
imp 2753 89
imp 1695 2754
imp 2755 89
imp 2747 2756
imp 2757 89
v n14
* 2759 5
= 1 2760
imp 1445 2761
* 1648 17
= 1 2763
imp 1446 2764
= 1 1639
imp 909 2766
imp 908 2767
imp 2544 2768
imp 2543 2769
= 5 51
= 1 2759
imp 2771 2772
imp 908 2773
imp 2544 2774
imp 2543 2775
= 1 1648
imp 909 2777
imp 2550 2778
imp 2544 2779
imp 2543 2780
= 1 1390
imp 2771 2782
imp 2550 2783
imp 2544 2784
imp 2543 2785
imp 2786 89
imp 2781 2787
imp 2788 89
imp 2789 89
imp 2776 2790
imp 2791 89
imp 2792 89
imp 2770 2793
imp 2794 89
imp 2795 89
imp 2765 2796
imp 2797 89
imp 2798 89
imp 2762 2799
imp 2800 89
imp 2758 2801
imp 2746 2802
imp 2728 2803
imp 2710 2804
imp 2696 2805
imp 2682 2806
imp 2659 2807
all 2808
all 2809
all 2810
all 2811
all 2812
all 2813
all 2814
all 2815
= 2699 780
imp 2817 89
imp 2669 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2665 2823
imp 2824 89
imp 2697 2825
imp 2826 89
imp 2827 2804
imp 2696 2828
imp 2682 2829
imp 2659 2830
all 2831
all 2832
all 2833
all 2834
all 2835
all 2836
all 2837
all 2838
imp 2839 104
imp 2816 2840
all 2841
all 2842
all 2843
all 2844
all 2845
all 2846
all 2847
all 2848
+ 1700 0
+ 1 1
= 2850 2851
imp 2852 89
imp 1695 2853
imp 2854 89
all 2855
+ 1700 51
+ 2851 51
= 2857 2858
imp 2859 89
imp 2417 2860
imp 2861 89
all 2862
imp 2863 89
imp 2856 2864
imp 2865 89
imp 2866 89
imp 2849 2867
imp 2868 89
hyp
mp 893 2870 2870
mp 2849 2870 2870
mp 2856 2870 2870
mp 2863 2873 2870
intro 2874
mp 2866 2872 2875
intro 2876
mp 2869 2871 2877
intro 2878
intro 2879
spec 92 216 2870
mp 2417 2870 2881
+ 1868 51
= 2883 1
+ 51 2851
+ 5 5
+ 2886 51
= 1 2887
= 2887 1
+ 1 289
+ 5 289
+ 51 8
= 2891 2892
spec 34 1 2870
spec 33 51 2894
spec 2893 1 2895
+ 1 51
+ 1 2897
+ 5 51
+ 5 2899
= 2900 8
spec 15 1 2870
spec 14 51 2902
refl 2898
law 2904
subst 2901 2897 289 2903 2905
+ 2886 1
+ 5 8
= 2907 2908
spec 23 1 2870
spec 22 1 2910
spec 2909 51 2911
subst 2889 2898 2890 2906 2912
subst 2889 2890 2885 2896 2913
refl 2858
law 2915
subst 2888 2858 2885 2914 2916
= 2883 2897
= 1868 1
+ 51 51
* 2920 1
* 2920 5
= 2922 1
+ 55 55
+ 218 218
= 2925 1
+ 1 55
+ 5 218
= 2928 8
spec 56 1 2870
refl 2927
law 2931
subst 2929 55 1 2930 2932
+ 1 218
= 2925 2934
refl 2924
law 2936
subst 2935 55 1 2930 2937
subst 2926 2927 2851 2933 2938
= 2921 2924
+ 51 5
* 2941 1
+ 55 59
= 2942 2943
all 2944
spec 80 51 2870
spec 2945 51 2946
spec 2940 1 2947
subst 2923 2924 2851 2939 2948
= 1868 64
= 1 2920
= 2920 1
+ 51 0
s 2953
= 2954 193
add0 51
law 2956
refl 2954
law 2958
subst 2955 2953 51 2957 2959
addS 51 0
law 2961
subst 2952 2954 216 2960 2962
refl 2920
law 2964
subst 2951 2920 216 2963 2965
refl 1700
law 2967
subst 2950 216 2920 2966 2968
subst 2919 2921 2851 2949 2969
refl 2857
law 2971
subst 2918 1700 2851 2970 2972
subst 2884 2858 2885 2914 2973
subst 2884 2885 2858 2917 2974
mp 2859 2882 2975
intro 2976
gen 2977
mp 2863 2880 2978
intro 2979
= 2920 216
spec 1693 51 2870
= 1 216
refl 216
law 2984
subst 2983 216 2920 2966 2985
mp 2981 2982 2986
intro 2987
mp 1695 2870 2988
+ 1868 0
= 2990 1
+ 2851 0
add0 2851
law 2993
+ 1 0
= 2990 2995
refl 2850
law 2997
subst 2996 1700 2851 2970 2998
subst 2991 2992 2851 2994 2999
mp 2852 2989 3000
intro 3001
gen 3002
mp 2856 2980 3003
intro 3004
= 1457 1416
imp 3006 89
imp 1455 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 1451 3012
imp 3013 89
imp 1447 3014
imp 3015 89
imp 3016 1841
imp 1803 3017
all 3018
all 3019
all 3020
all 3021
all 3022
all 3023
all 3024
imp 3025 1001
spec 2535 5 2870
spec 3026 1 3027
imp 2660 191
* 576 5
+ 3030 1
= 3031 1390
imp 3032 89
imp 2669 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 2665 3038
imp 3039 89
imp 3029 3040
imp 3041 89
imp 3042 89
all 3043
= 894 1648
imp 3045 89
imp 480 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 298 3051
imp 3052 89
imp 932 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
spec 940 1416 2870
spec 3058 252 3059
= 127 5
= 576 0
imp 3062 191
= 289 747
imp 3064 89
all 3065
imp 3066 89
= 7 780
imp 3068 89
all 3069
imp 3070 89
* 747 5
+ 3072 1
= 3073 1390
imp 3074 89
imp 3071 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 3067 3080
imp 3081 89
imp 3063 3082
imp 3083 89
imp 3084 89
all 3085
spec 3058 569 3059
= 252 17
imp 1689 961
= 1754 112
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 1753 3094
imp 3095 89
imp 1695 3096
imp 3097 89
imp 3089 3098
imp 3099 89
imp 3100 89
all 3101
imp 909 942
= 963 127
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 436 3108
imp 3109 89
imp 298 3110
imp 3111 89
imp 3103 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
spec 978 5 2870
spec 3117 216 3118
= 569 112
= 576 127
v n17
* 3122 1
= 127 3123
imp 1328 3124
v n16
* 3126 5
= 127 3127
imp 908 3128
imp 1328 89
imp 908 89
v n18
= 127 3132
imp 191 3133
imp 909 3134
imp 3131 3135
imp 3130 3136
= 127 3122
imp 1131 3138
imp 909 3139
imp 3131 3140
imp 3130 3141
= 127 3126
imp 191 3143
imp 2771 3144
imp 3131 3145
imp 3130 3146
= 127 1639
imp 1131 3148
imp 2771 3149
imp 3131 3150
imp 3130 3151
imp 3152 89
imp 3147 3153
imp 3154 89
imp 3155 89
imp 3142 3156
imp 3157 89
imp 3158 89
imp 3137 3159
imp 3160 89
imp 3161 89
imp 3129 3162
imp 3163 89
imp 3164 89
imp 3125 3165
imp 3166 89
= 576 3123
imp 1328 3168
= 576 3127
imp 908 3170
= 576 3132
imp 191 3172
imp 909 3173
imp 3131 3174
imp 3130 3175
= 576 3122
imp 1131 3177
imp 909 3178
imp 3131 3179
imp 3130 3180
= 576 3126
imp 191 3182
imp 2771 3183
imp 3131 3184
imp 3130 3185
= 576 1639
imp 1131 3187
imp 2771 3188
imp 3131 3189
imp 3130 3190
imp 3191 89
imp 3186 3192
imp 3193 89
imp 3194 89
imp 3181 3195
imp 3196 89
imp 3197 89
imp 3176 3198
imp 3199 89
imp 3200 89
imp 3171 3201
imp 3202 89
imp 3203 89
imp 3169 3204
imp 3205 89
* 3132 5
= 747 3207
imp 1446 3208
* 3122 17
= 747 3210
imp 1328 3211
v n19
= 747 3213
imp 909 3214
imp 908 3215
imp 3130 3216
imp 2544 3217
= 747 3132
imp 2771 3219
imp 908 3220
imp 3130 3221
imp 2544 3222
= 747 3122
imp 909 3224
imp 2550 3225
imp 3130 3226
imp 2544 3227
= 747 3126
imp 2771 3229
imp 2550 3230
imp 3130 3231
imp 2544 3232
imp 3233 89
imp 3228 3234
imp 3235 89
imp 3236 89
imp 3223 3237
imp 3238 89
imp 3239 89
imp 3218 3240
imp 3241 89
imp 3242 89
imp 3212 3243
imp 3244 89
imp 3245 89
imp 3209 3246
imp 3247 89
= 1 3207
imp 1446 3249
= 1 3210
imp 1328 3251
= 1 3213
imp 909 3253
imp 908 3254
imp 3130 3255
imp 2544 3256
= 1 3132
imp 2771 3258
imp 908 3259
imp 3130 3260
imp 2544 3261
= 1 3122
imp 909 3263
imp 2550 3264
imp 3130 3265
imp 2544 3266
= 1 3126
imp 2771 3268
imp 2550 3269
imp 3130 3270
imp 2544 3271
imp 3272 89
imp 3267 3273
imp 3274 89
imp 3275 89
imp 3262 3276
imp 3277 89
imp 3278 89
imp 3257 3279
imp 3280 89
imp 3281 89
imp 3252 3282
imp 3283 89
imp 3284 89
imp 3250 3285
imp 3286 89
= 747 1
imp 3287 3288
imp 3248 3289
imp 1899 3290
imp 1953 3291
* 3213 17
= 5 3293
imp 1445 3294
* 3132 112
= 5 3296
imp 1446 3297
v n20
= 5 3299
imp 908 3300
imp 1328 3301
imp 2544 3302
imp 2543 3303
= 5 3213
imp 2550 3305
imp 1328 3306
imp 2544 3307
imp 2543 3308
= 5 3132
imp 908 3310
imp 2556 3311
imp 2544 3312
imp 2543 3313
= 5 3122
imp 2550 3315
imp 2556 3316
imp 2544 3317
imp 2543 3318
imp 3319 89
imp 3314 3320
imp 3321 89
imp 3322 89
imp 3309 3323
imp 3324 89
imp 3325 89
imp 3304 3326
imp 3327 89
imp 3328 89
imp 3298 3329
imp 3330 89
imp 3331 89
imp 3295 3332
imp 3333 89
= 1 3293
imp 1445 3335
= 1 3296
imp 1446 3337
= 1 3299
imp 908 3339
imp 1328 3340
imp 2544 3341
imp 2543 3342
imp 2550 3253
imp 1328 3344
imp 2544 3345
imp 2543 3346
imp 908 3258
imp 2556 3348
imp 2544 3349
imp 2543 3350
imp 2550 3263
imp 2556 3352
imp 2544 3353
imp 2543 3354
imp 3355 89
imp 3351 3356
imp 3357 89
imp 3358 89
imp 3347 3359
imp 3360 89
imp 3361 89
imp 3343 3362
imp 3363 89
imp 3364 89
imp 3338 3365
imp 3366 89
imp 3367 89
imp 3336 3368
imp 3369 89
imp 3370 104
imp 3334 3371
imp 1953 3372
imp 2008 3373
all 3374
* 3299 17
= 5 3376
imp 2660 3377
* 3213 127
= 5 3379
imp 1445 3380
imp 2660 89
v n21
= 5 3383
imp 908 3384
imp 1446 3385
imp 2543 3386
imp 3382 3387
imp 2550 3300
imp 1446 3389
imp 2543 3390
imp 3382 3391
= 127 51
imp 908 3305
imp 3393 3394
imp 2543 3395
imp 3382 3396
imp 2550 3310
imp 3393 3398
imp 2543 3399
imp 3382 3400
imp 3401 89
imp 3397 3402
imp 3403 89
imp 3404 89
imp 3392 3405
imp 3406 89
imp 3407 89
imp 3388 3408
imp 3409 89
imp 3410 89
imp 3381 3411
imp 3412 89
imp 3413 89
imp 3378 3414
imp 3415 89
= 1 3376
imp 2660 3417
= 1 3379
imp 1445 3419
= 1 3383
imp 908 3421
imp 1446 3422
imp 2543 3423
imp 3382 3424
imp 2550 3339
imp 1446 3426
imp 2543 3427
imp 3382 3428
imp 908 3253
imp 3393 3430
imp 2543 3431
imp 3382 3432
imp 2550 3258
imp 3393 3434
imp 2543 3435
imp 3382 3436
imp 3437 89
imp 3433 3438
imp 3439 89
imp 3440 89
imp 3429 3441
imp 3442 89
imp 3443 89
imp 3425 3444
imp 3445 89
imp 3446 89
imp 3420 3447
imp 3448 89
imp 3449 89
imp 3418 3450
imp 3451 89
imp 3452 104
imp 3416 3453
imp 1953 3454
imp 2248 3455
all 3456
all 3457
* 3383 17
= 5 3459
imp 3062 3460
* 3299 112
= 5 3462
imp 2660 3463
imp 3062 89
v n22
= 5 3466
imp 908 3467
imp 1328 3468
imp 3382 3469
imp 3465 3470
imp 2550 3384
imp 1328 3472
imp 3382 3473
imp 3465 3474
imp 2556 3301
imp 3382 3476
imp 3465 3477
imp 2556 3306
imp 3382 3479
imp 3465 3480
imp 3481 89
imp 3478 3482
imp 3483 89
imp 3484 89
imp 3475 3485
imp 3486 89
imp 3487 89
imp 3471 3488
imp 3489 89
imp 3490 89
imp 3464 3491
imp 3492 89
imp 3493 89
imp 3461 3494
imp 3495 89
= 1 3459
imp 3062 3497
= 1 3462
imp 2660 3499
= 1 3466
imp 908 3501
imp 1328 3502
imp 3382 3503
imp 3465 3504
imp 2550 3421
imp 1328 3506
imp 3382 3507
imp 3465 3508
imp 2556 3340
imp 3382 3510
imp 3465 3511
imp 2556 3344
imp 3382 3513
imp 3465 3514
imp 3515 89
imp 3512 3516
imp 3517 89
imp 3518 89
imp 3509 3519
imp 3520 89
imp 3521 89
imp 3505 3522
imp 3523 89
imp 3524 89
imp 3500 3525
imp 3526 89
imp 3527 89
imp 3498 3528
imp 3529 89
imp 3530 104
imp 3496 3531
imp 1953 3532
imp 2008 3533
all 3534
all 3535
all 3536
= 747 0
* 3466 17
= 5 3539
imp 3538 3540
* 3383 112
= 5 3542
imp 1446 3543
imp 3538 89
v n23
= 5 3546
imp 908 3547
imp 1328 3548
imp 2544 3549
imp 3545 3550
imp 2550 3467
imp 1328 3552
imp 2544 3553
imp 3545 3554
imp 2556 3385
imp 2544 3556
imp 3545 3557
imp 2556 3389
imp 2544 3559
imp 3545 3560
imp 3561 89
imp 3558 3562
imp 3563 89
imp 3564 89
imp 3555 3565
imp 3566 89
imp 3567 89
imp 3551 3568
imp 3569 89
imp 3570 89
imp 3544 3571
imp 3572 89
imp 3573 89
imp 3541 3574
imp 3575 89
= 1 3539
imp 3538 3577
= 1 3542
imp 1446 3579
= 1 3546
imp 908 3581
imp 1328 3582
imp 2544 3583
imp 3545 3584
imp 2550 3501
imp 1328 3586
imp 2544 3587
imp 3545 3588
imp 2556 3422
imp 2544 3590
imp 3545 3591
imp 2556 3426
imp 2544 3593
imp 3545 3594
imp 3595 89
imp 3592 3596
imp 3597 89
imp 3598 89
imp 3589 3599
imp 3600 89
imp 3601 89
imp 3585 3602
imp 3603 89
imp 3604 89
imp 3580 3605
imp 3606 89
imp 3607 89
imp 3578 3608
imp 3609 89
imp 3610 104
imp 3576 3611
imp 1953 3612
imp 2008 3613
all 3614
all 3615
all 3616
all 3617
* 3546 17
= 5 3619
imp 1445 3620
* 3466 112
= 5 3622
imp 1446 3623
v n24
= 5 3625
imp 908 3626
imp 1328 3627
imp 2544 3628
imp 2543 3629
imp 2550 3547
imp 1328 3631
imp 2544 3632
imp 2543 3633
imp 2556 3468
imp 2544 3635
imp 2543 3636
imp 2556 3472
imp 2544 3638
imp 2543 3639
imp 3640 89
imp 3637 3641
imp 3642 89
imp 3643 89
imp 3634 3644
imp 3645 89
imp 3646 89
imp 3630 3647
imp 3648 89
imp 3649 89
imp 3624 3650
imp 3651 89
imp 3652 89
imp 3621 3653
imp 3654 89
= 1 3619
imp 1445 3656
= 1 3622
imp 1446 3658
= 1 3625
imp 908 3660
imp 1328 3661
imp 2544 3662
imp 2543 3663
imp 2550 3581
imp 1328 3665
imp 2544 3666
imp 2543 3667
imp 2556 3502
imp 2544 3669
imp 2543 3670
imp 2556 3506
imp 2544 3672
imp 2543 3673
imp 3674 89
imp 3671 3675
imp 3676 89
imp 3677 89
imp 3668 3678
imp 3679 89
imp 3680 89
imp 3664 3681
imp 3682 89
imp 3683 89
imp 3659 3684
imp 3685 89
imp 3686 89
imp 3657 3687
imp 3688 89
imp 3689 104
imp 3655 3690
imp 1953 3691
imp 2008 3692
all 3693
all 3694
all 3695
all 3696
all 3697
* 3625 17
= 5 3699
imp 1445 3700
* 3546 112
= 5 3702
imp 1446 3703
v n25
= 5 3705
imp 908 3706
imp 1328 3707
imp 2544 3708
imp 2543 3709
imp 2550 3626
imp 1328 3711
imp 2544 3712
imp 2543 3713
imp 2556 3548
imp 2544 3715
imp 2543 3716
imp 3717 2567
imp 3718 89
imp 3719 89
imp 3714 3720
imp 3721 89
imp 3722 89
imp 3710 3723
imp 3724 89
imp 3725 89
imp 3704 3726
imp 3727 89
imp 3728 89
imp 3701 3729
imp 3730 89
= 1 3699
imp 1445 3732
= 1 3702
imp 1446 3734
= 1 3705
imp 908 3736
imp 1328 3737
imp 2544 3738
imp 2543 3739
imp 2550 3660
imp 1328 3741
imp 2544 3742
imp 2543 3743
imp 2556 3582
imp 2544 3745
imp 2543 3746
imp 3747 2606
imp 3748 89
imp 3749 89
imp 3744 3750
imp 3751 89
imp 3752 89
imp 3740 3753
imp 3754 89
imp 3755 89
imp 3735 3756
imp 3757 89
imp 3758 89
imp 3733 3759
imp 3760 89
imp 3761 104
imp 3731 3762
imp 1953 3763
imp 2008 3764
all 3765
all 3766
all 3767
all 3768
all 3769
all 3770
* 3705 17
= 5 3772
imp 1445 3773
v n26
= 5 3775
imp 908 3776
imp 1328 3777
imp 2544 3778
imp 2543 3779
imp 2550 3706
imp 1328 3781
imp 2544 3782
imp 2543 3783
imp 3784 2570
imp 3785 89
imp 3786 89
imp 3780 3787
imp 3788 89
imp 3789 89
imp 2542 3790
imp 3791 89
imp 3792 89
imp 3774 3793
imp 3794 89
= 1 3772
imp 1445 3796
= 1 3775
imp 908 3798
imp 1328 3799
imp 2544 3800
imp 2543 3801
imp 2550 3736
imp 1328 3803
imp 2544 3804
imp 2543 3805
imp 3806 2609
imp 3807 89
imp 3808 89
imp 3802 3809
imp 3810 89
imp 3811 89
imp 2585 3812
imp 3813 89
imp 3814 89
imp 3797 3815
imp 3816 89
imp 3817 104
imp 3795 3818
imp 1953 3819
imp 2008 3820
all 3821
all 3822
all 3823
all 3824
all 3825
all 3826
all 3827
v n27
= 5 3829
imp 908 3830
imp 1328 3831
imp 2544 3832
imp 2543 3833
imp 3834 2573
imp 3835 89
imp 3836 89
imp 2542 3837
imp 3838 89
imp 3839 89
imp 2539 3840
imp 3841 89
= 1 3829
imp 908 3843
imp 1328 3844
imp 2544 3845
imp 2543 3846
imp 3847 2612
imp 3848 89
imp 3849 89
imp 2585 3850
imp 3851 89
imp 3852 89
imp 2583 3853
imp 3854 89
imp 3855 104
imp 3842 3856
imp 1953 3857
imp 2008 3858
all 3859
all 3860
all 3861
all 3862
all 3863
all 3864
all 3865
all 3866
spec 2633 3132 2870
spec 3867 3122 3868
spec 3828 3126 3869
spec 3771 1639 3870
spec 3698 112 3871
spec 3618 17 3872
spec 3537 5 3873
spec 3458 1 3874
spec 3375 576 3875
spec 3292 127 3876
= 722 6
imp 3878 89
all 3879
imp 3880 89
imp 3881 121
spec 325 5 2870
spec 3882 51 3883
= 2735 127
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
imp 2734 3889
imp 1689 1049
imp 3890 89
imp 1695 3892
imp 3893 89
imp 3891 3894
mp 3893 2870 2870
intro 3896
intro 3897
mp 3895 2870 3898
intro 3899
dne 3900
spec 293 51 2870
mp 1695 3901 3902
mp 2734 2870 2870
intro 3904
intro 3905
mp 3890 3903 3906
intro 3907
dne 3908
mp 2734 3884 3909
mp 1899 3877 3910
spec 325 1 2870
spec 324 51 3912
mp 3097 2870 2870
intro 3914
intro 3915
mp 3099 2870 3916
intro 3917
dne 3918
mp 1695 3919 3902
mp 1753 2870 2870
intro 3921
intro 3922
mp 3095 3920 3923
intro 3924
dne 3925
mp 1753 3913 3926
mp 2128 3911 3927
= 576 747
imp 1689 3929
= 1415 216
imp 3931 89
all 3932
imp 3933 89
+ 1700 747
= 3935 780
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 3934 3940
imp 3941 89
imp 1695 3942
imp 3943 89
imp 3930 3944
imp 3945 89
imp 3895 89
= 780 0
imp 3948 3538
= 289 1416
imp 3950 89
all 3951
imp 3952 89
= 7 1469
imp 3954 89
all 3955
imp 3956 89
* 1416 780
+ 3958 1
= 3959 1648
imp 3960 89
imp 3957 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3953 3966
imp 3967 89
imp 3949 3968
imp 3969 89
imp 3948 908
* 1416 112
+ 3972 1
= 3973 2759
imp 3974 89
imp 3957 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3953 3980
imp 3981 89
imp 3971 3982
imp 3983 89
imp 3948 1328
* 1416 127
+ 3986 1
= 3987 1639
imp 3988 89
imp 3957 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3953 3994
imp 3995 89
imp 3985 3996
imp 3997 89
= 169 1639
imp 3999 89
all 4000
imp 4001 89
imp 4002 1410
all 4003
all 4004
s 1390
+ 4006 1
s 1648
* 4008 5
s 4009
= 4007 4010
imp 4011 89
all 4012
imp 4013 89
* 1 4010
+ 4015 1390
= 17 4016
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 4014 4021
imp 4022 89
imp 4023 89
imp 4005 4024
imp 4025 89
imp 4026 89
imp 232 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
= 169 3126
imp 4036 89
all 4037
imp 4038 89
imp 4039 1410
all 4040
all 4041
+ 4008 1
s 2759
* 4044 5
s 4045
= 4043 4046
imp 4047 89
all 4048
imp 4049 89
* 1 4046
+ 4051 1648
= 17 4052
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
imp 4050 4057
imp 4058 89
imp 4059 89
imp 4042 4060
imp 4061 89
imp 4062 89
imp 232 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
= 1416 0
imp 4072 1446
= 289 1469
imp 4074 89
all 4075
imp 4076 89
= 7 1390
imp 4078 89
all 4079
imp 4080 89
* 1469 252
+ 4082 1
= 4083 3126
imp 4084 89
imp 4081 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4077 4090
imp 4091 89
imp 4073 4092
imp 4093 89
imp 4072 1328
* 1469 127
+ 4096 1
= 4097 1639
imp 4098 89
imp 4081 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4077 4104
imp 4105 89
imp 4095 4106
imp 4107 89
imp 4072 3948
* 1469 1416
+ 4110 1
= 4111 2759
imp 4112 89
imp 4081 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4077 4118
imp 4119 89
imp 4109 4120
imp 4121 89
= 17 127
imp 1689 4123
= 2717 252
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
imp 2716 4129
imp 4130 89
imp 1695 4131
imp 4132 89
imp 4124 4133
imp 4134 89
imp 1689 2586
= 1754 1416
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
imp 1753 4141
imp 4142 89
imp 1695 4143
imp 4144 89
imp 4136 4145
imp 4146 89
imp 4147 3287
imp 3947 4148
imp 4135 4149
imp 4122 4150
imp 4108 4151
imp 4094 4152
imp 4071 4153
= 169 3122
imp 4155 89
all 4156
imp 4157 89
imp 4158 1410
all 4159
all 4160
+ 4044 1
s 1639
* 4163 5
s 4164
= 4162 4165
imp 4166 89
all 4167
imp 4168 89
* 1 4165
+ 4170 2759
= 17 4171
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
imp 4169 4176
imp 4177 89
imp 4178 89
imp 4161 4179
imp 4180 89
imp 4181 89
imp 232 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
= 1469 0
imp 4191 1445
= 289 1390
imp 4193 89
all 4194
imp 4195 89
= 7 1648
imp 4197 89
all 4198
imp 4199 89
* 1390 569
+ 4201 1
= 4202 3122
imp 4203 89
imp 4200 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4196 4209
imp 4210 89
imp 4192 4211
imp 4212 89
imp 4191 1446
* 1390 252
+ 4215 1
= 4216 3126
imp 4217 89
imp 4200 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4196 4223
imp 4224 89
imp 4214 4225
imp 4226 89
imp 4191 4072
* 1390 1469
+ 4229 1
= 4230 1639
imp 4231 89
imp 4200 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4196 4237
imp 4238 89
imp 4228 4239
imp 4240 89
= 112 252
imp 1689 4242
= 1701 569
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
imp 1699 4248
imp 4249 89
imp 1695 4250
imp 4251 89
imp 4243 4252
imp 4253 89
= 1 1416
imp 1689 4255
= 1754 1469
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 1753 4261
imp 4262 89
imp 1695 4263
imp 4264 89
imp 4256 4265
imp 4266 89
* 3213 5
= 1 4268
imp 1445 4269
imp 909 3339
imp 1328 4271
imp 2544 4272
imp 2543 4273
imp 2771 3253
imp 1328 4275
imp 2544 4276
imp 2543 4277
imp 909 3258
imp 2556 4279
imp 2544 4280
imp 2543 4281
imp 2771 3263
imp 2556 4283
imp 2544 4284
imp 2543 4285
imp 4286 89
imp 4282 4287
imp 4288 89
imp 4289 89
imp 4278 4290
imp 4291 89
imp 4292 89
imp 4274 4293
imp 4294 89
imp 4295 89
imp 3338 4296
imp 4297 89
imp 4298 89
imp 4270 4299
imp 4300 89
imp 4267 4301
imp 2746 4302
imp 4254 4303
imp 4241 4304
imp 4227 4305
imp 4213 4306
imp 4190 4307
all 4308
= 169 3132
imp 4310 89
all 4311
imp 4312 89
imp 4313 1410
all 4314
all 4315
+ 4163 1
s 3126
* 4318 5
s 4319
= 4317 4320
imp 4321 89
all 4322
imp 4323 89
* 1 4320
+ 4325 1639
= 17 4326
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
imp 4324 4331
imp 4332 89
imp 4333 89
imp 4316 4334
imp 4335 89
imp 4336 89
imp 232 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
= 1390 0
imp 4346 2660
= 289 1648
imp 4348 89
all 4349
imp 4350 89
= 7 2759
imp 4352 89
all 4353
imp 4354 89
* 1648 576
+ 4356 1
= 4357 3132
imp 4358 89
imp 4355 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4351 4364
imp 4365 89
imp 4347 4366
imp 4367 89
imp 4346 1445
* 1648 569
+ 4370 1
= 4371 3122
imp 4372 89
imp 4355 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4351 4378
imp 4379 89
imp 4369 4380
imp 4381 89
imp 4346 4191
* 1648 1390
+ 4384 1
= 4385 3126
imp 4386 89
imp 4355 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4351 4392
imp 4393 89
imp 4383 4394
imp 4395 89
= 17 569
imp 1689 4397
= 2717 576
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
imp 2716 4403
imp 4404 89
imp 1695 4405
imp 4406 89
imp 4398 4407
imp 4408 89
= 5 252
imp 1689 4410
= 2735 569
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
imp 2734 4416
imp 4417 89
imp 1695 4418
imp 4419 89
imp 4411 4420
imp 4421 89
= 1 1469
imp 1689 4423
= 1754 1390
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 1753 4429
imp 4430 89
imp 1695 4431
imp 4432 89
imp 4424 4433
imp 4434 89
* 3299 5
= 1 4436
imp 2660 4437
imp 909 3421
imp 908 4439
imp 2543 4440
imp 3382 4441
imp 2771 3339
imp 908 4443
imp 2543 4444
imp 3382 4445
imp 2550 3254
imp 2543 4447
imp 3382 4448
imp 2550 3259
imp 2543 4450
imp 3382 4451
imp 4452 89
imp 4449 4453
imp 4454 89
imp 4455 89
imp 4446 4456
imp 4457 89
imp 4458 89
imp 4442 4459
imp 4460 89
imp 4461 89
imp 3336 4462
imp 4463 89
imp 4464 89
imp 4438 4465
imp 4466 89
imp 4435 4467
imp 4422 4468
imp 4409 4469
imp 4396 4470
imp 4382 4471
imp 4368 4472
imp 4345 4473
all 4474
all 4475
= 169 3213
imp 4477 89
all 4478
imp 4479 89
imp 4480 1410
all 4481
all 4482
+ 4318 1
s 3122
* 4485 5
s 4486
= 4484 4487
imp 4488 89
all 4489
imp 4490 89
* 1 4487
+ 4492 3126
= 17 4493
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 4491 4498
imp 4499 89
imp 4500 89
imp 4483 4501
imp 4502 89
imp 4503 89
imp 232 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
= 1648 0
imp 4513 3062
= 289 2759
imp 4515 89
all 4516
imp 4517 89
= 7 1639
imp 4519 89
all 4520
imp 4521 89
* 2759 747
+ 4523 1
= 4524 3213
imp 4525 89
imp 4522 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4518 4531
imp 4532 89
imp 4514 4533
imp 4534 89
imp 4513 2660
* 2759 576
+ 4537 1
= 4538 3132
imp 4539 89
imp 4522 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4518 4545
imp 4546 89
imp 4536 4547
imp 4548 89
imp 4513 1328
* 2759 127
+ 4551 1
= 4552 3122
imp 4553 89
imp 4522 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 4518 4559
imp 4560 89
imp 4550 4561
imp 4562 89
= 17 576
imp 1689 4564
= 2717 747
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
imp 2716 4570
imp 4571 89
imp 1695 4572
imp 4573 89
imp 4565 4574
imp 4575 89
imp 1689 2562
= 2735 576
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
imp 2734 4582
imp 4583 89
imp 1695 4584
imp 4585 89
imp 4577 4586
imp 4587 89
* 3383 5
= 1 4589
imp 3062 4590
imp 909 3501
imp 908 4592
imp 3382 4593
imp 3465 4594
imp 2771 3421
imp 908 4596
imp 3382 4597
imp 3465 4598
imp 2550 4271
imp 3382 4600
imp 3465 4601
imp 2550 4275
imp 3382 4603
imp 3465 4604
imp 4605 89
imp 4602 4606
imp 4607 89
imp 4608 89
imp 4599 4609
imp 4610 89
imp 4611 89
imp 4595 4612
imp 4613 89
imp 4614 89
imp 3418 4615
imp 4616 89
imp 4617 89
imp 4591 4618
imp 4619 89
imp 2758 4620
imp 4588 4621
imp 4576 4622
imp 4563 4623
imp 4549 4624
imp 4535 4625
imp 4512 4626
all 4627
all 4628
all 4629
= 169 3299
imp 4631 89
all 4632
imp 4633 89
imp 4634 1410
all 4635
all 4636
+ 4485 1
s 3132
* 4639 5
s 4640
= 4638 4641
imp 4642 89
all 4643
imp 4644 89
* 1 4641
+ 4646 3122
= 17 4647
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 4645 4652
imp 4653 89
imp 4654 89
imp 4637 4655
imp 4656 89
imp 4657 89
imp 232 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
= 2759 0
imp 4667 3538
= 289 1639
imp 4669 89
all 4670
imp 4671 89
= 7 3126
imp 4673 89
all 4674
imp 4675 89
* 1639 780
+ 4677 1
= 4678 3299
imp 4679 89
imp 4676 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4672 4685
imp 4686 89
imp 4668 4687
imp 4688 89
imp 4667 1446
* 1639 252
+ 4691 1
= 4692 3213
imp 4693 89
imp 4676 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4672 4699
imp 4700 89
imp 4690 4701
imp 4702 89
imp 4667 1328
* 1639 127
+ 4705 1
= 4706 3132
imp 4707 89
imp 4676 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 4672 4713
imp 4714 89
imp 4704 4715
imp 4716 89
= 17 747
imp 1689 4718
= 2717 780
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
imp 2716 4724
imp 4725 89
imp 1695 4726
imp 4727 89
imp 4719 4728
imp 4729 89
* 3466 5
= 1 4731
imp 3538 4732
imp 1446 3497
imp 909 3581
imp 908 4735
imp 2544 4736
imp 3545 4737
imp 2771 3501
imp 908 4739
imp 2544 4740
imp 3545 4741
imp 2550 4439
imp 2544 4743
imp 3545 4744
imp 2550 4443
imp 2544 4746
imp 3545 4747
imp 4748 89
imp 4745 4749
imp 4750 89
imp 4751 89
imp 4742 4752
imp 4753 89
imp 4754 89
imp 4738 4755
imp 4756 89
imp 4757 89
imp 4734 4758
imp 4759 89
imp 4760 89
imp 4733 4761
imp 4762 89
imp 2758 4763
imp 2746 4764
imp 4730 4765
imp 4717 4766
imp 4703 4767
imp 4689 4768
imp 4666 4769
all 4770
all 4771
all 4772
all 4773
= 169 3383
imp 4775 89
all 4776
imp 4777 89
imp 4778 1410
all 4779
all 4780
+ 4639 1
s 3213
* 4783 5
s 4784
= 4782 4785
imp 4786 89
all 4787
imp 4788 89
* 1 4785
+ 4790 3132
= 17 4791
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
imp 4789 4796
imp 4797 89
imp 4798 89
imp 4781 4799
imp 4800 89
imp 4801 89
imp 232 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
= 1639 0
imp 4811 1445
= 289 3126
imp 4813 89
all 4814
imp 4815 89
= 7 3122
imp 4817 89
all 4818
imp 4819 89
* 3126 569
+ 4821 1
= 4822 3383
imp 4823 89
imp 4820 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4816 4829
imp 4830 89
imp 4812 4831
imp 4832 89
imp 4811 1446
* 3126 252
+ 4835 1
= 4836 3299
imp 4837 89
imp 4820 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4816 4843
imp 4844 89
imp 4834 4845
imp 4846 89
imp 4811 1328
* 3126 127
+ 4849 1
= 4850 3213
imp 4851 89
imp 4820 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4816 4857
imp 4858 89
imp 4848 4859
imp 4860 89
* 3546 5
= 1 4862
imp 1445 4863
imp 1446 3577
imp 909 3660
imp 908 4866
imp 2544 4867
imp 2543 4868
imp 2771 3581
imp 908 4870
imp 2544 4871
imp 2543 4872
imp 2550 4592
imp 2544 4874
imp 2543 4875
imp 2550 4596
imp 2544 4877
imp 2543 4878
imp 4879 89
imp 4876 4880
imp 4881 89
imp 4882 89
imp 4873 4883
imp 4884 89
imp 4885 89
imp 4869 4886
imp 4887 89
imp 4888 89
imp 4865 4889
imp 4890 89
imp 4891 89
imp 4864 4892
imp 4893 89
imp 2758 4894
imp 2746 4895
imp 2728 4896
imp 4861 4897
imp 4847 4898
imp 4833 4899
imp 4810 4900
all 4901
all 4902
all 4903
all 4904
all 4905
= 169 3466
imp 4907 89
all 4908
imp 4909 89
imp 4910 1410
all 4911
all 4912
s 3299
* 4914 5
s 4915
= 2635 4916
imp 4917 89
all 4918
imp 4919 89
* 1 4916
+ 4921 780
= 17 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4920 4927
imp 4928 89
imp 4929 89
imp 4913 4930
imp 4931 89
imp 4932 89
imp 232 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
= 2671 3466
imp 4942 89
imp 2669 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 2665 4948
imp 4949 89
imp 2661 4950
imp 4951 89
= 2685 3383
imp 4953 89
imp 2669 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 2665 4959
imp 4960 89
imp 2683 4961
imp 4962 89
= 2699 3299
imp 4964 89
imp 2669 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 2665 4970
imp 4971 89
imp 2697 4972
imp 4973 89
* 3625 5
= 1 4975
imp 1445 4976
imp 1446 3656
imp 909 3736
imp 908 4979
imp 2544 4980
imp 2543 4981
imp 2771 3660
imp 908 4983
imp 2544 4984
imp 2543 4985
imp 2550 4735
imp 2544 4987
imp 2543 4988
imp 2550 4739
imp 2544 4990
imp 2543 4991
imp 4992 89
imp 4989 4993
imp 4994 89
imp 4995 89
imp 4986 4996
imp 4997 89
imp 4998 89
imp 4982 4999
imp 5000 89
imp 5001 89
imp 4978 5002
imp 5003 89
imp 5004 89
imp 4977 5005
imp 5006 89
imp 2758 5007
imp 2746 5008
imp 2728 5009
imp 4974 5010
imp 4963 5011
imp 4952 5012
imp 4941 5013
all 5014
all 5015
all 5016
all 5017
all 5018
all 5019
= 2671 3546
imp 5021 89
imp 2669 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 2665 5027
imp 5028 89
imp 2661 5029
imp 5030 89
= 2685 3466
imp 5032 89
imp 2669 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 2665 5038
imp 5039 89
imp 2683 5040
imp 5041 89
= 2699 3383
imp 5043 89
imp 2669 5044
imp 5045 89
imp 5046 89
all 5047
imp 5048 89
imp 2665 5049
imp 5050 89
imp 2697 5051
imp 5052 89
* 3705 5
= 1 5054
imp 1445 5055
imp 1446 3732
imp 909 3798
imp 908 5058
imp 2544 5059
imp 2543 5060
imp 2771 3736
imp 908 5062
imp 2544 5063
imp 2543 5064
imp 2550 4866
imp 2544 5066
imp 2543 5067
imp 2550 4870
imp 2544 5069
imp 2543 5070
imp 5071 89
imp 5068 5072
imp 5073 89
imp 5074 89
imp 5065 5075
imp 5076 89
imp 5077 89
imp 5061 5078
imp 5079 89
imp 5080 89
imp 5057 5081
imp 5082 89
imp 5083 89
imp 5056 5084
imp 5085 89
imp 2758 5086
imp 2746 5087
imp 2728 5088
imp 5053 5089
imp 5042 5090
imp 5031 5091
imp 2659 5092
all 5093
all 5094
all 5095
all 5096
all 5097
all 5098
all 5099
spec 5100 1416 2870
spec 5020 780 5101
spec 4906 112 5102
spec 4774 17 5103
spec 4630 747 5104
spec 4476 5 5105
spec 4309 1 5106
spec 4154 576 5107
mp 4035 5108 2870
mp 3998 5109 2870
mp 3984 5110 2870
mp 3970 5111 2870
mp 3947 5112 2870
mp 3100 5113 2870
mp 3946 5114 2870
mp 3206 3928 5115
= 127 252
imp 1689 5117
= 1589 216
imp 5119 89
all 5120
imp 5121 89
+ 1700 252
= 5123 569
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
imp 5122 5128
imp 5129 89
imp 1695 5130
imp 5131 89
imp 5118 5132
imp 5133 89
imp 3948 1445
* 1416 569
+ 5136 1
= 5137 1390
imp 5138 89
imp 3957 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 3953 5144
imp 5145 89
imp 5135 5146
imp 5147 89
imp 4072 2660
* 1469 576
+ 5150 1
= 5151 1648
imp 5152 89
imp 4081 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 4077 5158
imp 5159 89
imp 5149 5160
imp 5161 89
imp 1689 2601
= 1754 576
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 1753 5168
imp 5169 89
imp 1695 5170
imp 5171 89
imp 5163 5172
imp 5173 89
imp 5174 3287
imp 3947 5175
imp 4135 5176
imp 5162 5177
imp 4108 5178
imp 4094 5179
imp 4071 5180
imp 4191 3062
* 1390 747
+ 5183 1
= 5184 2759
imp 5185 89
imp 4200 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 4196 5191
imp 5192 89
imp 5182 5193
imp 5194 89
imp 1689 2596
= 1754 747
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
imp 1753 5201
imp 5202 89
imp 1695 5203
imp 5204 89
imp 5196 5205
imp 5206 89
imp 5207 4301
imp 2746 5208
imp 4254 5209
imp 5195 5210
imp 4227 5211
imp 4213 5212
imp 4190 5213
all 5214
imp 4346 3538
* 1648 780
+ 5217 1
= 5218 1639
imp 5219 89
imp 4355 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 4351 5225
imp 5226 89
imp 5216 5227
imp 5228 89
imp 1689 2591
= 1754 780
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
imp 1753 5235
imp 5236 89
imp 1695 5237
imp 5238 89
imp 5230 5239
imp 5240 89
imp 5241 4467
imp 4422 5242
imp 4409 5243
imp 5229 5244
imp 4382 5245
imp 4368 5246
imp 4345 5247
all 5248
all 5249
= 4552 3126
imp 5251 89
imp 4522 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 4518 5257
imp 5258 89
imp 4550 5259
imp 5260 89
imp 5261 4623
imp 4549 5262
imp 4535 5263
imp 4512 5264
all 5265
all 5266
all 5267
= 4706 3122
imp 5269 89
imp 4676 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 4672 5275
imp 5276 89
imp 4704 5277
imp 5278 89
imp 5279 4766
imp 4703 5280
imp 4689 5281
imp 4666 5282
all 5283
all 5284
all 5285
all 5286
= 4850 3132
imp 5288 89
imp 4820 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 4816 5294
imp 5295 89
imp 4848 5296
imp 5297 89
imp 5298 4897
imp 4847 5299
imp 4833 5300
imp 4810 5301
all 5302
all 5303
all 5304
all 5305
all 5306
= 2699 3213
imp 5308 89
imp 2669 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 2665 5314
imp 5315 89
imp 2697 5316
imp 5317 89
imp 5318 5010
imp 4963 5319
imp 4952 5320
imp 4941 5321
all 5322
all 5323
all 5324
all 5325
all 5326
all 5327
imp 4974 5089
imp 5042 5329
imp 5031 5330
imp 2659 5331
all 5332
all 5333
all 5334
all 5335
all 5336
all 5337
all 5338
spec 5339 1416 2870
spec 5328 780 5340
spec 5307 112 5341
spec 5287 17 5342
spec 5268 252 5343
spec 5250 5 5344
spec 5215 1 5345
spec 5181 127 5346
mp 4035 5347 2870
mp 3998 5348 2870
mp 3984 5349 2870
imp 191 2660
+ 815 1
= 5352 1648
imp 5353 89
imp 436 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 302 5359
imp 5360 89
imp 5351 5361
imp 5362 89
= 2635 4010
imp 5364 89
all 5365
imp 5366 89
+ 4015 780
= 17 5368
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
imp 5367 5373
imp 5374 89
imp 5375 89
imp 4005 5376
imp 5377 89
imp 5378 89
imp 232 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
+ 1417 1
= 5388 4046
imp 5389 89
all 5390
imp 5391 89
+ 4051 1416
= 17 5393
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 5392 5398
imp 5399 89
imp 5400 89
imp 4042 5401
imp 5402 89
imp 5403 89
imp 232 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
= 722 4046
imp 5413 89
all 5414
imp 5415 89
+ 4051 112
= 17 5417
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
imp 5416 5422
imp 5423 89
imp 5424 89
imp 4042 5425
imp 5426 89
imp 5427 89
imp 232 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
= 576 1
imp 5436 5437
imp 5412 5438
= 619 4165
imp 5440 89
all 5441
imp 5442 89
+ 4170 127
= 17 5444
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
imp 5443 5449
imp 5450 89
imp 5451 89
imp 4161 5452
imp 5453 89
imp 5454 89
imp 232 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
= 722 4165
imp 5464 89
all 5465
imp 5466 89
+ 4170 112
= 17 5468
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
imp 5467 5473
imp 5474 89
imp 5475 89
imp 4161 5476
imp 5477 89
imp 5478 89
imp 232 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 104
imp 5463 5488
all 5489
imp 1162 1410
all 5491
all 5492
imp 5493 1233
imp 5494 89
imp 5495 89
imp 232 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5493 1197
imp 5505 89
imp 5506 89
imp 232 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 104
imp 5504 5516
all 5517
all 5518
spec 1249 216 2870
spec 5519 1416 5520
spec 5490 569 5521
spec 5439 780 5522
mp 5387 5523 2870
mp 4035 5524 2870
subst 5363 569 780 5525 2870
mp 5148 5350 5526
mp 3947 5527 2870
mp 3100 5528 2870
mp 5134 5529 2870
mp 3167 5116 5530
mp 3121 2870 5531
intro 5532
gen 5533
mp 3102 3119 5534
intro 5535
dne 5536
mp 3120 2870 5537
intro 5538
gen 5539
mp 3102 3119 5540
intro 5541
dne 5542
mp 3088 2870 5543
intro 5544
gen 5545
mp 3086 3087 5546
intro 5547
dne 5548
mp 3061 2870 5549
intro 5550
gen 5551
mp 3044 3060 5552
intro 5553
dne 5554
intro 5555
intro 5556
intro 5557
intro 5558
intro 5559
intro 5560
gen 5561
gen 5562
gen 5563
gen 5564
gen 5565
gen 5566
gen 5567
mp 1850 3028 5568
intro 5569
intro 5570
gen 5571
gen 5572
gen 5573
gen 5574
gen 5575
gen 5576
gen 5577
gen 5578
mp 2849 3005 5579
intro 5580
mp 2617 2870 2870
intro 5582
intro 5583
mp 2619 2870 5584
intro 5585
dne 5586
mp 2614 2870 2870
intro 5588
intro 5589
mp 2616 5587 5590
intro 5591
dne 5592
mp 2611 2870 2870
intro 5594
intro 5595
mp 2613 5593 5596
intro 5597
dne 5598
mp 2608 2870 2870
intro 5600
intro 5601
mp 2610 5599 5602
intro 5603
dne 5604
mp 2605 2870 2870
intro 5606
intro 5607
mp 2607 5605 5608
intro 5609
dne 5610
mp 2543 5611 2870
mp 2544 5612 2870
mp 2556 5613 2870
mp 2550 5614 2870
refl 1
law 5616
subst 1748 1 569 5615 5617
mp 2578 2870 2870
intro 5619
intro 5620
mp 2580 2870 5621
intro 5622
dne 5623
mp 2575 2870 2870
intro 5625
intro 5626
mp 2577 5624 5627
intro 5628
dne 5629
mp 2572 2870 2870
intro 5631
intro 5632
mp 2574 5630 5633
intro 5634
dne 5635
mp 2569 2870 2870
intro 5637
intro 5638
mp 2571 5636 5639
intro 5640
dne 5641
mp 2566 2870 2870
intro 5643
intro 5644
mp 2568 5642 5645
intro 5646
dne 5647
mp 2543 5648 2870
mp 2544 5649 2870
mp 2556 5650 2870
mp 2550 5651 2870
subst 1001 569 1 5618 5652
intro 5653
imp 421 1766
imp 692 5655
spec 214 17 2870
spec 5656 51 5657
mp 1953 5658 2870
= 0 17
imp 5660 89
= 2 112
imp 5662 89
all 5663
imp 5664 89
imp 2531 89
imp 5666 302
imp 97 5667
spec 210 0 2870
spec 5668 17 5669
spec 97 17 2870
mp 5665 5670 5671
refl 0
law 5673
subst 191 0 17 2870 5674
mp 908 2870 5675
intro 5676
mp 5661 5672 5677
mp 550 5659 5678
mp 2550 5654 5679
mp 104 2870 5680
intro 5681
mp 2600 2870 2870
intro 5683
intro 5684
mp 2607 5605 5685
intro 5686
dne 5687
mp 2543 5688 2870
mp 2544 5689 2870
mp 2556 5690 2870
mp 908 5691 2870
subst 1748 1 576 5692 5617
mp 2561 2870 2870
intro 5694
intro 5695
mp 2568 5642 5696
intro 5697
dne 5698
mp 2543 5699 2870
mp 2544 5700 2870
mp 2556 5701 2870
mp 908 5702 2870
subst 1001 576 1 5693 5703
mp 104 2870 5704
intro 5705
mp 3131 5682 5706
intro 5707
dne 5708
intro 5709
= 2244 5
imp 5711 89
all 5712
imp 5713 89
= 127 1
imp 2296 5715
imp 5714 5716
spec 214 112 2870
spec 5717 51 5718
mp 2008 5719 2870
= 0 112
imp 5721 89
= 2 127
imp 5723 89
all 5724
imp 5725 89
spec 5668 112 5669
spec 97 112 2870
mp 5726 5727 5728
subst 191 0 112 2870 5674
mp 1328 2870 5730
intro 5731
mp 5722 5729 5732
mp 417 5720 5733
mp 2556 5710 5734
mp 104 2870 5735
intro 5736
mp 2595 2870 2870
intro 5738
intro 5739
mp 2610 5599 5740
intro 5741
dne 5742
mp 2543 5743 2870
mp 2544 5744 2870
mp 1328 5745 2870
mp 2550 5746 2870
subst 1748 1 747 5747 5617
mp 2555 2870 2870
intro 5749
intro 5750
mp 2571 5636 5751
intro 5752
dne 5753
mp 2543 5754 2870
mp 2544 5755 2870
mp 1328 5756 2870
mp 2550 5757 2870
subst 1001 747 1 5748 5758
intro 5759
mp 2550 5760 5679
mp 104 2870 5761
intro 5762
mp 2590 2870 2870
intro 5764
intro 5765
mp 2613 5593 5766
intro 5767
dne 5768
mp 2543 5769 2870
mp 2544 5770 2870
mp 1328 5771 2870
mp 908 5772 2870
subst 1748 1 780 5773 5617
mp 2549 2870 2870
intro 5775
intro 5776
mp 2574 5630 5777
intro 5778
dne 5779
mp 2543 5780 2870
mp 2544 5781 2870
mp 1328 5782 2870
mp 908 5783 2870
subst 1001 780 1 5774 5784
mp 104 2870 5785
intro 5786
mp 3131 5763 5787
intro 5788
dne 5789
mp 104 2870 5790
intro 5791
mp 3130 5737 5792
intro 5793
dne 5794
mp 104 2870 5795
intro 5796
mp 2585 2870 2870
intro 5798
intro 5799
mp 2616 5587 5800
intro 5801
dne 5802
mp 1446 5803 2870
subst 1748 1 2540 5804 5617
mp 2542 2870 2870
intro 5806
intro 5807
mp 2577 5624 5808
intro 5809
dne 5810
mp 1446 5811 2870
subst 1001 2540 1 5805 5812
mp 104 2870 5813
intro 5814
mp 2544 5797 5815
intro 5816
dne 5817
mp 104 2870 5818
intro 5819
mp 2583 2870 2870
intro 5821
intro 5822
mp 2619 2870 5823
intro 5824
dne 5825
mp 1445 5826 2870
subst 1748 1 2537 5827 5617
mp 2539 2870 2870
intro 5829
intro 5830
mp 2580 2870 5831
intro 5832
dne 5833
mp 1445 5834 2870
subst 1001 2537 1 5828 5835
mp 104 2870 5836
intro 5837
mp 2543 5820 5838
intro 5839
dne 5840
intro 5841
intro 5842
intro 5843
intro 5844
gen 5845
gen 5846
gen 5847
gen 5848
gen 5849
gen 5850
gen 5851
gen 5852
gen 5853
gen 5854
mp 2634 5581 5855
intro 5856
imp 436 2535
all 5858
all 5859
= 7 6
imp 5861 89
all 5862
imp 5863 89
= 7 168
imp 5865 89
all 5866
imp 5867 89
imp 5868 2535
spec 5859 193 2870
spec 5869 1 5870
spec 92 193 2870
mp 5864 5871 5872
gen 5873
intro 5874
all 5869
imp 5859 5876
all 5877
= 7 0
imp 5879 89
all 5880
imp 5881 89
imp 5882 2535
all 5883
ind 5859
spec 181 1 2870
imp 97 186
imp 236 5887
= 722 5
imp 5889 89
all 5890
imp 5891 89
imp 108 5892
imp 2321 5893
all 5894
spec 125 193 2870
spec 5895 0 5896
spec 5888 1 5897
mp 5882 5898 2870
spec 97 1 2870
mp 97 5899 5900
mp 180 5886 5901
intro 5902
dne 5903
intro 5904
gen 5905
mp 5884 5885 5906
imp 1689 191
+ 1868 1
= 5909 112
imp 5910 89
imp 1753 5911
imp 5912 89
imp 5913 89
all 5914
imp 5915 89
imp 1695 5916
imp 5917 89
imp 5908 5918
imp 5919 89
imp 5920 89
all 5921
= 894 127
imp 5923 89
imp 480 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 298 5929
imp 5930 89
imp 932 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
spec 940 5 2870
spec 5936 216 5937
= 112 17
= 1 127
imp 1689 5940
= 1754 252
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 1753 5946
imp 5947 89
imp 1695 5948
imp 5949 89
imp 5941 5950
imp 5951 89
imp 5952 89
all 5953
= 1 252
imp 909 5955
= 963 569
imp 5957 89
all 5958
imp 5959 89
imp 5960 89
imp 436 5961
imp 5962 89
imp 298 5963
imp 5964 89
imp 5956 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
spec 978 112 2870
spec 5970 216 5971
= 127 112
= 252 127
= 569 1
* 216 112
+ 5976 5
* 216 127
+ 5978 17
= 5979 1
* 216 17
+ 5981 1
imp 1689 908
+ 5976 1
= 5984 252
imp 5985 89
imp 1753 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 1695 5991
imp 5992 89
imp 5983 5993
imp 5994 89
imp 1689 1328
+ 5978 1
= 5997 569
imp 5998 89
imp 1753 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 1695 6004
imp 6005 89
imp 5996 6006
imp 6007 89
imp 1689 5955
= 1754 569
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
imp 1753 6014
imp 6015 89
imp 1695 6016
imp 6017 89
imp 6009 6018
imp 6019 89
imp 6020 5985
imp 6008 6021
imp 1689 909
= 5982 576
imp 6024 89
imp 1753 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 1695 6030
imp 6031 89
imp 6023 6032
imp 6033 89
= 5909 569
imp 5174 6035
imp 6034 6036
all 6037
= 944 747
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
imp 480 6043
imp 6044 89
imp 550 6045
imp 6046 89
imp 2597 6047
imp 6048 89
= 894 576
imp 6049 6050
imp 1838 6051
all 6052
all 6053
spec 1024 127 2870
spec 6054 216 6055
spec 6038 17 6056
spec 6022 1 6057
mp 5995 6058 2870
mp 5952 6059 2870
= 2735 5977
= 1457 1469
imp 6062 89
imp 1455 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 1451 6068
imp 6069 89
imp 1447 6070
imp 6071 89
= 915 1416
imp 6073 89
imp 914 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
imp 550 6079
imp 6080 89
imp 910 6081
imp 6082 89
imp 6083 1767
imp 1827 6084
imp 1712 6085
imp 6072 6086
imp 1803 6087
all 6088
all 6089
all 6090
all 6091
all 6092
all 6093
all 6094
= 1457 1390
imp 6096 89
imp 1455 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 1451 6102
imp 6103 89
imp 1447 6104
imp 6105 89
imp 6106 1841
imp 1803 6107
all 6108
all 6109
all 6110
all 6111
all 6112
all 6113
all 6114
imp 6115 5715
= 619 569
imp 6117 89
all 6118
imp 6119 89
imp 1455 2535
spec 6121 112 2870
all 5999
imp 6123 89
= 619 5978
imp 6125 89
all 6126
imp 6127 89
* 216 252
= 1589 6129
imp 6130 89
all 6131
imp 6132 89
+ 6129 1
= 6134 5
imp 6135 89
all 6136
imp 6137 89
= 1589 5
imp 6139 89
all 6140
imp 6141 89
imp 6138 6142
imp 6133 6143
= 1477 17
imp 6145 89
all 6146
imp 6147 89
= 1477 5
imp 6149 89
all 6150
imp 6151 89
imp 108 6152
imp 6148 6153
all 6154
spec 125 356 2870
spec 6155 5976 6156
spec 6144 252 6157
* 51 127
s 6159
+ 6160 1
= 6161 5978
imp 6162 89
all 6163
imp 6164 89
= 619 6160
imp 6166 89
all 6167
imp 6168 89
* 51 252
s 6170
= 1589 6171
imp 6172 89
all 6173
imp 6174 89
+ 6171 1
= 6176 5
imp 6177 89
all 6178
imp 6179 89
imp 6180 6142
imp 6175 6181
* 51 112
s 6183
spec 6155 6184 6156
spec 6182 5976 6185
= 356 6184
= 618 1
imp 6188 6142
spec 110 356 2870
spec 6189 6184 6190
+ 51 112
= 1 6160
= 6160 1
+ 112 51
+ 1 127
= 128 6196
spec 15 112 2870
spec 6197 51 6198
+ 127 51
= 1 6200
= 6200 1
+ 112 0
s 6203
+ 127 0
s 6205
= 6206 193
add0 112
law 6208
refl 6204
law 6210
subst 6207 6203 112 6209 6211
addS 112 0
law 6213
subst 6202 6204 356 6212 6214
refl 6195
law 6216
subst 6201 6195 356 6215 6217
= 6160 193
spec 56 112 2870
refl 6184
law 6221
subst 6219 6183 112 6220 6222
subst 6194 356 6195 6218 6223
subst 6194 6195 6192 6199 6224
subst 6193 6184 6192 6225 6222
subst 6188 6195 6192 6199 6218
subst 6188 6192 6184 6226 6227
mp 6187 6191 6228
mp 6169 6186 6229
= 5997 5978
imp 6231 89
all 6232
imp 6233 89
= 6176 6129
imp 6235 89
all 6236
imp 6237 89
imp 6138 6180
imp 6238 6239
* 51 569
s 6241
+ 6242 1
= 6243 17
imp 6244 89
all 6245
imp 6246 89
= 6243 5
imp 6248 89
all 6249
imp 6250 89
imp 108 6251
imp 6247 6252
all 6253
spec 125 6184 2870
spec 6254 5976 6255
spec 6240 5976 6256
= 128 127
imp 6258 89
all 6259
imp 6260 89
= 6176 1868
imp 6262 89
all 6263
imp 6264 89
imp 5714 6265
imp 2230 6266
imp 2417 6267
* 51 17
s 6269
+ 6270 1
= 6271 1868
imp 6272 89
all 6273
imp 6274 89
imp 108 6275
imp 298 6276
imp 2417 6277
all 6278
= 6271 148
imp 6280 89
all 6281
imp 6282 89
imp 108 6283
imp 298 6284
imp 1949 6285
all 6286
all 6287
spec 1041 51 2870
spec 6288 216 6289
spec 6279 112 6290
spec 6268 112 6291
mp 2417 6292 2881
mp 417 6293 5733
spec 92 112 2870
mp 6261 6294 6295
mp 6165 6257 6296
= 5976 5976
= 5978 1
imp 6299 6138
spec 110 5976 2870
spec 6300 5976 6301
refl 5976
law 6303
mp 6298 6302 6304
mp 6234 6297 6305
mp 6165 6230 6306
mp 6128 6158 6307
= 5909 576
imp 6309 89
imp 1753 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 1695 6315
imp 6316 89
imp 5908 6317
imp 6318 89
all 6310
imp 6320 89
imp 6319 6321
= 894 747
imp 6323 89
imp 480 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 298 6329
imp 6330 89
imp 932 6331
imp 6332 89
all 6324
imp 6334 89
imp 6333 6335
all 6336
spec 1047 252 2870
spec 6337 216 6338
spec 6322 112 6339
mp 6008 6340 2870
mp 6124 6308 6341
mp 6120 2870 6342
intro 6343
refl 112
law 6345
subst 5940 112 0 2870 6346
= 0 252
imp 6348 89
= 2 569
imp 6350 89
all 6351
imp 6352 89
spec 5668 252 5669
spec 97 252 2870
mp 6353 6354 6355
subst 191 0 252 2870 5674
mp 1445 2870 6357
intro 6358
mp 6349 6356 6359
subst 1455 0 112 6347 6360
mp 6120 2870 6361
intro 6362
mp 3130 6344 6363
intro 6364
dne 6365
mp 6120 6122 6366
spec 6116 17 6367
+ 51 1469
= 169 6369
imp 6370 89
all 6371
imp 6372 89
imp 6373 1410
all 6374
all 6375
+ 51 780
s 6377
* 6378 5
s 6379
= 1415 6380
imp 6381 89
all 6382
imp 6383 89
* 1 6380
+ 6385 747
= 17 6386
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
imp 6384 6391
imp 6392 89
imp 6393 89
imp 6376 6394
imp 6395 89
imp 6396 89
imp 232 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
= 1589 6380
imp 6406 89
all 6407
imp 6408 89
+ 6385 252
= 17 6410
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
imp 6409 6415
imp 6416 89
imp 6417 89
imp 6376 6418
imp 6419 89
imp 6420 89
imp 232 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 1768
imp 1712 6430
imp 1688 6431
imp 6405 6432
all 6433
all 6434
all 6435
all 6436
all 6437
all 6438
all 6439
imp 1864 1410
all 6441
all 6442
s 216
+ 6444 1
= 6445 1869
imp 6446 89
all 6447
imp 6448 89
+ 1874 216
= 17 6450
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
imp 6449 6455
imp 6456 89
imp 6457 89
imp 6443 6458
imp 6459 89
imp 6460 89
imp 232 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 1689 1446
= 6134 576
imp 6471 89
imp 1753 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 1695 6477
imp 6478 89
imp 6470 6479
imp 6480 89
imp 6035 89
imp 1753 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 1695 6487
imp 6488 89
imp 5908 6489
imp 6490 89
= 1457 2759
imp 6492 89
imp 1455 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 1451 6498
imp 6499 89
imp 1447 6500
imp 6501 89
= 915 1648
imp 6503 89
imp 914 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 550 6509
imp 6510 89
imp 910 6511
imp 6512 89
imp 6513 1767
imp 6429 6514
imp 1712 6515
imp 6502 6516
imp 6405 6517
all 6518
all 6519
all 6520
all 6521
all 6522
all 6523
all 6524
imp 6525 6115
imp 6491 6526
imp 6481 6527
imp 6469 6528
= 5982 747
imp 6530 89
imp 1753 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 1695 6536
imp 6537 89
imp 6023 6538
imp 6539 89
= 1457 1639
imp 6541 89
imp 1455 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 1451 6547
imp 6548 89
imp 1447 6549
imp 6550 89
= 915 2759
imp 6552 89
imp 914 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
imp 550 6558
imp 6559 89
imp 910 6560
imp 6561 89
imp 6562 1767
imp 6429 6563
imp 1712 6564
imp 6551 6565
imp 6405 6566
all 6567
all 6568
all 6569
all 6570
all 6571
all 6572
all 6573
imp 6574 1850
imp 6319 6575
imp 6540 6576
imp 6469 6577
all 6578
= 1589 1869
imp 6580 89
all 6581
imp 6582 89
+ 1874 252
= 17 6584
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
imp 6583 6589
imp 6590 89
imp 6591 89
imp 6443 6592
imp 6593 89
imp 6594 89
imp 232 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
= 915 780
imp 6604 89
imp 914 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 550 6610
imp 6611 89
imp 910 6612
imp 6613 89
= 1070 747
imp 6615 89
imp 914 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 550 6621
imp 6622 89
imp 1069 6623
imp 6624 89
= 1457 3126
imp 6626 89
imp 1455 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 1451 6632
imp 6633 89
imp 1447 6634
imp 6635 89
= 915 1639
imp 6637 89
imp 914 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 550 6643
imp 6644 89
imp 910 6645
imp 6646 89
imp 6647 1767
imp 6429 6648
imp 1712 6649
imp 6636 6650
imp 6405 6651
all 6652
all 6653
all 6654
all 6655
all 6656
all 6657
all 6658
imp 6659 1850
imp 6625 6660
imp 6614 6661
imp 6603 6662
all 6663
all 6664
= 1070 780
imp 6666 89
imp 914 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 550 6672
imp 6673 89
imp 1069 6674
imp 6675 89
= 1457 3122
imp 6677 89
imp 1455 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
imp 1451 6683
imp 6684 89
imp 1447 6685
imp 6686 89
= 915 3126
imp 6688 89
imp 914 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 550 6694
imp 6695 89
imp 910 6696
imp 6697 89
imp 6698 1767
imp 1736 6699
imp 1712 6700
imp 6687 6701
imp 1677 6702
all 6703
all 6704
all 6705
all 6706
all 6707
all 6708
all 6709
imp 6710 1850
imp 6676 6711
imp 6083 6712
imp 1616 6713
all 6714
all 6715
all 6716
= 915 1469
imp 6718 89
imp 914 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 550 6724
imp 6725 89
imp 910 6726
imp 6727 89
= 1457 3132
imp 6729 89
imp 1455 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
imp 1451 6735
imp 6736 89
imp 1447 6737
imp 6738 89
imp 6739 1770
imp 1677 6740
all 6741
all 6742
all 6743
all 6744
all 6745
all 6746
all 6747
imp 6748 1850
imp 1638 6749
imp 6728 6750
imp 1616 6751
all 6752
all 6753
all 6754
all 6755
spec 1859 252 2870
spec 6756 127 6757
spec 6717 51 6758
spec 6665 216 6759
spec 6579 112 6760
spec 6529 17 6761
spec 1894 216 2870
mp 6469 6762 6763
mp 6008 6764 2870
mp 5995 6765 2870
imp 1827 6514
imp 1712 6767
imp 6502 6768
imp 1803 6769
all 6770
all 6771
all 6772
all 6773
all 6774
all 6775
spec 6776 289 2870
gen 6777
mp 6440 6766 6778
mp 6095 6368 6779
subst 5940 112 17 6780 6346
= 5984 5977
= 51 0
imp 6783 1446
= 289 51
imp 6785 89
all 6786
imp 6787 89
= 7 51
imp 6789 89
all 6790
imp 6791 89
+ 6170 1
= 6793 252
imp 6794 89
imp 6792 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 6788 6800
imp 6801 89
imp 6784 6802
imp 6803 89
imp 236 1410
all 6805
all 6806
imp 6807 276
imp 6808 89
imp 6809 89
imp 232 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6783 1445
+ 6241 1
= 6820 569
imp 6821 89
imp 6792 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 6788 6827
imp 6828 89
imp 6819 6829
imp 6830 89
imp 6783 2660
* 51 576
+ 6833 1
= 6834 576
imp 6835 89
imp 6792 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 6788 6841
imp 6842 89
imp 6832 6843
imp 6844 89
imp 6020 1001
imp 6831 6846
imp 6818 6847
imp 4409 6848
imp 6845 6849
imp 6818 6850
imp 6783 3062
* 51 747
+ 6853 1
= 6854 747
imp 6855 89
imp 6792 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
imp 6788 6861
imp 6862 89
imp 6852 6863
imp 6864 89
= 112 576
imp 1689 6866
= 1701 747
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
imp 1699 6872
imp 6873 89
imp 1695 6874
imp 6875 89
imp 6867 6876
imp 6877 89
imp 6783 909
+ 6269 1
= 6880 576
imp 6881 89
imp 6792 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6788 6887
imp 6888 89
imp 6879 6889
imp 6890 89
imp 6891 1767
imp 6818 6892
imp 6878 6893
imp 6865 6894
imp 6818 6895
all 6896
imp 6783 3538
* 51 780
+ 6899 1
= 6900 780
imp 6901 89
imp 6792 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6788 6907
imp 6908 89
imp 6898 6909
imp 6910 89
= 127 747
imp 1689 6912
= 5123 780
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
imp 5122 6918
imp 6919 89
imp 1695 6920
imp 6921 89
imp 6913 6922
imp 6923 89
= 1589 219
imp 6925 89
all 6926
imp 6927 89
+ 224 252
= 17 6929
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 6928 6934
imp 6935 89
imp 6936 89
imp 6807 6937
imp 6938 89
imp 6939 89
imp 232 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 1765 5715
imp 1838 6949
imp 6948 6950
imp 6924 6951
imp 6911 6952
imp 6818 6953
all 6954
all 6955
imp 6783 3948
* 51 1416
+ 6958 1
= 6959 1416
imp 6960 89
imp 6792 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6788 6966
imp 6967 89
imp 6957 6968
imp 6969 89
= 112 780
imp 1689 6971
= 1701 1416
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
imp 1699 6977
imp 6978 89
imp 1695 6979
imp 6980 89
imp 6972 6981
imp 6982 89
imp 6614 1767
imp 6948 6984
imp 6983 6985
imp 6970 6986
imp 6818 6987
all 6988
all 6989
all 6990
= 6793 1469
imp 6992 89
imp 6792 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 6788 6998
imp 6999 89
imp 6784 7000
imp 7001 89
imp 6948 6084
imp 1712 7003
imp 7002 7004
imp 6818 7005
all 7006
all 7007
all 7008
all 7009
= 1415 219
imp 7011 89
all 7012
imp 7013 89
+ 224 747
= 17 7015
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
imp 7014 7020
imp 7021 89
imp 7022 89
imp 6807 7023
imp 7024 89
imp 7025 89
imp 232 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 6728 1767
imp 6948 7035
imp 1712 7036
imp 6106 7037
imp 7034 7038
all 7039
all 7040
all 7041
all 7042
all 7043
imp 1827 1768
imp 1712 7045
imp 1688 7046
imp 1803 7047
all 7048
all 7049
all 7050
all 7051
all 7052
all 7053
spec 7054 0 2870
spec 7044 51 7055
spec 7010 252 7056
spec 6991 5 7057
spec 6956 51 7058
spec 6897 127 7059
spec 6851 1 7060
spec 287 216 2870
mp 6818 7061 7062
+ 6170 0
= 7064 252
imp 7065 89
imp 6788 7066
imp 7067 89
imp 6824 6845
+ 218 1
= 7070 576
imp 7071 89
imp 6792 7072
imp 7073 89
= 6880 747
imp 7075 89
imp 6792 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 6788 7081
imp 7082 89
imp 6879 7083
imp 7084 89
imp 7074 7085
all 7086
imp 6326 6614
all 7088
all 7089
spec 930 252 2870
spec 7090 51 7091
spec 7087 252 7092
spec 7069 0 7093
spec 293 0 2870
mp 6788 2870 7095
+ 6241 0
= 7097 1
+ 252 0
add0 252
law 7100
= 7097 2995
spec 56 252 2870
refl 7064
law 7104
subst 7102 6170 252 7103 7105
subst 7098 7099 252 7101 7106
mp 7065 7096 7107
intro 7108
mp 7068 7094 7109
mp 6831 7063 7110
mp 4422 7111 2870
mp 6818 7112 7062
+ 6159 0
= 7114 127
imp 7115 89
imp 6788 7116
imp 7117 89
imp 6797 6831
= 7070 569
imp 7120 89
imp 6792 7121
imp 7122 89
imp 7123 6891
all 7124
imp 6050 89
imp 480 7126
imp 7127 89
imp 7128 1838
all 7129
all 7130
spec 930 127 2870
spec 7131 51 7132
spec 7125 127 7133
spec 7119 0 7134
= 7064 1
add0 127
law 7137
= 7064 2995
spec 56 127 2870
refl 7114
law 7141
subst 7139 6159 127 7140 7142
subst 7136 6205 127 7138 7143
mp 7115 7096 7144
intro 7145
mp 7118 7135 7146
mp 6804 7113 7147
mp 5952 7148 2870
refl 5
law 7150
subst 961 5 1 7149 7151
refl 5982
law 7153
subst 6782 1 5 7152 7154
subst 6061 17 112 6781 7155
subst 5980 5982 127 6060 7156
= 1 5979
imp 5174 5998
imp 6481 7159
imp 5207 6309
imp 6540 7161
all 7162
imp 908 2591
= 944 780
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
imp 480 7169
imp 7170 89
imp 550 7171
imp 7172 89
imp 7164 7173
imp 7174 89
imp 7175 6323
imp 6614 7176
all 7177
all 7178
spec 1024 252 2870
spec 7179 216 7180
spec 7163 112 7181
spec 7160 5 7182
mp 6008 7183 2870
mp 4422 7184 2870
refl 5977
law 7186
subst 7158 5977 252 7185 7187
subst 5975 5977 127 7157 7188
mp 5974 2870 7189
intro 7190
gen 7191
mp 5954 5972 7192
intro 7193
dne 7194
mp 5973 2870 7195
intro 7196
gen 7197
mp 5954 5972 7198
intro 7199
dne 7200
mp 5939 2870 7201
intro 7202
gen 7203
mp 5922 5938 7204
intro 7205
dne 7206
mp 37 2870 7207
intro 7208
gen 7209
mp 5922 5938 7210
intro 7211
dne 7212
mp 104 2870 7213
intro 7214
spec 2532 1 2870
= 1457 747
imp 7217 89
imp 1455 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 1451 7223
imp 7224 89
imp 1447 7225
imp 7226 89
imp 1827 6984
imp 1712 7228
imp 7227 7229
imp 1803 7230
all 7231
all 7232
all 7233
all 7234
all 7235
all 7236
all 7237
subst 7238 5 0 2870 2870
mp 2530 7216 7239
subst 1001 0 1 7240 2870
mp 104 2870 7241
intro 7242
mp 2408 7215 7243
intro 7244
dne 7245
intro 7246
gen 7247
intro 7248
imp 914 2535
spec 7250 1 2870
imp 121 186
imp 797 7252
spec 5895 5 5896
spec 7253 17 7254
mp 436 7255 2870
spec 3882 17 3883
mp 643 7257 2870
mp 432 7256 7258
mp 480 7251 7259
intro 7260
gen 7261
mp 5859 7249 7262
intro 7263
gen 7264
intro 7265
gen 7266
mp 5878 5907 7267
mp 5860 5875 7268
mp 2536 5857 7269
intro 7270
spec 2481 1 2870
= 169 780
imp 7273 89
all 7274
imp 7275 89
imp 7276 1410
all 7277
all 7278
s 576
* 7280 5
s 7281
= 722 7282
imp 7283 89
all 7284
imp 7285 89
* 1 7282
+ 7287 112
= 17 7288
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 7286 7293
imp 7294 89
imp 7295 89
imp 7279 7296
imp 7297 89
imp 7298 89
imp 232 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
all 7308
imp 2431 89
all 7310
imp 7311 89
spec 892 216 2870
spec 7312 112 7313
imp 2507 89
all 7315
imp 7316 89
spec 940 0 2870
spec 7317 1 7318
imp 1765 89
all 7320
spec 978 1 2870
spec 977 216 7322
= 1754 0
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
imp 1753 7328
imp 7329 89
imp 1695 7330
imp 7331 89
imp 5908 7332
imp 7333 89
imp 7334 191
spec 2495 216 2870
spec 7335 1 7336
imp 1689 104
= 2735 5
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
imp 2734 7343
imp 7344 89
imp 1695 7345
imp 7346 89
imp 7338 7347
imp 7348 89
= 915 0
imp 7350 89
imp 914 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 550 7356
imp 7357 89
imp 910 7358
imp 7359 89
imp 1328 191
= 995 0
imp 7362 89
imp 993 7363
imp 7364 89
imp 7365 89
all 7366
imp 7367 89
imp 417 7368
imp 7369 89
imp 7361 7370
imp 7371 89
imp 7372 191
spec 2509 17 2870
spec 7373 5 7374
mp 7360 7375 2870
subst 7349 5 0 7376 2870
mp 7334 7337 7377
= 1477 1419
imp 7379 89
all 7380
imp 7381 89
+ 1424 569
= 17 7383
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
imp 7382 7388
imp 7389 89
imp 7390 89
imp 1413 7391
imp 7392 89
imp 7393 89
imp 232 7394
imp 7395 89
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
= 1507 0
imp 7403 89
imp 993 7404
imp 7405 89
imp 7406 89
all 7407
imp 7408 89
imp 417 7409
imp 7410 89
imp 1506 7411
imp 7412 89
= 5 17
imp 1689 7414
= 2735 112
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 2734 7420
imp 7421 89
imp 1695 7422
imp 7423 89
imp 7415 7424
imp 7425 89
= 2671 780
imp 7427 89
imp 2669 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
imp 2665 7433
imp 7434 89
imp 2661 7435
imp 7436 89
imp 6020 104
imp 7437 7438
imp 2659 7439
imp 7426 7440
imp 7413 7441
imp 7402 7442
= 169 1648
imp 7444 89
all 7445
imp 7446 89
imp 7447 1410
all 7448
all 7449
+ 7280 1
s 1469
* 7452 5
s 7453
= 7451 7454
imp 7455 89
all 7456
imp 7457 89
* 1 7454
+ 7459 576
= 17 7460
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
imp 7458 7465
imp 7466 89
imp 7467 89
imp 7450 7468
imp 7469 89
imp 7470 89
imp 232 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 1446 1328
= 7 569
imp 7481 89
all 7482
imp 7483 89
+ 1358 1
= 7485 0
imp 7486 89
imp 7484 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 2230 7492
imp 7493 89
imp 7480 7494
imp 7495 89
= 17 112
imp 1689 7497
= 2717 127
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
imp 2716 7503
imp 7504 89
imp 1695 7505
imp 7506 89
imp 7498 7507
imp 7508 89
= 5388 7454
imp 7510 89
all 7511
imp 7512 89
+ 7459 1416
= 17 7514
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
imp 7513 7519
imp 7520 89
imp 7521 89
imp 7450 7522
imp 7523 89
imp 7524 89
imp 232 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 3062 909
+ 2537 1
= 7535 1416
imp 7536 89
imp 3071 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
imp 3067 7542
imp 7543 89
imp 7534 7544
imp 7545 89
imp 1765 1001
imp 7546 7547
imp 7533 7548
imp 7509 7549
imp 7496 7550
imp 7479 7551
all 7552
= 169 2759
imp 7554 89
all 7555
imp 7556 89
imp 7557 1410
all 7558
all 7559
* 4006 5
s 7561
= 1415 7562
imp 7563 89
all 7564
imp 7565 89
* 1 7562
+ 7567 747
= 17 7568
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
imp 7566 7573
imp 7574 89
imp 7575 89
imp 7560 7576
imp 7577 89
imp 7578 89
imp 232 7579
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
= 1589 7562
imp 7588 89
all 7589
imp 7590 89
+ 7567 252
= 17 7592
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
imp 7591 7597
imp 7598 89
imp 7599 89
imp 7560 7600
imp 7601 89
imp 7602 89
imp 232 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 7035
imp 1712 7612
imp 2521 7613
imp 7587 7614
all 7615
all 7616
= 2671 0
imp 7618 89
imp 2669 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
imp 2665 7624
imp 7625 89
imp 2661 7626
imp 7627 89
= 1589 4010
imp 7629 89
all 7630
imp 7631 89
+ 4015 252
= 17 7633
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
imp 7632 7638
imp 7639 89
imp 7640 89
imp 4005 7641
imp 7642 89
imp 7643 89
imp 232 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
imp 7652 1768
imp 4254 7653
imp 7628 7654
imp 5387 7655
all 7656
all 7657
all 7658
imp 3062 1446
* 747 252
+ 7661 1
= 7662 0
imp 7663 89
imp 3071 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 3067 7669
imp 7670 89
imp 7660 7671
imp 7672 89
= 1589 4046
imp 7674 89
all 7675
imp 7676 89
+ 4051 252
= 17 7678
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
imp 7677 7683
imp 7684 89
imp 7685 89
imp 4042 7686
imp 7687 89
imp 7688 89
imp 232 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
imp 7697 6514
imp 1712 7698
imp 7673 7699
imp 5412 7700
all 7701
all 7702
all 7703
all 7704
= 1415 4165
imp 7706 89
all 7707
imp 7708 89
+ 4170 747
= 17 7710
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
imp 7709 7715
imp 7716 89
imp 7717 89
imp 4161 7718
imp 7719 89
imp 7720 89
imp 232 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
= 1589 4165
imp 7730 89
all 7731
imp 7732 89
+ 4170 252
= 17 7734
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
imp 7733 7739
imp 7740 89
imp 7741 89
imp 4161 7742
imp 7743 89
imp 7744 89
imp 232 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
all 7751
imp 7752 89
imp 7753 6563
imp 1712 7754
imp 2521 7755
imp 7729 7756
all 7757
all 7758
all 7759
all 7760
all 7761
imp 1827 6648
imp 1712 7763
imp 2521 7764
imp 1803 7765
all 7766
all 7767
all 7768
all 7769
all 7770
all 7771
spec 7772 569 2870
spec 7762 17 7773
spec 7705 5 7774
spec 7659 1 7775
spec 7617 252 7776
spec 7553 127 7777
spec 7443 112 7778
mp 1827 7779 2870
mp 7360 7780 2870
mp 1765 7781 2870
mp 1803 7782 2870
mp 7227 7783 2870
mp 1712 7784 2870
subst 1748 1 112 7785 5617
subst 5715 1 0 7378 7786
mp 1328 2870 7787
intro 7788
gen 7789
mp 7321 7323 7790
intro 7791
dne 7792
mp 908 2870 7793
intro 7794
gen 7795
mp 7316 7319 7796
intro 7797
dne 7798
mp 909 2870 7799
intro 7800
gen 7801
mp 7309 7314 7802
intro 7803
dne 7804
intro 7805
intro 7806
intro 7807
gen 7808
gen 7809
gen 7810
gen 7811
mp 2480 7272 7812
subst 1748 1 0 7813 5617
intro 7814
gen 7815
mp 2533 7271 7816
intro 7817
imp 909 1900
* 17 0
+ 7820 1
= 7821 0
imp 7822 89
imp 480 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 298 7828
imp 7829 89
imp 7819 7830
imp 7831 89
= 1070 0
imp 7833 89
imp 914 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 550 7839
imp 7840 89
imp 1069 7841
imp 7842 89
imp 7843 104
imp 7360 7844
= 147 0
imp 7846 89
imp 993 7847
imp 7848 89
imp 7849 89
all 7850
imp 7851 89
imp 417 7852
imp 7853 89
imp 1329 7854
imp 7855 89
imp 7372 104
imp 7856 7857
all 7858
all 7845
all 7860
spec 1086 0 2870
spec 7861 5 7862
spec 7859 1 7863
spec 7845 0 7864
mp 2507 7865 2870
intro 5674
mp 7819 2870 7867
* 5 0
+ 7869 0
= 7870 0
imp 7871 89
imp 298 7872
imp 7873 89
spec 7826 0 2870
mp 298 2870 2870
+ 7820 0
= 7877 1
+ 0 0
add0 0
law 7880
= 7877 2995
mul0 5
law 7883
refl 7870
law 7885
subst 7882 7869 0 7884 7886
subst 7878 7879 0 7881 7887
mp 7871 7876 7888
intro 7889
mp 7874 7875 7890
intro 7891
intro 7892
mp 7829 7868 7893
intro 7894
mp 7832 7866 7895
intro 7896
gen 7897
gen 7898
mp 2510 7818 7899
intro 7900
+ 70 0
= 7902 0
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
imp 298 7907
imp 7908 89
imp 298 7909
imp 7910 89
imp 7819 7911
imp 7912 89
= 1051 0
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
imp 797 7918
imp 7919 89
imp 550 7920
imp 7921 89
imp 910 7922
imp 7923 89
= 944 0
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
imp 480 7929
imp 7930 89
imp 550 7931
imp 7932 89
imp 1069 7933
imp 7934 89
imp 7935 104
imp 7924 7936
= 169 127
imp 7938 89
all 7939
imp 7940 89
* 127 1
+ 7942 17
= 7943 0
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
imp 7941 7948
imp 7949 89
imp 417 7950
imp 7951 89
imp 1329 7952
imp 7953 89
+ 7942 5
= 7955 0
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
imp 914 7960
imp 7961 89
imp 417 7962
imp 7963 89
imp 7361 7964
imp 7965 89
imp 7966 104
imp 7954 7967
all 7968
all 7937
all 7970
spec 1067 0 2870
spec 7971 5 7972
spec 7969 1 7973
spec 7937 0 7974
mp 2493 7975 2870
spec 7904 0 2870
mp 7871 7977 7888
intro 7978
mp 7906 7876 7979
intro 7980
intro 7981
mp 7910 7868 7982
intro 7983
mp 7913 7976 7984
intro 7985
gen 7986
gen 7987
mp 2496 7901 7988
intro 7989
imp 2452 89
all 7991
imp 7992 89
spec 2168 216 2870
spec 7993 1 7994
spec 7312 1 7313
= 894 252
imp 7997 89
imp 480 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 298 8003
imp 8004 89
imp 932 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
spec 940 17 2870
spec 8010 1 8011
= 0 51
imp 302 5666
spec 189 0 2870
spec 8014 51 8015
mp 6788 8016 7095
= 1477 7282
imp 8018 89
all 8019
imp 8020 89
+ 7287 569
= 17 8022
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
imp 8021 8027
imp 8028 89
imp 8029 89
imp 7279 8030
imp 8031 89
imp 8032 89
imp 232 8033
imp 8034 89
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
= 1507 569
imp 8042 89
imp 993 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 417 8048
imp 8049 89
imp 1506 8050
imp 8051 89
imp 3100 1131
imp 8052 8053
imp 8041 8054
= 169 1416
imp 8056 89
all 8057
imp 8058 89
imp 8059 1410
all 8060
all 8061
* 1414 5
s 8063
= 7451 8064
imp 8065 89
all 8066
imp 8067 89
* 1 8064
+ 8069 576
= 17 8070
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
imp 8068 8075
imp 8076 89
imp 8077 89
imp 8062 8078
imp 8079 89
imp 8080 89
imp 232 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 1446 909
* 252 17
+ 8091 1
= 8092 576
imp 8093 89
imp 7484 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 2230 8099
imp 8100 89
imp 8090 8101
imp 8102 89
imp 8103 2464
imp 8089 8104
all 8105
imp 1838 2464
imp 1827 8107
all 8108
all 8109
imp 2412 1328
= 8 569
imp 8112 89
all 8113
imp 8114 89
= 1477 1395
imp 8116 89
all 8117
imp 8118 89
imp 8119 89
imp 8115 8120
imp 8121 89
imp 8122 89
imp 7307 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 2230 8128
imp 2417 8129
imp 8130 89
imp 7480 8131
imp 8132 89
imp 8133 89
imp 8111 8134
imp 8135 89
imp 1445 191
= 8 576
imp 8138 89
all 8139
imp 8140 89
= 7451 1395
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
imp 8141 8146
imp 8147 89
imp 8148 89
imp 2431 8149
imp 8150 89
imp 8151 89
all 8152
imp 8153 89
imp 1451 8154
imp 2417 8155
imp 8156 89
imp 8137 8157
imp 8158 89
imp 8159 89
imp 2413 8160
imp 8161 89
imp 6614 2464
imp 1616 8163
all 8164
all 8165
all 8166
imp 8162 8167
imp 2543 8168
spec 2472 127 2870
spec 8169 112 8170
mp 2544 8171 2870
mp 8136 8172 2870
spec 8110 17 8173
spec 8106 5 8174
spec 8055 1 8175
mp 1616 8176 2870
mp 2463 8177 2870
mp 1765 8178 2870
imp 3100 191
imp 8052 8180
imp 8041 8181
imp 8103 2474
imp 8089 8183
all 8184
imp 1838 2474
imp 1827 8186
all 8187
all 8188
imp 6614 2474
imp 1616 8190
all 8191
all 8192
all 8193
spec 8194 112 2870
spec 8189 17 8195
spec 8185 5 8196
spec 8182 1 8197
mp 1616 8198 2870
mp 2463 8199 2870
mp 1765 8200 2870
subst 1748 1 0 8201 5617
subst 2531 1 51 8179 8202
mp 8013 8017 8203
mp 89 2870 8204
intro 8205
gen 8206
mp 7321 7323 8207
intro 8208
dne 8209
mp 89 2870 8210
intro 8211
gen 8212
mp 5935 8012 8213
intro 8214
dne 8215
mp 89 2870 8216
intro 8217
gen 8218
mp 7311 7996 8219
intro 8220
dne 8221
mp 89 2870 8222
intro 8223
gen 8224
mp 7992 7995 8225
intro 8226
dne 8227
intro 8228
dne 8229
intro 8230
gen 8231
mp 2482 7990 8232
intro 8233
spec 2182 1 2870
imp 337 1001
imp 121 8236
spec 214 5 2870
spec 8237 51 8238
imp 1906 89
imp 2085 89
imp 8241 2128
spec 1999 51 2870
spec 8242 5 8243
= 1589 252
imp 8245 89
all 8246
imp 8247 89
spec 181 127 2870
* 112 216
+ 8250 1
= 8251 252
imp 8252 89
all 8253
imp 8254 89
= 1589 8250
imp 8256 89
all 8257
imp 8258 89
* 127 216
= 1477 8260
imp 8261 89
all 8262
imp 8263 89
+ 8260 1
= 8265 5
imp 8266 89
all 8267
imp 8268 89
imp 8269 6152
imp 8264 8270
= 7451 17
imp 8272 89
all 8273
imp 8274 89
= 7451 5
imp 8276 89
all 8277
imp 8278 89
imp 108 8279
imp 8275 8280
all 8281
* 17 216
spec 125 618 2870
spec 8282 8283 8284
spec 8271 127 8285
= 5976 1
+ 17 17
= 1 8250
= 8250 1
* 17 2920
* 112 2920
= 8292 1
* 17 51
+ 8294 8294
* 112 51
+ 8296 8296
= 8297 1
+ 17 8294
+ 112 8296
= 8300 113
spec 53 17 2870
refl 8299
law 8303
subst 8301 8294 17 8302 8304
+ 1 8296
= 8297 8306
refl 8295
law 8308
subst 8307 8294 17 8302 8309
subst 8298 8299 8288 8305 8310
* 112 289
+ 8296 311
= 8312 8313
* 127 8
+ 994 7942
= 8315 8316
all 8317
spec 74 17 2870
spec 8318 51 8319
spec 8314 51 8320
subst 8293 8295 8288 8311 8321
= 8250 311
refl 8283
law 8324
subst 8323 216 2920 2966 8325
subst 8290 8291 8288 8322 8326
subst 8289 8283 8288 8327 8325
* 2920 17
* 2920 112
= 8330 1
+ 6269 6269
+ 6183 6183
= 8333 1
+ 17 6269
+ 112 6183
= 8336 113
spec 56 17 2870
refl 8335
law 8339
subst 8337 6269 17 8338 8340
+ 1 6183
= 8333 8342
refl 8332
law 8344
subst 8343 6269 17 8338 8345
subst 8334 8335 8288 8341 8346
spec 2940 17 2947
subst 8331 8332 8288 8347 8348
= 5976 1209
refl 5981
law 8351
subst 8350 216 2920 2966 8352
subst 8287 8329 8288 8349 8353
subst 8287 8288 8283 8328 8354
= 1 5976
subst 8356 5981 8288 8354 8352
subst 8290 8288 5981 8357 8327
= 169 1414
imp 8359 89
all 8360
imp 8361 89
imp 8362 1410
all 8363
all 8364
* 252 216
s 8366
+ 8367 1
s 846
* 8369 5
s 8370
= 8368 8371
imp 8372 89
all 8373
imp 8374 89
* 1 8371
+ 8376 8366
= 17 8377
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
imp 8375 8382
imp 8383 89
imp 8384 89
imp 8365 8385
imp 8386 89
imp 8387 89
imp 232 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
all 8394
imp 8395 89
= 619 618
imp 8397 89
all 8398
imp 8399 89
imp 2412 1446
= 722 8064
imp 8402 89
all 8403
imp 8404 89
+ 8069 112
= 17 8406
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 8405 8411
imp 8412 89
imp 8413 89
imp 8062 8414
imp 8415 89
imp 8416 89
imp 232 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8425 8149
imp 8426 89
imp 8427 89
all 8428
imp 8429 89
imp 1451 8430
imp 2417 8431
imp 8432 89
imp 1447 8433
imp 8434 89
imp 8435 89
imp 8401 8436
imp 8437 89
= 1589 620
imp 8439 89
all 8440
imp 8441 89
= 169 1478
imp 8443 89
all 8444
imp 8445 89
imp 8446 1410
all 8447
all 8448
s 7280
* 8450 5
s 8451
= 722 8452
imp 8453 89
all 8454
imp 8455 89
* 1 8452
+ 8457 112
= 17 8458
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
imp 8456 8463
imp 8464 89
imp 8465 89
imp 8449 8466
imp 8467 89
imp 8468 89
imp 232 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 8477 6152
imp 8442 8478
imp 8438 8479
imp 2417 8480
imp 2412 1445
= 722 1480
imp 8483 89
all 8484
imp 8485 89
+ 1485 112
= 17 8487
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
imp 8486 8492
imp 8493 89
imp 8494 89
imp 1476 8495
imp 8496 89
imp 8497 89
imp 232 8498
imp 8499 89
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
all 8504
imp 8505 89
= 8 747
imp 8507 89
all 8508
imp 8509 89
= 1415 1395
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
imp 8510 8515
imp 8516 89
imp 8517 89
imp 8506 8518
imp 8519 89
imp 8520 89
all 8521
imp 8522 89
imp 2665 8523
imp 2417 8524
imp 8525 89
imp 2661 8526
imp 8527 89
imp 8528 89
imp 8482 8529
imp 8530 89
imp 2431 8279
imp 6148 8532
imp 8531 8533
imp 2417 8534
all 8535
imp 2412 908
imp 3062 908
imp 1588 2281
imp 8539 89
imp 8540 89
imp 232 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
all 8547
imp 8548 89
= 8 780
imp 8550 89
all 8551
imp 8552 89
= 2635 1395
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
imp 8553 8558
imp 8559 89
imp 8560 89
imp 8549 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 3067 8566
imp 2417 8567
imp 8568 89
imp 8538 8569
imp 8570 89
imp 8571 89
imp 8537 8572
imp 8573 89
= 1415 5
imp 8575 89
all 8576
imp 8577 89
imp 2431 8578
imp 2321 8579
imp 8574 8580
imp 2417 8581
all 8582
all 8583
= 1589 1395
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
imp 2296 8589
imp 8590 89
imp 8591 89
imp 8549 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
imp 417 8597
imp 2417 8598
imp 8599 89
imp 1506 8600
imp 8601 89
imp 8602 89
imp 8537 8603
imp 8604 89
imp 2431 2325
imp 2321 8606
imp 8605 8607
imp 2417 8608
all 8609
all 8610
all 8611
spec 2349 216 2870
spec 8612 127 8613
spec 8584 112 8614
spec 8536 356 8615
spec 8481 8283 8616
mp 2417 8617 2881
mp 8136 8618 2870
spec 92 356 2870
mp 8400 8619 8620
s 8250
+ 8622 1
= 8623 8452
imp 8624 89
all 8625
imp 8626 89
+ 8457 8250
= 17 8628
imp 8629 89
all 8630
imp 8631 89
imp 8632 89
imp 8627 8633
imp 8634 89
imp 8635 89
imp 8449 8636
imp 8637 89
imp 8638 89
imp 232 8639
imp 8640 89
imp 8641 89
all 8642
imp 8643 89
imp 8644 89
all 8645
imp 8646 89
imp 7307 8647
imp 850 1410
all 8649
all 8650
= 8623 859
imp 8652 89
all 8653
imp 8654 89
+ 864 8250
= 17 8656
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
imp 8655 8661
imp 8662 89
imp 8663 89
imp 8651 8664
imp 8665 89
imp 8666 89
imp 232 8667
imp 8668 89
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
all 8673
imp 8674 89
imp 2431 8675
all 8676
spec 887 216 2870
spec 8677 112 8678
spec 8648 17 8679
mp 1616 8680 2870
mp 8396 8621 8681
subst 6152 8283 5981 8358 8682
subst 6152 5981 8283 8355 8683
mp 8259 8286 8684
imp 1906 8255
imp 8255 1906
imp 8687 89
imp 8686 8688
= 995 569
imp 8690 89
all 8691
imp 8692 89
imp 337 8693
imp 8693 337
imp 8695 89
imp 8694 8696
imp 8697 89
imp 8052 8698
imp 417 8699
* 252 5
+ 8701 1
= 8702 576
imp 8703 89
all 8704
imp 8705 89
imp 204 8706
imp 8706 204
imp 8708 89
imp 8707 8709
imp 8710 89
imp 8103 8711
imp 2230 8712
all 8713
all 6616
imp 8715 89
imp 204 8716
imp 8716 204
imp 8718 89
imp 8717 8719
imp 8720 89
imp 1838 8721
imp 550 8722
all 8723
all 8724
spec 2384 127 2870
spec 8725 17 8726
spec 8714 5 8727
spec 8700 216 8728
imp 7307 302
imp 2431 302
all 8731
spec 1388 216 2870
mp 1695 8733 3902
spec 8732 112 8734
spec 8730 17 8735
mp 1616 8736 2870
mp 550 8729 8737
mp 2463 8738 2870
mp 8686 2870 2870
intro 8740
intro 8741
mp 8689 8739 8742
intro 8743
dne 8744
mp 1906 8745 2870
mp 8255 8685 8746
mp 8248 8249 8747
intro 8748
mp 8240 8244 8749
mp 1899 8239 8750
+ 8296 1
= 8752 252
imp 8753 89
all 8754
imp 8755 89
imp 298 8756
imp 8756 298
imp 8758 89
imp 8757 8759
spec 8700 51 8728
mp 550 8761 8737
mp 2463 8762 2870
mp 8758 2870 2870
intro 8764
intro 8765
mp 8760 8763 8766
intro 8767
dne 8768
= 113 252
imp 8770 89
all 8771
imp 8772 89
= 8752 112
imp 8774 89
all 8775
imp 8776 89
* 127 51
+ 8778 1
= 8779 127
imp 8780 89
all 8781
imp 8782 89
= 8779 5
imp 8784 89
all 8785
imp 8786 89
imp 692 8787
imp 8783 8788
* 252 51
+ 8790 1
= 8791 17
imp 8792 89
all 8793
imp 8794 89
= 8791 5
imp 8796 89
all 8797
imp 8798 89
imp 108 8799
imp 8795 8800
all 8801
spec 125 8294 2870
spec 8802 17 8803
spec 8789 127 8804
= 8294 17
= 8296 1
imp 8807 8787
spec 110 8294 2870
spec 8808 17 8809
mp 8806 8810 8302
mp 8777 8805 8811
= 2244 252
imp 8813 89
all 8814
imp 8815 89
= 128 569
imp 8817 89
all 8818
imp 8819 89
+ 569 1
= 8821 5
imp 8822 89
all 8823
imp 8824 89
imp 8825 692
imp 8820 8826
= 2244 17
imp 8828 89
all 8829
imp 8830 89
imp 108 5714
imp 8831 8832
all 8833
spec 125 17 2870
spec 8834 127 8835
spec 8827 127 8836
imp 7307 8115
imp 8816 8838
imp 8438 8839
imp 1451 8840
= 25 569
imp 8842 89
all 8843
imp 8844 89
imp 2431 8141
imp 8845 8846
imp 8531 8847
imp 2665 8848
all 8849
imp 2431 8510
imp 432 8851
imp 8574 8852
imp 3067 8853
all 8854
all 8855
imp 2431 421
imp 432 8857
imp 8605 8858
imp 417 8859
all 8860
all 8861
all 8862
spec 2406 216 2870
spec 8863 127 8864
spec 8856 112 8865
spec 8850 112 8866
spec 8841 17 8867
= 0 127
imp 8869 89
= 2 252
imp 8871 89
all 8872
imp 8873 89
spec 5668 127 5669
spec 97 127 2870
mp 8874 8875 8876
subst 191 0 127 2870 5674
mp 1446 2870 8878
intro 8879
mp 8870 8877 8880
mp 2230 8868 8881
mp 8136 8882 2870
mp 6261 8883 6295
mp 1616 8884 2870
mp 8773 8837 8885
= 127 127
= 252 1
imp 8888 8825
spec 110 127 2870
spec 8889 127 8890
refl 127
law 8892
mp 8887 8891 8893
mp 8816 8886 8894
mp 8773 8812 8895
mp 8756 8769 8896
mp 298 8751 8897
subst 7349 5 51 8898 2870
mp 2181 8235 8899
intro 8900
intro 8901
intro 8902
gen 8903
gen 8904
gen 8905
intro 8906
intro 8907
gen 8908
gen 8909
mp 2473 8234 8910
intro 8911
imp 2248 89
= 217 569
imp 8914 89
all 8915
imp 8916 89
= 8821 51
imp 8918 89
all 8919
imp 8920 89
imp 8921 1328
* 5 1469
s 8923
+ 8924 1
= 8925 258
imp 8926 89
all 8927
imp 8928 89
+ 263 8923
= 127 8930
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
imp 8929 8935
imp 8936 89
imp 251 8937
imp 7276 8938
all 8939
all 8940
imp 8941 7296
imp 8942 89
imp 8943 89
imp 232 8944
imp 8945 89
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
= 1477 815
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 8115 8957
imp 8958 89
imp 8959 89
imp 8952 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 2230 8965
imp 8917 8966
imp 8967 89
imp 7480 8968
imp 8969 89
imp 8970 89
imp 8922 8971
imp 8972 89
= 113 127
imp 8974 89
all 8975
imp 8976 89
imp 1162 2265
all 8978
all 8979
imp 8980 1197
imp 8981 89
imp 8982 89
imp 232 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 8991 2296
imp 8977 8992
imp 8973 8993
imp 2230 8994
imp 8917 8995
= 217 576
imp 8997 89
all 8998
imp 8999 89
+ 576 1
= 9001 51
imp 9002 89
all 9003
imp 9004 89
imp 9005 1446
* 5 1390
s 9007
+ 9008 1
= 9009 258
imp 9010 89
all 9011
imp 9012 89
+ 263 9007
= 127 9014
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
imp 9013 9019
imp 9020 89
imp 251 9021
imp 8059 9022
all 9023
all 9024
imp 9025 8414
imp 9026 89
imp 9027 89
imp 232 9028
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
= 7451 1163
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
imp 8141 9041
imp 9042 89
imp 9043 89
imp 9036 9044
imp 9045 89
imp 9046 89
all 9047
imp 9048 89
imp 1451 9049
imp 9000 9050
imp 9051 89
imp 1447 9052
imp 9053 89
imp 9054 89
imp 9006 9055
imp 9056 89
= 25 252
imp 9058 89
all 9059
imp 9060 89
imp 740 8938
all 9062
all 9063
imp 9064 834
imp 9065 89
imp 9066 89
imp 232 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
all 9073
imp 9074 89
imp 9075 8115
imp 9061 9076
imp 9057 9077
imp 1451 9078
imp 9000 9079
all 9080
= 217 747
imp 9082 89
all 9083
imp 9084 89
+ 747 1
= 9086 51
imp 9087 89
all 9088
imp 9089 89
imp 9090 908
imp 2660 908
* 5 1648
s 9093
+ 9094 1
= 9095 258
imp 9096 89
all 9097
imp 9098 89
+ 263 9093
= 127 9100
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
imp 9099 9105
imp 9106 89
imp 251 9107
imp 1585 9108
all 9109
all 9110
imp 9111 2281
imp 9112 89
imp 9113 89
imp 232 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
= 1415 1251
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
imp 8510 9127
imp 9128 89
imp 9129 89
imp 9122 9130
imp 9131 89
imp 9132 89
all 9133
imp 9134 89
imp 2665 9135
imp 9085 9136
imp 9137 89
imp 9092 9138
imp 9139 89
imp 9140 89
imp 9091 9141
imp 9142 89
imp 740 9022
all 9144
all 9145
imp 9146 834
imp 9147 89
imp 9148 89
imp 232 9149
imp 9150 89
imp 9151 89
all 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 9157 8141
imp 432 9158
imp 9143 9159
imp 2665 9160
imp 9085 9161
all 9162
all 9163
= 217 780
imp 9165 89
all 9166
imp 9167 89
+ 780 1
= 9169 51
imp 9170 89
all 9171
imp 9172 89
imp 9173 908
* 5 2759
s 9175
+ 9176 1
= 9177 258
imp 9178 89
all 9179
imp 9180 89
+ 263 9175
= 127 9182
imp 9183 89
all 9184
imp 9185 89
imp 9186 89
imp 9181 9187
imp 9188 89
imp 251 9189
imp 1585 9190
all 9191
all 9192
imp 9193 2281
imp 9194 89
imp 9195 89
imp 232 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
= 1589 2250
imp 9205 89
all 9206
imp 9207 89
imp 9208 89
imp 2296 9209
imp 9210 89
imp 9211 89
imp 9204 9212
imp 9213 89
imp 9214 89
all 9215
imp 9216 89
imp 417 9217
imp 9168 9218
imp 9219 89
imp 1506 9220
imp 9221 89
imp 9222 89
imp 9174 9223
imp 9224 89
imp 740 9108
all 9226
all 9227
imp 9228 834
imp 9229 89
imp 9230 89
imp 232 9231
imp 9232 89
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
imp 9239 421
imp 432 9240
imp 9225 9241
imp 417 9242
imp 9168 9243
all 9244
all 9245
all 9246
spec 2394 127 2870
spec 9247 112 9248
spec 9164 17 9249
spec 9081 5 9250
spec 8996 1 9251
imp 8825 89
imp 9253 7484
spec 616 127 2870
spec 9254 51 9255
mp 8913 9256 2870
mp 2243 9252 9257
mp 417 9258 2870
mp 2317 9259 2870
mp 432 9260 2870
mp 1280 9261 2870
mp 421 2870 9262
intro 9263
imp 236 1266
all 9265
all 9266
imp 9267 1119
imp 9268 89
imp 9269 89
imp 232 9270
imp 9271 89
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 236 2265
all 9279
all 9280
imp 9281 1119
imp 9282 89
imp 9283 89
imp 232 9284
imp 9285 89
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
imp 9292 1131
spec 1133 127 2870
spec 9293 1 9294
imp 568 2265
all 9296
all 9297
* 356 5
s 9299
= 619 9300
imp 9301 89
all 9302
imp 9303 89
* 1 9300
+ 9305 127
= 17 9306
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
imp 9304 9311
imp 9312 89
imp 9313 89
imp 9298 9314
imp 9315 89
imp 9316 89
imp 232 9317
imp 9318 89
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
all 9323
imp 9324 89
= 25 0
imp 9326 89
all 9327
imp 9328 89
spec 2396 5 2870
imp 8921 191
imp 1446 191
imp 9075 8960
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 2230 9337
imp 8917 9338
imp 9339 89
imp 9332 9340
imp 9341 89
imp 9342 89
imp 9331 9343
imp 9344 89
imp 9345 191
imp 8921 9346
imp 9005 191
= 722 1163
imp 9349 89
all 9350
imp 9351 89
imp 9352 89
imp 337 9353
imp 9354 89
imp 9355 89
imp 9157 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 298 9361
imp 9000 9362
imp 9363 89
imp 932 9364
imp 9365 89
imp 9366 89
imp 9348 9367
imp 9368 89
imp 9369 191
imp 9005 9370
all 9371
spec 2401 127 2870
spec 9372 112 9373
spec 9347 17 9374
mp 2248 9375 2870
mp 2317 9376 2870
subst 121 17 0 9377 2870
mp 9329 9330 9378
subst 9325 5 0 9379 2870
mp 9278 9295 9380
subst 1748 1 51 9381 5617
subst 2296 51 1 9382 2870
mp 421 2870 9383
intro 9384
mp 8913 9264 9385
intro 9386
dne 9387
intro 9388
intro 9389
intro 9390
intro 9391
gen 9392
gen 9393
gen 9394
gen 9395
gen 9396
mp 2407 8912 9397
intro 9398
mp 1954 2870 2870
intro 9400
intro 9401
mp 1989 2870 9402
intro 9403
dne 9404
mp 1953 9405 2870
intro 9406
intro 9407
gen 9408
gen 9409
gen 9410
mp 2402 9399 9411
intro 9412
spec 214 1 2870
spec 213 0 9414
mp 2138 9415 2870
mp 97 9416 5900
intro 9417
gen 9418
mp 2397 9413 9419
intro 9420
imp 9345 9337
imp 2230 9422
imp 8917 9423
imp 9369 9361
imp 298 9425
imp 9000 9426
all 9427
spec 1995 127 2870
spec 9428 112 9429
spec 9424 17 9430
mp 2243 9431 2870
mp 417 9432 2870
mp 2317 9433 2870
= 128 17
imp 9435 89
all 9436
imp 9437 89
imp 108 692
imp 9438 9439
all 9440
spec 125 5 2870
spec 9441 1 9442
spec 123 127 9443
imp 8980 1233
imp 9445 89
imp 9446 89
imp 232 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
= 128 252
imp 9456 89
all 9457
imp 9458 89
imp 1585 8938
all 9460
all 9461
imp 9462 1605
imp 9463 89
imp 9464 89
imp 232 9465
imp 9466 89
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
imp 8952 121
imp 9473 9474
imp 9459 9475
imp 2665 9476
= 2244 569
imp 9478 89
all 9479
imp 9480 89
imp 7276 9022
all 9482
all 9483
= 619 7282
imp 9485 89
all 9486
imp 9487 89
+ 7287 127
= 17 9489
imp 9490 89
all 9491
imp 9492 89
imp 9493 89
imp 9488 9494
imp 9495 89
imp 9496 89
imp 9484 9497
imp 9498 89
imp 9499 89
imp 232 9500
imp 9501 89
imp 9502 89
all 9503
imp 9504 89
imp 9505 89
all 9506
imp 9507 89
imp 9036 108
imp 9508 9509
imp 9481 9510
imp 3067 9511
all 9512
= 289 780
imp 9514 89
all 9515
imp 9516 89
= 8821 112
imp 9518 89
all 9519
imp 9520 89
imp 8059 9108
all 9522
all 9523
= 619 8064
imp 9525 89
all 9526
imp 9527 89
+ 8069 127
= 17 9529
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
imp 9528 9534
imp 9535 89
imp 9536 89
imp 9524 9537
imp 9538 89
imp 9539 89
imp 232 9540
imp 9541 89
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
all 9546
imp 9547 89
imp 1162 9108
all 9549
all 9550
imp 9551 1197
imp 9552 89
imp 9553 89
imp 232 9554
imp 9555 89
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9562 108
imp 9548 9563
imp 9521 9564
imp 9517 9565
all 9566
all 9567
imp 9193 2207
imp 9569 89
imp 9570 89
imp 232 9571
imp 9572 89
imp 9573 89
all 9574
imp 9575 89
imp 9576 89
all 9577
imp 9578 89
imp 1162 9190
all 9580
all 9581
imp 9582 1197
imp 9583 89
imp 9584 89
imp 232 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
all 9591
imp 9592 89
imp 9593 108
imp 9579 9594
imp 132 9595
imp 3953 9596
all 9597
all 9598
all 9599
spec 2238 252 2870
spec 9600 17 9601
spec 9568 112 9602
spec 9513 5 9603
spec 9477 1 9604
imp 2085 302
imp 1695 9606
imp 108 302
imp 298 9608
all 9609
spec 125 51 2870
spec 9610 216 9611
spec 9607 252 9612
spec 102 51 2870
mp 1695 9613 9614
mp 8917 9615 2870
mp 1451 9605 9616
mp 8977 9617 2870
mp 9455 9618 2870
mp 2292 9619 2870
mp 108 9444 9620
mp 2296 9621 2870
intro 9622
mp 2300 2870 2870
intro 9624
intro 9625
mp 2302 2870 9626
intro 9627
dne 9628
mp 2300 9623 9629
intro 9630
mp 2296 2870 2870
intro 9632
intro 9633
mp 2302 2870 9634
intro 9635
dne 9636
mp 2296 9631 9637
intro 9638
mp 2303 2870 2870
intro 9640
intro 9641
mp 2305 2870 9642
intro 9643
dne 9644
mp 2303 9639 9645
intro 9646
mp 2292 2870 2870
intro 9648
intro 9649
mp 2305 2870 9650
intro 9651
dne 9652
mp 2292 9647 9653
intro 9654
mp 2306 9655 2870
mp 9061 2870 9656
intro 9657
gen 9658
mp 2308 9434 9659
intro 9660
dne 9661
intro 9662
intro 9663
intro 9664
intro 9665
intro 9666
gen 9667
gen 9668
gen 9669
gen 9670
gen 9671
mp 2395 9421 9672
intro 9673
all 917
imp 9675 89
= 1070 406
imp 9677 89
all 9678
imp 9679 89
= 147 984
imp 9681 89
all 9682
imp 9683 89
= 1507 5
imp 9685 89
all 9686
imp 9687 89
= 147 5
imp 9689 89
all 9690
imp 9691 89
imp 9688 9692
imp 9684 9693
+ 1289 1
= 9695 17
imp 9696 89
all 9697
imp 9698 89
= 9695 5
imp 9700 89
all 9701
imp 9702 89
imp 108 9703
imp 9699 9704
all 9705
spec 125 70 2870
spec 9706 69 9707
spec 9694 112 9708
= 113 112
imp 9710 89
all 9711
imp 9712 89
= 147 994
imp 9714 89
all 9715
imp 9716 89
imp 108 9717
imp 6261 9718
= 8092 8701
imp 9720 89
all 9721
imp 9722 89
imp 108 9723
imp 8816 9724
all 9725
* 569 17
+ 9727 1
= 9728 148
imp 9729 89
all 9730
imp 9731 89
imp 108 9732
imp 9521 9733
all 9734
all 9735
spec 157 17 2870
spec 9736 17 9737
spec 9726 1 9738
spec 9719 5 9739
spec 92 17 2870
mp 9713 9740 9741
mp 204 9742 2870
mp 9680 9709 9743
imp 999 89
all 9745
imp 9746 89
imp 417 9747
imp 9748 89
imp 7361 9749
imp 9750 89
all 997
imp 9752 89
imp 9751 9753
= 894 569
imp 9755 89
imp 480 9756
imp 9757 89
imp 9758 89
all 9759
imp 9760 89
imp 298 9761
imp 9762 89
imp 932 9763
imp 9764 89
all 9756
imp 9766 89
imp 9765 9767
all 9768
spec 1047 112 2870
spec 9769 17 9770
spec 9754 5 9771
mp 926 9772 2870
mp 9676 9744 9773
intro 9774
mp 2375 2870 9775
= 619 127
imp 9777 89
all 9778
imp 9779 89
spec 181 112 2870
= 619 148
imp 9782 89
all 9783
imp 9784 89
= 1589 146
imp 9786 89
all 9787
imp 9788 89
imp 9692 6142
imp 9789 9790
spec 6155 70 6156
spec 9791 112 9792
* 112 168
+ 9794 1
= 9795 148
imp 9796 89
all 9797
imp 9798 89
= 619 9794
imp 9800 89
all 9801
imp 9802 89
* 127 356
= 1589 9804
imp 9805 89
all 9806
imp 9807 89
+ 9804 1
= 9809 5
imp 9810 89
all 9811
imp 9812 89
imp 9813 6142
imp 9808 9814
spec 6155 2363 6156
spec 9815 70 9816
* 127 6
= 1589 9818
imp 9819 89
all 9820
imp 9821 89
imp 9751 9822
imp 417 9823
= 1477 2363
imp 9825 89
all 9826
imp 9827 89
imp 9765 9828
imp 298 9829
all 9830
spec 2371 112 2870
spec 9831 17 9832
spec 9824 5 9833
mp 550 9834 2870
mp 926 9835 2870
mp 9803 9817 9836
= 9809 994
imp 9838 89
all 9839
imp 9840 89
imp 5892 9841
imp 6261 9842
spec 9726 6 9738
spec 9843 1 9844
mp 9713 9845 9741
imp 204 89
spec 616 1 2870
spec 615 5 9848
mp 9847 9849 2870
mp 186 9846 9850
mp 9799 9837 9851
mp 9785 9793 9852
mp 2374 9853 2870
mp 9780 9781 9854
intro 9855
dne 9856
intro 9857
mp 2376 9776 9858
intro 9859
intro 9860
intro 9861
gen 9862
gen 9863
gen 9864
gen 9865
mp 2385 9674 9866
intro 9867
mp 933 2870 2870
intro 9869
intro 9870
mp 935 2870 9871
intro 9872
dne 9873
mp 298 9874 2870
+ 5 406
s 9876
+ 9877 1
= 9878 9794
imp 9879 89
all 9880
imp 9881 89
= 619 9877
imp 9883 89
all 9884
imp 9885 89
+ 17 984
s 9887
= 1589 9888
imp 9889 89
all 9890
imp 9891 89
+ 9888 1
= 9893 5
imp 9894 89
all 9895
imp 9896 89
imp 9897 6142
imp 9892 9898
+ 1 69
s 9900
spec 6155 9901 6156
spec 9899 2363 9902
= 356 9901
spec 6189 9901 6190
= 618 193
= 502 1
+ 1 2139
= 1 9876
= 9876 8
= 311 1209
spec 66 17 2870
spec 9911 5 9912
refl 9900
law 9914
subst 9910 69 2139 9913 9915
subst 9909 9900 9908 9916 9915
+ 2139 1
* 17 112
+ 9919 1
+ 1 9919
= 9920 9921
spec 15 2139 2870
spec 9922 1 9923
= 502 13
refl 894
law 9926
subst 9925 69 2139 9913 9927
subst 9907 9918 9908 9924 9928
subst 9907 9908 9900 9917 9929
= 1 502
subst 9931 894 112 2870 9927
subst 5715 894 9900 9930 9932
refl 356
law 9934
subst 9906 112 9900 9933 9935
mp 9904 9905 9936
mp 9886 9903 9937
+ 112 406
+ 9939 1
= 9940 9794
imp 9941 89
all 9942
imp 9943 89
= 9878 9939
imp 9945 89
all 9946
imp 9947 89
+ 127 984
= 9893 9949
imp 9950 89
all 9951
imp 9952 89
+ 9949 1
= 9954 5
imp 9955 89
all 9956
imp 9957 89
imp 9958 9897
imp 9953 9959
+ 112 1358
s 9961
+ 9962 1
= 9963 17
imp 9964 89
all 9965
imp 9966 89
= 9963 5
imp 9968 89
all 9969
imp 9970 89
imp 108 9971
imp 9967 9972
all 9973
+ 17 69
spec 125 9901 2870
spec 9974 9975 9976
spec 9960 2363 9977
= 915 406
imp 9979 89
all 9980
imp 9981 89
+ 127 5
= 9893 9983
imp 9984 89
all 9985
imp 9986 89
imp 9688 9987
imp 7941 9988
+ 112 17
s 9990
+ 9991 1
= 9992 532
imp 9993 89
all 9994
imp 9995 89
imp 108 9996
imp 983 9997
all 9998
spec 2361 1 2870
spec 2360 17 10000
spec 9999 69 10001
spec 9989 69 10002
mp 480 10003 2870
spec 92 69 2870
mp 9982 10004 10005
mp 9948 9978 10006
= 9975 2363
= 9939 1
imp 10009 9958
spec 110 9975 2870
spec 10010 2363 10011
+ 2139 17
= 1 9794
= 9794 1
* 17 2941
+ 51 17
* 112 10017
= 10018 1
+ 17 2139
+ 1 112
= 113 10021
spec 15 17 2870
spec 10022 2139 10023
+ 8294 69
+ 8296 406
= 10026 1
= 9939 113
refl 9975
law 10029
subst 10028 69 2139 9913 10030
+ 1 406
= 10026 10032
refl 10025
law 10034
subst 10033 8294 17 8302 10035
subst 10027 9975 10020 10031 10036
spec 8314 5 8320
subst 10019 10025 10020 10037 10038
subst 10019 10020 10013 10024 10039
= 9794 311
= 168 1
= 25 42
spec 15 5 2870
spec 10043 51 10044
+ 17 51
= 1 10046
= 10046 1
+ 5 0
s 10049
+ 17 0
s 10051
= 10052 193
add0 5
law 10054
refl 10050
law 10056
subst 10053 10049 5 10055 10057
addS 5 0
law 10059
subst 10048 10050 6 10058 10060
refl 2899
law 10062
subst 10047 2899 6 10061 10063
subst 10042 2899 2941 10045 10064
refl 2363
law 10066
subst 10041 6 2941 10065 10067
subst 10015 10016 10013 10040 10068
subst 10014 2363 10013 10069 10067
subst 10009 10020 10013 10024 10031
subst 10009 10013 2363 10070 10071
mp 10008 10012 10072
mp 9944 10007 10073
mp 9882 9938 10074
intro 10075
mp 895 2870 2870
intro 10077
intro 10078
mp 897 2870 10079
intro 10080
dne 10081
mp 895 10076 10082
intro 10083
mp 480 2870 2870
intro 10085
intro 10086
mp 897 2870 10087
intro 10088
dne 10089
mp 480 10084 10090
intro 10091
mp 898 10092 2870
mp 9803 2870 10093
intro 10094
gen 10095
mp 900 9875 10096
intro 10097
dne 10098
intro 10099
intro 10100
gen 10101
gen 10102
gen 10103
mp 2372 9868 10104
intro 10105
+ 618 17
+ 10107 1
= 10108 135
imp 10109 89
all 10110
imp 10111 89
= 2352 10107
imp 10113 89
all 10114
imp 10115 89
+ 252 112
s 10117
+ 10118 1
+ 620 112
= 10119 10120
imp 10121 89
all 10122
imp 10123 89
+ 10120 1
= 10125 5
imp 10126 89
all 10127
imp 10128 89
= 10119 5
imp 10130 89
all 10131
imp 10132 89
imp 10129 10133
imp 10124 10134
+ 1293 1
= 10136 17
imp 10137 89
all 10138
imp 10139 89
= 10136 5
imp 10141 89
all 10142
imp 10143 89
imp 108 10144
imp 10140 10145
all 10146
+ 356 5
s 135
spec 125 10149 2870
spec 10147 10148 10150
spec 10135 25 10151
= 10149 10148
= 2351 1
imp 10154 10133
spec 110 10149 2870
spec 10155 10148 10156
= 1 10107
s 128
= 619 10159
spec 11 112 2870
spec 10160 5 10161
refl 10148
law 10163
subst 10158 10148 10149 10162 10164
mp 10153 10157 10165
mp 10116 10152 10166
= 1589 127
imp 10168 89
all 10169
imp 10170 89
= 10125 9983
imp 10172 89
all 10173
imp 10174 89
imp 121 10175
imp 10171 10176
= 1477 252
imp 10178 89
all 10179
imp 10180 89
+ 846 17
+ 10182 1
= 10183 532
imp 10184 89
all 10185
imp 10186 89
imp 108 10187
imp 10181 10188
all 10189
= 7451 112
imp 10191 89
all 10192
imp 10193 89
+ 7280 17
+ 10195 1
= 10196 135
imp 10197 89
all 10198
imp 10199 89
imp 108 10200
imp 10194 10201
all 10202
all 10203
spec 144 356 2870
spec 10204 17 10205
spec 10190 5 10206
spec 10177 1 10207
mp 1029 10208 2870
mp 108 10209 2870
mp 10112 10167 10210
intro 10211
intro 10212
gen 10213
gen 10214
gen 10215
gen 10216
mp 2362 10106 10217
intro 10218
imp 421 89
spec 615 112 9848
= 722 112
imp 10222 89
all 10223
imp 10224 89
spec 181 17 2870
imp 121 2325
imp 1029 10227
= 1589 17
imp 10229 89
all 10230
imp 10231 89
imp 108 6142
imp 10232 10233
all 10234
spec 125 168 2870
spec 10235 5 10236
spec 10228 17 10237
mp 2321 10238 2870
imp 2296 8977
imp 8991 10240
imp 8973 10241
imp 8917 10242
imp 8115 9061
imp 9075 10244
imp 9057 10245
imp 9000 10246
all 10247
imp 8141 432
imp 9157 10249
imp 9143 10250
imp 9085 10251
all 10252
all 10253
imp 9239 2336
imp 9225 10255
imp 9168 10256
all 10257
all 10258
all 10259
spec 2343 127 2870
spec 10260 112 10261
spec 10254 17 10262
spec 10248 5 10263
spec 10243 1 10264
mp 2243 10265 2870
mp 2317 10266 2870
mp 1280 10267 2870
mp 421 10268 2870
mp 432 10239 10269
mp 10225 10226 10270
intro 10271
mp 10220 10221 10272
intro 10273
intro 10274
intro 10275
intro 10276
gen 10277
gen 10278
gen 10279
gen 10280
gen 10281
mp 2350 10219 10282
intro 10283
imp 2321 89
imp 2325 89
imp 10286 421
spec 1999 17 2870
spec 10287 5 10288
spec 6155 1 6156
spec 10234 112 10290
imp 8991 6142
imp 1029 10292
imp 8973 10293
imp 2230 10294
imp 8917 10295
imp 9075 6152
imp 10232 10297
imp 9057 10298
imp 1451 10299
imp 9000 10300
all 10301
imp 9157 8279
imp 2321 10303
imp 9143 10304
imp 2665 10305
imp 9085 10306
all 10307
all 10308
imp 9239 2325
imp 2321 10310
imp 9225 10311
imp 417 10312
imp 9168 10313
all 10314
all 10315
all 10316
spec 2334 127 2870
spec 10317 112 10318
spec 10309 17 10319
spec 10302 5 10320
spec 10296 1 10321
mp 2243 10322 2870
spec 9610 1 9611
spec 9609 112 10324
imp 8991 302
imp 9075 302
all 10327
spec 1388 127 2870
spec 9607 127 9612
mp 1695 10330 9614
mp 2243 10331 2870
mp 2230 10329 10332
spec 10328 5 10333
spec 10326 1 10334
mp 1280 10335 2870
mp 302 10325 10336
mp 421 10337 2870
mp 417 10323 10338
mp 2317 10339 2870
mp 2321 10340 2870
mp 1280 10341 2870
mp 2325 10291 10342
mp 421 10343 2870
mp 9780 9781 10344
intro 10345
mp 10285 10289 10346
intro 10347
intro 10348
intro 10349
intro 10350
gen 10351
gen 10352
gen 10353
gen 10354
gen 10355
mp 2344 10284 10356
intro 10357
+ 1088 1
= 10359 17
imp 10360 89
all 10361
imp 10362 89
* 17 576
= 1477 10364
imp 10365 89
all 10366
imp 10367 89
+ 10364 1
= 10369 5
imp 10370 89
all 10371
imp 10372 89
imp 10373 6152
imp 10368 10374
* 1 252
spec 8282 10376 8284
spec 10375 5 10377
mp 2300 10378 2870
imp 8362 2265
all 10380
all 10381
* 112 747
s 10383
+ 10384 1
= 10385 8371
imp 10386 89
all 10387
imp 10388 89
+ 8376 10383
= 17 10390
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
imp 10389 10395
imp 10396 89
imp 10397 89
imp 10382 10398
imp 10399 89
imp 10400 89
imp 232 10401
imp 10402 89
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
all 10407
imp 10408 89
imp 8446 8938
all 10410
all 10411
* 127 780
s 10413
+ 10414 1
= 10415 8452
imp 10416 89
all 10417
imp 10418 89
+ 8457 10413
= 17 10420
imp 10421 89
all 10422
imp 10423 89
imp 10424 89
imp 10419 10425
imp 10426 89
imp 10427 89
imp 10412 10428
imp 10429 89
imp 10430 89
imp 232 10431
imp 10432 89
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
all 10437
imp 10438 89
imp 9462 2281
imp 10440 89
imp 10441 89
imp 232 10442
imp 10443 89
imp 10444 89
all 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 10450 10373
imp 10439 10451
imp 10171 10452
imp 2665 10453
= 169 1417
imp 10455 89
all 10456
imp 10457 89
imp 10458 9022
all 10459
all 10460
s 1414
* 10462 5
s 10463
= 619 10464
imp 10465 89
all 10466
imp 10467 89
* 1 10464
+ 10469 127
= 17 10470
imp 10471 89
all 10472
imp 10473 89
imp 10474 89
imp 10468 10475
imp 10476 89
imp 10477 89
imp 10461 10478
imp 10479 89
imp 10480 89
imp 232 10481
imp 10482 89
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
all 10487
imp 10488 89
imp 9484 7296
imp 10490 89
imp 10491 89
imp 232 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
imp 10500 108
imp 10489 10501
imp 10181 10502
imp 3067 10503
all 10504
= 169 7452
imp 10506 89
all 10507
imp 10508 89
imp 10509 9108
all 10510
all 10511
s 1478
* 10513 5
s 10514
= 619 10515
imp 10516 89
all 10517
imp 10518 89
* 1 10515
+ 10520 127
= 17 10521
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
imp 10519 10526
imp 10527 89
imp 10528 89
imp 10512 10529
imp 10530 89
imp 10531 89
imp 232 10532
imp 10533 89
imp 10534 89
all 10535
imp 10536 89
imp 10537 89
all 10538
imp 10539 89
imp 10540 9563
imp 10194 10541
imp 9517 10542
all 10543
all 10544
spec 9600 356 9601
spec 10545 17 10546
spec 10505 10376 10547
spec 10454 5 10548
mp 1451 10549 9616
mp 1029 10550 2870
* 112 780
s 10552
+ 10553 1
= 10554 8452
imp 10555 89
all 10556
imp 10557 89
+ 8457 10552
= 17 10559
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
imp 10558 10564
imp 10565 89
imp 10566 89
imp 10412 10567
imp 10568 89
imp 10569 89
imp 232 10570
imp 10571 89
imp 10572 89
all 10573
imp 10574 89
imp 10575 89
all 10576
imp 10577 89
imp 8952 10578
imp 850 9022
all 10580
all 10581
* 112 1416
s 10583
+ 10584 1
= 10585 859
imp 10586 89
all 10587
imp 10588 89
+ 864 10583
= 17 10590
imp 10591 89
all 10592
imp 10593 89
imp 10594 89
imp 10589 10595
imp 10596 89
imp 10597 89
imp 10582 10598
imp 10599 89
imp 10600 89
imp 232 10601
imp 10602 89
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
all 10607
imp 10608 89
imp 9157 10609
all 10610
spec 887 252 2870
spec 10611 112 10612
spec 10579 1 10613
mp 2292 10614 2870
mp 10409 10551 10615
mp 9455 10616 2870
mp 10363 10379 10617
intro 10618
mp 2300 10619 9629
intro 10620
mp 2296 10621 9637
intro 10622
mp 2303 10623 9645
intro 10624
mp 2292 10625 9653
intro 10626
mp 2306 10627 2870
mp 10232 2870 10628
intro 10629
gen 10630
mp 2308 9434 10631
intro 10632
dne 10633
intro 10634
intro 10635
intro 10636
intro 10637
intro 10638
gen 10639
gen 10640
gen 10641
gen 10642
gen 10643
mp 2335 10358 10644
intro 10645
= 311 5
imp 10647 89
all 10648
imp 10649 89
imp 192 121
imp 10650 10651
spec 2190 5 2870
spec 10652 1 10653
= 2244 127
imp 10655 89
all 10656
imp 10657 89
imp 7276 2265
all 10659
all 10660
= 1589 7282
imp 10662 89
all 10663
imp 10664 89
+ 7287 252
= 17 10666
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
imp 10665 10671
imp 10672 89
imp 10673 89
imp 10661 10674
imp 10675 89
imp 10676 89
imp 232 10677
imp 10678 89
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
imp 2292 10650
imp 10685 10686
imp 10658 10687
= 8821 252
imp 10689 89
all 10690
imp 10691 89
imp 8059 8938
all 10693
all 10694
imp 10695 9537
imp 10696 89
imp 10697 89
imp 232 10698
imp 10699 89
imp 10700 89
all 10701
imp 10702 89
imp 10703 89
all 10704
imp 10705 89
imp 8952 2187
imp 10706 10707
imp 10692 10708
all 10709
= 9001 112
imp 10711 89
all 10712
imp 10713 89
imp 1473 9022
all 10715
all 10716
= 619 1480
imp 10718 89
all 10719
imp 10720 89
+ 1485 127
= 17 10722
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
imp 10721 10727
imp 10728 89
imp 10729 89
imp 10717 10730
imp 10731 89
imp 10732 89
imp 232 10733
imp 10734 89
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
imp 1162 9022
all 10742
all 10743
imp 10744 1197
imp 10745 89
imp 10746 89
imp 232 10747
imp 10748 89
imp 10749 89
all 10750
imp 10751 89
imp 10752 89
all 10753
imp 10754 89
imp 10755 2187
imp 10741 10756
imp 10714 10757
all 10758
all 10759
imp 9111 2207
imp 10761 89
imp 10762 89
imp 232 10763
imp 10764 89
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
imp 9562 2187
imp 10771 10772
imp 132 10773
all 10774
all 10775
all 10776
spec 2225 127 2870
spec 10777 112 10778
spec 10760 17 10779
spec 10710 5 10780
spec 10688 1 10781
mp 132 10782 2870
mp 2218 10783 2870
mp 2023 10784 2870
mp 2187 10654 10785
spec 8014 1 8015
imp 2292 302
mp 2230 10329 2870
spec 10328 17 10789
spec 10788 1 10790
mp 2023 10791 2870
mp 302 10787 10792
subst 1748 1 0 2870 5617
mp 2531 10793 10794
intro 10795
mp 192 10786 10796
intro 10797
intro 10798
intro 10799
intro 10800
gen 10801
gen 10802
gen 10803
gen 10804
gen 10805
mp 2239 10646 10806
intro 10807
imp 9075 89
all 10809
imp 9157 89
all 10811
imp 10812 89
spec 892 252 2870
spec 10813 1 10814
= 7942 112
imp 10816 89
all 10817
imp 10818 89
* 252 1
= 10820 5
imp 10821 89
all 10822
imp 10823 89
imp 8941 10674
imp 10825 89
imp 10826 89
imp 232 10827
imp 10828 89
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
all 10833
imp 10834 89
* 569 112
s 10836
+ 10837 1
= 10838 7282
imp 10839 89
all 10840
imp 10841 89
+ 7287 10836
= 17 10843
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
imp 10842 10848
imp 10849 89
imp 10850 89
imp 8941 10851
imp 10852 89
imp 10853 89
imp 232 10854
imp 10855 89
imp 10856 89
all 10857
imp 10858 89
imp 10859 89
all 10860
imp 10861 89
s 2698
+ 10863 1
= 10864 8064
imp 10865 89
all 10866
imp 10867 89
+ 8069 2698
= 17 10869
imp 10870 89
all 10871
imp 10872 89
imp 10873 89
imp 10868 10874
imp 10875 89
imp 10876 89
imp 9025 10877
imp 10878 89
imp 10879 89
imp 232 10880
imp 10881 89
imp 10882 89
all 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
= 994 1
imp 9036 10889
imp 10888 10890
imp 1473 9108
all 10892
all 10893
imp 10894 10730
imp 10895 89
imp 10896 89
imp 232 10897
imp 10898 89
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
all 10903
imp 10904 89
imp 10894 8495
imp 10906 89
imp 10907 89
imp 232 10908
imp 10909 89
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
imp 10916 104
imp 10905 10917
all 10918
imp 9582 1233
imp 10920 89
imp 10921 89
imp 232 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 9593 104
imp 10930 10931
all 10932
all 10933
spec 1249 569 2870
spec 10934 127 10935
spec 10919 311 10936
spec 10891 17 10937
imp 568 9022
all 10939
all 10940
= 10864 9300
imp 10942 89
all 10943
imp 10944 89
+ 9305 2698
= 17 10946
imp 10947 89
all 10948
imp 10949 89
imp 10950 89
imp 10945 10951
imp 10952 89
imp 10953 89
imp 10941 10954
imp 10955 89
imp 10956 89
imp 232 10957
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
+ 1469 576
= 169 10966
imp 10967 89
all 10968
imp 10969 89
imp 10970 9022
all 10971
all 10972
s 2540
+ 10974 1
+ 780 252
s 10976
* 10977 5
s 10978
= 10975 10979
imp 10980 89
all 10981
imp 10982 89
* 1 10979
+ 10984 2540
= 17 10985
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
imp 10983 10990
imp 10991 89
imp 10992 89
imp 10973 10993
imp 10994 89
imp 10995 89
imp 232 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
imp 10755 11004
+ 1390 569
= 169 11006
imp 11007 89
all 11008
imp 11009 89
imp 11010 9108
all 11011
all 11012
* 747 112
s 11014
+ 11015 1
+ 1416 127
s 11017
* 11018 5
s 11019
= 11016 11020
imp 11021 89
all 11022
imp 11023 89
* 1 11020
+ 11025 11014
= 17 11026
imp 11027 89
all 11028
imp 11029 89
imp 11030 89
imp 11024 11031
imp 11032 89
imp 11033 89
imp 11013 11034
imp 11035 89
imp 11036 89
imp 232 11037
imp 11038 89
imp 11039 89
all 11040
imp 11041 89
imp 11042 89
all 11043
imp 11044 89
imp 9239 11045
all 11046
= 1477 8064
imp 11048 89
all 11049
imp 11050 89
+ 8069 569
= 17 11052
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
imp 11051 11057
imp 11058 89
imp 11059 89
imp 10695 11060
imp 11061 89
imp 11062 89
imp 232 11063
imp 11064 89
imp 11065 89
all 11066
imp 11067 89
imp 11068 89
all 11069
imp 11070 89
imp 10717 8495
imp 11072 89
imp 11073 89
imp 232 11074
imp 11075 89
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
all 11080
imp 11081 89
imp 740 9190
all 11083
all 11084
imp 11085 834
imp 11086 89
imp 11087 89
imp 232 11088
imp 11089 89
imp 11090 89
all 11091
imp 11092 89
imp 11093 89
all 11094
imp 11095 89
+ 1648 569
= 169 11097
imp 11098 89
all 11099
imp 11100 89
imp 11101 9190
all 11102
all 11103
+ 1469 127
s 11105
* 11106 5
s 11107
= 1291 11108
imp 11109 89
all 11110
imp 11111 89
* 1 11108
+ 11113 1289
= 17 11114
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
imp 11112 11119
imp 11120 89
imp 11121 89
imp 11104 11122
imp 11123 89
imp 11124 89
imp 232 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
imp 11096 11133
all 11134
all 11135
imp 11082 11136
* 5 1639
s 11138
+ 11139 1
= 11140 258
imp 11141 89
all 11142
imp 11143 89
+ 263 11138
= 127 11145
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
imp 11144 11150
imp 11151 89
imp 251 11152
imp 740 11153
all 11154
all 11155
imp 11156 834
imp 11157 89
imp 11158 89
imp 232 11159
imp 11160 89
imp 11161 89
all 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
imp 1285 11153
all 11168
all 11169
imp 11170 1309
imp 11171 89
imp 11172 89
imp 232 11173
imp 11174 89
imp 11175 89
all 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
imp 11167 11181
all 11182
all 11183
imp 9239 11184
all 11185
spec 1326 569 2870
spec 11186 252 11187
spec 11137 112 11188
mp 11071 11189 2870
spec 11047 5 11190
spec 11005 1 11191
mp 9075 11192 2870
subst 10965 532 127 2870 11193
mp 10862 10938 11194
mp 10835 11195 2870
= 311 311
= 7942 994
imp 11198 89
spec 11199 1 2870
refl 311
law 11201
mp 11197 11200 11202
intro 11203
subst 10824 311 17 11196 11204
mp 10819 2870 11205
intro 11206
gen 11207
mp 10810 10815 11208
intro 11209
dne 11210
mp 315 2870 11211
intro 11212
gen 11213
mp 131 2870 11214
intro 11215
dne 11216
intro 11217
intro 11218
intro 11219
gen 11220
gen 11221
gen 11222
gen 11223
gen 11224
mp 2226 10808 11225
intro 11226
all 1342
imp 11228 89
= 113 148
imp 11230 89
all 11231
imp 11232 89
= 128 146
imp 11234 89
all 11235
imp 11236 89
imp 9692 692
imp 11237 11238
spec 8834 70 8835
spec 11239 5 11240
= 128 994
imp 11242 89
all 11243
imp 11244 89
imp 302 11245
spec 332 17 2870
spec 11246 1 11247
spec 5668 1 5669
mp 97 11249 5900
subst 191 0 1 2870 5674
mp 191 2870 11251
intro 11252
mp 5666 11250 11253
mp 302 11248 11254
mp 11233 11241 11255
= 148 1
imp 11257 9692
spec 110 70 2870
spec 11258 5 11259
mp 2184 11260 2870
mp 11229 11256 11261
intro 11262
mul0 17
law 11264
= 148 311
refl 70
law 11267
subst 11266 1 0 2870 11268
subst 11257 7820 0 11265 11269
= 1 148
subst 11271 70 5 2870 11268
subst 1001 70 0 11270 11272
mp 909 2870 11273
intro 11274
mp 192 11263 11275
mp 117 2870 11276
intro 11277
gen 11278
mp 2186 2870 11279
intro 11280
dne 11281
intro 11282
intro 11283
gen 11284
gen 11285
mp 2191 11227 11286
intro 11287
= 51 51
imp 1689 11289
= 2857 51
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
imp 2417 11295
imp 11296 89
imp 1695 11297
imp 11298 89
imp 11290 11299
imp 11300 89
imp 1689 2771
= 2735 51
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
imp 2734 11307
imp 11308 89
imp 1695 11309
imp 11310 89
imp 11302 11311
imp 11312 89
imp 2181 104
imp 11313 11314
all 11315
imp 908 2771
= 1051 51
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
imp 797 11322
imp 11323 89
imp 550 11324
imp 11325 89
imp 11317 11326
imp 11327 89
imp 908 1131
= 944 51
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
imp 480 11334
imp 11335 89
imp 550 11336
imp 11337 89
imp 11329 11338
imp 11339 89
imp 11340 104
imp 11328 11341
all 11342
all 11343
spec 1067 51 2870
spec 11344 216 11345
spec 11316 1 11346
spec 11315 51 11347
mp 2181 11348 2870
* 216 0
+ 11350 51
= 11351 51
imp 11352 89
imp 2417 11353
imp 11354 89
+ 11350 1
= 11356 51
imp 11357 89
imp 1753 11358
imp 11359 89
imp 11360 2181
= 5909 51
imp 11362 89
imp 1753 11363
imp 11364 89
imp 11365 2181
all 11366
= 894 51
imp 11368 89
imp 480 11369
imp 11370 89
imp 11371 11340
all 11372
all 11373
spec 959 51 2870
spec 11374 216 11375
spec 11367 0 11376
spec 11361 51 11377
= 217 6
imp 11379 89
all 11380
imp 11381 89
imp 302 11382
spec 175 51 2870
spec 11383 51 11384
spec 92 51 2870
mp 6788 11385 11386
mp 2417 2870 11387
= 11351 1
+ 0 51
spec 3 51 2870
= 11351 2897
= 11350 1
* 2920 0
mul0 2920
law 11395
* 1 0
= 11350 11397
refl 11350
law 11399
subst 11398 216 2920 2966 11400
subst 11393 11394 0 11396 11401
refl 11351
law 11403
subst 11392 11350 0 11402 11404
subst 11389 11390 51 11391 11405
mp 11352 11388 11406
intro 11407
mp 11355 11378 11408
mp 11301 11349 11409
intro 11410
gen 11411
mp 2183 11288 11412
intro 11413
imp 1899 89
spec 198 1 2870
mp 192 11416 2870
imp 2008 191
imp 1280 2031
imp 11419 89
imp 11420 89
all 11421
imp 11422 89
imp 550 11423
imp 2004 11424
imp 11425 89
imp 1069 11426
imp 11427 89
imp 11428 89
imp 11418 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
imp 2248 191
imp 740 2265
all 11436
all 11437
imp 11438 834
imp 11439 89
imp 11440 89
imp 232 11441
imp 11442 89
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
all 11447
imp 11448 89
= 722 1088
imp 11450 89
all 11451
imp 11452 89
imp 11453 89
imp 337 11454
imp 11455 89
imp 11456 89
imp 11449 11457
imp 11458 89
imp 11459 89
all 11460
imp 11461 89
imp 298 11462
imp 2243 11463
imp 11464 89
imp 932 11465
imp 11466 89
imp 11467 89
imp 11435 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
subst 961 5 193 2870 7151
= 2097 1088
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
imp 2095 11479
imp 11480 89
imp 11481 89
imp 11449 11482
imp 11483 89
imp 11484 89
all 11485
imp 11486 89
imp 2091 11487
imp 2243 11488
imp 11489 89
imp 2087 11490
imp 11491 89
imp 11492 89
imp 11435 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
spec 2123 17 2870
imp 1953 89
imp 692 89
imp 11501 914
spec 616 17 2870
spec 11502 51 11503
mp 11500 11504 2870
mp 1949 11499 11505
spec 11498 1 11506
subst 11473 193 5 11474 11507
mp 11434 2870 11508
intro 11509
gen 11510
mp 196 11417 11511
intro 11512
dne 11513
mp 2167 2870 11514
intro 11515
spec 2165 0 2870
imp 1953 1900
imp 236 1178
all 11519
all 11520
imp 11521 1119
imp 11522 89
imp 11523 89
imp 232 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
all 11530
imp 11531 89
imp 11532 2063
imp 11533 89
imp 11534 89
all 11535
imp 11536 89
imp 302 11537
imp 1949 11538
imp 11539 89
imp 1902 11540
imp 11541 89
imp 11542 89
imp 11518 11543
imp 11544 89
spec 2160 5 2870
subst 11545 0 1 10794 11546
mp 1942 11517 11547
intro 11548
mp 2167 2870 11549
intro 11550
mp 192 11516 11551
intro 11552
dne 11553
mp 2167 2870 11554
intro 11555
imp 1953 11545
spec 2163 5 2870
spec 11557 1 11558
mp 1899 11559 2870
mp 1942 11517 11560
intro 11561
mp 2167 2870 11562
intro 11563
mp 11415 11556 11564
intro 11565
dne 11566
gen 11567
gen 11568
mp 2169 11414 11569
intro 11570
mp 1901 2870 7867
mp 1902 2870 7867
spec 181 51 2870
imp 121 2085
imp 1949 11575
imp 108 2085
imp 1906 11577
all 11578
spec 125 216 2870
spec 11579 5 11580
spec 11576 51 11581
mp 1906 11582 2870
mp 1899 11583 2870
mp 2412 11574 11584
intro 11585
dne 11586
intro 11587
intro 11588
mp 1936 11573 11589
intro 11590
mp 1939 11572 11591
intro 11592
intro 11593
gen 11594
gen 11595
mp 2164 11571 11596
intro 11597
mp 2129 2870 7867
mp 2130 2870 7867
spec 181 0 2870
= 2 0
imp 11602 89
all 11603
imp 11604 89
imp 97 302
imp 2134 11606
spec 9610 0 9611
spec 11607 0 11608
mp 2134 11609 2870
spec 92 0 2870
mp 11605 11610 11611
mp 2134 11601 11612
intro 11613
dne 11614
intro 11615
intro 11616
mp 2154 11600 11617
intro 11618
mp 2157 11599 11619
intro 11620
gen 11621
mp 2161 11598 11622
intro 11623
s 6
= 11625 0
imp 11626 191
= 289 256
imp 11628 89
all 11629
imp 11630 89
= 8 2096
imp 11632 89
all 11633
imp 11634 89
s 2096
+ 11636 1
= 11637 1969
imp 11638 89
all 11639
imp 11640 89
imp 11641 89
imp 11635 11642
imp 11643 89
imp 11644 89
imp 1968 11645
imp 11646 89
imp 11647 89
all 11648
imp 11649 89
imp 11631 11650
imp 1949 11651
imp 11652 89
imp 11627 11653
imp 11654 89
imp 11655 89
imp 1954 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
imp 2121 11661
all 11662
imp 1899 191
imp 6783 191
= 217 1921
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
imp 2128 11670
imp 11671 89
imp 11672 89
imp 845 11673
imp 11674 89
imp 11675 89
all 11676
imp 11677 89
imp 6788 11678
imp 1906 11679
imp 11680 89
imp 11665 11681
imp 11682 89
imp 11683 89
imp 11664 11684
imp 11685 89
imp 11686 89
all 11687
imp 11688 89
ind 2121
imp 6783 1900
= 217 2139
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
imp 2128 11696
imp 11697 89
imp 11698 89
imp 1130 11699
imp 11700 89
imp 11701 89
all 11702
imp 11703 89
imp 6788 11704
imp 2085 11705
imp 11706 89
imp 11691 11707
imp 11708 89
imp 11709 89
imp 2129 11710
imp 11711 89
spec 11687 0 2870
spec 1944 1 2870
spec 1943 51 11714
mp 2085 11715 2870
mp 11712 11713 11716
intro 11717
mp 11689 11690 11718
= 256 0
imp 11720 191
= 289 2096
imp 11722 89
all 11723
imp 11724 89
= 8 857
imp 11726 89
all 11727
imp 11728 89
s 857
+ 11730 1
= 11731 253
imp 11732 89
all 11733
imp 11734 89
imp 11735 89
imp 11729 11736
imp 11737 89
imp 11738 89
imp 1280 11739
imp 11740 89
imp 11741 89
all 11742
imp 11743 89
imp 11725 11744
imp 2004 11745
imp 11746 89
imp 11721 11747
imp 11748 89
imp 11749 89
imp 11418 11750
imp 11751 89
imp 11752 89
all 11753
imp 11754 89
= 289 356
imp 11756 89
all 11757
imp 11758 89
= 168 0
imp 11760 191
= 8 618
imp 11762 89
all 11763
imp 11764 89
+ 857 1
= 11766 253
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
imp 11765 11771
imp 11772 89
imp 11773 89
imp 1280 11774
imp 11775 89
imp 11776 89
all 11777
imp 11778 89
imp 11759 11779
imp 2004 11780
imp 11781 89
imp 11761 11782
imp 11783 89
imp 11784 89
imp 11418 11785
imp 11786 89
imp 11787 11779
imp 11759 11788
imp 2004 11789
imp 11470 11462
imp 298 11791
imp 2243 11792
all 11793
spec 1995 17 2870
spec 11794 6 11795
spec 11790 1 11796
mp 1949 11797 2870
spec 293 5 2870
mp 2091 11798 11799
mp 2118 11800 2870
= 2096 0
imp 11802 191
= 289 857
imp 11804 89
all 11805
imp 11806 89
s 620
= 8 11808
imp 11809 89
all 11810
imp 11811 89
s 11808
+ 11813 1
= 11814 1088
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
imp 11812 11819
imp 11820 89
imp 11821 89
imp 11449 11822
imp 11823 89
imp 11824 89
all 11825
imp 11826 89
imp 11807 11827
imp 2243 11828
imp 11829 89
imp 11803 11830
imp 11831 89
imp 11832 89
imp 11435 11833
imp 11834 89
imp 11835 89
all 11836
imp 11837 89
imp 2008 2086
imp 11720 2086
= 169 7280
imp 11841 89
all 11842
imp 11843 89
imp 11844 1266
all 11845
all 11846
* 11808 5
s 11848
= 722 11849
imp 11850 89
all 11851
imp 11852 89
* 1 11849
+ 11854 112
= 17 11855
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
imp 11853 11860
imp 11861 89
imp 11862 89
imp 11847 11863
imp 11864 89
imp 11865 89
imp 232 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
imp 11871 89
all 11872
imp 11873 89
imp 11874 11739
imp 11875 89
imp 11876 89
all 11877
imp 11878 89
imp 11725 11879
imp 2004 11880
imp 11881 89
imp 11840 11882
imp 11883 89
imp 11884 89
imp 11839 11885
imp 11886 89
spec 11836 6 2870
imp 2248 11760
imp 191 11760
= 722 8371
imp 11891 89
all 11892
imp 11893 89
+ 8376 112
= 17 11895
imp 11896 89
all 11897
imp 11898 89
imp 11899 89
imp 11894 11900
imp 11901 89
imp 11902 89
imp 10382 11903
imp 11904 89
imp 11905 89
imp 232 11906
imp 11907 89
imp 11908 89
all 11909
imp 11910 89
imp 11911 89
all 11912
imp 11913 89
= 169 1088
imp 11915 89
all 11916
imp 11917 89
imp 11918 89
imp 204 11919
imp 11920 89
imp 11921 89
imp 11914 11922
imp 11923 89
imp 11924 89
all 11925
imp 11926 89
imp 302 11927
imp 2243 11928
imp 11929 89
imp 11890 11930
imp 11931 89
imp 11932 89
imp 11889 11933
imp 11934 89
+ 1969 1
= 11936 2096
imp 11937 89
all 11938
imp 11939 89
* 17 252
+ 11941 1
= 11942 5
imp 11943 89
all 11944
imp 11945 89
= 8 11941
imp 11947 89
all 11948
imp 11949 89
= 1969 1
imp 11950 11951
imp 11946 11952
spec 214 1209 2870
spec 11953 256 11954
= 11731 5
imp 11956 89
all 11957
imp 11958 89
imp 11959 89
imp 11960 11729
spec 1999 256 2870
spec 11961 1209 11962
mp 11642 11963 2870
mp 11940 11955 11964
mp 2101 11965 2870
imp 850 1178
all 11967
all 11968
* 112 569
s 11970
+ 11971 1
= 11972 859
imp 11973 89
all 11974
imp 11975 89
+ 864 11970
= 17 11977
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
imp 11976 11982
imp 11983 89
imp 11984 89
imp 11969 11985
imp 11986 89
imp 11987 89
imp 232 11988
imp 11989 89
imp 11990 89
all 11991
imp 11992 89
imp 11993 89
all 11994
imp 11995 89
imp 11874 11935
imp 2243 11997
imp 8921 909
imp 1162 8938
all 12000
all 12001
imp 12002 1197
imp 12003 89
imp 12004 89
imp 232 12005
imp 12006 89
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
all 12011
imp 12012 89
= 169 815
imp 12014 89
all 12015
imp 12016 89
imp 12017 89
imp 204 12018
imp 12019 89
imp 12020 89
imp 12013 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
imp 302 12026
imp 8917 12027
imp 12028 89
imp 2055 12029
imp 12030 89
imp 12031 89
imp 11999 12032
imp 12033 89
imp 11449 12034
imp 8917 12035
all 12036
spec 2080 112 2870
spec 12037 6 12038
spec 11998 1209 12039
mp 2004 12040 2870
* 112 576
s 12042
+ 12043 1
= 12044 11849
imp 12045 89
all 12046
imp 12047 89
+ 11854 12042
= 17 12049
imp 12050 89
all 12051
imp 12052 89
imp 12053 89
imp 12048 12054
imp 12055 89
imp 12056 89
imp 11847 12057
imp 12058 89
imp 12059 89
imp 232 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
imp 12065 89
all 12066
imp 12067 89
imp 2023 12068
imp 850 2265
all 12070
all 12071
= 10385 859
imp 12073 89
all 12074
imp 12075 89
+ 864 10383
= 17 12077
imp 12078 89
all 12079
imp 12080 89
imp 12081 89
imp 12076 12082
imp 12083 89
imp 12084 89
imp 12072 12085
imp 12086 89
imp 12087 89
imp 232 12088
imp 12089 89
imp 12090 89
all 12091
imp 12092 89
imp 12093 89
all 12094
imp 12095 89
imp 11449 12096
all 12097
spec 887 112 2870
spec 12098 5 12099
spec 12069 1 12100
mp 1968 12101 2870
mp 11996 12041 12102
subst 11935 1209 256 11966 12103
mp 11887 11888 12104
intro 12105
mp 11838 2870 12106
intro 12107
imp 11720 909
imp 2023 11739
imp 12110 89
imp 12111 89
all 12112
imp 12113 89
imp 11725 12114
imp 2004 12115
imp 12116 89
imp 12109 12117
imp 12118 89
imp 12119 89
imp 2009 12120
imp 12121 89
spec 11836 5 2870
imp 11802 908
imp 2292 11822
imp 12125 89
imp 12126 89
all 12127
imp 12128 89
imp 11807 12129
imp 2243 12130
imp 12131 89
imp 12124 12132
imp 12133 89
imp 12134 89
imp 2249 12135
imp 12136 89
imp 11735 12137
imp 11729 12138
imp 2023 12139
imp 11807 12140
imp 2243 12141
= 289 11808
imp 12143 89
all 12144
imp 12145 89
= 857 0
imp 12147 909
= 8 8369
imp 12149 89
all 12150
imp 12151 89
s 8369
+ 12153 1
= 12154 815
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
imp 12152 12159
imp 12160 89
imp 12161 89
imp 12013 12162
imp 12163 89
imp 12164 89
all 12165
imp 12166 89
imp 12146 12167
imp 8917 12168
imp 12169 89
imp 12148 12170
imp 12171 89
imp 12172 89
imp 11999 12173
imp 12174 89
imp 11818 12175
imp 11812 12176
imp 11449 12177
imp 12146 12178
imp 8917 12179
all 12180
= 722 815
imp 12182 89
all 12183
imp 12184 89
imp 9005 909
= 619 1163
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
imp 421 12191
imp 12192 89
imp 12193 89
imp 10755 12194
imp 12195 89
imp 12196 89
all 12197
imp 12198 89
imp 550 12199
imp 9000 12200
imp 12201 89
imp 910 12202
imp 12203 89
imp 12204 89
imp 12186 12205
imp 12206 89
imp 12185 12207
imp 337 12208
imp 9075 12209
imp 550 12210
imp 9000 12211
all 12212
all 12213
spec 2052 112 2870
spec 12214 256 12215
spec 12181 5 12216
spec 12142 1 12217
mp 2004 12218 2870
spec 293 168 2870
mp 11725 12219 12220
mp 1968 12221 2870
= 722 2096
imp 12223 89
all 12224
imp 12225 89
= 25 618
imp 12227 89
all 12228
imp 12229 89
imp 2325 108
imp 12230 12231
spec 125 1 2870
spec 124 168 12233
spec 12232 256 12234
mp 2095 12235 2870
spec 102 168 2870
mp 12226 12236 12237
mp 11635 12222 12238
mp 11641 12239 2870
mp 12122 12123 12240
intro 12241
mp 11838 2870 12242
intro 12243
mp 11642 12108 12244
intro 12245
dne 12246
intro 12247
mp 2101 2870 2870
intro 12249
intro 12250
mp 2103 2870 12251
intro 12252
dne 12253
mp 2101 12248 12254
intro 12255
mp 2095 2870 2870
intro 12257
intro 12258
mp 2103 2870 12259
intro 12260
dne 12261
mp 2095 12256 12262
intro 12263
mp 2104 2870 2870
intro 12265
intro 12266
mp 2106 2870 12267
intro 12268
dne 12269
mp 2104 12264 12270
intro 12271
mp 1968 2870 2870
intro 12273
intro 12274
mp 2106 2870 12275
intro 12276
dne 12277
mp 1968 12272 12278
intro 12279
mp 2107 12280 2870
mp 11838 2870 12281
intro 12282
gen 12283
mp 2109 11801 12284
intro 12285
dne 12286
mp 11755 2870 12287
intro 12288
gen 12289
mp 2120 2870 12290
intro 12291
dne 12292
intro 12293
gen 12294
mp 11663 11719 12295
intro 12296
gen 12297
mp 2124 11624 12298
intro 12299
= 7 1921
imp 12301 89
all 12302
imp 12303 89
imp 2008 908
imp 909 908
imp 2194 2281
imp 12307 89
imp 12308 89
imp 232 12309
imp 12310 89
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
all 12315
imp 12316 89
= 722 253
imp 12318 89
all 12319
imp 12320 89
imp 12321 89
imp 337 12322
imp 12323 89
imp 12324 89
imp 12317 12325
imp 12326 89
imp 12327 89
all 12328
imp 12329 89
imp 298 12330
imp 2004 12331
imp 12332 89
imp 12306 12333
imp 12334 89
imp 12335 89
imp 12305 12336
imp 12337 89
imp 2059 12338
imp 204 12339
imp 1208 12340
imp 298 12341
imp 2004 12342
imp 2248 909
= 619 1088
imp 12345 89
all 12346
imp 12347 89
imp 12348 89
imp 421 12349
imp 12350 89
imp 12351 89
imp 8991 12352
imp 12353 89
imp 12354 89
all 12355
imp 12356 89
imp 550 12357
imp 2243 12358
imp 12359 89
imp 910 12360
imp 12361 89
imp 12362 89
imp 12344 12363
imp 12364 89
imp 12321 12365
imp 337 12366
imp 1280 12367
imp 550 12368
imp 2243 12369
all 12370
= 619 815
imp 12372 89
all 12373
imp 12374 89
imp 12375 89
imp 421 12376
imp 12377 89
imp 12378 89
imp 12013 12379
imp 12380 89
imp 12381 89
all 12382
imp 12383 89
imp 550 12384
imp 8917 12385
imp 12386 89
imp 910 12387
imp 12388 89
imp 12389 89
imp 11999 12390
imp 12391 89
imp 11453 12392
imp 337 12393
imp 11449 12394
imp 550 12395
imp 8917 12396
all 12397
all 12398
spec 2052 17 2870
spec 12399 1 12400
spec 12371 5 12401
spec 12343 1 12402
mp 1949 12403 2870
imp 1208 302
imp 1280 302
all 12406
spec 1388 17 2870
spec 9607 17 9612
mp 1695 12409 9614
mp 1949 12410 2870
mp 550 12408 12411
spec 12407 5 12412
spec 12405 1 12413
mp 845 12414 2870
mp 302 12404 12415
mp 845 12416 2870
spec 92 1 2870
mp 92 12417 12418
+ 219 1
= 12420 1921
imp 12421 89
all 12422
imp 12423 89
= 7 219
imp 12425 89
all 12426
imp 12427 89
= 169 6270
imp 12429 89
all 12430
imp 12431 89
= 6271 5
imp 12433 89
all 12434
imp 12435 89
imp 12436 186
imp 12432 12437
* 1 17
s 55
spec 5895 12440 5896
spec 12438 12439 12441
= 193 12440
= 6 1
imp 12444 186
spec 110 193 2870
spec 12445 12440 12446
= 1 219
= 219 1
= 1 2899
= 2899 1
s 2995
= 10050 193
add0 1
law 12454
refl 12452
law 12456
subst 12453 2995 1 12455 12457
addS 1 0
law 12459
subst 12451 12452 193 12458 12460
refl 2897
law 12462
subst 12450 2897 193 12461 12463
= 219 193
refl 12440
law 12466
subst 12465 55 1 2930 12467
subst 12449 193 2897 12464 12468
subst 12449 2897 289 2903 12469
subst 12448 12440 289 12470 12467
subst 12444 2897 289 2903 12464
subst 12444 289 12440 12471 12472
mp 12443 12447 12473
mp 12428 12442 12474
= 1070 1921
imp 12476 89
all 12477
imp 12478 89
= 12420 148
imp 12480 89
all 12481
imp 12482 89
= 6271 146
imp 12484 89
all 12485
imp 12486 89
imp 9692 12436
imp 12487 12488
+ 6184 1
= 12490 17
imp 12491 89
all 12492
imp 12493 89
= 12490 5
imp 12495 89
all 12496
imp 12497 89
imp 108 12498
imp 12494 12499
all 12500
spec 125 12440 2870
spec 12501 70 12502
spec 12489 12439 12503
= 6271 994
imp 12505 89
all 12506
imp 12507 89
imp 108 12508
imp 298 12509
imp 2004 12510
= 6271 8701
imp 12512 89
all 12513
imp 12514 89
imp 108 12515
imp 298 12516
imp 2243 12517
all 12518
spec 6288 17 6289
spec 12519 1 12520
spec 12511 1 12521
mp 1949 12522 2870
mp 302 12523 12415
mp 92 12524 12418
mp 12483 12504 12525
= 70 12439
spec 11258 12439 11259
spec 9911 1 9912
mp 12527 12528 12529
mp 12479 12526 12530
mp 12424 12475 12531
mp 12304 12419 12532
intro 12533
intro 12534
gen 12535
gen 12536
gen 12537
mp 2081 12300 12538
intro 12539
imp 5714 2085
imp 2243 12541
spec 11579 112 11580
spec 12542 51 12543
mp 2004 12544 2870
mp 2008 12545 2870
mp 2412 11574 12546
intro 12547
dne 12548
intro 12549
mp 2009 2870 12550
= 113 0
imp 12552 89
all 12553
imp 12554 89
imp 692 302
imp 417 12556
spec 9610 17 9611
spec 12557 0 12558
mp 550 12559 2870
imp 1766 692
spec 110 17 2870
spec 12561 0 12562
mp 908 12563 2870
mp 12555 12560 12564
mp 2134 11601 12565
intro 12566
dne 12567
intro 12568
mp 910 2870 12569
spec 2034 1 2870
mp 337 2870 2870
mp 1973 12572 2870
intro 12573
mp 1976 12273 12574
intro 12575
mp 1979 12571 12576
intro 12577
intro 12578
intro 12579
mp 2038 12570 12580
intro 12581
mp 2041 12551 12582
intro 12583
intro 12584
intro 12585
intro 12586
intro 12587
intro 12588
gen 12589
gen 12590
gen 12591
gen 12592
mp 2053 12540 12593
intro 12594
mp 186 2870 9850
intro 12596
dne 12597
intro 12598
gen 12599
gen 12600
mp 2000 12595 12601
intro 12602
mp 1987 2870 2870
intro 12604
intro 12605
mp 1989 2870 12606
intro 12607
dne 12608
mp 1984 2870 2870
intro 12610
intro 12611
mp 1986 12609 12612
intro 12613
dne 12614
mp 1949 12615 2870
mp 298 12616 2870
intro 12617
intro 12618
intro 12619
gen 12620
gen 12621
gen 12622
mp 1996 12603 12623
intro 12624
imp 1106 276
imp 12626 89
imp 12627 89
imp 232 12628
imp 12629 89
imp 12630 89
all 12631
imp 12632 89
imp 12633 89
all 12634
imp 12635 89
= 7 6269
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
imp 302 12641
imp 12642 89
imp 12643 89
imp 12636 12644
imp 12645 89
spec 1932 51 2870
spec 287 5 2870
mp 12636 2870 12648
mp 302 2870 2870
= 1 6269
spec 56 5 2870
refl 218
law 12653
subst 12651 218 5 12652 12654
subst 186 5 218 12655 2870
mp 12640 12650 12656
intro 12657
mp 12643 12649 12658
intro 12659
mp 12646 12647 12660
intro 12661
intro 12662
intro 12663
mp 1936 11573 12664
intro 12665
mp 1939 11572 12666
intro 12667
intro 12668
gen 12669
gen 12670
mp 1945 12625 12671
intro 12672
imp 1864 1103
all 12674
all 12675
imp 12676 1883
imp 12677 89
imp 12678 89
imp 232 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
imp 12684 89
all 12685
imp 12686 89
* 112 127
s 12688
+ 12689 1
= 12690 1869
imp 12691 89
all 12692
imp 12693 89
+ 1874 12688
= 17 12695
imp 12696 89
all 12697
imp 12698 89
imp 12699 89
imp 12694 12700
imp 12701 89
imp 12702 89
imp 12676 12703
imp 12704 89
imp 12705 89
imp 232 12706
imp 12707 89
imp 12708 89
all 12709
imp 12710 89
imp 12711 89
all 12712
imp 12713 89
imp 1130 12714
spec 887 1 2870
spec 886 0 12716
spec 12715 51 12717
spec 287 1 2870
mp 287 12718 12719
subst 12687 55 1 2930 12720
gen 12721
mp 1895 12673 12722
intro 12723
+ 3126 1390
= 169 12725
imp 12726 89
all 12727
imp 12728 89
imp 12729 1410
all 12730
all 12731
+ 2759 1416
s 12733
* 12734 5
s 12735
= 722 12736
imp 12737 89
all 12738
imp 12739 89
* 1 12736
+ 12741 112
= 17 12742
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
imp 12740 12747
imp 12748 89
imp 12749 89
imp 12732 12750
imp 12751 89
imp 12752 89
imp 232 12753
imp 12754 89
imp 12755 89
all 12756
imp 12757 89
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
all 12762
+ 1416 569
spec 7312 12764 7313
= 894 1639
imp 12766 89
imp 480 12767
imp 12768 89
imp 12769 89
all 12770
imp 12771 89
imp 298 12772
imp 12773 89
imp 932 12774
imp 12775 89
imp 12776 89
all 12777
= 894 3126
imp 12779 89
imp 480 12780
imp 12781 89
imp 12782 89
all 12783
imp 12784 89
imp 298 12785
imp 12786 89
imp 932 12787
imp 12788 89
imp 12789 89
all 12790
imp 12791 89
spec 940 1648 2870
spec 12792 1 12793
+ 3213 1639
= 169 12795
imp 12796 89
all 12797
imp 12798 89
imp 12799 1410
all 12800
all 12801
+ 3122 1648
s 12803
* 12804 5
s 12805
= 722 12806
imp 12807 89
all 12808
imp 12809 89
* 1 12806
+ 12811 112
= 17 12812
imp 12813 89
all 12814
imp 12815 89
imp 12816 89
imp 12810 12817
imp 12818 89
imp 12819 89
imp 12802 12820
imp 12821 89
imp 12822 89
imp 232 12823
imp 12824 89
imp 12825 89
all 12826
imp 12827 89
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
all 12832
spec 7312 1649 7313
= 894 3122
imp 12835 89
imp 480 12836
imp 12837 89
imp 12838 89
all 12839
imp 12840 89
imp 298 12841
imp 12842 89
imp 932 12843
imp 12844 89
imp 12845 89
all 12846
= 894 3132
imp 12848 89
imp 480 12849
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
imp 298 12854
imp 12855 89
imp 932 12856
imp 12857 89
imp 12858 89
all 12859
imp 12860 89
spec 940 1639 2870
spec 12861 1 12862
= 747 252
= 780 569
= 1416 1
= 569 5
imp 1689 12867
= 7451 216
imp 12869 89
all 12870
imp 12871 89
+ 1700 576
= 12873 17
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
imp 12872 12878
imp 12879 89
imp 1695 12880
imp 12881 89
imp 12868 12882
imp 12883 89
= 576 17
imp 1689 12885
= 3935 112
imp 12887 89
all 12888
imp 12889 89
imp 12890 89
imp 3934 12891
imp 12892 89
imp 1695 12893
imp 12894 89
imp 12886 12895
imp 12896 89
imp 3100 5437
imp 12897 12898
imp 2758 104
imp 3947 12900
all 12901
imp 908 2729
= 1051 252
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
imp 797 12908
imp 12909 89
imp 550 12910
imp 12911 89
imp 12903 12912
imp 12913 89
imp 908 5940
= 944 252
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
imp 480 12920
imp 12921 89
imp 550 12922
imp 12923 89
imp 12915 12924
imp 12925 89
imp 12926 104
imp 12914 12927
all 12928
all 12929
spec 1067 5 2870
spec 12930 216 12931
spec 12902 569 12932
spec 12899 1 12933
imp 1689 5437
= 3935 5
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
imp 3934 12940
imp 12941 89
imp 1695 12942
imp 12943 89
imp 12935 12944
imp 12945 89
= 915 3132
imp 12947 89
imp 914 12948
imp 12949 89
imp 12950 89
all 12951
imp 12952 89
imp 550 12953
imp 12954 89
imp 910 12955
imp 12956 89
+ 3383 3122
= 169 12958
imp 12959 89
all 12960
imp 12961 89
imp 12962 1410
all 12963
all 12964
s 12795
* 12966 5
s 12967
= 1589 12968
imp 12969 89
all 12970
imp 12971 89
* 1 12968
+ 12973 252
= 17 12974
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
imp 12972 12979
imp 12980 89
imp 12981 89
imp 12965 12982
imp 12983 89
imp 12984 89
imp 232 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
all 12991
imp 12992 89
imp 3538 3062
= 7 1416
imp 12995 89
all 12996
imp 12997 89
* 780 747
+ 12999 1
= 13000 2759
imp 13001 89
imp 12998 13002
imp 13003 89
imp 13004 89
all 13005
imp 13006 89
imp 9517 13007
imp 13008 89
imp 12994 13009
imp 13010 89
+ 7452 1
= 13012 4165
imp 13013 89
all 13014
imp 13015 89
+ 4170 1469
= 17 13017
imp 13018 89
all 13019
imp 13020 89
imp 13021 89
imp 13016 13022
imp 13023 89
imp 13024 89
imp 4161 13025
imp 13026 89
imp 13027 89
imp 232 13028
imp 13029 89
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
all 13034
imp 13035 89
imp 4811 4513
* 3126 2759
+ 13038 1
= 13039 3132
imp 13040 89
imp 4820 13041
imp 13042 89
imp 13043 89
all 13044
imp 13045 89
imp 4816 13046
imp 13047 89
imp 13037 13048
imp 13049 89
+ 4783 1
= 13051 4916
imp 13052 89
all 13053
imp 13054 89
+ 4921 3213
= 17 13056
imp 13057 89
all 13058
imp 13059 89
imp 13060 89
imp 13055 13061
imp 13062 89
imp 13063 89
imp 4913 13064
imp 13065 89
imp 13066 89
imp 232 13067
imp 13068 89
imp 13069 89
all 13070
imp 13071 89
imp 13072 89
all 13073
imp 13074 89
= 3126 0
imp 13076 4667
= 289 3122
imp 13078 89
all 13079
imp 13080 89
= 7 3132
imp 13082 89
all 13083
imp 13084 89
* 3122 1639
+ 13086 1
= 13087 3213
imp 13088 89
imp 13085 13089
imp 13090 89
imp 13091 89
all 13092
imp 13093 89
imp 13081 13094
imp 13095 89
imp 13077 13096
imp 13097 89
= 4007 4320
imp 13099 89
all 13100
imp 13101 89
+ 4325 1390
= 17 13103
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
imp 13102 13108
imp 13109 89
imp 13110 89
imp 4316 13111
imp 13112 89
imp 13113 89
imp 232 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
imp 13119 89
all 13120
imp 13121 89
= 3959 1639
imp 13123 89
imp 3957 13124
imp 13125 89
imp 13126 89
all 13127
imp 13128 89
imp 3953 13129
imp 13130 89
imp 3949 13131
imp 13132 89
+ 3466 3132
= 169 13134
imp 13135 89
all 13136
imp 13137 89
imp 13138 1410
all 13139
all 13140
+ 3299 3126
s 13142
* 13143 5
s 13144
= 1477 13145
imp 13146 89
all 13147
imp 13148 89
* 1 13145
+ 13150 569
= 17 13151
imp 13152 89
all 13153
imp 13154 89
imp 13155 89
imp 13149 13156
imp 13157 89
imp 13158 89
imp 13141 13159
imp 13160 89
imp 13161 89
imp 232 13162
imp 13163 89
imp 13164 89
all 13165
imp 13166 89
imp 13167 89
all 13168
imp 13169 89
= 995 3213
imp 13171 89
imp 993 13172
imp 13173 89
imp 13174 89
all 13175
imp 13176 89
imp 417 13177
imp 13178 89
imp 7361 13179
imp 13180 89
imp 13181 3288
imp 13170 13182
imp 13133 13183
imp 13122 13184
imp 13098 13185
imp 13075 13186
= 169 3546
imp 13188 89
all 13189
imp 13190 89
imp 13191 1410
all 13192
all 13193
+ 4914 1
s 3383
* 13196 5
s 13197
= 13195 13198
imp 13199 89
all 13200
imp 13201 89
* 1 13198
+ 13203 3299
= 17 13204
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
imp 13202 13209
imp 13210 89
imp 13211 89
imp 13194 13212
imp 13213 89
imp 13214 89
imp 232 13215
imp 13216 89
imp 13217 89
all 13218
imp 13219 89
imp 13220 89
all 13221
imp 13222 89
= 3122 0
imp 13224 4811
= 289 3132
imp 13226 89
all 13227
imp 13228 89
= 7 3213
imp 13230 89
all 13231
imp 13232 89
* 3132 3126
+ 13234 1
= 13235 3299
imp 13236 89
imp 13233 13237
imp 13238 89
imp 13239 89
all 13240
imp 13241 89
imp 13229 13242
imp 13243 89
imp 13225 13244
imp 13245 89
= 4043 4487
imp 13247 89
all 13248
imp 13249 89
+ 4492 1648
= 17 13251
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
imp 13250 13256
imp 13257 89
imp 13258 89
imp 4483 13259
imp 13260 89
imp 13261 89
imp 232 13262
imp 13263 89
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
all 13268
imp 13269 89
= 4111 3126
imp 13271 89
imp 4081 13272
imp 13273 89
imp 13274 89
all 13275
imp 13276 89
imp 4077 13277
imp 13278 89
imp 4109 13279
imp 13280 89
+ 3546 3213
= 169 13282
imp 13283 89
all 13284
imp 13285 89
imp 13286 1410
all 13287
all 13288
s 12958
* 13290 5
s 13291
= 619 13292
imp 13293 89
all 13294
imp 13295 89
* 1 13292
+ 13297 127
= 17 13298
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
imp 13296 13303
imp 13304 89
imp 13305 89
imp 13289 13306
imp 13307 89
imp 13308 89
imp 232 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
imp 13314 89
all 13315
imp 13316 89
= 894 3299
imp 13318 89
imp 480 13319
imp 13320 89
imp 13321 89
all 13322
imp 13323 89
imp 298 13324
imp 13325 89
imp 932 13326
imp 13327 89
= 780 1
imp 13328 13329
imp 13317 13330
imp 13281 13331
imp 13270 13332
imp 13246 13333
imp 13223 13334
all 13335
= 169 3625
imp 13337 89
all 13338
imp 13339 89
imp 13340 1410
all 13341
all 13342
+ 13196 1
s 3466
* 13345 5
s 13346
= 13344 13347
imp 13348 89
all 13349
imp 13350 89
* 1 13347
+ 13352 3383
= 17 13353
imp 13354 89
all 13355
imp 13356 89
imp 13357 89
imp 13351 13358
imp 13359 89
imp 13360 89
imp 13343 13361
imp 13362 89
imp 13363 89
imp 232 13364
imp 13365 89
imp 13366 89
all 13367
imp 13368 89
imp 13369 89
all 13370
imp 13371 89
= 3132 0
imp 13373 13076
= 289 3213
imp 13375 89
all 13376
imp 13377 89
= 7 3299
imp 13379 89
all 13380
imp 13381 89
* 3213 3122
+ 13383 1
= 13384 3383
imp 13385 89
imp 13382 13386
imp 13387 89
imp 13388 89
all 13389
imp 13390 89
imp 13378 13391
imp 13392 89
imp 13374 13393
imp 13394 89
= 4162 4641
imp 13396 89
all 13397
imp 13398 89
+ 4646 2759
= 17 13400
imp 13401 89
all 13402
imp 13403 89
imp 13404 89
imp 13399 13405
imp 13406 89
imp 13407 89
imp 4637 13408
imp 13409 89
imp 13410 89
imp 232 13411
imp 13412 89
imp 13413 89
all 13414
imp 13415 89
imp 13416 89
all 13417
imp 13418 89
imp 4191 908
* 1390 112
+ 13421 1
= 13422 3122
imp 13423 89
imp 4200 13424
imp 13425 89
imp 13426 89
all 13427
imp 13428 89
imp 4196 13429
imp 13430 89
imp 13420 13431
imp 13432 89
+ 3625 3299
= 169 13434
imp 13435 89
all 13436
imp 13437 89
imp 13438 1410
all 13439
all 13440
s 13134
* 13442 5
s 13443
= 619 13444
imp 13445 89
all 13446
imp 13447 89
* 1 13444
+ 13449 127
= 17 13450
imp 13451 89
all 13452
imp 13453 89
imp 13454 89
imp 13448 13455
imp 13456 89
imp 13457 89
imp 13441 13458
imp 13459 89
imp 13460 89
imp 232 13461
imp 13462 89
imp 13463 89
all 13464
imp 13465 89
imp 13466 89
all 13467
imp 13468 89
= 894 3383
imp 13470 89
imp 480 13471
imp 13472 89
imp 13473 89
all 13474
imp 13475 89
imp 298 13476
imp 13477 89
imp 932 13478
imp 13479 89
imp 13480 1001
imp 13469 13481
imp 13433 13482
imp 13419 13483
imp 13395 13484
imp 13372 13485
all 13486
all 13487
= 169 3705
imp 13489 89
all 13490
imp 13491 89
imp 13492 1410
all 13493
all 13494
+ 13345 1
s 3546
* 13497 5
s 13498
= 13496 13499
imp 13500 89
all 13501
imp 13502 89
* 1 13499
+ 13504 3466
= 17 13505
imp 13506 89
all 13507
imp 13508 89
imp 13509 89
imp 13503 13510
imp 13511 89
imp 13512 89
imp 13495 13513
imp 13514 89
imp 13515 89
imp 232 13516
imp 13517 89
imp 13518 89
all 13519
imp 13520 89
imp 13521 89
all 13522
imp 13523 89
= 3213 0
imp 13525 13224
= 289 3299
imp 13527 89
all 13528
imp 13529 89
= 7 3383
imp 13531 89
all 13532
imp 13533 89
* 3299 3132
+ 13535 1
= 13536 3466
imp 13537 89
imp 13534 13538
imp 13539 89
imp 13540 89
all 13541
imp 13542 89
imp 13530 13543
imp 13544 89
imp 13526 13545
imp 13546 89
= 1477 4785
imp 13548 89
all 13549
imp 13550 89
+ 4790 569
= 17 13552
imp 13553 89
all 13554
imp 13555 89
imp 13556 89
imp 13551 13557
imp 13558 89
imp 13559 89
imp 4781 13560
imp 13561 89
imp 13562 89
imp 232 13563
imp 13564 89
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
all 13569
imp 13570 89
= 1507 3132
imp 13572 89
imp 993 13573
imp 13574 89
imp 13575 89
all 13576
imp 13577 89
imp 417 13578
imp 13579 89
imp 1506 13580
imp 13581 89
+ 3705 3383
= 169 13583
imp 13584 89
all 13585
imp 13586 89
imp 13587 1410
all 13588
all 13589
s 13282
* 13591 5
s 13592
= 619 13593
imp 13594 89
all 13595
imp 13596 89
* 1 13593
+ 13598 127
= 17 13599
imp 13600 89
all 13601
imp 13602 89
imp 13603 89
imp 13597 13604
imp 13605 89
imp 13606 89
imp 13590 13607
imp 13608 89
imp 13609 89
imp 232 13610
imp 13611 89
imp 13612 89
all 13613
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
= 894 3466
imp 13619 89
imp 480 13620
imp 13621 89
imp 13622 89
all 13623
imp 13624 89
imp 298 13625
imp 13626 89
imp 932 13627
imp 13628 89
imp 13629 1001
imp 13618 13630
imp 13582 13631
imp 13571 13632
imp 13547 13633
imp 13524 13634
all 13635
all 13636
all 13637
= 169 3775
imp 13639 89
all 13640
imp 13641 89
imp 13642 1410
all 13643
all 13644
+ 13497 1
s 3625
* 13647 5
s 13648
= 13646 13649
imp 13650 89
all 13651
imp 13652 89
* 1 13649
+ 13654 3546
= 17 13655
imp 13656 89
all 13657
imp 13658 89
imp 13659 89
imp 13653 13660
imp 13661 89
imp 13662 89
imp 13645 13663
imp 13664 89
imp 13665 89
imp 232 13666
imp 13667 89
imp 13668 89
all 13669
imp 13670 89
imp 13671 89
all 13672
imp 13673 89
= 3299 0
imp 13675 1446
= 289 3383
imp 13677 89
all 13678
imp 13679 89
= 7 3466
imp 13681 89
all 13682
imp 13683 89
* 3383 252
+ 13685 1
= 13686 3546
imp 13687 89
imp 13684 13688
imp 13689 89
imp 13690 89
all 13691
imp 13692 89
imp 13680 13693
imp 13694 89
imp 13676 13695
imp 13696 89
= 1477 4916
imp 13698 89
all 13699
imp 13700 89
+ 4921 569
= 17 13702
imp 13703 89
all 13704
imp 13705 89
imp 13706 89
imp 13701 13707
imp 13708 89
imp 13709 89
imp 4913 13710
imp 13711 89
imp 13712 89
imp 232 13713
imp 13714 89
imp 13715 89
all 13716
imp 13717 89
imp 13718 89
all 13719
imp 13720 89
+ 3775 3466
= 169 13722
imp 13723 89
all 13724
imp 13725 89
imp 13726 1410
all 13727
all 13728
s 13434
* 13730 5
s 13731
= 619 13732
imp 13733 89
all 13734
imp 13735 89
* 1 13732
+ 13737 127
= 17 13738
imp 13739 89
all 13740
imp 13741 89
imp 13742 89
imp 13736 13743
imp 13744 89
imp 13745 89
imp 13729 13746
imp 13747 89
imp 13748 89
imp 232 13749
imp 13750 89
imp 13751 89
all 13752
imp 13753 89
imp 13754 89
all 13755
imp 13756 89
= 894 3546
imp 13758 89
imp 480 13759
imp 13760 89
imp 13761 89
all 13762
imp 13763 89
imp 298 13764
imp 13765 89
imp 932 13766
imp 13767 89
imp 13768 1001
imp 13757 13769
imp 1518 13770
imp 13721 13771
imp 13697 13772
imp 13674 13773
all 13774
all 13775
all 13776
all 13777
= 169 3829
imp 13779 89
all 13780
imp 13781 89
imp 13782 1410
all 13783
all 13784
s 3705
* 13786 5
s 13787
= 1415 13788
imp 13789 89
all 13790
imp 13791 89
* 1 13788
+ 13793 747
= 17 13794
imp 13795 89
all 13796
imp 13797 89
imp 13798 89
imp 13792 13799
imp 13800 89
imp 13801 89
imp 13785 13802
imp 13803 89
imp 13804 89
imp 232 13805
imp 13806 89
imp 13807 89
all 13808
imp 13809 89
imp 13810 89
all 13811
imp 13812 89
= 1457 3625
imp 13814 89
imp 1455 13815
imp 13816 89
imp 13817 89
all 13818
imp 13819 89
imp 1451 13820
imp 13821 89
imp 1447 13822
imp 13823 89
= 1477 13198
imp 13825 89
all 13826
imp 13827 89
+ 13203 569
= 17 13829
imp 13830 89
all 13831
imp 13832 89
imp 13833 89
imp 13828 13834
imp 13835 89
imp 13836 89
imp 13194 13837
imp 13838 89
imp 13839 89
imp 232 13840
imp 13841 89
imp 13842 89
all 13843
imp 13844 89
imp 13845 89
all 13846
imp 13847 89
+ 3829 3546
= 169 13849
imp 13850 89
all 13851
imp 13852 89
imp 13853 1410
all 13854
all 13855
s 13583
* 13857 5
s 13858
= 619 13859
imp 13860 89
all 13861
imp 13862 89
* 1 13859
+ 13864 127
= 17 13865
imp 13866 89
all 13867
imp 13868 89
imp 13869 89
imp 13863 13870
imp 13871 89
imp 13872 89
imp 13856 13873
imp 13874 89
imp 13875 89
imp 232 13876
imp 13877 89
imp 13878 89
all 13879
imp 13880 89
imp 13881 89
all 13882
imp 13883 89
= 894 3625
imp 13885 89
imp 480 13886
imp 13887 89
imp 13888 89
all 13889
imp 13890 89
imp 298 13891
imp 13892 89
imp 932 13893
imp 13894 89
imp 13895 1001
imp 13884 13896
imp 1518 13897
imp 13848 13898
imp 13824 13899
imp 13813 13900
all 13901
all 13902
all 13903
all 13904
all 13905
v n28
= 169 13907
imp 13908 89
all 13909
imp 13910 89
imp 13911 1410
all 13912
all 13913
s 3775
* 13915 5
s 13916
= 1415 13917
imp 13918 89
all 13919
imp 13920 89
* 1 13917
+ 13922 747
= 17 13923
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
imp 13921 13928
imp 13929 89
imp 13930 89
imp 13914 13931
imp 13932 89
imp 13933 89
imp 232 13934
imp 13935 89
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
all 13940
imp 13941 89
= 1457 3705
imp 13943 89
imp 1455 13944
imp 13945 89
imp 13946 89
all 13947
imp 13948 89
imp 1451 13949
imp 13950 89
imp 1447 13951
imp 13952 89
+ 13907 1469
= 169 13954
imp 13955 89
all 13956
imp 13957 89
imp 13958 1410
all 13959
all 13960
+ 3775 780
s 13962
* 13963 5
s 13964
= 619 13965
imp 13966 89
all 13967
imp 13968 89
* 1 13965
+ 13970 127
= 17 13971
imp 13972 89
all 13973
imp 13974 89
imp 13975 89
imp 13969 13976
imp 13977 89
imp 13978 89
imp 13961 13979
imp 13980 89
imp 13981 89
imp 232 13982
imp 13983 89
imp 13984 89
all 13985
imp 13986 89
imp 13987 89
all 13988
imp 13989 89
= 894 3705
imp 13991 89
imp 480 13992
imp 13993 89
imp 13994 89
all 13995
imp 13996 89
imp 298 13997
imp 13998 89
imp 932 13999
imp 14000 89
imp 14001 1001
imp 13990 14002
imp 1518 14003
imp 1505 14004
imp 13953 14005
imp 13942 14006
all 14007
all 14008
all 14009
all 14010
all 14011
all 14012
= 1457 3775
imp 14014 89
imp 1455 14015
imp 14016 89
imp 14017 89
all 14018
imp 14019 89
imp 1451 14020
imp 14021 89
imp 1447 14022
imp 14023 89
= 894 3775
imp 14025 89
imp 480 14026
imp 14027 89
imp 14028 89
all 14029
imp 14030 89
imp 298 14031
imp 14032 89
imp 932 14033
imp 14034 89
imp 14035 1001
imp 1555 14036
imp 1518 14037
imp 1505 14038
imp 14024 14039
imp 1444 14040
all 14041
all 14042
all 14043
all 14044
all 14045
all 14046
all 14047
spec 1580 3122 2870
spec 14048 3126 14049
spec 14013 1390 14050
spec 13906 1639 14051
spec 13778 1648 14052
spec 13638 747 14053
spec 13488 576 14054
spec 13336 17 14055
spec 13187 5 14056
mp 4810 14057 2870
mp 13050 14058 2870
mp 13036 14059 2870
mp 13011 14060 2870
mp 12993 14061 2870
mp 12957 14062 2870
subst 12946 576 5 14063 2870
mp 12884 12934 14064
mp 1765 14065 2870
refl 569
law 14067
subst 2596 569 1 14066 14068
= 1457 3213
imp 14070 89
imp 1455 14071
imp 14072 89
imp 14073 89
all 14074
imp 14075 89
imp 1451 14076
imp 14077 89
imp 1447 14078
imp 14079 89
= 1415 12968
imp 14081 89
all 14082
imp 14083 89
+ 12973 747
= 17 14085
imp 14086 89
all 14087
imp 14088 89
imp 14089 89
imp 14084 14090
imp 14091 89
imp 14092 89
imp 12965 14093
imp 14094 89
imp 14095 89
imp 232 14096
imp 14097 89
imp 14098 89
all 14099
imp 14100 89
imp 14101 89
all 14102
imp 14103 89
= 2635 13145
imp 14105 89
all 14106
imp 14107 89
+ 13150 780
= 17 14109
imp 14110 89
all 14111
imp 14112 89
imp 14113 89
imp 14108 14114
imp 14115 89
imp 14116 89
imp 13141 14117
imp 14118 89
imp 14119 89
imp 232 14120
imp 14121 89
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
= 2671 3299
imp 14129 89
imp 2669 14130
imp 14131 89
imp 14132 89
all 14133
imp 14134 89
imp 2665 14135
imp 14136 89
imp 2661 14137
imp 14138 89
= 1507 3213
imp 14140 89
imp 993 14141
imp 14142 89
imp 14143 89
all 14144
imp 14145 89
imp 417 14146
imp 14147 89
imp 1506 14148
imp 14149 89
imp 3100 5715
imp 14150 14151
imp 13170 14152
imp 5134 14153
imp 14139 14154
imp 14128 14155
= 5388 13292
imp 14157 89
all 14158
imp 14159 89
+ 13297 1416
= 17 14161
imp 14162 89
all 14163
imp 14164 89
imp 14165 89
imp 14160 14166
imp 14167 89
imp 14168 89
imp 13289 14169
imp 14170 89
imp 14171 89
imp 232 14172
imp 14173 89
imp 14174 89
all 14175
imp 14176 89
imp 14177 89
all 14178
imp 14179 89
imp 3062 2660
* 747 576
+ 14182 1
= 14183 3383
imp 14184 89
imp 3071 14185
imp 14186 89
imp 14187 89
all 14188
imp 14189 89
imp 3067 14190
imp 14191 89
imp 14181 14192
imp 14193 89
= 252 569
imp 1689 14195
= 1477 216
imp 14197 89
all 14198
imp 14199 89
+ 1700 569
= 14201 576
imp 14202 89
all 14203
imp 14204 89
imp 14205 89
imp 14200 14206
imp 14207 89
imp 1695 14208
imp 14209 89
imp 14196 14210
imp 14211 89
= 7451 13292
imp 14213 89
all 14214
imp 14215 89
+ 13297 576
= 17 14217
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
imp 14216 14222
imp 14223 89
imp 14224 89
imp 13289 14225
imp 14226 89
imp 14227 89
imp 232 14228
imp 14229 89
imp 14230 89
all 14231
imp 14232 89
imp 14233 89
all 14234
imp 14235 89
= 8092 3299
imp 14237 89
imp 7484 14238
imp 14239 89
imp 14240 89
all 14241
imp 14242 89
imp 2230 14243
imp 14244 89
imp 8090 14245
imp 14246 89
imp 1765 8888
imp 14247 14248
imp 14236 14249
imp 14212 14250
imp 14194 14251
imp 14180 14252
all 14253
= 13012 13444
imp 14255 89
all 14256
imp 14257 89
+ 13449 1469
= 17 14259
imp 14260 89
all 14261
imp 14262 89
imp 14263 89
imp 14258 14264
imp 14265 89
imp 14266 89
imp 13441 14267
imp 14268 89
imp 14269 89
imp 232 14270
imp 14271 89
imp 14272 89
all 14273
imp 14274 89
imp 14275 89
all 14276
imp 14277 89
= 13000 3466
imp 14279 89
imp 12998 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
imp 9517 14285
imp 14286 89
imp 12994 14287
imp 14288 89
= 569 576
imp 1689 14290
= 12873 747
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
imp 12872 14296
imp 14297 89
imp 1695 14298
imp 14299 89
imp 14291 14300
imp 14301 89
= 1589 13444
imp 14303 89
all 14304
imp 14305 89
+ 13449 252
= 17 14307
imp 14308 89
all 14309
imp 14310 89
imp 14311 89
imp 14306 14312
imp 14313 89
imp 14314 89
imp 13441 14315
imp 14316 89
imp 14317 89
imp 232 14318
imp 14319 89
imp 14320 89
all 14321
imp 14322 89
imp 14323 89
all 14324
imp 14325 89
= 915 3383
imp 14327 89
imp 914 14328
imp 14329 89
imp 14330 89
all 14331
imp 14332 89
imp 550 14333
imp 14334 89
imp 910 14335
imp 14336 89
imp 1765 5975
imp 14337 14338
imp 14326 14339
imp 14302 14340
imp 14289 14341
imp 14278 14342
all 14343
all 14344
= 4007 13593
imp 14346 89
all 14347
imp 14348 89
+ 13598 1390
= 17 14350
imp 14351 89
all 14352
imp 14353 89
imp 14354 89
imp 14349 14355
imp 14356 89
imp 14357 89
imp 13590 14358
imp 14359 89
imp 14360 89
imp 232 14361
imp 14362 89
imp 14363 89
all 14364
imp 14365 89
imp 14366 89
all 14367
imp 14368 89
= 3959 3546
imp 14370 89
imp 3957 14371
imp 14372 89
imp 14373 89
all 14374
imp 14375 89
imp 3953 14376
imp 14377 89
imp 3949 14378
imp 14379 89
= 112 747
imp 1689 14381
= 1701 780
imp 14383 89
all 14384
imp 14385 89
imp 14386 89
imp 1699 14387
imp 14388 89
imp 1695 14389
imp 14390 89
imp 14382 14391
imp 14392 89
= 1589 13593
imp 14394 89
all 14395
imp 14396 89
+ 13598 252
= 17 14398
imp 14399 89
all 14400
imp 14401 89
imp 14402 89
imp 14397 14403
imp 14404 89
imp 14405 89
imp 13590 14406
imp 14407 89
imp 14408 89
imp 232 14409
imp 14410 89
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
all 14415
imp 14416 89
= 915 3466
imp 14418 89
imp 914 14419
imp 14420 89
imp 14421 89
all 14422
imp 14423 89
imp 550 14424
imp 14425 89
imp 910 14426
imp 14427 89
imp 14428 1767
imp 14417 14429
imp 14393 14430
imp 14380 14431
imp 14369 14432
all 14433
all 14434
all 14435
= 4043 13732
imp 14437 89
all 14438
imp 14439 89
+ 13737 1648
= 17 14441
imp 14442 89
all 14443
imp 14444 89
imp 14445 89
imp 14440 14446
imp 14447 89
imp 14448 89
imp 13729 14449
imp 14450 89
imp 14451 89
imp 232 14452
imp 14453 89
imp 14454 89
all 14455
imp 14456 89
imp 14457 89
all 14458
imp 14459 89
= 4083 3625
imp 14461 89
imp 4081 14462
imp 14463 89
imp 14464 89
all 14465
imp 14466 89
imp 4077 14467
imp 14468 89
imp 4073 14469
imp 14470 89
= 1589 13732
imp 14472 89
all 14473
imp 14474 89
+ 13737 252
= 17 14476
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
imp 14475 14481
imp 14482 89
imp 14483 89
imp 13729 14484
imp 14485 89
imp 14486 89
imp 232 14487
imp 14488 89
imp 14489 89
all 14490
imp 14491 89
imp 14492 89
all 14493
imp 14494 89
= 915 3546
imp 14496 89
imp 914 14497
imp 14498 89
imp 14499 89
all 14500
imp 14501 89
imp 550 14502
imp 14503 89
imp 910 14504
imp 14505 89
imp 14506 1767
imp 14495 14507
imp 1712 14508
imp 14471 14509
imp 14460 14510
all 14511
all 14512
all 14513
all 14514
= 1415 13859
imp 14516 89
all 14517
imp 14518 89
+ 13864 747
= 17 14520
imp 14521 89
all 14522
imp 14523 89
imp 14524 89
imp 14519 14525
imp 14526 89
imp 14527 89
imp 13856 14528
imp 14529 89
imp 14530 89
imp 232 14531
imp 14532 89
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
all 14537
imp 14538 89
= 1589 13859
imp 14540 89
all 14541
imp 14542 89
+ 13864 252
= 17 14544
imp 14545 89
all 14546
imp 14547 89
imp 14548 89
imp 14543 14549
imp 14550 89
imp 14551 89
imp 13856 14552
imp 14553 89
imp 14554 89
imp 232 14555
imp 14556 89
imp 14557 89
all 14558
imp 14559 89
imp 14560 89
all 14561
imp 14562 89
= 915 3625
imp 14564 89
imp 914 14565
imp 14566 89
imp 14567 89
all 14568
imp 14569 89
imp 550 14570
imp 14571 89
imp 910 14572
imp 14573 89
imp 14574 1767
imp 14563 14575
imp 1712 14576
imp 13953 14577
imp 14539 14578
all 14579
all 14580
all 14581
all 14582
all 14583
= 1415 13965
imp 14585 89
all 14586
imp 14587 89
+ 13970 747
= 17 14589
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
imp 14588 14594
imp 14595 89
imp 14596 89
imp 13961 14597
imp 14598 89
imp 14599 89
imp 232 14600
imp 14601 89
imp 14602 89
all 14603
imp 14604 89
imp 14605 89
all 14606
imp 14607 89
= 1589 13965
imp 14609 89
all 14610
imp 14611 89
+ 13970 252
= 17 14613
imp 14614 89
all 14615
imp 14616 89
imp 14617 89
imp 14612 14618
imp 14619 89
imp 14620 89
imp 13961 14621
imp 14622 89
imp 14623 89
imp 232 14624
imp 14625 89
imp 14626 89
all 14627
imp 14628 89
imp 14629 89
all 14630
imp 14631 89
= 915 3705
imp 14633 89
imp 914 14634
imp 14635 89
imp 14636 89
all 14637
imp 14638 89
imp 550 14639
imp 14640 89
imp 910 14641
imp 14642 89
imp 14643 1767
imp 14632 14644
imp 1712 14645
imp 14024 14646
imp 14608 14647
all 14648
all 14649
all 14650
all 14651
all 14652
all 14653
spec 14654 1390 2870
spec 14584 252 14655
spec 14515 127 14656
spec 14436 112 14657
spec 14345 17 14658
spec 14254 5 14659
spec 14156 1 14660
mp 14104 14661 2870
mp 14080 14662 2870
mp 1712 14663 2870
mp 12993 14664 2870
mp 12957 14665 2870
mp 1765 14666 2870
subst 5715 1 569 14069 14667
= 780 127
imp 1689 14669
= 5388 216
imp 14671 89
all 14672
imp 14673 89
+ 1700 1416
= 14675 252
imp 14676 89
all 14677
imp 14678 89
imp 14679 89
imp 14674 14680
imp 14681 89
imp 1695 14682
imp 14683 89
imp 14670 14684
imp 14685 89
= 1416 252
imp 1689 14687
= 13012 216
imp 14689 89
all 14690
imp 14691 89
+ 1700 1469
= 14693 569
imp 14694 89
all 14695
imp 14696 89
imp 14697 89
imp 14692 14698
imp 14699 89
imp 1695 14700
imp 14701 89
imp 14688 14702
imp 14703 89
imp 6020 12866
imp 14704 14705
imp 5174 104
imp 4588 14707
all 14708
= 1051 747
imp 14710 89
all 14711
imp 14712 89
imp 14713 89
imp 797 14714
imp 14715 89
imp 550 14716
imp 14717 89
imp 2558 14718
imp 14719 89
imp 6049 104
imp 14720 14721
all 14722
all 14723
spec 1067 127 2870
spec 14724 216 14725
spec 14709 780 14726
spec 14706 112 14727
imp 1689 12866
= 14693 5
imp 14730 89
all 14731
imp 14732 89
imp 14733 89
imp 14692 14734
imp 14735 89
imp 1695 14736
imp 14737 89
imp 14729 14738
imp 14739 89
imp 4811 4667
* 3126 1639
+ 14742 1
= 14743 3213
imp 14744 89
imp 4820 14745
imp 14746 89
imp 14747 89
all 14748
imp 14749 89
imp 4816 14750
imp 14751 89
imp 14741 14752
imp 14753 89
imp 13076 4811
* 3122 3126
+ 14756 1
= 14757 3299
imp 14758 89
imp 13085 14759
imp 14760 89
imp 14761 89
all 14762
imp 14763 89
imp 13081 14764
imp 14765 89
imp 14755 14766
imp 14767 89
= 3031 3299
imp 14769 89
imp 2669 14770
imp 14771 89
imp 14772 89
all 14773
imp 14774 89
imp 2665 14775
imp 14776 89
imp 3029 14777
imp 14778 89
= 1469 1
imp 14779 14780
imp 14128 14781
imp 4396 14782
imp 4345 14783
imp 14768 14784
imp 13075 14785
imp 13224 13076
* 3132 3122
+ 14788 1
= 14789 3383
imp 14790 89
imp 13233 14791
imp 14792 89
imp 14793 89
all 14794
imp 14795 89
imp 13229 14796
imp 14797 89
imp 14787 14798
imp 14799 89
imp 4513 4346
* 2759 1648
+ 14802 1
= 14803 3122
imp 14804 89
imp 4522 14805
imp 14806 89
imp 14807 89
all 14808
imp 14809 89
imp 4518 14810
imp 14811 89
imp 14801 14812
imp 14813 89
= 1390 1
imp 13480 14815
imp 13317 14816
imp 14814 14817
imp 4512 14818
imp 14800 14819
imp 13223 14820
all 14821
imp 13373 13224
* 3213 3132
+ 14824 1
= 14825 3466
imp 14826 89
imp 13382 14827
imp 14828 89
imp 14829 89
all 14830
imp 14831 89
imp 13378 14832
imp 14833 89
imp 14823 14834
imp 14835 89
imp 4667 908
* 1639 112
+ 14838 1
= 14839 3132
imp 14840 89
imp 4676 14841
imp 14842 89
imp 14843 89
all 14844
imp 14845 89
imp 4672 14846
imp 14847 89
imp 14837 14848
imp 14849 89
imp 13469 13630
imp 14850 14851
imp 4666 14852
imp 14836 14853
imp 13372 14854
all 14855
all 14856
imp 13525 13373
* 3299 3213
+ 14859 1
= 14860 3546
imp 14861 89
imp 13534 14862
imp 14863 89
imp 14864 89
all 14865
imp 14866 89
imp 13530 14867
imp 14868 89
imp 14858 14869
imp 14870 89
imp 13618 13769
imp 14150 14872
imp 13571 14873
imp 14871 14874
imp 13524 14875
all 14876
all 14877
all 14878
= 13686 3625
imp 14880 89
imp 13684 14881
imp 14882 89
imp 14883 89
all 14884
imp 14885 89
imp 13680 14886
imp 14887 89
imp 13676 14888
imp 14889 89
imp 13757 13896
imp 1518 14891
imp 13721 14892
imp 14890 14893
imp 13674 14894
all 14895
all 14896
all 14897
all 14898
imp 13884 14002
imp 1518 14900
imp 13848 14901
imp 13953 14902
imp 13813 14903
all 14904
all 14905
all 14906
all 14907
all 14908
imp 13990 14036
imp 1518 14910
imp 1505 14911
imp 14024 14912
imp 13942 14913
all 14914
all 14915
all 14916
all 14917
all 14918
all 14919
= 1457 3829
imp 14921 89
imp 1455 14922
imp 14923 89
imp 14924 89
all 14925
imp 14926 89
imp 1451 14927
imp 14928 89
imp 1447 14929
imp 14930 89
= 894 3829
imp 14932 89
imp 480 14933
imp 14934 89
imp 14935 89
all 14936
imp 14937 89
imp 298 14938
imp 14939 89
imp 932 14940
imp 14941 89
imp 14942 1001
imp 1555 14943
imp 1518 14944
imp 1505 14945
imp 14931 14946
imp 1444 14947
all 14948
all 14949
all 14950
all 14951
all 14952
all 14953
all 14954
spec 1580 3132 2870
spec 14955 3126 14956
spec 14920 1390 14957
spec 14909 1639 14958
spec 14899 2759 14959
spec 14879 1469 14960
spec 14857 1416 14961
spec 14822 252 14962
spec 14786 127 14963
mp 4810 14964 2870
mp 14754 14965 2870
mp 4190 14966 2870
mp 4241 14967 2870
mp 14104 14968 2870
mp 14080 14969 2870
subst 14740 1416 127 14970 2870
mp 14686 14728 14971
mp 1712 14972 2870
subst 12866 112 569 14668 14973
mp 12865 2870 14974
intro 14975
gen 14976
mp 7321 7323 14977
intro 14978
dne 14979
mp 12864 2870 14980
intro 14981
gen 14982
mp 12847 12863 14983
intro 14984
dne 14985
mp 3121 2870 14986
intro 14987
gen 14988
mp 12833 12834 14989
intro 14990
dne 14991
mp 3120 2870 14992
intro 14993
gen 14994
mp 7321 7323 14995
intro 14996
dne 14997
mp 3088 2870 14998
intro 14999
gen 15000
mp 12778 12794 15001
intro 15002
dne 15003
mp 3061 2870 15004
intro 15005
gen 15006
mp 12763 12765 15007
intro 15008
dne 15009
intro 15010
intro 15011
intro 15012
intro 15013
intro 15014
intro 15015
gen 15016
gen 15017
gen 15018
gen 15019
gen 15020
gen 15021
gen 15022
intro 15023
intro 15024
intro 15025
intro 15026
gen 15027
gen 15028
gen 15029
gen 15030
gen 15031
gen 15032
mp 1860 12724 15033
intro 15034
= 9920 780
imp 15036 89
imp 480 15037
imp 15038 89
imp 15039 89
all 15040
imp 15041 89
imp 298 15042
imp 15043 89
imp 12306 15044
imp 15045 89
imp 908 1328
+ 12688 1
= 15048 1416
imp 15049 89
imp 914 15050
imp 15051 89
imp 15052 89
all 15053
imp 15054 89
imp 550 15055
imp 15056 89
imp 15047 15057
imp 15058 89
= 1070 1416
imp 15060 89
imp 914 15061
imp 15062 89
imp 15063 89
all 15064
imp 15065 89
imp 550 15066
imp 15067 89
imp 1069 15068
imp 15069 89
imp 15070 1766
imp 15059 15071
= 147 1469
imp 15073 89
imp 993 15074
imp 15075 89
imp 15076 89
all 15077
imp 15078 89
imp 417 15079
imp 15080 89
imp 1329 15081
imp 15082 89
= 995 1469
imp 15084 89
imp 993 15085
imp 15086 89
imp 15087 89
all 15088
imp 15089 89
imp 417 15090
imp 15091 89
imp 7361 15092
imp 15093 89
imp 15094 104
imp 15083 15095
all 15096
= 1070 1390
imp 15098 89
imp 914 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
imp 550 15104
imp 15105 89
imp 1069 15106
imp 15107 89
imp 15108 104
imp 1747 15109
all 15110
all 15111
spec 1086 747 2870
spec 15112 5 15113
spec 15097 17 15114
spec 15072 1 15115
imp 191 1328
= 11936 1416
imp 15118 89
imp 436 15119
imp 15120 89
imp 15121 89
all 15122
imp 15123 89
imp 302 15124
imp 15125 89
imp 15117 15126
imp 15127 89
* 747 569
s 15129
+ 15130 1
= 15131 1530
imp 15132 89
all 15133
imp 15134 89
+ 1535 15129
= 17 15136
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
imp 15135 15141
imp 15142 89
imp 15143 89
imp 1526 15144
imp 15145 89
imp 15146 89
imp 232 15147
imp 15148 89
imp 15149 89
all 15150
imp 15151 89
imp 15152 89
all 15153
imp 15154 89
+ 1648 1390
= 169 15156
imp 15157 89
all 15158
imp 15159 89
imp 15160 1410
all 15161
all 15162
+ 1469 1416
s 15164
* 15165 5
s 15166
= 1589 15167
imp 15168 89
all 15169
imp 15170 89
* 1 15167
+ 15172 252
= 17 15173
imp 15174 89
all 15175
imp 15176 89
imp 15177 89
imp 15171 15178
imp 15179 89
imp 15180 89
imp 15163 15181
imp 15182 89
imp 15183 89
imp 232 15184
imp 15185 89
imp 15186 89
all 15187
imp 15188 89
imp 15189 89
all 15190
imp 15191 89
= 722 15167
imp 15193 89
all 15194
imp 15195 89
+ 15172 112
= 17 15197
imp 15198 89
all 15199
imp 15200 89
imp 15201 89
imp 15196 15202
imp 15203 89
imp 15204 89
imp 15163 15205
imp 15206 89
imp 15207 89
imp 232 15208
imp 15209 89
imp 15210 89
all 15211
imp 15212 89
imp 15213 89
all 15214
imp 15215 89
imp 15216 1001
imp 15192 15217
+ 2759 1648
= 169 15219
imp 15220 89
all 15221
imp 15222 89
imp 15223 1410
all 15224
all 15225
s 1519
* 15227 5
s 15228
= 619 15229
imp 15230 89
all 15231
imp 15232 89
* 1 15229
+ 15234 127
= 17 15235
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
imp 15233 15240
imp 15241 89
imp 15242 89
imp 15226 15243
imp 15244 89
imp 15245 89
imp 232 15246
imp 15247 89
imp 15248 89
all 15249
imp 15250 89
imp 15251 89
all 15252
imp 15253 89
= 722 15229
imp 15255 89
all 15256
imp 15257 89
+ 15234 112
= 17 15259
imp 15260 89
all 15261
imp 15262 89
imp 15263 89
imp 15258 15264
imp 15265 89
imp 15266 89
imp 15226 15267
imp 15268 89
imp 15269 89
imp 232 15270
imp 15271 89
imp 15272 89
all 15273
imp 15274 89
imp 15275 89
all 15276
imp 15277 89
imp 15278 104
imp 15254 15279
all 15280
+ 576 569
spec 5519 15282 5520
spec 15281 5 15283
spec 15218 1289 15284
mp 1555 15285 2870
= 722 1419
imp 15287 89
all 15288
imp 15289 89
+ 1424 112
= 17 15291
imp 15292 89
all 15293
imp 15294 89
imp 15295 89
imp 15290 15296
imp 15297 89
imp 15298 89
imp 1413 15299
imp 15300 89
imp 15301 89
imp 232 15302
imp 15303 89
imp 15304 89
all 15305
imp 15306 89
imp 15307 89
all 15308
imp 15309 89
* 780 112
s 15311
+ 15312 1
= 15313 15167
imp 15314 89
all 15315
imp 15316 89
+ 15172 15311
= 17 15318
imp 15319 89
all 15320
imp 15321 89
imp 15322 89
imp 15317 15323
imp 15324 89
imp 15325 89
imp 15163 15326
imp 15327 89
imp 15328 89
imp 232 15329
imp 15330 89
imp 15331 89
all 15332
imp 15333 89
imp 15334 89
all 15335
imp 15336 89
imp 15310 15337
+ 2759 569
= 169 15339
imp 15340 89
all 15341
imp 15342 89
imp 15343 1410
all 15344
all 15345
s 3972
+ 15347 1
+ 1390 127
s 15349
* 15350 5
s 15351
= 15348 15352
imp 15353 89
all 15354
imp 15355 89
* 1 15352
+ 15357 3972
= 17 15358
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
imp 15356 15363
imp 15364 89
imp 15365 89
imp 15346 15366
imp 15367 89
imp 15368 89
imp 232 15369
imp 15370 89
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
all 15375
imp 15376 89
imp 2431 15377
all 15378
= 722 7454
imp 15380 89
all 15381
imp 15382 89
+ 7459 112
= 17 15384
imp 15385 89
all 15386
imp 15387 89
imp 15388 89
imp 15383 15389
imp 15390 89
imp 15391 89
imp 7450 15392
imp 15393 89
imp 15394 89
imp 232 15395
imp 15396 89
imp 15397 89
all 15398
imp 15399 89
imp 15400 89
all 15401
imp 15402 89
+ 1639 569
= 169 15404
imp 15405 89
all 15406
imp 15407 89
imp 15408 1410
all 15409
all 15410
+ 1648 127
s 15412
* 15413 5
s 15414
= 1291 15415
imp 15416 89
all 15417
imp 15418 89
* 1 15415
+ 15420 1289
= 17 15421
imp 15422 89
all 15423
imp 15424 89
imp 15425 89
imp 15419 15426
imp 15427 89
imp 15428 89
imp 15411 15429
imp 15430 89
imp 15431 89
imp 232 15432
imp 15433 89
imp 15434 89
all 15435
imp 15436 89
imp 15437 89
all 15438
imp 15439 89
imp 2431 15440
all 15441
all 15442
imp 15403 15443
imp 1285 1410
all 15445
all 15446
imp 15447 1309
imp 15448 89
imp 15449 89
imp 232 15450
imp 15451 89
imp 15452 89
all 15453
imp 15454 89
imp 15455 89
all 15456
imp 15457 89
imp 2431 15458
all 15459
all 15460
imp 2431 15461
all 15462
spec 1326 216 2870
spec 15463 576 15464
spec 15444 252 15465
mp 1444 15466 2870
spec 15379 569 15467
spec 15338 112 15468
mp 1505 15469 2870
mp 15155 15286 15470
subst 961 5 1289 15471 7151
= 2671 1416
imp 15473 89
imp 2669 15474
imp 15475 89
imp 15476 89
all 15477
imp 15478 89
imp 2665 15479
imp 15480 89
imp 2661 15481
imp 15482 89
= 8702 569
imp 15484 89
imp 7484 15485
imp 15486 89
imp 15487 89
all 15488
imp 15489 89
imp 2230 15490
imp 15491 89
imp 9332 15492
imp 15493 89
* 569 127
= 15495 0
imp 15496 191
= 289 2684
imp 15498 89
all 15499
imp 15500 89
= 7 15129
imp 15502 89
all 15503
imp 15504 89
* 2684 5
+ 15506 1
= 15507 1416
imp 15508 89
imp 15505 15509
imp 15510 89
imp 15511 89
all 15512
imp 15513 89
imp 15501 15514
imp 15515 89
imp 15497 15516
imp 15517 89
imp 15494 15518
imp 15483 15519
imp 2230 15520
imp 2665 15521
= 7535 1469
imp 15523 89
imp 3071 15524
imp 15525 89
imp 15526 89
all 15527
imp 15528 89
imp 3067 15529
imp 15530 89
imp 7534 15531
imp 15532 89
* 569 5
+ 15534 1
= 15535 17
imp 15536 89
imp 1455 15537
imp 15538 89
imp 15539 89
all 15540
imp 15541 89
imp 1451 15542
imp 15543 89
imp 8137 15544
imp 15545 89
= 2684 0
imp 15547 191
= 289 15129
imp 15549 89
all 15550
imp 15551 89
* 780 576
= 7 15553
imp 15554 89
all 15555
imp 15556 89
* 15129 5
+ 15558 1
= 15559 1469
imp 15560 89
imp 15557 15561
imp 15562 89
imp 15563 89
all 15564
imp 15565 89
imp 15552 15566
imp 15567 89
imp 15548 15568
imp 15569 89
imp 15546 15570
imp 15533 15571
imp 1451 15572
imp 3067 15573
all 15574
imp 3538 909
* 780 17
+ 15577 1
= 15578 1390
imp 15579 89
imp 12998 15580
imp 15581 89
imp 15582 89
all 15583
imp 15584 89
imp 9517 15585
imp 15586 89
imp 15576 15587
imp 15588 89
= 2537 0
imp 15590 191
= 289 15311
imp 15592 89
all 15593
imp 15594 89
= 7 3986
imp 15596 89
all 15597
imp 15598 89
* 15311 5
+ 15600 1
= 15601 1390
imp 15602 89
imp 15599 15603
imp 15604 89
imp 15605 89
all 15606
imp 15607 89
imp 15595 15608
imp 15609 89
imp 15591 15610
imp 15611 89
imp 1351 15612
imp 15589 15613
imp 550 15614
imp 9517 15615
all 15616
all 15617
= 147 1648
imp 15619 89
imp 993 15620
imp 15621 89
imp 15622 89
all 15623
imp 15624 89
imp 417 15625
imp 15626 89
imp 1329 15627
imp 15628 89
= 1364 1648
imp 15630 89
imp 1362 15631
imp 15632 89
imp 15633 89
all 15634
imp 15635 89
imp 1357 15636
imp 15637 89
imp 1353 15638
imp 15639 89
imp 1351 15640
imp 15629 15641
imp 550 15642
imp 417 15643
all 15644
all 15645
all 15646
spec 1383 747 2870
spec 15647 252 15648
spec 15618 112 15649
spec 15575 127 15650
spec 15522 17 15651
imp 15403 302
spec 8732 576 8734
spec 15653 252 15654
mp 1444 15655 2870
mp 1451 15652 15656
imp 15310 302
spec 8732 569 8734
spec 15658 112 15659
mp 1505 15660 2870
mp 417 15657 15661
mp 1468 15662 2870
mp 1518 15663 2870
subst 15128 1289 5 15472 15664
mp 15046 15116 15665
mp 1566 15666 2870
intro 15667
intro 15668
intro 15669
intro 15670
intro 15671
intro 15672
gen 15673
gen 15674
gen 15675
gen 15676
gen 15677
gen 15678
gen 15679
gen 15680
gen 15681
mp 1581 15035 15682
intro 15683
imp 1158 302
all 15685
imp 1386 15686
all 15687
imp 1130 302
all 15689
ind 1386
imp 1920 1131
spec 1133 5 2870
spec 15692 1 15693
mp 1130 15694 2870
subst 1748 1 51 15695 5617
subst 302 51 1 15696 11386
intro 15697
gen 15698
mp 15690 15691 15699
imp 11844 1178
all 15701
all 15702
imp 15703 11863
imp 15704 89
imp 15705 89
imp 232 15706
imp 15707 89
imp 15708 89
all 15709
imp 15710 89
imp 15711 89
all 15712
imp 15713 89
* 1 127
= 5 15715
imp 15716 89
imp 12317 15717
imp 15718 89
imp 15719 89
all 15720
imp 15721 89
imp 15714 15722
imp 850 1266
all 15724
all 15725
imp 15726 1147
imp 15727 89
imp 15728 89
imp 232 15729
imp 15730 89
imp 15731 89
all 15732
imp 15733 89
imp 15734 89
all 15735
imp 15736 89
= 5 10376
imp 15738 89
imp 8991 15739
imp 15740 89
imp 15741 89
all 15742
imp 15743 89
imp 15737 15744
all 15745
spec 1219 17 2870
spec 15746 5 15747
spec 15723 1 15748
mp 1158 15749 2870
mp 1210 2870 2870
intro 15751
intro 15752
mp 1212 2870 15753
intro 15754
dne 15755
subst 961 5 1209 15756 7151
spec 309 1 2870
spec 308 112 15758
imp 12317 302
spec 15760 1 2870
mp 1208 2870 2870
intro 15762
intro 15763
mp 1212 2870 15764
intro 15765
dne 15766
mp 1208 15761 15767
mp 302 15759 15768
mp 417 15769 2870
subst 302 1209 5 15757 15770
mp 298 2870 15771
intro 15772
gen 15773
mp 1215 15750 15774
intro 15775
dne 15776
intro 15777
gen 15778
intro 15779
gen 15780
mp 15688 15700 15781
intro 15782
gen 15783
mp 1389 15684 15784
intro 15785
mp 1337 2870 2870
intro 15787
intro 15788
mp 1339 2870 15789
intro 15790
dne 15791
mp 417 15792 2870
= 984 0
imp 15794 909
= 289 1358
imp 15796 89
all 15797
imp 15798 89
= 7 1456
imp 15800 89
all 15801
imp 15802 89
* 1358 17
+ 15804 1
= 15805 569
imp 15806 89
imp 15803 15807
imp 15808 89
imp 15809 89
all 15810
imp 15811 89
imp 15799 15812
imp 15813 89
imp 15795 15814
imp 15815 89
= 147 112
imp 15817 89
imp 993 15818
imp 15819 89
imp 15820 89
all 15821
imp 15822 89
imp 417 15823
imp 15824 89
imp 1329 15825
mp 15824 2870 2870
intro 15827
intro 15828
mp 15826 2870 15829
intro 15830
dne 15831
mp 417 15832 2870
= 1358 0
imp 15834 908
= 289 1456
imp 15836 89
all 15837
imp 15838 89
= 7 2670
imp 15840 89
all 15841
imp 15842 89
* 1456 112
+ 15844 1
= 15845 576
imp 15846 89
imp 15843 15847
imp 15848 89
imp 15849 89
all 15850
imp 15851 89
imp 15839 15852
imp 15853 89
imp 15835 15854
imp 15855 89
+ 15534 17
s 15857
+ 15858 1
= 15859 1456
imp 15860 89
all 15861
imp 15862 89
+ 10820 5
+ 15804 15864
= 15865 569
imp 15866 89
imp 15863 15867
imp 15868 89
= 1456 0
imp 15870 1328
= 289 2670
imp 15872 89
all 15873
imp 15874 89
= 7 14182
imp 15876 89
all 15877
imp 15878 89
* 2670 127
+ 15880 1
= 15881 747
imp 15882 89
imp 15879 15883
imp 15884 89
imp 15885 89
all 15886
imp 15887 89
imp 15875 15888
imp 15889 89
imp 15871 15890
imp 15891 89
imp 15849 15892
* 2670 5
+ 15894 1
= 15895 747
imp 15896 89
imp 15879 15897
imp 15898 89
= 2670 0
imp 15900 909
= 289 14182
imp 15902 89
all 15903
imp 15904 89
= 7 12999
imp 15906 89
all 15907
imp 15908 89
* 14182 17
+ 15910 1
= 15911 780
imp 15912 89
imp 15909 15913
imp 15914 89
imp 15915 89
all 15916
imp 15917 89
imp 15905 15918
imp 15919 89
imp 15901 15920
imp 15921 89
imp 15899 15922
all 15923
imp 1559 6083
all 15925
all 15926
spec 930 569 2870
spec 15927 1358 15928
spec 15924 17 15929
spec 15893 15864 15930
* 569 6
+ 15932 1
= 15933 1456
imp 15934 89
all 15935
imp 15936 89
= 15859 15932
imp 15938 89
all 15939
imp 15940 89
* 576 17
+ 15942 112
s 15943
+ 15944 1
* 576 168
= 15945 15946
imp 15947 89
all 15948
imp 15949 89
+ 15946 1
= 15951 5
imp 15952 89
all 15953
imp 15954 89
= 15945 5
imp 15956 89
all 15957
imp 15958 89
imp 15955 15959
imp 15950 15960
+ 11014 127
s 15962
+ 15963 1
= 15964 17
imp 15965 89
all 15966
imp 15967 89
= 15964 5
imp 15969 89
all 15970
imp 15971 89
imp 108 15972
imp 15968 15973
all 15974
* 252 193
s 15864
spec 125 15977 2870
spec 15975 15976 15978
spec 15961 1358 15979
+ 15534 168
+ 15981 1
= 15982 15932
imp 15983 89
all 15984
imp 15985 89
= 15859 15981
imp 15987 89
all 15988
imp 15989 89
+ 15942 356
= 15945 15991
imp 15992 89
all 15993
imp 15994 89
+ 15991 1
= 15996 5
imp 15997 89
all 15998
imp 15999 89
imp 16000 15959
imp 15995 16001
+ 10820 6
spec 15975 16003 15978
spec 16002 15976 16004
= 15977 16003
= 15858 1
imp 16007 15959
spec 110 15977 2870
spec 16008 16003 16009
+ 10376 5
+ 51 16011
= 1 15981
= 15981 1
+ 10376 2941
+ 1088 289
+ 51 10359
= 16016 16017
+ 10364 8
+ 5 10369
= 16019 16020
all 16021
spec 34 10376 2870
spec 16022 51 16023
spec 16018 5 16024
+ 10376 6
+ 1088 168
= 16027 10359
refl 16026
law 16029
subst 16028 6 2941 10065 16030
+ 1 168
= 15981 16032
* 569 1
* 1 569
= 16034 16035
spec 66 252 2870
spec 16036 1 16037
refl 16003
law 16039
subst 16033 10820 10376 16038 16040
subst 16014 16026 16015 16031 16041
subst 16014 16015 16012 16025 16042
subst 16013 16003 16012 16043 16040
+ 16011 51
+ 1088 17
+ 16046 51
= 16047 1
+ 10376 2899
+ 1088 10046
= 16050 10359
refl 16049
law 16052
subst 16051 2899 2941 10045 16053
+ 16046 1
+ 1088 25
= 16055 16056
+ 10364 5
+ 16058 1
= 16059 16019
all 16060
spec 23 10376 2870
spec 16061 5 16062
spec 16057 51 16063
subst 16048 16049 16015 16054 16064
subst 16048 16015 16012 16025 16065
s 16011
= 1 16047
+ 16011 0
s 16069
+ 16046 0
s 16071
= 16072 193
add0 16011
law 16074
refl 16070
law 16076
subst 16073 16069 16011 16075 16077
addS 16011 0
law 16079
subst 16048 16070 16067 16078 16080
refl 16045
law 16082
subst 16068 16045 16067 16081 16083
= 15858 193
= 15857 42
refl 15864
law 16087
subst 16086 10820 10376 16038 16088
refl 15977
law 16090
subst 16085 15864 16011 16089 16091
subst 16007 16067 16045 16084 16092
subst 16007 16045 16012 16066 16093
subst 16007 16012 16003 16044 16094
mp 16006 16010 16095
mp 15990 16005 16096
+ 15534 569
+ 16098 1
= 16099 15932
imp 16100 89
all 16101
imp 16102 89
= 15982 16098
imp 16104 89
all 16105
imp 16106 89
+ 15942 576
= 15996 16108
imp 16109 89
all 16110
imp 16111 89
+ 16108 1
= 16113 5
imp 16114 89
all 16115
imp 16116 89
imp 16117 16000
imp 16112 16118
+ 11014 618
+ 16120 1
= 16121 17
imp 16122 89
all 16123
imp 16124 89
= 16121 5
imp 16126 89
all 16127
imp 16128 89
imp 108 16129
imp 16125 16130
all 16131
+ 10820 252
spec 125 16003 2870
spec 16132 16133 16134
spec 16119 15976 16135
= 15535 15534
imp 16137 89
all 16138
imp 16139 89
+ 15942 1
= 16141 15942
imp 16142 89
all 16143
imp 16144 89
+ 15942 5
= 15996 16146
imp 16147 89
all 16148
imp 16149 89
imp 5892 16150
imp 16145 16151
+ 11014 1
= 16153 11014
imp 16154 89
all 16155
imp 16156 89
+ 11014 17
+ 16158 1
+ 11014 5
= 16159 16160
imp 16161 89
all 16162
imp 16163 89
imp 108 16164
imp 16157 16165
all 16166
* 780 127
+ 16168 1
= 16169 112
imp 16170 89
all 16171
imp 16172 89
+ 16168 17
+ 16174 1
= 16175 135
imp 16176 89
all 16177
imp 16178 89
imp 108 16179
imp 16173 16180
all 16181
all 16182
spec 144 10820 2870
spec 16183 10820 16184
spec 16167 6 16185
spec 16152 252 16186
spec 92 10820 2870
mp 16140 16187 16188
mp 740 16189 2870
mp 16107 16136 16190
= 16133 15976
= 16098 1
imp 16193 16117
spec 110 16133 2870
spec 16194 15976 16195
+ 10376 252
= 1 15932
= 15932 1
* 252 289
* 569 2941
= 16201 1
+ 252 10376
+ 1 569
= 8821 16204
spec 15 252 2870
spec 16205 10376 16206
+ 8790 10820
* 569 51
+ 16209 15534
= 16210 1
+ 252 10820
+ 569 15534
= 16213 8821
refl 16212
law 16215
subst 16214 10820 10376 16038 16216
+ 1 15534
= 16210 16218
spec 53 252 2870
refl 16208
law 16221
subst 16219 8790 252 16220 16222
subst 16211 16212 16203 16217 16223
* 569 289
+ 16209 16034
= 16225 16226
* 576 8
* 576 1
+ 3030 16229
= 16228 16230
all 16231
spec 74 252 2870
spec 16232 51 16233
spec 16227 1 16234
subst 16202 16208 16203 16224 16235
subst 16202 16203 16197 16207 16236
= 15932 16034
refl 15976
law 16239
subst 16238 193 289 12472 16240
subst 16199 16200 16197 16237 16241
subst 16198 15976 16197 16242 16240
= 16098 16204
refl 16133
law 16245
subst 16244 10820 10376 16038 16246
subst 16193 16197 15976 16243 16247
mp 16192 16196 16248
mp 16103 16191 16249
mp 15986 16097 16250
mp 15941 15980 16251
= 8821 569
imp 16253 89
all 16254
imp 16255 89
= 9001 576
imp 16257 89
all 16258
imp 16259 89
= 15951 3030
imp 16261 89
all 16262
imp 16263 89
imp 186 16264
imp 16260 16265
= 9086 747
imp 16267 89
all 16268
imp 16269 89
= 7535 3072
imp 16271 89
all 16272
imp 16273 89
imp 108 16274
imp 16270 16275
all 16276
= 9169 112
imp 16278 89
all 16279
imp 16280 89
= 15578 148
imp 16282 89
all 16283
imp 16284 89
imp 108 16285
imp 16281 16286
all 16287
all 16288
spec 157 252 2870
spec 16289 252 16290
spec 16277 193 16291
spec 16266 127 16292
spec 92 252 2870
mp 16256 16293 16294
mp 993 16295 2870
mp 15937 16252 16296
mp 15863 2870 16297
+ 15844 15857
= 16299 1
* 252 147
+ 16301 5
+ 1289 5
* 569 16303
+ 16304 17
= 16305 1
+ 16034 17
= 16305 16307
refl 16302
law 16309
subst 16308 147 112 2870 16310
subst 16306 16303 569 2870 16311
* 127 252
* 17 16313
+ 5 16314
+ 10376 16315
= 1 16305
+ 10376 16314
+ 16318 5
* 252 569
* 112 16320
+ 1088 16321
+ 16322 17
= 16323 1
+ 16314 5
+ 10376 16325
+ 16321 17
+ 1088 16327
= 16328 10359
+ 16321 1
+ 1 16321
= 16330 16331
spec 15 16314 2870
spec 16332 5 16333
refl 16326
law 16335
subst 16329 16325 16315 16334 16336
+ 16322 1
+ 1088 16330
= 16338 16339
spec 16061 16314 16062
spec 16340 5 16341
subst 16324 16326 16316 16337 16342
= 16305 42
= 16304 1
* 17 127
+ 1 16346
* 252 16347
+ 5 854
* 569 16349
= 16350 1
* 252 16346
+ 10820 16352
* 569 854
+ 15534 16354
= 16355 1
+ 10376 16352
+ 1088 16354
= 16358 10359
= 16354 1
* 17 1358
* 112 1456
= 16362 311
spec 16036 127 16037
refl 16361
law 16365
subst 16363 1358 16313 16364 16366
* 11941 127
* 11970 1
* 112 16034
= 16369 16370
* 994 1
* 127 59
= 16372 16373
all 16374
spec 86 17 2870
spec 16375 252 16376
spec 16371 127 16377
* 8091 127
* 10836 252
= 16380 10376
spec 16036 17 16037
refl 16379
law 16383
subst 16381 8091 11941 16382 16384
= 1 16380
* 10836 1
* 569 311
= 16387 16388
* 3030 1
* 576 59
= 16390 16391
all 16392
spec 86 252 2870
spec 16393 17 16394
spec 16389 127 16395
subst 16386 16379 16352 16396 16384
subst 16360 16379 16368 16385 16397
subst 16360 16368 16361 16378 16398
subst 16360 16361 16314 16367 16399
refl 16357
law 16401
subst 16359 16352 16314 16400 16402
+ 1 16354
= 16355 16404
refl 16353
law 16406
subst 16405 10820 10376 16038 16407
subst 16356 16357 16318 16403 16408
* 569 8
+ 15534 16034
= 16410 16411
spec 16232 1 16233
spec 16412 16346 16413
subst 16351 16353 16318 16409 16414
= 16304 16034
= 16303 1
+ 16346 1
+ 854 1
+ 1 854
= 16419 16420
spec 15 16346 2870
spec 16421 1 16422
= 16303 13
= 10820 10376
spec 66 127 2870
spec 16425 17 16426
refl 147
law 16428
subst 16424 146 16346 16427 16429
subst 16417 16418 16347 16423 16430
refl 16301
law 16432
subst 16416 147 16347 16431 16433
subst 16345 16348 16318 16415 16434
subst 16344 16301 16318 16435 16310
subst 16306 16319 16316 16343 16436
subst 16317 16302 16316 16437 16310
+ 16314 16011
+ 16321 16046
= 16440 1
+ 16321 10359
= 16442 16339
* 569 576
* 127 16444
+ 16445 8
+ 16445 1
+ 5 16447
= 16446 16448
all 16449
spec 34 16314 2870
spec 16450 10376 16451
spec 16443 5 16452
subst 16441 16326 16316 16337 16453
+ 16314 15864
+ 16321 15857
= 16456 16330
refl 16455
law 16458
subst 16457 15864 16011 16089 16459
+ 1 15857
= 16299 16461
= 15844 1
* 16313 17
* 16320 112
= 16465 1
* 127 11941
* 252 11970
= 16468 1
* 16346 252
* 854 1
* 112 10820
= 16471 16472
spec 16375 127 16376
spec 16473 252 16474
* 146 252
* 1289 569
= 16477 16035
refl 16476
law 16479
subst 16478 146 16346 16427 16480
= 1 16477
* 1289 1
* 252 311
= 16483 16484
* 15534 1
* 569 59
= 16486 16487
all 16488
spec 86 127 2870
spec 16489 17 16490
spec 16485 252 16491
subst 16482 16476 16467 16492 16480
subst 16469 16476 16470 16481 16493
subst 16469 16470 16314 16475 16494
* 127 8091
* 252 10836
= 16497 10820
refl 16496
law 16499
subst 16498 8091 11941 16382 16500
* 16320 1
* 252 16034
= 16502 16503
spec 16489 252 16490
spec 16504 17 16505
subst 16466 16496 16467 16501 16506
subst 16466 16467 16314 16495 16507
= 15844 1209
refl 15804
law 16510
subst 16509 1358 16313 16364 16511
subst 16463 16464 16314 16508 16512
refl 15865
law 16514
subst 16462 15804 16314 16513 16515
subst 16300 16455 16439 16460 16516
subst 16300 16439 16316 16454 16517
subst 16300 16316 16302 16438 16518
subst 16300 16302 569 16312 16519
mp 15866 16298 16520
intro 16521
mp 15869 15931 16522
intro 16523
mp 15817 2870 2870
intro 16525
intro 16526
mp 15819 2870 16527
intro 16528
dne 16529
mp 15817 16524 16530
intro 16531
mp 993 2870 2870
intro 16533
intro 16534
mp 15819 2870 16535
intro 16536
dne 16537
mp 993 16532 16538
intro 16539
mp 15820 16540 2870
mp 15856 2870 16541
intro 16542
gen 16543
mp 15822 15833 16544
intro 16545
dne 16546
intro 16547
mp 1330 2870 2870
intro 16549
intro 16550
mp 1332 2870 16551
intro 16552
dne 16553
mp 1330 16548 16554
intro 16555
mp 1332 2870 16535
intro 16557
dne 16558
mp 993 16556 16559
intro 16560
mp 1333 16561 2870
mp 15816 2870 16562
intro 16563
gen 16564
mp 1335 15793 16565
intro 16566
dne 16567
intro 16568
intro 16569
intro 16570
intro 16571
gen 16572
gen 16573
gen 16574
gen 16575
gen 16576
mp 1384 15786 16577
intro 16578
+ 747 846
= 169 16580
imp 16581 89
all 16582
imp 16583 89
imp 16584 1266
all 16585
all 16586
+ 569 618
s 16588
* 16589 5
s 16590
= 1291 16591
imp 16592 89
all 16593
imp 16594 89
* 1 16591
+ 16596 1289
= 17 16597
imp 16598 89
all 16599
imp 16600 89
imp 16601 89
imp 16595 16602
imp 16603 89
imp 16604 89
imp 16587 16605
imp 16606 89
imp 16607 89
imp 232 16608
imp 16609 89
imp 16610 89
all 16611
imp 16612 89
imp 16613 89
all 16614
imp 16615 89
imp 15737 16616
all 16617
imp 1322 16618
all 16619
+ 576 0
= 169 16621
imp 16622 89
all 16623
imp 16624 89
imp 16625 1178
all 16626
all 16627
s 984
+ 16629 1
s 7099
* 16631 5
s 16632
= 16630 16633
imp 16634 89
all 16635
imp 16636 89
* 1 16633
+ 16638 984
= 17 16639
imp 16640 89
all 16641
imp 16642 89
imp 16643 89
imp 16637 16644
imp 16645 89
imp 16646 89
imp 16628 16647
imp 16648 89
imp 16649 89
imp 232 16650
imp 16651 89
imp 16652 89
all 16653
imp 16654 89
imp 16655 89
all 16656
imp 16657 89
imp 11532 16658
all 16659
ind 1322
+ 747 0
= 169 16662
imp 16663 89
all 16664
imp 16665 89
imp 16666 1266
all 16667
all 16668
+ 569 0
s 16670
* 16671 5
s 16672
= 722 16673
imp 16674 89
all 16675
imp 16676 89
* 1 16673
+ 16678 112
= 17 16679
imp 16680 89
all 16681
imp 16682 89
imp 16683 89
imp 16677 16684
imp 16685 89
imp 16686 89
imp 16669 16687
imp 16688 89
imp 16689 89
imp 232 16690
imp 16691 89
imp 16692 89
all 16693
imp 16694 89
imp 16695 89
all 16696
imp 16697 89
= 1 69
= 70 17
imp 9278 1131
spec 1133 112 2870
spec 16701 1 16702
mp 11532 16703 2870
subst 1748 1 51 16704 5617
spec 53 5 2870
subst 16700 51 1 16705 16706
refl 59
law 16708
subst 16699 59 5 16707 16709
imp 568 1266
all 16711
all 16712
= 1589 9300
imp 16714 89
all 16715
imp 16716 89
+ 9305 252
= 17 16718
imp 16719 89
all 16720
imp 16721 89
imp 16722 89
imp 16717 16723
imp 16724 89
imp 16725 89
imp 16713 16726
imp 16727 89
imp 16728 89
imp 232 16729
imp 16730 89
imp 16731 89
all 16732
imp 16733 89
imp 16734 89
all 16735
imp 16736 89
= 1 6203
add0 17
law 16739
refl 10051
law 16741
subst 16738 10051 17 16740 16742
subst 16737 17 10051 16743 2870
subst 16698 5 59 16710 16744
intro 16745
gen 16746
mp 16660 16661 16747
imp 11844 2265
all 16749
all 16750
imp 16751 11863
imp 16752 89
imp 16753 89
imp 232 16754
imp 16755 89
imp 16756 89
all 16757
imp 16758 89
imp 16759 89
all 16760
imp 16761 89
= 5 16035
imp 16763 89
imp 10450 16764
imp 16765 89
imp 16766 89
all 16767
imp 16768 89
imp 16762 16769
imp 850 8938
all 16771
all 16772
imp 16773 1147
imp 16774 89
imp 16775 89
imp 232 16776
imp 16777 89
imp 16778 89
all 16779
imp 16780 89
imp 16781 89
all 16782
imp 16783 89
* 1 576
= 5 16785
imp 16786 89
imp 10755 16787
imp 16788 89
imp 16789 89
all 16790
imp 16791 89
imp 16784 16792
all 16793
spec 1219 127 2870
spec 16794 5 16795
spec 16770 1 16796
mp 15737 16797 2870
+ 780 7280
= 169 16799
imp 16800 89
all 16801
imp 16802 89
imp 16803 2265
all 16804
all 16805
s 15495
+ 16807 1
+ 576 620
s 16809
* 16810 5
s 16811
= 16808 16812
imp 16813 89
all 16814
imp 16815 89
* 1 16812
+ 16817 15495
= 17 16818
imp 16819 89
all 16820
imp 16821 89
imp 16822 89
imp 16816 16823
imp 16824 89
imp 16825 89
imp 16806 16826
imp 16827 89
imp 16828 89
imp 232 16829
imp 16830 89
imp 16831 89
all 16832
imp 16833 89
imp 16834 89
all 16835
imp 16836 89
+ 1416 1414
= 169 16838
imp 16839 89
all 16840
imp 16841 89
imp 16842 8938
all 16843
all 16844
s 16580
* 16846 5
s 16847
= 722 16848
imp 16849 89
all 16850
imp 16851 89
* 1 16848
+ 16853 112
= 17 16854
imp 16855 89
all 16856
imp 16857 89
imp 16858 89
imp 16852 16859
imp 16860 89
imp 16861 89
imp 16845 16862
imp 16863 89
imp 16864 89
imp 232 16865
imp 16866 89
imp 16867 89
all 16868
imp 16869 89
imp 16870 89
all 16871
imp 16872 89
* 311 252
* 994 569
= 16875 1
* 112 10376
* 127 1088
= 16878 7942
subst 961 5 10376 2870 7151
refl 16877
law 16881
subst 16879 10376 5 16880 16882
* 1 854
= 1 16878
= 16878 1
* 1209 252
* 1969 1
* 5 7942
= 16888 16889
spec 86 1 2870
spec 85 112 16891
spec 16890 252 16892
= 16875 16035
= 7942 15715
spec 66 112 2870
spec 16895 1 16896
refl 16874
law 16898
subst 16894 311 1209 16897 16899
= 1 16875
* 8701 1
* 252 59
= 16902 16903
all 16904
spec 86 112 2870
spec 16905 1 16906
spec 16374 252 16907
subst 16901 16874 16877 16908 16899
subst 16886 16874 16887 16900 16909
subst 16886 16887 16884 16893 16910
subst 16885 16877 16884 16911 16882
subst 16876 16887 16884 16893 16900
subst 16876 16884 16877 16912 16913
subst 16876 16877 148 16883 16914
imp 568 8938
all 16916
all 16917
* 2698 780
s 16919
+ 16920 1
= 16921 9300
imp 16922 89
all 16923
imp 16924 89
+ 9305 16919
= 17 16926
imp 16927 89
all 16928
imp 16929 89
imp 16930 89
imp 16925 16931
imp 16932 89
imp 16933 89
imp 16918 16934
imp 16935 89
imp 16936 89
imp 232 16937
imp 16938 89
imp 16939 89
all 16940
imp 16941 89
imp 16942 89
all 16943
imp 16944 89
+ 127 168
= 10118 1
+ 17 127
+ 51 16948
+ 252 356
= 1 16950
= 16950 1
+ 127 10017
+ 252 6192
= 16954 1
+ 51 133
+ 51 10117
= 16957 289
+ 1 252
= 2244 16959
spec 15 127 2870
spec 16960 17 16961
refl 16956
law 16963
subst 16958 133 16948 16962 16964
+ 252 289
+ 51 2244
= 16966 16967
+ 569 8
+ 5 8821
= 16969 16970
all 16971
spec 34 127 2870
spec 16972 51 16973
spec 16968 17 16974
subst 16955 16956 16949 16965 16975
= 16950 2244
= 356 1
spec 10022 51 10023
= 1 6195
= 6195 1
= 6204 193
refl 10052
law 16983
subst 16982 10051 17 16740 16984
addS 17 0
law 16986
subst 16981 10052 168 16985 16987
refl 10046
law 16989
subst 16980 10046 168 16988 16990
subst 16978 10046 10017 16979 16991
refl 16946
law 16993
subst 16977 168 10017 16992 16994
subst 16952 16953 16949 16976 16995
subst 16951 16946 16949 16996 16994
+ 16948 51
+ 112 252
+ 16999 51
= 17000 1
+ 51 127
+ 17 17002
+ 112 289
+ 51 113
= 17004 17005
+ 127 8
+ 5 128
= 17007 17008
all 17009
spec 34 17 2870
spec 17010 51 17011
spec 17006 127 17012
+ 17 6200
+ 252 51
+ 112 17015
= 17016 113
spec 16960 51 16961
refl 17014
law 17019
subst 17017 6200 17002 17018 17020
+ 16999 1
+ 112 2244
= 17022 17023
+ 9983 1
= 17025 17007
all 17026
spec 23 17 2870
spec 17027 127 17028
spec 17024 51 17029
subst 17001 17014 17003 17021 17030
subst 17001 17003 16949 17013 17031
s 16948
= 1 17000
+ 16948 0
s 17035
+ 16999 0
s 17037
= 17038 193
add0 16948
law 17040
refl 17036
law 17042
subst 17039 17035 16948 17041 17043
addS 16948 0
law 17045
subst 17001 17036 17033 17044 17046
refl 16998
law 17048
subst 17034 16998 17033 17047 17049
= 10118 193
refl 2351
law 17052
subst 17051 133 16948 16962 17053
subst 16947 17033 16998 17050 17054
subst 16947 16998 16949 17032 17055
subst 16947 16949 16946 16997 17056
+ 780 576
= 169 17058
imp 17059 89
all 17060
imp 17061 89
imp 17062 2265
all 17063
all 17064
+ 576 252
s 17066
* 17067 5
s 17068
= 10838 17069
imp 17070 89
all 17071
imp 17072 89
* 1 17069
+ 17074 10836
= 17 17075
imp 17076 89
all 17077
imp 17078 89
imp 17079 89
imp 17073 17080
imp 17081 89
imp 17082 89
imp 17065 17083
imp 17084 89
imp 17085 89
imp 232 17086
imp 17087 89
imp 17088 89
all 17089
imp 17090 89
imp 17091 89
all 17092
imp 17093 89
+ 1416 747
= 169 17095
imp 17096 89
all 17097
imp 17098 89
imp 17099 8938
all 17100
all 17101
s 1281
* 17103 5
s 17104
= 722 17105
imp 17106 89
all 17107
imp 17108 89
* 1 17105
+ 17110 112
= 17 17111
imp 17112 89
all 17113
imp 17114 89
imp 17115 89
imp 17109 17116
imp 17117 89
imp 17118 89
imp 17102 17119
imp 17120 89
imp 17121 89
imp 232 17122
imp 17123 89
imp 17124 89
all 17125
imp 17126 89
imp 17127 89
all 17128
imp 17129 89
s 17095
= 169 17131
imp 17132 89
all 17133
imp 17134 89
imp 17135 8938
all 17136
all 17137
s 17103
* 17139 5
s 17140
= 10554 17141
imp 17142 89
all 17143
imp 17144 89
* 1 17141
+ 17146 10552
= 17 17147
imp 17148 89
all 17149
imp 17150 89
imp 17151 89
imp 17145 17152
imp 17153 89
imp 17154 89
imp 17138 17155
imp 17156 89
imp 17157 89
imp 232 17158
imp 17159 89
imp 17160 89
all 17161
imp 17162 89
imp 17163 89
all 17164
imp 17165 89
imp 17130 17166
spec 10611 133 10612
spec 17167 311 17168
= 10975 17105
imp 17170 89
all 17171
imp 17172 89
+ 17110 2540
= 17 17174
imp 17175 89
all 17176
imp 17177 89
imp 17178 89
imp 17173 17179
imp 17180 89
imp 17181 89
imp 17102 17182
imp 17183 89
imp 17184 89
imp 232 17185
imp 17186 89
imp 17187 89
all 17188
imp 17189 89
imp 17190 89
all 17191
imp 17192 89
imp 10450 17193
spec 17194 1 2870
mp 8991 17195 2870
mp 17094 17169 17196
subst 16945 2351 16946 17057 17197
subst 16873 16874 148 16915 17198
intro 17199
mp 15738 2870 2870
intro 17201
intro 17202
mp 15740 2870 17203
intro 17204
dne 17205
mp 15738 17200 17206
intro 17207
mp 8991 2870 2870
intro 17209
intro 17210
mp 15740 2870 17211
intro 17212
dne 17213
mp 8991 17208 17214
intro 17215
mp 15741 17216 2870
mp 16837 2870 17217
intro 17218
gen 17219
mp 15743 16798 17220
intro 17221
dne 17222
intro 17223
gen 17224
intro 17225
gen 17226
mp 16620 16748 17227
intro 17228
gen 17229
gen 17230
gen 17231
mp 1327 16579 17232
intro 17233
= 619 11849
imp 17235 89
all 17236
imp 17237 89
+ 11854 127
= 17 17239
imp 17240 89
all 17241
imp 17242 89
imp 17243 89
imp 17238 17244
imp 17245 89
imp 17246 89
imp 15703 17247
imp 17248 89
imp 17249 89
imp 232 17250
imp 17251 89
imp 17252 89
all 17253
imp 17254 89
imp 17255 89
all 17256
imp 17257 89
imp 15714 104
imp 17258 17259
all 17260
all 17261
imp 1248 17262
all 17263
= 619 219
imp 17265 89
all 17266
imp 17267 89
+ 224 127
= 17 17269
imp 17270 89
all 17271
imp 17272 89
imp 17273 89
imp 17268 17274
imp 17275 89
imp 17276 89
imp 1909 17277
imp 17278 89
imp 17279 89
imp 232 17280
imp 17281 89
imp 17282 89
all 17283
imp 17284 89
imp 17285 89
all 17286
imp 17287 89
imp 1920 104
imp 17288 17289
all 17290
all 17291
ind 1248
imp 11532 1131
spec 1133 17 2870
spec 17294 1 17295
mp 1920 17296 2870
subst 1748 1 51 17297 5617
spec 17294 5 17295
mp 17288 17299 2870
subst 1001 51 1 17298 17300
intro 17301
intro 17302
gen 17303
gen 17304
mp 17292 17293 17305
= 17 15715
imp 17307 89
imp 12317 17308
imp 17309 89
imp 17310 89
all 17311
imp 8362 1266
all 17313
all 17314
imp 17315 11903
imp 17316 89
imp 17317 89
imp 232 17318
imp 17319 89
imp 17320 89
all 17321
imp 17322 89
imp 17323 89
all 17324
imp 17325 89
imp 10661 7296
imp 17327 89
imp 17328 89
imp 232 17329
imp 17330 89
imp 17331 89
all 17332
imp 17333 89
imp 17334 89
all 17335
imp 17336 89
imp 17337 15739
imp 17338 89
imp 17339 89
all 17340
imp 17341 89
imp 17326 17342
imp 12072 1147
imp 17344 89
imp 17345 89
imp 232 17346
imp 17347 89
imp 17348 89
all 17349
imp 17350 89
imp 17351 89
all 17352
imp 17353 89
imp 12013 16764
imp 17355 89
imp 17356 89
all 17357
imp 17358 89
imp 17354 17359
all 17360
spec 1219 112 2870
spec 17361 17 17362
spec 17343 5 17363
mp 17258 17364 2870
= 17 10376
imp 17366 89
imp 17337 17367
imp 17368 89
imp 17369 89
all 17370
= 619 8371
imp 17372 89
all 17373
imp 17374 89
+ 8376 127
= 17 17376
imp 17377 89
all 17378
imp 17379 89
imp 17380 89
imp 17375 17381
imp 17382 89
imp 17383 89
imp 17315 17384
imp 17385 89
imp 17386 89
imp 232 17387
imp 17388 89
imp 17389 89
all 17390
imp 17391 89
imp 17392 89
all 17393
imp 17394 89
imp 8446 2265
all 17396
all 17397
imp 17398 8466
imp 17399 89
imp 17400 89
imp 232 17401
imp 17402 89
imp 17403 89
all 17404
imp 17405 89
imp 17406 89
all 17407
imp 17408 89
imp 10695 8414
imp 17410 89
imp 17411 89
imp 232 17412
imp 17413 89
imp 17414 89
all 17415
imp 17416 89
imp 17417 89
all 17418
imp 17419 89
imp 17420 16764
imp 17421 89
imp 17422 89
all 17423
imp 17424 89
imp 17409 17425
spec 16794 112 16795
spec 17426 5 17427
mp 17395 17428 2870
* 17 569
= 17430 1
mp 17366 2870 2870
intro 17432
intro 17433
mp 17368 2870 17434
intro 17435
dne 17436
refl 17
law 17438
subst 942 17 10376 17437 17439
= 17430 16035
imp 10661 9497
imp 17442 89
imp 17443 89
imp 232 17444
imp 17445 89
imp 17446 89
all 17447
imp 17448 89
imp 17449 89
all 17450
imp 17451 89
= 1589 8064
imp 17453 89
all 17454
imp 17455 89
+ 8069 252
= 17 17457
imp 17458 89
all 17459
imp 17460 89
imp 17461 89
imp 17456 17462
imp 17463 89
imp 17464 89
imp 10695 17465
imp 17466 89
imp 17467 89
imp 232 17468
imp 17469 89
imp 17470 89
all 17471
imp 17472 89
imp 17473 89
all 17474
imp 17475 89
imp 17420 1001
imp 17476 17477
imp 11082 104
imp 10741 17479
all 17480
spec 17481 5 2870
spec 17478 1 17482
= 112 253
imp 17484 89
imp 17452 17485
mp 17452 2870 2870
intro 17487
intro 17488
mp 17486 2870 17489
intro 17490
dne 17491
mp 17452 17483 17492
mp 17337 2870 2870
intro 17494
intro 17495
mp 17368 2870 17496
intro 17497
dne 17498
mp 17337 17493 17499
refl 253
law 17501
subst 17441 5 1 17500 17502
subst 17431 10376 17 17440 17503
mp 17484 2870 2870
intro 17505
intro 17506
mp 17486 2870 17507
intro 17508
dne 17509
subst 5715 253 17 17504 17510
mp 5939 2870 17511
intro 17512
gen 17513
mp 17371 17429 17514
intro 17515
dne 17516
mp 37 2870 17517
intro 17518
gen 17519
mp 17312 17365 17520
intro 17521
dne 17522
intro 17523
intro 17524
gen 17525
gen 17526
intro 17527
gen 17528
mp 17264 17306 17529
gen 17530
mp 1250 17234 17531
intro 17532
imp 17312 89
= 112 10376
imp 17535 89
imp 17337 17536
imp 17537 89
imp 17538 89
all 17539
imp 17540 89
* 620 17
s 17542
= 7 17543
imp 17544 89
all 17545
imp 17546 89
* 1 17543
+ 17548 5
= 112 17549
imp 17550 89
all 17551
imp 17552 89
imp 17553 89
imp 17547 17554
imp 17555 89
imp 17556 89
all 17557
= 252 244
imp 17559 89
all 17560
imp 17561 89
imp 17562 89
imp 242 17563
imp 17564 89
imp 17565 89
all 17566
imp 17567 89
all 17568
spec 393 5 2870
spec 17569 1 17570
spec 391 112 17571
= 127 16035
imp 17573 89
imp 17420 17574
imp 17575 89
imp 17576 89
all 17577
imp 17578 89
spec 17577 1 2870
= 127 225
imp 17581 89
all 17582
imp 17583 89
imp 17584 89
imp 223 17585
imp 17586 89
= 569 244
imp 17588 89
all 17589
imp 17590 89
imp 17591 89
imp 242 17592
imp 17593 89
= 569 1258
imp 17595 89
all 17596
imp 17597 89
imp 17598 89
imp 1257 17599
imp 17600 89
imp 17594 17601
imp 1585 17602
all 17603
all 17604
= 169 1591
imp 17606 89
all 17607
imp 17608 89
+ 1596 17
= 127 17610
imp 17611 89
all 17612
imp 17613 89
imp 17614 89
imp 17609 17615
imp 17616 89
imp 17617 89
imp 17605 17618
imp 17619 89
imp 17620 89
imp 17587 17621
imp 17622 89
imp 17623 89
all 17624
imp 17625 89
spec 17335 17 2870
= 217 6270
imp 17628 89
all 17629
imp 17630 89
* 1 6270
+ 17632 51
= 112 17633
imp 17634 89
all 17635
imp 17636 89
imp 17637 89
imp 17631 17638
imp 17639 89
* 256 127
s 17641
= 1165 17642
imp 17643 89
all 17644
imp 17645 89
* 1 17642
+ 17647 1163
= 252 17648
imp 17649 89
all 17650
imp 17651 89
imp 17652 89
imp 17646 17653
imp 17654 89
imp 804 17655
imp 1162 17656
all 17657
all 17658
imp 17659 17557
imp 17660 89
imp 17661 89
imp 17640 17662
imp 17663 89
spec 17624 5 2870
mp 17640 2870 2870
= 722 1414
imp 17667 89
all 17668
imp 17669 89
= 7 441
imp 17671 89
all 17672
imp 17673 89
* 1 441
+ 17675 5
= 569 17676
imp 17677 89
all 17678
imp 17679 89
imp 17680 89
imp 17674 17681
imp 17682 89
* 2096 252
s 17684
= 1253 17685
imp 17686 89
all 17687
imp 17688 89
* 1 17685
+ 17690 1251
= 569 17691
imp 17692 89
all 17693
imp 17694 89
imp 17695 89
imp 17689 17696
imp 17697 89
imp 17683 17698
imp 17670 17699
* 256 569
s 17701
= 2252 17702
imp 17703 89
all 17704
imp 17705 89
* 1 17702
+ 17707 2250
= 576 17708
imp 17709 89
all 17710
imp 17711 89
imp 17712 89
imp 17706 17713
imp 17714 89
imp 585 17715
imp 8446 17716
all 17717
spec 17718 5 2870
spec 17700 1 17719
= 9001 7280
imp 17721 89
all 17722
imp 17723 89
= 722 747
imp 17725 89
all 17726
imp 17727 89
= 9086 5
imp 17729 89
all 17730
imp 17731 89
imp 17732 5892
imp 17728 17733
= 619 17
imp 17735 89
all 17736
imp 17737 89
imp 108 2325
imp 17738 17739
all 17740
spec 125 6 2870
spec 17741 569 17742
spec 17734 846 17743
mp 1162 17744 2870
spec 102 569 2870
mp 17724 17745 17746
mp 11844 17720 17747
mp 804 17748 2870
intro 17749
intro 17750
gen 17751
gen 17752
mp 17659 2870 17753
mp 17556 17754 2870
intro 17755
mp 17661 17666 17756
intro 17757
mp 17664 17665 17758
intro 17759
mp 17626 17627 17760
intro 17761
mp 17337 2870 17762
* 11808 17
s 17764
= 1090 17765
imp 17766 89
all 17767
imp 17768 89
* 1 17765
+ 17770 1088
= 112 17771
imp 17772 89
all 17773
imp 17774 89
imp 17775 89
imp 17769 17776
imp 17777 89
= 619 17765
imp 17779 89
all 17780
imp 17781 89
+ 17770 127
= 112 17783
imp 17784 89
all 17785
imp 17786 89
imp 17787 89
imp 17782 17788
imp 17789 89
* 8369 112
s 17791
= 1589 17792
imp 17793 89
all 17794
imp 17795 89
* 1 17792
+ 17797 252
= 127 17798
imp 17799 89
all 17800
imp 17801 89
imp 17802 89
imp 17796 17803
imp 17804 89
= 7 17792
imp 17806 89
all 17807
imp 17808 89
+ 17797 5
= 127 17810
imp 17811 89
all 17812
imp 17813 89
imp 17814 89
imp 17809 17815
imp 17816 89
imp 17817 5715
imp 17805 17818
* 8450 127
s 17820
= 169 17821
imp 17822 89
all 17823
imp 17824 89
* 1 17821
+ 17826 17
= 252 17827
imp 17828 89
all 17829
imp 17830 89
imp 17831 89
imp 17825 17832
imp 17833 89
= 7 17821
imp 17835 89
all 17836
imp 17837 89
+ 17826 5
= 252 17839
imp 17840 89
all 17841
imp 17842 89
imp 17843 89
imp 17838 17844
imp 17845 89
imp 17846 104
imp 17834 17847
all 17848
= 169 441
imp 17850 89
all 17851
imp 17852 89
+ 17675 17
= 569 17854
imp 17855 89
all 17856
imp 17857 89
imp 17858 89
imp 17853 17859
imp 17860 89
imp 17683 104
imp 17861 17862
all 17863
all 17864
= 576 519
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
imp 517 17870
imp 17871 89
= 576 674
imp 17873 89
all 17874
imp 17875 89
imp 17876 89
imp 673 17877
imp 17878 89
imp 17879 104
imp 17872 17880
all 17881
all 17882
all 17883
spec 687 17 2870
spec 17884 5 17885
spec 17865 618 17886
spec 17849 112 17887
spec 17819 10376 17888
mp 17790 17889 2870
= 1477 846
imp 17891 89
all 17892
imp 17893 89
* 846 112
s 17895
= 7 17896
imp 17897 89
all 17898
imp 17899 89
* 1 17896
+ 17901 5
= 127 17902
imp 17903 89
all 17904
imp 17905 89
imp 17906 89
imp 17900 17907
imp 17908 89
= 817 17792
imp 17910 89
all 17911
imp 17912 89
+ 17797 815
= 127 17914
imp 17915 89
all 17916
imp 17917 89
imp 17918 89
imp 17913 17919
imp 17920 89
imp 17909 17921
imp 17894 17922
imp 11844 17656
all 17924
spec 17925 127 2870
spec 17923 1 17926
spec 92 618 2870
mp 8442 17927 17928
mp 17556 17929 2870
mp 17778 17890 17930
mp 17535 17763 17931
intro 17932
mp 17538 17580 17933
intro 17934
mp 17579 2870 17935
intro 17936
gen 17937
mp 17558 17572 17938
intro 17939
dne 17940
intro 17941
mp 1146 2870 2870
intro 17943
intro 17944
mp 1148 2870 17945
intro 17946
dne 17947
mp 1146 17942 17948
intro 17949
mp 853 2870 2870
intro 17951
intro 17952
mp 1148 2870 17953
intro 17954
dne 17955
mp 853 17950 17956
intro 17957
mp 1149 2870 2870
intro 17959
intro 17960
mp 1151 2870 17961
intro 17962
dne 17963
mp 1149 17958 17964
intro 17965
mp 232 2870 2870
intro 17967
intro 17968
mp 1151 2870 17969
intro 17970
dne 17971
mp 232 17966 17972
intro 17973
mp 1152 17974 2870
mp 17541 2870 17975
intro 17976
gen 17977
mp 1154 2870 17978
intro 17979
dne 17980
mp 17534 2870 17981
intro 17982
gen 17983
mp 1157 2870 17984
intro 17985
dne 17986
intro 17987
gen 17988
gen 17989
gen 17990
mp 1220 17533 17991
intro 17992
= 619 6270
imp 17994 89
all 17995
imp 17996 89
+ 17632 127
= 112 17998
imp 17999 89
all 18000
imp 18001 89
imp 18002 89
imp 17997 18003
imp 18004 89
= 7 6270
imp 18006 89
all 18007
imp 18008 89
+ 17632 5
= 112 18010
imp 18011 89
all 18012
imp 18013 89
imp 18014 89
imp 18009 18015
imp 18016 89
imp 18017 1766
imp 18005 18018
= 169 6184
imp 18020 89
all 18021
imp 18022 89
* 1 6184
+ 18024 17
= 127 18025
imp 18026 89
all 18027
imp 18028 89
imp 18029 89
imp 18023 18030
imp 18031 89
= 7 6184
imp 18033 89
all 18034
imp 18035 89
+ 18024 5
= 127 18037
imp 18038 89
all 18039
imp 18040 89
imp 18041 89
imp 18036 18042
imp 18043 89
imp 18044 104
imp 18032 18045
all 18046
= 569 519
imp 18048 89
all 18049
imp 18050 89
imp 18051 89
imp 517 18052
imp 18053 89
= 569 674
imp 18055 89
all 18056
imp 18057 89
imp 18058 89
imp 673 18059
imp 18060 89
imp 18061 104
imp 18054 18062
all 18063
all 18064
all 18065
spec 687 5 2870
spec 18066 1 18067
spec 685 0 18068
spec 18047 17 18069
spec 18019 51 18070
mp 1118 18071 2870
mp 232 18072 2870
intro 18073
mp 1118 2870 2870
intro 18075
intro 18076
mp 1120 2870 18077
intro 18078
dne 18079
mp 1118 18074 18080
intro 18081
mp 1106 2870 2870
intro 18083
intro 18084
mp 1120 2870 18085
intro 18086
dne 18087
mp 1106 18082 18088
intro 18089
mp 1121 2870 2870
intro 18091
intro 18092
mp 1123 2870 18093
intro 18094
dne 18095
mp 1121 18090 18096
intro 18097
mp 1123 2870 17969
intro 18099
dne 18100
mp 232 18098 18101
intro 18102
mp 1124 18103 2870
mp 2550 2870 18104
intro 18105
gen 18106
mp 1126 2870 18107
intro 18108
dne 18109
mp 2771 2870 18110
intro 18111
gen 18112
mp 1129 2870 18113
intro 18114
dne 18115
intro 18116
gen 18117
gen 18118
mp 1134 17993 18119
intro 18120
mp 923 2870 2870
intro 18122
intro 18123
mp 925 2870 18124
intro 18125
dne 18126
mp 550 18127 5678
mp 417 15792 5733
imp 5939 187
+ 984 5
= 18131 252
imp 18132 89
imp 568 18133
imp 18134 89
= 722 569
imp 18136 89
all 18137
imp 18138 89
+ 1358 17
= 18140 569
imp 18141 89
imp 18139 18142
imp 18143 89
= 9695 569
imp 18145 89
imp 7484 18146
imp 18147 89
imp 5973 1002
imp 18149 89
imp 18148 18150
imp 18144 18151
= 619 576
imp 18153 89
all 18154
imp 18155 89
+ 1456 112
= 18157 576
imp 18158 89
imp 18156 18159
imp 18160 89
= 15535 576
imp 18162 89
imp 1455 18163
imp 18164 89
= 252 5
imp 1766 89
imp 18166 18167
imp 18168 89
imp 18165 18169
imp 18161 18170
all 18171
+ 2670 17
= 18173 747
imp 18174 89
imp 17728 18175
imp 18176 89
= 3031 747
imp 18178 89
imp 2669 18179
imp 18180 89
imp 12867 1002
imp 18182 89
imp 18181 18183
imp 18177 18184
all 18185
all 18186
= 722 780
imp 18188 89
all 18189
imp 18190 89
= 16158 780
imp 18192 89
imp 18191 18193
imp 18194 89
= 3073 780
imp 18196 89
imp 3071 18197
imp 18198 89
imp 18199 1004
imp 18195 18200
all 18201
all 18202
all 18203
= 985 1416
imp 18205 89
imp 983 18206
imp 18207 89
= 995 1416
imp 18209 89
imp 993 18210
imp 18211 89
imp 18212 1004
imp 18208 18213
all 18214
all 18215
all 18216
all 18217
spec 1011 252 2870
spec 18218 127 18219
spec 18204 112 18220
spec 18187 5 18221
spec 18172 17 18222
spec 18152 1 18223
mp 18135 18224 2870
mp 1333 18225 2870
mp 5939 2870 2870
intro 18227
intro 18228
mp 18130 18226 18229
intro 18230
dne 18231
intro 18232
mp 1330 18233 16554
intro 18234
mp 993 18235 16559
intro 18236
mp 1333 18237 2870
mp 5939 2870 18238
intro 18239
gen 18240
mp 1335 18129 18241
intro 18242
dne 18243
intro 18244
mp 916 2870 2870
intro 18246
intro 18247
mp 918 2870 18248
intro 18249
dne 18250
mp 916 18245 18251
intro 18252
mp 914 2870 2870
intro 18254
intro 18255
mp 918 2870 18256
intro 18257
dne 18258
mp 914 18253 18259
intro 18260
mp 919 18261 2870
mp 37 2870 18262
intro 18263
gen 18264
mp 921 18128 18265
intro 18266
dne 18267
mp 104 2870 18268
intro 18269
mp 1069 2870 2870
intro 18271
intro 18272
mp 1080 2870 18273
intro 18274
dne 18275
mp 908 18276 2870
subst 1748 1 0 18277 5617
mp 910 2870 2870
intro 18279
intro 18280
mp 925 2870 18281
intro 18282
dne 18283
mp 908 18284 2870
subst 1001 0 1 18278 18285
mp 104 2870 18286
intro 18287
mp 3131 18270 18288
intro 18289
dne 18290
intro 18291
intro 18292
gen 18293
gen 18294
gen 18295
gen 18296
mp 1087 18121 18297
intro 18298
= 722 127
imp 18300 89
all 18301
imp 18302 89
imp 18303 1053
imp 18304 89
= 7943 252
imp 18306 89
all 18307
imp 18308 89
imp 18309 89
imp 7941 18310
imp 18311 89
imp 983 18307
imp 18313 89
imp 5939 89
imp 104 18315
= 619 252
imp 18317 89
all 18318
imp 18319 89
+ 994 112
= 18321 252
imp 18322 89
imp 18320 18323
imp 18324 89
= 1589 569
imp 18326 89
all 18327
imp 18328 89
+ 8091 127
= 18330 569
imp 18331 89
imp 18329 18332
imp 18333 89
imp 5715 89
imp 37 18335
imp 18336 89
imp 15487 18337
imp 18334 18338
= 1477 576
imp 18340 89
all 18341
imp 18342 89
+ 10836 252
= 18344 576
imp 18345 89
imp 18343 18346
imp 18347 89
imp 8888 89
imp 1000 18349
imp 18350 89
imp 18165 18351
imp 18348 18352
all 18353
+ 2698 17
= 18355 747
imp 18356 89
imp 17728 18357
imp 18358 89
imp 3061 1002
imp 18360 89
imp 18181 18361
imp 18359 18362
all 18363
all 18364
spec 18204 5 18220
spec 18365 112 18366
spec 18354 1 18367
spec 18339 17 18368
mp 18325 18369 2870
mp 18314 18370 2870
mp 18316 18371 18229
intro 18372
dne 18373
intro 18374
mp 983 2870 2870
mp 18306 18376 2870
intro 18377
mp 18314 18375 18378
mp 5939 2870 18379
intro 18380
gen 18381
mp 18308 2870 18382
intro 18383
dne 18384
intro 18385
mp 18309 2870 2870
intro 18387
intro 18388
mp 18311 2870 18389
intro 18390
dne 18391
mp 18309 18386 18392
intro 18393
mp 7941 2870 2870
intro 18395
intro 18396
mp 18311 2870 18397
intro 18398
dne 18399
mp 7941 18394 18400
intro 18401
imp 1328 2729
imp 417 18312
imp 18404 89
imp 18403 18405
mp 18404 2870 2870
intro 18407
intro 18408
mp 18406 2870 18409
intro 18410
dne 18411
mp 417 18412 5733
mp 18312 18402 18413
intro 18414
mp 18303 2870 2870
mp 1052 18416 2870
intro 18417
mp 18305 18415 18418
mp 37 2870 18419
intro 18420
gen 18421
mp 1054 2870 18422
intro 18423
dne 18424
intro 18425
mp 1055 2870 2870
intro 18427
intro 18428
mp 1057 2870 18429
intro 18430
dne 18431
mp 1055 18426 18432
intro 18433
mp 797 2870 2870
intro 18435
intro 18436
mp 1057 2870 18437
intro 18438
dne 18439
mp 797 18434 18440
intro 18441
mp 1059 2870 2870
intro 18443
intro 18444
mp 1061 2870 18445
intro 18446
dne 18447
mp 550 18448 5678
mp 1058 18442 18449
mp 104 2870 18450
intro 18451
mp 943 2870 2870
intro 18453
intro 18454
mp 954 2870 18455
intro 18456
dne 18457
mp 908 18458 2870
subst 1748 1 112 18459 5617
mp 1050 2870 2870
intro 18461
intro 18462
mp 1061 2870 18463
intro 18464
dne 18465
mp 908 18466 2870
subst 1001 112 1 18460 18467
mp 104 2870 18468
intro 18469
mp 3131 18452 18470
intro 18471
dne 18472
intro 18473
intro 18474
gen 18475
gen 18476
gen 18477
gen 18478
mp 1068 18299 18479
intro 18480
imp 955 89
all 18482
imp 909 5940
= 963 252
imp 18485 89
all 18486
imp 18487 89
imp 18488 89
imp 436 18489
imp 18490 89
imp 298 18491
imp 18492 89
imp 18484 18493
imp 18494 89
imp 18495 89
all 18496
imp 18497 89
spec 978 17 2870
spec 18498 5 18499
spec 917 1 2870
imp 1328 5940
= 7955 252
imp 18503 89
all 18504
imp 18505 89
imp 18506 89
imp 914 18507
imp 18508 89
imp 417 18509
imp 18510 89
imp 18502 18511
imp 18512 89
imp 18513 916
imp 1518 18514
= 8092 569
imp 18516 89
imp 7484 18517
imp 18518 89
imp 18519 89
all 18520
imp 18521 89
imp 2230 18522
imp 18523 89
imp 8090 18524
imp 18525 89
imp 1446 5955
= 15864 569
imp 18528 89
all 18529
imp 18530 89
imp 18531 89
imp 993 18532
imp 18533 89
imp 2230 18534
imp 18535 89
imp 18527 18536
imp 18537 89
imp 18538 996
imp 18526 18539
all 18540
= 915 576
imp 18542 89
imp 914 18543
imp 18544 89
imp 18545 89
all 18546
imp 18547 89
imp 550 18548
imp 18549 89
imp 910 18550
imp 18551 89
imp 908 2601
= 944 576
imp 18554 89
all 18555
imp 18556 89
imp 18557 89
imp 480 18558
imp 18559 89
imp 550 18560
imp 18561 89
imp 18553 18562
imp 18563 89
imp 18564 9755
imp 18552 18565
all 18566
all 18567
spec 1024 112 2870
spec 18568 17 18569
spec 18541 5 18570
spec 18515 1 18571
mp 926 18572 2870
mp 955 18573 2870
mp 895 18501 18574
intro 18575
mp 9676 2870 18576
intro 18577
gen 18578
mp 18483 18500 18579
intro 18580
dne 18581
intro 18582
gen 18583
gen 18584
gen 18585
mp 1048 18481 18586
intro 18587
* 618 17
+ 18589 1
= 18590 148
imp 18591 89
all 18592
imp 18593 89
= 1031 18589
imp 18595 89
all 18596
imp 18597 89
* 620 112
= 1291 18599
imp 18600 89
all 18601
imp 18602 89
+ 18599 1
= 18604 5
imp 18605 89
all 18606
imp 18607 89
= 1291 5
imp 18609 89
all 18610
imp 18611 89
imp 18608 18612
imp 18603 18613
= 16808 17
imp 18615 89
all 18616
imp 18617 89
= 16808 5
imp 18619 89
all 18620
imp 18621 89
imp 108 18622
imp 18618 18623
all 18624
s 148
spec 125 18626 2870
spec 18625 9299 18627
spec 18614 70 18628
+ 146 51
+ 18630 1
= 18631 18589
imp 18632 89
all 18633
imp 18634 89
= 1031 18630
imp 18636 89
all 18637
imp 18638 89
+ 1289 51
= 1291 18640
imp 18641 89
all 18642
imp 18643 89
+ 18640 1
= 18645 5
imp 18646 89
all 18647
imp 18648 89
imp 18649 18612
imp 18644 18650
+ 148 51
spec 18625 18652 18627
spec 18651 9299 18653
= 18626 18652
= 1030 1
imp 18656 18612
spec 110 18626 2870
spec 18657 18652 18658
+ 51 1921
= 1 18630
= 18630 1
+ 1921 51
= 16418 16347
spec 15 1921 2870
spec 18664 51 18665
= 18630 2897
spec 16895 5 16896
refl 18652
law 18669
subst 18667 148 1921 18668 18670
subst 18662 18663 18660 18666 18671
subst 18661 18652 18660 18672 18670
s 1921
+ 16346 51
= 1 18675
= 18675 1
+ 1921 0
s 18678
+ 16346 0
s 18680
= 18681 193
add0 1921
law 18683
refl 18679
law 18685
subst 18682 18678 1921 18684 18686
addS 1921 0
law 18688
subst 18677 18679 18674 18687 18689
refl 18663
law 18691
subst 18676 18663 18674 18690 18692
= 1030 193
refl 18626
law 18695
subst 18694 148 1921 18668 18696
subst 18656 18674 18663 18693 18697
subst 18656 18663 18660 18666 18698
subst 18656 18660 18652 18673 18699
mp 18655 18659 18700
mp 18639 18654 18701
+ 146 17
+ 18703 1
= 18704 18589
imp 18705 89
all 18706
imp 18707 89
= 18631 18703
imp 18709 89
all 18710
imp 18711 89
+ 1289 112
= 18645 18713
imp 18714 89
all 18715
imp 18716 89
+ 18713 1
= 18718 5
imp 18719 89
all 18720
imp 18721 89
imp 18722 18649
imp 18717 18723
+ 15495 51
+ 18725 1
= 18726 17
imp 18727 89
all 18728
imp 18729 89
= 18726 5
imp 18731 89
all 18732
imp 18733 89
imp 108 18734
imp 18730 18735
all 18736
+ 148 5
spec 125 18652 2870
spec 18737 18738 18739
spec 18724 9299 18740
= 147 146
imp 18742 89
all 18743
imp 18744 89
= 9695 1289
imp 18746 89
all 18747
imp 18748 89
= 18645 16303
imp 18750 89
all 18751
imp 18752 89
imp 302 18753
imp 18749 18754
+ 15495 1
= 18756 15495
imp 18757 89
all 18758
imp 18759 89
+ 15495 17
+ 18761 1
+ 15495 5
= 18762 18763
imp 18764 89
all 18765
imp 18766 89
imp 108 18767
imp 18760 18768
all 18769
= 2685 112
imp 18771 89
all 18772
imp 18773 89
+ 2684 17
+ 18775 1
= 18776 135
imp 18777 89
all 18778
imp 18779 89
imp 108 18780
imp 18774 18781
all 18782
all 18783
spec 144 148 2870
spec 18784 148 18785
spec 18770 51 18786
spec 18755 5 18787
spec 92 148 2870
mp 18745 18788 18789
mp 298 18790 2870
mp 18712 18741 18791
= 18738 9299
= 18703 1
imp 18794 18722
spec 110 18738 2870
spec 18795 9299 18796
+ 5 1921
= 1 18589
= 18589 1
* 6192 5
* 17002 17
= 18802 1
+ 218 148
+ 6269 146
= 18805 1
+ 5 148
+ 17 146
= 18808 25
refl 18807
law 18810
subst 18809 148 1921 18668 18811
+ 1 146
= 18805 18813
refl 18804
law 18815
subst 18814 218 5 12652 18816
subst 18806 18807 18798 18812 18817
* 17002 1
+ 55 7942
= 18819 18820
spec 2945 112 2946
spec 18821 5 18822
subst 18803 18804 18798 18818 18823
= 18589 12439
refl 9299
law 18826
subst 18825 356 6192 6227 18827
subst 18800 18801 18798 18824 18828
subst 18799 9299 18798 18829 18827
+ 1921 5
spec 18664 5 18665
= 18703 42
refl 18738
law 18834
subst 18833 148 1921 18668 18835
subst 18794 18831 18798 18832 18836
subst 18794 18798 9299 18830 18837
mp 18793 18797 18838
mp 18708 18792 18839
mp 18635 18702 18840
mp 18598 18629 18841
= 18604 994
imp 18843 89
all 18844
imp 18845 89
imp 121 18846
imp 10171 18847
* 846 17
+ 18849 1
= 18850 8701
imp 18851 89
all 18852
imp 18853 89
imp 108 18854
imp 10181 18855
all 18856
* 7280 17
+ 18858 1
= 18859 148
imp 18860 89
all 18861
imp 18862 89
imp 108 18863
imp 10194 18864
all 18865
all 18866
spec 157 356 2870
spec 18867 17 18868
spec 18857 5 18869
spec 18848 1 18870
mp 1029 18871 2870
mp 108 18872 2870
mp 18594 18842 18873
intro 18874
intro 18875
intro 18876
gen 18877
gen 18878
gen 18879
gen 18880
mp 1042 18588 18881
intro 18882
imp 18513 919
imp 1518 18884
imp 417 18885
imp 18538 999
imp 18526 18887
imp 2230 18888
all 18889
imp 18564 9758
imp 18552 18891
imp 550 18892
all 18893
all 18894
spec 1018 112 2870
spec 18895 17 18896
spec 18890 5 18897
spec 18886 1 18898
mp 550 18899 5678
mp 926 18900 2870
mp 955 18901 2870
mp 897 18902 10079
intro 18903
dne 18904
mp 895 2870 18905
intro 18906
spec 3 1 2870
= 406 1
* 0 5
spec 49 5 2870
= 406 12439
refl 69
law 18913
subst 18912 17 0 2870 18914
subst 18909 18910 0 18911 18915
subst 9925 69 0 18916 9927
subst 9907 2 1 18908 18917
subst 9907 1 112 18459 18918
mp 895 2870 18919
intro 18920
mp 3131 18907 18921
intro 18922
dne 18923
intro 18924
intro 18925
gen 18926
gen 18927
gen 18928
gen 18929
mp 1025 18883 18930
intro 18931
mp 550 18127 2870
= 502 127
imp 18934 89
imp 7941 18935
imp 18936 89
= 7485 569
imp 18938 89
imp 7484 18939
imp 18940 89
imp 7414 89
imp 1766 18942
imp 15487 18361
imp 18144 18944
spec 18172 1 18222
spec 18945 17 18946
mp 18135 18947 2870
mp 18314 18948 2870
mp 7414 2870 2870
intro 18950
intro 18951
mp 18943 18949 18952
intro 18953
dne 18954
subst 18941 5 17 18955 2870
intro 18956
mp 18314 18957 18378
mp 989 2870 18958
intro 18959
gen 18960
mp 18308 2870 18961
intro 18962
dne 18963
intro 18964
mp 18309 18965 18392
intro 18966
mp 7941 18967 18400
intro 18968
mp 417 18412 2870
mp 18312 18969 18970
intro 18971
mp 916 18972 18251
intro 18973
mp 914 18974 18259
intro 18975
mp 919 18976 2870
mp 18937 2870 18977
intro 18978
gen 18979
mp 921 18933 18980
intro 18981
dne 18982
intro 18983
intro 18984
intro 18985
gen 18986
gen 18987
gen 18988
gen 18989
mp 1019 18932 18990
intro 18991
= 252 193
imp 18993 89
all 18994
spec 395 127 2870
= 289 618
imp 18997 89
all 18998
imp 18999 89
imp 2325 302
imp 19000 19001
spec 9610 168 9611
spec 19002 127 19003
imp 97 293
spec 175 0 2870
spec 19005 17 19006
mp 5665 19007 5671
mp 11759 19004 19008
intro 18376
intro 19010
mp 988 2870 19011
intro 19012
dne 19013
mp 983 19009 19014
mp 2230 18996 19015
= 127 17
imp 1000 89
imp 19017 19018
imp 19019 89
= 619 6
imp 19021 89
all 19022
imp 19023 89
* 193 127
+ 19025 112
= 19026 569
imp 19027 89
imp 19024 19028
imp 19029 89
* 193 17
+ 19031 5
= 19032 569
imp 19033 89
imp 173 19034
imp 19035 89
= 2244 112
imp 19037 89
all 19038
imp 19039 89
imp 8115 8888
imp 8825 19041
spec 214 127 2870
spec 19042 17 19043
= 722 168
imp 19045 89
all 19046
imp 19047 89
* 6 112
+ 19049 17
= 19050 576
+ 58 127
= 19052 576
imp 19053 421
imp 19051 19054
imp 19048 19055
= 619 356
imp 19057 89
all 19058
imp 19059 89
* 168 5
+ 19061 112
= 19062 747
* 168 1
+ 19064 252
= 19065 747
imp 19066 204
imp 19063 19067
imp 19060 19068
all 19069
= 1589 618
imp 19071 89
all 19072
imp 19073 89
+ 9299 127
= 19075 780
= 644 780
imp 19077 204
imp 19076 19078
imp 19074 19079
all 19080
all 19081
= 626 1416
= 629 1416
imp 19084 204
imp 19083 19085
imp 624 19086
all 19087
all 19088
all 19089
= 626 1469
= 629 1469
imp 19092 204
imp 19091 19093
imp 624 19094
all 19095
all 19096
all 19097
all 19098
spec 638 569 2870
spec 19099 1 19100
spec 19090 5 19101
spec 19082 112 19102
spec 19070 17 19103
spec 19056 127 19104
mp 173 19105 2870
mp 19033 19106 2870
mp 19027 19107 2870
mp 19040 19044 19108
= 1589 168
imp 19110 89
all 19111
imp 19112 89
* 6 252
+ 19114 127
= 19115 576
+ 58 17
= 19117 576
imp 19118 8115
imp 19116 19119
imp 19113 19120
= 1477 356
imp 19122 89
all 19123
imp 19124 89
+ 19061 252
= 19126 747
+ 19064 112
= 19128 747
imp 19129 204
imp 19127 19130
imp 19125 19131
all 19132
= 7451 618
imp 19134 89
all 19135
imp 19136 89
+ 9299 569
= 19138 780
imp 19139 19078
imp 19137 19140
all 19141
all 19142
spec 19090 112 19101
spec 19143 5 19144
spec 19133 127 19145
spec 19121 17 19146
mp 19024 19147 2870
mp 19027 19148 2870
mp 19033 19149 2870
mp 8773 19109 19150
mp 19017 2870 19151
+ 19025 5
= 19026 19153
= 6196 42
imp 19155 19017
= 16959 13
imp 19157 18166
all 19158
spec 46 112 2870
spec 19159 5 19160
spec 19156 19025 19161
= 19115 1
= 19050 19117
subst 5955 127 17 19151 8893
refl 19032
law 19166
subst 19164 17 127 19165 19167
= 1 19050
subst 19169 19032 569 2870 19167
subst 5437 19032 19153 19168 19170
subst 19163 569 19153 19171 2870
mp 19154 19162 19172
mp 1000 19152 19173
intro 19174
intro 19175
mp 19033 2870 2870
intro 19177
intro 19178
mp 19035 2870 19179
intro 19180
dne 19181
mp 19033 19176 19182
intro 19183
mp 173 2870 2870
intro 19185
intro 19186
mp 19035 2870 19187
intro 19188
dne 19189
mp 173 19184 19190
intro 19191
+ 1209 17
= 19193 576
imp 19194 89
imp 5892 19195
imp 19196 89
subst 19197 252 193 2870 2870
mp 19036 19192 19198
intro 19199
mp 19027 2870 2870
intro 19201
intro 19202
mp 19029 2870 19203
intro 19204
dne 19205
mp 19027 19200 19206
intro 19207
mp 19024 2870 2870
intro 19209
intro 19210
mp 19029 2870 19211
intro 19212
dne 19213
mp 19024 19208 19214
intro 19215
+ 10376 127
= 19217 576
imp 19218 89
imp 6142 19219
imp 19220 89
subst 19221 252 193 2870 2870
mp 19030 19216 19222
mp 19020 2870 19223
intro 19224
gen 19225
mp 18995 19016 19226
intro 19227
dne 19228
intro 19229
intro 19230
gen 19231
gen 19232
gen 19233
gen 19234
gen 19235
gen 19236
mp 1012 18992 19237
intro 19238
imp 5929 89
all 19240
imp 19241 89
imp 302 19242
spec 906 5 2870
spec 19243 1 19244
mp 302 19245 11254
imp 18483 89
imp 18513 89
all 19248
imp 19249 89
spec 19248 1 2870
imp 919 18513
imp 999 18538
all 19253
imp 9758 18564
all 19255
all 19256
spec 959 112 2870
spec 19257 17 19258
spec 19254 5 19259
spec 19252 1 19260
mp 898 19261 2870
mp 955 19251 19262
intro 19263
mp 19250 2870 19264
intro 19265
gen 19266
mp 900 2870 19267
intro 19268
dne 19269
mp 19247 2870 19270
intro 19271
gen 19272
mp 903 19246 19273
intro 19274
dne 19275
mp 977 2870 19276
intro 19277
= 5 5
imp 191 19279
+ 59 17
= 19281 17
imp 19282 89
all 19283
imp 19284 89
imp 19285 89
imp 186 19286
imp 19287 89
imp 302 19288
imp 19289 89
imp 19280 19290
imp 19291 89
spec 975 5 2870
intro 7151
mp 19280 2870 19294
mp 302 10787 2870
mp 2531 19296 10794
intro 19297
dne 19298
intro 19299
mp 19289 19295 19300
intro 19301
mp 19292 19293 19302
intro 19303
mp 977 2870 19304
intro 19305
mp 192 19278 19306
intro 19307
dne 19308
gen 19309
gen 19310
mp 979 19239 19311
intro 19312
spec 8014 17 8015
imp 186 302
imp 2091 19315
spec 9610 193 9611
spec 19316 17 19317
spec 19005 1 19006
mp 97 19319 5900
mp 293 19318 19320
mp 480 19321 10090
mp 550 19314 19322
subst 942 17 0 2870 17439
mp 5660 19323 19324
intro 19325
dne 19326
intro 19327
mp 943 2870 19328
mp 480 2870 10090
spec 946 5 2870
mp 895 19331 10082
intro 19332
mp 948 19330 19333
intro 19334
intro 19335
mp 952 19329 19336
intro 19337
intro 19338
gen 19339
gen 19340
gen 19341
gen 19342
mp 960 19313 19343
intro 19344
imp 1081 89
all 19346
imp 19347 89
imp 9751 89
all 19349
imp 19350 89
spec 19349 5 2870
imp 919 1518
imp 999 18526
all 19354
imp 9758 18552
all 19356
all 19357
spec 930 112 2870
spec 19358 17 19359
spec 19355 5 19360
spec 19353 1 19361
mp 898 19362 2870
mp 926 19352 19363
intro 19364
mp 19351 2870 19365
intro 19366
gen 19367
mp 900 2870 19368
intro 19369
dne 19370
mp 19348 2870 19371
intro 19372
gen 19373
mp 903 19246 19374
intro 19375
dne 19376
mp 939 2870 19377
intro 19378
+ 7869 1
= 19380 17
imp 19381 89
imp 436 19382
imp 19383 89
imp 19384 89
all 19385
imp 19386 89
imp 302 19387
imp 19388 89
imp 1902 19389
imp 19390 89
spec 937 0 2870
mp 19388 11573 19300
intro 19393
mp 19391 19392 19394
intro 19395
mp 939 2870 19396
intro 19397
mp 192 19379 19398
intro 19399
dne 19400
gen 19401
gen 19402
mp 941 19345 19403
intro 19404
mp 910 2870 19328
spec 920 1 2870
mp 898 19407 2870
intro 19408
intro 19409
mp 923 19406 19410
intro 19411
intro 19412
gen 19413
gen 19414
gen 19415
gen 19416
mp 931 19405 19417
intro 19418
spec 395 1 2870
mp 302 19420 2870
imp 1077 89
all 19422
imp 19423 89
imp 8003 89
all 19425
imp 19426 89
+ 19064 5
= 19428 127
imp 19429 89
all 19430
imp 19431 89
imp 19432 89
imp 5868 19433
imp 19434 89
imp 19435 89
all 19436
spec 373 1 2870
spec 372 17 19438
= 7 618
imp 19440 89
all 19441
imp 19442 89
+ 9299 1
= 19444 252
imp 19445 89
imp 19443 19446
imp 19447 89
imp 19448 89
all 19449
imp 19450 89
imp 19451 89
all 19452
imp 19453 89
= 7 620
imp 19455 89
all 19456
imp 19457 89
+ 625 1
= 19459 569
imp 19460 89
imp 19458 19461
imp 19462 89
imp 19463 89
all 19464
imp 19465 89
imp 19466 89
all 19467
imp 19468 89
spec 19467 1 2870
imp 643 19430
imp 19471 89
spec 19449 5 2870
mp 643 2870 2870
mp 19429 19474 2870
intro 19475
mp 19472 19473 19476
intro 19477
mp 19451 19470 19478
intro 19479
mp 19469 2870 19480
intro 19481
gen 19482
mp 19431 2870 19483
intro 19484
dne 19485
intro 19486
mp 19432 2870 2870
intro 19488
intro 19489
mp 19434 2870 19490
intro 19491
dne 19492
mp 19432 19487 19493
intro 19494
mp 5868 2870 2870
intro 19496
intro 19497
mp 19434 2870 19498
intro 19499
dne 19500
mp 5868 19495 19501
intro 19502
mp 19435 19503 2870
mp 19454 2870 19504
intro 19505
gen 19506
mp 19437 19439 19507
intro 19508
dne 19509
subst 19427 193 5 11474 19510
mp 19424 2870 19511
intro 19512
gen 19513
mp 196 19421 19514
intro 19515
dne 19516
intro 19517
gen 19518
gen 19519
mp 907 19419 19520
intro 19521
imp 1158 89
all 19523
imp 19524 89
imp 891 19525
all 19526
imp 1130 89
all 19528
imp 19529 89
ind 891
spec 19528 51 2870
mp 287 19532 12719
intro 19533
mp 19530 19531 19534
imp 15714 89
all 19536
imp 19537 89
spec 19536 12439 2870
= 11972 11849
imp 19540 89
all 19541
imp 19542 89
+ 11854 11970
= 17 19544
imp 19545 89
all 19546
imp 19547 89
imp 19548 89
imp 19543 19549
imp 19550 89
imp 19551 89
imp 15703 19552
imp 19553 89
imp 19554 89
imp 232 19555
imp 19556 89
imp 19557 89
all 19558
imp 19559 89
imp 19560 89
all 19561
imp 19562 89
imp 1208 19563
= 12044 859
imp 19565 89
all 19566
imp 19567 89
+ 864 12042
= 17 19569
imp 19570 89
all 19571
imp 19572 89
imp 19573 89
imp 19568 19574
imp 19575 89
imp 19576 89
imp 15726 19577
imp 19578 89
imp 19579 89
imp 232 19580
imp 19581 89
imp 19582 89
all 19583
imp 19584 89
imp 19585 89
all 19586
imp 19587 89
imp 1280 19588
all 19589
spec 887 17 2870
spec 19590 5 19591
spec 19564 1 19592
mp 845 19593 2870
mp 884 19539 19594
intro 19595
mp 19538 2870 19596
intro 19597
gen 19598
mp 890 2870 19599
intro 19600
dne 19601
intro 19602
gen 19603
mp 19527 19535 19604
gen 19605
mp 893 19522 19606
intro 19607
* 127 569
s 19609
+ 19610 1
= 19611 11849
imp 19612 89
all 19613
imp 19614 89
+ 11854 19609
= 17 19616
imp 19617 89
all 19618
imp 19619 89
imp 19620 89
imp 19615 19621
imp 19622 89
imp 19623 89
imp 15703 19624
imp 19625 89
imp 19626 89
imp 232 19627
imp 19628 89
imp 19629 89
all 19630
imp 19631 89
imp 19632 89
all 19633
imp 19634 89
* 252 576
s 19636
+ 19637 1
= 19638 8371
imp 19639 89
all 19640
imp 19641 89
+ 8376 19636
= 17 19643
imp 19644 89
all 19645
imp 19646 89
imp 19647 89
imp 19642 19648
imp 19649 89
imp 19650 89
imp 17315 19651
imp 19652 89
imp 19653 89
imp 232 19654
imp 19655 89
imp 19656 89
all 19657
imp 19658 89
imp 19659 89
all 19660
imp 19661 89
= 7 438
imp 19663 89
all 19664
imp 19665 89
* 1 438
+ 19667 5
= 569 19668
imp 19669 89
all 19670
imp 19671 89
imp 19672 89
imp 19666 19673
imp 19674 89
imp 19675 251
imp 8362 19676
all 19677
all 19678
imp 19679 89
imp 19650 19680
imp 19681 89
imp 19682 89
all 19683
imp 19684 89
imp 19685 89
all 19686
imp 585 251
imp 8446 19688
all 19689
all 19690
imp 19691 89
imp 8465 19692
imp 19693 89
imp 19694 89
all 19695
imp 19696 89
imp 19697 89
all 19698
imp 19699 89
= 780 749
imp 19701 89
all 19702
imp 19703 89
imp 19704 89
imp 746 19705
imp 19706 89
imp 19707 251
imp 740 19708
all 19709
all 19710
imp 19711 89
imp 736 19712
imp 19713 89
imp 19714 89
all 19715
imp 19716 89
imp 19717 89
all 19718
imp 19719 89
all 19720
all 19721
spec 772 5 2870
spec 19722 1 19723
spec 770 356 19724
spec 19700 16346 19725
* 569 747
s 19727
+ 19728 1
= 19729 8452
imp 19730 89
all 19731
imp 19732 89
+ 8457 19727
= 17 19734
imp 19735 89
all 19736
imp 19737 89
imp 19738 89
imp 19733 19739
imp 19740 89
imp 19741 89
imp 17398 19742
imp 19743 89
imp 19744 89
imp 232 19745
imp 19746 89
imp 19747 89
all 19748
imp 19749 89
imp 19750 89
all 19751
imp 19752 89
imp 10458 8938
all 19754
all 19755
* 576 780
s 19757
+ 19758 1
= 19759 10464
imp 19760 89
all 19761
imp 19762 89
+ 10469 19757
= 17 19764
imp 19765 89
all 19766
imp 19767 89
imp 19768 89
imp 19763 19769
imp 19770 89
imp 19771 89
imp 19756 19772
imp 19773 89
imp 19774 89
imp 232 19775
imp 19776 89
imp 19777 89
all 19778
imp 19779 89
imp 19780 89
all 19781
imp 19782 89
= 112 225
imp 19784 89
all 19785
imp 19786 89
imp 19787 89
imp 223 19788
imp 19789 89
= 252 2257
imp 19791 89
all 19792
imp 19793 89
imp 19794 89
imp 2256 19795
imp 19796 89
imp 17565 19797
imp 8446 19798
all 19799
all 19800
= 112 19734
imp 19802 89
all 19803
imp 19804 89
imp 19805 89
imp 19733 19806
imp 19807 89
imp 19808 89
imp 19801 19809
imp 19810 89
imp 19811 89
imp 19790 19812
imp 19813 89
imp 19814 89
all 19815
imp 19816 89
spec 19781 5 2870
spec 19815 1 2870
= 217 6184
imp 19820 89
all 19821
imp 19822 89
+ 18024 51
= 127 19824
imp 19825 89
all 19826
imp 19827 89
imp 19828 89
imp 19823 19829
imp 19830 89
= 289 846
imp 19832 89
all 19833
imp 19834 89
= 289 7280
imp 19836 89
all 19837
imp 19838 89
= 7 6160
imp 19840 89
all 19841
imp 19842 89
* 1 6160
+ 19844 5
= 252 19845
imp 19846 89
all 19847
imp 19848 89
imp 19849 89
imp 19843 19850
imp 19851 89
imp 19852 18017
imp 19839 19853
spec 19678 0 2870
spec 19854 51 19855
spec 293 252 2870
mp 19835 19856 19857
mp 19831 19858 2870
mp 232 2870 19859
imp 2557 89
* 256 252
s 19862
= 1253 19863
imp 19864 89
all 19865
imp 19866 89
* 1 19863
+ 19868 1251
= 569 19869
imp 19870 89
all 19871
imp 19872 89
imp 19873 89
imp 19867 19874
imp 19875 89
+ 256 1
= 19877 1414
imp 19878 89
all 19879
imp 19880 89
= 2097 1478
imp 19882 89
all 19883
imp 19884 89
* 2096 569
s 19886
= 7 19887
imp 19888 89
all 19889
imp 19890 89
* 1 19887
+ 19892 5
= 576 19893
imp 19894 89
all 19895
imp 19896 89
imp 19897 89
imp 19891 19898
imp 19899 89
* 2096 127
s 19901
= 7 19902
imp 19903 89
all 19904
imp 19905 89
* 1 19902
+ 19907 5
= 252 19908
imp 19909 89
all 19910
imp 19911 89
imp 19912 89
imp 19906 19913
imp 19914 89
imp 19900 19915
imp 19885 19916
* 1 747
imp 756 19675
imp 10458 19919
all 19920
spec 19921 6 2870
spec 19917 19918 19922
= 2097 6
imp 19924 89
all 19925
imp 19926 89
imp 5892 19927
spec 175 6 2870
spec 19928 576 19929
mp 1585 19930 2870
mp 19881 19923 19931
* 356 569
s 19933
= 7 19934
imp 19935 89
all 19936
imp 19937 89
* 1 19934
+ 19939 5
= 576 19940
imp 19941 89
all 19942
imp 19943 89
imp 19944 89
imp 19938 19945
imp 19946 89
= 2252 19887
imp 19948 89
all 19949
imp 19950 89
+ 19892 2250
= 576 19952
imp 19953 89
all 19954
imp 19955 89
imp 19956 89
imp 19951 19957
imp 19958 89
imp 19947 19959
imp 18191 19960
* 256 576
s 19962
= 8925 19963
imp 19964 89
all 19965
imp 19966 89
* 1 19963
+ 19968 8923
= 747 19969
imp 19970 89
all 19971
imp 19972 89
imp 19973 89
imp 19967 19974
imp 19975 89
imp 756 19976
imp 8059 19977
all 19978
spec 19979 5 2870
spec 19961 1 19980
mp 1585 19981 2870
all 19921
imp 10509 790
all 19984
all 19985
= 722 1478
imp 19987 89
all 19988
imp 19989 89
imp 681 19947
imp 19990 19991
imp 19986 19992
= 169 4006
imp 19994 89
all 19995
imp 19996 89
* 168 780
s 19998
= 7 19999
imp 20000 89
all 20001
imp 20002 89
* 1 19999
+ 20004 5
= 1416 20005
imp 20006 89
all 20007
imp 20008 89
imp 20009 89
imp 20003 20010
imp 20011 89
imp 20012 756
imp 19997 20013
all 20014
all 20015
imp 19675 756
imp 10458 20017
imp 20016 20018
all 20019
* 168 1416
s 20021
= 7 20022
imp 20023 89
all 20024
imp 20025 89
* 1 20022
+ 20027 5
= 1469 20028
imp 20029 89
all 20030
imp 20031 89
imp 20032 89
imp 20026 20033
imp 20034 89
imp 20035 789
imp 568 20036
all 20037
all 20038
imp 585 789
imp 797 20040
imp 20039 20041
all 20042
all 20043
* 168 1469
s 20045
= 7 20046
imp 20047 89
all 20048
imp 20049 89
* 1 20046
+ 20051 5
= 1390 20052
imp 20053 89
all 20054
imp 20055 89
imp 20056 89
imp 20050 20057
imp 20058 89
= 1416 578
imp 20060 89
all 20061
imp 20062 89
imp 20063 89
imp 575 20064
imp 20065 89
imp 20059 20066
imp 568 20067
all 20068
all 20069
= 747 700
imp 20071 89
all 20072
imp 20073 89
imp 20074 89
imp 698 20075
imp 20076 89
imp 20077 20012
imp 797 20078
imp 20070 20079
all 20080
all 20081
all 20082
* 168 1390
s 20084
= 7 20085
imp 20086 89
all 20087
imp 20088 89
* 1 20085
+ 20090 5
= 1648 20091
imp 20092 89
all 20093
imp 20094 89
imp 20095 89
imp 20089 20096
imp 20097 89
imp 20098 585
imp 568 20099
all 20100
all 20101
imp 804 20035
imp 797 20103
imp 20102 20104
all 20105
all 20106
all 20107
all 20108
= 2759 782
imp 20110 89
all 20111
imp 20112 89
imp 20113 89
imp 779 20114
imp 20115 89
imp 20116 585
imp 568 20117
all 20118
all 20119
= 1390 578
imp 20121 89
all 20122
imp 20123 89
imp 20124 89
imp 575 20125
imp 20126 89
imp 804 20127
imp 797 20128
imp 20120 20129
all 20130
all 20131
all 20132
all 20133
all 20134
spec 813 252 2870
spec 20135 127 20136
spec 20109 112 20137
spec 20083 17 20138
spec 20044 7280 20139
spec 20020 5 20140
spec 19993 1 20141
mp 19983 20142 2870
mp 8362 20143 2870
mp 251 20144 2870
mp 19675 19982 20145
mp 19876 19932 20146
intro 20147
= 25 747
imp 20149 89
all 20150
imp 20151 89
imp 1002 5892
imp 121 20153
spec 210 5 2870
spec 20154 576 20155
spec 3882 576 3883
mp 8362 20157 2870
mp 20152 20156 20158
mp 19861 20159 2870
mp 1585 20148 20160
mp 1265 2870 20161
intro 20162
* 17 1416
s 20164
+ 20165 1
* 11625 127
s 20167
= 20166 20168
imp 20169 89
all 20170
imp 20171 89
* 1 20168
+ 20173 20164
= 252 20174
imp 20175 89
all 20176
imp 20177 89
imp 20178 89
imp 20172 20179
imp 20180 89
subst 961 5 576 2870 7151
* 10513 127
s 20183
= 2252 20184
imp 20185 89
all 20186
imp 20187 89
* 1 20184
+ 20189 2250
= 252 20190
imp 20191 89
all 20192
imp 20193 89
imp 20194 89
imp 20188 20195
imp 20196 89
* 1414 112
s 20198
= 7 20199
imp 20200 89
all 20201
imp 20202 89
* 1 20199
+ 20204 5
= 127 20205
imp 20206 89
all 20207
imp 20208 89
imp 20209 89
imp 20203 20210
imp 20211 89
= 7451 20199
imp 20213 89
all 20214
imp 20215 89
+ 20204 576
= 127 20217
imp 20218 89
all 20219
imp 20220 89
imp 20221 89
imp 20216 20222
imp 20223 89
* 1478 127
s 20225
= 1415 20226
imp 20227 89
all 20228
imp 20229 89
* 1 20226
+ 20231 747
= 252 20232
imp 20233 89
all 20234
imp 20235 89
imp 20236 89
imp 20230 20237
imp 20238 89
= 7 20226
imp 20240 89
all 20241
imp 20242 89
+ 20231 5
= 252 20244
imp 20245 89
all 20246
imp 20247 89
imp 20248 89
imp 20243 20249
imp 20250 89
imp 20251 5437
imp 20239 20252
* 1417 252
s 20254
= 169 20255
imp 20256 89
all 20257
imp 20258 89
* 1 20255
+ 20260 17
= 569 20261
imp 20262 89
all 20263
imp 20264 89
imp 20265 89
imp 20259 20266
imp 20267 89
= 7 20255
imp 20269 89
all 20270
imp 20271 89
+ 20260 5
= 569 20273
imp 20274 89
all 20275
imp 20276 89
imp 20277 89
imp 20272 20278
imp 20279 89
imp 20280 104
imp 20268 20281
all 20282
= 169 19934
imp 20284 89
all 20285
imp 20286 89
+ 19939 17
= 576 20288
imp 20289 89
all 20290
imp 20291 89
imp 20292 89
imp 20287 20293
imp 20294 89
imp 19947 104
imp 20295 20296
all 20297
all 20298
= 747 519
imp 20300 89
all 20301
imp 20302 89
imp 20303 89
imp 517 20304
imp 20305 89
= 747 674
imp 20307 89
all 20308
imp 20309 89
imp 20310 89
imp 673 20311
imp 20312 89
imp 20313 104
imp 20306 20314
all 20315
all 20316
all 20317
spec 687 112 2870
spec 20318 17 20319
spec 20299 576 20320
spec 20283 569 20321
spec 20253 1 20322
* 1414 252
s 20324
= 7451 20325
imp 20326 89
all 20327
imp 20328 89
* 1 20325
+ 20330 576
= 569 20331
imp 20332 89
all 20333
imp 20334 89
imp 20335 89
imp 20329 20336
imp 20337 89
= 1415 1414
imp 20339 89
all 20340
imp 20341 89
= 2635 1478
imp 20343 89
all 20344
imp 20345 89
* 1478 569
s 20347
= 7 20348
imp 20349 89
all 20350
imp 20351 89
* 1 20348
+ 20353 5
= 576 20354
imp 20355 89
all 20356
imp 20357 89
imp 20358 89
imp 20352 20359
imp 20360 89
imp 20361 20251
imp 20346 20362
spec 19921 576 2870
spec 20363 569 20364
spec 92 7280 2870
mp 20342 20365 20366
mp 20338 20367 2870
mp 20224 20323 20368
= 169 482
imp 20370 89
all 20371
imp 20372 89
* 1 482
+ 20374 17
= 252 20375
imp 20376 89
all 20377
imp 20378 89
imp 20379 89
imp 20373 20380
imp 20381 89
subst 20382 5 576 2870 2870
mp 20212 20369 20383
subst 20197 569 1 20384 2870
subst 20181 576 5 20182 20385
mp 1265 2870 20386
intro 20387
mp 19861 20163 20388
intro 20389
dne 20390
intro 20391
intro 20392
gen 20393
gen 20394
mp 17315 2870 20395
mp 19650 20396 2870
intro 20397
mp 19653 19860 20398
intro 20399
mp 19656 19819 20400
intro 20401
mp 19817 19818 20402
intro 20403
intro 20404
mp 19679 2870 2870
intro 20406
intro 20407
mp 19681 2870 20408
intro 20409
dne 20410
mp 19679 20405 20411
intro 20412
mp 19650 2870 2870
intro 20414
intro 20415
mp 19681 2870 20416
intro 20417
dne 20418
mp 19650 20413 20419
intro 20420
mp 19682 20421 2870
mp 19783 2870 20422
intro 20423
gen 20424
mp 19684 2870 20425
intro 20426
dne 20427
mp 19753 2870 20428
intro 20429
gen 20430
mp 19687 19726 20431
intro 20432
dne 20433
intro 20434
mp 736 2870 2870
intro 20436
intro 20437
mp 835 2870 20438
intro 20439
dne 20440
mp 736 20435 20441
intro 20442
mp 833 2870 2870
intro 20444
intro 20445
mp 835 2870 20446
intro 20447
dne 20448
mp 833 20443 20449
intro 20450
mp 836 2870 2870
intro 20452
intro 20453
mp 838 2870 20454
intro 20455
dne 20456
mp 836 20451 20457
intro 20458
mp 838 2870 17969
intro 20460
dne 20461
mp 232 20459 20462
intro 20463
mp 839 20464 2870
mp 19662 2870 20465
intro 20466
gen 20467
mp 841 2870 20468
intro 20469
dne 20470
mp 19635 2870 20471
intro 20472
gen 20473
mp 844 2870 20474
intro 20475
dne 20476
intro 20477
gen 20478
gen 20479
gen 20480
mp 888 19608 20481
intro 20482
* 356 576
s 20484
= 7 20485
imp 20486 89
all 20487
imp 20488 89
* 1 20485
+ 20490 5
= 747 20491
imp 20492 89
all 20493
imp 20494 89
imp 20495 89
imp 20489 20496
imp 20497 89
imp 20498 89
all 20499
imp 789 89
all 20501
imp 20502 89
= 1416 244
imp 20504 89
all 20505
imp 20506 89
imp 20507 89
imp 242 20508
imp 20509 89
imp 20510 89
all 20511
imp 20512 89
all 20513
spec 393 569 2870
spec 20514 252 20515
spec 20503 5 20516
= 169 20485
imp 20518 89
all 20519
imp 20520 89
+ 20490 17
= 747 20522
imp 20523 89
all 20524
imp 20525 89
imp 20526 89
imp 20521 20527
imp 20528 89
* 618 747
s 20530
= 7 20531
imp 20532 89
all 20533
imp 20534 89
* 1 20531
+ 20536 5
= 780 20537
imp 20538 89
all 20539
imp 20540 89
imp 20541 89
imp 20535 20542
imp 20543 89
* 618 569
s 20545
= 169 20546
imp 20547 89
all 20548
imp 20549 89
* 1 20546
+ 20551 17
= 576 20552
imp 20553 89
all 20554
imp 20555 89
imp 20556 89
imp 20550 20557
imp 20558 89
= 7 20546
imp 20560 89
all 20561
imp 20562 89
+ 20551 5
= 576 20564
imp 20565 89
all 20566
imp 20567 89
imp 20568 89
imp 20563 20569
imp 20570 89
imp 20571 104
imp 20559 20572
* 620 576
s 20574
= 169 20575
imp 20576 89
all 20577
imp 20578 89
* 1 20575
+ 20580 17
= 747 20581
imp 20582 89
all 20583
imp 20584 89
imp 20585 89
imp 20579 20586
imp 20587 89
= 7 20575
imp 20589 89
all 20590
imp 20591 89
+ 20580 5
= 747 20593
imp 20594 89
all 20595
imp 20596 89
imp 20597 89
imp 20592 20598
imp 20599 89
imp 20600 104
imp 20588 20601
all 20602
* 356 747
s 20604
= 169 20605
imp 20606 89
all 20607
imp 20608 89
* 1 20605
+ 20610 17
= 780 20611
imp 20612 89
all 20613
imp 20614 89
imp 20615 89
imp 20609 20616
imp 20617 89
= 7 20605
imp 20619 89
all 20620
imp 20621 89
+ 20610 5
= 780 20623
imp 20624 89
all 20625
imp 20626 89
imp 20627 89
imp 20622 20628
imp 20629 89
imp 20630 104
imp 20618 20631
all 20632
all 20633
= 1416 519
imp 20635 89
all 20636
imp 20637 89
imp 20638 89
imp 517 20639
imp 20640 89
= 1416 674
imp 20642 89
all 20643
imp 20644 89
imp 20645 89
imp 673 20646
imp 20647 89
imp 20648 104
imp 20641 20649
all 20650
all 20651
all 20652
spec 687 252 2870
spec 20653 127 20654
spec 20634 17 20655
spec 20603 1 20656
spec 20573 5 20657
imp 20544 20571
imp 18320 20659
imp 740 20013
all 20661
spec 20662 17 2870
spec 20660 1 20663
mp 18303 20664 2870
mp 20498 20665 2870
mp 17683 20658 20666
mp 17861 20667 2870
subst 20544 1 5 20668 2870
mp 20529 2870 20669
intro 20670
gen 20671
mp 20500 20517 20672
intro 20673
dne 20674
intro 20675
intro 20676
intro 20677
gen 20678
gen 20679
gen 20680
gen 20681
gen 20682
gen 20683
gen 20684
mp 814 20483 20685
intro 20686
imp 421 341
imp 302 20688
all 20689
+ 252 17
+ 20691 1
= 20692 5
imp 20693 89
all 20694
imp 20695 89
imp 20696 89
imp 20690 20697
imp 20698 89
imp 20699 89
imp 302 20700
imp 20701 89
imp 20702 89
all 20703
+ 569 112
+ 20705 1
= 20706 5
imp 20707 89
all 20708
imp 20709 89
imp 20710 89
imp 344 20711
imp 20712 89
imp 20713 89
imp 302 20714
imp 20715 89
imp 20716 89
all 20717
imp 20718 89
spec 354 113 2870
spec 20719 5 20720
imp 789 251
imp 1162 20722
all 20723
all 20724
imp 20725 89
imp 1232 20726
imp 20727 89
imp 20728 89
all 20729
imp 20730 89
imp 20731 89
all 20732
imp 20733 89
imp 756 707
imp 740 20735
all 20736
all 20737
imp 20738 89
all 20739
imp 2296 341
imp 302 20741
all 20742
imp 789 707
imp 1162 20744
all 20745
all 20746
imp 20747 89
all 20748
imp 20749 89
imp 8825 20750
imp 20743 20751
imp 302 20752
= 9001 5
imp 20754 89
all 20755
imp 20756 89
imp 20012 707
imp 568 20758
all 20759
all 20760
imp 20761 89
all 20762
imp 20763 89
imp 20757 20764
imp 344 20765
imp 302 20766
all 20767
= 1469 578
imp 20769 89
all 20770
imp 20771 89
imp 20772 89
imp 575 20773
imp 20774 89
imp 20775 707
imp 568 20776
all 20777
all 20778
imp 20779 89
all 20780
imp 20781 89
imp 17732 20782
imp 344 20783
imp 302 20784
all 20785
all 20786
spec 720 127 2870
spec 20787 112 20788
spec 20768 17 20789
spec 20753 1 20790
mp 302 20791 2870
mp 20690 20792 2870
= 2244 20691
imp 20794 89
all 20795
imp 20796 89
= 8821 20705
imp 20798 89
all 20799
imp 20800 89
imp 20710 8825
imp 20801 20802
= 9001 17
imp 20804 89
all 20805
imp 20806 89
imp 108 20757
imp 20807 20808
all 20809
spec 125 127 2870
spec 20810 9983 20811
spec 20803 1 20812
= 9983 9983
spec 20795 5 2870
refl 9983
law 20816
mp 20814 20815 20817
intro 20818
mp 20797 20813 20819
mp 20696 20820 2870
mp 5714 20793 20821
imp 20012 251
imp 1585 20823
all 20824
all 20825
imp 20826 89
imp 1604 20827
imp 20828 89
imp 20829 89
all 20830
imp 20831 89
imp 20832 89
all 20833
imp 20834 89
s 18599
= 619 20836
imp 20837 89
all 20838
imp 20839 89
* 1 20836
+ 20841 127
= 5 20842
imp 20843 89
all 20844
imp 20845 89
imp 20846 89
imp 20840 20847
imp 20848 89
= 127 19668
imp 20850 89
all 20851
imp 20852 89
imp 20853 89
imp 19666 20854
imp 20855 89
= 112 19668
imp 20857 89
all 20858
imp 20859 89
imp 20860 89
imp 19666 20861
imp 20862 89
imp 20856 20863
imp 1162 20864
all 20865
all 20866
imp 20867 89
imp 20849 20868
imp 20869 89
imp 20870 89
all 20871
imp 2296 473
imp 302 20873
all 20874
imp 8115 554
imp 302 20876
all 20877
* 846 127
s 20879
= 169 20880
imp 20881 89
all 20882
imp 20883 89
* 1 20880
+ 20885 17
= 5 20886
imp 20887 89
all 20888
imp 20889 89
imp 20890 89
imp 20884 20891
imp 20892 89
= 252 578
imp 20894 89
all 20895
imp 20896 89
imp 20897 89
imp 575 20898
imp 20899 89
imp 20900 592
imp 1585 20901
all 20902
all 20903
imp 20904 89
imp 20893 20905
imp 20906 89
imp 20907 89
all 20908
imp 20909 89
imp 337 20910
imp 20878 20911
imp 550 20912
imp 337 425
imp 302 20914
all 20915
= 5 17854
imp 20917 89
all 20918
imp 20919 89
imp 20920 89
imp 17853 20921
imp 20922 89
= 569 749
imp 20924 89
all 20925
imp 20926 89
imp 20927 89
imp 746 20928
imp 20929 89
= 112 749
imp 20931 89
all 20932
imp 20933 89
imp 20934 89
imp 746 20935
imp 20936 89
imp 20930 20937
imp 568 20938
all 20939
all 20940
imp 20941 89
imp 20923 20942
imp 20943 89
imp 20944 89
all 20945
imp 20946 89
imp 421 20947
imp 20916 20948
imp 417 20949
all 20950
spec 608 1 2870
spec 607 5 20952
spec 20951 112 20953
spec 20913 17 20954
mp 298 20955 2870
mp 20875 20956 2870
= 20706 17
imp 20958 89
all 20959
imp 20960 89
= 113 20705
imp 20962 89
all 20963
imp 20964 89
+ 576 127
= 128 20966
imp 20967 89
all 20968
imp 20969 89
+ 20966 1
= 20971 5
imp 20972 89
all 20973
imp 20974 89
imp 20975 692
imp 20970 20976
spec 8834 20691 8835
spec 20977 5 20978
+ 17 252
= 20980 20691
spec 20963 252 2870
spec 10022 252 10023
mp 20981 20982 20983
intro 20984
mp 20965 20979 20985
mp 20961 20986 2870
mp 117 20957 20987
imp 20035 251
imp 7276 20989
all 20990
all 20991
imp 20992 89
imp 8029 20993
imp 20994 89
imp 20995 89
all 20996
imp 20997 89
imp 20998 89
all 20999
imp 21000 89
spec 20999 1 2870
imp 789 20863
imp 1162 21003
all 21004
all 21005
imp 21006 89
imp 20849 21007
imp 21008 89
spec 20830 17 2870
mp 20849 2870 2870
= 252 19940
imp 21012 89
all 21013
imp 21014 89
imp 21015 89
imp 19938 21016
imp 21017 89
= 127 19940
imp 21019 89
all 21020
imp 21021 89
imp 21022 89
imp 19938 21023
imp 21024 89
imp 21018 21025
imp 17728 21026
= 252 749
imp 21028 89
all 21029
imp 21030 89
imp 21031 89
imp 746 21032
imp 21033 89
imp 20930 21034
imp 7276 21035
all 21036
spec 21037 5 2870
spec 21027 1 21038
mp 1162 21039 2870
* 356 780
s 21041
= 7 21042
imp 21043 89
all 21044
imp 21045 89
* 1 21042
+ 21047 5
= 1416 21048
imp 21049 89
all 21050
imp 21051 89
imp 21052 89
imp 21046 21053
imp 21054 89
imp 21055 21018
imp 17728 21056
imp 20035 20930
imp 7276 21058
all 21059
spec 21060 5 2870
spec 21057 1 21061
mp 1162 21062 2870
mp 789 21063 2870
mp 20856 21040 21064
intro 21065
intro 21066
gen 21067
gen 21068
mp 21006 21011 21069
intro 21070
mp 21009 21010 21071
intro 21072
mp 20832 21002 21073
intro 21074
intro 21075
mp 20867 2870 2870
intro 21077
intro 21078
mp 20869 2870 21079
intro 21080
dne 21081
mp 20867 21076 21082
intro 21083
intro 21011
intro 21085
mp 20869 2870 21086
intro 21087
dne 21088
mp 20849 21084 21089
intro 21090
mp 20870 21091 2870
mp 21001 2870 21092
intro 21093
gen 21094
mp 20872 20988 21095
intro 21096
dne 21097
mp 20835 2870 21098
intro 21099
gen 21100
mp 20740 20822 21101
intro 21102
dne 21103
intro 21104
mp 20696 2870 2870
intro 21106
intro 21107
mp 20698 2870 21108
intro 21109
dne 21110
mp 20696 21105 21111
intro 21112
mp 20690 2870 2870
intro 21114
intro 21115
mp 20698 2870 21116
intro 21117
dne 21118
mp 20690 21113 21119
intro 21120
mp 20699 2870 2870
intro 21122
intro 21123
mp 20701 2870 21124
intro 21125
dne 21126
mp 20699 21121 21127
intro 21128
intro 12650
intro 21130
mp 20701 2870 21131
intro 21132
dne 21133
mp 302 21129 21134
intro 21135
mp 20702 21136 2870
mp 20734 2870 21137
intro 21138
gen 21139
mp 20704 20721 21140
intro 21141
dne 21142
gen 21143
gen 21144
gen 21145
gen 21146
mp 773 20687 21147
intro 21148
imp 756 20863
imp 7941 21150
all 21151
all 21152
imp 21153 89
all 21154
imp 21155 89
imp 337 21156
all 21157
= 25 17
imp 21159 89
all 21160
imp 21161 89
spec 21157 5 2870
spec 92 5 2870
mp 21162 21163 21164
intro 21165
= 169 618
imp 21167 89
all 21168
imp 21169 89
imp 21170 21150
all 21171
all 21172
imp 21173 89
all 21174
imp 21175 89
imp 480 21176
imp 21157 21177
all 21178
= 2 17
imp 21180 89
all 21181
imp 21182 89
imp 236 708
all 21184
all 21185
imp 21186 89
all 21187
imp 21188 89
imp 21183 21189
ind 21157
= 0 244
imp 21192 89
all 21193
imp 21194 89
imp 21195 89
imp 242 21196
imp 21197 89
imp 19675 21198
imp 236 21199
all 21200
all 21201
spec 21187 0 2870
= 169 17
imp 21204 89
all 21205
imp 21206 89
spec 181 5 2870
= 722 0
imp 21209 89
all 21210
imp 21211 89
imp 97 5892
imp 21212 21213
spec 17741 0 17742
spec 21214 5 21215
mp 236 21216 2870
spec 97 5 2870
mp 21183 21217 21218
mp 21207 21208 21219
intro 21220
dne 21221
intro 21222
intro 21223
gen 21224
gen 21225
mp 21202 21203 21226
intro 21227
intro 21228
mp 21190 21191 21229
= 169 620
imp 21231 89
all 21232
imp 21233 89
imp 789 592
imp 21234 21235
all 21236
all 21237
imp 21238 89
all 21239
imp 21240 89
imp 19947 89
all 21242
imp 756 89
all 21244
imp 21245 89
= 780 244
imp 21247 89
all 21248
imp 21249 89
imp 21250 89
imp 242 21251
imp 21252 89
imp 21253 89
all 21254
imp 21255 89
all 21256
spec 393 252 2870
spec 21257 127 21258
spec 21246 5 21259
imp 20012 20937
imp 850 21261
all 21262
all 21263
imp 21264 89
all 21265
imp 21266 89
* 618 252
s 21268
= 169 21269
imp 21270 89
all 21271
imp 21272 89
* 1 21269
+ 21274 17
= 5 21275
imp 21276 89
all 21277
imp 21278 89
imp 21279 89
imp 21273 21280
imp 21281 89
imp 21034 20937
imp 740 21283
all 21284
all 21285
imp 21286 89
imp 21282 21287
imp 21288 89
imp 21289 89
all 21290
= 59 569
imp 21292 89
all 21293
imp 21294 89
imp 2296 21295
imp 302 21296
all 21297
* 620 569
s 21299
= 169 21300
imp 21301 89
all 21302
imp 21303 89
* 1 21300
+ 21305 17
= 5 21306
imp 21307 89
all 21308
imp 21309 89
imp 21310 89
imp 21304 21311
imp 21312 89
= 569 782
imp 21314 89
all 21315
imp 21316 89
imp 21317 89
imp 779 21318
imp 21319 89
= 112 782
imp 21321 89
all 21322
imp 21323 89
imp 21324 89
imp 779 21325
imp 21326 89
imp 21320 21327
imp 1162 21328
all 21329
all 21330
imp 21331 89
imp 21313 21332
imp 21333 89
imp 21334 89
all 21335
imp 21336 89
imp 2296 21337
imp 21298 21338
imp 2230 21339
= 59 576
imp 21341 89
all 21342
imp 21343 89
imp 337 21344
imp 302 21345
all 21346
= 5 20522
imp 21348 89
all 21349
imp 21350 89
imp 21351 89
imp 20521 21352
imp 21353 89
= 576 20005
imp 21355 89
all 21356
imp 21357 89
imp 21358 89
imp 20003 21359
imp 21360 89
= 112 20005
imp 21362 89
all 21363
imp 21364 89
imp 21365 89
imp 20003 21366
imp 21367 89
imp 21361 21368
imp 568 21369
all 21370
all 21371
imp 21372 89
imp 21354 21373
imp 21374 89
imp 21375 89
all 21376
imp 21377 89
imp 8115 21378
imp 21347 21379
imp 1451 21380
all 21381
= 747 578
imp 21383 89
all 21384
imp 21385 89
imp 21386 89
imp 575 21387
imp 21388 89
imp 21389 592
imp 568 21390
all 21391
all 21392
imp 21393 89
imp 564 21394
imp 21395 89
imp 21396 89
all 21397
imp 21398 89
imp 337 21399
imp 557 21400
imp 550 21401
all 21402
all 21403
spec 608 5 2870
spec 21404 112 21405
spec 21382 17 21406
spec 21340 1 21407
mp 417 21408 2870
imp 8141 21295
imp 302 21410
spec 21411 1 2870
mp 302 21412 2870
imp 5714 108
imp 9061 21414
spec 124 112 12233
spec 21415 252 21416
mp 421 21417 2870
mp 8820 21418 2870
mp 8115 21413 21419
intro 21420
intro 21421
gen 21422
mp 428 21409 21423
= 9001 127
imp 21425 89
all 21426
imp 21427 89
imp 17732 108
imp 20152 21429
spec 124 569 12233
spec 21430 112 21431
* 618 576
s 21433
= 7 21434
imp 21435 89
all 21436
imp 21437 89
* 1 21434
+ 21439 5
= 747 21440
imp 21441 89
all 21442
imp 21443 89
imp 21444 89
imp 21438 21445
imp 21446 89
imp 21447 8510
imp 789 8553
all 21449
= 8 1416
imp 21451 89
all 21452
imp 21453 89
imp 20510 21454
all 21455
all 21456
spec 613 569 2870
spec 21457 252 21458
spec 21450 17 21459
spec 21448 1 21460
mp 19947 21461 2870
mp 8141 21432 21462
mp 21428 21463 2870
mp 421 21424 21464
imp 20035 21327
imp 11844 21466
all 21467
all 21468
imp 21469 89
all 21470
imp 21471 89
spec 21470 1 2870
imp 4410 89
= 722 576
imp 21475 89
all 21476
imp 21477 89
= 569 20623
imp 21479 89
all 21480
imp 21481 89
imp 21482 89
imp 20622 21483
imp 21484 89
= 127 20623
imp 21486 89
all 21487
imp 21488 89
imp 21489 89
imp 20622 21490
imp 21491 89
imp 21485 21492
imp 21478 21493
= 252 20005
imp 21495 89
all 21496
imp 21497 89
imp 21498 89
imp 20003 21499
imp 21500 89
imp 21361 21501
imp 1585 21502
all 21503
spec 21504 5 2870
spec 21494 1 21505
mp 740 21506 2870
* 356 1416
s 21508
= 7 21509
imp 21510 89
all 21511
imp 21512 89
* 1 21509
+ 21514 5
= 1469 21515
imp 21516 89
all 21517
imp 21518 89
imp 21519 89
imp 21513 21520
imp 21521 89
imp 21522 21485
imp 21478 21523
imp 20059 21361
imp 1585 21525
all 21526
spec 21527 5 2870
spec 21524 1 21528
mp 740 21529 2870
mp 20012 21530 2870
mp 21034 21507 21531
intro 21532
spec 20154 252 20155
spec 3882 252 3883
mp 850 21535 2870
mp 8845 21534 21536
mp 21474 21537 2870
mp 740 21533 21538
mp 20937 2870 21539
intro 21540
* 6 747
s 21542
= 169 21543
imp 21544 89
all 21545
imp 21546 89
* 1 21543
+ 21548 17
= 127 21549
imp 21550 89
all 21551
imp 21552 89
imp 21553 89
imp 21547 21554
imp 21555 89
subst 961 5 252 2870 7151
* 846 780
s 21558
= 7 21559
imp 21560 89
all 21561
imp 21562 89
* 1 21559
+ 21564 5
= 1416 21565
imp 21566 89
all 21567
imp 21568 89
imp 21569 89
imp 21563 21570
imp 21571 89
* 7280 747
s 21573
= 7 21574
imp 21575 89
all 21576
imp 21577 89
* 1 21574
+ 21579 5
= 127 21580
imp 21581 89
all 21582
imp 21583 89
imp 21584 89
imp 21578 21585
imp 21586 89
= 619 21559
imp 21588 89
all 21589
imp 21590 89
+ 21564 127
= 1416 21592
imp 21593 89
all 21594
imp 21595 89
imp 21596 89
imp 21591 21597
imp 21598 89
* 7280 1416
s 21600
= 1589 21601
imp 21602 89
all 21603
imp 21604 89
* 1 21601
+ 21606 252
= 1469 21607
imp 21608 89
all 21609
imp 21610 89
imp 21611 89
imp 21605 21612
imp 21613 89
= 7 21601
imp 21615 89
all 21616
imp 21617 89
+ 21606 5
= 1469 21619
imp 21620 89
all 21621
imp 21622 89
imp 21623 89
imp 21618 21624
imp 21625 89
imp 21626 5715
imp 21614 21627
* 1414 1469
s 21629
= 169 21630
imp 21631 89
all 21632
imp 21633 89
* 1 21630
+ 21635 17
= 1390 21636
imp 21637 89
all 21638
imp 21639 89
imp 21640 89
imp 21634 21641
imp 21642 89
= 7 21630
imp 21644 89
all 21645
imp 21646 89
+ 21635 5
= 1390 21648
imp 21649 89
all 21650
imp 21651 89
imp 21652 89
imp 21647 21653
imp 21654 89
imp 21655 104
imp 21643 21656
all 21657
* 356 1390
s 21659
= 169 21660
imp 21661 89
all 21662
imp 21663 89
* 1 21660
+ 21665 17
= 1648 21666
imp 21667 89
all 21668
imp 21669 89
imp 21670 89
imp 21664 21671
imp 21672 89
= 7 21660
imp 21674 89
all 21675
imp 21676 89
+ 21665 5
= 1648 21678
imp 21679 89
all 21680
imp 21681 89
imp 21682 89
imp 21677 21683
imp 21684 89
imp 21685 104
imp 21673 21686
all 21687
all 21688
= 2759 519
imp 21690 89
all 21691
imp 21692 89
imp 21693 89
imp 517 21694
imp 21695 89
= 2759 674
imp 21697 89
all 21698
imp 21699 89
imp 21700 89
imp 673 21701
imp 21702 89
imp 21703 104
imp 21696 21704
all 21705
all 21706
all 21707
spec 687 780 2870
spec 21708 747 21709
spec 21689 252 21710
spec 21658 112 21711
spec 21628 1 21712
mp 21599 21713 2870
mp 21572 21714 2870
subst 21587 112 1 21715 2870
intro 21716
* 6 1416
s 21718
= 169 21719
imp 21720 89
all 21721
imp 21722 89
* 1 21719
+ 21724 17
= 1469 21725
imp 21726 89
all 21727
imp 21728 89
imp 21729 89
imp 21723 21730
imp 21731 89
refl 252
law 21733
subst 2601 252 5 21557 21734
subst 21732 5 252 21735 2870
mp 21572 21717 21736
subst 21556 252 5 21557 21737
mp 20937 2870 21738
intro 21739
mp 21474 21541 21740
intro 21741
dne 21742
intro 21743
intro 21744
gen 21745
gen 21746
mp 21264 21473 21747
intro 21748
intro 21749
mp 21286 2870 2870
intro 21751
intro 21752
mp 21288 2870 21753
intro 21754
dne 21755
mp 21286 21750 21756
intro 21757
mp 21282 2870 2870
intro 21759
intro 21760
mp 21288 2870 21761
intro 21762
dne 21763
mp 21282 21758 21764
intro 21765
mp 21289 21766 2870
mp 21472 2870 21767
intro 21768
gen 21769
mp 21291 21465 21770
intro 21771
dne 21772
mp 21267 2870 21773
intro 21774
gen 21775
mp 21243 21260 21776
intro 21777
dne 21778
mp 21241 2870 21779
intro 21780
gen 21781
mp 21155 12572 21782
intro 21783
dne 21784
intro 21785
= 25 168
imp 21787 89
all 21788
imp 21789 89
imp 186 108
imp 21790 21791
spec 124 193 12233
spec 21792 17 21793
spec 102 1 2870
mp 102 21794 21795
mp 480 21796 2870
mp 337 21786 21797
intro 21798
intro 21799
gen 21800
mp 21179 21230 21801
mp 21158 21166 21802
intro 21803
intro 21804
intro 21805
gen 21806
gen 21807
gen 21808
gen 21809
mp 721 21149 21810
intro 21811
+ 527 5
= 21813 252
imp 21814 89
all 21815
imp 21816 89
imp 21817 89
imp 673 21818
imp 21819 89
+ 527 17
= 21821 252
imp 21822 89
all 21823
imp 21824 89
imp 21825 89
imp 517 21826
imp 21827 89
= 722 21269
imp 21829 89
all 21830
imp 21831 89
* 21269 1
+ 21833 112
= 21834 569
imp 21835 89
all 21836
imp 21837 89
imp 21838 89
imp 21832 21839
imp 21840 89
= 7 21269
imp 21842 89
all 21843
imp 21844 89
+ 21833 5
= 21846 569
imp 21847 89
all 21848
imp 21849 89
imp 21850 89
imp 21845 21851
imp 21852 89
imp 21853 1001
imp 21841 21854
* 21300 1
+ 21856 17
= 21857 576
imp 21858 89
all 21859
imp 21860 89
imp 21861 89
imp 21304 21862
imp 21863 89
= 7 21300
imp 21865 89
all 21866
imp 21867 89
+ 21856 5
= 21869 576
imp 21870 89
all 21871
imp 21872 89
imp 21873 89
imp 21868 21874
imp 21875 89
imp 21876 104
imp 21864 21877
all 21878
= 644 747
imp 21880 89
all 21881
imp 21882 89
imp 21883 89
imp 643 21884
imp 21885 89
= 362 747
imp 21887 89
all 21888
imp 21889 89
imp 21890 89
imp 360 21891
imp 21892 89
imp 21893 104
imp 21886 21894
all 21895
all 21896
spec 663 127 2870
spec 21897 237 21898
spec 21879 5 21899
spec 21855 1 21900
+ 21274 5
= 569 21902
imp 21903 89
all 21904
imp 21905 89
imp 21906 89
imp 21845 21907
imp 21908 89
imp 21909 21853
* 571 1
+ 21911 5
= 21912 576
imp 21913 89
all 21914
imp 21915 89
imp 21916 89
imp 575 21917
imp 21918 89
imp 585 21919
all 21920
= 747 244
imp 21922 89
all 21923
imp 21924 89
imp 21925 89
imp 242 21926
imp 21927 89
= 376 747
imp 21929 89
all 21930
imp 21931 89
imp 21932 89
imp 242 21933
imp 21934 89
imp 21928 21935
all 21936
all 21937
spec 668 127 2870
spec 21938 112 21939
spec 21921 17 21940
spec 21910 5 21941
mp 526 21942 2870
mp 21828 21901 21943
spec 21910 1 21941
mp 681 21945 2870
mp 21820 21944 21946
intro 21947
intro 21948
gen 21949
gen 21950
gen 21951
gen 21952
gen 21953
mp 688 21812 21954
intro 21955
mp 242 2870 2870
intro 21957
intro 21958
mp 250 2870 21959
intro 21960
dne 21961
mp 242 2870 21962
mp 248 2870 2870
intro 21964
intro 21965
mp 250 2870 21966
intro 21967
dne 21968
spec 21823 1 2870
* 485 5
+ 21971 17
= 21972 1
subst 5955 127 244 2870 8893
= 21972 42
= 527 518
spec 66 238 2870
spec 21976 1 21977
refl 376
law 21979
subst 21975 375 243 21978 21980
subst 21973 244 127 21974 21981
mp 377 21970 21982
intro 21983
mp 21825 2870 21984
intro 21985
gen 21986
mp 247 21969 21987
intro 21988
dne 21989
mp 380 21963 21990
intro 21991
intro 21992
gen 21993
gen 21994
gen 21995
gen 21996
mp 669 21956 21997
intro 21998
imp 630 89
all 22000
+ 625 17
= 626 22002
= 6196 10021
imp 22004 5973
spec 19159 17 19160
spec 22005 625 22006
+ 17542 127
= 22008 1
* 620 1
+ 22010 112
+ 17542 112
= 22011 22012
spec 8237 1 8238
= 722 620
imp 22015 89
all 22016
imp 22017 89
= 619 846
imp 22019 89
all 22020
imp 22021 89
+ 1182 112
= 22023 569
+ 22010 127
= 22025 569
imp 22026 204
imp 22024 22027
imp 22022 22028
= 1589 7280
imp 22030 89
all 22031
imp 22032 89
+ 1590 127
= 22034 576
* 846 1
+ 22036 252
= 22037 576
imp 22038 204
imp 22035 22039
imp 22033 22040
all 22041
= 1477 1414
imp 22043 89
all 22044
imp 22045 89
+ 7281 252
= 22047 747
* 7280 1
+ 22049 17
= 22050 747
imp 22051 204
imp 22048 22052
imp 22046 22053
all 22054
all 22055
= 619 1478
imp 22057 89
all 22058
imp 22059 89
+ 8063 112
= 22061 780
* 1414 1
+ 22063 17
= 22064 780
imp 22065 204
imp 22062 22066
imp 22060 22067
all 22068
all 22069
all 22070
all 19090
spec 638 252 2870
spec 22072 127 22073
spec 22071 17 22074
spec 22056 112 22075
spec 22042 1 22076
spec 22029 5 22077
mp 22018 22078 2870
mp 630 22079 2870
mp 627 22080 2870
mp 108 22014 22081
= 1589 846
imp 22083 89
all 22084
imp 22085 89
= 22008 569
= 22011 569
imp 22088 337
imp 22087 22089
imp 22086 22090
= 1477 7280
imp 22092 89
all 22093
imp 22094 89
+ 1590 252
= 22096 576
+ 22036 127
= 22098 576
imp 22099 204
imp 22097 22100
imp 22095 22101
all 22102
= 7451 1414
imp 22104 89
all 22105
imp 22106 89
+ 7281 569
= 22108 747
imp 22109 22052
imp 22107 22110
all 22111
all 22112
spec 22071 112 22074
spec 22113 17 22114
spec 22103 5 22115
spec 22091 1 22116
mp 624 22117 2870
mp 627 22118 2870
mp 630 22119 2870
mp 204 22082 22120
subst 961 5 1 22121 7151
subst 1748 1 5 22122 5617
refl 22002
law 22124
subst 22013 5 1 22123 22125
= 1 22023
refl 629
law 22128
subst 22127 629 252 2870 22129
subst 5975 629 22002 22126 22130
subst 22009 252 22002 22131 2870
mp 22003 22007 22132
mp 5939 2870 22133
intro 22134
gen 22135
mp 22001 2870 22136
intro 22137
dne 22138
mp 37 2870 22139
intro 22140
gen 22141
mp 647 2870 22142
intro 22143
dne 22144
intro 22145
mp 655 2870 2870
intro 22147
intro 22148
mp 657 2870 22149
intro 22150
dne 22151
mp 655 22146 22152
intro 22153
mp 360 2870 2870
intro 22155
intro 22156
mp 657 2870 22157
intro 22158
dne 22159
mp 360 22154 22160
intro 22161
mp 658 22162 2870
intro 22163
mp 648 2870 2870
intro 22165
intro 22166
mp 650 2870 22167
intro 22168
dne 22169
mp 648 22164 22170
intro 22171
intro 19474
intro 22173
mp 650 2870 22174
intro 22175
dne 22176
mp 643 22172 22177
intro 22178
mp 651 22179 2870
intro 22180
intro 22181
gen 22182
gen 22183
gen 22184
gen 22185
mp 664 21999 22186
intro 22187
s 22008
+ 22189 1
= 22190 22008
imp 22191 89
all 22192
imp 22193 89
spec 181 626 2870
+ 22023 1
= 22196 22008
imp 22197 89
all 22198
imp 22199 89
= 22190 22023
imp 22201 89
all 22202
imp 22203 89
+ 17895 252
s 22205
+ 22206 1
+ 18849 127
= 22207 22208
imp 22209 89
all 22210
imp 22211 89
+ 22208 1
= 22213 5
imp 22214 89
all 22215
imp 22216 89
= 22207 5
imp 22218 89
all 22219
imp 22220 89
imp 22217 22221
imp 22212 22222
* 7280 127
+ 22224 569
s 22225
+ 22226 1
= 22227 17
imp 22228 89
all 22229
imp 22230 89
= 22227 5
imp 22232 89
all 22233
imp 22234 89
imp 108 22235
imp 22231 22236
all 22237
s 626
spec 125 22239 2870
spec 22238 629 22240
spec 22223 626 22241
+ 17542 620
+ 22243 1
= 22244 22023
imp 22245 89
all 22246
imp 22247 89
= 22190 22243
imp 22249 89
all 22250
imp 22251 89
+ 17895 846
= 22207 22253
imp 22254 89
all 22255
imp 22256 89
+ 22253 1
= 22258 5
imp 22259 89
all 22260
imp 22261 89
imp 22262 22221
imp 22257 22263
+ 625 618
spec 22238 22265 22240
spec 22264 629 22266
+ 17542 618
+ 22268 1
= 22269 22243
imp 22270 89
all 22271
imp 22272 89
= 22190 22268
imp 22274 89
all 22275
imp 22276 89
+ 17895 620
= 22207 22278
imp 22279 89
all 22280
imp 22281 89
+ 22278 1
= 22283 5
imp 22284 89
all 22285
imp 22286 89
imp 22287 22221
imp 22282 22288
+ 625 356
spec 22238 22290 22240
spec 22289 22265 22291
= 22239 22290
= 22189 1
imp 22294 22221
spec 110 22239 2870
spec 22295 22290 22296
= 1 22268
addS 625 112
law 22299
refl 22290
law 22301
subst 22298 22290 22239 22300 22302
mp 22293 22297 22303
mp 22277 22292 22304
+ 17542 1
= 22306 17542
imp 22307 89
all 22308
imp 22309 89
+ 17895 1
= 22311 17895
imp 22312 89
all 22313
imp 22314 89
+ 17895 5
= 22283 22316
imp 22317 89
all 22318
imp 22319 89
imp 6142 22320
imp 22315 22321
+ 22224 1
= 22323 22224
imp 22324 89
all 22325
imp 22326 89
+ 22224 17
+ 22328 1
+ 22224 5
= 22329 22330
imp 22331 89
all 22332
imp 22333 89
imp 108 22334
imp 22327 22335
all 22336
+ 20324 1
= 22338 112
imp 22339 89
all 22340
imp 22341 89
+ 20324 17
+ 22343 1
= 22344 135
imp 22345 89
all 22346
imp 22347 89
imp 108 22348
imp 22342 22349
all 22350
all 22351
spec 144 625 2870
spec 22352 625 22353
spec 22337 356 22354
spec 22322 618 22355
spec 92 625 2870
mp 22310 22356 22357
mp 624 22358 2870
mp 22273 22305 22359
mp 22252 22267 22360
+ 1182 1
= 22362 22023
imp 22363 89
all 22364
imp 22365 89
= 22244 1182
imp 22367 89
all 22368
imp 22369 89
= 22258 18849
imp 22371 89
all 22372
imp 22373 89
= 18850 5
imp 22375 89
all 22376
imp 22377 89
imp 22378 22262
imp 22374 22379
+ 22224 7280
+ 22381 1
= 22382 17
imp 22383 89
all 22384
imp 22385 89
= 22382 5
imp 22387 89
all 22388
imp 22389 89
imp 108 22390
imp 22386 22391
all 22392
spec 125 22265 2870
spec 22393 628 22394
spec 22380 629 22395
* 620 168
+ 22397 1
= 22398 1182
imp 22399 89
all 22400
imp 22401 89
= 22244 22397
imp 22403 89
all 22404
imp 22405 89
* 846 356
= 22258 22407
imp 22408 89
all 22409
imp 22410 89
+ 22407 1
= 22412 5
imp 22413 89
all 22414
imp 22415 89
imp 22416 22262
imp 22411 22417
* 618 6
spec 22393 22419 22394
spec 22418 628 22420
= 22265 22419
= 22243 1
imp 22423 22262
spec 110 22265 2870
spec 22424 22419 22425
= 1 22397
mulS 618 5
law 22428
refl 22419
law 22430
subst 22427 22419 22265 22429 22431
mp 22422 22426 22432
mp 22406 22421 22433
= 22412 1590
imp 22435 89
all 22436
imp 22437 89
imp 5892 22438
imp 17894 22439
= 7451 7280
imp 22441 89
all 22442
imp 22443 89
= 18859 7281
imp 22445 89
all 22446
imp 22447 89
imp 108 22448
imp 22444 22449
all 22450
= 1415 112
imp 22452 89
all 22453
imp 22454 89
* 1414 17
+ 22456 1
= 22457 148
imp 22458 89
all 22459
imp 22460 89
imp 108 22461
imp 22455 22462
all 22463
all 22464
spec 157 618 2870
spec 22465 618 22466
spec 22451 6 22467
spec 22440 1 22468
mp 8442 22469 17928
mp 186 22470 2870
mp 22402 22434 22471
mp 22370 22396 22472
= 629 629
spec 22364 17 2870
mp 22474 22475 22129
intro 22476
mp 22366 22473 22477
mp 22248 22361 22478
mp 22204 22242 22479
= 629 626
= 22023 1
imp 22482 22217
spec 110 629 2870
spec 22483 626 22484
= 1 22008
refl 626
law 22487
subst 22486 626 252 2870 22488
subst 22482 252 626 22489 2870
mp 22481 22485 22490
mp 22200 22480 22491
mp 22194 22195 22492
intro 22493
mp 186 22494 9850
intro 22495
dne 22496
intro 22497
intro 22498
intro 22499
gen 22500
gen 22501
gen 22502
gen 22503
gen 22504
gen 22505
mp 639 22188 22506
intro 22507
imp 1748 89
spec 210 1 2870
spec 209 5 22510
imp 345 337
spec 206 5 2870
spec 22512 1 22513
mp 200 22514 2870
mp 204 22511 22515
imp 1001 121
spec 110 5 2870
spec 22517 1 22518
subst 1748 1 5 2870 5617
mp 104 22519 22520
mp 108 2870 22521
intro 22522
mp 22509 22516 22523
intro 22524
gen 22525
gen 22526
mp 617 22508 22527
intro 22528
+ 5 243
= 22530 127
spec 9059 243 2870
* 5 485
+ 17 22533
= 22534 1
spec 10043 243 10044
subst 22535 244 127 21974 22536
mp 22531 22532 22537
intro 22538
mp 9061 2870 22539
intro 22540
gen 22541
mp 247 21969 22542
intro 22543
dne 22544
intro 22545
gen 22546
gen 22547
gen 22548
gen 22549
mp 614 22529 22550
intro 22551
s 19114
* 22553 1
* 21269 17
s 22555
= 22554 22556
imp 22557 89
all 22558
imp 22559 89
imp 914 22560
all 22561
imp 22562 89
all 22563
imp 204 425
imp 302 22565
all 22566
* 6 569
s 22568
* 22569 1
* 19934 17
s 22571
= 22570 22572
imp 22573 89
all 22574
imp 22575 89
imp 480 22576
all 22577
imp 22578 89
all 22579
imp 22580 89
imp 22567 22581
imp 417 22582
spec 499 17 2870
spec 22583 5 22584
mp 550 22585 2870
mp 557 22586 2870
+ 21274 112
= 5 22588
imp 22589 89
all 22590
imp 22591 89
imp 22592 89
imp 21832 22593
imp 22594 89
imp 756 20937
imp 740 22596
all 22597
all 22598
imp 22599 89
imp 22595 22600
imp 22601 89
imp 22602 89
all 22603
imp 22604 89
s 21971
* 484 252
+ 22607 17
* 22606 22608
+ 252 22609
= 22610 519
imp 22611 89
all 22612
imp 22613 89
imp 22614 89
imp 517 22615
imp 22616 89
* 21300 112
s 22618
* 21299 576
+ 22620 127
* 22619 22621
+ 576 22622
= 22623 578
imp 22624 89
all 22625
imp 22626 89
imp 22627 89
imp 575 22628
imp 22629 89
imp 585 22630
imp 568 22631
all 22632
all 22633
imp 22634 89
imp 22617 22635
imp 22636 89
s 375
* 237 127
+ 22639 5
* 22638 22640
+ 127 22641
spec 22603 22642 2870
= 25 484
imp 22644 89
all 22645
imp 22646 89
imp 121 3881
spec 175 5 2870
spec 22648 237 22649
= 128 484
imp 22651 89
all 22652
imp 22653 89
= 25 127
imp 22655 89
all 22656
imp 22657 89
imp 5714 121
imp 8773 22659
spec 9441 112 9442
spec 22660 237 22661
mp 22658 22662 2870
+ 6159 1
= 22664 484
imp 22665 89
all 22666
imp 22667 89
= 128 6159
imp 22669 89
all 22670
imp 22671 89
= 2244 6170
imp 22673 89
all 22674
imp 22675 89
= 6793 5
imp 22677 89
all 22678
imp 22679 89
imp 22680 5714
imp 22676 22681
= 8821 17
imp 22683 89
all 22684
imp 22685 89
imp 108 8825
imp 22686 22687
all 22688
spec 125 112 2870
spec 22689 6183 22690
spec 22682 237 22691
= 112 6183
imp 5715 5714
spec 110 112 2870
spec 22694 6183 22695
= 1 6159
refl 6183
law 22698
subst 22697 6183 112 6220 22699
mp 22693 22696 22700
mp 22672 22692 22701
= 6793 625
imp 22703 89
all 22704
imp 22705 89
imp 5714 22706
imp 19000 22707
= 289 620
imp 22709 89
all 22710
imp 22711 89
= 6880 1182
imp 22713 89
all 22714
imp 22715 89
imp 108 22716
imp 22712 22717
all 22718
= 6880 148
imp 22720 89
all 22721
imp 22722 89
imp 108 22723
imp 550 22724
all 22725
all 22726
spec 157 51 2870
spec 22727 168 22728
spec 22719 112 22729
spec 22708 112 22730
spec 293 17 2870
mp 11759 22731 22732
mp 6261 22733 6295
mp 22668 22702 22734
mp 22654 22663 22735
mp 22647 22650 22736
mp 517 2870 22737
* 1 22640
+ 22739 127
* 22740 238
+ 22741 5
= 22642 22742
spec 22612 22740 2870
s 527
* 22745 22608
+ 252 22746
* 1 22608
+ 22748 252
* 22749 485
+ 22750 17
= 22747 22751
s 21833
* 21268 569
+ 22754 5
* 22753 22755
+ 569 22756
* 1 22755
+ 22758 569
* 22759 21269
+ 22760 5
= 22757 22761
all 22762
s 21856
* 21299 17
+ 22765 5
* 22764 22766
+ 17 22767
* 1 22766
+ 22769 17
* 22770 21300
+ 22771 5
= 22768 22772
all 22773
all 22774
spec 512 237 2870
spec 22775 127 22776
spec 22763 5 22777
spec 22752 1 22778
mp 22743 22744 22779
intro 22780
mp 22614 22738 22781
intro 22782
mp 22617 2870 22783
= 21911 22622
imp 22785 89
all 22786
imp 22787 89
* 20485 1
= 22789 5
imp 22790 89
all 22791
imp 22792 89
+ 747 5
= 22794 20522
imp 22795 89
all 22796
imp 22797 89
imp 22798 89
imp 20521 22799
imp 22800 89
imp 22793 22801
imp 20529 22802
+ 22754 112
* 22556 22804
= 169 20531
imp 22806 89
all 22807
imp 22808 89
+ 20536 17
= 780 22810
imp 22811 89
all 22812
imp 22813 89
imp 22814 89
imp 22809 22815
imp 22816 89
* 20531 1
= 22818 5
imp 22819 89
all 22820
imp 22821 89
+ 780 5
= 22823 22810
imp 22824 89
all 22825
imp 22826 89
imp 22827 89
imp 22809 22828
imp 22829 89
imp 22822 22830
imp 22817 22831
all 22832
= 169 21042
imp 22834 89
all 22835
imp 22836 89
+ 21047 17
= 1416 22838
imp 22839 89
all 22840
imp 22841 89
imp 22842 89
imp 22837 22843
imp 22844 89
* 21042 1
= 22846 5
imp 22847 89
all 22848
imp 22849 89
+ 1416 5
= 22851 22838
imp 22852 89
all 22853
imp 22854 89
imp 22855 89
imp 22837 22856
imp 22857 89
imp 22850 22858
imp 22845 22859
all 22860
all 22861
= 1469 519
imp 22863 89
all 22864
imp 22865 89
imp 22866 89
imp 517 22867
imp 22868 89
+ 1469 5
= 22870 519
imp 22871 89
all 22872
imp 22873 89
imp 22874 89
imp 517 22875
imp 22876 89
imp 531 22877
imp 22869 22878
all 22879
all 22880
all 22881
spec 545 569 2870
spec 22882 252 22883
spec 22862 5 22884
spec 22833 1 22885
spec 22803 22805 22886
mp 585 22887 2870
= 21911 22619
imp 22889 89
all 22890
imp 22891 89
* 846 576
s 22893
* 22894 127
s 22895
= 22789 22896
imp 22897 89
all 22898
imp 22899 89
* 22896 5
= 22789 22901
imp 22902 89
all 22903
imp 22904 89
imp 22900 22905
= 22818 17
imp 22907 89
all 22908
imp 22909 89
= 22818 69
imp 22911 89
all 22912
imp 22913 89
imp 22910 22914
all 22915
spec 322 22553 2870
spec 22916 22556 22917
spec 22906 22804 22918
* 6 576
s 22920
* 22921 1
= 22922 22896
imp 22923 89
all 22924
imp 22925 89
imp 7484 22926
spec 22927 5 2870
mp 568 22928 2870
mp 22892 22919 22929
mp 22788 22888 22930
intro 22931
intro 22932
gen 22933
gen 22934
mp 22634 22784 22935
intro 22936
mp 22637 22643 22937
intro 22938
mp 22605 2870 22939
intro 22940
gen 22941
mp 22564 22587 22942
intro 22943
dne 22944
intro 22945
intro 22946
intro 22947
gen 22948
gen 22949
gen 22950
gen 22951
mp 609 22552 22952
intro 22953
mp 517 2870 2870
intro 22955
intro 22956
mp 525 2870 22957
intro 22958
dne 22959
mp 517 2870 22960
mp 523 2870 2870
intro 22962
intro 22963
mp 525 2870 22964
intro 22965
dne 22966
+ 569 17
= 22968 22588
imp 22969 89
all 22970
imp 22971 89
= 21833 17
imp 22973 89
all 22974
+ 576 112
+ 21305 127
= 22976 22977
imp 22978 89
all 22979
imp 22980 89
* 8 21269
+ 22982 112
= 22968 22983
spec 22979 8 2870
* 18 21300
+ 22986 127
= 10021 22987
* 5 21269
+ 22989 112
subst 2596 569 22990 2870 14068
* 17 21300
+ 22992 127
+ 22993 1
= 22994 22987
* 21300 5
= 1 22996
refl 21833
law 22998
subst 22997 21833 17 2870 22999
subst 942 17 21833 23000 17439
+ 22993 22996
= 23002 1
* 1 16313
* 5 16313
+ 253 112
+ 23005 23006
+ 5 23007
+ 10376 23008
+ 23004 23009
+ 1 23010
= 1 22987
= 22987 1
+ 23005 253
+ 5 23014
+ 10376 23015
+ 23004 23016
+ 1 23017
+ 23018 112
* 5 16320
* 17 16320
+ 23021 17430
+ 17 23022
+ 1088 23023
+ 23020 23024
+ 5 23025
+ 23026 127
= 23027 1
+ 23017 112
+ 1 23029
+ 23025 127
+ 5 23031
= 23032 8
= 23031 1
+ 23016 112
+ 23004 23035
+ 23024 127
+ 23020 23037
+ 23020 1
= 23038 23039
= 23037 1
+ 23015 112
+ 10376 23042
+ 23023 127
+ 1088 23044
= 23045 10359
= 23044 1
+ 23014 112
+ 5 23048
+ 23022 127
+ 17 23050
= 23051 25
+ 23022 1
+ 17430 1
+ 23021 23054
= 23053 23055
* 112 16444
+ 23057 5
+ 23058 1
+ 23057 8
= 23059 23060
all 23061
spec 23 23005 2870
spec 23062 253 23063
spec 23056 112 23064
refl 23049
law 23066
subst 23052 23048 23007 23065 23067
+ 23023 1
+ 17 23053
= 23069 23070
+ 112 8
= 159 23072
all 23073
spec 23 5 2870
spec 23074 23014 23075
spec 23071 112 23076
subst 23047 23049 23008 23068 23077
refl 23043
law 23079
subst 23046 23042 23008 23078 23080
+ 23024 1
+ 1088 23069
= 23082 23083
spec 16061 23015 16062
spec 23084 112 23085
subst 23041 23043 23009 23081 23086
refl 23036
law 23088
subst 23040 23035 23009 23087 23089
+ 23025 1
+ 23020 23082
= 23091 23092
* 17 16444
+ 23094 5
+ 23095 1
+ 23094 8
= 23096 23097
all 23098
spec 23 23004 2870
spec 23099 23016 23100
spec 23093 112 23101
subst 23034 23036 23010 23090 23102
refl 23030
law 23104
subst 23033 23029 23010 23103 23105
+ 23026 1
+ 5 23091
= 23107 23108
spec 22 23017 2910
spec 23109 112 23110
subst 23028 23030 23011 23106 23111
= 22987 6196
= 22986 1
+ 16313 252
+ 51 23115
* 13 23116
+ 5 17
+ 16320 569
+ 51 23119
* 23118 23120
= 23121 1
+ 23004 10376
+ 1 23123
+ 23124 23015
+ 23020 1088
+ 5 23126
+ 23127 23023
= 23128 1
+ 23123 23015
+ 1 23130
+ 23126 23023
+ 5 23132
= 23133 8
+ 23126 1
+ 23020 10359
= 23135 23136
spec 23099 10376 23100
spec 23137 23015 23138
refl 23131
law 23140
subst 23134 23130 23017 23139 23141
+ 23127 1
+ 5 23135
= 23143 23144
spec 22 23123 2910
spec 23145 23015 23146
subst 23129 23131 23018 23142 23147
* 1 23116
* 5 23116
+ 23149 23150
* 5 23120
* 17 23120
+ 23152 23153
= 23154 1
+ 23124 23150
+ 23127 23153
= 23157 23143
= 23153 1
* 5 51
* 5 23115
+ 23160 23161
* 17 23119
+ 8294 23163
= 23164 1
+ 5 23161
+ 17 23163
= 23167 25
+ 16320 1
* 17 23169
+ 23021 70
= 23170 23171
* 112 8
+ 148 311
= 23173 23174
all 23175
spec 74 5 2870
spec 23176 16313 23177
spec 23172 252 23178
refl 23166
law 23180
subst 23168 23161 23014 23179 23181
+ 1 23163
= 23164 23183
refl 23162
law 23185
subst 23184 23160 5 16706 23186
subst 23165 23166 23015 23182 23187
* 17 289
+ 8294 70
= 23189 23190
spec 23176 51 23177
spec 23191 23115 23192
subst 23159 23162 23015 23188 23193
refl 23156
law 23195
subst 23158 23150 23015 23194 23196
+ 1 23153
= 23154 23198
= 23152 1
* 1 23115
+ 52 23201
* 5 23119
+ 23160 23203
= 23204 1
+ 1 23201
+ 5 23203
= 23207 8
* 5 23169
+ 23020 59
= 23209 23210
spec 74 1 2870
spec 73 16313 23212
spec 23211 252 23213
refl 23206
law 23215
subst 23208 23201 23123 23214 23216
+ 1 23203
= 23204 23218
spec 53 1 2870
refl 23202
law 23221
subst 23219 52 1 23220 23222
subst 23205 23206 23124 23217 23223
* 5 289
+ 23160 59
= 23225 23226
spec 73 51 23212
spec 23227 23115 23228
subst 23200 23202 23124 23224 23229
refl 23151
law 23231
subst 23199 23149 23124 23230 23232
subst 23155 23156 23125 23197 23233
* 23118 1
+ 59 70
= 23235 23236
spec 80 1 2870
spec 79 5 23238
spec 23237 23116 23239
subst 23122 23151 23125 23234 23240
subst 23122 23125 23018 23148 23241
* 13 21269
* 23118 21300
= 23244 23235
= 21300 1
+ 23115 51
+ 23119 51
= 23248 1
+ 51 252
+ 16313 23250
+ 16320 289
+ 51 23169
= 23252 23253
+ 16444 8
+ 16444 1
+ 5 23256
= 23255 23257
all 23258
spec 34 16313 2870
spec 23259 51 23260
spec 23254 252 23261
+ 16313 17015
+ 569 51
+ 16320 23264
= 23265 23169
spec 16205 51 16206
refl 23263
law 23268
subst 23266 17015 23250 23267 23269
+ 23119 1
+ 16320 8821
= 23271 23272
+ 16444 5
+ 23274 1
= 23275 23255
all 23276
spec 23 16313 2870
spec 23277 252 23278
spec 23273 51 23279
subst 23249 23263 23251 23270 23280
subst 23249 23251 23116 23262 23281
s 23115
= 1 23248
+ 23115 0
s 23285
+ 23119 0
s 23287
= 23288 193
add0 23115
law 23290
refl 23286
law 23292
subst 23289 23285 23115 23291 23293
addS 23115 0
law 23295
subst 23249 23286 23283 23294 23296
refl 23247
law 23298
subst 23284 23247 23283 23297 23299
= 21300 193
= 21299 1
* 17002 252
* 23250 569
= 23304 1
+ 252 16313
spec 16205 16313 16206
+ 6170 16313
+ 6241 16320
+ 1 16320
= 23309 23310
refl 23308
law 23312
subst 23311 6170 252 7103 23313
* 23250 1
+ 55 10820
= 23315 23316
spec 2945 127 2946
spec 23317 252 23318
subst 23305 23308 23306 23314 23319
subst 23305 23306 23115 23307 23320
= 21299 16035
= 620 1
= 1 17015
= 17015 1
= 16631 193
refl 6206
law 23327
subst 23326 6205 127 7138 23328
addS 127 0
law 23330
subst 23325 6206 618 23329 23331
refl 6200
law 23333
subst 23324 6200 618 23332 23334
subst 23323 6200 17002 17018 23335
refl 21268
law 23337
subst 23322 618 17002 23336 23338
subst 23302 23303 23115 23321 23339
refl 21269
law 23341
subst 23301 21268 23115 23340 23342
subst 23246 23283 23247 23300 23343
subst 23246 23247 23116 23282 23344
refl 23243
law 23346
subst 23245 21269 23116 23345 23347
= 22986 21305
spec 10043 1 10044
refl 22982
law 23351
subst 23349 8 13 23350 23352
subst 23114 23243 23117 23348 23353
subst 23114 23117 23018 23242 23354
refl 22983
law 23356
subst 23113 22982 23018 23355 23357
subst 23013 23019 23011 23112 23358
subst 23012 22983 23011 23359 23357
+ 23008 23124
+ 17430 127
+ 23021 23362
+ 17 23363
+ 23364 23127
= 23365 1
+ 10376 23007
+ 23004 23367
+ 1 23368
+ 5 23369
+ 1088 23363
+ 23020 23371
+ 5 23372
+ 17 23373
= 23374 1
+ 5 23368
+ 1 23376
+ 17 23372
+ 5 23378
= 23379 8
= 23378 1
+ 5 23367
+ 23004 23382
+ 17 23371
+ 23020 23384
= 23385 23039
+ 17 10359
= 23387 16056
+ 5 113
= 23072 23389
all 23390
spec 34 5 2870
spec 23391 10376 23392
spec 23388 23007 23393
refl 23383
law 23395
subst 23386 23382 23009 23394 23396
+ 17 23039
+ 23020 25
= 23398 23399
spec 23391 23004 23392
spec 23400 23367 23401
subst 23381 23383 23010 23397 23402
refl 23377
law 23404
subst 23380 23376 23010 23403 23405
spec 23391 1 23392
spec 32 23368 23407
subst 23375 23377 23011 23406 23408
+ 23007 23124
+ 5 23410
+ 23363 23127
+ 17 23412
= 23413 25
= 23412 1
+ 10376 23006
+ 23004 23416
+ 1 23417
+ 23005 23418
+ 1088 23362
+ 23020 23420
+ 5 23421
+ 23021 23422
= 23423 1
+ 23005 23417
+ 1 23425
+ 23021 23421
+ 5 23427
= 23428 8
= 23427 1
+ 23005 23416
+ 23004 23431
+ 23021 23420
+ 23020 23433
= 23434 23039
+ 23021 10359
+ 23021 1
+ 1088 23437
= 23436 23438
+ 23057 1
+ 5 23440
= 23060 23441
all 23442
spec 34 23005 2870
spec 23443 10376 23444
spec 23439 23006 23445
refl 23432
law 23447
subst 23435 23431 23367 23446 23448
+ 23021 23039
+ 23020 23437
= 23450 23451
spec 23443 23004 23444
spec 23452 23416 23453
subst 23430 23432 23368 23449 23454
refl 23426
law 23456
subst 23429 23425 23368 23455 23457
+ 23021 8
+ 5 23437
= 23459 23460
spec 23443 1 23444
spec 23461 23417 23462
subst 23424 23426 23369 23458 23463
+ 23006 23124
+ 23005 23465
+ 23362 23127
+ 23021 23467
= 23468 23437
= 23467 1
+ 10376 112
+ 23004 23471
+ 1 23472
+ 253 23473
+ 1088 127
+ 23020 23475
+ 5 23476
+ 17430 23477
= 23478 1
+ 253 23472
+ 1 23480
+ 17430 23476
+ 5 23482
= 23483 8
= 23482 1
+ 253 23471
+ 23004 23486
+ 17430 23475
+ 23020 23488
= 23489 23039
+ 17430 10359
+ 1088 23054
= 23491 23492
+ 12042 8
+ 12042 1
+ 5 23495
= 23494 23496
all 23497
spec 34 253 2870
spec 23498 10376 23499
spec 23493 112 23500
refl 23487
law 23502
subst 23490 23486 23416 23501 23503
+ 17430 23039
+ 23020 23054
= 23505 23506
spec 23498 23004 23499
spec 23507 23471 23508
subst 23485 23487 23417 23504 23509
refl 23481
law 23511
subst 23484 23480 23417 23510 23512
+ 17430 8
+ 5 23054
= 23514 23515
spec 23498 1 23499
spec 23516 23472 23517
subst 23479 23481 23418 23513 23518
+ 112 23124
+ 253 23520
+ 127 23127
+ 17430 23522
= 23523 23054
= 23522 1
+ 112 23123
+ 1 23526
+ 127 23126
+ 5 23528
= 23529 8
= 23528 1
+ 112 10376
+ 23004 23532
+ 127 1088
+ 23020 23534
= 23535 23039
spec 6197 10376 6198
refl 23533
law 23538
subst 23536 23532 23471 23537 23539
+ 127 23039
+ 23020 128
= 23541 23542
+ 252 8
+ 5 2244
= 23544 23545
all 23546
spec 34 112 2870
spec 23547 23004 23548
spec 23543 10376 23549
subst 23531 23533 23472 23540 23550
refl 23527
law 23552
subst 23530 23526 23472 23551 23553
spec 23547 1 23548
spec 17009 23123 23555
subst 23525 23527 23473 23554 23556
refl 23521
law 23558
subst 23524 23520 23473 23557 23559
+ 23362 1
+ 17430 128
= 23561 23562
+ 12042 5
+ 23564 1
= 23565 23494
all 23566
spec 23 253 2870
spec 23567 112 23568
spec 23563 23124 23569
subst 23470 23521 23474 23560 23570
subst 23470 23474 23418 23519 23571
refl 23466
law 23573
subst 23469 23465 23418 23572 23574
+ 23363 1
+ 23021 23561
= 23576 23577
spec 23062 23006 23063
spec 23578 23124 23579
subst 23415 23466 23419 23575 23580
subst 23415 23419 23369 23464 23581
refl 23411
law 23583
subst 23414 23410 23369 23582 23584
+ 23364 1
+ 17 23576
= 23586 23587
spec 23074 23007 23075
spec 23588 23124 23589
subst 23366 23411 23370 23585 23590
subst 23366 23370 23011 23409 23591
+ 23008 21833
+ 23364 22996
= 23594 23586
= 22996 1
* 23116 1
* 23120 5
= 23598 1
* 23115 1
+ 55 23600
* 23119 5
+ 218 23602
= 23603 1
+ 1 23600
+ 5 23602
= 23606 8
= 23602 1
* 16313 1
+ 23609 10820
* 16320 5
+ 23611 15534
= 23612 1
+ 23004 10820
+ 23020 15534
= 23615 23039
refl 23614
law 23617
subst 23616 10820 10376 16038 23618
= 23612 16218
= 23611 1
* 127 10376
* 252 1088
= 23623 1
* 15715 252
* 253 1
* 5 10820
= 23626 23627
spec 85 127 16891
spec 23628 252 23629
* 7942 252
* 8701 569
= 23632 16035
spec 16425 1 16426
refl 23631
law 23635
subst 23633 7942 15715 23634 23636
= 1 23632
spec 16489 1 16490
spec 16904 252 23639
subst 23638 23631 23622 23640 23636
subst 23624 23631 23625 23637 23641
subst 23624 23625 23004 23630 23642
* 127 10820
* 252 15534
= 23645 10820
refl 23644
law 23647
subst 23646 10820 10376 16038 23648
spec 16504 1 16505
subst 23621 23644 23622 23649 23650
subst 23621 23622 23004 23643 23651
refl 23610
law 23653
subst 23620 23609 23004 23652 23654
subst 23613 23614 23123 23619 23655
* 23119 1
+ 16502 16034
= 23657 23658
* 23274 1
* 16444 1
+ 23661 59
= 23660 23662
all 23663
spec 80 16313 2870
spec 23664 252 23665
spec 23659 1 23666
subst 23608 23610 23123 23656 23667
refl 23605
law 23669
subst 23607 23600 23123 23668 23670
+ 1 23602
= 23603 23672
refl 23601
law 23674
subst 23673 55 1 2930 23675
subst 23604 23605 23124 23671 23676
* 23120 1
+ 55 23657
= 23678 23679
spec 2945 23115 2946
spec 23680 1 23681
subst 23599 23601 23124 23677 23682
= 22996 64
subst 23684 21269 23116 23345 22999
subst 23596 23597 23124 23683 23685
refl 23593
law 23687
subst 23595 21833 23124 23686 23688
+ 1 22996
= 23002 23690
= 22993 1
= 22993 6196
= 22992 1
= 22992 70
refl 22989
law 23696
subst 23695 21269 23116 23345 23697
subst 23694 23150 23015 23194 23698
refl 22990
law 23700
subst 23693 22989 23015 23699 23701
subst 23692 23042 23008 23078 23702
+ 22990 21833
refl 23704
law 23705
subst 23691 22990 23008 23703 23706
subst 23003 23593 23361 23689 23707
subst 23003 23361 23011 23592 23708
subst 23003 23011 22983 23360 23709
subst 22995 21833 17 23001 23710
subst 22988 22990 569 22991 23711
mp 22984 22985 23712
intro 23713
mp 22981 2870 23714
intro 23715
gen 23716
mp 22975 2870 23717
intro 23718
dne 23719
mp 22972 2870 23720
intro 23721
gen 23722
mp 522 22967 23723
intro 23724
dne 23725
mp 536 22961 23726
intro 23727
intro 23728
intro 23729
gen 23730
gen 23731
gen 23732
gen 23733
gen 23734
mp 546 22954 23735
intro 23736
* 723 985
+ 112 23738
= 23739 1
* 1 1921
* 1 9919
* 112 112
* 17 23743
* 1 23744
+ 17 9919
+ 5 23746
+ 23745 23747
+ 23742 23748
+ 23741 23749
+ 64 23750
* 5 985
+ 23752 112
* 23753 618
+ 23754 17
= 1 23755
= 23755 1
+ 23745 23746
+ 23742 23758
+ 23741 23759
+ 64 23760
+ 23761 5
* 5 16346
* 5 12688
* 127 127
* 112 23765
* 5 23766
+ 112 12688
+ 23767 23768
+ 23764 23769
+ 23763 23770
+ 2139 23771
+ 23772 17
= 23773 1
+ 23760 5
+ 64 23775
+ 23771 17
+ 2139 23777
= 23778 9918
= 23777 1
+ 23759 5
+ 23741 23781
+ 23770 17
+ 23763 23783
+ 23763 1
= 23784 23785
= 23783 1
+ 23758 5
+ 23742 23788
+ 23769 17
+ 23764 23790
+ 23764 1
= 23791 23792
= 23790 1
+ 23746 5
+ 23745 23795
+ 23768 17
+ 23767 23797
+ 23767 1
= 23798 23799
= 23797 1
+ 5 9919
+ 17 23802
+ 112 25
+ 17 113
= 23804 23805
spec 17010 5 17011
spec 23806 9919 23807
+ 9919 5
+ 17 23809
+ 12688 17
+ 112 23811
= 23812 113
+ 1 12688
= 15048 23814
spec 15 9919 2870
spec 23815 5 23816
refl 23810
law 23818
subst 23813 23809 23802 23817 23819
+ 23768 1
+ 112 15048
= 23821 23822
spec 17027 9919 17028
spec 23823 5 23824
subst 23801 23810 23803 23820 23825
subst 23801 23803 23747 23808 23826
refl 23796
law 23828
subst 23800 23795 23747 23827 23829
+ 23769 1
+ 23767 23821
= 23831 23832
* 252 252
* 127 23834
* 17 23835
+ 23836 5
+ 23837 1
+ 23836 8
= 23838 23839
all 23840
spec 23 23745 2870
spec 23841 23746 23842
spec 23833 5 23843
subst 23794 23796 23748 23830 23844
refl 23789
law 23846
subst 23793 23788 23748 23845 23847
+ 23770 1
+ 23764 23831
= 23849 23850
+ 16325 1
+ 16314 8
= 23852 23853
all 23854
spec 23 23742 2870
spec 23855 23758 23856
spec 23851 5 23857
subst 23787 23789 23749 23848 23858
refl 23782
law 23860
subst 23786 23781 23749 23859 23861
+ 23771 1
+ 23763 23849
= 23863 23864
* 17 854
+ 23866 5
+ 23867 1
+ 23866 8
= 23868 23869
all 23870
spec 23 23741 2870
spec 23871 23759 23872
spec 23865 5 23873
subst 23780 23782 23750 23862 23874
refl 23776
law 23876
subst 23779 23775 23750 23875 23877
+ 23772 1
+ 2139 23863
= 23879 23880
+ 23809 1
+ 9919 8
= 23882 23883
all 23884
spec 23 64 2870
spec 23885 23760 23886
spec 23881 5 23887
subst 23774 23776 23751 23878 23888
= 23755 42
= 23754 1
+ 23742 17
+ 64 23892
* 23893 6192
+ 23764 112
+ 2139 23895
* 23896 17002
= 23897 1
+ 64 23741
+ 23899 23759
+ 2139 23763
+ 23901 1
+ 2139 23785
= 23902 23903
spec 23885 23741 23886
spec 23904 23759 23905
* 64 6192
* 23892 6192
+ 23907 23908
* 2139 17002
* 23895 17002
+ 23910 23911
= 23912 1
+ 23899 23908
+ 23901 23911
= 23915 23902
= 23911 1
+ 23742 23745
+ 23918 23746
+ 23764 23767
+ 23920 1
+ 23764 23799
= 23921 23922
spec 23855 23745 23856
spec 23923 23746 23924
* 23742 6192
* 17 6192
+ 23926 23927
* 23764 17002
* 112 17002
+ 23929 23930
= 23931 1
+ 23918 23927
+ 23920 23930
= 23934 23921
= 23930 1
+ 8294 9919
+ 8296 12688
= 23938 23814
refl 23937
law 23940
subst 23939 8294 17 8302 23941
spec 8314 112 8320
subst 23936 23937 23746 23942 23943
refl 23933
law 23945
subst 23935 23927 23746 23944 23946
+ 1 23930
= 23931 23948
= 23929 1
* 23742 51
* 23742 112
+ 23951 23952
* 23764 51
* 23764 127
+ 23954 23955
= 23956 1
+ 23742 23952
+ 23764 23955
= 23959 23792
= 23955 1
* 9919 112
* 1 23962
* 12688 127
* 5 23964
= 23965 59
* 12688 1
* 112 7942
= 23967 23968
spec 16375 112 16376
spec 23969 112 23970
refl 23963
law 23972
subst 23966 23962 23744 23971 23973
* 23764 1
* 5 23967
= 23975 23976
spec 85 9919 16891
spec 23977 112 23978
subst 23961 23963 23745 23974 23979
refl 23958
law 23981
subst 23960 23952 23745 23980 23982
+ 1 23955
= 23956 23984
spec 53 23742 2870
refl 23953
law 23987
subst 23985 23951 23742 23986 23988
subst 23957 23958 23918 23983 23989
* 23764 289
+ 23954 23975
= 23991 23992
* 16314 8
* 16314 5
* 16314 1
+ 23995 23996
= 23994 23997
all 23998
spec 74 23742 2870
spec 23999 51 24000
spec 23993 112 24001
subst 23950 23953 23918 23990 24002
refl 23928
law 24004
subst 23949 23926 23918 24003 24005
subst 23932 23933 23919 23947 24006
* 23895 1
+ 23975 311
= 24008 24009
* 16325 1
+ 23996 59
= 24011 24012
all 24013
spec 80 23742 2870
spec 24014 17 24015
spec 24010 6192 24016
subst 23917 23928 23919 24007 24017
subst 23917 23919 23759 23925 24018
refl 23914
law 24020
subst 23916 23908 23759 24019 24021
+ 1 23911
= 23912 24023
= 23910 1
* 64 51
* 64 112
+ 24026 24027
* 2139 51
* 2139 127
+ 24029 24030
= 24031 1
+ 64 24027
+ 2139 24030
= 24034 9918
* 2139 1
* 5 70
= 24036 24037
spec 85 5 16891
spec 24038 112 24039
refl 24033
law 24041
subst 24035 24027 23741 24040 24042
+ 1 24030
= 24031 24044
spec 53 64 2870
refl 24028
law 24047
subst 24045 24026 64 24046 24048
subst 24032 24033 23899 24043 24049
* 2139 289
+ 24029 24036
= 24051 24052
* 9919 8
* 9919 5
* 9919 1
+ 24055 24056
= 24054 24057
all 24058
spec 74 64 2870
spec 24059 51 24060
spec 24053 112 24061
subst 24025 24028 23899 24050 24062
refl 23909
law 24064
subst 24024 23907 23899 24063 24065
subst 23913 23914 23900 24022 24066
* 23896 1
+ 24036 24008
= 24068 24069
* 23809 1
+ 24056 59
= 24071 24072
all 24073
spec 80 64 2870
spec 24074 23892 24075
spec 24070 6192 24076
subst 23898 23909 23900 24067 24077
subst 23898 23900 23761 23906 24078
* 23893 356
* 23896 618
= 24081 24068
refl 24080
law 24083
subst 24082 356 6192 6227 24084
* 1 618
= 23754 24086
= 23753 1
+ 64 23742
+ 24089 17
+ 2139 23764
+ 24091 1
+ 2139 23792
= 24092 24093
spec 23885 23742 23886
spec 24094 17 24095
= 23753 10021
= 23752 1
* 1 23802
* 5 25
+ 2139 59
= 24100 24101
spec 73 5 23212
spec 24102 9919 24103
= 23752 59
= 985 1
= 985 42
spec 16895 17 16896
refl 502
law 24109
subst 24107 406 9919 24108 24110
subst 24106 23809 23802 23817 24111
refl 505
law 24113
subst 24105 502 23802 24112 24114
subst 24098 24099 24089 24104 24115
refl 506
law 24117
subst 24097 505 24089 24116 24118
subst 24088 24090 23893 24096 24119
refl 507
law 24121
subst 24087 506 23893 24120 24122
subst 23891 24080 23894 24085 24123
subst 23891 23894 23761 24079 24124
refl 508
law 24126
subst 23890 507 23761 24125 24127
subst 23757 23762 23751 23889 24128
subst 23756 508 23751 24129 24127
+ 23745 23802
+ 23742 24131
+ 23741 24132
+ 64 24133
+ 17 24134
+ 17 12688
+ 23767 24136
+ 23764 24137
+ 23763 24138
+ 2139 24139
+ 112 24140
= 24141 1
+ 17 24133
+ 64 24143
+ 112 24139
+ 2139 24145
= 24146 9918
= 24145 1
+ 17 24132
+ 23741 24149
+ 112 24138
+ 23763 24151
= 24152 23785
= 24151 1
+ 17 24131
+ 23742 24155
+ 112 24137
+ 23764 24157
= 24158 23792
= 24157 1
+ 23745 23803
+ 112 24136
+ 23767 24162
= 24163 23799
refl 24161
law 24165
subst 24164 23803 23747 23808 24166
+ 112 23799
+ 23767 113
= 24168 24169
spec 17010 23745 17011
spec 24170 23802 24171
subst 24160 24161 23748 24167 24172
refl 24156
law 24174
subst 24159 24155 23748 24173 24175
+ 112 23792
+ 23764 113
= 24177 24178
spec 17010 23742 17011
spec 24179 24131 24180
subst 24154 24156 23749 24176 24181
refl 24150
law 24183
subst 24153 24149 23749 24182 24184
+ 112 23785
+ 23763 113
= 24186 24187
spec 17010 23741 17011
spec 24188 24132 24189
subst 24148 24150 23750 24185 24190
refl 24144
law 24192
subst 24147 24143 23750 24191 24193
+ 112 9918
+ 2139 113
= 24195 24196
spec 17010 64 17011
spec 24197 24133 24198
subst 24142 24144 23751 24194 24199
= 23739 113
= 23738 1
+ 1 1209
+ 51 24203
* 24204 23802
+ 5 1969
+ 51 24206
* 24207 24136
= 24208 1
+ 23741 23918
+ 64 24210
+ 23802 24211
+ 23763 23920
+ 2139 24213
+ 24136 24214
= 24215 1
+ 23745 9919
+ 23742 24217
+ 23741 24218
+ 64 24219
+ 5 24220
+ 23767 12688
+ 23764 24222
+ 23763 24223
+ 2139 24224
+ 17 24225
= 24226 1
+ 5 24219
+ 64 24228
+ 17 24224
+ 2139 24230
= 24231 9918
= 24230 1
+ 5 24218
+ 23741 24234
+ 17 24223
+ 23763 24236
= 24237 23785
= 24236 1
+ 5 24217
+ 23742 24240
+ 17 24222
+ 23764 24242
= 24243 23792
+ 17 23799
+ 23767 25
= 24245 24246
spec 23391 23745 23392
spec 24247 9919 24248
refl 24241
law 24250
subst 24244 24240 24131 24249 24251
+ 17 23792
+ 23764 25
= 24253 24254
spec 23391 23742 23392
spec 24255 24217 24256
subst 24239 24241 24132 24252 24257
refl 24235
law 24259
subst 24238 24234 24132 24258 24260
+ 17 23785
+ 23763 25
= 24262 24263
spec 23391 23741 23392
spec 24264 24218 24265
subst 24233 24235 24133 24261 24266
refl 24229
law 24268
subst 24232 24228 24133 24267 24269
+ 17 9918
+ 2139 25
= 24271 24272
spec 23391 64 23392
spec 24273 24219 24274
subst 24227 24229 24134 24270 24275
+ 9919 24211
+ 5 24277
+ 12688 24214
+ 17 24279
= 24280 25
= 24279 1
+ 9919 24210
+ 64 24283
+ 12688 24213
+ 2139 24285
= 24286 9918
= 24285 1
+ 9919 23918
+ 23741 24289
+ 12688 23920
+ 23763 24291
= 24292 23785
= 24291 1
+ 9919 23745
+ 23742 24295
+ 12688 23767
+ 23764 24297
= 24298 23792
spec 23815 23745 23816
refl 24296
law 24301
subst 24299 24295 24217 24300 24302
+ 12688 23792
+ 23764 15048
= 24304 24305
+ 16313 8
+ 16313 1
+ 5 24308
= 24307 24309
all 24310
spec 34 9919 2870
spec 24311 23742 24312
spec 24306 23745 24313
subst 24294 24296 24218 24303 24314
refl 24290
law 24316
subst 24293 24289 24218 24315 24317
+ 12688 23785
+ 23763 15048
= 24319 24320
spec 24311 23741 24312
spec 24321 23918 24322
subst 24288 24290 24219 24318 24323
refl 24284
law 24325
subst 24287 24283 24219 24324 24326
+ 12688 9918
+ 2139 15048
= 24328 24329
spec 24311 64 24312
spec 24330 24210 24331
subst 24282 24284 24220 24327 24332
refl 24278
law 24334
subst 24281 24277 24220 24333 24335
+ 24136 1
+ 17 15048
= 24337 24338
spec 23074 9919 23075
spec 24339 24211 24340
subst 24216 24278 24221 24336 24341
subst 24216 24221 24134 24276 24342
* 51 23802
* 24203 23802
+ 24344 24345
* 51 24136
* 24206 24136
+ 24347 24348
= 24349 1
+ 23802 24345
+ 24136 24348
= 24352 24337
= 24348 1
+ 23741 23745
+ 24089 24355
+ 23763 23767
+ 24091 24357
= 24358 1
+ 23742 24355
+ 64 24360
+ 23764 24357
+ 2139 24362
= 24363 9918
+ 23764 23785
+ 23763 23792
= 24365 24366
+ 16314 1
+ 5 24368
= 23853 24369
all 24370
spec 34 23742 2870
spec 24371 23741 24372
spec 24367 23745 24373
refl 24361
law 24375
subst 24364 24360 24210 24374 24376
spec 24094 24355 24095
subst 24359 24361 24211 24377 24378
* 1209 23802
+ 24099 24380
* 5 24136
* 1969 24136
+ 24382 24383
= 24384 1
+ 24089 24380
+ 24091 24383
= 24387 24092
= 24383 1
* 1209 5
* 1209 9919
+ 24390 24391
* 1969 17
* 1969 12688
+ 24393 24394
= 24395 1
+ 23741 24391
+ 23763 24394
= 24398 23785
= 24394 1
* 112 9919
* 1 24401
* 127 12688
* 5 24403
= 24404 59
= 24403 1
* 406 112
* 984 127
= 24408 15715
refl 24407
law 24410
subst 24409 406 9919 24108 24411
= 1 24408
* 984 1
* 127 311
= 24414 24415
spec 16905 17 16906
spec 24416 112 24417
subst 24413 24407 24401 24418 24411
subst 24406 24407 23962 24412 24419
subst 24406 23962 23744 23971 24420
refl 24402
law 24422
subst 24405 24401 23744 24421 24423
spec 16890 9919 16892
subst 24400 24402 23745 24424 24425
refl 24397
law 24427
subst 24399 24391 23745 24426 24428
+ 1 24394
= 24395 24430
= 24393 1
* 1 148
* 5 146
= 24434 59
refl 24433
law 24436
subst 24435 148 1921 18668 24437
spec 16890 5 16892
subst 24432 24433 23741 24438 24439
refl 24392
law 24441
subst 24431 24390 23741 24440 24442
subst 24396 24397 24355 24429 24443
* 1969 25
+ 24393 16888
= 24445 24446
* 11941 8
* 11941 5
* 11941 1
+ 24449 24450
= 24448 24451
all 24452
spec 74 1209 2870
spec 24453 5 24454
spec 24447 9919 24455
subst 24389 24392 24355 24444 24456
refl 24386
law 24458
subst 24388 24380 24355 24457 24459
+ 1 24383
= 24384 24461
refl 24381
law 24463
subst 24462 24099 24089 24104 24464
subst 24385 24386 24356 24460 24465
* 24206 1
+ 59 16888
= 24467 24468
spec 79 1209 23238
spec 24469 23802 24470
subst 24354 24381 24356 24466 24471
subst 24354 24356 24211 24379 24472
refl 24351
law 24474
subst 24353 24345 24211 24473 24475
+ 1 24348
= 24349 24477
= 24347 1
* 51 9919
+ 218 24480
* 51 12688
+ 6269 24482
= 24483 1
+ 5 24480
+ 17 24482
= 24486 25
spec 56 9919 2870
refl 24485
law 24489
subst 24487 24480 9919 24488 24490
+ 1 24482
= 24483 24492
refl 24481
law 24494
subst 24493 218 5 12652 24495
subst 24484 24485 23802 24491 24496
* 51 25
+ 6269 55
= 24498 24499
* 51 8
+ 218 55
= 24501 24502
all 24503
spec 74 51 2870
spec 24504 5 24505
spec 24500 9919 24506
subst 24479 24481 23802 24497 24507
refl 24346
law 24509
subst 24478 24344 23802 24508 24510
subst 24350 24351 24212 24476 24511
* 24207 1
+ 55 24467
= 24513 24514
spec 2945 24203 2946
spec 24515 23802 24516
subst 24209 24346 24212 24512 24517
subst 24209 24212 24134 24343 24518
* 24204 502
* 24207 985
= 24521 24513
refl 24520
law 24523
subst 24522 502 23802 24112 24524
* 1 985
= 23738 24526
= 723 1
+ 24203 51
+ 24206 51
= 24530 1
+ 51 1209
+ 1 24532
spec 2893 1209 2895
+ 1209 51
+ 1 24535
+ 1969 51
+ 5 24537
= 24538 8
+ 1 1969
= 11936 24540
spec 15 1209 2870
spec 24541 51 24542
refl 24536
law 24544
subst 24539 24535 24532 24543 24545
+ 24206 1
+ 5 11936
= 24547 24548
spec 22 1209 2910
spec 24549 51 24550
subst 24531 24536 24533 24546 24551
subst 24531 24533 24204 24534 24552
s 24203
= 1 24530
+ 24203 0
s 24556
+ 24206 0
s 24558
= 24559 193
add0 24203
law 24561
refl 24557
law 24563
subst 24560 24556 24203 24562 24564
addS 24203 0
law 24566
subst 24531 24557 24554 24565 24567
refl 24529
law 24569
subst 24555 24529 24554 24568 24570
= 723 193
= 625 1
* 6192 1
* 17002 5
= 24575 1
+ 55 311
+ 218 994
= 24578 1
+ 1 311
+ 5 994
= 24581 8
refl 24580
law 24583
subst 24582 311 1209 16897 24584
+ 1 994
= 24578 24586
refl 24577
law 24588
subst 24587 55 1 2930 24589
subst 24579 24580 24203 24585 24590
spec 18821 1 18822
subst 24576 24577 24203 24591 24592
= 625 64
refl 361
law 24595
subst 24594 356 6192 6227 24596
subst 24573 24574 24203 24593 24597
refl 501
law 24599
subst 24572 361 24203 24598 24600
subst 24528 24554 24529 24571 24601
subst 24528 24529 24204 24553 24602
refl 503
law 24604
subst 24527 501 24204 24603 24605
subst 24202 24520 24205 24525 24606
subst 24202 24205 24134 24519 24607
refl 504
law 24609
subst 24201 503 24134 24608 24610
subst 23740 24135 23751 24200 24611
subst 23740 23751 508 24130 24612
gen 24613
gen 24614
gen 24615
gen 24616
mp 513 23737 24617
intro 24618
imp 480 22560
all 24620
imp 24621 89
all 24622
imp 24623 89
imp 204 24624
all 24625
spec 24625 1 2870
mp 92 24627 12418
intro 24628
imp 360 22560
all 24630
imp 24631 89
all 24632
imp 24633 89
imp 436 24634
imp 24625 24635
all 24636
imp 5882 491
all 24638
imp 24639 89
all 24640
imp 24641 89
imp 97 24642
ind 24625
s 19049
* 24645 1
* 238 0
s 24647
= 24646 24648
imp 24649 89
all 24650
imp 24651 89
imp 5882 24652
all 24653
spec 24640 0 2870
mp 24654 24655 5906
intro 24656
intro 24657
mp 24643 24644 24658
spec 21792 5 21793
mp 102 24660 21795
mp 436 24661 2870
mp 204 2870 24662
* 21300 17
s 24664
= 22570 24665
imp 24666 89
all 24667
imp 24668 89
imp 19443 24669
all 24670
imp 24671 89
all 24672
imp 24673 89
* 441 5
= 24675 22753
imp 24676 89
all 24677
imp 24678 89
imp 24679 89
all 24680
* 571 5
= 24682 22764
imp 24683 89
all 24684
imp 24685 89
imp 24686 89
all 24687
imp 24688 89
imp 914 24689
imp 6261 24690
imp 21298 24691
imp 2230 24692
imp 8115 21344
imp 302 24694
all 24695
* 742 5
s 22789
= 24697 24698
imp 24699 89
all 24700
imp 24701 89
imp 24702 89
all 24703
imp 24704 89
imp 436 24705
imp 9061 24706
imp 24696 24707
imp 1451 24708
all 24709
= 59 747
imp 24711 89
all 24712
imp 24713 89
imp 421 24714
imp 302 24715
all 24716
* 775 5
* 20605 1
s 24719
= 24718 24720
imp 24721 89
all 24722
imp 24723 89
imp 24724 89
all 24725
imp 24726 89
imp 436 24727
imp 432 24728
imp 24717 24729
imp 2665 24730
all 24731
all 24732
spec 457 112 2870
spec 24733 17 24734
spec 24710 17 24735
spec 24693 5 24736
mp 417 24737 2870
mp 428 24738 2870
mp 9713 24739 9741
mp 797 24740 2870
* 22894 17
s 24742
= 22922 24743
imp 24744 89
all 24745
imp 24746 89
imp 19458 24747
all 24748
imp 24749 89
all 24750
imp 24751 89
= 7 846
imp 24753 89
all 24754
imp 24755 89
* 21543 1
* 21574 17
s 24758
= 24757 24759
imp 24760 89
all 24761
imp 24762 89
imp 24756 24763
all 24764
imp 24765 89
all 24766
imp 24767 89
* 127 24743
+ 24769 17
* 22894 24770
s 24771
= 22922 24772
imp 24773 89
all 24774
imp 24775 89
imp 19458 24776
all 24777
* 17 22753
+ 24779 1
spec 24766 24780 2870
* 775 1
= 24782 5
imp 24783 89
all 24784
imp 24785 89
s 22996
* 22619 24787
* 112 24787
+ 24789 5
* 21300 24790
s 24791
= 1 24772
* 22894 1
s 24794
* 127 24795
+ 24796 1
* 22894 24797
s 24798
* 22896 24795
= 24799 24800
* 21574 1
s 24802
* 5 24803
+ 24804 1
* 21574 24805
s 24806
* 21574 5
s 24808
* 24809 24803
= 24807 24810
all 24811
spec 468 21300 2870
spec 24812 112 24813
spec 24801 5 24814
refl 24792
law 24816
subst 24793 24792 24788 24815 24817
imp 5940 89
* 22896 24743
= 22922 24820
imp 24821 89
all 24822
imp 24823 89
* 21574 252
s 24825
= 24782 24826
imp 24827 89
all 24828
imp 24829 89
* 24826 5
= 24782 24831
imp 24832 89
all 24833
imp 24834 89
imp 24830 24835
= 22846 17
imp 24837 89
all 24838
imp 24839 89
= 22846 69
imp 24841 89
all 24842
imp 24843 89
imp 24840 24844
all 24845
* 193 569
s 24847
spec 322 24848 2870
spec 24846 22619 24849
spec 24836 24787 24850
= 24757 24826
imp 24852 89
all 24853
imp 24854 89
imp 7484 24855
spec 24856 1 2870
spec 209 127 22510
spec 324 127 3912
mp 19458 24859 2870
mp 2296 24858 24860
mp 24819 24861 2870
mp 993 24857 24862
mp 22926 24851 24863
mp 24824 2870 24864
intro 24865
* 21574 112
s 24867
* 24826 24868
= 24757 24869
imp 24870 89
all 24871
imp 24872 89
subst 1748 1 127 2870 5617
* 846 747
s 24875
* 24876 1
= 24877 5
imp 24878 89
all 24879
imp 24880 89
* 24787 22619
= 1 24820
* 22896 1
* 1 22896
= 24884 24885
spec 66 22619 2870
spec 24886 24787 24887
refl 24788
law 24889
subst 24883 24788 24882 24888 24890
* 20575 1
= 24892 24743
imp 24893 89
all 24894
imp 24895 89
= 24877 24868
imp 24897 89
all 24898
imp 24899 89
* 24868 5
= 24877 24901
imp 24902 89
all 24903
imp 24904 89
imp 24900 24905
* 7280 780
s 24907
* 24908 1
= 24909 17
imp 24910 89
all 24911
imp 24912 89
= 24909 69
imp 24914 89
all 24915
imp 24916 89
imp 24913 24917
all 24918
spec 322 20546 2870
spec 24919 24787 24920
spec 24906 22619 24921
* 20546 17
= 24923 24787
spec 24894 17 2870
mp 24924 24925 2870
intro 24926
mp 24896 24922 24927
subst 24881 24882 24788 24891 24928
subst 24873 127 1 24874 24929
mp 24824 2870 24930
intro 24931
mp 24819 24866 24932
intro 24933
dne 24934
subst 24786 24788 24792 24818 24935
intro 24936
gen 24937
mp 24778 24781 24938
intro 24939
mp 24768 2870 24940
intro 24941
gen 24942
mp 24678 2870 24943
intro 24944
dne 24945
mp 24752 2870 24946
intro 24947
gen 24948
mp 24681 24741 24949
intro 24950
dne 24951
mp 24674 2870 24952
intro 24953
gen 24954
mp 24623 24663 24955
intro 24956
dne 24957
intro 24958
intro 24959
gen 24960
mp 24637 24659 24961
mp 24626 24629 24962
intro 24963
intro 24964
gen 24965
gen 24966
mp 500 24619 24967
intro 24968
* 17 18626
+ 24970 5
* 112 24971
s 24972
= 24973 1
* 17 17
* 5 24975
* 1 24976
+ 12439 2139
+ 24977 24978
+ 51 24979
s 406
* 24981 18626
= 1 24982
= 24982 1
+ 51 2139
+ 51 12439
* 24985 24986
+ 51 9919
* 24988 18660
= 24989 1
+ 24977 2139
+ 24986 24991
* 5 23744
+ 24993 9919
+ 18660 24994
= 24995 1
+ 12439 24991
+ 51 24997
+ 1921 24994
+ 51 24999
= 25000 289
+ 24993 1
+ 1921 25002
+ 1921 1
+ 24993 25004
= 25003 25005
+ 16346 8
+ 5 16418
= 25007 25008
all 25009
spec 34 12439 2870
spec 25010 24977 25011
spec 25006 2139 25012
refl 24998
law 25014
subst 25001 24997 24979 25013 25015
+ 18660 1
+ 51 25004
= 25017 25018
+ 2941 1
= 25020 2892
all 25021
spec 23 51 2870
spec 25022 12439 25023
spec 25019 24991 25024
subst 24996 24998 24980 25016 25025
* 51 24986
* 2139 24986
+ 25027 25028
* 51 18660
* 9919 18660
+ 25030 25031
= 25032 1
+ 24986 25028
+ 18660 25031
= 25035 25017
= 25031 1
+ 2139 24977
spec 9922 24977 9923
* 2139 12439
+ 24029 25040
* 9919 51
* 9919 1921
+ 25042 25043
= 25044 1
+ 2139 25040
+ 9919 25043
= 25047 9920
= 25043 1
* 1 24975
* 5 25050
* 5 23743
* 17 25052
= 25053 1
* 64 24975
spec 24038 24975 24039
* 59 24975
* 69 23743
* 1 23743
= 25058 25059
spec 66 5 2870
spec 12527 1 25061
refl 25057
law 25063
subst 25060 59 64 25062 25064
= 1 25058
* 148 1
* 112 59
= 25067 25068
all 25069
spec 86 5 2870
spec 25070 1 25071
spec 84 24975 25072
subst 25066 25057 25051 25073 25064
subst 25054 25057 25055 25065 25074
subst 25054 25055 24977 25056 25075
* 17 12439
* 5 25077
* 112 1921
* 17 25079
= 25080 70
= 25079 1
* 12439 17
* 1921 1
* 5 311
= 25084 25085
spec 85 17 16891
spec 25086 17 25087
* 70 17
* 148 112
= 25090 1209
refl 25089
law 25092
subst 25091 70 12439 12529 25093
= 1 25090
spec 16375 1 16376
spec 25069 17 25096
subst 25095 25089 25077 25097 25093
subst 25082 25089 25083 25094 25098
subst 25082 25083 25050 25088 25099
refl 25078
law 25101
subst 25081 25077 25050 25100 25102
* 17 311
= 24056 25104
spec 25070 17 25071
spec 25105 12439 25106
subst 25049 25078 25051 25103 25107
subst 25049 25051 24977 25076 25108
refl 25046
law 25110
subst 25048 25040 24977 25109 25111
+ 1 25043
= 25044 25113
spec 53 2139 2870
refl 25041
law 25116
subst 25114 24029 2139 25115 25117
subst 25045 25046 25038 25112 25118
* 9919 289
+ 25042 24056
= 25120 25121
* 12688 8
* 12688 5
+ 25124 23967
= 25123 25125
all 25126
spec 74 2139 2870
spec 25127 51 25128
spec 25122 12439 25129
subst 25037 25041 25038 25119 25130
subst 25037 25038 24991 25039 25131
refl 25034
law 25133
subst 25036 25028 24991 25132 25134
+ 1 25031
= 25032 25136
= 25030 1
* 51 51
* 51 12439
+ 25139 25140
* 51 1921
+ 25139 25142
= 25143 1
+ 51 25140
+ 51 25142
= 25146 289
spec 56 12439 2870
refl 25145
law 25149
subst 25147 25140 12439 25148 25150
+ 1 25142
= 25143 25152
spec 56 51 2870
refl 25141
law 25155
subst 25153 25139 51 25154 25156
subst 25144 25145 24986 25151 25157
* 51 289
+ 25139 55
= 25159 25160
spec 24504 51 24505
spec 25161 12439 25162
subst 25138 25141 24986 25158 25163
refl 25029
law 25165
subst 25137 25027 24986 25164 25166
subst 25033 25034 24992 25135 25167
* 24988 1
+ 55 24056
= 25169 25170
spec 2945 2139 2946
spec 25171 24986 25172
subst 24990 25029 24992 25168 25173
subst 24990 24992 24980 25026 25174
* 24985 459
* 24988 18626
= 25177 25169
= 18626 1
+ 12439 51
+ 1 1921
= 25004 25181
spec 15 12439 2870
spec 25182 51 25183
s 12439
= 1 18663
= 18663 1
+ 12439 0
s 25188
= 18679 193
add0 12439
law 25191
refl 25189
law 25193
subst 25190 25188 12439 25192 25194
addS 12439 0
law 25196
subst 25187 25189 25185 25195 25197
refl 25180
law 25199
subst 25186 25180 25185 25198 25200
= 18626 193
refl 459
law 25203
subst 25202 70 12439 12529 25204
subst 25179 25185 25180 25201 25205
subst 25179 25180 24986 25184 25206
refl 25176
law 25208
subst 25178 459 24986 25207 25209
* 1 18626
= 24982 25211
= 24981 1
+ 2139 51
spec 9922 51 9923
s 2139
+ 9919 51
= 1 25217
= 25217 1
+ 2139 0
s 25220
+ 9919 0
s 25222
= 25223 193
add0 2139
law 25225
refl 25221
law 25227
subst 25224 25220 2139 25226 25228
addS 2139 0
law 25230
subst 25219 25221 25216 25229 25231
refl 25214
law 25233
subst 25218 25214 25216 25232 25234
= 24981 193
refl 464
law 25237
subst 25236 69 2139 9913 25238
subst 25213 25216 25214 25235 25239
subst 25213 25214 24985 25215 25240
refl 465
law 25242
subst 25212 464 24985 25241 25243
subst 24984 25176 24987 25210 25244
subst 24984 24987 24980 25175 25245
subst 24983 465 24980 25246 25243
+ 24979 51
+ 1921 9919
+ 24993 25249
+ 25250 51
= 25251 1
+ 51 24978
+ 24977 25253
+ 24993 289
+ 51 25002
= 25255 25256
* 17 23766
+ 25258 8
+ 25258 1
+ 5 25260
= 25259 25261
all 25262
spec 34 24977 2870
spec 25263 51 25264
spec 25257 24978 25265
+ 24978 51
+ 24977 25267
+ 25249 51
+ 24993 25269
= 25270 25002
= 25269 1
+ 12439 24985
+ 1921 289
= 25274 25018
spec 25010 51 25011
spec 25275 2139 25276
+ 12439 25214
+ 1921 25217
= 25279 25004
refl 25278
law 25281
subst 25280 25214 24985 25215 25282
+ 25249 1
+ 1921 9920
= 25284 25285
+ 16346 5
+ 25287 1
= 25288 25007
all 25289
spec 23 12439 2870
spec 25290 2139 25291
spec 25286 51 25292
subst 25272 25278 25273 25283 25293
subst 25272 25273 25253 25277 25294
refl 25268
law 25296
subst 25271 25267 25253 25295 25297
+ 25250 1
+ 24993 25284
= 25299 25300
+ 25258 5
+ 25302 1
= 25303 25259
all 25304
spec 23 24977 2870
spec 25305 24978 25306
spec 25301 51 25307
subst 25252 25268 25254 25298 25308
subst 25252 25254 24980 25266 25309
s 24979
= 1 25251
+ 24979 0
s 25313
+ 25250 0
s 25315
= 25316 193
add0 24979
law 25318
refl 25314
law 25320
subst 25317 25313 24979 25319 25321
addS 24979 0
law 25323
subst 25252 25314 25311 25322 25324
refl 25248
law 25326
subst 25312 25248 25311 25325 25327
= 24973 193
= 24972 1
* 1 2139
+ 25331 5
+ 1 25332
* 17 25333
* 5 9919
+ 25335 17
+ 5 25336
* 112 25337
= 25338 1
* 17 25332
+ 70 25340
* 112 25336
+ 148 25342
= 25343 1
+ 12439 25340
+ 1921 25342
= 25346 25004
= 25342 1
* 17 25331
+ 25349 69
* 112 25335
+ 25351 406
= 25352 1
+ 24977 69
+ 24993 406
= 25355 25002
refl 25354
law 25357
subst 25356 69 2139 9913 25358
= 25352 10032
= 25351 1
* 17 2139
* 1 25362
* 5 24401
= 25364 59
= 24401 1
* 2139 17
spec 25105 17 25106
* 69 17
= 24407 1209
refl 25369
law 25371
subst 25370 69 2139 9913 25372
= 1 24407
* 406 1
* 112 70
= 25375 25376
spec 16375 5 16376
spec 25377 17 25378
subst 25374 25369 25362 25379 25372
subst 25366 25369 25367 25373 25380
subst 25366 25367 24976 25368 25381
refl 25363
law 25383
subst 25365 25362 24976 25382 25384
* 12439 2139
spec 25086 2139 25087
* 70 2139
* 148 9919
= 25389 23742
refl 25388
law 25391
subst 25390 70 12439 12529 25392
= 1 25389
spec 25069 2139 25096
subst 25394 25388 25349 25395 25392
subst 25361 25388 25386 25393 25396
subst 25361 25386 25363 25387 25397
subst 25361 25363 24977 25385 25398
refl 25350
law 25400
subst 25360 25349 24977 25399 25401
subst 25353 25354 24991 25359 25402
+ 25335 1
* 112 25404
+ 25351 311
= 25405 25406
spec 8318 25331 8319
spec 25407 5 25408
subst 25348 25350 24991 25403 25409
refl 25345
law 25411
subst 25347 25340 24991 25410 25412
+ 1 25342
= 25343 25414
refl 25341
law 25416
subst 25415 70 12439 12529 25417
subst 25344 25345 24997 25413 25418
spec 8318 1 8319
spec 23175 25332 25420
subst 25339 25341 24997 25419 25421
subst 25339 24997 24979 25013 25422
= 24972 311
= 24971 1
+ 25332 1
+ 25336 5
= 25427 1
+ 25331 13
+ 25335 8
+ 5 25404
= 25430 25431
* 17 12688
+ 25433 8
+ 25433 1
+ 5 25435
= 25434 25436
all 25437
spec 34 25331 2870
spec 25438 1 25439
spec 25432 5 25440
+ 25331 8
+ 25335 18
= 25443 25404
refl 25442
law 25445
subst 25444 8 13 23350 25446
+ 25336 1
+ 25335 25
= 25448 25449
+ 25433 5
+ 25451 1
= 25452 25434
all 25453
spec 23 25331 2870
spec 25454 5 25455
spec 25450 1 25456
subst 25428 25442 25429 25447 25457
subst 25428 25429 25333 25441 25458
= 24971 13
= 24970 1
* 5 24986
* 17 18660
= 25463 1
+ 5 25331
spec 10043 25331 10044
* 5 12439
+ 23160 25467
* 17 1921
+ 8294 25469
= 25470 1
+ 5 25467
+ 17 25469
= 25473 25
= 25469 1
* 64 17
spec 24038 17 24039
* 59 17
* 69 112
= 25479 1209
refl 25478
law 25481
subst 25480 59 64 25062 25482
= 1 25479
spec 84 17 25072
subst 25484 25478 25467 25485 25482
subst 25475 25478 25476 25483 25486
subst 25475 25476 25331 25477 25487
refl 25472
law 25489
subst 25474 25467 25331 25488 25490
+ 1 25469
= 25470 25492
refl 25468
law 25494
subst 25493 23160 5 16706 25495
subst 25471 25472 25465 25491 25496
spec 23191 12439 23192
subst 25464 25468 25465 25497 25498
subst 25464 25465 25332 25466 25499
= 24970 70
refl 460
law 25502
subst 25501 459 24986 25207 25503
subst 25461 25462 25332 25500 25504
refl 461
law 25506
subst 25460 460 25332 25505 25507
subst 25425 25426 25333 25459 25508
refl 462
law 25510
subst 25424 461 25333 25509 25511
subst 25330 25334 24979 25423 25512
refl 463
law 25514
subst 25329 462 24979 25513 25515
subst 24974 25311 25248 25328 25516
subst 24974 25248 24980 25310 25517
subst 24974 24980 465 25247 25518
gen 25519
gen 25520
gen 25521
mp 469 24969 25522
intro 25523
* 19934 5
* 20546 1
s 25526
= 25525 25527
imp 25528 89
all 25529
imp 25530 89
imp 25531 89
all 25532
imp 25533 89
= 58 252
imp 25535 89
all 25536
spec 21297 193 2870
spec 293 1 2870
mp 293 25538 25539
imp 692 186
imp 7941 25541
spec 5895 17 5896
spec 25542 112 25543
+ 193 5
= 25545 17
spec 478 5 2870
+ 6 17
= 25548 1
+ 51 13
+ 168 5
= 1 25551
= 25551 1
+ 10017 5
= 25554 1
+ 51 18
= 25556 289
refl 2892
law 25558
subst 25557 8 13 23350 25559
+ 10017 1
+ 51 25
= 25561 25562
spec 25022 5 25023
spec 25563 1 25564
subst 25555 2892 25550 25560 25565
= 25551 13
refl 7
law 25568
subst 25567 6 2941 10065 25569
subst 25553 25020 25550 25566 25570
subst 25552 7 25550 25571 25569
+ 289 5
spec 25022 1 25023
spec 25021 5 25574
= 25548 42
refl 25545
law 25577
subst 25576 193 289 12472 25578
subst 25549 25573 25550 25575 25579
subst 25549 25550 7 25572 25580
subst 25549 7 17 2870 25581
mp 25546 25547 25582
intro 25583
mp 480 25544 25584
mp 8977 25585 2870
mp 914 25540 25586
* 21434 5
s 24892
= 25588 25589
imp 25590 89
all 25591
imp 25592 89
imp 25593 89
all 25594
imp 25595 89
* 19934 1
* 19933 19933
* 19933 25598
s 25599
= 25597 25600
imp 25601 89
all 25602
= 289 19933
imp 25604 89
all 25605
imp 25606 89
spec 404 437 2870
= 289 625
imp 25609 89
all 25610
imp 25611 89
imp 302 25612
imp 19000 25613
spec 309 168 2870
spec 25614 252 25615
mp 11759 25616 22732
mp 1451 25617 2870
mp 25607 25608 25618
* 620 747
s 25620
* 25621 5
s 24877
= 25622 25623
imp 25624 89
all 25625
imp 25626 89
imp 25627 89
all 25628
imp 25629 89
* 618 21433
* 18589 25631
+ 25632 5
* 21434 25633
= 25634 25589
imp 25635 89
all 25636
imp 25637 89
* 356 19933
* 9299 25639
+ 25640 1
spec 25628 25641 2870
* 19934 25641
* 20546 25640
s 25644
= 25643 25645
spec 25636 25640 2870
= 25634 1
* 19934 25640
+ 25649 25597
* 21434 25632
+ 25651 25588
= 25652 1
+ 25649 25600
* 21433 21433
* 21433 25655
s 25656
+ 25651 25657
= 25658 1
* 570 25640
s 25660
+ 25649 25661
* 20484 25632
s 25663
+ 25651 25664
= 25665 1
+ 19934 570
* 25667 25640
s 25668
+ 21434 20484
* 25670 25632
s 25671
* 1 25632
s 25673
= 25672 25674
= 1 20575
= 20575 1
+ 356 168
* 25678 569
s 25679
+ 618 356
* 25681 576
s 25682
= 25683 1
+ 19933 570
s 25685
= 1 25670
+ 21434 1
+ 21433 1
s 25689
= 25688 25690
spec 11 19933 2870
spec 25691 570 25692
refl 25667
law 25694
subst 25687 25667 25686 25693 25695
= 25683 193
* 25681 1
+ 628 361
= 25698 25699
+ 620 5
* 25701 1
+ 22010 59
= 25702 25703
all 25704
spec 80 356 2870
spec 25705 168 25706
spec 25700 569 25707
refl 25680
law 25709
subst 25697 25679 25685 25708 25710
subst 25684 25686 25667 25696 25711
s 16785
= 20575 25713
+ 356 17
s 25715
= 1 25681
addS 356 17
law 25718
refl 25678
law 25720
subst 25717 25678 25716 25719 25721
= 620 193
+ 618 112
= 1 25724
refl 25715
law 25726
subst 25725 25715 127 2870 25727
refl 618
law 25729
subst 25723 127 25715 25728 25730
subst 23323 25716 25678 25722 25731
refl 20546
law 25733
subst 25714 618 25678 25732 25734
subst 25677 25680 25667 25712 25735
subst 25676 20546 25667 25736 25734
refl 25669
law 25738
subst 25675 25667 20546 25737 25739
+ 25649 25660
s 25741
+ 25651 25663
s 25743
= 25744 193
= 1 25671
* 25670 1
* 21434 1
* 20484 1
+ 25748 25749
= 25747 25750
+ 25621 5
* 25752 1
* 25621 1
+ 25754 59
= 25753 25755
all 25756
spec 80 19934 2870
spec 25757 570 25758
spec 25751 25640 25759
refl 25668
law 25761
subst 25746 25668 25741 25760 25762
refl 25742
law 25764
subst 25745 25741 25668 25763 25765
addS 25649 25660
law 25767
subst 25666 25742 25669 25766 25768
subst 25666 25669 25645 25740 25769
+ 25651 193
= 25658 25771
= 1 25663
= 25663 1
* 168 9299
* 569 25639
* 25775 25776
* 576 25631
* 1 25778
= 25779 25656
* 356 18589
= 1 25781
= 25781 1
* 356 19061
* 356 17
* 618 25785
= 25786 628
refl 25784
law 25788
subst 25787 19061 569 2870 25789
+ 25335 1921
+ 2139 25791
+ 5 25792
= 1 25786
= 25786 1
+ 5 2139
* 6192 25796
* 17002 23746
= 25798 1
+ 25796 25791
+ 23746 1
+ 17 9920
= 25801 25802
spec 23074 2139 23075
spec 25803 25791 25804
* 51 25796
* 112 25796
+ 25806 25807
* 51 23746
* 127 23746
+ 25809 25810
= 25811 1
+ 25796 25807
+ 23746 25810
= 25814 25801
= 25810 1
+ 1921 25335
spec 18664 25335 18665
* 112 2139
+ 148 25819
* 127 9919
+ 146 25821
= 25822 1
+ 1921 25819
+ 16346 25821
= 25825 16418
= 25821 1
* 5 406
* 17 984
= 25829 70
refl 25828
law 25831
subst 25830 406 9919 24108 25832
* 1921 17
* 16346 1
* 17 7942
= 25835 25836
spec 25070 112 25071
spec 25837 17 25838
* 148 17
* 146 112
= 25841 1209
refl 25840
law 25843
subst 25842 148 1921 18668 25844
= 1 25841
* 146 1
* 127 70
= 25847 25848
spec 16905 5 16906
spec 25849 17 25850
subst 25846 25840 25819 25851 25844
subst 25827 25840 25834 25845 25852
subst 25827 25834 25828 25839 25853
subst 25827 25828 25335 25833 25854
refl 25824
law 25856
subst 25826 25819 25335 25855 25857
+ 1 25821
= 25822 25859
refl 25820
law 25861
subst 25860 148 1921 18668 25862
subst 25823 25824 25817 25858 25863
* 127 25
+ 146 7942
= 25865 25866
* 252 8
+ 8701 10820
= 25868 25869
all 25870
spec 74 112 2870
spec 25871 5 25872
spec 25867 2139 25873
subst 25816 25820 25817 25864 25874
subst 25816 25817 25791 25818 25875
refl 25813
law 25877
subst 25815 25807 25791 25876 25878
+ 1 25810
= 25811 25880
= 25809 1
* 51 2139
+ 218 25883
+ 6269 24480
= 25885 1
+ 5 25883
+ 17 24480
= 25888 25
spec 56 2139 2870
refl 25887
law 25891
subst 25889 25883 2139 25890 25892
+ 1 24480
= 25885 25894
refl 25884
law 25896
subst 25895 218 5 12652 25897
subst 25886 25887 25796 25893 25898
spec 24500 2139 24506
subst 25882 25884 25796 25899 25900
refl 25808
law 25902
subst 25881 25806 25796 25901 25903
subst 25812 25813 25800 25879 25904
spec 18821 25796 18822
subst 25799 25808 25800 25905 25906
subst 25799 25800 25793 25805 25907
* 6192 19061
* 17002 25785
= 25910 18819
= 25785 1
* 10017 5
* 6192 17
= 25914 1
+ 218 69
+ 6269 406
= 25917 1
+ 5 69
+ 17 406
= 25920 25
refl 25919
law 25922
subst 25921 69 2139 9913 25923
= 25917 10032
refl 25916
law 25926
subst 25925 218 5 12652 25927
subst 25918 25919 25796 25924 25928
= 24574 24577
spec 2945 17 2946
spec 25930 5 25931
subst 25915 25916 25796 25929 25932
= 25785 12439
refl 19061
law 25935
subst 25934 168 10017 16992 25936
subst 25912 25913 25796 25933 25937
refl 25909
law 25939
subst 25911 19061 25796 25938 25940
* 1 25785
= 25786 25942
subst 25943 356 6192 6227 25789
subst 25795 25909 25797 25941 25944
subst 25795 25797 25793 25908 25945
subst 25794 25784 25793 25946 25789
* 10017 18798
+ 17 16346
* 6192 25949
= 25950 1
+ 2139 25335
+ 18798 25952
+ 9919 25433
+ 25949 25954
= 25955 1
+ 1921 25952
+ 5 25957
+ 16346 25954
+ 17 25959
= 25960 25
= 25959 1
+ 2139 25817
+ 16346 25433
+ 9919 25964
= 25965 9920
refl 25963
law 25967
subst 25966 25817 25791 25818 25968
+ 16346 9920
+ 9919 16418
= 25970 25971
+ 854 8
+ 5 16419
= 25973 25974
all 25975
spec 34 1921 2870
spec 25976 2139 25977
spec 25972 25335 25978
subst 25962 25963 25792 25969 25979
refl 25958
law 25981
subst 25961 25957 25792 25980 25982
+ 25949 1
+ 17 16418
= 25984 25985
spec 23074 1921 23075
spec 25986 25952 25987
subst 25956 25958 25793 25983 25988
* 51 18798
* 17 18798
+ 25990 25991
* 51 25949
* 112 25949
+ 25993 25994
= 25995 1
+ 18798 25991
+ 25949 25994
= 25998 25984
= 25994 1
+ 69 25469
* 112 16346
+ 406 26002
= 26003 1
+ 2139 25469
+ 9919 26002
= 26006 9920
= 26002 1
* 2139 112
spec 25105 112 25106
* 406 127
= 26011 15715
refl 25479
law 26013
subst 26012 69 2139 9913 26014
= 1 26011
spec 25377 112 25378
subst 26016 25479 25469 26017 26014
subst 26008 25479 26009 26015 26018
subst 26008 26009 25335 26010 26019
refl 26005
law 26021
subst 26007 25469 25335 26020 26022
+ 1 26002
= 26003 26024
refl 26001
law 26026
subst 26025 69 2139 9913 26027
subst 26004 26005 25952 26023 26028
* 112 25
+ 406 311
= 26030 26031
spec 8318 5 8319
spec 26032 1921 26033
subst 26000 26001 25952 26029 26034
refl 25997
law 26036
subst 25999 25991 25952 26035 26037
+ 1 25994
= 25995 26039
= 25993 1
+ 218 25142
* 51 16346
+ 6269 26043
= 26044 1
+ 5 25142
+ 17 26043
= 26047 25
spec 56 1921 2870
refl 26046
law 26050
subst 26048 25142 1921 26049 26051
+ 1 26043
= 26044 26053
refl 26042
law 26055
subst 26054 218 5 12652 26056
subst 26045 26046 18798 26052 26057
spec 24500 1921 24506
subst 26041 26042 18798 26058 26059
refl 25992
law 26061
subst 26040 25990 18798 26060 26062
subst 25996 25997 25953 26038 26063
spec 25930 18798 25931
subst 25951 25992 25953 26064 26065
subst 25951 25953 25793 25989 26066
* 10017 9299
* 6192 18589
= 26069 24574
refl 26068
law 26071
subst 26070 9299 18798 18829 26072
* 1 18589
= 25781 26074
refl 25775
law 26076
subst 26075 168 10017 16992 26077
subst 25783 26068 25948 26073 26078
subst 25783 25948 25793 26067 26079
subst 25783 25793 25784 25947 26080
subst 25783 25784 19933 25790 26081
subst 25782 25775 19933 26082 26077
* 21433 1
= 26084 25656
= 1 25778
= 25778 1
* 569 356
* 26088 19933
* 576 618
* 26090 21433
* 1 21433
= 26091 26092
= 16229 16785
spec 66 569 2870
spec 26094 356 26095
refl 26089
law 26097
subst 26093 26088 19933 26096 26098
= 1 26091
* 26090 1
* 576 628
= 26101 26102
* 3072 1
* 747 59
= 26104 26105
all 26106
spec 86 569 2870
spec 26107 356 26108
spec 26103 19933 26109
subst 26100 26089 25776 26110 26098
subst 26087 26089 25598 26099 26111
refl 25776
law 26113
subst 26086 25776 25598 26112 26114
refl 25599
law 26116
subst 26085 25598 25776 26115 26117
subst 25780 19933 25775 26083 26118
* 18589 1
* 20484 26120
* 25781 16229
= 26121 26122
* 20530 59
* 747 1
* 625 26125
= 26124 26126
all 26127
* 17542 59
* 1182 70
= 26129 26130
all 26131
all 26132
spec 412 168 2870
spec 26133 569 26134
spec 26128 9299 26135
spec 26123 25639 26136
subst 25774 25777 25599 26119 26137
refl 25660
law 26139
subst 25773 25660 25599 26138 26140
refl 25654
law 26142
subst 25772 25599 25660 26141 26143
subst 25659 25662 25645 25770 26144
+ 25651 1
= 25652 26146
refl 25650
law 26148
subst 26147 25597 25600 2870 26149
subst 25653 25654 25645 26145 26150
+ 25632 1
* 21434 26152
+ 25651 25748
= 26153 26154
* 25621 8
+ 25622 25754
= 26156 26157
all 26158
spec 74 19934 2870
spec 26159 25640 26160
spec 26155 1 26161
subst 25648 25650 25645 26151 26162
mp 25646 25647 26163
intro 26164
mp 25638 25642 26165
intro 26166
mp 25630 2870 26167
intro 26168
gen 26169
mp 25603 25619 26170
intro 26171
dne 26172
mp 25596 2870 26173
intro 26174
gen 26175
mp 25537 25587 26176
intro 26177
dne 26178
mp 25534 2870 26179
intro 26180
gen 26181
mp 435 2870 26182
intro 26183
dne 26184
intro 26185
intro 26186
intro 26187
intro 26188
gen 26189
gen 26190
gen 26191
gen 26192
mp 458 25524 26193
intro 26194
* 984 69
= 26196 1
* 112 83
* 112 69
* 127 26199
= 26200 1
* 112 24037
* 146 148
= 1 26203
spec 25849 70 25850
refl 408
law 26206
subst 26204 408 26202 26205 26207
= 26200 7942
= 26199 1
* 17 148
= 1 26211
= 26211 1
= 26211 70
refl 24037
law 26215
subst 26214 70 12439 12529 26216
subst 26213 25467 25331 25488 26217
subst 26212 24037 25331 26218 26216
* 17 64
= 25819 1
* 1 69
= 25828 59
refl 26222
law 26224
subst 26223 69 2139 9913 26225
* 12439 5
spec 25086 5 25087
* 70 5
= 25840 12439
refl 26229
law 26231
subst 26230 70 12439 12529 26232
= 1 25840
spec 25069 5 25096
subst 26234 26229 26220 26235 26232
subst 26221 26229 26227 26233 26236
subst 26221 26227 26222 26228 26237
subst 26221 26222 25331 26226 26238
= 26199 311
refl 83
law 26241
subst 26240 59 64 25062 26242
subst 26210 26220 25331 26239 26243
subst 26210 25331 24037 26219 26244
refl 26198
law 26246
subst 26209 83 24037 26245 26247
subst 26201 26202 408 26208 26248
spec 24416 59 24417
subst 26197 26198 408 26249 26250
gen 26251
gen 26252
gen 26253
gen 26254
mp 413 26195 26255
intro 26256
* 17 24975
s 26258
= 19064 26259
imp 26260 89
all 26261
imp 26262 89
s 59
* 6 26264
= 26265 399
spec 26261 26264 2870
s 64
* 193 26268
* 1 1
* 1 26270
s 26271
= 26269 26272
* 6 5
s 26274
* 11625 26275
= 26276 1
+ 26270 26271
+ 26270 26278
+ 26270 26279
+ 1 26280
+ 1 26281
+ 1 26282
+ 51 26283
+ 51 26284
* 193 193
* 193 26286
s 26287
* 6 6
* 6 26289
s 26290
= 1 26291
= 26291 1
+ 26284 51
+ 397 398
+ 397 26295
+ 397 26296
+ 5 26297
+ 5 26298
+ 5 26299
+ 51 26300
+ 26301 51
= 26302 1
+ 26283 51
+ 51 26304
+ 26300 51
+ 51 26306
= 26307 289
= 26306 1
+ 51 26282
+ 1 26310
spec 2893 26282 2895
+ 26282 51
+ 1 26313
+ 26299 51
+ 5 26315
= 26316 8
= 26315 1
+ 51 26281
+ 1 26319
spec 2893 26281 2895
+ 26281 51
+ 1 26322
+ 26298 51
+ 5 26324
= 26325 8
= 26324 1
+ 51 26280
+ 1 26328
spec 2893 26280 2895
+ 26280 51
+ 1 26331
+ 26297 51
+ 5 26333
= 26334 8
= 26333 1
+ 51 26279
+ 26270 26337
+ 397 289
+ 397 1
+ 51 26340
= 26339 26341
+ 24975 8
+ 24975 1
+ 5 26344
= 26343 26345
all 26346
spec 34 26270 2870
spec 26347 51 26348
spec 26342 26279 26349
+ 26279 51
+ 26270 26351
+ 26296 51
+ 397 26353
= 26354 26340
= 26353 1
+ 51 26278
+ 26270 26357
spec 26342 26278 26349
+ 26278 51
+ 26270 26360
+ 26295 51
+ 397 26362
= 26363 26340
= 26362 1
+ 51 26271
+ 26270 26366
spec 26342 26271 26349
+ 26271 51
+ 26270 26369
+ 398 51
+ 397 26371
= 26372 26340
+ 398 1
+ 1 398
= 26374 26375
spec 15 26271 2870
spec 26376 51 26377
refl 26370
law 26379
subst 26373 26369 26366 26378 26380
+ 26295 1
+ 397 26374
= 26382 26383
+ 24975 5
+ 26385 1
= 26386 26343
all 26387
spec 23 26270 2870
spec 26388 26271 26389
spec 26384 51 26390
subst 26365 26370 26367 26381 26391
subst 26365 26367 26357 26368 26392
refl 26361
law 26394
subst 26364 26360 26357 26393 26395
+ 26296 1
+ 397 26382
= 26397 26398
spec 26388 26278 26389
spec 26399 51 26400
subst 26356 26361 26358 26396 26401
subst 26356 26358 26337 26359 26402
refl 26352
law 26404
subst 26355 26351 26337 26403 26405
+ 26297 1
+ 397 26397
= 26407 26408
spec 26388 26279 26389
spec 26409 51 26410
subst 26336 26352 26338 26406 26411
subst 26336 26338 26328 26350 26412
refl 26332
law 26414
subst 26335 26331 26328 26413 26415
+ 26298 1
+ 5 26407
= 26417 26418
spec 22 26280 2910
spec 26419 51 26420
subst 26327 26332 26329 26416 26421
subst 26327 26329 26319 26330 26422
refl 26323
law 26424
subst 26326 26322 26319 26423 26425
+ 26299 1
+ 5 26417
= 26427 26428
spec 22 26281 2910
spec 26429 51 26430
subst 26318 26323 26320 26426 26431
subst 26318 26320 26310 26321 26432
refl 26314
law 26434
subst 26317 26313 26310 26433 26435
+ 26300 1
+ 5 26427
= 26437 26438
spec 22 26282 2910
spec 26439 51 26440
subst 26309 26314 26311 26436 26441
subst 26309 26311 26284 26312 26442
refl 26305
law 26444
subst 26308 26304 26284 26443 26445
+ 26301 1
+ 51 26437
= 26447 26448
spec 25022 26283 25023
spec 26449 51 26450
subst 26303 26305 26285 26446 26451
s 26284
= 1 26302
+ 26284 0
s 26455
+ 26301 0
s 26457
= 26458 193
add0 26284
law 26460
refl 26456
law 26462
subst 26459 26455 26284 26461 26463
addS 26284 0
law 26465
subst 26303 26456 26453 26464 26466
refl 26294
law 26468
subst 26454 26294 26453 26467 26469
= 26291 193
= 26290 1
+ 1 26270
+ 1 26473
+ 51 26474
* 289 26475
+ 5 397
+ 5 26477
+ 51 26478
* 2941 26479
= 26480 1
+ 1 26279
+ 26475 26482
+ 5 26296
+ 26479 26484
= 26485 1
+ 26474 26482
+ 51 26487
+ 26478 26484
+ 51 26489
= 26490 289
= 26489 1
+ 26473 26482
+ 1 26493
+ 26477 26484
+ 5 26495
= 26496 8
= 26495 1
+ 26270 26482
+ 1 26499
+ 397 26484
+ 5 26501
= 26502 8
+ 397 8
+ 5 26340
= 26504 26505
spec 26347 1 26348
spec 26506 26279 26507
refl 26500
law 26509
subst 26503 26499 26281 26508 26510
+ 26477 1
= 26512 26505
spec 22 26270 2910
spec 26513 26482 26514
subst 26498 26500 26282 26511 26515
refl 26494
law 26517
subst 26497 26493 26282 26516 26518
+ 26478 1
+ 5 26512
= 26520 26521
spec 22 26473 2910
spec 26522 26482 26523
subst 26492 26494 26283 26519 26524
refl 26488
law 26526
subst 26491 26487 26283 26525 26527
+ 26479 1
+ 51 26520
= 26529 26530
spec 25022 26474 25023
spec 26531 26482 26532
subst 26486 26488 26284 26528 26533
* 51 26475
* 1 26475
+ 26535 26536
* 51 26479
* 5 26479
+ 26538 26539
= 26540 1
+ 26475 26536
+ 26479 26539
= 26543 26529
= 26539 1
* 1 26474
+ 52 26546
* 5 26478
+ 23160 26548
= 26549 1
+ 1 26546
+ 5 26548
= 26552 8
= 26548 1
* 1 26473
+ 26270 26555
* 5 26477
+ 397 26557
= 26558 26340
* 5 8
+ 397 59
= 26560 26561
spec 73 1 23212
spec 26562 26270 26563
refl 26556
law 26565
subst 26559 26555 26278 26564 26566
spec 26562 26473 26563
subst 26554 26556 26279 26567 26568
refl 26551
law 26570
subst 26553 26546 26279 26569 26571
+ 1 26548
= 26549 26573
refl 26547
law 26575
subst 26574 52 1 23220 26576
subst 26550 26551 26482 26572 26577
spec 23227 26474 23228
subst 26545 26547 26482 26578 26579
refl 26542
law 26581
subst 26544 26536 26482 26580 26582
+ 1 26539
= 26540 26584
= 26538 1
* 51 26474
+ 25139 26587
* 51 26478
+ 25139 26589
= 26590 1
+ 51 26587
+ 51 26589
= 26593 289
= 26589 1
* 51 26473
+ 55 26596
* 51 26477
+ 218 26598
= 26599 1
+ 1 26596
+ 5 26598
= 26602 8
= 26598 1
* 51 26270
+ 55 26605
* 51 397
+ 218 26607
= 26608 1
+ 1 26605
+ 5 26607
= 26611 8
spec 56 26270 2870
refl 26610
law 26614
subst 26612 26605 26270 26613 26615
+ 1 26607
= 26608 26617
refl 26606
law 26619
subst 26618 55 1 2930 26620
subst 26609 26610 26473 26616 26621
spec 24504 1 24505
spec 24503 26270 26623
subst 26604 26606 26473 26622 26624
refl 26601
law 26626
subst 26603 26596 26473 26625 26627
+ 1 26598
= 26599 26629
refl 26597
law 26631
subst 26630 55 1 2930 26632
subst 26600 26601 26474 26628 26633
spec 24503 26473 26623
subst 26595 26597 26474 26634 26635
refl 26592
law 26637
subst 26594 26587 26474 26636 26638
+ 1 26589
= 26590 26640
refl 26588
law 26642
subst 26641 25139 51 25154 26643
subst 26591 26592 26475 26639 26644
spec 25161 26474 25162
subst 26586 26588 26475 26645 26646
refl 26537
law 26648
subst 26585 26535 26475 26647 26649
subst 26541 26542 26483 26583 26650
spec 2945 1 2946
spec 2944 26475 26652
subst 26481 26537 26483 26651 26653
subst 26481 26483 26284 26534 26654
* 289 26286
* 2941 26289
= 26657 2942
= 26289 1
* 289 289
* 2941 2941
= 26661 1
+ 289 26473
spec 25021 26473 25574
* 1 289
+ 25159 26665
* 51 2941
* 5 2941
+ 26667 26668
= 26669 1
+ 289 26665
+ 2941 26668
= 26672 25020
= 26668 1
+ 52 26270
+ 23160 397
+ 1 397
= 26676 26677
refl 26675
law 26679
subst 26678 52 1 23220 26680
spec 23227 1 23228
subst 26674 26675 26473 26681 26682
refl 26671
law 26684
subst 26673 26665 26473 26683 26685
+ 1 26668
= 26669 26687
= 26667 1
+ 25139 218
= 26690 1
+ 51 55
+ 51 218
= 26693 289
refl 26692
law 26695
subst 26694 55 1 2930 26696
= 26690 2934
refl 25160
law 26699
subst 26698 25139 51 25154 26700
subst 26691 26692 289 26697 26701
spec 25161 1 25162
subst 26689 25160 289 26702 26703
refl 26666
law 26705
subst 26688 25159 289 26704 26706
subst 26670 26671 26663 26686 26707
spec 2944 289 26652
subst 26662 26666 26663 26708 26709
subst 26662 26663 26475 26664 26710
* 289 193
* 2941 6
= 26713 2942
refl 26712
law 26715
subst 26714 193 289 12472 26716
* 1 6
= 26289 26718
refl 26286
law 26720
subst 26719 193 289 12472 26721
subst 26659 26712 26660 26717 26722
subst 26659 26660 26475 26711 26723
refl 26656
law 26725
subst 26658 26286 26475 26724 26726
* 1 26289
= 26290 26728
refl 26287
law 26730
subst 26729 193 289 12472 26731
subst 26472 26656 26476 26727 26732
subst 26472 26476 26284 26655 26733
refl 26288
law 26735
subst 26471 26287 26284 26734 26736
subst 26293 26453 26294 26470 26737
subst 26293 26294 26285 26452 26738
subst 26292 26288 26285 26739 26736
+ 51 289
+ 51 26473
* 26741 26742
+ 51 2941
+ 51 26477
* 26744 26745
= 26746 1
+ 1 26482
+ 51 26748
+ 26742 26749
+ 5 26484
+ 51 26751
+ 26745 26752
= 26753 1
+ 26473 26749
+ 51 26755
+ 26477 26752
+ 51 26757
= 26758 289
= 26757 1
+ 26270 26749
+ 1 26761
+ 397 26752
+ 5 26763
= 26764 8
= 26763 1
+ 26270 26748
+ 51 26767
+ 397 26751
+ 51 26769
= 26770 289
= 26769 1
spec 26506 26482 26507
subst 26772 26500 26282 26511 26773
refl 26768
law 26775
subst 26771 26767 26282 26774 26776
spec 26342 26748 26349
subst 26766 26768 26310 26777 26778
refl 26762
law 26780
subst 26765 26761 26310 26779 26781
spec 26513 26749 26514
subst 26760 26762 26311 26782 26783
subst 26760 26311 26284 26312 26784
refl 26756
law 26786
subst 26759 26755 26284 26785 26787
+ 26745 1
+ 51 26512
= 26789 26790
spec 25022 26473 25023
spec 26791 26749 26792
subst 26754 26756 26285 26788 26793
* 51 26742
* 289 26742
+ 26795 26796
* 51 26745
* 2941 26745
+ 26798 26799
= 26800 1
+ 26742 26796
+ 26745 26799
= 26803 26789
= 26799 1
+ 1 26278
+ 26742 26806
+ 5 26295
+ 26745 26808
= 26809 1
+ 26473 26806
+ 51 26811
+ 26477 26808
+ 51 26813
= 26814 289
= 26813 1
+ 26270 26806
+ 1 26817
+ 397 26808
+ 5 26819
= 26820 8
spec 26506 26278 26507
refl 26818
law 26823
subst 26821 26817 26482 26822 26824
spec 26513 26806 26514
subst 26816 26818 26748 26825 26826
refl 26812
law 26828
subst 26815 26811 26748 26827 26829
spec 26791 26806 26792
subst 26810 26812 26749 26830 26831
* 1 26742
+ 26795 26833
* 5 26745
+ 26798 26835
= 26836 1
+ 26742 26833
+ 26745 26835
= 26839 26789
= 26835 1
+ 52 26555
+ 23160 26557
= 26843 1
+ 1 26555
+ 5 26557
= 26846 8
refl 26845
law 26848
subst 26847 26555 26278 26564 26849
+ 1 26557
= 26843 26851
refl 26842
law 26853
subst 26852 52 1 23220 26854
subst 26844 26845 26806 26850 26855
spec 23227 26473 23228
subst 26841 26842 26806 26856 26857
refl 26838
law 26859
subst 26840 26833 26806 26858 26860
+ 1 26835
= 26836 26862
= 26798 1
+ 25139 26596
+ 25139 26598
= 26866 1
+ 51 26596
+ 51 26598
= 26869 289
refl 26868
law 26871
subst 26870 26596 26473 26625 26872
= 26866 26629
refl 26865
law 26875
subst 26874 25139 51 25154 26876
subst 26867 26868 26742 26873 26877
spec 25161 26473 25162
subst 26864 26865 26742 26878 26879
refl 26834
law 26881
subst 26863 26795 26742 26880 26882
subst 26837 26838 26807 26861 26883
spec 2944 26742 26652
subst 26805 26834 26807 26884 26885
subst 26805 26807 26749 26832 26886
refl 26802
law 26888
subst 26804 26796 26749 26887 26889
+ 1 26799
= 26800 26891
refl 26797
law 26893
subst 26892 26795 26742 26880 26894
subst 26801 26802 26750 26890 26895
* 26744 1
+ 55 2942
= 26897 26898
spec 2945 289 2946
spec 26899 26742 26900
subst 26747 26797 26750 26896 26901
subst 26747 26750 26285 26794 26902
* 193 1
s 26904
* 26741 26905
* 26744 26275
= 26907 26897
= 26275 1
+ 26473 51
+ 26477 51
= 26911 1
+ 51 26270
+ 1 26913
spec 2893 26270 2895
+ 26270 51
+ 1 26916
+ 397 51
+ 5 26918
= 26919 8
= 26340 26677
spec 15 26270 2870
spec 26921 51 26922
refl 26917
law 26924
subst 26920 26916 26913 26923 26925
spec 26513 51 26514
subst 26912 26917 26914 26926 26927
subst 26912 26914 26742 26915 26928
s 26473
= 1 26911
+ 26473 0
s 26932
+ 26477 0
s 26934
= 26935 193
add0 26473
law 26937
refl 26933
law 26939
subst 26936 26932 26473 26938 26940
addS 26473 0
law 26942
subst 26912 26933 26930 26941 26943
refl 26910
law 26945
subst 26931 26910 26930 26944 26946
= 26275 193
= 26274 1
* 289 1
* 2941 5
= 26951 1
+ 55 26270
+ 218 397
= 26954 26677
refl 26953
law 26956
subst 26955 55 1 2930 26957
spec 2944 1 26652
subst 26952 26953 26473 26958 26959
= 26274 64
refl 26904
law 26962
subst 26961 193 289 12472 26963
subst 26949 26950 26473 26960 26964
refl 26905
law 26966
subst 26948 26904 26473 26965 26967
subst 26909 26930 26910 26947 26968
subst 26909 26910 26742 26929 26969
refl 26906
law 26971
subst 26908 26905 26742 26970 26972
* 1 26275
= 26276 26974
s 193
= 11625 1
+ 289 51
+ 2941 51
= 26979 1
+ 51 2897
+ 51 2899
= 26982 289
refl 26981
law 26984
subst 26983 2897 289 2903 26985
spec 25021 51 25574
subst 26980 26981 26741 26986 26987
s 289
= 1 26979
+ 289 0
s 26991
+ 2941 0
s 26993
= 26994 193
add0 289
law 26996
refl 26992
law 26998
subst 26995 26991 289 26997 26999
addS 289 0
law 27001
subst 26980 26992 26989 27000 27002
refl 26978
law 27004
subst 26990 26978 26989 27003 27005
= 11625 193
refl 26976
law 27008
subst 27007 193 289 12472 27009
subst 26977 26989 26978 27006 27010
subst 26977 26978 26741 26988 27011
* 26976 26905
refl 27013
law 27014
subst 26975 26976 26741 27012 27015
subst 26277 26906 26743 26973 27016
subst 26277 26743 26285 26903 27017
subst 26277 26285 26288 26740 27018
subst 26273 193 5 11474 27019
mp 26266 26267 27020
intro 27021
mp 26263 2870 27022
intro 27023
gen 27024
mp 196 19421 27025
intro 27026
dne 27027
intro 27028
gen 27029
mp 405 26257 27030
intro 27031
mp 192 11416 19298
intro 27033
gen 27034
mp 396 27032 27035
intro 27036
imp 383 89
all 27038
= 21813 17
imp 27040 89
all 27041
imp 27042 89
imp 27043 89
imp 673 27044
imp 27045 89
imp 27046 89
all 27047
imp 27048 89
* 193 5
spec 373 27050 2870
spec 27049 17 27051
imp 681 89
all 27053
imp 27054 89
spec 27053 1 2870
imp 21820 681
* 438 1
+ 27058 5
= 27059 569
imp 27060 89
all 27061
imp 27062 89
imp 27063 89
imp 19666 27064
imp 27065 89
imp 27066 19675
all 27067
= 376 576
imp 27069 89
all 27070
imp 27071 89
imp 27072 89
imp 242 27073
imp 27074 89
= 576 244
imp 27076 89
all 27077
imp 27078 89
imp 27079 89
imp 242 27080
imp 27081 89
imp 27075 27082
all 27083
all 27084
spec 387 112 2870
spec 27085 17 27086
spec 27068 5 27087
spec 27057 1 27088
mp 383 27089 2870
mp 251 27056 27090
intro 27091
mp 27055 2870 27092
intro 27093
gen 27094
mp 27039 27052 27095
intro 27096
dne 27097
gen 27098
gen 27099
gen 27100
mp 394 27037 27101
intro 27102
mp 382 2870 21959
intro 27104
dne 27105
mp 242 2870 27106
mp 380 2870 2870
intro 27108
intro 27109
mp 382 2870 27110
intro 27111
dne 27112
spec 521 1 2870
= 1 21972
subst 27115 376 127 2870 21980
subst 8888 376 244 21981 27116
mp 245 27114 27117
intro 27118
mp 523 2870 27119
intro 27120
gen 27121
mp 379 27113 27122
intro 27123
dne 27124
mp 248 27107 27125
intro 27126
intro 27127
gen 27128
gen 27129
gen 27130
gen 27131
mp 388 27103 27132
intro 27133
= 362 168
imp 27135 89
all 27136
imp 27137 89
imp 27138 89
imp 360 27139
imp 27140 89
imp 27141 89
all 27142
imp 27143 89
imp 372 27144
all 27145
= 19428 0
imp 27147 89
all 27148
imp 27149 89
imp 27150 89
imp 5868 27151
imp 27152 89
imp 27153 89
all 27154
imp 27155 89
ind 372
+ 58 0
= 27158 0
imp 27159 89
all 27160
imp 27161 89
imp 27162 89
imp 293 27163
imp 27164 89
spec 27154 0 2870
mp 293 2870 25539
* 193 0
+ 27168 0
= 27169 0
spec 27160 0 2870
* 6 0
+ 27172 0
= 27173 1
mul0 193
law 27175
add0 27168
law 27177
subst 27174 27168 0 27176 27178
mp 27170 27171 27179
intro 27180
mp 27162 27167 27181
intro 27182
mp 27165 27166 27183
intro 27184
mp 27156 27157 27185
+ 628 5
= 27187 356
imp 27188 89
all 27189
imp 27190 89
imp 27191 89
imp 19443 27192
imp 27193 89
imp 27194 89
all 27195
imp 27196 89
mp 366 2870 2870
intro 27198
intro 27199
mp 368 2870 27200
intro 27201
dne 27202
+ 22010 5
= 27204 618
imp 27205 89
all 27206
imp 27207 89
imp 27208 89
imp 19458 27209
imp 27210 89
imp 27211 89
all 27212
imp 27213 89
= 6 356
imp 27215 89
= 19877 618
imp 27217 89
all 27218
imp 27219 89
+ 628 168
= 27221 356
imp 27222 89
all 27223
imp 27224 89
imp 27225 89
imp 27220 27226
imp 27227 89
spec 27212 6 2870
imp 10042 89
= 2097 5
imp 27231 89
all 27232
imp 27233 89
imp 27230 27234
imp 5892 27235
spec 210 6 2870
spec 27236 356 27237
mp 21170 27238 2870
mp 27216 27239 2870
mp 27220 2870 27240
+ 361 6
= 27242 168
spec 27223 1 2870
+ 625 168
= 27245 1
s 362
s 22002
= 27248 193
refl 27247
law 27250
subst 27249 362 17 2870 27251
addS 361 5
law 27253
subst 27246 27247 168 27252 27254
mp 27243 27244 27255
intro 27256
mp 27225 27241 27257
intro 27258
mp 27228 27229 27259
intro 27260
mp 27214 2870 27261
intro 27262
+ 628 0
= 27264 356
imp 27265 89
all 27266
imp 27267 89
imp 27268 89
imp 19000 27269
imp 27270 89
spec 27212 0 2870
spec 293 112 2870
mp 19000 2870 27273
* 356 193
+ 27275 0
= 27276 168
spec 27266 193 2870
+ 22419 0
= 27279 1
+ 361 356
= 22265 1
+ 64 1
+ 64 168
= 27283 27284
= 1 618
= 1 168
refl 6
law 27288
subst 27287 6 356 2870 27289
subst 27286 356 6 27290 9935
+ 58 6
refl 27292
law 27293
subst 27285 6 356 27291 27294
subst 27282 27242 168 27255 27295
mulS 356 1
law 27297
add0 27275
law 27299
subst 27280 27275 27281 27298 27300
subst 27280 27281 168 27296 27301
mp 27277 27278 27302
intro 27303
mp 27268 27274 27304
intro 27305
mp 27271 27272 27306
intro 27307
mp 27214 2870 27308
intro 27309
mp 27216 27263 27310
intro 27311
dne 27312
mp 27214 2870 27313
intro 27314
gen 27315
mp 365 27203 27316
intro 27317
dne 27318
intro 27319
mp 368 2870 22157
intro 27321
dne 27322
mp 360 27320 27323
mp 27197 2870 27324
intro 27325
gen 27326
mp 371 2870 27327
intro 27328
dne 27329
intro 27330
gen 27331
mp 27146 27186 27332
gen 27333
mp 374 27134 27334
intro 27335
imp 2095 341
imp 302 27337
all 27338
imp 27339 345
imp 27340 89
imp 27341 89
imp 302 27342
imp 27343 89
imp 27344 89
all 27345
imp 27346 89
imp 353 27347
all 27348
imp 2138 341
imp 302 27350
all 27351
imp 27352 200
imp 27353 89
imp 27354 89
imp 302 27355
imp 27356 89
imp 27357 89
all 27358
imp 27359 89
ind 353
= 59 168
imp 27362 89
all 27363
imp 27364 89
imp 2138 27365
imp 302 27366
all 27367
imp 102 89
imp 27368 27369
imp 27370 89
imp 27371 89
imp 293 27372
imp 27373 89
spec 27358 193 2870
spec 9609 0 10324
mp 302 27376 2870
mp 2138 27377 2870
mp 2134 11601 27378
intro 27379
dne 27380
intro 27381
intro 27382
gen 27383
mp 27368 2870 27384
mp 102 27385 21795
intro 27386
mp 27371 27167 27387
intro 27388
mp 27374 27375 27389
intro 27390
mp 27360 27361 27391
imp 11765 341
imp 302 27393
all 27394
imp 27395 11501
imp 27396 89
imp 27397 89
imp 302 27398
imp 27399 89
imp 27400 89
all 27401
imp 27402 89
* 5 168
= 289 27404
imp 27405 89
all 27406
imp 27407 89
* 17 356
= 59 27409
imp 27410 89
all 27411
imp 27412 89
imp 2095 27413
imp 302 27414
all 27415
= 113 27404
imp 27417 89
all 27418
imp 27419 89
imp 27420 89
imp 27416 27421
imp 27422 89
imp 27423 89
imp 27408 27424
imp 27425 89
spec 27401 26718 2870
spec 308 6 15758
mp 302 27428 2870
mp 2091 27429 11799
mp 27408 2870 27430
imp 27287 89
= 70 112
imp 27433 89
all 27434
imp 27435 89
= 70 148
imp 27437 89
all 27438
imp 27439 89
imp 27436 27440
spec 322 1 2870
spec 321 5 27442
spec 27441 168 27443
imp 421 473
imp 302 27445
spec 27446 1 2870
mp 302 27447 2870
spec 324 17 3912
spec 209 168 22510
mp 2095 27450 2870
mp 27432 27451 2870
mp 360 27449 27452
mp 337 27448 27453
mp 341 27444 27454
mp 27413 2870 27455
intro 27456
= 64 27404
spec 27411 5 2870
= 12439 27409
subst 1748 1 168 2870 5617
* 1 356
= 361 27462
spec 66 168 2870
spec 27463 5 27464
subst 27460 168 1 27461 27465
mp 27458 27459 27466
intro 27467
mp 27413 2870 27468
intro 27469
mp 27432 27457 27470
intro 27471
dne 27472
intro 27473
intro 27474
gen 27475
mp 27416 2870 27476
= 8 27404
imp 27478 89
all 27479
imp 27480 89
spec 8834 1 8835
spec 9440 26718 27482
mp 121 27483 2870
spec 332 1 2870
spec 331 6 27485
mp 2091 27486 11799
mp 27481 27484 27487
mp 27420 27477 27488
intro 27489
mp 27423 27431 27490
intro 27491
mp 27426 27427 27492
intro 27493
intro 27494
mp 121 2870 2870
intro 27496
intro 27497
mp 346 2870 27498
intro 27499
dne 27500
mp 121 27495 27501
intro 27502
mp 344 2870 2870
intro 27504
intro 27505
mp 346 2870 27506
intro 27507
dne 27508
mp 344 27503 27509
intro 27510
mp 347 2870 2870
intro 27512
intro 27513
mp 349 2870 27514
intro 27515
dne 27516
mp 347 27511 27517
intro 27518
mp 349 2870 21131
intro 27520
dne 27521
mp 302 27519 27522
intro 27523
mp 350 27524 2870
mp 27403 2870 27525
intro 27526
gen 27527
mp 352 2870 27528
intro 27529
dne 27530
intro 27531
gen 27532
mp 27349 27392 27533
gen 27534
mp 355 27336 27535
intro 27536
+ 8294 1
= 27538 69
imp 27539 89
all 27540
imp 27541 89
= 25 8294
imp 27543 89
all 27544
imp 27545 89
= 113 8296
imp 27547 89
all 27548
imp 27549 89
= 8752 5
imp 27551 89
all 27552
imp 27553 89
imp 27554 121
imp 27550 27555
spec 9441 23160 9442
spec 27556 59 27557
= 5 23160
spec 22517 23160 22518
= 1 8294
refl 23160
law 27562
subst 27561 23160 5 16706 27563
mp 27559 27560 27564
mp 27546 27558 27565
= 8752 148
imp 27567 89
all 27568
imp 27569 89
imp 302 27570
imp 9713 27571
all 9719
= 8092 148
imp 27574 89
all 27575
imp 27576 89
imp 108 27577
imp 19040 27578
all 27579
all 27580
spec 157 5 2870
spec 27581 5 27582
spec 27573 51 27583
spec 27572 1 27584
mp 21162 27585 21164
mp 302 27586 2870
mp 27542 27566 27587
intro 27588
gen 27589
gen 27590
mp 333 27537 27591
intro 27592
+ 10046 1
= 27594 2899
imp 27595 89
all 27596
imp 27597 89
= 17025 18
imp 27599 89
all 27600
imp 27601 89
imp 27602 9438
all 27603
spec 166 5 2870
spec 27604 1 27605
spec 164 51 27606
= 169 2899
imp 27608 89
all 27609
imp 27610 89
= 27594 168
imp 27612 89
all 27613
imp 27614 89
+ 6195 1
= 27616 356
imp 27617 89
all 27618
imp 27619 89
= 27616 5
imp 27621 89
all 27622
imp 27623 89
imp 5892 27624
imp 27620 27625
+ 6200 1
= 27627 17
imp 27628 89
all 27629
imp 27630 89
= 27627 5
imp 27632 89
all 27633
imp 27634 89
imp 108 27635
imp 27631 27636
all 27637
spec 125 2899 2870
spec 27638 6 27639
spec 27626 2897 27640
= 2899 6
imp 10048 27624
spec 110 2899 2870
spec 27643 6 27644
subst 27287 6 2941 10065 27289
subst 10048 2941 6 27646 10045
mp 27642 27645 27647
mp 27615 27641 27648
= 7 2899
imp 27650 89
all 27651
imp 27652 89
imp 186 5892
imp 19048 27654
spec 17741 193 17742
spec 27655 2897 27656
mp 173 27657 2870
= 193 2897
spec 12445 2897 12446
subst 12450 2897 289 2903 12463
subst 12444 289 2897 27661 12472
mp 27659 27660 27662
mp 27653 27658 27663
mp 27611 27649 27664
mp 27598 27607 27665
intro 27666
gen 27667
gen 27668
mp 326 27593 27669
intro 27670
= 7942 406
imp 27672 89
all 27673
imp 27674 89
* 112 64
= 27676 69
spec 27673 64 2870
* 127 2139
= 27679 1
* 311 5
* 994 17
= 27682 12439
refl 27681
law 27684
subst 27683 311 17 2870 27685
= 1 27682
spec 16374 5 16907
subst 27687 27681 27676 27688 27685
subst 27680 27681 69 27686 27689
mp 27677 27678 27690
intro 27691
mp 27675 2870 27692
intro 27693
gen 27694
mp 314 2870 27695
intro 27696
dne 27697
intro 27698
gen 27699
gen 27700
gen 27701
mp 323 27671 27702
intro 27703
+ 25139 1
= 27705 69
imp 27706 89
all 27707
imp 27708 89
= 289 25139
imp 27710 89
all 27711
imp 27712 89
= 27705 5
imp 27714 89
all 27715
imp 27716 89
imp 27717 302
imp 27713 27718
spec 9610 25139 9611
spec 27719 59 27720
= 51 25139
= 51 1
imp 27723 302
spec 110 51 2870
spec 27724 25139 27725
= 1 25139
refl 25139
law 27728
subst 27727 25139 51 25154 27729
mp 27722 27726 27730
mp 27713 27721 27731
= 27705 148
imp 27733 89
all 27734
imp 27735 89
imp 302 27736
imp 550 27737
= 6880 994
imp 27739 89
all 27740
imp 27741 89
imp 108 27742
imp 417 27743
all 27744
spec 22727 5 22728
spec 27745 51 27746
spec 27738 1 27747
mp 298 27748 2870
mp 302 27749 2870
mp 27709 27732 27750
intro 27751
intro 27752
gen 27753
gen 27754
mp 310 27704 27755
intro 27756
gen 19320
mp 294 27757 27758
intro 27759
= 51 225
imp 27761 89
all 27762
imp 27763 89
imp 27764 89
imp 223 27765
imp 27766 89
= 51 244
imp 27768 89
all 27769
imp 27770 89
imp 27771 89
imp 242 27772
imp 27773 89
s 1969
+ 27775 1
= 27776 258
imp 27777 89
all 27778
imp 27779 89
+ 263 1969
= 51 27781
imp 27782 89
all 27783
imp 27784 89
imp 27785 89
imp 27780 27786
imp 27787 89
imp 27774 27788
imp 236 27789
all 27790
all 27791
imp 27767 89
imp 27792 27793
imp 27794 89
imp 27795 89
imp 27767 27796
imp 27797 89
imp 27798 89
all 27799
imp 27800 89
spec 285 51 2870
s 25139
= 217 27803
imp 27804 89
all 27805
imp 27806 89
* 1 27803
+ 27808 51
= 51 27809
imp 27810 89
all 27811
imp 27812 89
imp 27813 89
imp 27807 27814
imp 27815 89
* 168 51
s 27817
= 7 27818
imp 27819 89
all 27820
imp 27821 89
* 1 27818
+ 27823 5
= 51 27824
imp 27825 89
all 27826
imp 27827 89
imp 27828 89
imp 27822 27829
imp 27830 89
+ 18674 1
* 256 51
s 27833
= 27832 27834
imp 27835 89
all 27836
imp 27837 89
* 1 27834
+ 27839 1921
= 51 27840
imp 27841 89
all 27842
imp 27843 89
imp 27844 89
imp 27838 27845
imp 27846 89
imp 27831 27847
imp 236 27848
all 27849
all 27850
imp 27816 89
imp 27851 27852
imp 27853 89
imp 27854 89
imp 27816 27855
imp 27856 89
spec 27799 51 2870
+ 216 0
= 27859 27803
spec 27805 0 2870
= 27859 1
= 1 27803
= 27803 1
= 27803 193
refl 27803
law 27866
subst 27865 25139 51 25154 27867
subst 27864 216 2920 2966 27868
subst 27863 27803 2920 27869 27867
+ 2920 0
add0 2920
law 27872
= 27859 2995
refl 27859
law 27875
subst 27874 216 2920 2966 27876
subst 27862 27871 2920 27873 27877
subst 27862 2920 27803 27870 27878
mp 27860 27861 27879
intro 27880
mp 27807 2870 27881
* 0 27803
+ 27883 51
= 51 27884
spec 27811 0 2870
= 1 27884
= 27884 1
= 27884 2897
= 27883 1
* 0 2920
spec 49 2920 2870
= 27883 48
refl 27883
law 27894
subst 27893 27803 2920 27869 27895
subst 27890 27891 0 27892 27896
refl 27884
law 27898
subst 27889 27883 0 27897 27899
subst 27888 11390 51 11391 27900
subst 27887 27884 51 27901 27899
mp 27885 27886 27902
intro 27903
mp 27813 27882 27904
intro 27905
mp 27816 2870 27906
mp 27851 2870 21226
mp 27816 27908 27906
intro 27909
mp 27854 27907 27910
intro 27911
mp 27857 27858 27912
intro 27913
mp 27801 27802 27914
intro 27915
gen 27916
mp 288 27760 27917
intro 27918
spec 17741 1 17742
spec 5894 5 27920
spec 20154 1 20155
mp 108 27922 2870
mp 187 27923 2870
mp 186 27921 27924
mp 204 27925 2870
mp 21207 21208 27926
intro 27927
dne 27928
intro 27929
intro 27930
gen 27931
gen 27932
mp 215 27919 27933
intro 27934
spec 1027 1 2870
+ 618 5
= 27937 1
= 1 133
refl 135
law 27940
subst 27939 135 17 2870 27941
subst 942 17 135 27942 17439
= 27937 128
+ 51 10021
+ 112 193
+ 127 6
= 1 27947
= 27947 1
+ 127 2941
= 27950 1
+ 51 9983
= 27952 289
spec 6197 1 6198
refl 17005
law 27955
subst 27953 113 10021 27954 27956
+ 127 289
+ 51 128
= 27958 27959
spec 23547 51 23548
spec 27960 1 27961
subst 27951 17005 27945 27957 27962
= 27947 128
refl 27946
law 27965
subst 27964 193 289 12472 27966
subst 27949 17004 27945 27963 27967
subst 27948 27946 27945 27968 27966
+ 6192 1
+ 17002 5
= 27971 1
+ 17002 1
= 27973 27959
spec 25022 112 25023
spec 27974 1 27975
subst 27972 17005 27945 27957 27976
= 27937 13
refl 722
law 27979
subst 27978 356 6192 6227 27980
subst 27938 27970 27945 27977 27981
subst 27938 27945 27946 27969 27982
subst 27944 193 5 11474 27983
subst 27938 135 17 27943 27984
mp 2318 27936 27985
intro 27986
mp 1029 2870 27987
intro 27988
gen 27989
mp 196 11417 27990
intro 27991
dne 27992
mp 2321 2870 27993
intro 27994
= 112 113
subst 27996 0 1 10794 16743
subst 1766 25 5 2870 27997
mp 37 2870 27998
intro 27999
dne 28000
mp 2321 2870 28001
intro 28002
mp 192 27995 28003
intro 28004
dne 28005
mp 2321 2870 28006
intro 28007
gen 28008
mp 107 2870 28009
intro 28010
dne 28011
intro 28012
intro 28013
gen 28014
gen 28015
mp 211 27935 28016
intro 28017
= 8 168
imp 28019 89
all 28020
imp 28021 89
imp 1997 28022
all 28023
imp 206 28024
all 28025
imp 97 89
imp 28027 2138
all 28028
ind 206
mp 97 2870 5900
intro 28031
dne 28032
intro 28033
gen 28034
mp 28029 28030 28035
= 25 356
imp 28037 89
all 28038
imp 28039 89
spec 175 1 2870
spec 174 17 28041
imp 11501 421
spec 28043 1 2870
imp 692 19024
spec 175 17 2870
spec 28045 1 28046
mp 121 28047 2870
subst 2325 193 5 11474 28048
mp 2321 2870 28049
intro 28050
mp 345 28044 28051
mp 337 28042 28052
subst 11765 193 5 11474 28053
mp 28040 2870 28054
intro 28055
gen 28056
mp 196 11417 28057
intro 28058
dne 28059
mp 28022 2870 28060
intro 28061
spec 97 6 2870
subst 2095 0 1 10794 28063
mp 28022 2870 28064
intro 28065
mp 192 28062 28066
intro 28067
dne 28068
intro 28069
gen 28070
intro 28071
gen 28072
mp 28026 28036 28073
mp 207 28018 28074
intro 28075
= 193 0
imp 28077 89
= 6 193
imp 28079 89
all 28080
imp 28081 89
imp 28078 28082
imp 198 28083
all 28084
imp 1900 89
= 0 193
imp 28087 89
all 28088
imp 28089 89
imp 28086 28090
ind 198
mp 1900 2870 5674
intro 28093
dne 28094
intro 28095
mp 28091 28092 28096
= 193 193
spec 28080 1 2870
refl 193
law 28100
mp 28098 28099 28101
intro 28102
intro 28103
intro 28104
gen 28105
mp 28085 28097 28106
mp 199 28076 28107
intro 28108
mp 186 27921 2870
spec 110 1 2870
spec 109 5 28111
subst 961 5 1 2870 7151
mp 1748 28112 28113
mp 204 28110 28114
mp 21207 21208 28115
intro 28116
intro 28117
gen 28118
gen 28119
mp 190 28109 28120
intro 28121
nz 1
law 28123
+ 5 193
= 28125 10049
+ 1 6
= 28127 2995
imp 28128 2086
= 16032 13
= 168 5
imp 28130 28131
all 28132
spec 46 193 2870
spec 28133 0 28134
spec 28129 5 28135
+ 17 6
= 28137 1
= 1 10051
refl 10049
law 28140
subst 28139 10049 5 10055 28141
subst 25553 5 10049 28142 2870
+ 17 2941
= 28144 1
+ 17 289
= 28146 25562
spec 23391 51 23392
spec 28147 1 28148
subst 28145 2892 25550 25560 28149
= 28137 25
refl 28125
law 28152
subst 28151 193 289 12472 28153
subst 28138 2891 25550 28150 28154
subst 28138 25550 7 25572 28155
subst 28138 7 10049 28143 28156
mp 28126 28136 28157
mp 28077 28124 28158
mp 89 2870 28159
intro 28160
gen 28161
mp 179 2870 28162
intro 28163
dne 28164
intro 28165
gen 28166
mp 182 28122 28167
intro 28168
spec 19046 1 2870
= 10148 193
= 1 135
refl 25
law 28173
subst 28172 25 5 2870 28174
subst 961 5 25 28175 7151
= 10148 1
+ 51 42
s 25
= 1 10149
= 10149 1
+ 42 51
+ 5 112
+ 28183 51
= 28184 1
+ 1 10017
spec 2893 17 2895
+ 1 10046
+ 5 6195
= 28189 8
refl 28188
law 28191
subst 28190 10046 10017 16979 28192
+ 28183 1
= 28194 23389
spec 22 17 2910
spec 28195 51 28196
subst 28185 28188 28186 28193 28197
subst 28185 28186 28178 28187 28198
s 42
= 1 28184
+ 42 0
s 28202
+ 28183 0
s 28204
= 28205 193
add0 42
law 28207
refl 28203
law 28209
subst 28206 28202 42 28208 28210
addS 42 0
law 28212
subst 28185 28203 28200 28211 28213
refl 28182
law 28215
subst 28201 28182 28200 28214 28216
= 10149 193
spec 10022 1 10023
refl 28179
law 28220
subst 28218 25 42 28219 28221
subst 28181 28200 28182 28217 28222
subst 28181 28182 28178 28199 28223
subst 28180 28179 28178 28224 28221
+ 6192 5
= 28226 1
+ 51 135
= 28228 289
refl 25562
law 28230
subst 28229 25 42 28219 28231
= 27970 17005
spec 25022 17 25023
spec 28233 1 28234
subst 28227 25562 28178 28232 28235
= 10148 13
refl 169
law 28238
subst 28237 168 10017 16992 28239
subst 28177 25561 28178 28236 28240
subst 28177 28178 28179 28225 28241
subst 28171 25 5 28176 28242
mp 170 28170 28243
intro 28244
mp 19048 2870 28245
intro 28246
gen 28247
mp 107 2870 28248
intro 28249
dne 28250
intro 28251
gen 28252
gen 28253
mp 176 28169 28254
intro 28255
spec 130 1 2870
+ 113 5
= 28258 18
= 17025 113
= 9983 112
imp 28260 28261
= 20692 8
= 20691 5
imp 28263 28264
all 28265
spec 40 113 2870
spec 28266 17 28267
spec 28262 5 28268
+ 9983 17
= 28270 1
+ 1 28183
+ 133 5
= 1 28273
= 28273 1
+ 16948 5
= 28276 1
+ 5 10021
spec 32 112 23407
+ 17 9983
= 28280 25
refl 23389
law 28282
subst 28281 113 10021 27954 28283
+ 16948 1
+ 17 128
= 28285 28286
spec 23074 112 23075
spec 28287 1 28288
subst 28277 23389 28278 28284 28289
subst 28277 28278 28272 28279 28290
= 28273 13
spec 6197 5 6198
refl 159
law 28294
subst 28292 135 28183 28293 28295
subst 28275 28194 28272 28291 28296
subst 28274 159 28272 28297 28295
+ 10021 5
+ 5 127
+ 28300 17
= 28301 1
+ 1 135
+ 5 133
= 28304 8
refl 28303
law 28306
subst 28305 135 28183 28293 28307
+ 28300 1
= 28309 17008
spec 22 112 2910
spec 28310 5 28311
subst 28302 28303 28272 28308 28312
= 28270 42
refl 28258
law 28315
subst 28314 113 10021 27954 28316
subst 28271 28299 28272 28313 28317
subst 28271 28272 159 28298 28318
subst 28271 159 18 2870 28319
mp 28259 28269 28320
mp 114 28257 28321
intro 28322
mp 132 2870 28323
intro 28324
gen 28325
mp 162 2870 28326
intro 28327
dne 28328
intro 28329
gen 28330
gen 28331
gen 28332
mp 167 28256 28333
intro 28334
= 9695 146
imp 28336 89
all 28337
imp 28338 89
= 18756 1289
imp 28340 89
all 28341
imp 28342 89
+ 1921 7942
+ 1289 28344
= 28345 146
spec 28341 28344 2870
+ 16346 64
+ 15495 28348
= 28349 1209
= 1 22968
refl 532
law 28352
subst 28351 532 127 2870 28353
subst 5955 127 532 28354 8893
* 22968 5
+ 16346 28356
+ 15495 28357
* 22968 1
= 28358 28359
= 1 9983
refl 113
law 28362
subst 28361 113 17 2870 28363
subst 942 17 113 28364 17439
= 28358 1
+ 1921 854
+ 10376 28367
+ 64 28368
* 532 113
* 22968 9983
= 1 28371
= 28371 1
+ 5 252
* 28374 10021
+ 17 569
* 28376 28300
= 28377 1
+ 64 1921
+ 10376 854
+ 28379 28380
+ 2139 16346
+ 1088 19609
+ 28382 28383
= 28384 1
+ 1921 28380
+ 64 28386
+ 16346 28383
+ 2139 28388
= 28389 9918
+ 16346 10359
+ 1088 16418
= 28391 28392
spec 25976 10376 25977
spec 28393 854 28394
refl 28387
law 28396
subst 28390 28386 28368 28395 28397
+ 28382 1
+ 2139 16418
= 28399 28400
spec 23885 1921 23886
spec 28401 28380 28402
subst 28385 28387 28369 28398 28403
* 5 10021
* 252 10021
+ 28405 28406
* 17 28300
* 569 28300
+ 28408 28409
= 28410 1
+ 28379 28406
+ 28382 28409
= 28413 28399
= 28409 1
+ 10820 1289
+ 15534 15495
= 28417 1
+ 10376 1289
+ 1088 15495
= 28420 10359
spec 16036 112 16037
refl 28419
law 28423
subst 28421 1289 854 28422 28424
+ 1 15495
= 28417 28426
refl 28416
law 28428
subst 28427 10820 10376 16038 28429
subst 28418 28419 28380 28425 28430
spec 16412 112 16413
subst 28415 28416 28380 28431 28432
refl 28412
law 28434
subst 28414 28406 28380 28433 28435
+ 1 28409
= 28410 28437
= 28408 1
+ 59 1921
+ 69 16346
= 28441 16347
refl 28440
law 28443
subst 28442 59 64 25062 28444
spec 23176 1 23177
spec 72 112 28446
subst 28439 28440 28379 28445 28447
refl 28407
law 28449
subst 28438 28405 28379 28448 28450
subst 28411 28412 28381 28436 28451
* 28376 1
+ 70 16034
= 28453 28454
* 135 1
+ 311 59
= 28456 28457
all 28458
spec 80 5 2870
spec 28459 252 28460
spec 28455 10021 28461
subst 28378 28407 28381 28452 28462
subst 28378 28381 28369 28404 28463
* 28374 113
* 28376 9983
= 28466 28453
refl 28465
law 28468
subst 28467 113 10021 27954 28469
* 1 9983
= 28371 28471
spec 16205 5 16206
refl 28370
law 28474
subst 28472 532 28374 28473 28475
subst 28373 28465 28375 28470 28476
subst 28373 28375 28369 28464 28477
subst 28372 28370 28369 28478 28475
+ 10376 1921
+ 64 28480
+ 854 28481
+ 1088 16346
+ 2139 28483
+ 19609 28484
= 28485 1
+ 854 28480
+ 64 28487
+ 19609 28483
+ 2139 28489
= 28490 9918
= 28489 1
+ 854 1921
+ 10376 28493
+ 19609 16346
+ 1088 28495
= 28496 10359
+ 19609 1
+ 1 19609
= 28498 28499
spec 15 854 2870
spec 28500 1921 28501
refl 28494
law 28503
subst 28497 28493 28367 28502 28504
+ 19609 10359
+ 1088 28498
= 28506 28507
+ 19636 8
+ 19636 1
+ 5 28510
= 28509 28511
all 28512
spec 34 854 2870
spec 28513 10376 28514
spec 28508 1921 28515
subst 28492 28494 28368 28505 28516
refl 28488
law 28518
subst 28491 28487 28368 28517 28519
+ 19609 9918
+ 2139 28498
= 28521 28522
spec 28513 64 28514
spec 28523 28480 28524
subst 28486 28488 28369 28520 28525
* 532 1
+ 1921 28527
+ 854 28528
+ 19609 28357
= 28530 28498
= 28357 1
+ 64 10376
+ 1921 28533
+ 2139 1088
+ 16346 28535
= 28536 1
+ 1921 10376
+ 64 28538
+ 16346 1088
+ 2139 28540
= 28541 9918
spec 18664 10376 18665
refl 28539
law 28544
subst 28542 28538 28480 28543 28545
+ 16346 9918
= 28547 28400
spec 25976 64 25977
spec 28548 10376 28549
subst 28537 28539 28481 28546 28550
= 28357 16418
= 28356 1
* 28374 1
* 28376 5
= 28555 1
+ 59 10820
+ 69 15534
= 28558 1
+ 64 10820
+ 2139 15534
= 28561 9918
refl 28560
law 28563
subst 28562 10820 10376 16038 28564
= 28558 16218
refl 28557
law 28567
subst 28566 59 64 25062 28568
subst 28559 28560 28533 28565 28569
spec 28455 1 28461
subst 28556 28557 28533 28570 28571
= 28356 64
refl 28527
law 28574
subst 28573 532 28374 28473 28575
subst 28553 28554 28533 28572 28576
refl 28528
law 28578
subst 28552 28527 28533 28577 28579
subst 28532 28534 28481 28551 28580
refl 28529
law 28582
subst 28531 28528 28481 28581 28583
+ 1 28357
= 28358 28585
+ 1289 28528
refl 28587
law 28588
subst 28586 1289 854 28422 28589
subst 28366 28529 28482 28584 28590
subst 28366 28482 28369 28526 28591
subst 28366 28369 28370 28479 28592
subst 28360 113 17 28365 28593
subst 28350 532 127 28355 28594
mp 28346 28347 28595
intro 28596
mp 28343 2870 28597
intro 28598
gen 28599
mp 116 2870 28600
intro 28601
dne 28602
mp 28339 2870 28603
intro 28604
gen 28605
mp 131 2870 28606
intro 28607
dne 28608
intro 28609
intro 28610
gen 28611
gen 28612
gen 28613
gen 28614
mp 158 28335 28615
intro 28616
+ 10117 1
= 28618 133
imp 28619 89
all 28620
imp 28621 89
+ 1292 1
= 28623 10117
imp 28624 89
all 28625
imp 28626 89
+ 10117 8
= 28628 133
spec 28625 8 2870
+ 1292 18
= 28631 10021
+ 22968 1
= 28631 28633
= 28631 1
+ 5 16999
+ 1 28636
+ 532 113
+ 22968 9983
= 1 28639
= 28639 1
+ 28374 10021
+ 28376 28300
= 28643 1
+ 1 16999
+ 5 28645
spec 32 16999 23407
+ 252 10021
+ 5 28648
+ 569 28300
+ 17 28650
= 28651 25
= 28650 1
+ 1 10117
+ 5 1292
= 28655 8
spec 16205 112 16206
refl 28654
law 28658
subst 28656 10117 16999 28657 28659
+ 576 8
+ 5 9001
= 28661 28662
all 28663
spec 34 252 2870
spec 28664 1 28665
spec 16971 112 28666
subst 28653 28654 28645 28660 28667
refl 28649
law 28669
subst 28652 28648 28645 28668 28670
+ 28376 1
+ 17 8821
= 28672 28673
spec 23074 252 23075
spec 28674 10021 28675
subst 28644 28649 28646 28671 28676
subst 28644 28646 28637 28647 28677
+ 28374 113
+ 28376 9983
= 28680 28672
refl 28679
law 28682
subst 28681 113 10021 27954 28683
+ 1 9983
= 28639 28685
refl 28638
law 28687
subst 28686 532 28374 28473 28688
subst 28641 28679 28642 28684 28689
subst 28641 28642 28637 28678 28690
subst 28640 28638 28637 28691 28688
+ 16999 13
+ 127 569
+ 28694 23118
= 28695 1
+ 1 28374
+ 112 28697
+ 5 28376
+ 127 28699
= 28700 1
+ 112 28374
+ 1 28702
+ 127 28376
+ 5 28704
= 28705 8
+ 127 25
= 28707 28286
spec 23547 5 23548
spec 28708 252 28709
refl 28703
law 28711
subst 28706 28702 28636 28710 28712
spec 17009 28374 23555
subst 28701 28703 28637 28713 28714
+ 252 13
+ 112 28716
+ 569 23118
+ 127 28718
= 28719 128
= 28718 1
+ 1 532
+ 5 22968
= 28723 8
refl 28722
law 28725
subst 28724 532 28374 28473 28726
spec 16971 5 28666
subst 28721 28722 28697 28727 28728
refl 28717
law 28730
subst 28720 28716 28697 28729 28731
+ 28694 1
+ 127 8821
= 28733 28734
+ 532 1
= 28736 23544
all 28737
spec 23 112 2870
spec 28738 252 28739
spec 28735 13 28740
subst 28696 28717 28698 28732 28741
subst 28696 28698 28637 28715 28742
+ 16999 8
+ 28694 18
= 28745 28733
refl 28744
law 28747
subst 28746 8 13 23350 28748
+ 1 18
= 28631 28750
refl 28628
law 28752
subst 28751 10117 16999 28657 28753
subst 28635 28744 28693 28749 28754
subst 28635 28693 28637 28743 28755
subst 28635 28637 28638 28692 28756
subst 28634 113 17 28365 28757
subst 28632 532 127 28355 28758
mp 28629 28630 28759
intro 28760
mp 28627 2870 28761
intro 28762
gen 28763
mp 116 2870 28764
intro 28765
dne 28766
mp 28622 2870 28767
intro 28768
gen 28769
mp 131 2870 28770
intro 28771
dne 28772
intro 28773
intro 28774
gen 28775
gen 28776
gen 28777
gen 28778
mp 145 28617 28779
intro 28780
= 17007 17
spec 19038 8 2870
+ 252 18
= 28784 1
= 28784 13
= 1 20691
subst 28787 9983 112 2870 20817
subst 5940 112 9983 28788 6346
+ 1 28300
+ 20691 5
= 1 28791
= 28791 1
+ 20980 5
= 28794 1
+ 5 6196
spec 32 127 23407
+ 17 532
= 28798 25
spec 16960 1 16961
refl 17008
law 28801
subst 28799 128 6196 28800 28802
+ 20980 1
+ 17 2244
= 28804 28805
spec 23074 127 23075
spec 28806 1 28807
subst 28795 17008 28796 28803 28808
subst 28795 28796 28790 28797 28809
= 28791 13
spec 16960 5 16961
refl 17025
law 28813
subst 28811 9983 28300 28812 28814
subst 28793 28309 28790 28810 28815
subst 28792 17025 28790 28816 28814
+ 127 13
+ 252 23118
= 28819 1
+ 5 20691
= 28821 8
refl 28685
law 28823
subst 28822 9983 28300 28812 28824
spec 16972 1 16973
spec 23546 5 28826
subst 28820 28685 28790 28825 28827
= 28784 2244
refl 17007
law 28830
subst 28829 8 13 23350 28831
subst 28785 28818 28790 28828 28832
subst 28785 28790 17025 28817 28833
subst 28786 9983 112 28789 28834
subst 28785 113 17 28365 28835
mp 28782 28783 28836
intro 28837
mp 19040 2870 28838
intro 28839
gen 28840
mp 116 2870 28841
intro 28842
dne 28843
mp 9438 2870 28844
intro 28845
gen 28846
mp 116 2870 28847
intro 28848
dne 28849
intro 28850
intro 28851
gen 28852
gen 28853
gen 28854
mp 126 28781 28855
intro 28856
= 10049 1
spec 106 0 2870
= 10051 1
subst 28860 5 1 2870 10055
mp 28858 28859 28861
intro 28862
intro 28863
gen 28864
gen 28865
mp 111 28857 28866
intro 28867
= 2897 193
spec 100 51 2870
= 1 6
subst 28871 193 289 12472 28101
subst 12451 289 193 28872 2903
mp 28869 28870 28873
intro 28874
gen 28875
mp 103 28868 28876
intro 28877
spec 95 1 2870
mp 3 28879 18908
intro 28880
gen 28881
mp 98 28878 28882
intro 28883
= 2995 1
spec 90 0 2870
mp 28885 28886 12455
intro 28887
gen 28888
mp 93 28884 28889
intro 28890
* 69 193
* 5 193
* 17 28893
= 28892 28894
imp 84 28895
all 28896
* 59 0
* 5 11397
= 28898 28899
ind 84
* 69 0
= 28902 1
= 7820 70
= 1 7869
mul0 1
law 28906
refl 11397
law 28908
subst 28905 11397 0 28907 28909
refl 7869
law 28911
subst 28904 0 11397 28910 28912
= 1 7820
subst 28914 7869 0 7884 28912
subst 2531 7869 28899 28913 28915
mul0 59
law 28917
subst 28903 0 28899 28916 28918
mp 28900 28901 28919
* 406 6
= 28921 1
+ 82 69
* 406 5
+ 28924 406
= 28925 1
+ 83 69
+ 26199 406
= 28928 1
+ 59 5
* 17 28930
+ 69 17
* 112 28932
= 28933 311
= 1 2363
mulS 5 1
law 28936
refl 28893
law 28938
subst 28935 28893 28930 28937 28939
refl 28931
law 28941
subst 28934 28930 28893 28940 28942
= 1 28933
* 112 894
+ 26199 311
= 28945 28946
spec 8318 59 8319
spec 28947 5 28948
subst 28944 28931 28927 28949 28942
subst 28929 28931 28894 28943 28950
= 28925 10032
refl 28923
law 28953
subst 28952 82 83 2870 28954
subst 28926 28927 28894 28951 28955
mulS 69 1
law 28957
subst 28922 28923 28894 28956 28958
intro 28959
gen 28960
mp 28897 28920 28961
gen 28962
gen 28963
mp 87 28891 28964
intro 28965
* 9990 5
= 28967 1
* 1 18
* 5 9990
= 28970 1
+ 12439 64
+ 1921 2139
= 28973 1
+ 70 64
+ 148 2139
= 28976 1070
spec 66 1 2870
spec 65 5 28978
refl 28975
law 28980
subst 28977 64 59 28979 28981
= 28973 9908
spec 65 17 28978
refl 28972
law 28985
subst 28983 12439 70 28984 28986
subst 28974 28975 77 28982 28987
* 5 113
+ 1921 59
= 28989 28990
spec 73 17 23212
spec 28991 5 28992
subst 28971 28972 77 28988 28993
* 9990 1
* 1 9990
= 28995 28996
spec 66 18 2870
spec 28997 1 28998
subst 28968 28969 77 28994 28999
gen 29000
gen 29001
gen 29002
mp 81 28966 29003
intro 29004
* 17 28125
* 17 193
+ 69 29007
= 29006 29008
imp 72 29009
all 29010
* 5 2995
+ 59 7869
= 29012 29013
ind 72
* 17 10049
= 29016 1
= 69 1
+ 59 0
+ 69 0
= 29020 894
refl 29019
law 29022
subst 29021 0 7869 28915 29023
= 1 29020
add0 59
law 29026
subst 29025 29019 59 29027 29023
subst 29018 29019 29013 29024 29028
= 29016 70
refl 29012
law 29031
subst 29030 2995 1 12455 29032
subst 29017 59 29013 29029 29033
mp 29014 29015 29034
* 112 28137
= 29036 1
* 17 9
s 18
* 112 29039
= 29040 1
+ 68 17
* 112 18
+ 29043 112
= 29044 1
+ 71 17
+ 406 148
+ 29047 112
= 29048 1
+ 70 17
+ 69 29050
+ 148 112
+ 406 29052
= 29053 915
* 112 6
= 1 29055
mulS 17 1
law 29057
refl 29007
law 29059
subst 29056 29007 29050 29058 29060
refl 29051
law 29062
subst 29054 29050 29007 29061 29063
+ 29047 1
+ 406 1070
= 29065 29066
+ 18131 1
+ 984 8
= 29068 29069
all 29070
spec 23 69 2870
spec 29071 70 29072
spec 29067 17 29073
subst 29049 29051 29008 29064 29074
= 29044 10021
refl 29042
law 29077
subst 29076 68 71 2870 29078
subst 29045 29046 29008 29075 29079
mulS 17 8
law 29081
subst 29041 29042 29008 29080 29082
= 29036 311
addS 5 1
law 29085
refl 29006
law 29087
subst 29084 28125 9 29086 29088
subst 29037 29038 29008 29083 29089
intro 29090
gen 29091
mp 29011 29035 29092
gen 29093
gen 29094
mp 75 29005 29095
intro 29096
= 28893 27050
imp 65 29098
all 29099
= 11397 48
ind 65
= 7869 1
= 1 18910
spec 49 1 2870
refl 48
law 29106
subst 29104 48 0 29105 29107
subst 29103 0 48 29108 28907
mp 29101 29102 29109
= 2363 1
= 28932 1
+ 64 5
* 6 17
= 1 29114
spec 62 1 2870
spec 61 5 29116
refl 27050
law 29118
subst 29115 27050 29113 29117 29119
= 28932 42
refl 28930
law 29122
subst 29121 59 64 2870 29123
subst 29112 29113 27050 29120 29124
subst 29111 28930 27050 29125 28937
intro 29126
gen 29127
mp 29100 29110 29128
gen 29129
mp 67 29097 29130
intro 29131
* 6 193
+ 28893 193
= 29133 29134
imp 61 29135
all 29136
+ 11397 0
= 27168 29138
ind 61
= 27172 1
= 1 7870
add0 11397
law 29143
refl 29138
law 29145
subst 29142 29138 11397 29144 29146
subst 2531 11397 29138 29147 28910
subst 29141 0 29138 29148 27176
mp 29139 29140 29149
* 168 6
= 29151 1
+ 19061 168
= 29153 1
+ 60 6
+ 69 5
+ 29156 168
= 29157 1
+ 60 5
s 29159
+ 29156 17
s 29161
= 29162 1
+ 28930 1
s 29164
+ 28932 5
s 29166
= 29167 1
+ 28930 193
+ 28932 6
= 29170 28127
refl 29169
law 29172
subst 29171 28930 28893 28940 29173
= 1 29170
addS 28930 1
law 29176
subst 29175 29169 29165 29177 29173
subst 29168 29169 29134 29174 29178
= 29162 193
+ 29156 1
+ 894 5
= 29181 29182
+ 502 1
+ 915 5
= 29184 29185
all 29186
spec 29 59 2870
spec 29187 1 29188
spec 29183 5 29189
refl 29160
law 29191
subst 29180 29159 29164 29190 29192
subst 29163 29165 29134 29179 29193
addS 60 5
law 29195
subst 29158 29160 29134 29194 29196
= 29153 16032
subst 29198 58 60 2870 27294
subst 29154 29155 29134 29197 29199
mulS 6 1
law 29201
subst 29152 27292 29134 29200 29202
intro 29203
gen 29204
mp 29137 29150 29205
gen 29206
mp 63 29132 29207
intro 29208
* 51 193
= 29210 193
imp 56 29211
all 29212
* 51 0
= 29214 0
ind 56
mul0 51
law 29217
mp 29215 29216 29218
* 51 6
= 29220 1
+ 55 51
+ 218 51
= 29223 1
+ 55 0
s 29225
+ 218 0
s 29227
= 29228 1
subst 12465 55 1 2870 12467
= 29228 193
add0 55
law 29232
refl 29226
law 29234
subst 29231 29225 55 29233 29235
subst 29229 12440 193 29230 29236
addS 55 0
law 29238
subst 29224 29226 193 29237 29239
mulS 51 1
law 29241
subst 29221 29222 193 29240 29242
intro 29243
gen 29244
mp 29213 29219 29245
mp 57 29209 29246
intro 29247
= 23160 1
+ 11397 1
+ 7869 5
= 29251 1
= 29251 13
refl 29250
law 29254
subst 29253 11397 0 28907 29255
subst 29252 2 1 18908 29256
mulS 1 0
law 29258
subst 29249 29250 1 29257 29259
gen 29260
mp 54 29248 29261
intro 29262
* 0 193
= 29264 0
imp 49 29265
all 29266
* 0 0
= 29268 0
ind 49
mul0 0
law 29271
mp 29269 29270 29272
* 0 6
= 29274 1
+ 48 0
+ 18910 0
= 29277 1
add0 48
law 29279
subst 29278 48 0 2870 29280
mulS 0 1
law 29282
subst 29275 29276 0 29281 29283
intro 29284
gen 29285
mp 29267 29273 29286
mp 50 29263 29287
intro 29288
= 113 25
imp 29290 5939
= 128 8
imp 29292 3061
all 29293
spec 40 17 2870
spec 29294 5 29295
spec 29291 1 29296
= 135 1
= 28183 1
spec 14 5 2902
subst 29299 13 8 29300 2870
subst 29298 42 8 29301 28219
mp 36 29297 29302
intro 29303
gen 29304
gen 29305
gen 29306
mp 47 29289 29307
intro 29308
+ 17 193
= 29310 28125
imp 29311 37
imp 38 29312
all 29313
= 10049 2995
imp 29315 104
ind 38
subst 28860 2995 1 12455 2870
subst 1001 10049 1 29318 28142
intro 29319
mp 29316 29317 29320
= 28179 9
inj 25 8
law 29323
+ 112 6
= 29325 1
subst 29326 28125 9 29086 2870
= 1 29325
addS 17 1
law 29329
refl 29310
law 29331
subst 29328 29310 28179 29330 29332
subst 28181 29310 9 29327 29333
mp 29322 29324 29334
mp 36 2870 29335
intro 29336
intro 29337
gen 29338
mp 29314 29321 29339
gen 29340
gen 29341
mp 41 29309 29342
intro 29343
+ 112 18
= 29345 1
+ 9990 5
= 29347 1
+ 23118 1
+ 17 112
+ 29350 1
= 29351 23805
spec 23074 17 23075
spec 29352 1 29353
= 29347 13
spec 10022 5 10023
refl 19
law 29357
subst 29355 18 23118 29356 29358
subst 29348 29349 31 29354 29359
= 1 29347
+ 9990 1
= 29362 23804
spec 17027 5 17028
spec 29363 1 29364
subst 29361 19 20 29365 29358
subst 29346 19 31 29360 29366
gen 29367
gen 29368
gen 29369
mp 35 29344 29370
intro 29371
+ 17 13
+ 135 17
= 1 29374
spec 17027 1 17028
spec 23073 5 29376
refl 26
law 29378
subst 29375 26 29373 29377 29379
= 29345 113
refl 20
law 29382
subst 29381 8 13 23350 29383
subst 29346 29373 26 29380 29384
subst 29348 20 26 29385 29365
gen 29386
gen 29387
gen 29388
mp 30 29372 29389
intro 29390
+ 18 193
+ 17 28125
= 29392 29393
imp 21 29394
all 29395
+ 8 0
+ 5 2995
= 29397 29398
ind 21
+ 18 0
= 29401 1
= 18 25
= 1 10049
refl 2995
law 29405
subst 29404 2995 1 12455 29406
refl 8
law 29408
subst 29403 1 2995 29407 29409
add0 8
law 29411
subst 29402 8 29398 29410 29412
mp 29399 29400 29413
+ 9990 6
= 29415 1
s 19
s 29347
= 29418 1
s 20
s 29345
= 29421 1
+ 17 9
+ 112 29039
= 29424 113
= 1 28137
subst 29426 28125 9 29086 28153
refl 29423
law 29428
subst 29425 9 28125 29427 29429
= 1 29424
addS 17 8
law 29432
subst 29431 29423 29420 29433 29429
subst 29422 29423 29393 29430 29434
= 29418 193
refl 29417
law 29437
subst 29436 19 20 2870 29438
subst 29419 29420 29393 29435 29439
addS 18 1
law 29441
subst 29416 29417 29393 29440 29442
intro 29443
gen 29444
mp 29396 29414 29445
gen 29446
gen 29447
mp 24 29391 29448
intro 29449
= 28125 25545
imp 14 29451
all 29452
= 2995 2
ind 14
+ 0 5
= 1 29456
refl 2
law 29458
subst 29457 2 1 18908 29459
subst 28858 1 2 29460 12455
mp 29454 29455 29461
= 29039 1
s 13
= 1 25548
spec 11 1 2870
spec 10 5 29466
subst 29465 25545 29464 29467 25578
= 29039 193
refl 9
law 29470
subst 29469 8 13 2870 29471
subst 29463 29464 25545 29468 29472
subst 28138 9 25545 29473 29086
intro 29474
gen 29475
mp 29453 29462 29476
gen 29477
mp 16 29450 29478
intro 29479
+ 6 193
s 28125
= 29481 29482
imp 10 29483
all 29484
+ 193 0
= 29486 12452
ind 10
+ 6 0
= 29489 1
subst 28079 1 2995 29407 28101
add0 193
law 29492
subst 29490 193 12452 29491 29493
mp 29487 29488 29494
+ 168 6
= 29496 1
s 7
s 25551
= 29499 1
s 9
s 29039
= 29502 193
refl 29501
law 29504
subst 29503 9 28125 29427 29505
= 29499 193
refl 29498
law 29508
subst 29507 7 9 2870 29509
subst 29500 29501 29482 29506 29510
addS 6 1
law 29512
subst 29497 29498 29482 29511 29513
intro 29514
gen 29515
mp 29485 29495 29516
gen 29517
mp 12 29480 29518
intro 29519
+ 0 193
= 29521 193
imp 3 29522
all 29523
= 7879 0
ind 3
mp 29525 29526 7881
+ 0 6
= 29528 1
s 2
s 29456
= 29531 193
refl 29530
law 29533
subst 29532 2 1 2870 29534
addS 0 1
law 29536
subst 29529 29530 193 29535 29537
intro 29538
gen 29539
mp 29524 29527 29540
mp 4 29520 29541"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n8) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ (n19 * (Nat.succ (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n9) + n18) = (Nat.succ ((Nat.succ n8) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n9 = 0) → (n10 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n10) + n16) = n4) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n11 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n11) + n16) = n5) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n12 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n12) + n16) = n6) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n15 = n12)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n15) = n12) → False)) → False) → False)) → False)) → False)) → False) → ((((n10 = 0) → (n15 = (n1 * n14))) → (((((n11 = 0) → (n15 = (n2 * n13))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = 0) → (n15 = n0))))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = (Nat.succ 0)) → (n15 = n1))))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = 0) → (n15 = n2))))) → ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = (Nat.succ 0)) → (n15 = n3))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n8) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ (n19 * (Nat.succ (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n9) + n18) = (Nat.succ ((Nat.succ n8) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n9 = 0) → (n10 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n10) + n16) = n4) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n11 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n11) + n16) = n5) → False)) → False) → False)) → False)) → False)) → False) → (((((n9 = 0) → (n12 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n9) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n9) → False)) → False) → ((((n9 * n12) + n16) = n7) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n13) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n14) = n11) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n15 = n12)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n16 : Nat, (((((Nat.succ (Nat.succ 0)) * n16) + n15) = n12) → False)) → False) → False)) → False)) → False)) → False) → ((((n10 = 0) → (n15 = (n1 * n14))) → (((((n11 = 0) → (n15 = (n2 * n13))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = 0) → (n15 = n0))))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = (Nat.succ 0)) → (n15 = n1))))) → ((((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = 0) → (n15 = n2))))) → ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = (Nat.succ 0)) → (n15 = n3))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))))))))))) → (n6 = n7))))))))))) → ((((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n0) + 0) = (n0 + n0)) → False)) → False)) → ((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) = ((n0 + n0) + (Nat.succ 0))) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n8)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ (n19 * (Nat.succ (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n9) + n18) = (Nat.succ ((Nat.succ n8) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n9)))))))) → ((((n9 = 0) → (n10 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n10) + n16) = n4))))) → ((((n9 = 0) → (n11 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n11) + n16) = n5))))) → ((((n9 = 0) → (n12 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n12) + n16) = n6))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n14) = n11))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n15 = n12)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n15) = n12))))) → (((n10 = 0) → (n15 = (n1 * n14))) ∧ (((n11 = 0) → (n15 = (n2 * n13))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = 0) → (n15 = n0))))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = (Nat.succ 0)) → (n15 = n1))))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = 0) → (n15 = n2))))) ∧ (((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = (Nat.succ 0)) → (n15 = n3))))))))))))))))))))))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n8)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ (n19 * (Nat.succ (Nat.succ 0)))) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n9) + n18) = (Nat.succ ((Nat.succ n8) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n8) * n17))) + n9)))))))) → ((((n9 = 0) → (n10 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n10) + n16) = n4))))) → ((((n9 = 0) → (n11 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n11) + n16) = n5))))) → ((((n9 = 0) → (n12 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n9)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n9)) ∧ (((n9 * n12) + n16) = n7))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n13 = n10)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n13) = n10))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n14 = n11)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n14) = n11))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n15 = n12)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ (Nat.succ 0)))) → ((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n16 : Nat, ((((Nat.succ (Nat.succ 0)) * n16) + n15) = n12))))) → (((n10 = 0) → (n15 = (n1 * n14))) ∧ (((n11 = 0) → (n15 = (n2 * n13))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = 0) → (n15 = n0))))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = 0) → ((n14 = (Nat.succ 0)) → (n15 = n1))))) ∧ ((((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = 0) → (n15 = n2))))) ∧ (((n10 = 0) → False) → (((n11 = 0) → False) → ((n13 = (Nat.succ 0)) → ((n14 = (Nat.succ 0)) → (n15 = n3))))))))))))))))))))))))) → (n6 = n7))))))))))) ∧ ((∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n0) + 0) = (n0 + n0)))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)) = ((n0 + n0) + (Nat.succ 0)))))))) :=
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
