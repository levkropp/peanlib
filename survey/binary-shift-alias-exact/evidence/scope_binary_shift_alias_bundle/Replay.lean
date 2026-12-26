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
+ 1 3
= 108 32
imp 109 9
all 110
imp 111 9
= 13 0
= 5 0
imp 113 114
= 31 39
imp 116 9
all 117
imp 118 9
* 32 13
+ 120 3
= 121 39
imp 122 9
imp 119 123
imp 124 9
imp 125 9
all 126
imp 127 9
imp 112 128
imp 129 9
imp 115 130
imp 131 9
= 2 0
= 3 0
imp 133 134
= 108 2
imp 136 9
all 137
imp 138 9
= 31 2
imp 140 9
all 141
imp 142 9
* 2 5
+ 144 3
= 145 13
imp 146 9
imp 143 147
imp 148 9
imp 149 9
all 150
imp 151 9
imp 139 152
imp 153 9
imp 135 154
imp 155 9
* 13 2
= 157 0
imp 158 134
* 32 2
= 108 160
imp 161 9
all 162
imp 163 9
* 39 2
= 31 165
imp 166 9
all 167
imp 168 9
* 160 5
+ 170 3
= 171 39
imp 172 9
imp 169 173
imp 174 9
imp 175 9
all 176
imp 177 9
imp 164 178
imp 179 9
imp 159 180
imp 181 9
imp 156 182
imp 132 183
imp 112 184
all 185
all 186
all 187
all 188
v n8
= 24 190
imp 191 9
all 192
imp 193 9
* 5 2
s 195
+ 196 3
= 197 55
imp 198 9
all 199
imp 200 9
+ 60 195
= 39 202
imp 203 9
all 204
imp 205 9
imp 206 9
imp 201 207
imp 208 9
imp 48 209
imp 194 210
all 211
all 212
s 25
* 214 5
s 215
= 74 216
imp 217 9
all 218
imp 219 9
* 3 216
+ 221 32
= 13 222
imp 223 9
all 224
imp 225 9
imp 226 9
imp 220 227
imp 228 9
imp 229 9
imp 213 230
imp 231 9
imp 232 9
imp 22 233
imp 234 9
imp 235 9
all 236
imp 237 9
imp 238 9
all 239
imp 240 9
* 39 3
= 13 242
imp 243 9
imp 241 244
imp 245 9
imp 246 9
all 247
imp 248 9
= 5 242
imp 250 9
imp 241 251
imp 252 9
imp 253 9
all 254
imp 255 9
= 5 3
imp 256 257
imp 249 258
all 259
all 260
all 261
all 262
imp 134 113
= 108 5
imp 265 9
all 266
imp 267 9
= 31 13
imp 269 9
all 270
imp 271 9
* 5 32
+ 273 3
v n5
= 274 275
imp 276 9
imp 272 277
imp 278 9
imp 279 9
all 280
imp 281 9
imp 268 282
imp 283 9
imp 264 284
imp 285 9
imp 286 9
imp 241 287
imp 288 9
imp 289 9
all 290
imp 291 9
imp 134 114
* 5 13
+ 294 3
= 295 275
imp 296 9
imp 272 297
imp 298 9
imp 299 9
all 300
imp 301 9
imp 268 302
imp 303 9
imp 293 304
imp 305 9
imp 306 9
imp 241 307
imp 308 9
imp 309 9
all 310
imp 311 9
imp 312 257
imp 292 313
all 314
all 315
all 316
all 317
+ 5 5
= 145 319
imp 320 9
imp 143 321
imp 322 9
imp 323 9
all 324
imp 325 9
imp 139 326
imp 327 9
imp 135 328
imp 329 9
all 330
+ 319 1
= 145 332
imp 333 9
imp 143 334
imp 335 9
imp 336 9
all 337
imp 338 9
imp 139 339
imp 340 9
imp 135 341
imp 342 9
all 343
imp 344 9
imp 331 345
imp 346 9
imp 347 9
imp 318 348
imp 349 9
imp 350 9
imp 263 351
imp 352 9
imp 353 9
imp 189 354
imp 355 9
imp 356 9
imp 107 357
imp 358 9"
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
= 17 0
= 5 0
imp 899 900
= 7 127
imp 902 89
all 903
imp 904 89
+ 406 1
= 906 127
imp 907 89
imp 905 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 550 913
imp 914 89
imp 901 915
imp 916 89
imp 898 917
all 918
all 919
all 920
all 921
= 619 112
imp 923 89
all 924
imp 925 89
s 133
+ 927 1
= 928 135
imp 929 89
all 930
imp 931 89
imp 108 932
imp 926 933
all 934
all 935
all 936
all 937
= 216 0
imp 939 191
= 289 216
imp 941 89
all 942
imp 943 89
= 7 216
imp 945 89
all 946
imp 947 89
* 216 5
+ 949 1
= 950 17
imp 951 89
imp 948 952
imp 953 89
imp 954 89
all 955
imp 956 89
imp 944 957
imp 958 89
imp 940 959
imp 960 89
* 17 216
= 962 0
imp 963 191
* 112 216
= 289 965
imp 966 89
all 967
imp 968 89
* 127 216
= 7 970
imp 971 89
all 972
imp 973 89
* 965 5
+ 975 1
= 976 127
imp 977 89
imp 974 978
imp 979 89
imp 980 89
all 981
imp 982 89
imp 969 983
imp 984 89
imp 964 985
imp 986 89
imp 961 987
imp 917 988
imp 550 989
all 990
all 991
all 992
all 993
* 5 569
s 995
+ 996 1
= 997 258
imp 998 89
all 999
imp 1000 89
+ 263 995
= 127 1002
imp 1003 89
all 1004
imp 1005 89
imp 1006 89
imp 1001 1007
imp 1008 89
imp 251 1009
imp 236 1010
all 1011
all 1012
= 722 219
imp 1014 89
all 1015
imp 1016 89
+ 224 112
= 17 1018
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 1017 1023
imp 1024 89
imp 1025 89
imp 1013 1026
imp 1027 89
imp 1028 89
imp 232 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
= 1 51
imp 1037 1038
all 1039
all 1040
= 722 859
imp 1042 89
all 1043
imp 1044 89
+ 864 112
= 17 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1045 1051
imp 1052 89
imp 1053 89
imp 853 1054
imp 1055 89
imp 1056 89
imp 232 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
= 169 576
imp 1066 89
all 1067
imp 1068 89
* 5 747
s 1070
+ 1071 1
= 1072 258
imp 1073 89
all 1074
imp 1075 89
+ 263 1070
= 127 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1076 1082
imp 1083 89
imp 251 1084
imp 1069 1085
all 1086
all 1087
* 620 5
s 1089
= 722 1090
imp 1091 89
all 1092
imp 1093 89
* 1 1090
+ 1095 112
= 17 1096
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
imp 1094 1101
imp 1102 89
imp 1103 89
imp 1088 1104
imp 1105 89
imp 1106 89
imp 232 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
* 1 112
= 5 1116
imp 1117 89
imp 1115 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
imp 1065 1123
all 1124
all 1125
all 1126
= 619 1090
imp 1128 89
all 1129
imp 1130 89
+ 1095 127
= 17 1132
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 1131 1137
imp 1138 89
imp 1139 89
imp 1088 1140
imp 1141 89
imp 1142 89
imp 232 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1115 104
imp 1151 1152
all 1153
all 1154
all 1155
all 1156
= 169 747
imp 1158 89
all 1159
imp 1160 89
* 5 216
s 1162
+ 1163 1
= 1164 258
imp 1165 89
all 1166
imp 1167 89
+ 263 1162
= 127 1169
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
imp 1168 1174
imp 1175 89
imp 251 1176
imp 1161 1177
all 1178
all 1179
* 846 5
s 1181
= 722 1182
imp 1183 89
all 1184
imp 1185 89
* 1 1182
+ 1187 112
= 17 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
imp 1186 1193
imp 1194 89
imp 1195 89
imp 1180 1196
imp 1197 89
imp 1198 89
imp 232 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
* 127 1
= 17 1208
imp 1209 89
imp 1207 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
= 5 1208
imp 1216 89
imp 1207 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1222 104
imp 1215 1223
all 1224
all 1225
all 1226
all 1227
= 722 252
imp 1229 89
all 1230
imp 1231 89
* 127 112
+ 1233 17
= 1234 252
imp 1235 89
imp 1232 1236
imp 1237 89
= 7 252
imp 1239 89
all 1240
imp 1241 89
* 127 5
+ 1243 1
= 1244 252
imp 1245 89
imp 1242 1246
imp 1247 89
= 112 5
= 17 1
imp 1250 89
imp 1249 1251
imp 1252 89
imp 1248 1253
imp 1238 1254
all 1255
all 1256
all 1257
all 1258
all 1259
all 1260
imp 899 191
+ 148 1
= 1263 127
imp 1264 89
imp 905 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 550 1270
imp 1271 89
imp 1262 1272
imp 1273 89
imp 1274 104
imp 917 1275
all 1276
all 1277
all 1278
all 1279
imp 191 899
* 5 112
+ 1282 1
= 1283 252
imp 1284 89
imp 436 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 302 1290
imp 1291 89
imp 1281 1292
imp 1293 89
imp 1294 89
imp 1207 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 191 900
* 5 17
+ 1302 1
= 1303 252
imp 1304 89
imp 436 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 302 1310
imp 1311 89
imp 1301 1312
imp 1313 89
imp 1314 89
imp 1207 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 104
imp 1300 1321
all 1322
all 1323
all 1324
all 1325
+ 5 5
= 950 1327
imp 1328 89
imp 948 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 944 1334
imp 1335 89
imp 940 1336
imp 1337 89
all 1338
+ 1327 51
= 950 1340
imp 1341 89
imp 948 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 944 1347
imp 1348 89
imp 940 1349
imp 1350 89
all 1351
imp 1352 89
imp 1339 1353
imp 1354 89
imp 1355 89
imp 1326 1356
imp 1357 89
imp 1358 89
imp 1228 1359
imp 1360 89
imp 1361 89
imp 994 1362
imp 1363 89
hyp
mp 893 1365 1365
mp 994 1365 1365
mp 1228 1365 1365
mp 1326 1365 1365
mp 1339 1365 1365
mp 1352 1370 1365
intro 1371
mp 1355 1369 1372
intro 1373
mp 1358 1368 1374
intro 1375
mp 1361 1367 1376
intro 1377
mp 1364 1366 1378
intro 1379
intro 1380
= 217 216
imp 1382 89
all 1383
imp 1384 89
* 216 1
+ 1386 51
+ 1 1
+ 1388 51
= 1387 1389
imp 1390 89
imp 1385 1391
imp 1392 89
imp 939 900
* 216 17
+ 1395 1
+ 17 17
+ 1397 51
= 1396 1398
imp 1399 89
imp 948 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 944 1405
imp 1406 89
imp 1394 1407
imp 1408 89
imp 1344 1409
= 950 1398
imp 1411 89
imp 948 1412
imp 1413 89
+ 112 112
+ 1415 51
= 1396 1416
imp 1417 89
imp 948 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 944 1423
imp 1424 89
imp 1394 1425
imp 1426 89
imp 1414 1427
all 1428
= 894 1416
imp 1430 89
imp 480 1431
imp 1432 89
+ 127 127
+ 1434 51
= 906 1435
imp 1436 89
imp 905 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
imp 550 1442
imp 1443 89
imp 901 1444
imp 1445 89
imp 1433 1446
all 1447
all 1448
spec 921 1389 1365
spec 1449 216 1450
spec 1429 1 1451
spec 1410 51 1452
spec 92 216 1365
mp 1385 1365 1454
+ 949 51
= 1456 1
+ 51 1388
= 1 1340
= 1340 1
+ 1 289
+ 5 289
+ 51 8
= 1462 1463
spec 34 1 1365
spec 33 51 1465
spec 1464 1 1466
+ 1 51
+ 1 1468
+ 5 51
+ 5 1470
= 1471 8
spec 15 1 1365
spec 14 51 1473
refl 1469
law 1475
subst 1472 1468 289 1474 1476
+ 1327 1
+ 5 8
= 1478 1479
spec 23 1 1365
spec 22 1 1481
spec 1480 51 1482
subst 1460 1469 1461 1477 1483
subst 1460 1461 1458 1467 1484
refl 1389
law 1486
subst 1459 1389 1458 1485 1487
= 1456 1468
= 949 1
+ 51 51
* 1491 1
* 1491 5
= 1493 1
+ 55 55
+ 218 218
= 1496 1
+ 1 55
+ 5 218
= 1499 8
spec 56 1 1365
refl 1498
law 1502
subst 1500 55 1 1501 1503
+ 1 218
= 1496 1505
refl 1495
law 1507
subst 1506 55 1 1501 1508
subst 1497 1498 1388 1504 1509
= 1492 1495
+ 51 5
* 1512 1
+ 55 59
= 1513 1514
all 1515
spec 80 51 1365
spec 1516 51 1517
spec 1511 1 1518
subst 1494 1495 1388 1510 1519
= 949 64
= 1 1491
= 1491 1
+ 51 0
s 1524
= 1525 193
add0 51
law 1527
refl 1525
law 1529
subst 1526 1524 51 1528 1530
addS 51 0
law 1532
subst 1523 1525 216 1531 1533
refl 1491
law 1535
subst 1522 1491 216 1534 1536
refl 1386
law 1538
subst 1521 216 1491 1537 1539
subst 1490 1492 1388 1520 1540
refl 1387
law 1542
subst 1489 1386 1388 1541 1543
subst 1457 1389 1458 1485 1544
subst 1457 1458 1389 1488 1545
mp 1390 1455 1546
intro 1547
mp 1393 1453 1548
gen 1549
mp 1352 1381 1550
intro 1551
+ 1386 0
= 1553 1388
imp 1554 89
imp 944 1555
imp 1556 89
= 1396 1397
imp 1558 89
imp 948 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 944 1564
imp 1565 89
imp 1394 1566
imp 1567 89
imp 1331 1568
= 950 1397
imp 1570 89
imp 948 1571
imp 1572 89
= 1396 1415
imp 1574 89
imp 948 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 944 1580
imp 1581 89
imp 1394 1582
imp 1583 89
imp 1573 1584
all 1585
= 894 1415
imp 1587 89
imp 480 1588
imp 1589 89
= 906 1434
imp 1591 89
imp 905 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 550 1597
imp 1598 89
imp 901 1599
imp 1600 89
imp 1590 1601
all 1602
all 1603
spec 921 1388 1365
spec 1604 216 1605
spec 1586 1 1606
spec 1569 0 1607
= 1491 216
spec 942 51 1365
= 1 216
refl 216
law 1612
subst 1611 216 1491 1537 1613
mp 1609 1610 1614
intro 1615
mp 944 1365 1616
+ 949 0
= 1618 1
+ 1388 0
add0 1388
law 1621
+ 1 0
= 1618 1623
refl 1553
law 1625
subst 1624 1386 1388 1541 1626
subst 1619 1620 1388 1622 1627
mp 1554 1617 1628
intro 1629
mp 1557 1608 1630
gen 1631
mp 1339 1552 1632
intro 1633
= 169 780
imp 1635 89
all 1636
imp 1637 89
imp 1638 1177
all 1639
all 1640
s 576
* 1642 5
s 1643
= 722 1644
imp 1645 89
all 1646
imp 1647 89
* 1 1644
+ 1649 112
= 17 1650
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
imp 1648 1655
imp 1656 89
imp 1657 89
imp 1641 1658
imp 1659 89
imp 1660 89
imp 232 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
= 1283 569
imp 1670 89
imp 436 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 302 1676
imp 1677 89
imp 1281 1678
imp 1679 89
imp 1680 89
imp 1669 1681
imp 1682 89
imp 1683 89
all 1684
= 112 17
imp 900 899
* 17 112
+ 1688 1
= 1689 569
imp 1690 89
imp 480 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 298 1696
imp 1697 89
imp 1687 1698
imp 1699 89
= 112 0
imp 900 1701
* 17 127
+ 1703 1
= 1704 569
imp 1705 89
imp 480 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 298 1711
imp 1712 89
imp 1702 1713
imp 1714 89
= 127 0
imp 899 1716
+ 854 1
= 1718 576
imp 1719 89
imp 905 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 550 1725
imp 1726 89
imp 1717 1727
imp 1728 89
= 1263 576
imp 1730 89
imp 905 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 550 1736
imp 1737 89
imp 1262 1738
imp 1739 89
= 127 1
imp 1740 1741
imp 1729 1742
imp 1701 900
= 147 747
imp 1745 89
imp 1242 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 417 1751
imp 1752 89
imp 1744 1753
imp 1754 89
imp 1701 191
= 1244 747
imp 1757 89
imp 1242 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 417 1763
imp 1764 89
imp 1756 1765
imp 1766 89
imp 1767 104
imp 1755 1768
all 1769
= 906 780
imp 1771 89
imp 905 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
imp 550 1777
imp 1778 89
imp 901 1779
imp 1780 89
= 1263 780
imp 1782 89
imp 905 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 550 1788
imp 1789 89
imp 1262 1790
imp 1791 89
imp 1792 104
imp 1781 1793
all 1794
all 1795
spec 1279 252 1365
spec 1796 5 1797
spec 1770 112 1798
spec 1743 17 1799
= 619 1644
imp 1801 89
all 1802
imp 1803 89
+ 1649 127
= 17 1805
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
imp 1804 1810
imp 1811 89
imp 1812 89
imp 1641 1813
imp 1814 89
imp 1815 89
imp 232 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1715 89
imp 1824 1825
mp 1715 1365 1365
intro 1827
intro 1828
mp 1826 1365 1829
intro 1830
dne 1831
mp 1715 1800 1832
imp 191 1701
* 5 127
+ 1835 1
= 1836 576
imp 1837 89
imp 436 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 302 1843
imp 1844 89
imp 1834 1845
imp 1846 89
= 1 17
v n10
= 169 1849
imp 1850 89
all 1851
imp 1852 89
imp 1853 1177
all 1854
all 1855
+ 620 1
s 747
* 1858 5
s 1859
= 1857 1860
imp 1861 89
all 1862
imp 1863 89
* 1 1860
+ 1865 252
= 17 1866
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 1864 1871
imp 1872 89
imp 1873 89
imp 1856 1874
imp 1875 89
imp 1876 89
imp 232 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
= 722 1860
imp 1886 89
all 1887
imp 1888 89
+ 1865 112
= 17 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 1889 1895
imp 1896 89
imp 1897 89
imp 1856 1898
imp 1899 89
imp 1900 89
imp 232 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 1250
imp 1885 1910
v n11
= 169 1912
imp 1913 89
all 1914
imp 1915 89
imp 1916 1177
all 1917
all 1918
s 780
* 1920 5
s 1921
= 619 1922
imp 1923 89
all 1924
imp 1925 89
* 1 1922
+ 1927 127
= 17 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1926 1933
imp 1934 89
imp 1935 89
imp 1919 1936
imp 1937 89
imp 1938 89
imp 232 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
= 722 1922
imp 1948 89
all 1949
imp 1950 89
+ 1927 112
= 17 1952
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
imp 1951 1957
imp 1958 89
imp 1959 89
imp 1919 1960
imp 1961 89
imp 1962 89
imp 232 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1971 104
imp 1947 1972
all 1973
imp 1069 1177
all 1975
all 1976
imp 1977 1140
imp 1978 89
imp 1979 89
imp 232 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1977 1104
imp 1989 89
imp 1990 89
imp 232 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 104
imp 1988 2000
all 2001
all 2002
spec 1156 216 1365
spec 2003 127 2004
spec 1974 5 2005
spec 1911 1 2006
mp 1824 1365 1365
intro 2008
intro 2009
mp 1826 1365 2010
intro 2011
dne 2012
mp 1824 2007 2013
mp 1669 1365 1365
intro 2015
intro 2016
mp 1682 1365 2017
intro 2018
dne 2019
mp 1669 2014 2020
refl 5
law 2022
subst 1848 5 1 2021 2023
mp 1680 1365 1365
intro 2025
intro 2026
mp 1682 1365 2027
intro 2028
dne 2029
subst 1847 1 5 2024 2030
mp 1700 1833 2031
mp 1686 1365 2032
intro 2033
gen 2034
mp 1685 1365 2035
intro 2036
dne 2037
mp 37 1365 2038
intro 2039
gen 2040
mp 1299 1365 2041
intro 2042
dne 2043
intro 2044
intro 2045
gen 2046
gen 2047
gen 2048
gen 2049
mp 1326 1634 2050
intro 2051
imp 899 89
mp 914 1365 1365
intro 2054
intro 2055
mp 916 1365 2056
intro 2057
dne 2058
= 0 17
imp 2060 89
= 2 112
imp 2062 89
all 2063
imp 2064 89
= 0 1
imp 2066 89
imp 2067 302
imp 97 2068
spec 210 0 1365
spec 2069 17 2070
spec 97 17 1365
mp 2065 2071 2072
refl 0
law 2074
subst 191 0 17 1365 2075
mp 899 1365 2076
intro 2077
mp 2061 2073 2078
mp 550 2059 2079
= 147 252
imp 2081 89
imp 1242 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 417 2087
imp 2088 89
imp 1744 2089
mp 2088 1365 1365
intro 2091
intro 2092
mp 2090 1365 2093
intro 2094
dne 2095
= 0 112
imp 2097 89
= 2 127
imp 2099 89
all 2100
imp 2101 89
spec 2069 112 2070
spec 97 112 1365
mp 2102 2103 2104
subst 191 0 112 1365 2075
mp 1701 1365 2106
intro 2107
mp 2098 2105 2108
mp 417 2096 2109
imp 1686 187
+ 1233 5
= 2112 252
imp 2113 89
imp 568 2114
imp 2115 89
= 722 569
imp 2117 89
all 2118
imp 2119 89
* 252 127
+ 2121 17
= 2122 569
imp 2123 89
imp 2120 2124
imp 2125 89
= 7 569
imp 2127 89
all 2128
imp 2129 89
* 252 112
+ 2131 1
= 2132 569
imp 2133 89
imp 2130 2134
imp 2135 89
= 127 112
imp 2137 1251
imp 2138 89
imp 2136 2139
imp 2126 2140
= 619 576
imp 2142 89
all 2143
imp 2144 89
* 569 252
+ 2146 112
= 2147 576
imp 2148 89
imp 2145 2149
imp 2150 89
= 7 576
imp 2152 89
all 2153
imp 2154 89
* 569 5
+ 2156 1
= 2157 576
imp 2158 89
imp 2155 2159
imp 2160 89
= 252 5
= 112 1
imp 2163 89
imp 2162 2164
imp 2165 89
imp 2161 2166
imp 2151 2167
all 2168
= 722 747
imp 2170 89
all 2171
imp 2172 89
* 576 569
+ 2174 17
= 2175 747
imp 2176 89
imp 2173 2177
imp 2178 89
= 7 747
imp 2180 89
all 2181
imp 2182 89
* 576 5
+ 2184 1
= 2185 747
imp 2186 89
imp 2183 2187
imp 2188 89
= 569 5
imp 2190 1251
imp 2191 89
imp 2189 2192
imp 2179 2193
all 2194
all 2195
= 722 780
imp 2197 89
all 2198
imp 2199 89
* 747 112
+ 2201 17
= 2202 780
imp 2203 89
imp 2200 2204
imp 2205 89
= 7 780
imp 2207 89
all 2208
imp 2209 89
* 747 5
+ 2211 1
= 2212 780
imp 2213 89
imp 2210 2214
imp 2215 89
imp 2216 1253
imp 2206 2217
all 2218
all 2219
all 2220
= 1234 1849
imp 2222 89
imp 1232 2223
imp 2224 89
= 1244 1849
imp 2226 89
imp 1242 2227
imp 2228 89
imp 2229 1253
imp 2225 2230
all 2231
all 2232
all 2233
all 2234
spec 1260 252 1365
spec 2235 127 2236
spec 2221 112 2237
spec 2196 5 2238
spec 2169 17 2239
spec 2141 1 2240
mp 2116 2241 1365
mp 2084 2242 1365
mp 1686 1365 1365
intro 2244
intro 2245
mp 2111 2243 2246
intro 2247
dne 2248
intro 2249
mp 2081 1365 1365
intro 2251
intro 2252
mp 2083 1365 2253
intro 2254
dne 2255
mp 2081 2250 2256
intro 2257
mp 1242 1365 1365
intro 2259
intro 2260
mp 2083 1365 2261
intro 2262
dne 2263
mp 1242 2258 2264
intro 2265
mp 2084 2266 1365
mp 1686 1365 2267
intro 2268
gen 2269
mp 2086 2110 2270
intro 2271
dne 2272
intro 2273
mp 907 1365 1365
intro 2275
intro 2276
mp 909 1365 2277
intro 2278
dne 2279
mp 907 2274 2280
intro 2281
mp 905 1365 1365
intro 2283
intro 2284
mp 909 1365 2285
intro 2286
dne 2287
mp 905 2282 2288
intro 2289
mp 910 2290 1365
mp 37 1365 2291
intro 2292
gen 2293
mp 912 2080 2294
intro 2295
dne 2296
mp 104 1365 2297
intro 2298
= 1 5
mp 1262 1365 1365
intro 2301
intro 2302
mp 1273 1365 2303
intro 2304
dne 2305
mp 899 2306 1365
refl 1
law 2308
subst 2300 1 0 2307 2309
mp 901 1365 1365
intro 2311
intro 2312
mp 916 1365 2313
intro 2314
dne 2315
mp 899 2316 1365
subst 1250 0 1 2310 2317
mp 104 1365 2318
intro 2319
mp 2053 2299 2320
intro 2321
dne 2322
intro 2323
intro 2324
gen 2325
gen 2326
gen 2327
gen 2328
mp 1280 2052 2329
intro 2330
= 252 193
imp 2332 89
all 2333
= 289 252
imp 2335 89
all 2336
imp 2337 89
spec 395 127 1365
= 289 356
imp 2340 89
all 2341
imp 2342 89
= 289 618
imp 2344 89
all 2345
imp 2346 89
= 619 5
imp 2348 89
all 2349
imp 2350 89
imp 2351 302
imp 2347 2352
imp 108 302
imp 298 2354
all 2355
spec 125 51 1365
spec 2356 168 2357
spec 2353 127 2358
imp 97 293
spec 175 0 1365
spec 2360 17 2361
mp 2065 2362 2072
mp 2343 2359 2363
mp 1232 1365 1365
intro 2365
intro 2366
mp 1237 1365 2367
intro 2368
dne 2369
mp 1232 2364 2370
mp 2338 2339 2371
= 127 17
imp 1249 89
imp 2373 2374
imp 2375 89
= 619 6
imp 2377 89
all 2378
imp 2379 89
* 193 127
+ 2381 112
= 2382 569
imp 2383 89
imp 2380 2384
imp 2385 89
* 193 17
+ 2387 5
= 2388 569
imp 2389 89
imp 173 2390
imp 2391 89
= 113 252
imp 2393 89
all 2394
imp 2395 89
+ 252 1
= 2397 112
imp 2398 89
all 2399
imp 2400 89
+ 569 1
= 2402 5
imp 2403 89
all 2404
imp 2405 89
= 8 569
imp 2407 89
all 2408
imp 2409 89
= 252 1
imp 2410 2411
imp 2406 2412
spec 214 127 1365
spec 2413 17 2414
= 722 168
imp 2416 89
all 2417
imp 2418 89
* 6 112
+ 2420 17
= 2421 576
+ 58 127
= 2423 576
imp 2424 421
imp 2422 2425
imp 2419 2426
= 619 356
imp 2428 89
all 2429
imp 2430 89
* 168 5
+ 2432 112
= 2433 747
* 168 1
+ 2435 252
= 2436 747
imp 2437 204
imp 2434 2438
imp 2431 2439
all 2440
= 1857 618
imp 2442 89
all 2443
imp 2444 89
* 356 5
+ 2446 127
= 2447 780
= 644 780
imp 2449 204
imp 2448 2450
imp 2445 2451
all 2452
all 2453
= 626 1849
= 629 1849
imp 2456 204
imp 2455 2457
imp 624 2458
all 2459
all 2460
all 2461
= 626 1912
= 629 1912
imp 2464 204
imp 2463 2465
imp 624 2466
all 2467
all 2468
all 2469
all 2470
spec 638 569 1365
spec 2471 1 2472
spec 2462 5 2473
spec 2454 112 2474
spec 2441 17 2475
spec 2427 127 2476
mp 173 2477 1365
mp 2389 2478 1365
mp 2383 2479 1365
mp 2401 2415 2480
= 1857 168
imp 2482 89
all 2483
imp 2484 89
* 6 252
+ 2486 127
= 2487 576
+ 58 17
= 2489 576
imp 2490 2410
imp 2488 2491
imp 2485 2492
+ 846 1
= 2494 356
imp 2495 89
all 2496
imp 2497 89
+ 2432 252
= 2499 747
+ 2435 112
= 2501 747
imp 2502 204
imp 2500 2503
imp 2498 2504
all 2505
+ 1642 1
= 2507 618
imp 2508 89
all 2509
imp 2510 89
+ 2446 569
= 2512 780
imp 2513 2450
imp 2511 2514
all 2515
all 2516
spec 2462 112 2473
spec 2517 5 2518
spec 2506 127 2519
spec 2493 17 2520
mp 2380 2521 1365
mp 2383 2522 1365
mp 2389 2523 1365
mp 2396 2481 2524
mp 2373 1365 2525
+ 2381 5
= 2382 2527
+ 1 127
= 2529 42
imp 2530 2373
+ 1 252
= 2532 13
imp 2533 2162
all 2534
spec 46 112 1365
spec 2535 5 2536
spec 2531 2381 2537
= 2487 1
= 576 1
= 2421 2489
= 1 252
refl 127
law 2543
subst 2542 127 17 2525 2544
refl 2388
law 2546
subst 2541 17 127 2545 2547
= 1 2421
subst 2549 2388 569 1365 2547
subst 2540 2388 2527 2548 2550
subst 2539 569 2527 2551 1365
mp 2528 2538 2552
mp 1249 2526 2553
intro 2554
intro 2555
mp 2389 1365 1365
intro 2557
intro 2558
mp 2391 1365 2559
intro 2560
dne 2561
mp 2389 2556 2562
intro 2563
mp 173 1365 1365
intro 2565
intro 2566
mp 2391 1365 2567
intro 2568
dne 2569
mp 173 2564 2570
intro 2571
= 722 5
imp 2573 89
all 2574
imp 2575 89
+ 1116 17
= 2577 576
imp 2578 89
imp 2576 2579
imp 2580 89
subst 2581 252 193 1365 1365
mp 2392 2572 2582
intro 2583
mp 2383 1365 1365
intro 2585
intro 2586
mp 2385 1365 2587
intro 2588
dne 2589
mp 2383 2584 2590
intro 2591
mp 2380 1365 1365
intro 2593
intro 2594
mp 2385 1365 2595
intro 2596
dne 2597
mp 2380 2592 2598
intro 2599
= 1857 5
imp 2601 89
all 2602
imp 2603 89
* 1 252
+ 2605 127
= 2606 576
imp 2607 89
imp 2604 2608
imp 2609 89
subst 2610 252 193 1365 1365
mp 2386 2600 2611
mp 2376 1365 2612
intro 2613
gen 2614
mp 2334 2372 2615
intro 2616
dne 2617
intro 2618
intro 2619
gen 2620
gen 2621
gen 2622
gen 2623
gen 2624
gen 2625
mp 1261 2331 2626
intro 2627
* 252 1
= 17 2629
imp 2630 89
imp 1669 2631
imp 2632 89
imp 2633 89
all 2634
* 252 5
* 569 17
= 2637 1
= 1 112
mp 2630 1365 1365
intro 2640
intro 2641
mp 2632 1365 2642
intro 2643
dne 2644
refl 17
law 2646
subst 2639 17 2629 2645 2647
* 569 1
= 2637 2649
= 112 2636
imp 2651 89
imp 1824 2652
mp 2653 1365 2010
intro 2654
dne 2655
mp 1824 2007 2656
mp 2632 1365 2017
intro 2658
dne 2659
mp 1669 2657 2660
refl 2636
law 2662
subst 2650 5 1 2661 2663
subst 2638 2629 17 2648 2664
mp 2651 1365 1365
intro 2666
intro 2667
mp 2653 1365 2668
intro 2669
dne 2670
subst 1741 2636 17 2665 2671
mp 1686 1365 2672
intro 2673
gen 2674
mp 2635 1365 2675
intro 2676
dne 2677
mp 37 1365 2678
intro 2679
gen 2680
mp 1214 1365 2681
intro 2682
dne 2683
intro 2684
intro 2685
gen 2686
gen 2687
gen 2688
gen 2689
mp 1228 2628 2690
intro 2691
= 169 1642
imp 2693 89
all 2694
imp 2695 89
imp 2696 1085
all 2697
all 2698
s 620
* 2700 5
s 2701
= 619 2702
imp 2703 89
all 2704
imp 2705 89
* 1 2702
+ 2707 127
= 17 2708
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
imp 2706 2713
imp 2714 89
imp 2715 89
imp 2699 2716
imp 2717 89
imp 2718 89
imp 232 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
= 722 2702
imp 2728 89
all 2729
imp 2730 89
+ 2707 112
= 17 2732
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
imp 2731 2737
imp 2738 89
imp 2739 89
imp 2699 2740
imp 2741 89
imp 2742 89
imp 232 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 104
imp 2727 2752
all 2753
all 2754
imp 1155 2755
all 2756
imp 236 830
all 2758
all 2759
= 619 219
imp 2761 89
all 2762
imp 2763 89
+ 224 127
= 17 2765
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
imp 2764 2770
imp 2771 89
imp 2772 89
imp 2760 2773
imp 2774 89
imp 2775 89
imp 232 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2760 1026
imp 2785 89
imp 2786 89
imp 232 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 104
imp 2784 2796
all 2797
all 2798
ind 1155
imp 236 1085
all 2801
all 2802
imp 2803 1026
imp 2804 89
imp 2805 89
imp 232 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 1038
spec 1040 17 1365
spec 2815 1 2816
mp 2795 2817 1365
subst 2300 1 51 2818 2309
spec 2815 5 2816
mp 2784 2820 1365
subst 1250 51 1 2819 2821
intro 2822
intro 2823
gen 2824
gen 2825
mp 2799 2800 2826
* 5 780
s 2828
+ 2829 1
= 2830 258
imp 2831 89
all 2832
imp 2833 89
+ 263 2828
= 127 2835
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
imp 2834 2840
imp 2841 89
imp 251 2842
imp 1161 2843
all 2844
all 2845
imp 2846 1196
imp 2847 89
imp 2848 89
imp 232 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
* 1 127
= 17 2858
imp 2859 89
imp 2857 2860
imp 2861 89
imp 2862 89
all 2863
= 169 1858
imp 2865 89
all 2866
imp 2867 89
imp 2868 2843
all 2869
all 2870
s 846
* 2872 5
s 2873
= 722 2874
imp 2875 89
all 2876
imp 2877 89
* 1 2874
+ 2879 112
= 17 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 2878 2885
imp 2886 89
imp 2887 89
imp 2871 2888
imp 2889 89
imp 2890 89
imp 232 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
* 5 1849
s 2900
+ 2901 1
= 2902 258
imp 2903 89
all 2904
imp 2905 89
+ 263 2900
= 127 2907
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
imp 2906 2912
imp 2913 89
imp 251 2914
imp 1638 2915
all 2916
all 2917
imp 2918 1658
imp 2919 89
imp 2920 89
imp 232 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
= 5 2605
imp 2930 89
imp 2929 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2899 2936
imp 850 2915
all 2938
all 2939
imp 2940 1054
imp 2941 89
imp 2942 89
imp 232 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
* 5 1912
s 2952
+ 2953 1
= 2954 258
imp 2955 89
all 2956
imp 2957 89
+ 263 2952
= 127 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 2958 2964
imp 2965 89
imp 251 2966
imp 1069 2967
all 2968
all 2969
imp 2970 1104
imp 2971 89
imp 2972 89
imp 232 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
* 1 569
= 5 2982
imp 2983 89
imp 2981 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2951 2989
all 2990
spec 1126 112 1365
spec 2991 17 2992
spec 2937 5 2993
mp 2727 2994 1365
= 17 2605
imp 2996 89
imp 2929 2997
imp 2998 89
imp 2999 89
all 3000
= 619 2874
imp 3002 89
all 3003
imp 3004 89
+ 2879 127
= 17 3006
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
imp 3005 3011
imp 3012 89
imp 3013 89
imp 2871 3014
imp 3015 89
imp 3016 89
imp 232 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
= 169 1920
imp 3026 89
all 3027
imp 3028 89
imp 3029 2915
all 3030
all 3031
s 1642
* 3033 5
s 3034
= 722 3035
imp 3036 89
all 3037
imp 3038 89
* 1 3035
+ 3040 112
= 17 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
imp 3039 3046
imp 3047 89
imp 3048 89
imp 3032 3049
imp 3050 89
imp 3051 89
imp 232 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 1853 2967
all 3061
all 3062
imp 3063 1898
imp 3064 89
imp 3065 89
imp 232 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 2984
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3060 3079
imp 850 2967
all 3081
all 3082
imp 3083 1054
imp 3084 89
imp 3085 89
imp 232 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
v n12
* 5 3095
s 3096
+ 3097 1
= 3098 258
imp 3099 89
all 3100
imp 3101 89
+ 263 3096
= 127 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3102 3108
imp 3109 89
imp 251 3110
imp 1069 3111
all 3112
all 3113
imp 3114 1104
imp 3115 89
imp 3116 89
imp 232 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
* 1 576
= 5 3126
imp 3127 89
imp 3125 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3094 3133
all 3134
spec 1126 127 1365
spec 3135 112 3136
spec 3080 5 3137
mp 3025 3138 1365
* 17 569
= 3140 1
mp 2996 1365 1365
intro 3142
intro 3143
mp 2998 1365 3144
intro 3145
dne 3146
subst 2639 17 2605 3147 2647
= 3140 2982
imp 2918 1813
imp 3150 89
imp 3151 89
imp 232 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3063 1874
imp 3161 89
imp 3162 89
imp 232 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3074 1250
imp 3171 3172
imp 1916 3111
all 3174
all 3175
imp 3176 1936
imp 3177 89
imp 3178 89
imp 232 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3176 1960
imp 3188 89
imp 3189 89
imp 232 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 104
imp 3187 3199
all 3200
spec 3201 5 1365
spec 3173 1 3202
= 112 253
imp 3204 89
imp 3160 3205
mp 3160 1365 1365
intro 3207
intro 3208
mp 3206 1365 3209
intro 3210
dne 3211
mp 3160 3203 3212
mp 2929 1365 1365
intro 3214
intro 3215
mp 2998 1365 3216
intro 3217
dne 3218
mp 2929 3213 3219
refl 253
law 3221
subst 3149 5 1 3220 3222
subst 3141 2605 17 3148 3223
mp 3204 1365 1365
intro 3225
intro 3226
mp 3206 1365 3227
intro 3228
dne 3229
subst 1741 253 17 3224 3230
mp 1686 1365 3231
intro 3232
gen 3233
mp 3001 3139 3234
intro 3235
dne 3236
mp 37 1365 3237
intro 3238
gen 3239
mp 2864 2995 3240
intro 3241
dne 3242
intro 3243
intro 3244
gen 3245
gen 3246
intro 3247
gen 3248
mp 2757 2827 3249
gen 3250
mp 1157 2692 3251
intro 3252
imp 2864 89
= 112 2605
imp 3255 89
imp 2929 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
* 620 17
s 3262
= 7 3263
imp 3264 89
all 3265
imp 3266 89
* 1 3263
+ 3268 5
= 112 3269
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
imp 3267 3274
imp 3275 89
imp 3276 89
all 3277
= 252 244
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 242 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
all 3288
spec 393 5 1365
spec 3289 1 3290
spec 391 112 3291
= 127 2982
imp 3293 89
imp 3074 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
spec 3297 1 1365
= 127 225
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
imp 223 3305
imp 3306 89
= 569 244
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
imp 242 3312
imp 3313 89
= 569 2835
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 2834 3319
imp 3320 89
imp 3314 3321
imp 1161 3322
all 3323
all 3324
= 169 1182
imp 3326 89
all 3327
imp 3328 89
+ 1187 17
= 127 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 3329 3335
imp 3336 89
imp 3337 89
imp 3325 3338
imp 3339 89
imp 3340 89
imp 3307 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
spec 2927 17 1365
* 51 17
s 3348
= 217 3349
imp 3350 89
all 3351
imp 3352 89
* 1 3349
+ 3354 51
= 112 3355
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 3353 3360
imp 3361 89
* 256 127
s 3363
= 1072 3364
imp 3365 89
all 3366
imp 3367 89
* 1 3364
+ 3369 1070
= 252 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3368 3375
imp 3376 89
imp 804 3377
imp 1069 3378
all 3379
all 3380
imp 3381 3277
imp 3382 89
imp 3383 89
imp 3362 3384
imp 3385 89
spec 3344 5 1365
mp 3362 1365 1365
= 722 1858
imp 3389 89
all 3390
imp 3391 89
= 7 441
imp 3393 89
all 3394
imp 3395 89
* 1 441
+ 3397 5
= 569 3398
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 3396 3403
imp 3404 89
s 356
* 3406 252
s 3407
= 2830 3408
imp 3409 89
all 3410
imp 3411 89
* 1 3408
+ 3413 2828
= 569 3414
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 3412 3419
imp 3420 89
imp 3405 3421
imp 3392 3422
* 256 569
s 3424
= 2902 3425
imp 3426 89
all 3427
imp 3428 89
* 1 3425
+ 3430 2900
= 576 3431
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
imp 3429 3436
imp 3437 89
imp 585 3438
imp 3029 3439
all 3440
spec 3441 5 1365
spec 3423 1 3442
+ 576 1
= 3444 1642
imp 3445 89
all 3446
imp 3447 89
+ 747 1
= 3449 5
imp 3450 89
all 3451
imp 3452 89
imp 3453 2576
imp 2173 3454
= 619 17
imp 3456 89
all 3457
imp 3458 89
imp 108 2351
imp 3459 3460
all 3461
spec 125 6 1365
spec 3462 569 3463
spec 3455 846 3464
mp 1069 3465 1365
spec 102 569 1365
mp 3448 3466 3467
mp 2696 3443 3468
mp 804 3469 1365
intro 3470
intro 3471
gen 3472
gen 3473
mp 3381 1365 3474
mp 3276 3475 1365
intro 3476
mp 3383 3388 3477
intro 3478
mp 3386 3387 3479
intro 3480
mp 3346 3347 3481
intro 3482
mp 2929 1365 3483
* 2700 17
s 3485
= 997 3486
imp 3487 89
all 3488
imp 3489 89
* 1 3486
+ 3491 995
= 112 3492
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 3490 3497
imp 3498 89
= 619 3486
imp 3500 89
all 3501
imp 3502 89
+ 3491 127
= 112 3504
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
imp 3503 3509
imp 3510 89
* 2872 112
s 3512
= 1857 3513
imp 3514 89
all 3515
imp 3516 89
* 1 3513
+ 3518 252
= 127 3519
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
imp 3517 3524
imp 3525 89
= 7 3513
imp 3527 89
all 3528
imp 3529 89
+ 3518 5
= 127 3531
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
imp 3530 3536
imp 3537 89
imp 3538 1741
imp 3526 3539
* 3033 127
s 3541
= 169 3542
imp 3543 89
all 3544
imp 3545 89
* 1 3542
+ 3547 17
= 252 3548
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 3546 3553
imp 3554 89
= 7 3542
imp 3556 89
all 3557
imp 3558 89
+ 3547 5
= 252 3560
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
imp 3559 3565
imp 3566 89
imp 3567 104
imp 3555 3568
all 3569
= 169 441
imp 3571 89
all 3572
imp 3573 89
+ 3397 17
= 569 3575
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
imp 3574 3580
imp 3581 89
imp 3405 104
imp 3582 3583
all 3584
all 3585
= 576 519
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 517 3591
imp 3592 89
= 576 674
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
imp 673 3598
imp 3599 89
imp 3600 104
imp 3593 3601
all 3602
all 3603
all 3604
spec 687 17 1365
spec 3605 5 3606
spec 3586 618 3607
spec 3570 112 3608
spec 3540 2605 3609
mp 3511 3610 1365
= 1857 620
imp 3612 89
all 3613
imp 3614 89
= 2494 846
imp 3616 89
all 3617
imp 3618 89
* 846 112
s 3620
= 7 3621
imp 3622 89
all 3623
imp 3624 89
* 1 3621
+ 3626 5
= 127 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 3625 3632
imp 3633 89
= 817 3513
imp 3635 89
all 3636
imp 3637 89
+ 3518 815
= 127 3639
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
imp 3638 3644
imp 3645 89
imp 3634 3646
imp 3619 3647
imp 2696 3378
all 3649
spec 3650 127 1365
spec 3648 1 3651
spec 92 618 1365
mp 3615 3652 3653
mp 3276 3654 1365
mp 3499 3611 3655
mp 3255 3484 3656
intro 3657
mp 3258 3300 3658
intro 3659
mp 3299 1365 3660
intro 3661
gen 3662
mp 3278 3292 3663
intro 3664
dne 3665
intro 3666
mp 1053 1365 1365
intro 3668
intro 3669
mp 1055 1365 3670
intro 3671
dne 3672
mp 1053 3667 3673
intro 3674
mp 853 1365 1365
intro 3676
intro 3677
mp 1055 1365 3678
intro 3679
dne 3680
mp 853 3675 3681
intro 3682
mp 1056 1365 1365
intro 3684
intro 3685
mp 1058 1365 3686
intro 3687
dne 3688
mp 1056 3683 3689
intro 3690
mp 232 1365 1365
intro 3692
intro 3693
mp 1058 1365 3694
intro 3695
dne 3696
mp 232 3691 3697
intro 3698
mp 1059 3699 1365
mp 3261 1365 3700
intro 3701
gen 3702
mp 1061 1365 3703
intro 3704
dne 3705
mp 3254 1365 3706
intro 3707
gen 3708
mp 1064 1365 3709
intro 3710
dne 3711
intro 3712
gen 3713
gen 3714
gen 3715
mp 1127 3253 3716
intro 3717
= 5 51
= 17 51
= 619 3349
imp 3721 89
all 3722
imp 3723 89
+ 3354 127
= 112 3725
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
imp 3724 3730
imp 3731 89
= 7 3349
imp 3733 89
all 3734
imp 3735 89
+ 3354 5
= 112 3737
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
imp 3736 3742
imp 3743 89
imp 3744 2163
imp 3732 3745
* 51 112
s 3747
= 169 3748
imp 3749 89
all 3750
imp 3751 89
* 1 3748
+ 3753 17
= 127 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3752 3759
imp 3760 89
= 7 3748
imp 3762 89
all 3763
imp 3764 89
+ 3753 5
= 127 3766
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
imp 3765 3771
imp 3772 89
imp 3773 104
imp 3761 3774
all 3775
= 569 519
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
imp 517 3781
imp 3782 89
= 569 674
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
imp 673 3788
imp 3789 89
imp 3790 104
imp 3783 3791
all 3792
all 3793
all 3794
spec 687 5 1365
spec 3795 1 3796
spec 685 0 3797
spec 3776 17 3798
spec 3746 51 3799
mp 1025 3800 1365
mp 232 3801 1365
intro 3802
mp 1025 1365 1365
intro 3804
intro 3805
mp 1027 1365 3806
intro 3807
dne 3808
mp 1025 3803 3809
intro 3810
mp 1013 1365 1365
intro 3812
intro 3813
mp 1027 1365 3814
intro 3815
dne 3816
mp 1013 3811 3817
intro 3818
mp 1028 1365 1365
intro 3820
intro 3821
mp 1030 1365 3822
intro 3823
dne 3824
mp 1028 3819 3825
intro 3826
mp 1030 1365 3694
intro 3828
dne 3829
mp 232 3827 3830
intro 3831
mp 1031 3832 1365
mp 3720 1365 3833
intro 3834
gen 3835
mp 1033 1365 3836
intro 3837
dne 3838
mp 3719 1365 3839
intro 3840
gen 3841
mp 1036 1365 3842
intro 3843
dne 3844
intro 3845
gen 3846
gen 3847
mp 1041 3718 3848
intro 3849
mp 550 2059 1365
= 965 0
imp 3852 900
= 289 970
imp 3854 89
all 3855
imp 3856 89
* 252 216
= 7 3858
imp 3859 89
all 3860
imp 3861 89
* 970 17
+ 3863 1
= 3864 252
imp 3865 89
imp 3862 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3857 3871
imp 3872 89
imp 3853 3873
imp 3874 89
= 1396 112
imp 3876 89
imp 948 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 944 3882
imp 3883 89
imp 1394 3884
mp 3883 1365 1365
intro 3886
intro 3887
mp 3885 1365 3888
intro 3889
dne 3890
mp 944 3891 1616
= 970 0
imp 3893 899
= 289 3858
imp 3895 89
all 3896
imp 3897 89
* 569 216
= 7 3899
imp 3900 89
all 3901
imp 3902 89
* 3858 112
+ 3904 1
= 3905 569
imp 3906 89
imp 3903 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3898 3912
imp 3913 89
imp 3894 3914
imp 3915 89
+ 2636 17
s 3917
+ 3918 1
= 3919 3858
imp 3920 89
all 3921
imp 3922 89
+ 1208 5
+ 3863 3924
= 3925 252
imp 3926 89
imp 3923 3927
imp 3928 89
= 3858 0
imp 3930 1701
= 289 3899
imp 3932 89
all 3933
imp 3934 89
* 576 216
= 7 3936
imp 3937 89
all 3938
imp 3939 89
* 3899 127
+ 3941 1
= 3942 576
imp 3943 89
imp 3940 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 3935 3949
imp 3950 89
imp 3931 3951
imp 3952 89
imp 3909 3953
* 3899 5
+ 3955 1
= 3956 576
imp 3957 89
imp 3940 3958
imp 3959 89
= 3899 0
imp 3961 900
= 289 3936
imp 3963 89
all 3964
imp 3965 89
* 747 216
= 7 3967
imp 3968 89
all 3969
imp 3970 89
* 3936 17
+ 3972 1
= 3973 747
imp 3974 89
imp 3971 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3966 3980
imp 3981 89
imp 3962 3982
imp 3983 89
imp 3960 3984
all 3985
= 894 747
imp 3987 89
imp 480 3988
imp 3989 89
imp 3990 1781
all 3991
all 3992
spec 921 252 1365
spec 3993 970 3994
spec 3986 17 3995
spec 3954 3924 3996
+ 5 1208
+ 17 2636
= 3999 1
+ 2858 5
= 1 3917
= 3917 42
= 2629 2605
spec 66 127 1365
spec 4004 1 4005
refl 3924
law 4007
subst 4003 1208 2858 4006 4008
subst 4002 3924 4001 4009 4008
+ 5 2858
= 25 42
spec 15 5 1365
spec 4012 2858 4013
= 3999 25
refl 3998
law 4016
subst 4015 1208 2858 4006 4017
subst 4000 4011 4001 4014 4018
subst 4000 4001 3924 4010 4019
+ 252 2636
+ 4021 1
= 4022 3858
imp 4023 89
all 4024
imp 4025 89
s 3999
+ 4027 1
= 4028 4021
imp 4029 89
all 4030
imp 4031 89
+ 112 2637
s 4033
+ 4034 1
+ 569 2637
= 4035 4036
imp 4037 89
all 4038
imp 4039 89
+ 4036 1
= 4041 5
imp 4042 89
all 4043
imp 4044 89
= 4035 5
imp 4046 89
all 4047
imp 4048 89
imp 4045 4049
imp 4040 4050
* 576 112
+ 127 4052
s 4053
+ 4054 1
= 4055 17
imp 4056 89
all 4057
imp 4058 89
= 4055 5
imp 4060 89
all 4061
imp 4062 89
imp 108 4063
imp 4059 4064
all 4065
+ 127 1208
s 3998
spec 125 4068 1365
spec 4066 4067 4069
spec 4051 970 4070
+ 2636 1
= 4072 2636
imp 4073 89
all 4074
imp 4075 89
+ 2637 1
= 4077 5
imp 4078 89
all 4079
imp 4080 89
+ 569 5
= 4035 4082
imp 4083 89
all 4084
imp 4085 89
imp 4081 4086
imp 2120 4087
+ 576 5
= 928 4089
imp 4090 89
all 4091
imp 4092 89
imp 108 4093
imp 2145 4094
all 4095
= 1857 112
imp 4097 89
all 4098
imp 4099 89
+ 252 17
s 4101
+ 4102 1
= 4103 135
imp 4104 89
all 4105
imp 4106 89
imp 108 4107
imp 4100 4108
all 4109
all 4110
spec 937 5 1365
spec 4111 127 4112
spec 4096 1208 4113
spec 4088 1208 4114
mp 568 4115 1365
spec 92 1208 1365
mp 4076 4116 4117
mp 4032 4071 4118
* 252 6
+ 4120 1
= 4121 3858
imp 4122 89
all 4123
imp 4124 89
= 4022 4120
imp 4126 89
all 4127
imp 4128 89
* 569 168
= 4041 4130
imp 4131 89
all 4132
imp 4133 89
+ 4130 1
= 4135 5
imp 4136 89
all 4137
imp 4138 89
imp 4139 4045
imp 4134 4140
+ 576 4052
+ 4142 1
= 4143 17
imp 4144 89
all 4145
imp 4146 89
= 4143 5
imp 4148 89
all 4149
imp 4150 89
imp 108 4151
imp 4147 4152
all 4153
* 127 193
spec 125 4067 1365
spec 4154 4155 4156
spec 4141 970 4157
= 4067 4155
= 4021 1
imp 4160 4045
spec 110 4067 1365
spec 4161 4155 4162
+ 2858 127
= 1 4120
= 4120 1
* 127 289
* 252 1512
= 4168 1
+ 127 2858
= 2397 2532
spec 15 127 1365
spec 4171 2858 4172
* 127 51
+ 4174 1208
* 252 51
+ 4176 2636
= 4177 1
= 4021 2397
refl 4067
law 4180
subst 4179 1208 2858 4006 4181
+ 1 2636
= 4177 4183
spec 53 127 1365
refl 4175
law 4186
subst 4184 4174 127 4185 4187
subst 4178 4067 4170 4182 4188
* 252 289
+ 4176 2629
= 4190 4191
* 569 8
+ 2156 2649
= 4193 4194
all 4195
spec 74 127 1365
spec 4196 51 4197
spec 4192 1 4198
subst 4169 4175 4170 4189 4199
subst 4169 4170 4164 4173 4200
= 4120 2629
= 6 1
= 1 1470
= 1470 1
s 1623
+ 5 0
s 4207
= 4208 193
add0 1
law 4210
refl 4206
law 4212
subst 4209 1623 1 4211 4213
addS 1 0
law 4215
subst 4205 4206 193 4214 4216
refl 1468
law 4218
subst 4204 1468 193 4217 4219
subst 4203 1468 289 1474 4220
refl 4155
law 4222
subst 4202 193 289 4221 4223
subst 4166 4167 4164 4201 4224
subst 4165 4155 4164 4225 4223
subst 4160 4170 4164 4173 4182
subst 4160 4164 4155 4226 4227
mp 4159 4163 4228
mp 4129 4158 4229
+ 3858 1
= 4231 3858
imp 4232 89
all 4233
imp 4234 89
= 4135 3899
imp 4236 89
all 4237
imp 4238 89
+ 3899 1
= 4240 5
imp 4241 89
all 4242
imp 4243 89
imp 4244 4139
imp 4239 4245
* 576 356
+ 4247 1
= 4248 17
imp 4249 89
all 4250
imp 4251 89
= 4248 5
imp 4253 89
all 4254
imp 4255 89
imp 108 4256
imp 4252 4257
all 4258
spec 125 4155 1365
spec 4259 970 4260
spec 4246 970 4261
= 2397 252
imp 4263 89
all 4264
imp 4265 89
= 2402 569
imp 4267 89
all 4268
imp 4269 89
= 4135 2156
imp 4271 89
all 4272
imp 4273 89
imp 186 4274
imp 4270 4275
= 3444 576
imp 4277 89
all 4278
imp 4279 89
* 576 17
+ 4281 1
= 4282 2184
imp 4283 89
all 4284
imp 4285 89
imp 108 4286
imp 4280 4287
all 4288
= 3449 112
imp 4290 89
all 4291
imp 4292 89
* 747 17
+ 4294 1
= 4295 148
imp 4296 89
all 4297
imp 4298 89
imp 108 4299
imp 4293 4300
all 4301
all 4302
spec 157 127 1365
spec 4303 127 4304
spec 4289 193 4305
spec 4276 216 4306
spec 92 127 1365
mp 4266 4307 4308
mp 948 4309 1365
mp 4125 4262 4310
= 970 970
= 3858 1
imp 4313 4244
spec 110 970 1365
spec 4314 970 4315
refl 970
law 4317
mp 4312 4316 4318
mp 4235 4311 4319
mp 4125 4230 4320
mp 4026 4119 4321
subst 3903 3998 3924 4020 4322
mp 3923 1365 4323
+ 3904 3917
= 4325 1
* 127 1396
+ 4327 5
* 216 112
+ 4329 5
* 252 4330
+ 4331 17
= 4332 1
+ 2629 17
= 4332 4334
refl 4328
law 4336
subst 4335 1396 112 1365 4337
subst 4333 2112 252 1365 4338
+ 1703 1703
+ 5 4340
+ 2858 4341
= 1 4332
+ 2858 4340
+ 4344 5
+ 854 854
+ 253 4346
+ 4347 17
= 4348 1
+ 4340 5
+ 2858 4350
+ 4346 17
+ 253 4352
+ 253 1
= 4353 4354
= 4352 1
+ 5 1703
+ 1703 4357
+ 854 25
+ 17 1718
= 4359 4360
* 127 569
+ 4362 8
+ 4362 1
+ 5 4364
= 4363 4365
all 4366
spec 34 1703 1365
spec 4367 5 4368
spec 4361 1703 4369
+ 1703 5
+ 1703 4371
+ 854 17
+ 854 4373
= 4374 1718
+ 1 854
= 1718 4376
spec 15 1703 1365
spec 4377 5 4378
refl 4372
law 4380
subst 4375 4371 4357 4379 4381
+ 4346 1
+ 854 1718
= 4383 4384
+ 4362 5
+ 4386 1
= 4387 4363
all 4388
spec 23 1703 1365
spec 4389 1703 4390
spec 4385 5 4391
subst 4356 4372 4358 4382 4392
subst 4356 4358 4341 4370 4393
refl 4351
law 4395
subst 4355 4350 4341 4394 4396
+ 4347 1
+ 253 4383
= 4398 4399
+ 3140 5
+ 4401 1
+ 3140 8
= 4402 4403
all 4404
spec 23 2858 1365
spec 4405 4340 4406
spec 4400 5 4407
subst 4349 4351 4342 4397 4408
= 4332 42
= 4331 1
+ 1 1397
* 127 4412
+ 5 1415
* 252 4414
= 4415 1
* 127 1397
+ 1208 4417
* 252 1415
+ 2636 4419
= 4420 1
+ 2858 4417
+ 253 4419
= 4423 4354
= 4419 1
+ 146 146
+ 2131 2131
= 4427 1
+ 1703 146
+ 854 2131
= 4430 1718
spec 4004 17 4005
refl 4429
law 4433
subst 4431 146 1703 4432 4434
+ 1 2131
= 4427 4436
refl 4426
law 4438
subst 4437 146 1703 4432 4439
subst 4428 4429 4340 4435 4440
* 252 113
+ 2131 2629
= 4442 4443
spec 4196 17 4197
spec 4444 17 4445
subst 4425 4426 4340 4441 4446
refl 4422
law 4448
subst 4424 4417 4340 4447 4449
+ 1 4419
= 4420 4451
refl 4418
law 4453
subst 4452 1208 2858 4006 4454
subst 4421 4422 4344 4450 4455
* 252 8
+ 2636 2629
= 4457 4458
spec 4196 1 4197
spec 4459 1397 4460
subst 4416 4418 4344 4456 4461
= 4331 2629
= 4330 1
+ 1397 1
+ 1415 5
= 4466 1
+ 17 42
+ 112 8
+ 5 113
= 4469 4470
+ 127 8
+ 5 128
= 4472 4473
all 4474
spec 34 17 1365
spec 4475 1 4476
spec 4471 17 4477
+ 17 25
+ 112 135
= 4480 113
+ 1 112
= 113 4482
spec 15 17 1365
spec 4483 1 4484
refl 4479
law 4486
subst 4481 25 42 4485 4487
+ 1415 1
+ 112 113
= 4489 4490
+ 127 5
+ 4492 1
= 4493 4472
all 4494
spec 23 17 1365
spec 4495 17 4496
spec 4491 1 4497
subst 4467 4479 4468 4488 4498
subst 4467 4468 4412 4478 4499
= 4330 13
= 4329 1
* 1491 17
* 1491 112
= 4504 1
+ 3348 3348
+ 3747 3747
= 4507 1
+ 17 3348
+ 112 3747
= 4510 113
spec 56 17 1365
refl 4509
law 4513
subst 4511 3348 17 4512 4514
+ 1 3747
= 4507 4516
refl 4506
law 4518
subst 4517 3348 17 4512 4519
subst 4508 4509 1397 4515 4520
spec 1511 17 1518
subst 4505 4506 1397 4521 4522
= 4329 1116
refl 1395
law 4525
subst 4524 216 1491 1537 4526
subst 4502 4503 1397 4523 4527
refl 1396
law 4529
subst 4501 1395 1397 4528 4530
subst 4464 4465 4412 4500 4531
refl 4327
law 4533
subst 4463 1396 4412 4532 4534
subst 4411 4413 4344 4462 4535
subst 4410 4327 4344 4536 4337
subst 4333 4345 4342 4409 4537
subst 4343 4328 4342 4538 4337
+ 4340 4001
+ 253 17
+ 4346 4541
= 4542 1
+ 2858 4357
+ 1703 4544
+ 17 854
+ 253 4546
+ 854 4547
= 4548 1
+ 2858 4358
+ 854 4546
+ 253 4551
= 4552 4354
refl 4550
law 4554
subst 4553 4358 4341 4370 4555
+ 854 4354
+ 253 1718
= 4557 4558
spec 4367 2858 4368
spec 4559 4357 4560
subst 4549 4550 4342 4556 4561
+ 1703 4001
+ 1703 4563
+ 854 4541
+ 854 4565
= 4566 1718
= 4565 1
+ 2858 4371
+ 253 4373
= 4570 4354
refl 4569
law 4572
subst 4571 4371 4357 4379 4573
spec 4559 5 4560
subst 4568 4569 4544 4574 4575
refl 4564
law 4577
subst 4567 4563 4544 4576 4578
spec 4385 4001 4391
subst 4543 4564 4545 4579 4580
subst 4543 4545 4342 4562 4581
+ 4340 3924
+ 4346 3917
= 4584 4383
refl 4583
law 4586
subst 4585 3924 4001 4009 4587
+ 1 3917
= 4325 4589
= 3904 1
* 1434 17
+ 252 252
* 4593 112
= 4594 1
* 4593 1
+ 2629 2629
= 4596 4597
* 4082 1
+ 2649 59
= 4599 4600
all 4601
spec 80 127 1365
spec 4602 127 4603
spec 4598 17 4604
subst 4595 4426 4340 4441 4605
= 3904 1116
* 127 1491
* 252 1491
= 4609 1
+ 4174 4174
+ 4176 4176
= 4612 1
+ 127 4174
+ 252 4176
= 4615 2397
refl 4614
law 4617
subst 4616 4174 127 4185 4618
+ 1 4176
= 4612 4620
refl 4611
law 4622
subst 4621 4174 127 4185 4623
subst 4613 4614 1434 4619 4624
spec 4192 51 4198
subst 4610 4611 1434 4625 4626
= 3858 2629
subst 4628 216 1491 1537 4318
subst 4313 4608 1434 4627 4629
refl 3863
law 4631
subst 4607 970 1434 4630 4632
subst 4591 4592 4340 4606 4633
refl 3925
law 4635
subst 4590 3863 4340 4634 4636
subst 4326 4583 4540 4588 4637
subst 4326 4540 4342 4582 4638
subst 4326 4342 4328 4539 4639
subst 4326 4328 252 4339 4640
mp 3926 4324 4641
intro 4642
mp 3929 3997 4643
intro 4644
mp 3876 1365 1365
intro 4646
intro 4647
mp 3878 1365 4648
intro 4649
dne 4650
mp 3876 4645 4651
intro 4652
mp 948 1365 1365
intro 4654
intro 4655
mp 3878 1365 4656
intro 4657
dne 4658
mp 948 4653 4659
intro 4660
mp 3879 4661 1365
mp 3916 1365 4662
intro 4663
gen 4664
mp 3881 3892 4665
intro 4666
dne 4667
intro 4668
mp 907 4669 2280
intro 4670
mp 905 4671 2288
intro 4672
mp 910 4673 1365
mp 3875 1365 4674
intro 4675
gen 4676
mp 912 3851 4677
intro 4678
dne 4679
intro 4680
intro 4681
intro 4682
gen 4683
gen 4684
gen 4685
gen 4686
mp 994 3850 4687
intro 4688
+ 618 17
+ 4690 1
= 4691 135
imp 4692 89
all 4693
imp 4694 89
= 928 4690
imp 4696 89
all 4697
imp 4698 89
+ 252 112
s 4700
+ 4701 1
+ 620 112
= 4702 4703
imp 4704 89
all 4705
imp 4706 89
+ 4703 1
= 4708 5
imp 4709 89
all 4710
imp 4711 89
= 4702 5
imp 4713 89
all 4714
imp 4715 89
imp 4712 4716
imp 4707 4717
+ 569 127
s 4719
+ 4720 1
= 4721 17
imp 4722 89
all 4723
imp 4724 89
= 4721 5
imp 4726 89
all 4727
imp 4728 89
imp 108 4729
imp 4725 4730
all 4731
+ 356 5
s 135
spec 125 4734 1365
spec 4732 4733 4735
spec 4718 25 4736
= 4734 4733
= 927 1
imp 4739 4716
spec 110 4734 1365
spec 4740 4733 4741
= 1 4690
s 128
= 619 4744
spec 11 112 1365
spec 4745 5 4746
refl 4733
law 4748
subst 4743 4733 4734 4747 4749
mp 4738 4742 4750
mp 4699 4737 4751
= 1857 127
imp 4753 89
all 4754
imp 4755 89
= 4708 4492
imp 4757 89
all 4758
imp 4759 89
imp 121 4760
imp 4756 4761
= 2494 252
imp 4763 89
all 4764
imp 4765 89
+ 846 17
+ 4767 1
= 4768 532
imp 4769 89
all 4770
imp 4771 89
imp 108 4772
imp 4766 4773
all 4774
= 2507 112
imp 4776 89
all 4777
imp 4778 89
+ 1642 17
+ 4780 1
= 4781 135
imp 4782 89
all 4783
imp 4784 89
imp 108 4785
imp 4779 4786
all 4787
all 4788
spec 144 356 1365
spec 4789 17 4790
spec 4775 5 4791
spec 4762 1 4792
mp 926 4793 1365
mp 108 4794 1365
mp 4695 4752 4795
intro 4796
intro 4797
gen 4798
gen 4799
gen 4800
gen 4801
mp 938 4689 4802
intro 4803
imp 302 2067
spec 189 0 1365
spec 4805 17 4806
= 289 168
imp 4808 89
all 4809
imp 4810 89
imp 186 302
imp 4811 4812
spec 2356 193 2357
spec 4813 17 4814
spec 2360 1 2361
spec 97 1 1365
mp 97 4816 4817
mp 293 4815 4818
mp 480 1365 1365
intro 4820
intro 4821
mp 897 1365 4822
intro 4823
dne 4824
mp 480 4819 4825
mp 550 4807 4826
subst 2639 17 0 1365 2647
mp 2060 4827 4828
intro 4829
dne 4830
intro 4831
mp 901 1365 4832
spec 911 1 1365
mp 898 4834 1365
intro 4835
intro 4836
mp 914 4833 4837
intro 4838
intro 4839
gen 4840
gen 4841
gen 4842
gen 4843
mp 922 4804 4844
intro 4845
imp 1065 89
all 4847
imp 4848 89
imp 891 4849
all 4850
imp 1037 89
all 4852
imp 4853 89
ind 891
spec 4852 51 1365
spec 287 1 1365
mp 287 4856 4857
intro 4858
mp 4854 4855 4859
imp 2751 89
all 4861
imp 4862 89
* 1 17
spec 4861 4864 1365
* 112 569
s 4866
+ 4867 1
= 4868 2702
imp 4869 89
all 4870
imp 4871 89
+ 2707 4866
= 17 4873
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 4872 4878
imp 4879 89
imp 4880 89
imp 2699 4881
imp 4882 89
imp 4883 89
imp 232 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 1115 4892
imp 740 2843
all 4894
all 4895
imp 4896 834
imp 4897 89
imp 4898 89
imp 232 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 850 2843
all 4908
all 4909
* 112 576
s 4911
+ 4912 1
= 4913 859
imp 4914 89
all 4915
imp 4916 89
+ 864 4911
= 17 4918
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
imp 4917 4923
imp 4924 89
imp 4925 89
imp 4910 4926
imp 4927 89
imp 4928 89
imp 232 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4907 4937
all 4938
spec 887 17 1365
spec 4939 5 4940
spec 4893 1 4941
mp 845 4942 1365
mp 884 4865 4943
intro 4944
mp 4863 1365 4945
intro 4946
gen 4947
mp 890 1365 4948
intro 4949
dne 4950
intro 4951
gen 4952
mp 4851 4860 4953
gen 4954
mp 893 4846 4955
intro 4956
s 4362
+ 4958 1
= 4959 2702
imp 4960 89
all 4961
imp 4962 89
+ 2707 4362
= 17 4964
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 4963 4969
imp 4970 89
imp 4971 89
imp 2699 4972
imp 4973 89
imp 4974 89
imp 232 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
* 252 576
s 4984
+ 4985 1
= 4986 2874
imp 4987 89
all 4988
imp 4989 89
+ 2879 4984
= 17 4991
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 4990 4996
imp 4997 89
imp 4998 89
imp 2871 4999
imp 5000 89
imp 5001 89
imp 232 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
= 7 438
imp 5011 89
all 5012
imp 5013 89
* 1 438
+ 5015 5
= 569 5016
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
imp 5014 5021
imp 5022 89
imp 5023 251
imp 2868 5024
all 5025
all 5026
imp 5027 89
imp 4998 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 585 251
imp 3029 5036
all 5037
all 5038
imp 5039 89
imp 3048 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
= 780 749
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 746 5053
imp 5054 89
imp 5055 251
imp 740 5056
all 5057
all 5058
imp 5059 89
imp 736 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
all 5068
all 5069
spec 772 5 1365
spec 5070 1 5071
spec 770 356 5072
spec 5048 1703 5073
* 569 747
s 5075
+ 5076 1
= 5077 3035
imp 5078 89
all 5079
imp 5080 89
+ 3040 5075
= 17 5082
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
imp 5081 5087
imp 5088 89
imp 5089 89
imp 3032 5090
imp 5091 89
imp 5092 89
imp 232 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
s 1849
= 169 5102
imp 5103 89
all 5104
imp 5105 89
imp 5106 2967
all 5107
all 5108
* 576 780
s 5110
+ 5111 1
s 1858
* 5113 5
s 5114
= 5112 5115
imp 5116 89
all 5117
imp 5118 89
* 1 5115
+ 5120 5110
= 17 5121
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
imp 5119 5126
imp 5127 89
imp 5128 89
imp 5109 5129
imp 5130 89
imp 5131 89
imp 232 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
= 112 225
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
imp 223 5145
imp 5146 89
= 252 2907
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 2906 5152
imp 5153 89
imp 3285 5154
imp 3029 5155
all 5156
all 5157
= 112 5082
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
imp 5081 5163
imp 5164 89
imp 5165 89
imp 5158 5166
imp 5167 89
imp 5168 89
imp 5147 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
spec 5138 5 1365
spec 5172 1 1365
= 217 3748
imp 5177 89
all 5178
imp 5179 89
+ 3753 51
= 127 5181
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
imp 5180 5186
imp 5187 89
= 289 846
imp 5189 89
all 5190
imp 5191 89
= 289 1642
imp 5193 89
all 5194
imp 5195 89
* 51 127
s 5197
= 7 5198
imp 5199 89
all 5200
imp 5201 89
* 1 5198
+ 5203 5
= 252 5204
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
imp 5202 5209
imp 5210 89
imp 5211 3744
imp 5196 5212
spec 5026 0 1365
spec 5213 51 5214
spec 293 252 1365
mp 5192 5215 5216
mp 5188 5217 1365
mp 232 1365 5218
= 5 576
imp 5220 89
* 256 252
s 5222
= 2830 5223
imp 5224 89
all 5225
imp 5226 89
* 1 5223
+ 5228 2828
= 569 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5227 5234
imp 5235 89
+ 256 1
= 5237 1858
imp 5238 89
all 5239
imp 5240 89
+ 3406 1
= 5242 1920
imp 5243 89
all 5244
imp 5245 89
* 3406 569
s 5247
= 7 5248
imp 5249 89
all 5250
imp 5251 89
* 1 5248
+ 5253 5
= 576 5254
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
imp 5252 5259
imp 5260 89
* 3406 127
s 5262
= 7 5263
imp 5264 89
all 5265
imp 5266 89
* 1 5263
+ 5268 5
= 252 5269
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
imp 5267 5274
imp 5275 89
imp 5261 5276
imp 5246 5277
* 1 747
imp 756 5023
imp 5106 5280
all 5281
spec 5282 6 1365
spec 5278 5279 5283
= 5242 6
imp 5285 89
all 5286
imp 5287 89
imp 2576 5288
spec 175 6 1365
spec 5289 576 5290
mp 1161 5291 1365
mp 5241 5284 5292
* 356 569
s 5294
= 7 5295
imp 5296 89
all 5297
imp 5298 89
* 1 5295
+ 5300 5
= 576 5301
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 5299 5306
imp 5307 89
= 2902 5248
imp 5309 89
all 5310
imp 5311 89
+ 5253 2900
= 576 5313
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
imp 5312 5318
imp 5319 89
imp 5308 5320
imp 2200 5321
* 256 576
s 5323
= 2954 5324
imp 5325 89
all 5326
imp 5327 89
* 1 5324
+ 5329 2952
= 747 5330
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
imp 5328 5335
imp 5336 89
imp 756 5337
imp 1853 5338
all 5339
spec 5340 5 1365
spec 5322 1 5341
mp 1161 5342 1365
all 5282
s 1912
= 169 5345
imp 5346 89
all 5347
imp 5348 89
imp 5349 790
all 5350
all 5351
= 722 1920
imp 5353 89
all 5354
imp 5355 89
imp 681 5308
imp 5356 5357
imp 5352 5358
s 3095
= 169 5360
imp 5361 89
all 5362
imp 5363 89
* 168 780
s 5365
= 7 5366
imp 5367 89
all 5368
imp 5369 89
* 1 5366
+ 5371 5
= 1849 5372
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
imp 5370 5377
imp 5378 89
imp 5379 756
imp 5364 5380
all 5381
all 5382
imp 5023 756
imp 5106 5384
imp 5383 5385
all 5386
* 168 1849
s 5388
= 7 5389
imp 5390 89
all 5391
imp 5392 89
* 1 5389
+ 5394 5
= 1912 5395
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
imp 5393 5400
imp 5401 89
imp 5402 789
imp 568 5403
all 5404
all 5405
imp 585 789
imp 797 5407
imp 5406 5408
all 5409
all 5410
* 168 1912
s 5412
= 7 5413
imp 5414 89
all 5415
imp 5416 89
* 1 5413
+ 5418 5
= 3095 5419
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 5417 5424
imp 5425 89
= 1849 578
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 575 5431
imp 5432 89
imp 5426 5433
imp 568 5434
all 5435
all 5436
= 747 700
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
imp 698 5442
imp 5443 89
imp 5444 5379
imp 797 5445
imp 5437 5446
all 5447
all 5448
all 5449
* 168 3095
s 5451
= 7 5452
imp 5453 89
all 5454
imp 5455 89
v n13
* 1 5452
+ 5458 5
= 5457 5459
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
imp 5456 5464
imp 5465 89
imp 5466 585
imp 568 5467
all 5468
all 5469
imp 804 5402
imp 797 5471
imp 5470 5472
all 5473
all 5474
all 5475
all 5476
v n14
= 5478 782
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
imp 779 5483
imp 5484 89
imp 5485 585
imp 568 5486
all 5487
all 5488
= 3095 578
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 575 5494
imp 5495 89
imp 804 5496
imp 797 5497
imp 5489 5498
all 5499
all 5500
all 5501
all 5502
all 5503
spec 813 252 1365
spec 5504 127 5505
spec 5477 112 5506
spec 5450 17 5507
spec 5411 1642 5508
spec 5387 5 5509
spec 5359 1 5510
mp 5344 5511 1365
mp 2868 5512 1365
mp 251 5513 1365
mp 5023 5343 5514
mp 5236 5293 5515
intro 5516
= 25 747
imp 5518 89
all 5519
imp 5520 89
imp 1251 2576
imp 121 5522
spec 210 5 1365
spec 5523 576 5524
= 722 6
imp 5526 89
all 5527
imp 5528 89
imp 5529 121
spec 325 5 1365
spec 5530 576 5531
mp 2868 5532 1365
mp 5521 5525 5533
mp 5221 5534 1365
mp 1161 5517 5535
mp 2842 1365 5536
intro 5537
* 17 1849
s 5539
+ 5540 1
s 6
* 5542 127
s 5543
= 5541 5544
imp 5545 89
all 5546
imp 5547 89
* 1 5544
+ 5549 5539
= 252 5550
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
imp 5548 5555
imp 5556 89
subst 1848 5 576 1365 2023
s 1920
* 5559 127
s 5560
= 2902 5561
imp 5562 89
all 5563
imp 5564 89
* 1 5561
+ 5566 2900
= 252 5567
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
imp 5565 5572
imp 5573 89
* 1858 112
s 5575
= 7 5576
imp 5577 89
all 5578
imp 5579 89
* 1 5576
+ 5581 5
= 127 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
imp 5580 5587
imp 5588 89
= 2507 5576
imp 5590 89
all 5591
imp 5592 89
+ 5581 576
= 127 5594
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
imp 5593 5599
imp 5600 89
+ 1858 1
* 1920 127
s 5603
= 5602 5604
imp 5605 89
all 5606
imp 5607 89
* 1 5604
+ 5609 747
= 252 5610
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
imp 5608 5615
imp 5616 89
= 7 5604
imp 5618 89
all 5619
imp 5620 89
+ 5609 5
= 252 5622
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 5621 5627
imp 5628 89
imp 5629 2540
imp 5617 5630
* 5102 252
s 5632
= 169 5633
imp 5634 89
all 5635
imp 5636 89
* 1 5633
+ 5638 17
= 569 5639
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
imp 5637 5644
imp 5645 89
= 7 5633
imp 5647 89
all 5648
imp 5649 89
+ 5638 5
= 569 5651
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 5650 5656
imp 5657 89
imp 5658 104
imp 5646 5659
all 5660
= 169 5295
imp 5662 89
all 5663
imp 5664 89
+ 5300 17
= 576 5666
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
imp 5665 5671
imp 5672 89
imp 5308 104
imp 5673 5674
all 5675
all 5676
= 747 519
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
imp 517 5682
imp 5683 89
= 747 674
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
imp 673 5689
imp 5690 89
imp 5691 104
imp 5684 5692
all 5693
all 5694
all 5695
spec 687 112 1365
spec 5696 17 5697
spec 5677 576 5698
spec 5661 569 5699
spec 5631 1 5700
* 1858 252
s 5702
= 2507 5703
imp 5704 89
all 5705
imp 5706 89
* 1 5703
+ 5708 576
= 569 5709
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
imp 5707 5714
imp 5715 89
= 5602 1858
imp 5717 89
all 5718
imp 5719 89
+ 1920 1
= 5721 1920
imp 5722 89
all 5723
imp 5724 89
* 1920 569
s 5726
= 7 5727
imp 5728 89
all 5729
imp 5730 89
* 1 5727
+ 5732 5
= 576 5733
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 5731 5738
imp 5739 89
imp 5740 5629
imp 5725 5741
spec 5282 576 1365
spec 5742 569 5743
spec 92 1642 1365
mp 5720 5744 5745
mp 5716 5746 1365
mp 5601 5701 5747
= 169 482
imp 5749 89
all 5750
imp 5751 89
* 1 482
+ 5753 17
= 252 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
imp 5752 5759
imp 5760 89
subst 5761 5 576 1365 1365
mp 5589 5748 5762
subst 5574 569 1 5763 1365
subst 5557 576 5 5558 5764
mp 2842 1365 5765
intro 5766
mp 5221 5538 5767
intro 5768
dne 5769
intro 5770
intro 5771
gen 5772
gen 5773
mp 2871 1365 5774
mp 4998 5775 1365
intro 5776
mp 5001 5219 5777
intro 5778
mp 5004 5176 5779
intro 5780
mp 5174 5175 5781
intro 5782
intro 5783
mp 5027 1365 1365
intro 5785
intro 5786
mp 5029 1365 5787
intro 5788
dne 5789
mp 5027 5784 5790
intro 5791
mp 4998 1365 1365
intro 5793
intro 5794
mp 5029 1365 5795
intro 5796
dne 5797
mp 4998 5792 5798
intro 5799
mp 5030 5800 1365
mp 5140 1365 5801
intro 5802
gen 5803
mp 5032 1365 5804
intro 5805
dne 5806
mp 5101 1365 5807
intro 5808
gen 5809
mp 5035 5074 5810
intro 5811
dne 5812
intro 5813
mp 736 1365 1365
intro 5815
intro 5816
mp 835 1365 5817
intro 5818
dne 5819
mp 736 5814 5820
intro 5821
mp 833 1365 1365
intro 5823
intro 5824
mp 835 1365 5825
intro 5826
dne 5827
mp 833 5822 5828
intro 5829
mp 836 1365 1365
intro 5831
intro 5832
mp 838 1365 5833
intro 5834
dne 5835
mp 836 5830 5836
intro 5837
mp 838 1365 3694
intro 5839
dne 5840
mp 232 5838 5841
intro 5842
mp 839 5843 1365
mp 5010 1365 5844
intro 5845
gen 5846
mp 841 1365 5847
intro 5848
dne 5849
mp 4983 1365 5850
intro 5851
gen 5852
mp 844 1365 5853
intro 5854
dne 5855
intro 5856
gen 5857
gen 5858
gen 5859
mp 888 4957 5860
intro 5861
* 356 576
s 5863
= 7 5864
imp 5865 89
all 5866
imp 5867 89
* 1 5864
+ 5869 5
= 747 5870
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
imp 5868 5875
imp 5876 89
imp 5877 89
all 5878
imp 789 89
all 5880
imp 5881 89
= 1849 244
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
imp 242 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
all 5892
spec 393 569 1365
spec 5893 252 5894
spec 5882 5 5895
= 169 5864
imp 5897 89
all 5898
imp 5899 89
+ 5869 17
= 747 5901
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 5900 5906
imp 5907 89
* 618 747
s 5909
= 7 5910
imp 5911 89
all 5912
imp 5913 89
* 1 5910
+ 5915 5
= 780 5916
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
imp 5914 5921
imp 5922 89
* 618 569
s 5924
= 169 5925
imp 5926 89
all 5927
imp 5928 89
* 1 5925
+ 5930 17
= 576 5931
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
imp 5929 5936
imp 5937 89
= 7 5925
imp 5939 89
all 5940
imp 5941 89
+ 5930 5
= 576 5943
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 5942 5948
imp 5949 89
imp 5950 104
imp 5938 5951
* 620 576
s 5953
= 169 5954
imp 5955 89
all 5956
imp 5957 89
* 1 5954
+ 5959 17
= 747 5960
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
imp 5958 5965
imp 5966 89
= 7 5954
imp 5968 89
all 5969
imp 5970 89
+ 5959 5
= 747 5972
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
imp 5971 5977
imp 5978 89
imp 5979 104
imp 5967 5980
all 5981
* 356 747
s 5983
= 169 5984
imp 5985 89
all 5986
imp 5987 89
* 1 5984
+ 5989 17
= 780 5990
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
imp 5988 5995
imp 5996 89
= 7 5984
imp 5998 89
all 5999
imp 6000 89
+ 5989 5
= 780 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 6001 6007
imp 6008 89
imp 6009 104
imp 5997 6010
all 6011
all 6012
= 1849 519
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
imp 517 6018
imp 6019 89
= 1849 674
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
imp 673 6025
imp 6026 89
imp 6027 104
imp 6020 6028
all 6029
all 6030
all 6031
spec 687 252 1365
spec 6032 127 6033
spec 6013 17 6034
spec 5982 1 6035
spec 5952 5 6036
= 722 127
imp 6038 89
all 6039
imp 6040 89
= 619 252
imp 6042 89
all 6043
imp 6044 89
imp 5923 5950
imp 6045 6046
imp 740 5380
all 6048
spec 6049 17 1365
spec 6047 1 6050
mp 6041 6051 1365
mp 5877 6052 1365
mp 3405 6037 6053
mp 3582 6054 1365
subst 5923 1 5 6055 1365
mp 5908 1365 6056
intro 6057
gen 6058
mp 5879 5896 6059
intro 6060
dne 6061
intro 6062
intro 6063
intro 6064
gen 6065
gen 6066
gen 6067
gen 6068
gen 6069
gen 6070
gen 6071
mp 814 5862 6072
intro 6073
imp 421 341
imp 302 6075
all 6076
+ 4101 1
= 6078 5
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
imp 6077 6083
imp 6084 89
imp 6085 89
imp 302 6086
imp 6087 89
imp 6088 89
all 6089
+ 569 112
+ 6091 1
= 6092 5
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
imp 344 6097
imp 6098 89
imp 6099 89
imp 302 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
spec 354 113 1365
spec 6105 5 6106
imp 789 251
imp 1069 6108
all 6109
all 6110
imp 6111 89
imp 1139 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 756 707
imp 740 6121
all 6122
all 6123
imp 6124 89
all 6125
= 2397 5
imp 6127 89
all 6128
imp 6129 89
= 8 252
imp 6131 89
all 6132
imp 6133 89
imp 6134 341
imp 302 6135
all 6136
imp 789 707
imp 1069 6138
all 6139
all 6140
imp 6141 89
all 6142
imp 6143 89
imp 2406 6144
imp 6137 6145
imp 302 6146
= 3444 5
imp 6148 89
all 6149
imp 6150 89
imp 5379 707
imp 568 6152
all 6153
all 6154
imp 6155 89
all 6156
imp 6157 89
imp 6151 6158
imp 344 6159
imp 302 6160
all 6161
= 1912 578
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
imp 575 6167
imp 6168 89
imp 6169 707
imp 568 6170
all 6171
all 6172
imp 6173 89
all 6174
imp 6175 89
imp 3453 6176
imp 344 6177
imp 302 6178
all 6179
all 6180
spec 720 127 1365
spec 6181 112 6182
spec 6162 17 6183
spec 6147 1 6184
mp 302 6185 1365
mp 6077 6186 1365
= 2397 4101
imp 6188 89
all 6189
imp 6190 89
= 2402 6091
imp 6192 89
all 6193
imp 6194 89
imp 6096 2406
imp 6195 6196
= 3444 17
imp 6198 89
all 6199
imp 6200 89
imp 108 6151
imp 6201 6202
all 6203
spec 125 127 1365
spec 6204 4492 6205
spec 6197 1 6206
= 4492 4492
spec 6189 5 1365
refl 4492
law 6210
mp 6208 6209 6211
intro 6212
mp 6191 6207 6213
mp 6082 6214 1365
mp 6130 6187 6215
= 1857 1182
imp 6217 89
all 6218
imp 6219 89
+ 1187 252
= 17 6221
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
imp 6220 6226
imp 6227 89
imp 5379 251
imp 1161 6229
all 6230
all 6231
imp 6232 89
imp 6228 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
* 620 112
s 6242
= 619 6243
imp 6244 89
all 6245
imp 6246 89
* 1 6243
+ 6248 127
= 5 6249
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
imp 6247 6254
imp 6255 89
= 127 5016
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
imp 5014 6261
imp 6262 89
= 112 5016
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 5014 6268
imp 6269 89
imp 6263 6270
imp 1069 6271
all 6272
all 6273
imp 6274 89
imp 6256 6275
imp 6276 89
imp 6277 89
all 6278
imp 6134 473
imp 302 6280
all 6281
imp 2410 554
imp 302 6283
all 6284
* 846 127
s 6286
= 169 6287
imp 6288 89
all 6289
imp 6290 89
* 1 6287
+ 6292 17
= 5 6293
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
imp 6291 6298
imp 6299 89
= 252 578
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
imp 575 6305
imp 6306 89
imp 6307 592
imp 1161 6308
all 6309
all 6310
imp 6311 89
imp 6300 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 337 6317
imp 6285 6318
imp 550 6319
imp 337 425
imp 302 6321
all 6322
= 5 3575
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
imp 3574 6328
imp 6329 89
= 569 749
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 746 6335
imp 6336 89
= 112 749
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
imp 746 6342
imp 6343 89
imp 6337 6344
imp 568 6345
all 6346
all 6347
imp 6348 89
imp 6330 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 421 6354
imp 6323 6355
imp 417 6356
all 6357
spec 608 1 1365
spec 607 5 6359
spec 6358 112 6360
spec 6320 17 6361
mp 298 6362 1365
mp 6282 6363 1365
= 6092 17
imp 6365 89
all 6366
imp 6367 89
= 113 6091
imp 6369 89
all 6370
imp 6371 89
+ 576 127
= 128 6373
imp 6374 89
all 6375
imp 6376 89
+ 6373 1
= 6378 5
imp 6379 89
all 6380
imp 6381 89
imp 6382 692
imp 6377 6383
= 2397 17
imp 6385 89
all 6386
imp 6387 89
imp 108 6130
imp 6388 6389
all 6390
spec 125 17 1365
spec 6391 4101 6392
spec 6384 5 6393
+ 17 252
= 6395 4101
spec 6370 252 1365
spec 4483 252 4484
mp 6396 6397 6398
intro 6399
mp 6372 6394 6400
mp 6368 6401 1365
mp 117 6364 6402
= 2494 1644
imp 6404 89
all 6405
imp 6406 89
+ 1649 569
= 17 6408
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
imp 6407 6413
imp 6414 89
imp 5402 251
imp 1638 6416
all 6417
all 6418
imp 6419 89
imp 6415 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
spec 6426 1 1365
imp 789 6270
imp 1069 6430
all 6431
all 6432
imp 6433 89
imp 6256 6434
imp 6435 89
spec 6236 17 1365
mp 6256 1365 1365
= 252 5301
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
imp 5299 6443
imp 6444 89
= 127 5301
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
imp 5299 6450
imp 6451 89
imp 6445 6452
imp 2173 6453
= 252 749
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 746 6459
imp 6460 89
imp 6337 6461
imp 1638 6462
all 6463
spec 6464 5 1365
spec 6454 1 6465
mp 1069 6466 1365
* 356 780
s 6468
= 7 6469
imp 6470 89
all 6471
imp 6472 89
* 1 6469
+ 6474 5
= 1849 6475
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
imp 6473 6480
imp 6481 89
imp 6482 6445
imp 2173 6483
imp 5402 6337
imp 1638 6485
all 6486
spec 6487 5 1365
spec 6484 1 6488
mp 1069 6489 1365
mp 789 6490 1365
mp 6263 6467 6491
intro 6492
intro 6493
gen 6494
gen 6495
mp 6433 6438 6496
intro 6497
mp 6436 6437 6498
intro 6499
mp 6238 6429 6500
intro 6501
intro 6502
mp 6274 1365 1365
intro 6504
intro 6505
mp 6276 1365 6506
intro 6507
dne 6508
mp 6274 6503 6509
intro 6510
intro 6438
intro 6512
mp 6276 1365 6513
intro 6514
dne 6515
mp 6256 6511 6516
intro 6517
mp 6277 6518 1365
mp 6428 1365 6519
intro 6520
gen 6521
mp 6279 6403 6522
intro 6523
dne 6524
mp 6241 1365 6525
intro 6526
gen 6527
mp 6126 6216 6528
intro 6529
dne 6530
intro 6531
mp 6082 1365 1365
intro 6533
intro 6534
mp 6084 1365 6535
intro 6536
dne 6537
mp 6082 6532 6538
intro 6539
mp 6077 1365 1365
intro 6541
intro 6542
mp 6084 1365 6543
intro 6544
dne 6545
mp 6077 6540 6546
intro 6547
mp 6085 1365 1365
intro 6549
intro 6550
mp 6087 1365 6551
intro 6552
dne 6553
mp 6085 6548 6554
intro 6555
mp 302 1365 1365
intro 6557
intro 6558
mp 6087 1365 6559
intro 6560
dne 6561
mp 302 6556 6562
intro 6563
mp 6088 6564 1365
mp 6120 1365 6565
intro 6566
gen 6567
mp 6090 6107 6568
intro 6569
dne 6570
gen 6571
gen 6572
gen 6573
gen 6574
mp 773 6074 6575
intro 6576
= 169 127
imp 6578 89
all 6579
imp 6580 89
imp 756 6270
imp 6581 6582
all 6583
all 6584
imp 6585 89
all 6586
imp 6587 89
imp 337 6588
all 6589
= 25 17
imp 6591 89
all 6592
imp 6593 89
spec 6589 5 1365
spec 92 5 1365
mp 6594 6595 6596
intro 6597
= 169 618
imp 6599 89
all 6600
imp 6601 89
imp 6602 6582
all 6603
all 6604
imp 6605 89
all 6606
imp 6607 89
imp 480 6608
imp 6589 6609
all 6610
= 2 17
imp 6612 89
all 6613
imp 6614 89
imp 236 708
all 6616
all 6617
imp 6618 89
all 6619
imp 6620 89
imp 6615 6621
ind 6589
= 0 244
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 242 6628
imp 6629 89
imp 5023 6630
imp 236 6631
all 6632
all 6633
spec 6619 0 1365
= 169 17
imp 6636 89
all 6637
imp 6638 89
spec 181 5 1365
= 722 0
imp 6641 89
all 6642
imp 6643 89
imp 97 2576
imp 6644 6645
spec 3462 0 3463
spec 6646 5 6647
mp 236 6648 1365
spec 97 5 1365
mp 6615 6649 6650
mp 6639 6640 6651
intro 6652
dne 6653
intro 6654
intro 6655
gen 6656
gen 6657
mp 6634 6635 6658
intro 6659
intro 6660
mp 6622 6623 6661
mp 337 1365 1365
= 169 620
imp 6664 89
all 6665
imp 6666 89
imp 789 592
imp 6667 6668
all 6669
all 6670
imp 6671 89
all 6672
imp 6673 89
imp 5308 89
all 6675
imp 756 89
all 6677
imp 6678 89
= 780 244
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
imp 242 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
all 6689
spec 393 252 1365
spec 6690 127 6691
spec 6679 5 6692
imp 5379 6344
imp 850 6694
all 6695
all 6696
imp 6697 89
all 6698
imp 6699 89
* 618 252
s 6701
= 169 6702
imp 6703 89
all 6704
imp 6705 89
* 1 6702
+ 6707 17
= 5 6708
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
imp 6706 6713
imp 6714 89
imp 6461 6344
imp 740 6716
all 6717
all 6718
imp 6719 89
imp 6715 6720
imp 6721 89
imp 6722 89
all 6723
= 59 569
imp 6725 89
all 6726
imp 6727 89
imp 6134 6728
imp 302 6729
all 6730
* 620 569
s 6732
= 169 6733
imp 6734 89
all 6735
imp 6736 89
* 1 6733
+ 6738 17
= 5 6739
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 6737 6744
imp 6745 89
= 569 782
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
imp 779 6751
imp 6752 89
= 112 782
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
imp 779 6758
imp 6759 89
imp 6753 6760
imp 1069 6761
all 6762
all 6763
imp 6764 89
imp 6746 6765
imp 6766 89
imp 6767 89
all 6768
imp 6769 89
imp 6134 6770
imp 6731 6771
imp 2338 6772
= 289 569
imp 6774 89
all 6775
imp 6776 89
= 59 576
imp 6778 89
all 6779
imp 6780 89
imp 337 6781
imp 302 6782
all 6783
= 5 5901
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
imp 5900 6789
imp 6790 89
= 576 5372
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
imp 5370 6796
imp 6797 89
= 112 5372
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
imp 5370 6803
imp 6804 89
imp 6798 6805
imp 568 6806
all 6807
all 6808
imp 6809 89
imp 6791 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 2410 6815
imp 6784 6816
imp 6777 6817
all 6818
= 747 578
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
imp 575 6824
imp 6825 89
imp 6826 592
imp 568 6827
all 6828
all 6829
imp 6830 89
imp 564 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 337 6836
imp 557 6837
imp 550 6838
all 6839
all 6840
spec 608 5 1365
spec 6841 112 6842
spec 6819 17 6843
spec 6773 1 6844
mp 417 6845 1365
= 8 576
imp 6847 89
all 6848
imp 6849 89
imp 6850 6728
imp 302 6851
spec 6852 1 1365
mp 302 6853 1365
= 128 569
imp 6855 89
all 6856
imp 6857 89
= 25 252
imp 6859 89
all 6860
imp 6861 89
imp 6130 108
imp 6862 6863
spec 125 1 1365
spec 124 112 6865
spec 6864 252 6866
mp 421 6867 1365
mp 6858 6868 1365
mp 2410 6854 6869
intro 6870
intro 6871
gen 6872
mp 428 6846 6873
= 3444 127
imp 6875 89
all 6876
imp 6877 89
imp 3453 108
imp 5521 6879
spec 124 569 6865
spec 6880 112 6881
* 618 576
s 6883
= 7 6884
imp 6885 89
all 6886
imp 6887 89
* 1 6884
+ 6889 5
= 747 6890
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
imp 6888 6895
imp 6896 89
= 8 747
imp 6898 89
all 6899
imp 6900 89
imp 6897 6901
= 8 780
imp 6903 89
all 6904
imp 6905 89
imp 789 6906
all 6907
= 8 1849
imp 6909 89
all 6910
imp 6911 89
imp 5889 6912
all 6913
all 6914
spec 613 569 1365
spec 6915 252 6916
spec 6908 17 6917
spec 6902 1 6918
mp 5308 6919 1365
mp 6850 6882 6920
mp 6878 6921 1365
mp 421 6874 6922
imp 5402 6760
imp 2696 6924
all 6925
all 6926
imp 6927 89
all 6928
imp 6929 89
spec 6928 1 1365
= 5 252
imp 6932 89
= 722 576
imp 6934 89
all 6935
imp 6936 89
= 569 6002
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 6001 6942
imp 6943 89
= 127 6002
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 6001 6949
imp 6950 89
imp 6944 6951
imp 6937 6952
= 252 5372
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
imp 5370 6958
imp 6959 89
imp 6798 6960
imp 1161 6961
all 6962
spec 6963 5 1365
spec 6953 1 6964
mp 740 6965 1365
* 356 1849
s 6967
= 7 6968
imp 6969 89
all 6970
imp 6971 89
* 1 6968
+ 6973 5
= 1912 6974
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 6972 6979
imp 6980 89
imp 6981 6944
imp 6937 6982
imp 5426 6798
imp 1161 6984
all 6985
spec 6986 5 1365
spec 6983 1 6987
mp 740 6988 1365
mp 5379 6989 1365
mp 6461 6966 6990
intro 6991
= 25 569
imp 6993 89
all 6994
imp 6995 89
spec 5523 252 5524
spec 5530 252 5531
mp 850 6998 1365
mp 6996 6997 6999
mp 6933 7000 1365
mp 740 6992 7001
mp 6344 1365 7002
intro 7003
* 6 747
s 7005
= 169 7006
imp 7007 89
all 7008
imp 7009 89
* 1 7006
+ 7011 17
= 127 7012
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
imp 7010 7017
imp 7018 89
subst 1848 5 252 1365 2023
* 846 780
s 7021
= 7 7022
imp 7023 89
all 7024
imp 7025 89
* 1 7022
+ 7027 5
= 1849 7028
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
imp 7026 7033
imp 7034 89
* 1642 747
s 7036
= 7 7037
imp 7038 89
all 7039
imp 7040 89
* 1 7037
+ 7042 5
= 127 7043
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
imp 7041 7048
imp 7049 89
= 619 7022
imp 7051 89
all 7052
imp 7053 89
+ 7027 127
= 1849 7055
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 7054 7060
imp 7061 89
* 1642 1849
s 7063
= 1857 7064
imp 7065 89
all 7066
imp 7067 89
* 1 7064
+ 7069 252
= 1912 7070
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
imp 7068 7075
imp 7076 89
= 7 7064
imp 7078 89
all 7079
imp 7080 89
+ 7069 5
= 1912 7082
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
imp 7081 7087
imp 7088 89
imp 7089 1741
imp 7077 7090
* 1858 1912
s 7092
= 169 7093
imp 7094 89
all 7095
imp 7096 89
* 1 7093
+ 7098 17
= 3095 7099
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
imp 7097 7104
imp 7105 89
= 7 7093
imp 7107 89
all 7108
imp 7109 89
+ 7098 5
= 3095 7111
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
imp 7110 7116
imp 7117 89
imp 7118 104
imp 7106 7119
all 7120
* 356 3095
s 7122
= 169 7123
imp 7124 89
all 7125
imp 7126 89
* 1 7123
+ 7128 17
= 5457 7129
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
imp 7127 7134
imp 7135 89
= 7 7123
imp 7137 89
all 7138
imp 7139 89
+ 7128 5
= 5457 7141
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 7140 7146
imp 7147 89
imp 7148 104
imp 7136 7149
all 7150
all 7151
= 5478 519
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
imp 517 7157
imp 7158 89
= 5478 674
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
imp 673 7164
imp 7165 89
imp 7166 104
imp 7159 7167
all 7168
all 7169
all 7170
spec 687 780 1365
spec 7171 747 7172
spec 7152 252 7173
spec 7121 112 7174
spec 7091 1 7175
mp 7062 7176 1365
mp 7035 7177 1365
subst 7050 112 1 7178 1365
intro 7179
* 6 1849
s 7181
= 169 7182
imp 7183 89
all 7184
imp 7185 89
* 1 7182
+ 7187 17
= 1912 7188
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
imp 7186 7193
imp 7194 89
= 1 569
refl 252
law 7197
subst 7196 252 5 7020 7198
subst 7195 5 252 7199 1365
mp 7035 7180 7200
subst 7019 252 5 7020 7201
mp 6344 1365 7202
intro 7203
mp 6933 7004 7204
intro 7205
dne 7206
intro 7207
intro 7208
gen 7209
gen 7210
mp 6697 6931 7211
intro 7212
intro 7213
mp 6719 1365 1365
intro 7215
intro 7216
mp 6721 1365 7217
intro 7218
dne 7219
mp 6719 7214 7220
intro 7221
mp 6715 1365 1365
intro 7223
intro 7224
mp 6721 1365 7225
intro 7226
dne 7227
mp 6715 7222 7228
intro 7229
mp 6722 7230 1365
mp 6930 1365 7231
intro 7232
gen 7233
mp 6724 6923 7234
intro 7235
dne 7236
mp 6700 1365 7237
intro 7238
gen 7239
mp 6676 6693 7240
intro 7241
dne 7242
mp 6674 1365 7243
intro 7244
gen 7245
mp 6587 6663 7246
intro 7247
dne 7248
intro 7249
= 25 168
imp 7251 89
all 7252
imp 7253 89
imp 186 108
imp 7254 7255
spec 124 193 6865
spec 7256 17 7257
spec 102 1 1365
mp 102 7258 7259
mp 480 7260 1365
mp 337 7250 7261
intro 7262
intro 7263
gen 7264
mp 6611 6662 7265
mp 6590 6598 7266
intro 7267
intro 7268
intro 7269
gen 7270
gen 7271
gen 7272
gen 7273
mp 721 6577 7274
intro 7275
+ 527 5
= 7277 252
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
imp 673 7282
imp 7283 89
+ 527 17
= 7285 252
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
imp 517 7290
imp 7291 89
= 722 6702
imp 7293 89
all 7294
imp 7295 89
* 6702 1
+ 7297 112
= 7298 569
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
imp 7296 7303
imp 7304 89
= 7 6702
imp 7306 89
all 7307
imp 7308 89
+ 7297 5
= 7310 569
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
imp 7309 7315
imp 7316 89
imp 7317 1250
imp 7305 7318
* 6733 1
+ 7320 17
= 7321 576
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
imp 6737 7326
imp 7327 89
= 7 6733
imp 7329 89
all 7330
imp 7331 89
+ 7320 5
= 7333 576
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
imp 7332 7338
imp 7339 89
imp 7340 104
imp 7328 7341
all 7342
= 644 747
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
imp 643 7348
imp 7349 89
= 362 747
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
imp 360 7355
imp 7356 89
imp 7357 104
imp 7350 7358
all 7359
all 7360
spec 663 127 1365
spec 7361 237 7362
spec 7343 5 7363
spec 7319 1 7364
+ 6707 5
= 569 7366
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 7309 7371
imp 7372 89
imp 7373 7317
* 571 1
+ 7375 5
= 7376 576
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
imp 575 7381
imp 7382 89
imp 585 7383
all 7384
= 747 244
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
imp 242 7390
imp 7391 89
= 376 747
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
imp 242 7397
imp 7398 89
imp 7392 7399
all 7400
all 7401
spec 668 127 1365
spec 7402 112 7403
spec 7385 17 7404
spec 7374 5 7405
mp 526 7406 1365
mp 7292 7365 7407
spec 7374 1 7405
mp 681 7409 1365
mp 7284 7408 7410
intro 7411
intro 7412
gen 7413
gen 7414
gen 7415
gen 7416
gen 7417
mp 688 7276 7418
intro 7419
mp 242 1365 1365
intro 7421
intro 7422
mp 250 1365 7423
intro 7424
dne 7425
mp 242 1365 7426
mp 248 1365 1365
intro 7428
intro 7429
mp 250 1365 7430
intro 7431
dne 7432
spec 7287 1 1365
* 485 5
+ 7435 17
= 7436 1
subst 2542 127 244 1365 2544
= 7436 42
= 527 518
spec 66 238 1365
spec 7440 1 7441
refl 376
law 7443
subst 7439 375 243 7442 7444
subst 7437 244 127 7438 7445
mp 377 7434 7446
intro 7447
mp 7289 1365 7448
intro 7449
gen 7450
mp 247 7433 7451
intro 7452
dne 7453
mp 380 7427 7454
intro 7455
intro 7456
gen 7457
gen 7458
gen 7459
gen 7460
mp 669 7420 7461
intro 7462
imp 630 89
all 7464
+ 625 17
= 626 7466
= 2529 4482
imp 7468 2137
spec 2535 17 2536
spec 7469 625 7470
+ 3262 127
= 7472 1
= 569 1
* 620 1
+ 7475 112
+ 3262 112
= 7476 7477
imp 337 1250
imp 121 7479
spec 214 5 1365
spec 7480 1 7481
= 722 620
imp 7483 89
all 7484
imp 7485 89
= 619 846
imp 7487 89
all 7488
imp 7489 89
+ 1089 112
= 7491 569
+ 7475 127
= 7493 569
imp 7494 204
imp 7492 7495
imp 7490 7496
= 1857 1642
imp 7498 89
all 7499
imp 7500 89
+ 1181 127
= 7502 576
* 846 1
+ 7504 252
= 7505 576
imp 7506 204
imp 7503 7507
imp 7501 7508
all 7509
= 2494 1858
imp 7511 89
all 7512
imp 7513 89
+ 1643 252
= 7515 747
* 1642 1
+ 7517 17
= 7518 747
imp 7519 204
imp 7516 7520
imp 7514 7521
all 7522
all 7523
= 619 1920
imp 7525 89
all 7526
imp 7527 89
+ 1859 112
= 7529 780
* 1858 1
+ 7531 17
= 7532 780
imp 7533 204
imp 7530 7534
imp 7528 7535
all 7536
all 7537
all 7538
all 2462
spec 638 252 1365
spec 7540 127 7541
spec 7539 17 7542
spec 7524 112 7543
spec 7510 1 7544
spec 7497 5 7545
mp 7486 7546 1365
mp 630 7547 1365
mp 627 7548 1365
mp 108 7482 7549
= 1857 846
imp 7551 89
all 7552
imp 7553 89
= 7472 569
= 7476 569
imp 7556 337
imp 7555 7557
imp 7554 7558
= 2494 1642
imp 7560 89
all 7561
imp 7562 89
+ 1181 252
= 7564 576
+ 7504 127
= 7566 576
imp 7567 204
imp 7565 7568
imp 7563 7569
all 7570
= 2507 1858
imp 7572 89
all 7573
imp 7574 89
+ 1643 569
= 7576 747
imp 7577 7520
imp 7575 7578
all 7579
all 7580
spec 7539 112 7542
spec 7581 17 7582
spec 7571 5 7583
spec 7559 1 7584
mp 624 7585 1365
mp 627 7586 1365
mp 630 7587 1365
mp 204 7550 7588
subst 1848 5 1 7589 2023
subst 2300 1 5 7590 2309
refl 7466
law 7592
subst 7478 5 1 7591 7593
= 1 7491
refl 629
law 7596
subst 7595 629 252 1365 7597
subst 7474 629 7466 7594 7598
subst 7473 252 7466 7599 1365
mp 7467 7471 7600
mp 1686 1365 7601
intro 7602
gen 7603
mp 7465 1365 7604
intro 7605
dne 7606
mp 37 1365 7607
intro 7608
gen 7609
mp 647 1365 7610
intro 7611
dne 7612
intro 7613
mp 655 1365 1365
intro 7615
intro 7616
mp 657 1365 7617
intro 7618
dne 7619
mp 655 7614 7620
intro 7621
mp 360 1365 1365
intro 7623
intro 7624
mp 657 1365 7625
intro 7626
dne 7627
mp 360 7622 7628
intro 7629
mp 658 7630 1365
intro 7631
mp 648 1365 1365
intro 7633
intro 7634
mp 650 1365 7635
intro 7636
dne 7637
mp 648 7632 7638
intro 7639
mp 643 1365 1365
intro 7641
intro 7642
mp 650 1365 7643
intro 7644
dne 7645
mp 643 7640 7646
intro 7647
mp 651 7648 1365
intro 7649
intro 7650
gen 7651
gen 7652
gen 7653
gen 7654
mp 664 7463 7655
intro 7656
s 7472
+ 7658 1
= 7659 7472
imp 7660 89
all 7661
imp 7662 89
spec 181 626 1365
+ 7491 1
= 7665 7472
imp 7666 89
all 7667
imp 7668 89
= 7659 7491
imp 7670 89
all 7671
imp 7672 89
+ 3620 252
s 7674
+ 7675 1
* 846 17
+ 7677 127
= 7676 7678
imp 7679 89
all 7680
imp 7681 89
+ 7678 1
= 7683 5
imp 7684 89
all 7685
imp 7686 89
= 7676 5
imp 7688 89
all 7689
imp 7690 89
imp 7687 7691
imp 7682 7692
* 1642 127
+ 7694 569
s 7695
+ 7696 1
= 7697 17
imp 7698 89
all 7699
imp 7700 89
= 7697 5
imp 7702 89
all 7703
imp 7704 89
imp 108 7705
imp 7701 7706
all 7707
s 626
spec 125 7709 1365
spec 7708 629 7710
spec 7693 626 7711
+ 3262 620
+ 7713 1
= 7714 7491
imp 7715 89
all 7716
imp 7717 89
= 7659 7713
imp 7719 89
all 7720
imp 7721 89
+ 3620 846
= 7676 7723
imp 7724 89
all 7725
imp 7726 89
+ 7723 1
= 7728 5
imp 7729 89
all 7730
imp 7731 89
imp 7732 7691
imp 7727 7733
+ 625 618
spec 7708 7735 7710
spec 7734 629 7736
+ 3262 618
+ 7738 1
= 7739 7713
imp 7740 89
all 7741
imp 7742 89
= 7659 7738
imp 7744 89
all 7745
imp 7746 89
+ 3620 620
= 7676 7748
imp 7749 89
all 7750
imp 7751 89
+ 7748 1
= 7753 5
imp 7754 89
all 7755
imp 7756 89
imp 7757 7691
imp 7752 7758
+ 625 356
spec 7708 7760 7710
spec 7759 7735 7761
= 7709 7760
= 7658 1
imp 7764 7691
spec 110 7709 1365
spec 7765 7760 7766
= 1 7738
addS 625 112
law 7769
refl 7760
law 7771
subst 7768 7760 7709 7770 7772
mp 7763 7767 7773
mp 7747 7762 7774
+ 3262 1
= 7776 3262
imp 7777 89
all 7778
imp 7779 89
+ 3620 1
= 7781 3620
imp 7782 89
all 7783
imp 7784 89
+ 3620 5
= 7753 7786
imp 7787 89
all 7788
imp 7789 89
imp 2604 7790
imp 7785 7791
+ 7694 1
= 7793 7694
imp 7794 89
all 7795
imp 7796 89
+ 7694 17
+ 7798 1
+ 7694 5
= 7799 7800
imp 7801 89
all 7802
imp 7803 89
imp 108 7804
imp 7797 7805
all 7806
+ 5702 1
= 7808 112
imp 7809 89
all 7810
imp 7811 89
+ 5702 17
+ 7813 1
= 7814 135
imp 7815 89
all 7816
imp 7817 89
imp 108 7818
imp 7812 7819
all 7820
all 7821
spec 144 625 1365
spec 7822 625 7823
spec 7807 356 7824
spec 7792 618 7825
spec 92 625 1365
mp 7780 7826 7827
mp 624 7828 1365
mp 7743 7775 7829
mp 7722 7737 7830
+ 1089 1
= 7832 7491
imp 7833 89
all 7834
imp 7835 89
= 7714 1089
imp 7837 89
all 7838
imp 7839 89
= 7728 7677
imp 7841 89
all 7842
imp 7843 89
+ 7677 1
= 7845 5
imp 7846 89
all 7847
imp 7848 89
imp 7849 7732
imp 7844 7850
+ 7694 1642
+ 7852 1
= 7853 17
imp 7854 89
all 7855
imp 7856 89
= 7853 5
imp 7858 89
all 7859
imp 7860 89
imp 108 7861
imp 7857 7862
all 7863
spec 125 7735 1365
spec 7864 628 7865
spec 7851 629 7866
* 620 168
+ 7868 1
= 7869 1089
imp 7870 89
all 7871
imp 7872 89
= 7714 7868
imp 7874 89
all 7875
imp 7876 89
* 846 356
= 7728 7878
imp 7879 89
all 7880
imp 7881 89
+ 7878 1
= 7883 5
imp 7884 89
all 7885
imp 7886 89
imp 7887 7732
imp 7882 7888
* 618 6
spec 7864 7890 7865
spec 7889 628 7891
= 7735 7890
= 7713 1
imp 7894 7732
spec 110 7735 1365
spec 7895 7890 7896
= 1 7868
mulS 618 5
law 7899
refl 7890
law 7901
subst 7898 7890 7735 7900 7902
mp 7893 7897 7903
mp 7877 7892 7904
= 7883 1181
imp 7906 89
all 7907
imp 7908 89
imp 2576 7909
imp 3619 7910
= 2507 1642
imp 7912 89
all 7913
imp 7914 89
* 1642 17
+ 7916 1
= 7917 1643
imp 7918 89
all 7919
imp 7920 89
imp 108 7921
imp 7915 7922
all 7923
= 5602 112
imp 7925 89
all 7926
imp 7927 89
* 1858 17
+ 7929 1
= 7930 148
imp 7931 89
all 7932
imp 7933 89
imp 108 7934
imp 7928 7935
all 7936
all 7937
spec 157 618 1365
spec 7938 618 7939
spec 7924 6 7940
spec 7911 1 7941
mp 3615 7942 3653
mp 186 7943 1365
mp 7873 7905 7944
mp 7840 7867 7945
= 629 629
spec 7834 17 1365
mp 7947 7948 7597
intro 7949
mp 7836 7946 7950
mp 7718 7831 7951
mp 7673 7712 7952
= 629 626
= 7491 1
imp 7955 7687
spec 110 629 1365
spec 7956 626 7957
= 1 7472
refl 626
law 7960
subst 7959 626 252 1365 7961
subst 7955 252 626 7962 1365
mp 7954 7958 7963
mp 7669 7953 7964
mp 7663 7664 7965
intro 7966
imp 204 89
spec 616 1 1365
spec 615 5 7969
mp 7968 7970 1365
mp 186 7967 7971
intro 7972
dne 7973
intro 7974
intro 7975
intro 7976
gen 7977
gen 7978
gen 7979
gen 7980
gen 7981
gen 7982
mp 639 7657 7983
intro 7984
imp 2300 89
spec 210 1 1365
spec 209 5 7987
imp 345 337
spec 206 5 1365
spec 7989 1 7990
mp 200 7991 1365
mp 204 7988 7992
imp 1250 121
spec 110 5 1365
spec 7994 1 7995
subst 2300 1 5 1365 2309
mp 104 7996 7997
mp 108 1365 7998
intro 7999
mp 7986 7993 8000
intro 8001
gen 8002
gen 8003
mp 617 7985 8004
intro 8005
+ 5 243
= 8007 127
spec 6860 243 1365
* 5 485
+ 17 8010
= 8011 1
spec 4012 243 4013
subst 8012 244 127 7438 8013
mp 8008 8009 8014
intro 8015
mp 6862 1365 8016
intro 8017
gen 8018
mp 247 7433 8019
intro 8020
dne 8021
intro 8022
gen 8023
gen 8024
gen 8025
gen 8026
mp 614 8006 8027
intro 8028
s 2486
* 8030 1
* 6702 17
s 8032
= 8031 8033
imp 8034 89
all 8035
imp 8036 89
imp 905 8037
all 8038
imp 8039 89
all 8040
imp 204 425
imp 302 8042
all 8043
* 6 569
s 8045
* 8046 1
* 5295 17
s 8048
= 8047 8049
imp 8050 89
all 8051
imp 8052 89
imp 480 8053
all 8054
imp 8055 89
all 8056
imp 8057 89
imp 8044 8058
imp 417 8059
spec 499 17 1365
spec 8060 5 8061
mp 550 8062 1365
mp 557 8063 1365
+ 6707 112
= 5 8065
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
imp 7296 8070
imp 8071 89
imp 756 6344
imp 740 8073
all 8074
all 8075
imp 8076 89
imp 8072 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
s 7435
* 484 252
+ 8084 17
* 8083 8085
+ 252 8086
= 8087 519
imp 8088 89
all 8089
imp 8090 89
imp 8091 89
imp 517 8092
imp 8093 89
* 6733 112
s 8095
* 6732 576
+ 8097 127
* 8096 8098
+ 576 8099
= 8100 578
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
imp 575 8105
imp 8106 89
imp 585 8107
imp 568 8108
all 8109
all 8110
imp 8111 89
imp 8094 8112
imp 8113 89
s 375
* 237 127
+ 8116 5
* 8115 8117
+ 127 8118
spec 8080 8119 1365
= 25 484
imp 8121 89
all 8122
imp 8123 89
imp 121 5529
spec 175 5 1365
spec 8125 237 8126
= 128 484
imp 8128 89
all 8129
imp 8130 89
= 25 127
imp 8132 89
all 8133
imp 8134 89
imp 6130 121
imp 2396 8136
= 128 17
imp 8138 89
all 8139
imp 8140 89
imp 108 692
imp 8141 8142
all 8143
spec 125 5 1365
spec 8144 112 8145
spec 8137 237 8146
mp 8135 8147 1365
+ 5197 1
= 8149 484
imp 8150 89
all 8151
imp 8152 89
= 128 5197
imp 8154 89
all 8155
imp 8156 89
* 51 252
= 2397 8158
imp 8159 89
all 8160
imp 8161 89
+ 8158 1
= 8163 5
imp 8164 89
all 8165
imp 8166 89
imp 8167 6130
imp 8162 8168
= 2402 17
imp 8170 89
all 8171
imp 8172 89
imp 108 2406
imp 8173 8174
all 8175
spec 125 112 1365
spec 8176 3747 8177
spec 8169 237 8178
= 112 3747
imp 1741 6130
spec 110 112 1365
spec 8181 3747 8182
= 1 5197
spec 56 112 1365
refl 3747
law 8186
subst 8184 3747 112 8185 8187
mp 8180 8183 8188
mp 8157 8179 8189
= 128 127
imp 8191 89
all 8192
imp 8193 89
= 8163 625
imp 8195 89
all 8196
imp 8197 89
imp 6130 8198
imp 2347 8199
= 289 620
imp 8201 89
all 8202
imp 8203 89
+ 3348 1
= 8205 1089
imp 8206 89
all 8207
imp 8208 89
imp 108 8209
imp 8204 8210
all 8211
= 8205 148
imp 8213 89
all 8214
imp 8215 89
imp 108 8216
imp 550 8217
all 8218
all 8219
spec 157 51 1365
spec 8220 168 8221
spec 8212 112 8222
spec 8200 112 8223
spec 293 17 1365
mp 2343 8224 8225
spec 92 112 1365
mp 8194 8226 8227
mp 8153 8190 8228
mp 8131 8148 8229
mp 8124 8127 8230
mp 517 1365 8231
* 1 8117
+ 8233 127
* 8234 238
+ 8235 5
= 8119 8236
spec 8089 8234 1365
s 527
* 8239 8085
+ 252 8240
* 1 8085
+ 8242 252
* 8243 485
+ 8244 17
= 8241 8245
s 7297
* 6701 569
+ 8248 5
* 8247 8249
+ 569 8250
* 1 8249
+ 8252 569
* 8253 6702
+ 8254 5
= 8251 8255
all 8256
s 7320
* 6732 17
+ 8259 5
* 8258 8260
+ 17 8261
* 1 8260
+ 8263 17
* 8264 6733
+ 8265 5
= 8262 8266
all 8267
all 8268
spec 512 237 1365
spec 8269 127 8270
spec 8257 5 8271
spec 8246 1 8272
mp 8237 8238 8273
intro 8274
mp 8091 8232 8275
intro 8276
mp 8094 1365 8277
= 7375 8099
imp 8279 89
all 8280
imp 8281 89
* 5864 1
= 8283 5
imp 8284 89
all 8285
imp 8286 89
+ 747 5
= 8288 5901
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
imp 5900 8293
imp 8294 89
imp 8287 8295
imp 5908 8296
+ 8248 112
* 8033 8298
= 169 5910
imp 8300 89
all 8301
imp 8302 89
+ 5915 17
= 780 8304
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
imp 8303 8309
imp 8310 89
* 5910 1
= 8312 5
imp 8313 89
all 8314
imp 8315 89
+ 780 5
= 8317 8304
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
imp 8303 8322
imp 8323 89
imp 8316 8324
imp 8311 8325
all 8326
= 169 6469
imp 8328 89
all 8329
imp 8330 89
+ 6474 17
= 1849 8332
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
imp 8331 8337
imp 8338 89
* 6469 1
= 8340 5
imp 8341 89
all 8342
imp 8343 89
+ 1849 5
= 8345 8332
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
imp 8331 8350
imp 8351 89
imp 8344 8352
imp 8339 8353
all 8354
all 8355
= 1912 519
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
imp 517 8361
imp 8362 89
+ 1912 5
= 8364 519
imp 8365 89
all 8366
imp 8367 89
imp 8368 89
imp 517 8369
imp 8370 89
imp 531 8371
imp 8363 8372
all 8373
all 8374
all 8375
spec 545 569 1365
spec 8376 252 8377
spec 8356 5 8378
spec 8327 1 8379
spec 8297 8299 8380
mp 585 8381 1365
= 7375 8096
imp 8383 89
all 8384
imp 8385 89
* 846 576
s 8387
* 8388 127
s 8389
= 8283 8390
imp 8391 89
all 8392
imp 8393 89
* 8390 5
= 8283 8395
imp 8396 89
all 8397
imp 8398 89
imp 8394 8399
= 8312 17
imp 8401 89
all 8402
imp 8403 89
= 8312 69
imp 8405 89
all 8406
imp 8407 89
imp 8404 8408
all 8409
spec 322 8030 1365
spec 8410 8033 8411
spec 8400 8298 8412
* 6 576
s 8414
* 8415 1
= 8416 8390
imp 8417 89
all 8418
imp 8419 89
imp 2130 8420
spec 8421 5 1365
mp 568 8422 1365
mp 8386 8413 8423
mp 8282 8382 8424
intro 8425
intro 8426
gen 8427
gen 8428
mp 8111 8278 8429
intro 8430
mp 8114 8120 8431
intro 8432
mp 8082 1365 8433
intro 8434
gen 8435
mp 8041 8064 8436
intro 8437
dne 8438
intro 8439
intro 8440
intro 8441
gen 8442
gen 8443
gen 8444
gen 8445
mp 609 8029 8446
intro 8447
mp 517 1365 1365
intro 8449
intro 8450
mp 525 1365 8451
intro 8452
dne 8453
mp 517 1365 8454
mp 523 1365 1365
intro 8456
intro 8457
mp 525 1365 8458
intro 8459
dne 8460
+ 569 17
= 8462 8065
imp 8463 89
all 8464
imp 8465 89
= 7297 17
imp 8467 89
all 8468
+ 576 112
+ 6738 127
= 8470 8471
imp 8472 89
all 8473
imp 8474 89
* 8 6702
+ 8476 112
= 8462 8477
spec 8473 8 1365
* 18 6733
+ 8480 127
= 4482 8481
* 5 6702
+ 8483 112
= 1 576
refl 569
law 8486
subst 8485 569 8484 1365 8487
* 17 6733
+ 8489 127
+ 8490 1
= 8491 8481
* 6733 5
= 1 8493
refl 7297
law 8495
subst 8494 7297 17 1365 8496
subst 2639 17 7297 8497 2647
+ 8490 8493
= 8499 1
* 127 252
* 1 8501
* 5 8501
+ 253 112
+ 8503 8504
+ 5 8505
+ 2605 8506
+ 8502 8507
+ 1 8508
= 1 8481
= 8481 1
+ 8503 253
+ 5 8512
+ 2605 8513
+ 8502 8514
+ 1 8515
+ 8516 112
* 252 569
* 5 8518
* 17 8518
+ 8520 3140
+ 17 8521
+ 995 8522
+ 8519 8523
+ 5 8524
+ 8525 127
= 8526 1
+ 8515 112
+ 1 8528
+ 8524 127
+ 5 8530
= 8531 8
= 8530 1
+ 8514 112
+ 8502 8534
+ 8523 127
+ 8519 8536
+ 8519 1
= 8537 8538
= 8536 1
+ 8513 112
+ 2605 8541
+ 8522 127
+ 995 8543
+ 995 1
= 8544 8545
= 8543 1
+ 8512 112
+ 5 8548
+ 8521 127
+ 17 8550
= 8551 25
+ 8521 1
+ 3140 1
+ 8520 8554
= 8553 8555
* 569 576
* 112 8557
+ 8558 5
+ 8559 1
+ 8558 8
= 8560 8561
all 8562
spec 23 8503 1365
spec 8563 253 8564
spec 8556 112 8565
refl 8549
law 8567
subst 8552 8548 8505 8566 8568
+ 8522 1
+ 17 8553
= 8570 8571
= 159 4469
all 8573
spec 23 5 1365
spec 8574 8512 8575
spec 8572 112 8576
subst 8547 8549 8506 8569 8577
refl 8542
law 8579
subst 8546 8541 8506 8578 8580
+ 8523 1
+ 995 8570
= 8582 8583
* 17 576
+ 8585 5
+ 8586 1
+ 8585 8
= 8587 8588
all 8589
spec 23 2605 1365
spec 8590 8513 8591
spec 8584 112 8592
subst 8540 8542 8507 8581 8593
refl 8535
law 8595
subst 8539 8534 8507 8594 8596
+ 8524 1
+ 8519 8582
= 8598 8599
* 17 8557
+ 8601 5
+ 8602 1
+ 8601 8
= 8603 8604
all 8605
spec 23 8502 1365
spec 8606 8514 8607
spec 8600 112 8608
subst 8533 8535 8508 8597 8609
refl 8529
law 8611
subst 8532 8528 8508 8610 8612
+ 8525 1
+ 5 8598
= 8614 8615
spec 22 8515 1481
spec 8616 112 8617
subst 8527 8529 8509 8613 8618
= 8481 2529
= 8480 1
+ 8501 252
+ 51 8622
* 13 8623
+ 5 17
+ 8518 569
+ 51 8626
* 8625 8627
= 8628 1
+ 8502 2605
+ 1 8630
+ 8631 8513
+ 8519 995
+ 5 8633
+ 8634 8522
= 8635 1
+ 8630 8513
+ 1 8637
+ 8633 8522
+ 5 8639
= 8640 8
+ 8633 1
+ 8519 8545
= 8642 8643
spec 8606 2605 8607
spec 8644 8513 8645
refl 8638
law 8647
subst 8641 8637 8515 8646 8648
+ 8634 1
+ 5 8642
= 8650 8651
spec 22 8630 1481
spec 8652 8513 8653
subst 8636 8638 8516 8649 8654
* 1 8623
* 5 8623
+ 8656 8657
* 5 8627
* 17 8627
+ 8659 8660
= 8661 1
+ 8631 8657
+ 8634 8660
= 8664 8650
= 8660 1
* 5 51
* 5 8622
+ 8667 8668
* 17 51
* 17 8626
+ 8670 8671
= 8672 1
+ 5 8668
+ 17 8671
= 8675 25
+ 8518 1
* 17 8677
+ 8520 70
= 8678 8679
* 112 8
+ 148 311
= 8681 8682
all 8683
spec 74 5 1365
spec 8684 8501 8685
spec 8680 252 8686
refl 8674
law 8688
subst 8676 8668 8512 8687 8689
+ 1 8671
= 8672 8691
spec 53 5 1365
refl 8669
law 8694
subst 8692 8667 5 8693 8695
subst 8673 8674 8513 8690 8696
* 17 289
+ 8670 70
= 8698 8699
spec 8684 51 8685
spec 8700 8622 8701
subst 8666 8669 8513 8697 8702
refl 8663
law 8704
subst 8665 8657 8513 8703 8705
+ 1 8660
= 8661 8707
= 8659 1
* 1 8622
+ 52 8710
* 5 8626
+ 8667 8712
= 8713 1
+ 1 8710
+ 5 8712
= 8716 8
* 5 8677
+ 8519 59
= 8718 8719
spec 74 1 1365
spec 73 8501 8721
spec 8720 252 8722
refl 8715
law 8724
subst 8717 8710 8630 8723 8725
+ 1 8712
= 8713 8727
spec 53 1 1365
refl 8711
law 8730
subst 8728 52 1 8729 8731
subst 8714 8715 8631 8726 8732
* 5 289
+ 8667 59
= 8734 8735
spec 73 51 8721
spec 8736 8622 8737
subst 8709 8711 8631 8733 8738
refl 8658
law 8740
subst 8708 8656 8631 8739 8741
subst 8662 8663 8632 8706 8742
* 8625 1
+ 59 70
= 8744 8745
spec 80 1 1365
spec 79 5 8747
spec 8746 8623 8748
subst 8629 8658 8632 8743 8749
subst 8629 8632 8516 8655 8750
* 13 6702
* 8625 6733
= 8753 8744
= 6733 1
+ 8622 51
+ 8626 51
= 8757 1
+ 51 252
+ 8501 8759
+ 8518 289
+ 51 8677
= 8761 8762
+ 8557 8
+ 8557 1
+ 5 8765
= 8764 8766
all 8767
spec 34 8501 1365
spec 8768 51 8769
spec 8763 252 8770
+ 252 51
+ 8501 8772
+ 569 51
+ 8518 8774
= 8775 8677
+ 1 569
= 2402 8777
spec 15 252 1365
spec 8778 51 8779
refl 8773
law 8781
subst 8776 8772 8759 8780 8782
+ 8626 1
+ 8518 2402
= 8784 8785
+ 8557 5
+ 8787 1
= 8788 8764
all 8789
spec 23 8501 1365
spec 8790 252 8791
spec 8786 51 8792
subst 8758 8773 8760 8783 8793
subst 8758 8760 8623 8771 8794
s 8622
= 1 8757
+ 8622 0
s 8798
+ 8626 0
s 8800
= 8801 193
add0 8622
law 8803
refl 8799
law 8805
subst 8802 8798 8622 8804 8806
addS 8622 0
law 8808
subst 8758 8799 8796 8807 8809
refl 8756
law 8811
subst 8797 8756 8796 8810 8812
= 6733 193
= 6732 1
+ 51 127
* 8816 252
* 8759 569
= 8818 1
+ 252 8501
spec 8778 8501 8779
+ 8158 8501
* 51 569
+ 8823 8518
+ 1 8518
= 8824 8825
spec 56 252 1365
refl 8822
law 8828
subst 8826 8158 252 8827 8829
* 8759 1
+ 55 2629
= 8831 8832
spec 1516 127 1517
spec 8833 252 8834
subst 8819 8822 8820 8830 8835
subst 8819 8820 8622 8821 8836
= 6732 2982
= 620 1
+ 127 51
spec 4171 51 4172
= 1 8772
= 8772 1
+ 127 0
s 8844
+ 252 0
s 8846
= 8847 193
add0 127
law 8849
refl 8845
law 8851
subst 8848 8844 127 8850 8852
addS 127 0
law 8854
subst 8843 8845 618 8853 8855
refl 8840
law 8857
subst 8842 8840 618 8856 8858
subst 8839 8840 8816 8841 8859
refl 6701
law 8861
subst 8838 618 8816 8860 8862
subst 8815 8817 8622 8837 8863
refl 6702
law 8865
subst 8814 6701 8622 8864 8866
subst 8755 8796 8756 8813 8867
subst 8755 8756 8623 8795 8868
refl 8752
law 8870
subst 8754 6702 8623 8869 8871
= 8480 6738
spec 4012 1 4013
refl 8476
law 8875
subst 8873 8 13 8874 8876
subst 8621 8752 8624 8872 8877
subst 8621 8624 8516 8751 8878
refl 8477
law 8880
subst 8620 8476 8516 8879 8881
subst 8511 8517 8509 8619 8882
subst 8510 8477 8509 8883 8881
+ 8506 8631
+ 3140 127
+ 8520 8886
+ 17 8887
+ 8888 8634
= 8889 1
+ 2605 8505
+ 8502 8891
+ 1 8892
+ 5 8893
+ 995 8887
+ 8519 8895
+ 5 8896
+ 17 8897
= 8898 1
+ 5 8892
+ 1 8900
+ 17 8896
+ 5 8902
= 8903 8
= 8902 1
+ 5 8891
+ 8502 8906
+ 17 8895
+ 8519 8908
= 8909 8538
+ 17 8545
+ 995 25
= 8911 8912
all 4471
spec 34 5 1365
spec 8914 2605 8915
spec 8913 8505 8916
refl 8907
law 8918
subst 8910 8906 8507 8917 8919
+ 17 8538
+ 8519 25
= 8921 8922
spec 8914 8502 8915
spec 8923 8891 8924
subst 8905 8907 8508 8920 8925
refl 8901
law 8927
subst 8904 8900 8508 8926 8928
spec 8914 1 8915
spec 32 8892 8930
subst 8899 8901 8509 8929 8931
+ 8505 8631
+ 5 8933
+ 8887 8634
+ 17 8935
= 8936 25
= 8935 1
+ 2605 8504
+ 8502 8939
+ 1 8940
+ 8503 8941
+ 995 8886
+ 8519 8943
+ 5 8944
+ 8520 8945
= 8946 1
+ 8503 8940
+ 1 8948
+ 8520 8944
+ 5 8950
= 8951 8
= 8950 1
+ 8503 8939
+ 8502 8954
+ 8520 8943
+ 8519 8956
= 8957 8538
+ 8520 8545
+ 8520 1
+ 995 8960
= 8959 8961
+ 8558 1
+ 5 8963
= 8561 8964
all 8965
spec 34 8503 1365
spec 8966 2605 8967
spec 8962 8504 8968
refl 8955
law 8970
subst 8958 8954 8891 8969 8971
+ 8520 8538
+ 8519 8960
= 8973 8974
spec 8966 8502 8967
spec 8975 8939 8976
subst 8953 8955 8892 8972 8977
refl 8949
law 8979
subst 8952 8948 8892 8978 8980
+ 8520 8
+ 5 8960
= 8982 8983
spec 8966 1 8967
spec 8984 8940 8985
subst 8947 8949 8893 8981 8986
+ 8504 8631
+ 8503 8988
+ 8886 8634
+ 8520 8990
= 8991 8960
= 8990 1
+ 2605 112
+ 8502 8994
+ 1 8995
+ 253 8996
+ 995 127
+ 8519 8998
+ 5 8999
+ 3140 9000
= 9001 1
+ 253 8995
+ 1 9003
+ 3140 8999
+ 5 9005
= 9006 8
= 9005 1
+ 253 8994
+ 8502 9009
+ 3140 8998
+ 8519 9011
= 9012 8538
+ 3140 8545
+ 995 8554
= 9014 9015
+ 4911 8
+ 4911 1
+ 5 9018
= 9017 9019
all 9020
spec 34 253 1365
spec 9021 2605 9022
spec 9016 112 9023
refl 9010
law 9025
subst 9013 9009 8939 9024 9026
+ 3140 8538
+ 8519 8554
= 9028 9029
spec 9021 8502 9022
spec 9030 8994 9031
subst 9008 9010 8940 9027 9032
refl 9004
law 9034
subst 9007 9003 8940 9033 9035
+ 5 8554
= 4403 9037
spec 9021 1 9022
spec 9038 8995 9039
subst 9002 9004 8941 9036 9040
+ 112 8631
+ 253 9042
+ 127 8634
+ 3140 9044
= 9045 8554
= 9044 1
+ 112 8630
+ 1 9048
+ 127 8633
+ 5 9050
= 9051 8
= 9050 1
+ 112 2605
+ 8502 9054
+ 127 995
+ 8519 9056
= 9057 8538
= 128 2529
spec 15 112 1365
spec 9059 2605 9060
refl 9055
law 9062
subst 9058 9054 8994 9061 9063
+ 127 8538
+ 8519 128
= 9065 9066
+ 252 8
+ 5 2397
= 9068 9069
all 9070
spec 34 112 1365
spec 9071 8502 9072
spec 9067 2605 9073
subst 9053 9055 8995 9064 9074
refl 9049
law 9076
subst 9052 9048 8995 9075 9077
spec 9071 1 9072
spec 4474 8630 9079
subst 9047 9049 8996 9078 9080
refl 9043
law 9082
subst 9046 9042 8996 9081 9083
+ 8886 1
+ 3140 128
= 9085 9086
+ 4911 5
+ 9088 1
= 9089 9017
all 9090
spec 23 253 1365
spec 9091 112 9092
spec 9087 8631 9093
subst 8993 9043 8997 9084 9094
subst 8993 8997 8941 9041 9095
refl 8989
law 9097
subst 8992 8988 8941 9096 9098
+ 8887 1
+ 8520 9085
= 9100 9101
spec 8563 8504 8564
spec 9102 8631 9103
subst 8938 8989 8942 9099 9104
subst 8938 8942 8893 8987 9105
refl 8934
law 9107
subst 8937 8933 8893 9106 9108
+ 8888 1
+ 17 9100
= 9110 9111
spec 8574 8505 8575
spec 9112 8631 9113
subst 8890 8934 8894 9109 9114
subst 8890 8894 8509 8932 9115
+ 8506 7297
+ 8888 8493
= 9118 9110
= 8493 1
* 8623 1
* 8627 5
= 9122 1
* 8622 1
+ 55 9124
* 8626 5
+ 218 9126
= 9127 1
+ 1 9124
+ 5 9126
= 9130 8
= 9126 1
* 8501 1
+ 9133 2629
* 8518 5
+ 9135 2156
= 9136 1
+ 8502 2629
+ 8519 2156
= 9139 8538
= 2649 2982
spec 66 252 1365
spec 9141 1 9142
refl 9138
law 9144
subst 9140 2629 2605 9143 9145
+ 1 2156
= 9136 9147
= 9135 1
* 127 2605
* 252 995
= 9151 1
* 2858 252
* 253 1
* 5 2629
= 9154 9155
spec 86 1 1365
spec 85 127 9157
spec 9156 252 9158
* 1208 252
* 2636 569
= 9161 2982
refl 9160
law 9163
subst 9162 1208 2858 4006 9164
= 1 9161
* 2636 1
* 252 59
= 9167 9168
* 2156 1
* 569 59
= 9170 9171
all 9172
spec 86 127 1365
spec 9173 1 9174
spec 9169 252 9175
subst 9166 9160 9150 9176 9164
subst 9152 9160 9153 9165 9177
subst 9152 9153 8502 9159 9178
* 127 2629
* 252 2156
= 9181 2629
refl 9180
law 9183
subst 9182 2629 2605 9143 9184
* 8518 1
* 252 2649
= 9186 9187
spec 9173 252 9174
spec 9188 1 9189
subst 9149 9180 9150 9185 9190
subst 9149 9150 8502 9179 9191
refl 9134
law 9193
subst 9148 9133 8502 9192 9194
subst 9137 9138 8630 9146 9195
* 8626 1
+ 9186 2649
= 9197 9198
* 8787 1
* 8557 1
+ 9201 59
= 9200 9202
all 9203
spec 80 8501 1365
spec 9204 252 9205
spec 9199 1 9206
subst 9132 9134 8630 9196 9207
refl 9129
law 9209
subst 9131 9124 8630 9208 9210
+ 1 9126
= 9127 9212
refl 9125
law 9214
subst 9213 55 1 1501 9215
subst 9128 9129 8631 9211 9216
* 8627 1
+ 55 9197
= 9218 9219
spec 1516 8622 1517
spec 9220 1 9221
subst 9123 9125 8631 9217 9222
= 8493 64
subst 9224 6702 8623 8869 8496
subst 9120 9121 8631 9223 9225
refl 9117
law 9227
subst 9119 7297 8631 9226 9228
+ 1 8493
= 8499 9230
= 8490 1
= 8490 2529
= 8489 1
= 8489 70
refl 8483
law 9236
subst 9235 6702 8623 8869 9237
subst 9234 8657 8513 8703 9238
refl 8484
law 9240
subst 9233 8483 8513 9239 9241
subst 9232 8541 8506 8578 9242
+ 8484 7297
refl 9244
law 9245
subst 9231 8484 8506 9243 9246
subst 8500 9117 8885 9229 9247
subst 8500 8885 8509 9116 9248
subst 8500 8509 8477 8884 9249
subst 8492 7297 17 8498 9250
subst 8482 8484 569 8488 9251
mp 8478 8479 9252
intro 9253
mp 8475 1365 9254
intro 9255
gen 9256
mp 8469 1365 9257
intro 9258
dne 9259
mp 8466 1365 9260
intro 9261
gen 9262
mp 522 8461 9263
intro 9264
dne 9265
mp 536 8455 9266
intro 9267
intro 9268
intro 9269
gen 9270
gen 9271
gen 9272
gen 9273
gen 9274
mp 546 8448 9275
intro 9276
* 723 1234
+ 112 9278
= 9279 1
* 1 1282
* 1 1688
* 112 112
* 17 9283
* 1 9284
+ 17 1688
+ 5 9286
+ 9285 9287
+ 9282 9288
+ 9281 9289
+ 64 9290
* 5 1234
+ 9292 112
* 9293 618
+ 9294 17
= 1 9295
= 9295 1
+ 9285 9286
+ 9282 9298
+ 9281 9299
+ 64 9300
+ 9301 5
* 5 1703
* 112 127
* 5 9304
* 127 127
* 112 9306
* 5 9307
+ 112 9304
+ 9308 9309
+ 9305 9310
+ 9303 9311
+ 1302 9312
+ 9313 17
= 9314 1
+ 9300 5
+ 64 9316
+ 9312 17
+ 1302 9318
= 9319 1303
= 9318 1
+ 9299 5
+ 9281 9322
+ 9311 17
+ 9303 9324
+ 9303 1
= 9325 9326
= 9324 1
+ 9298 5
+ 9282 9329
+ 9310 17
+ 9305 9331
+ 9305 1
= 9332 9333
= 9331 1
+ 9286 5
+ 9285 9336
+ 9309 17
+ 9308 9338
+ 9308 1
= 9339 9340
= 9338 1
+ 5 1688
+ 17 9343
+ 112 25
+ 17 113
= 9345 9346
spec 4475 5 4476
spec 9347 1688 9348
+ 1688 5
+ 17 9350
+ 9304 17
+ 112 9352
= 9353 113
+ 9304 1
+ 1 9304
= 9355 9356
spec 15 1688 1365
spec 9357 5 9358
refl 9351
law 9360
subst 9354 9350 9343 9359 9361
+ 9309 1
+ 112 9355
= 9363 9364
spec 4495 1688 4496
spec 9365 5 9366
subst 9342 9351 9344 9362 9367
subst 9342 9344 9287 9349 9368
refl 9337
law 9370
subst 9341 9336 9287 9369 9371
+ 9310 1
+ 9308 9363
= 9373 9374
* 252 252
* 127 9376
* 17 9377
+ 9378 5
+ 9379 1
+ 9378 8
= 9380 9381
all 9382
spec 23 9285 1365
spec 9383 9286 9384
spec 9375 5 9385
subst 9335 9337 9288 9372 9386
refl 9330
law 9388
subst 9334 9329 9288 9387 9389
+ 9311 1
+ 9305 9373
= 9391 9392
* 17 8501
+ 9394 5
+ 9395 1
+ 9394 8
= 9396 9397
all 9398
spec 23 9282 1365
spec 9399 9298 9400
spec 9393 5 9401
subst 9328 9330 9289 9390 9402
refl 9323
law 9404
subst 9327 9322 9289 9403 9405
+ 9312 1
+ 9303 9391
= 9407 9408
* 17 854
+ 9410 5
+ 9411 1
+ 9410 8
= 9412 9413
all 9414
spec 23 9281 1365
spec 9415 9299 9416
spec 9409 5 9417
subst 9321 9323 9290 9406 9418
refl 9317
law 9420
subst 9320 9316 9290 9419 9421
+ 9313 1
+ 1302 9407
= 9423 9424
+ 9350 1
+ 1688 8
= 9426 9427
all 9428
spec 23 64 1365
spec 9429 9300 9430
spec 9425 5 9431
subst 9315 9317 9291 9422 9432
= 9295 42
= 9294 1
+ 9282 17
+ 64 9436
+ 51 112
* 9437 9438
+ 9305 112
+ 1302 9440
* 9441 8816
= 9442 1
+ 64 9281
+ 9444 9299
+ 1302 9303
+ 9446 1
+ 1302 9326
= 9447 9448
spec 9429 9281 9430
spec 9449 9299 9450
* 64 9438
* 9436 9438
+ 9452 9453
* 1302 8816
* 9440 8816
+ 9455 9456
= 9457 1
+ 9444 9453
+ 9446 9456
= 9460 9447
= 9456 1
+ 9282 9285
+ 9463 9286
+ 9305 9308
+ 9465 1
+ 9305 9340
= 9466 9467
spec 9399 9285 9400
spec 9468 9286 9469
* 9282 9438
* 17 9438
+ 9471 9472
* 9305 8816
* 112 8816
+ 9474 9475
= 9476 1
+ 9463 9472
+ 9465 9475
= 9479 9466
= 9475 1
+ 8670 1688
* 112 51
+ 9483 9304
= 9484 9356
spec 53 17 1365
refl 9482
law 9487
subst 9485 8670 17 9486 9488
* 112 289
+ 9483 311
= 9490 9491
* 127 8
+ 1243 1208
= 9493 9494
all 9495
spec 74 17 1365
spec 9496 51 9497
spec 9492 112 9498
subst 9481 9482 9286 9489 9499
refl 9478
law 9501
subst 9480 9472 9286 9500 9502
+ 1 9475
= 9476 9504
= 9474 1
* 9282 51
* 9282 112
+ 9507 9508
* 9305 51
* 9305 127
+ 9510 9511
= 9512 1
+ 9282 9508
+ 9305 9511
= 9515 9333
= 9511 1
* 1688 112
* 1 9518
* 9304 127
* 5 9520
= 9521 59
* 9304 1
* 112 1208
= 9523 9524
* 1243 1
* 127 59
= 9526 9527
all 9528
spec 86 17 1365
spec 9529 112 9530
spec 9525 112 9531
refl 9519
law 9533
subst 9522 9518 9284 9532 9534
* 9305 1
* 5 9523
= 9536 9537
spec 85 1688 9157
spec 9538 112 9539
subst 9517 9519 9285 9535 9540
refl 9514
law 9542
subst 9516 9508 9285 9541 9543
+ 1 9511
= 9512 9545
spec 53 9282 1365
refl 9509
law 9548
subst 9546 9507 9282 9547 9549
subst 9513 9514 9463 9544 9550
* 9305 289
+ 9510 9536
= 9552 9553
* 9394 8
* 9394 5
* 9394 1
+ 9556 9557
= 9555 9558
all 9559
spec 74 9282 1365
spec 9560 51 9561
spec 9554 112 9562
subst 9506 9509 9463 9551 9563
refl 9473
law 9565
subst 9505 9471 9463 9564 9566
subst 9477 9478 9464 9503 9567
* 9440 1
+ 9536 311
= 9569 9570
* 9395 1
+ 9557 59
= 9572 9573
all 9574
spec 80 9282 1365
spec 9575 17 9576
spec 9571 9438 9577
subst 9462 9473 9464 9568 9578
subst 9462 9464 9299 9470 9579
refl 9459
law 9581
subst 9461 9453 9299 9580 9582
+ 1 9456
= 9457 9584
= 9455 1
* 64 51
* 64 112
+ 9587 9588
* 1302 51
* 1302 127
+ 9590 9591
= 9592 1
+ 64 9588
+ 1302 9591
= 9595 1303
* 1302 1
* 5 70
= 9597 9598
spec 85 5 9157
spec 9599 112 9600
refl 9594
law 9602
subst 9596 9588 9281 9601 9603
+ 1 9591
= 9592 9605
spec 53 64 1365
refl 9589
law 9608
subst 9606 9587 64 9607 9609
subst 9593 9594 9444 9604 9610
* 1302 289
+ 9590 9597
= 9612 9613
* 1688 8
* 1688 5
* 1688 1
+ 9616 9617
= 9615 9618
all 9619
spec 74 64 1365
spec 9620 51 9621
spec 9614 112 9622
subst 9586 9589 9444 9611 9623
refl 9454
law 9625
subst 9585 9452 9444 9624 9626
subst 9458 9459 9445 9583 9627
* 9441 1
+ 9597 9569
= 9629 9630
* 9350 1
+ 9617 59
= 9632 9633
all 9634
spec 80 64 1365
spec 9635 9436 9636
spec 9631 9438 9637
subst 9443 9454 9445 9628 9638
subst 9443 9445 9301 9451 9639
* 9437 356
* 9441 618
= 9642 9629
= 618 1
+ 112 51
spec 9059 51 9060
= 1 8840
= 8840 1
+ 112 0
s 9649
= 8845 193
add0 112
law 9652
refl 9650
law 9654
subst 9651 9649 112 9653 9655
addS 112 0
law 9657
subst 9648 9650 356 9656 9658
refl 9645
law 9660
subst 9647 9645 356 9659 9661
subst 9644 9645 9438 9646 9662
refl 9641
law 9664
subst 9643 356 9438 9663 9665
* 1 618
= 9294 9667
= 9293 1
+ 64 9282
+ 9670 17
+ 1302 9305
+ 9672 1
+ 1302 9333
= 9673 9674
spec 9429 9282 9430
spec 9675 17 9676
= 9293 4482
= 9292 1
* 1 9343
* 5 25
+ 1302 59
= 9681 9682
spec 73 5 8721
spec 9683 1688 9684
= 9292 59
= 1234 1
= 1234 42
= 1208 2858
spec 66 112 1365
spec 9689 17 9690
refl 502
law 9692
subst 9688 406 1688 9691 9693
subst 9687 9350 9343 9359 9694
refl 505
law 9696
subst 9686 502 9343 9695 9697
subst 9679 9680 9670 9685 9698
refl 506
law 9700
subst 9678 505 9670 9699 9701
subst 9669 9671 9437 9677 9702
refl 507
law 9704
subst 9668 506 9437 9703 9705
subst 9435 9641 9439 9666 9706
subst 9435 9439 9301 9640 9707
refl 508
law 9709
subst 9434 507 9301 9708 9710
subst 9297 9302 9291 9433 9711
subst 9296 508 9291 9712 9710
+ 9285 9343
+ 9282 9714
+ 9281 9715
+ 64 9716
+ 17 9717
+ 17 9304
+ 9308 9719
+ 9305 9720
+ 9303 9721
+ 1302 9722
+ 112 9723
= 9724 1
+ 17 9716
+ 64 9726
+ 112 9722
+ 1302 9728
= 9729 1303
= 9728 1
+ 17 9715
+ 9281 9732
+ 112 9721
+ 9303 9734
= 9735 9326
= 9734 1
+ 17 9714
+ 9282 9738
+ 112 9720
+ 9305 9740
= 9741 9333
= 9740 1
+ 9285 9344
+ 112 9719
+ 9308 9745
= 9746 9340
refl 9744
law 9748
subst 9747 9344 9287 9349 9749
+ 112 9340
+ 9308 113
= 9751 9752
spec 4475 9285 4476
spec 9753 9343 9754
subst 9743 9744 9288 9750 9755
refl 9739
law 9757
subst 9742 9738 9288 9756 9758
+ 112 9333
+ 9305 113
= 9760 9761
spec 4475 9282 4476
spec 9762 9714 9763
subst 9737 9739 9289 9759 9764
refl 9733
law 9766
subst 9736 9732 9289 9765 9767
+ 112 9326
+ 9303 113
= 9769 9770
spec 4475 9281 4476
spec 9771 9715 9772
subst 9731 9733 9290 9768 9773
refl 9727
law 9775
subst 9730 9726 9290 9774 9776
+ 112 1303
+ 1302 113
= 9778 9779
spec 4475 64 4476
spec 9780 9716 9781
subst 9725 9727 9291 9777 9782
= 9279 113
= 9278 1
+ 1 1116
+ 51 9786
* 9787 9343
+ 5 1835
+ 51 9789
* 9790 9719
= 9791 1
+ 9281 9463
+ 64 9793
+ 9343 9794
+ 9303 9465
+ 1302 9796
+ 9719 9797
= 9798 1
+ 9285 1688
+ 9282 9800
+ 9281 9801
+ 64 9802
+ 5 9803
+ 9308 9304
+ 9305 9805
+ 9303 9806
+ 1302 9807
+ 17 9808
= 9809 1
+ 5 9802
+ 64 9811
+ 17 9807
+ 1302 9813
= 9814 1303
= 9813 1
+ 5 9801
+ 9281 9817
+ 17 9806
+ 9303 9819
= 9820 9326
= 9819 1
+ 5 9800
+ 9282 9823
+ 17 9805
+ 9305 9825
= 9826 9333
+ 17 9340
+ 9308 25
= 9828 9829
spec 8914 9285 8915
spec 9830 1688 9831
refl 9824
law 9833
subst 9827 9823 9714 9832 9834
+ 17 9333
+ 9305 25
= 9836 9837
spec 8914 9282 8915
spec 9838 9800 9839
subst 9822 9824 9715 9835 9840
refl 9818
law 9842
subst 9821 9817 9715 9841 9843
+ 17 9326
+ 9303 25
= 9845 9846
spec 8914 9281 8915
spec 9847 9801 9848
subst 9816 9818 9716 9844 9849
refl 9812
law 9851
subst 9815 9811 9716 9850 9852
+ 17 1303
+ 1302 25
= 9854 9855
spec 8914 64 8915
spec 9856 9802 9857
subst 9810 9812 9717 9853 9858
+ 1688 9794
+ 5 9860
+ 9304 9797
+ 17 9862
= 9863 25
= 9862 1
+ 1688 9793
+ 64 9866
+ 9304 9796
+ 1302 9868
= 9869 1303
= 9868 1
+ 1688 9463
+ 9281 9872
+ 9304 9465
+ 9303 9874
= 9875 9326
= 9874 1
+ 1688 9285
+ 9282 9878
+ 9304 9308
+ 9305 9880
= 9881 9333
spec 9357 9285 9358
refl 9879
law 9884
subst 9882 9878 9800 9883 9885
+ 9304 9333
+ 9305 9355
= 9887 9888
+ 8501 8
+ 8501 1
+ 5 9891
= 9890 9892
all 9893
spec 34 1688 1365
spec 9894 9282 9895
spec 9889 9285 9896
subst 9877 9879 9801 9886 9897
refl 9873
law 9899
subst 9876 9872 9801 9898 9900
+ 9304 9326
+ 9303 9355
= 9902 9903
spec 9894 9281 9895
spec 9904 9463 9905
subst 9871 9873 9802 9901 9906
refl 9867
law 9908
subst 9870 9866 9802 9907 9909
+ 9304 1303
+ 1302 9355
= 9911 9912
spec 9894 64 9895
spec 9913 9793 9914
subst 9865 9867 9803 9910 9915
refl 9861
law 9917
subst 9864 9860 9803 9916 9918
+ 9719 1
+ 17 9355
= 9920 9921
spec 8574 1688 8575
spec 9922 9794 9923
subst 9799 9861 9804 9919 9924
subst 9799 9804 9717 9859 9925
* 51 9343
* 9786 9343
+ 9927 9928
* 51 9719
* 9789 9719
+ 9930 9931
= 9932 1
+ 9343 9928
+ 9719 9931
= 9935 9920
= 9931 1
+ 9281 9285
+ 9670 9938
+ 9303 9308
+ 9672 9940
= 9941 1
+ 9282 9938
+ 64 9943
+ 9305 9940
+ 1302 9945
= 9946 1303
+ 9305 9326
+ 9303 9333
= 9948 9949
+ 9394 1
+ 5 9951
= 9397 9952
all 9953
spec 34 9282 1365
spec 9954 9281 9955
spec 9950 9285 9956
refl 9944
law 9958
subst 9947 9943 9793 9957 9959
spec 9675 9938 9676
subst 9942 9944 9794 9960 9961
* 1116 9343
+ 9680 9963
* 5 9719
* 1835 9719
+ 9965 9966
= 9967 1
+ 9670 9963
+ 9672 9966
= 9970 9673
= 9966 1
* 1116 5
* 1116 1688
+ 9973 9974
* 1835 17
* 1835 9304
+ 9976 9977
= 9978 1
+ 9281 9974
+ 9303 9977
= 9981 9326
= 9977 1
* 112 1688
* 1 9984
* 127 9304
* 5 9986
= 9987 59
= 9986 1
* 406 112
* 1233 127
= 9991 2858
refl 9990
law 9993
subst 9992 406 1688 9691 9994
= 1 9991
* 1233 1
* 127 311
= 9997 9998
all 9169
spec 86 112 1365
spec 10000 17 10001
spec 9999 112 10002
subst 9996 9990 9984 10003 9994
subst 9989 9990 9518 9995 10004
subst 9989 9518 9284 9532 10005
refl 9985
law 10007
subst 9988 9984 9284 10006 10008
* 1835 1
* 5 1208
= 10010 10011
spec 85 112 9157
spec 10012 1688 10013
subst 9983 9985 9285 10009 10014
refl 9980
law 10016
subst 9982 9974 9285 10015 10017
+ 1 9977
= 9978 10019
= 9976 1
* 1 148
* 5 146
= 10023 59
spec 9689 5 9690
refl 10022
law 10026
subst 10024 148 1282 10025 10027
spec 10012 5 10013
subst 10021 10022 9281 10028 10029
refl 9975
law 10031
subst 10020 9973 9281 10030 10032
subst 9979 9980 9938 10018 10033
* 1835 25
+ 9976 10010
= 10035 10036
* 17 252
* 10038 8
* 10038 5
* 10038 1
+ 10040 10041
= 10039 10042
all 10043
spec 74 1116 1365
spec 10044 5 10045
spec 10037 1688 10046
subst 9972 9975 9938 10034 10047
refl 9969
law 10049
subst 9971 9963 9938 10048 10050
+ 1 9966
= 9967 10052
refl 9964
law 10054
subst 10053 9680 9670 9685 10055
subst 9968 9969 9939 10051 10056
* 9789 1
+ 59 10010
= 10058 10059
spec 79 1116 8747
spec 10060 9343 10061
subst 9937 9964 9939 10057 10062
subst 9937 9939 9794 9962 10063
refl 9934
law 10065
subst 9936 9928 9794 10064 10066
+ 1 9931
= 9932 10068
= 9930 1
* 51 1688
+ 218 10071
* 51 9304
+ 3348 10073
= 10074 1
+ 5 10071
+ 17 10073
= 10077 25
spec 56 1688 1365
refl 10076
law 10080
subst 10078 10071 1688 10079 10081
+ 1 10073
= 10074 10083
spec 56 5 1365
refl 10072
law 10086
subst 10084 218 5 10085 10087
subst 10075 10076 9343 10082 10088
* 51 25
+ 3348 55
= 10090 10091
* 51 8
+ 218 55
= 10093 10094
all 10095
spec 74 51 1365
spec 10096 5 10097
spec 10092 1688 10098
subst 10070 10072 9343 10089 10099
refl 9929
law 10101
subst 10069 9927 9343 10100 10102
subst 9933 9934 9795 10067 10103
* 9790 1
+ 55 10058
= 10105 10106
spec 1516 9786 1517
spec 10107 9343 10108
subst 9792 9929 9795 10104 10109
subst 9792 9795 9717 9926 10110
* 9787 502
* 9790 1234
= 10113 10105
refl 10112
law 10115
subst 10114 502 9343 9695 10116
* 1 1234
= 9278 10118
= 723 1
+ 9786 51
+ 9789 51
= 10122 1
+ 51 1116
+ 1 10124
spec 1464 1116 1466
+ 1116 51
+ 1 10127
+ 1835 51
+ 5 10129
= 10130 8
+ 1 1835
= 1836 10132
spec 15 1116 1365
spec 10133 51 10134
refl 10128
law 10136
subst 10131 10127 10124 10135 10137
+ 9789 1
+ 5 1836
= 10139 10140
spec 22 1116 1481
spec 10141 51 10142
subst 10123 10128 10125 10138 10143
subst 10123 10125 9787 10126 10144
s 9786
= 1 10122
+ 9786 0
s 10148
+ 9789 0
s 10150
= 10151 193
add0 9786
law 10153
refl 10149
law 10155
subst 10152 10148 9786 10154 10156
addS 9786 0
law 10158
subst 10123 10149 10146 10157 10159
refl 10121
law 10161
subst 10147 10121 10146 10160 10162
= 723 193
= 625 1
* 9438 1
* 8816 5
= 10167 1
+ 55 311
+ 218 1243
= 10170 1
+ 1 311
+ 5 1243
= 10173 8
spec 9689 1 9690
refl 10172
law 10176
subst 10174 311 1116 10175 10177
+ 1 1243
= 10170 10179
refl 10169
law 10181
subst 10180 55 1 1501 10182
subst 10171 10172 9786 10178 10183
* 8816 1
+ 55 1208
= 10185 10186
spec 1516 112 1517
spec 10187 1 10188
subst 10168 10169 9786 10184 10189
= 625 64
refl 361
law 10192
subst 10191 356 9438 9663 10193
subst 10165 10166 9786 10190 10194
refl 501
law 10196
subst 10164 361 9786 10195 10197
subst 10120 10146 10121 10163 10198
subst 10120 10121 9787 10145 10199
refl 503
law 10201
subst 10119 501 9787 10200 10202
subst 9785 10112 9788 10117 10203
subst 9785 9788 9717 10111 10204
refl 504
law 10206
subst 9784 503 9717 10205 10207
subst 9280 9718 9291 9783 10208
subst 9280 9291 508 9713 10209
gen 10210
gen 10211
gen 10212
gen 10213
mp 513 9277 10214
intro 10215
imp 480 8037
all 10217
imp 10218 89
all 10219
imp 10220 89
imp 204 10221
all 10222
spec 10222 1 1365
spec 92 1 1365
mp 92 10224 10225
intro 10226
imp 360 8037
all 10228
imp 10229 89
all 10230
imp 10231 89
imp 436 10232
imp 10222 10233
all 10234
= 7 0
imp 10236 89
all 10237
imp 10238 89
imp 10239 491
all 10240
imp 10241 89
all 10242
imp 10243 89
imp 97 10244
ind 10222
s 2420
* 10247 1
* 238 0
s 10249
= 10248 10250
imp 10251 89
all 10252
imp 10253 89
imp 10239 10254
all 10255
spec 10242 0 1365
spec 181 1 1365
imp 97 186
imp 236 10259
= 722 17
imp 10261 89
all 10262
imp 10263 89
imp 108 2576
imp 10264 10265
all 10266
spec 125 193 1365
spec 10267 0 10268
spec 10260 1 10269
mp 10239 10270 1365
mp 97 10271 4817
mp 180 10258 10272
intro 10273
dne 10274
intro 10275
gen 10276
mp 10256 10257 10277
intro 10278
intro 10279
mp 10245 10246 10280
spec 7256 5 7257
mp 102 10282 7259
mp 436 10283 1365
mp 204 1365 10284
= 7 618
imp 10286 89
all 10287
imp 10288 89
* 6733 17
s 10290
= 8047 10291
imp 10292 89
all 10293
imp 10294 89
imp 10289 10295
all 10296
imp 10297 89
all 10298
imp 10299 89
* 441 5
= 10301 8247
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
all 10306
= 113 112
imp 10308 89
all 10309
imp 10310 89
* 571 5
= 10312 8258
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
imp 905 10319
imp 8194 10320
imp 6731 10321
imp 2338 10322
imp 2410 6781
imp 302 10324
all 10325
* 742 5
s 8283
= 10327 10328
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
imp 436 10335
imp 6862 10336
imp 10326 10337
imp 6777 10338
all 10339
= 289 576
imp 10341 89
all 10342
imp 10343 89
= 59 747
imp 10345 89
all 10346
imp 10347 89
imp 421 10348
imp 302 10349
all 10350
* 775 5
* 5984 1
s 10353
= 10352 10354
imp 10355 89
all 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 436 10361
imp 432 10362
imp 10351 10363
imp 10344 10364
all 10365
all 10366
spec 457 112 1365
spec 10367 17 10368
spec 10340 17 10369
spec 10323 5 10370
mp 417 10371 1365
mp 428 10372 1365
spec 92 17 1365
mp 10311 10373 10374
mp 797 10375 1365
= 7 620
imp 10377 89
all 10378
imp 10379 89
* 8388 17
s 10381
= 8416 10382
imp 10383 89
all 10384
imp 10385 89
imp 10380 10386
all 10387
imp 10388 89
all 10389
imp 10390 89
= 7 846
imp 10392 89
all 10393
imp 10394 89
* 7006 1
* 7037 17
s 10397
= 10396 10398
imp 10399 89
all 10400
imp 10401 89
imp 10395 10402
all 10403
imp 10404 89
all 10405
imp 10406 89
* 127 10382
+ 10408 17
* 8388 10409
s 10410
= 8416 10411
imp 10412 89
all 10413
imp 10414 89
imp 10380 10415
all 10416
* 17 8247
+ 10418 1
spec 10405 10419 1365
* 775 1
= 10421 5
imp 10422 89
all 10423
imp 10424 89
s 8493
* 8096 10426
* 112 10426
+ 10428 5
* 6733 10429
s 10430
= 1 10411
* 8388 1
s 10433
* 127 10434
+ 10435 1
* 8388 10436
s 10437
* 8390 10434
= 10438 10439
* 7037 1
s 10441
* 5 10442
+ 10443 1
* 7037 10444
s 10445
* 7037 5
s 10447
* 10448 10442
= 10446 10449
all 10450
spec 468 6733 1365
spec 10451 112 10452
spec 10440 5 10453
refl 10431
law 10455
subst 10432 10431 10427 10454 10456
= 1 127
imp 10458 89
* 8390 10382
= 8416 10460
imp 10461 89
all 10462
imp 10463 89
* 7037 252
s 10465
= 10421 10466
imp 10467 89
all 10468
imp 10469 89
* 10466 5
= 10421 10471
imp 10472 89
all 10473
imp 10474 89
imp 10470 10475
= 8340 17
imp 10477 89
all 10478
imp 10479 89
= 8340 69
imp 10481 89
all 10482
imp 10483 89
imp 10480 10484
all 10485
* 193 569
s 10487
spec 322 10488 1365
spec 10486 8096 10489
spec 10476 10426 10490
= 10396 10466
imp 10492 89
all 10493
imp 10494 89
imp 2130 10495
spec 10496 1 1365
spec 209 127 7987
spec 325 1 1365
spec 324 127 10499
mp 10380 10500 1365
mp 6134 10498 10501
mp 10459 10502 1365
mp 1242 10497 10503
mp 8420 10491 10504
mp 10464 1365 10505
intro 10506
* 7037 112
s 10508
* 10466 10509
= 10396 10510
imp 10511 89
all 10512
imp 10513 89
subst 2300 1 127 1365 2309
* 846 747
s 10516
* 10517 1
= 10518 5
imp 10519 89
all 10520
imp 10521 89
* 10426 8096
= 1 10460
* 8390 1
* 1 8390
= 10525 10526
spec 66 8096 1365
spec 10527 10426 10528
refl 10427
law 10530
subst 10524 10427 10523 10529 10531
* 5954 1
= 10533 10382
imp 10534 89
all 10535
imp 10536 89
= 10518 10509
imp 10538 89
all 10539
imp 10540 89
* 10509 5
= 10518 10542
imp 10543 89
all 10544
imp 10545 89
imp 10541 10546
* 1642 780
s 10548
* 10549 1
= 10550 17
imp 10551 89
all 10552
imp 10553 89
= 10550 69
imp 10555 89
all 10556
imp 10557 89
imp 10554 10558
all 10559
spec 322 5925 1365
spec 10560 10426 10561
spec 10547 8096 10562
* 5925 17
= 10564 10426
spec 10535 17 1365
mp 10565 10566 1365
intro 10567
mp 10537 10563 10568
subst 10522 10523 10427 10532 10569
subst 10514 127 1 10515 10570
mp 10464 1365 10571
intro 10572
mp 10459 10507 10573
intro 10574
dne 10575
subst 10425 10427 10431 10457 10576
intro 10577
gen 10578
mp 10417 10420 10579
intro 10580
mp 10407 1365 10581
intro 10582
gen 10583
mp 10304 1365 10584
intro 10585
dne 10586
mp 10391 1365 10587
intro 10588
gen 10589
mp 10307 10376 10590
intro 10591
dne 10592
mp 10300 1365 10593
intro 10594
gen 10595
mp 10220 10285 10596
intro 10597
dne 10598
intro 10599
intro 10600
gen 10601
mp 10235 10281 10602
mp 10223 10227 10603
intro 10604
intro 10605
gen 10606
gen 10607
mp 500 10216 10608
intro 10609
s 148
* 17 10611
+ 10612 5
* 112 10613
s 10614
= 10615 1
* 17 17
* 5 10617
* 1 10618
+ 4864 1302
+ 10619 10620
+ 51 10621
s 406
* 10623 10611
= 1 10624
= 10624 1
+ 51 1302
+ 51 4864
* 10627 10628
+ 51 1688
+ 51 1282
* 10630 10631
= 10632 1
+ 10619 1302
+ 10628 10634
* 5 9284
+ 10636 1688
+ 10631 10637
= 10638 1
+ 4864 10634
+ 51 10640
+ 1282 10637
+ 51 10642
= 10643 289
+ 10636 1
+ 1282 10645
+ 10636 1283
= 10646 10647
+ 1703 8
+ 5 1704
= 10649 10650
all 10651
spec 34 4864 1365
spec 10652 10619 10653
spec 10648 1302 10654
refl 10641
law 10656
subst 10644 10640 10621 10655 10657
+ 10631 1
+ 51 1283
= 10659 10660
+ 1512 1
= 10662 1463
all 10663
spec 23 51 1365
spec 10664 4864 10665
spec 10661 10634 10666
subst 10639 10641 10622 10658 10667
* 51 10628
* 1302 10628
+ 10669 10670
* 51 10631
* 1688 10631
+ 10672 10673
= 10674 1
+ 10628 10670
+ 10631 10673
= 10677 10659
= 10673 1
+ 1302 10619
+ 1 1688
= 1689 10681
spec 15 1302 1365
spec 10682 10619 10683
* 1302 4864
+ 9590 10685
* 1688 51
* 1688 1282
+ 10687 10688
= 10689 1
+ 1302 10685
+ 1688 10688
= 10692 1689
= 10688 1
* 1 10617
* 5 10695
* 5 9283
* 17 10697
= 10698 1
* 64 10617
spec 9599 10617 9600
* 59 10617
* 69 9283
* 1 9283
= 10703 10704
= 70 4864
spec 66 5 1365
spec 10706 1 10707
refl 10702
law 10709
subst 10705 59 64 10708 10710
= 1 10703
* 148 1
* 112 59
= 10713 10714
all 10715
spec 86 5 1365
spec 10716 1 10717
spec 84 10617 10718
subst 10712 10702 10696 10719 10710
subst 10699 10702 10700 10711 10720
subst 10699 10700 10619 10701 10721
* 17 4864
* 5 10723
* 112 1282
* 17 10725
= 10726 70
= 10725 1
* 4864 17
* 1282 1
* 5 311
= 10730 10731
spec 85 17 9157
spec 10732 17 10733
* 70 17
* 148 112
= 10736 1116
= 311 1116
spec 66 17 1365
spec 10738 1 10739
refl 10735
law 10741
subst 10737 70 4864 10740 10742
= 1 10736
spec 9529 1 9530
spec 10715 17 10745
subst 10744 10735 10723 10746 10742
subst 10728 10735 10729 10743 10747
subst 10728 10729 10695 10734 10748
refl 10724
law 10750
subst 10727 10723 10695 10749 10751
* 17 311
= 9617 10753
spec 10716 17 10717
spec 10754 4864 10755
subst 10694 10724 10696 10752 10756
subst 10694 10696 10619 10722 10757
refl 10691
law 10759
subst 10693 10685 10619 10758 10760
+ 1 10688
= 10689 10762
spec 53 1302 1365
refl 10686
law 10765
subst 10763 9590 1302 10764 10766
subst 10690 10691 10680 10761 10767
* 1688 289
+ 10687 9617
= 10769 10770
* 9304 8
* 9304 5
+ 10773 9523
= 10772 10774
all 10775
spec 74 1302 1365
spec 10776 51 10777
spec 10771 4864 10778
subst 10679 10686 10680 10768 10779
subst 10679 10680 10634 10684 10780
refl 10676
law 10782
subst 10678 10670 10634 10781 10783
+ 1 10673
= 10674 10785
= 10672 1
* 51 51
* 51 4864
+ 10788 10789
* 51 1282
+ 10788 10791
= 10792 1
+ 51 10789
+ 51 10791
= 10795 289
spec 56 4864 1365
refl 10794
law 10798
subst 10796 10789 4864 10797 10799
+ 1 10791
= 10792 10801
spec 56 51 1365
refl 10790
law 10804
subst 10802 10788 51 10803 10805
subst 10793 10794 10628 10800 10806
* 51 289
+ 10788 55
= 10808 10809
spec 10096 51 10097
spec 10810 4864 10811
subst 10787 10790 10628 10807 10812
refl 10671
law 10814
subst 10786 10669 10628 10813 10815
subst 10675 10676 10635 10784 10816
* 10630 1
+ 55 9617
= 10818 10819
spec 1516 1302 1517
spec 10820 10628 10821
subst 10633 10671 10635 10817 10822
subst 10633 10635 10622 10668 10823
* 10627 459
* 10630 10611
= 10826 10818
= 10611 1
+ 4864 51
+ 1 1282
= 1283 10830
spec 15 4864 1365
spec 10831 51 10832
s 4864
+ 1282 51
= 1 10835
= 10835 1
+ 4864 0
s 10838
+ 1282 0
s 10840
= 10841 193
add0 4864
law 10843
refl 10839
law 10845
subst 10842 10838 4864 10844 10846
addS 4864 0
law 10848
subst 10837 10839 10834 10847 10849
refl 10829
law 10851
subst 10836 10829 10834 10850 10852
= 10611 193
refl 459
law 10855
subst 10854 70 4864 10740 10856
subst 10828 10834 10829 10853 10857
subst 10828 10829 10628 10833 10858
refl 10825
law 10860
subst 10827 459 10628 10859 10861
* 1 10611
= 10624 10863
= 10623 1
+ 1302 51
spec 10682 51 10683
s 1302
+ 1688 51
= 1 10869
= 10869 1
+ 1302 0
s 10872
+ 1688 0
s 10874
= 10875 193
add0 1302
law 10877
refl 10873
law 10879
subst 10876 10872 1302 10878 10880
addS 1302 0
law 10882
subst 10871 10873 10868 10881 10883
refl 10866
law 10885
subst 10870 10866 10868 10884 10886
= 10623 193
spec 10738 5 10739
refl 464
law 10890
subst 10888 69 1302 10889 10891
subst 10865 10868 10866 10887 10892
subst 10865 10866 10627 10867 10893
refl 465
law 10895
subst 10864 464 10627 10894 10896
subst 10626 10825 10629 10862 10897
subst 10626 10629 10622 10824 10898
subst 10625 465 10622 10899 10896
+ 10621 51
+ 1282 1688
+ 10636 10902
+ 10903 51
= 10904 1
+ 51 10620
+ 10619 10906
+ 10636 289
+ 51 10645
= 10908 10909
* 17 9307
+ 10911 8
+ 10911 1
+ 5 10913
= 10912 10914
all 10915
spec 34 10619 1365
spec 10916 51 10917
spec 10910 10620 10918
+ 10620 51
+ 10619 10920
+ 10902 51
+ 10636 10922
= 10923 10645
= 10922 1
+ 4864 10627
+ 1282 289
= 10927 10660
spec 10652 51 10653
spec 10928 1302 10929
+ 4864 10866
+ 1282 10869
= 10932 1283
refl 10931
law 10934
subst 10933 10866 10627 10867 10935
+ 10902 1
+ 1282 1689
= 10937 10938
+ 4371 1
= 10940 10649
all 10941
spec 23 4864 1365
spec 10942 1302 10943
spec 10939 51 10944
subst 10925 10931 10926 10936 10945
subst 10925 10926 10906 10930 10946
refl 10921
law 10948
subst 10924 10920 10906 10947 10949
+ 10903 1
+ 10636 10937
= 10951 10952
+ 10911 5
+ 10954 1
= 10955 10912
all 10956
spec 23 10619 1365
spec 10957 10620 10958
spec 10953 51 10959
subst 10905 10921 10907 10950 10960
subst 10905 10907 10622 10919 10961
s 10621
= 1 10904
+ 10621 0
s 10965
+ 10903 0
s 10967
= 10968 193
add0 10621
law 10970
refl 10966
law 10972
subst 10969 10965 10621 10971 10973
addS 10621 0
law 10975
subst 10905 10966 10963 10974 10976
refl 10901
law 10978
subst 10964 10901 10963 10977 10979
= 10615 193
= 10614 1
* 1 1302
+ 10983 5
+ 1 10984
* 17 10985
* 5 1688
+ 10987 17
+ 5 10988
* 112 10989
= 10990 1
* 17 10984
+ 70 10992
* 112 10988
+ 148 10994
= 10995 1
+ 4864 10992
+ 1282 10994
= 10998 1283
= 10994 1
* 17 10983
+ 11001 69
* 112 10987
+ 11003 406
= 11004 1
+ 10619 69
+ 10636 406
= 11007 10645
refl 11006
law 11009
subst 11008 69 1302 10889 11010
+ 1 406
= 11004 11012
= 11003 1
* 17 1302
* 1 11015
* 5 9984
= 11017 59
= 9984 1
* 1302 17
spec 10754 17 10755
* 69 17
= 9990 1116
refl 11022
law 11024
subst 11023 69 1302 10889 11025
= 1 9990
* 406 1
* 112 70
= 11028 11029
spec 9529 5 9530
spec 11030 17 11031
subst 11027 11022 11015 11032 11025
subst 11019 11022 11020 11026 11033
subst 11019 11020 10618 11021 11034
refl 11016
law 11036
subst 11018 11015 10618 11035 11037
* 4864 1302
spec 10732 1302 10733
* 70 1302
* 148 1688
= 11042 9282
refl 11041
law 11044
subst 11043 70 4864 10740 11045
= 1 11042
spec 10715 1302 10745
subst 11047 11041 11001 11048 11045
subst 11014 11041 11039 11046 11049
subst 11014 11039 11016 11040 11050
subst 11014 11016 10619 11038 11051
refl 11002
law 11053
subst 11013 11001 10619 11052 11054
subst 11005 11006 10634 11011 11055
+ 10987 1
* 112 11057
+ 11003 311
= 11058 11059
spec 9496 10983 9497
spec 11060 5 11061
subst 11000 11002 10634 11056 11062
refl 10997
law 11064
subst 10999 10992 10634 11063 11065
+ 1 10994
= 10995 11067
refl 10993
law 11069
subst 11068 70 4864 10740 11070
subst 10996 10997 10640 11066 11071
spec 9496 1 9497
spec 8683 10984 11073
subst 10991 10993 10640 11072 11074
subst 10991 10640 10621 10655 11075
= 10614 311
= 10613 1
+ 10984 1
+ 10988 5
= 11080 1
+ 10983 13
+ 10987 8
+ 5 11057
= 11083 11084
* 17 9304
+ 11086 8
+ 11086 1
+ 5 11088
= 11087 11089
all 11090
spec 34 10983 1365
spec 11091 1 11092
spec 11085 5 11093
+ 10983 8
+ 10987 18
= 11096 11057
refl 11095
law 11098
subst 11097 8 13 8874 11099
+ 10988 1
+ 10987 25
= 11101 11102
+ 11086 5
+ 11104 1
= 11105 11087
all 11106
spec 23 10983 1365
spec 11107 5 11108
spec 11103 1 11109
subst 11081 11095 11082 11100 11110
subst 11081 11082 10985 11094 11111
= 10613 13
= 10612 1
* 5 10628
* 17 10631
= 11116 1
+ 5 10983
spec 4012 10983 4013
* 5 4864
+ 8667 11120
* 17 1282
+ 8670 11122
= 11123 1
+ 5 11120
+ 17 11122
= 11126 25
= 11122 1
* 64 17
spec 9599 17 9600
* 59 17
* 69 112
= 11132 1116
refl 11131
law 11134
subst 11133 59 64 10708 11135
= 1 11132
spec 84 17 10718
subst 11137 11131 11120 11138 11135
subst 11128 11131 11129 11136 11139
subst 11128 11129 10983 11130 11140
refl 11125
law 11142
subst 11127 11120 10983 11141 11143
+ 1 11122
= 11123 11145
refl 11121
law 11147
subst 11146 8667 5 8693 11148
subst 11124 11125 11118 11144 11149
spec 8700 4864 8701
subst 11117 11121 11118 11150 11151
subst 11117 11118 10984 11119 11152
= 10612 70
refl 460
law 11155
subst 11154 459 10628 10859 11156
subst 11114 11115 10984 11153 11157
refl 461
law 11159
subst 11113 460 10984 11158 11160
subst 11078 11079 10985 11112 11161
refl 462
law 11163
subst 11077 461 10985 11162 11164
subst 10982 10986 10621 11076 11165
refl 463
law 11167
subst 10981 462 10621 11166 11168
subst 10616 10963 10901 10980 11169
subst 10616 10901 10622 10962 11170
subst 10616 10622 465 10900 11171
gen 11172
gen 11173
gen 11174
mp 469 10610 11175
intro 11176
* 5295 5
* 5925 1
s 11179
= 11178 11180
imp 11181 89
all 11182
imp 11183 89
imp 11184 89
all 11185
imp 11186 89
= 58 252
imp 11188 89
all 11189
spec 6730 193 1365
spec 293 1 1365
mp 293 11191 11192
= 113 127
imp 11194 89
all 11195
imp 11196 89
imp 692 186
imp 6581 11198
spec 10267 17 10268
spec 11199 112 11200
+ 193 5
= 11202 17
spec 478 5 1365
+ 6 17
= 11205 1
+ 51 13
+ 168 5
= 1 11208
= 11208 1
+ 51 17
+ 11211 5
= 11212 1
+ 51 18
= 11214 289
refl 1463
law 11216
subst 11215 8 13 8874 11217
+ 11211 1
+ 51 25
= 11219 11220
spec 10664 5 10665
spec 11221 1 11222
subst 11213 1463 11207 11218 11223
= 11208 13
= 168 1
spec 4012 51 4013
+ 17 51
= 1 11228
= 11228 1
+ 17 0
s 11231
= 11232 193
add0 5
law 11234
refl 4208
law 11236
subst 11233 4207 5 11235 11237
addS 5 0
law 11239
subst 11230 4208 6 11238 11240
refl 1470
law 11242
subst 11229 1470 6 11241 11243
subst 11226 1470 1512 11227 11244
refl 7
law 11246
subst 11225 6 1512 11245 11247
subst 11210 10662 11207 11224 11248
subst 11209 7 11207 11249 11247
+ 289 5
spec 10664 1 10665
spec 10663 5 11252
= 11205 42
refl 11202
law 11255
subst 11254 193 289 4221 11256
subst 11206 11251 11207 11253 11257
subst 11206 11207 7 11250 11258
subst 11206 7 17 1365 11259
mp 11203 11204 11260
intro 11261
mp 480 11201 11262
mp 11197 11263 1365
mp 905 11193 11264
* 6884 5
s 10533
= 11266 11267
imp 11268 89
all 11269
imp 11270 89
imp 11271 89
all 11272
imp 11273 89
* 5295 1
* 5294 5294
* 5294 11276
s 11277
= 11275 11278
imp 11279 89
all 11280
= 289 5294
imp 11282 89
all 11283
imp 11284 89
spec 404 437 1365
= 289 625
imp 11287 89
all 11288
imp 11289 89
imp 302 11290
imp 2347 11291
spec 309 168 1365
spec 11292 252 11293
mp 2343 11294 8225
mp 6777 11295 1365
mp 11285 11286 11296
* 620 747
s 11298
* 11299 5
s 10518
= 11300 11301
imp 11302 89
all 11303
imp 11304 89
imp 11305 89
all 11306
imp 11307 89
* 618 17
* 618 6883
* 11309 11310
+ 11311 5
* 6884 11312
= 11313 11267
imp 11314 89
all 11315
imp 11316 89
* 356 5294
* 2446 11318
+ 11319 1
spec 11306 11320 1365
* 5295 11320
* 5925 11319
s 11323
= 11322 11324
spec 11315 11319 1365
= 11313 1
* 5295 11319
+ 11328 11275
* 6884 11311
+ 11330 11266
= 11331 1
+ 11328 11278
* 6883 6883
* 6883 11334
s 11335
+ 11330 11336
= 11337 1
* 570 11319
s 11339
+ 11328 11340
* 5863 11311
s 11342
+ 11330 11343
= 11344 1
+ 5295 570
* 11346 11319
s 11347
+ 6884 5863
* 11349 11311
s 11350
* 1 11311
s 11352
= 11351 11353
= 1 5954
= 5954 1
+ 356 168
* 11357 569
s 11358
+ 618 356
* 11360 576
s 11361
= 11362 1
+ 5294 570
s 11364
= 1 11349
+ 6884 1
+ 6883 1
s 11368
= 11367 11369
spec 11 5294 1365
spec 11370 570 11371
refl 11346
law 11373
subst 11366 11346 11365 11372 11374
= 11362 193
* 11360 1
+ 628 361
= 11377 11378
+ 620 5
* 11380 1
+ 7475 59
= 11381 11382
all 11383
spec 80 356 1365
spec 11384 168 11385
spec 11379 569 11386
refl 11359
law 11388
subst 11376 11358 11364 11387 11389
subst 11363 11365 11346 11375 11390
s 3126
= 5954 11392
+ 356 17
s 11394
= 1 11360
addS 356 17
law 11397
refl 11357
law 11399
subst 11396 11357 11395 11398 11400
= 620 193
+ 618 112
= 1 11403
refl 11394
law 11405
subst 11404 11394 127 1365 11406
refl 618
law 11408
subst 11402 127 11394 11407 11409
subst 8839 11395 11357 11401 11410
refl 5925
law 11412
subst 11393 618 11357 11411 11413
subst 11356 11359 11346 11391 11414
subst 11355 5925 11346 11415 11413
refl 11348
law 11417
subst 11354 11346 5925 11416 11418
+ 11328 11339
s 11420
+ 11330 11342
s 11422
= 11423 193
= 1 11350
* 11349 1
* 6884 1
* 5863 1
+ 11427 11428
= 11426 11429
+ 11299 5
* 11431 1
* 11299 1
+ 11433 59
= 11432 11434
all 11435
spec 80 5295 1365
spec 11436 570 11437
spec 11430 11319 11438
refl 11347
law 11440
subst 11425 11347 11420 11439 11441
refl 11421
law 11443
subst 11424 11420 11347 11442 11444
addS 11328 11339
law 11446
subst 11345 11421 11348 11445 11447
subst 11345 11348 11324 11419 11448
+ 11330 193
= 11337 11450
= 1 11342
= 11342 1
* 168 2446
* 569 11318
* 11454 11455
* 576 11310
* 1 11457
= 11458 11335
* 356 11309
= 1 11460
= 11460 1
* 356 2432
* 356 17
* 618 11464
= 11465 628
refl 11463
law 11467
subst 11466 2432 569 1365 11468
+ 10987 1282
+ 1302 11470
+ 5 11471
= 1 11465
= 11465 1
+ 5 1302
* 9438 11475
* 8816 9286
= 11477 1
+ 11475 11470
+ 9286 1
+ 17 1689
= 11480 11481
spec 8574 1302 8575
spec 11482 11470 11483
* 51 11475
* 112 11475
+ 11485 11486
* 51 9286
* 127 9286
+ 11488 11489
= 11490 1
+ 11475 11486
+ 9286 11489
= 11493 11480
= 11489 1
+ 1282 10987
+ 1 1703
= 1704 11497
spec 15 1282 1365
spec 11498 10987 11499
* 112 1302
+ 148 11501
* 127 1688
+ 146 11503
= 11504 1
+ 1282 11501
+ 1703 11503
= 11507 1704
= 11503 1
* 5 406
* 17 1233
= 11511 70
refl 11510
law 11513
subst 11512 406 1688 9691 11514
* 1282 17
* 1703 1
* 17 1208
= 11517 11518
spec 10716 112 10717
spec 11519 17 11520
* 148 17
* 146 112
= 11523 1116
refl 11522
law 11525
subst 11524 148 1282 10025 11526
= 1 11523
* 146 1
* 127 70
= 11529 11530
spec 10000 5 10001
spec 11531 17 11532
subst 11528 11522 11501 11533 11526
subst 11509 11522 11516 11527 11534
subst 11509 11516 11510 11521 11535
subst 11509 11510 10987 11515 11536
refl 11506
law 11538
subst 11508 11501 10987 11537 11539
+ 1 11503
= 11504 11541
refl 11502
law 11543
subst 11542 148 1282 10025 11544
subst 11505 11506 11496 11540 11545
* 127 25
+ 146 1208
= 11547 11548
all 4459
spec 74 112 1365
spec 11550 5 11551
spec 11549 1302 11552
subst 11495 11502 11496 11546 11553
subst 11495 11496 11470 11500 11554
refl 11492
law 11556
subst 11494 11486 11470 11555 11557
+ 1 11489
= 11490 11559
= 11488 1
* 51 1302
+ 218 11562
+ 3348 10071
= 11564 1
+ 5 11562
+ 17 10071
= 11567 25
spec 56 1302 1365
refl 11566
law 11570
subst 11568 11562 1302 11569 11571
+ 1 10071
= 11564 11573
refl 11563
law 11575
subst 11574 218 5 10085 11576
subst 11565 11566 11475 11572 11577
spec 10092 1302 10098
subst 11561 11563 11475 11578 11579
refl 11487
law 11581
subst 11560 11485 11475 11580 11582
subst 11491 11492 11479 11558 11583
spec 10187 11475 10188
subst 11478 11487 11479 11584 11585
subst 11478 11479 11472 11484 11586
* 9438 2432
* 8816 11464
= 11589 10185
= 11464 1
* 11211 5
* 9438 17
= 11593 1
+ 218 69
+ 3348 406
= 11596 1
+ 5 69
+ 17 406
= 11599 25
refl 11598
law 11601
subst 11600 69 1302 10889 11602
= 11596 11012
refl 11595
law 11605
subst 11604 218 5 10085 11606
subst 11597 11598 11475 11603 11607
= 10166 10169
spec 1516 17 1517
spec 11609 5 11610
subst 11594 11595 11475 11608 11611
= 11464 4864
= 356 1
spec 4483 51 4484
= 1 9645
= 9645 1
= 9650 193
add0 17
law 11619
refl 11232
law 11621
subst 11618 11231 17 11620 11622
addS 17 0
law 11624
subst 11617 11232 168 11623 11625
refl 11228
law 11627
subst 11616 11228 168 11626 11628
subst 11614 11228 11211 11615 11629
refl 2432
law 11631
subst 11613 168 11211 11630 11632
subst 11591 11592 11475 11612 11633
refl 11588
law 11635
subst 11590 2432 11475 11634 11636
* 1 11464
= 11465 11638
subst 11639 356 9438 9663 11468
subst 11474 11588 11476 11637 11640
subst 11474 11476 11472 11587 11641
subst 11473 11463 11472 11642 11468
+ 5 1282
* 11211 11644
+ 17 1703
* 9438 11646
= 11647 1
+ 1302 10987
+ 11644 11649
+ 1688 11086
+ 11646 11651
= 11652 1
+ 1282 11649
+ 5 11654
+ 1703 11651
+ 17 11656
= 11657 25
= 11656 1
+ 1302 11496
+ 1703 11086
+ 1688 11661
= 11662 1689
refl 11660
law 11664
subst 11663 11496 11470 11500 11665
+ 1703 1689
+ 1688 1704
= 11667 11668
+ 854 8
+ 5 1718
= 11670 11671
all 11672
spec 34 1282 1365
spec 11673 1302 11674
spec 11669 10987 11675
subst 11659 11660 11471 11666 11676
refl 11655
law 11678
subst 11658 11654 11471 11677 11679
+ 11646 1
+ 17 1704
= 11681 11682
spec 8574 1282 8575
spec 11683 11649 11684
subst 11653 11655 11472 11680 11685
* 51 11644
* 17 11644
+ 11687 11688
* 51 11646
* 112 11646
+ 11690 11691
= 11692 1
+ 11644 11688
+ 11646 11691
= 11695 11681
= 11691 1
+ 69 11122
* 112 1703
+ 406 11699
= 11700 1
+ 1302 11122
+ 1688 11699
= 11703 1689
= 11699 1
* 1302 112
spec 10754 112 10755
* 406 127
= 11708 2858
refl 11132
law 11710
subst 11709 69 1302 10889 11711
= 1 11708
spec 11030 112 11031
subst 11713 11132 11122 11714 11711
subst 11705 11132 11706 11712 11715
subst 11705 11706 10987 11707 11716
refl 11702
law 11718
subst 11704 11122 10987 11717 11719
+ 1 11699
= 11700 11721
refl 11698
law 11723
subst 11722 69 1302 10889 11724
subst 11701 11702 11649 11720 11725
* 112 25
+ 406 311
= 11727 11728
spec 9496 5 9497
spec 11729 1282 11730
subst 11697 11698 11649 11726 11731
refl 11694
law 11733
subst 11696 11688 11649 11732 11734
+ 1 11691
= 11692 11736
= 11690 1
+ 218 10791
* 51 1703
+ 3348 11740
= 11741 1
+ 5 10791
+ 17 11740
= 11744 25
spec 56 1282 1365
refl 11743
law 11747
subst 11745 10791 1282 11746 11748
+ 1 11740
= 11741 11750
refl 11739
law 11752
subst 11751 218 5 10085 11753
subst 11742 11743 11644 11749 11754
spec 10092 1282 10098
subst 11738 11739 11644 11755 11756
refl 11689
law 11758
subst 11737 11687 11644 11757 11759
subst 11693 11694 11650 11735 11760
spec 11609 11644 11610
subst 11648 11689 11650 11761 11762
subst 11648 11650 11472 11686 11763
* 11211 2446
* 9438 11309
= 11766 10166
= 11309 1
* 9438 5
* 8816 17
= 11770 1
+ 218 148
+ 3348 146
= 11773 1
+ 5 148
+ 17 146
= 11776 25
refl 11775
law 11778
subst 11777 148 1282 10025 11779
+ 1 146
= 11773 11781
refl 11772
law 11783
subst 11782 218 5 10085 11784
subst 11774 11775 11644 11780 11785
spec 10187 5 10188
subst 11771 11772 11644 11786 11787
= 11309 4864
refl 2446
law 11790
subst 11789 356 9438 9663 11791
subst 11768 11769 11644 11788 11792
refl 11765
law 11794
subst 11767 2446 11644 11793 11795
* 1 11309
= 11460 11797
refl 11454
law 11799
subst 11798 168 11211 11630 11800
subst 11462 11765 11645 11796 11801
subst 11462 11645 11472 11764 11802
subst 11462 11472 11463 11643 11803
subst 11462 11463 5294 11469 11804
subst 11461 11454 5294 11805 11800
* 6883 1
= 11807 11335
= 1 11457
= 11457 1
* 569 356
* 11811 5294
* 576 618
* 11813 6883
* 1 6883
= 11814 11815
* 576 1
= 11817 3126
spec 66 569 1365
spec 11818 356 11819
refl 11812
law 11821
subst 11816 11811 5294 11820 11822
= 1 11814
* 11813 1
* 576 628
= 11825 11826
* 2211 1
* 747 59
= 11828 11829
all 11830
spec 86 569 1365
spec 11831 356 11832
spec 11827 5294 11833
subst 11824 11812 11455 11834 11822
subst 11810 11812 11276 11823 11835
refl 11455
law 11837
subst 11809 11455 11276 11836 11838
refl 11277
law 11840
subst 11808 11276 11455 11839 11841
subst 11459 5294 11454 11806 11842
* 11309 1
* 5863 11844
* 11460 11817
= 11845 11846
* 5909 59
* 747 1
* 625 11849
= 11848 11850
all 11851
* 3262 59
* 1089 70
= 11853 11854
all 11855
all 11856
spec 412 168 1365
spec 11857 569 11858
spec 11852 2446 11859
spec 11847 11318 11860
subst 11453 11456 11277 11843 11861
refl 11339
law 11863
subst 11452 11339 11277 11862 11864
refl 11333
law 11866
subst 11451 11277 11339 11865 11867
subst 11338 11341 11324 11449 11868
+ 11330 1
= 11331 11870
refl 11329
law 11872
subst 11871 11275 11278 1365 11873
subst 11332 11333 11324 11869 11874
+ 11311 1
* 6884 11876
+ 11330 11427
= 11877 11878
* 11299 8
+ 11300 11433
= 11880 11881
all 11882
spec 74 5295 1365
spec 11883 11319 11884
spec 11879 1 11885
subst 11327 11329 11324 11875 11886
mp 11325 11326 11887
intro 11888
mp 11317 11321 11889
intro 11890
mp 11308 1365 11891
intro 11892
gen 11893
mp 11281 11297 11894
intro 11895
dne 11896
mp 11274 1365 11897
intro 11898
gen 11899
mp 11190 11265 11900
intro 11901
dne 11902
mp 11187 1365 11903
intro 11904
gen 11905
mp 435 1365 11906
intro 11907
dne 11908
intro 11909
intro 11910
intro 11911
intro 11912
gen 11913
gen 11914
gen 11915
gen 11916
mp 458 11177 11917
intro 11918
* 1233 69
= 11920 1
* 112 83
* 112 69
* 127 11923
= 11924 1
* 112 9598
* 146 148
= 1 11927
spec 11531 70 11532
refl 408
law 11930
subst 11928 408 11926 11929 11931
= 11924 1208
= 11923 1
* 17 148
= 1 11935
= 11935 1
= 11935 70
refl 9598
law 11939
subst 11938 70 4864 10740 11940
subst 11937 11120 10983 11141 11941
subst 11936 9598 10983 11942 11940
* 17 64
= 11501 1
* 1 69
= 11510 59
refl 11946
law 11948
subst 11947 69 1302 10889 11949
* 4864 5
spec 10732 5 10733
* 70 5
= 11522 4864
refl 11953
law 11955
subst 11954 70 4864 10740 11956
= 1 11522
spec 10715 5 10745
subst 11958 11953 11944 11959 11956
subst 11945 11953 11951 11957 11960
subst 11945 11951 11946 11952 11961
subst 11945 11946 10983 11950 11962
= 11923 311
refl 83
law 11965
subst 11964 59 64 10708 11966
subst 11934 11944 10983 11963 11967
subst 11934 10983 9598 11943 11968
refl 11922
law 11970
subst 11933 83 9598 11969 11971
subst 11925 11926 408 11932 11972
spec 9999 59 10002
subst 11921 11922 408 11973 11974
gen 11975
gen 11976
gen 11977
gen 11978
mp 413 11919 11979
intro 11980
spec 395 1 1365
mp 302 11982 1365
* 17 10617
s 11984
= 2435 11985
imp 11986 89
all 11987
imp 11988 89
s 59
* 6 11990
= 11991 399
spec 11987 11990 1365
s 64
* 193 11994
* 1 1
* 1 11996
s 11997
= 11995 11998
subst 1848 5 193 1365 2023
* 6 5
s 12001
* 5542 12002
= 12003 1
+ 11996 11997
+ 11996 12005
+ 11996 12006
+ 1 12007
+ 1 12008
+ 1 12009
+ 51 12010
+ 51 12011
* 193 193
* 193 12013
s 12014
* 6 6
* 6 12016
s 12017
= 1 12018
= 12018 1
+ 12011 51
+ 397 398
+ 397 12022
+ 397 12023
+ 5 12024
+ 5 12025
+ 5 12026
+ 51 12027
+ 12028 51
= 12029 1
+ 12010 51
+ 51 12031
+ 12027 51
+ 51 12033
= 12034 289
= 12033 1
+ 51 12009
+ 1 12037
spec 1464 12009 1466
+ 12009 51
+ 1 12040
+ 12026 51
+ 5 12042
= 12043 8
= 12042 1
+ 51 12008
+ 1 12046
spec 1464 12008 1466
+ 12008 51
+ 1 12049
+ 12025 51
+ 5 12051
= 12052 8
= 12051 1
+ 51 12007
+ 1 12055
spec 1464 12007 1466
+ 12007 51
+ 1 12058
+ 12024 51
+ 5 12060
= 12061 8
= 12060 1
+ 51 12006
+ 11996 12064
+ 397 289
+ 397 1
+ 51 12067
= 12066 12068
+ 10617 8
+ 10617 1
+ 5 12071
= 12070 12072
all 12073
spec 34 11996 1365
spec 12074 51 12075
spec 12069 12006 12076
+ 12006 51
+ 11996 12078
+ 12023 51
+ 397 12080
= 12081 12067
= 12080 1
+ 51 12005
+ 11996 12084
spec 12069 12005 12076
+ 12005 51
+ 11996 12087
+ 12022 51
+ 397 12089
= 12090 12067
= 12089 1
+ 51 11997
+ 11996 12093
spec 12069 11997 12076
+ 11997 51
+ 11996 12096
+ 398 51
+ 397 12098
= 12099 12067
+ 398 1
+ 1 398
= 12101 12102
spec 15 11997 1365
spec 12103 51 12104
refl 12097
law 12106
subst 12100 12096 12093 12105 12107
+ 12022 1
+ 397 12101
= 12109 12110
+ 10617 5
+ 12112 1
= 12113 12070
all 12114
spec 23 11996 1365
spec 12115 11997 12116
spec 12111 51 12117
subst 12092 12097 12094 12108 12118
subst 12092 12094 12084 12095 12119
refl 12088
law 12121
subst 12091 12087 12084 12120 12122
+ 12023 1
+ 397 12109
= 12124 12125
spec 12115 12005 12116
spec 12126 51 12127
subst 12083 12088 12085 12123 12128
subst 12083 12085 12064 12086 12129
refl 12079
law 12131
subst 12082 12078 12064 12130 12132
+ 12024 1
+ 397 12124
= 12134 12135
spec 12115 12006 12116
spec 12136 51 12137
subst 12063 12079 12065 12133 12138
subst 12063 12065 12055 12077 12139
refl 12059
law 12141
subst 12062 12058 12055 12140 12142
+ 12025 1
+ 5 12134
= 12144 12145
spec 22 12007 1481
spec 12146 51 12147
subst 12054 12059 12056 12143 12148
subst 12054 12056 12046 12057 12149
refl 12050
law 12151
subst 12053 12049 12046 12150 12152
+ 12026 1
+ 5 12144
= 12154 12155
spec 22 12008 1481
spec 12156 51 12157
subst 12045 12050 12047 12153 12158
subst 12045 12047 12037 12048 12159
refl 12041
law 12161
subst 12044 12040 12037 12160 12162
+ 12027 1
+ 5 12154
= 12164 12165
spec 22 12009 1481
spec 12166 51 12167
subst 12036 12041 12038 12163 12168
subst 12036 12038 12011 12039 12169
refl 12032
law 12171
subst 12035 12031 12011 12170 12172
+ 12028 1
+ 51 12164
= 12174 12175
spec 10664 12010 10665
spec 12176 51 12177
subst 12030 12032 12012 12173 12178
s 12011
= 1 12029
+ 12011 0
s 12182
+ 12028 0
s 12184
= 12185 193
add0 12011
law 12187
refl 12183
law 12189
subst 12186 12182 12011 12188 12190
addS 12011 0
law 12192
subst 12030 12183 12180 12191 12193
refl 12021
law 12195
subst 12181 12021 12180 12194 12196
= 12018 193
= 12017 1
+ 1 11996
+ 1 12200
+ 51 12201
* 289 12202
+ 5 397
+ 5 12204
+ 51 12205
* 1512 12206
= 12207 1
+ 1 12006
+ 12202 12209
+ 5 12023
+ 12206 12211
= 12212 1
+ 12201 12209
+ 51 12214
+ 12205 12211
+ 51 12216
= 12217 289
= 12216 1
+ 12200 12209
+ 1 12220
+ 12204 12211
+ 5 12222
= 12223 8
= 12222 1
+ 11996 12209
+ 1 12226
+ 397 12211
+ 5 12228
= 12229 8
+ 397 8
+ 5 12067
= 12231 12232
spec 12074 1 12075
spec 12233 12006 12234
refl 12227
law 12236
subst 12230 12226 12008 12235 12237
+ 12204 1
= 12239 12232
spec 22 11996 1481
spec 12240 12209 12241
subst 12225 12227 12009 12238 12242
refl 12221
law 12244
subst 12224 12220 12009 12243 12245
+ 12205 1
+ 5 12239
= 12247 12248
spec 22 12200 1481
spec 12249 12209 12250
subst 12219 12221 12010 12246 12251
refl 12215
law 12253
subst 12218 12214 12010 12252 12254
+ 12206 1
+ 51 12247
= 12256 12257
spec 10664 12201 10665
spec 12258 12209 12259
subst 12213 12215 12011 12255 12260
* 51 12202
* 1 12202
+ 12262 12263
* 51 12206
* 5 12206
+ 12265 12266
= 12267 1
+ 12202 12263
+ 12206 12266
= 12270 12256
= 12266 1
* 1 12201
+ 52 12273
* 5 12205
+ 8667 12275
= 12276 1
+ 1 12273
+ 5 12275
= 12279 8
= 12275 1
* 1 12200
+ 11996 12282
* 5 12204
+ 397 12284
= 12285 12067
* 5 8
+ 397 59
= 12287 12288
spec 73 1 8721
spec 12289 11996 12290
refl 12283
law 12292
subst 12286 12282 12005 12291 12293
spec 12289 12200 12290
subst 12281 12283 12006 12294 12295
refl 12278
law 12297
subst 12280 12273 12006 12296 12298
+ 1 12275
= 12276 12300
refl 12274
law 12302
subst 12301 52 1 8729 12303
subst 12277 12278 12209 12299 12304
spec 8736 12201 8737
subst 12272 12274 12209 12305 12306
refl 12269
law 12308
subst 12271 12263 12209 12307 12309
+ 1 12266
= 12267 12311
= 12265 1
* 51 12201
+ 10788 12314
* 51 12205
+ 10788 12316
= 12317 1
+ 51 12314
+ 51 12316
= 12320 289
= 12316 1
* 51 12200
+ 55 12323
* 51 12204
+ 218 12325
= 12326 1
+ 1 12323
+ 5 12325
= 12329 8
= 12325 1
* 51 11996
+ 55 12332
* 51 397
+ 218 12334
= 12335 1
+ 1 12332
+ 5 12334
= 12338 8
spec 56 11996 1365
refl 12337
law 12341
subst 12339 12332 11996 12340 12342
+ 1 12334
= 12335 12344
refl 12333
law 12346
subst 12345 55 1 1501 12347
subst 12336 12337 12200 12343 12348
spec 10096 1 10097
spec 10095 11996 12350
subst 12331 12333 12200 12349 12351
refl 12328
law 12353
subst 12330 12323 12200 12352 12354
+ 1 12325
= 12326 12356
refl 12324
law 12358
subst 12357 55 1 1501 12359
subst 12327 12328 12201 12355 12360
spec 10095 12200 12350
subst 12322 12324 12201 12361 12362
refl 12319
law 12364
subst 12321 12314 12201 12363 12365
+ 1 12316
= 12317 12367
refl 12315
law 12369
subst 12368 10788 51 10803 12370
subst 12318 12319 12202 12366 12371
spec 10810 12201 10811
subst 12313 12315 12202 12372 12373
refl 12264
law 12375
subst 12312 12262 12202 12374 12376
subst 12268 12269 12210 12310 12377
spec 1516 1 1517
spec 1515 12202 12379
subst 12208 12264 12210 12378 12380
subst 12208 12210 12011 12261 12381
* 289 12013
* 1512 12016
= 12384 1513
= 12016 1
* 289 289
* 1512 1512
= 12388 1
+ 289 12200
spec 10663 12200 11252
* 1 289
+ 10808 12392
* 51 1512
* 5 1512
+ 12394 12395
= 12396 1
+ 289 12392
+ 1512 12395
= 12399 10662
= 12395 1
+ 52 11996
+ 8667 397
+ 1 397
= 12403 12404
refl 12402
law 12406
subst 12405 52 1 8729 12407
spec 8736 1 8737
subst 12401 12402 12200 12408 12409
refl 12398
law 12411
subst 12400 12392 12200 12410 12412
+ 1 12395
= 12396 12414
= 12394 1
+ 10788 218
= 12417 1
+ 51 55
+ 51 218
= 12420 289
refl 12419
law 12422
subst 12421 55 1 1501 12423
= 12417 1505
refl 10809
law 12426
subst 12425 10788 51 10803 12427
subst 12418 12419 289 12424 12428
spec 10810 1 10811
subst 12416 10809 289 12429 12430
refl 12393
law 12432
subst 12415 10808 289 12431 12433
subst 12397 12398 12390 12413 12434
spec 1515 289 12379
subst 12389 12393 12390 12435 12436
subst 12389 12390 12202 12391 12437
* 289 193
* 1512 6
= 12440 1513
refl 12439
law 12442
subst 12441 193 289 4221 12443
* 1 6
= 12016 12445
refl 12013
law 12447
subst 12446 193 289 4221 12448
subst 12386 12439 12387 12444 12449
subst 12386 12387 12202 12438 12450
refl 12383
law 12452
subst 12385 12013 12202 12451 12453
* 1 12016
= 12017 12455
refl 12014
law 12457
subst 12456 193 289 4221 12458
subst 12199 12383 12203 12454 12459
subst 12199 12203 12011 12382 12460
refl 12015
law 12462
subst 12198 12014 12011 12461 12463
subst 12020 12180 12021 12197 12464
subst 12020 12021 12012 12179 12465
subst 12019 12015 12012 12466 12463
+ 51 289
+ 51 12200
* 12468 12469
+ 51 1512
+ 51 12204
* 12471 12472
= 12473 1
+ 1 12209
+ 51 12475
+ 12469 12476
+ 5 12211
+ 51 12478
+ 12472 12479
= 12480 1
+ 12200 12476
+ 51 12482
+ 12204 12479
+ 51 12484
= 12485 289
= 12484 1
+ 11996 12476
+ 1 12488
+ 397 12479
+ 5 12490
= 12491 8
= 12490 1
+ 11996 12475
+ 51 12494
+ 397 12478
+ 51 12496
= 12497 289
= 12496 1
spec 12233 12209 12234
subst 12499 12227 12009 12238 12500
refl 12495
law 12502
subst 12498 12494 12009 12501 12503
spec 12069 12475 12076
subst 12493 12495 12037 12504 12505
refl 12489
law 12507
subst 12492 12488 12037 12506 12508
spec 12240 12476 12241
subst 12487 12489 12038 12509 12510
subst 12487 12038 12011 12039 12511
refl 12483
law 12513
subst 12486 12482 12011 12512 12514
+ 12472 1
+ 51 12239
= 12516 12517
spec 10664 12200 10665
spec 12518 12476 12519
subst 12481 12483 12012 12515 12520
* 51 12469
* 289 12469
+ 12522 12523
* 51 12472
* 1512 12472
+ 12525 12526
= 12527 1
+ 12469 12523
+ 12472 12526
= 12530 12516
= 12526 1
+ 1 12005
+ 12469 12533
+ 5 12022
+ 12472 12535
= 12536 1
+ 12200 12533
+ 51 12538
+ 12204 12535
+ 51 12540
= 12541 289
= 12540 1
+ 11996 12533
+ 1 12544
+ 397 12535
+ 5 12546
= 12547 8
spec 12233 12005 12234
refl 12545
law 12550
subst 12548 12544 12209 12549 12551
spec 12240 12533 12241
subst 12543 12545 12475 12552 12553
refl 12539
law 12555
subst 12542 12538 12475 12554 12556
spec 12518 12533 12519
subst 12537 12539 12476 12557 12558
* 1 12469
+ 12522 12560
* 5 12472
+ 12525 12562
= 12563 1
+ 12469 12560
+ 12472 12562
= 12566 12516
= 12562 1
+ 52 12282
+ 8667 12284
= 12570 1
+ 1 12282
+ 5 12284
= 12573 8
refl 12572
law 12575
subst 12574 12282 12005 12291 12576
+ 1 12284
= 12570 12578
refl 12569
law 12580
subst 12579 52 1 8729 12581
subst 12571 12572 12533 12577 12582
spec 8736 12200 8737
subst 12568 12569 12533 12583 12584
refl 12565
law 12586
subst 12567 12560 12533 12585 12587
+ 1 12562
= 12563 12589
= 12525 1
+ 10788 12323
+ 10788 12325
= 12593 1
+ 51 12323
+ 51 12325
= 12596 289
refl 12595
law 12598
subst 12597 12323 12200 12352 12599
= 12593 12356
refl 12592
law 12602
subst 12601 10788 51 10803 12603
subst 12594 12595 12469 12600 12604
spec 10810 12200 10811
subst 12591 12592 12469 12605 12606
refl 12561
law 12608
subst 12590 12522 12469 12607 12609
subst 12564 12565 12534 12588 12610
spec 1515 12469 12379
subst 12532 12561 12534 12611 12612
subst 12532 12534 12476 12559 12613
refl 12529
law 12615
subst 12531 12523 12476 12614 12616
+ 1 12526
= 12527 12618
refl 12524
law 12620
subst 12619 12522 12469 12607 12621
subst 12528 12529 12477 12617 12622
* 12471 1
+ 55 1513
= 12624 12625
spec 1516 289 1517
spec 12626 12469 12627
subst 12474 12524 12477 12623 12628
subst 12474 12477 12012 12521 12629
* 193 1
s 12631
* 12468 12632
* 12471 12002
= 12634 12624
= 12002 1
+ 12200 51
+ 12204 51
= 12638 1
+ 51 11996
+ 1 12640
spec 1464 11996 1466
+ 11996 51
+ 1 12643
+ 397 51
+ 5 12645
= 12646 8
= 12067 12404
spec 15 11996 1365
spec 12648 51 12649
refl 12644
law 12651
subst 12647 12643 12640 12650 12652
spec 12240 51 12241
subst 12639 12644 12641 12653 12654
subst 12639 12641 12469 12642 12655
s 12200
= 1 12638
+ 12200 0
s 12659
+ 12204 0
s 12661
= 12662 193
add0 12200
law 12664
refl 12660
law 12666
subst 12663 12659 12200 12665 12667
addS 12200 0
law 12669
subst 12639 12660 12657 12668 12670
refl 12637
law 12672
subst 12658 12637 12657 12671 12673
= 12002 193
= 12001 1
* 289 1
* 1512 5
= 12678 1
+ 55 11996
+ 218 397
= 12681 12404
refl 12680
law 12683
subst 12682 55 1 1501 12684
spec 1515 1 12379
subst 12679 12680 12200 12685 12686
= 12001 64
refl 12631
law 12689
subst 12688 193 289 4221 12690
subst 12676 12677 12200 12687 12691
refl 12632
law 12693
subst 12675 12631 12200 12692 12694
subst 12636 12657 12637 12674 12695
subst 12636 12637 12469 12656 12696
refl 12633
law 12698
subst 12635 12632 12469 12697 12699
* 1 12002
= 12003 12701
s 193
= 5542 1
+ 289 51
+ 1512 51
= 12706 1
+ 51 1468
+ 51 1470
= 12709 289
refl 12708
law 12711
subst 12710 1468 289 1474 12712
spec 10663 51 11252
subst 12707 12708 12468 12713 12714
s 289
= 1 12706
+ 289 0
s 12718
+ 1512 0
s 12720
= 12721 193
add0 289
law 12723
refl 12719
law 12725
subst 12722 12718 289 12724 12726
addS 289 0
law 12728
subst 12707 12719 12716 12727 12729
refl 12705
law 12731
subst 12717 12705 12716 12730 12732
= 5542 193
refl 12703
law 12735
subst 12734 193 289 4221 12736
subst 12704 12716 12705 12733 12737
subst 12704 12705 12468 12715 12738
* 12703 12632
refl 12740
law 12741
subst 12702 12703 12468 12739 12742
subst 12004 12633 12470 12700 12743
subst 12004 12470 12012 12630 12744
subst 12004 12012 12015 12467 12745
subst 11999 193 5 12000 12746
mp 11992 11993 12747
intro 12748
mp 11989 1365 12749
intro 12750
gen 12751
mp 196 11983 12752
intro 12753
dne 12754
intro 12755
gen 12756
mp 405 11981 12757
intro 12758
spec 198 1 1365
spec 4805 1 4806
mp 302 12761 1365
subst 2300 1 0 1365 2309
mp 2066 12762 12763
intro 12764
mp 192 12760 12765
intro 12766
gen 12767
mp 396 12759 12768
intro 12769
imp 383 89
all 12771
= 7277 17
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
imp 673 12777
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
* 193 5
spec 373 12783 1365
spec 12782 17 12784
imp 681 89
all 12786
imp 12787 89
spec 12786 1 1365
imp 7284 681
* 438 1
+ 12791 5
= 12792 569
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
imp 5014 12797
imp 12798 89
imp 12799 5023
all 12800
= 376 576
imp 12802 89
all 12803
imp 12804 89
imp 12805 89
imp 242 12806
imp 12807 89
= 576 244
imp 12809 89
all 12810
imp 12811 89
imp 12812 89
imp 242 12813
imp 12814 89
imp 12808 12815
all 12816
all 12817
spec 387 112 1365
spec 12818 17 12819
spec 12801 5 12820
spec 12790 1 12821
mp 383 12822 1365
mp 251 12789 12823
intro 12824
mp 12788 1365 12825
intro 12826
gen 12827
mp 12772 12785 12828
intro 12829
dne 12830
gen 12831
gen 12832
gen 12833
mp 394 12770 12834
intro 12835
mp 382 1365 7423
intro 12837
dne 12838
mp 242 1365 12839
mp 380 1365 1365
intro 12841
intro 12842
mp 382 1365 12843
intro 12844
dne 12845
spec 521 1 1365
= 1 7436
subst 12848 376 127 1365 7444
subst 2411 376 244 7445 12849
mp 245 12847 12850
intro 12851
mp 523 1365 12852
intro 12853
gen 12854
mp 379 12846 12855
intro 12856
dne 12857
mp 248 12840 12858
intro 12859
intro 12860
gen 12861
gen 12862
gen 12863
gen 12864
mp 388 12836 12865
intro 12866
= 362 168
imp 12868 89
all 12869
imp 12870 89
imp 12871 89
imp 360 12872
imp 12873 89
imp 12874 89
all 12875
imp 12876 89
imp 372 12877
all 12878
= 7 168
imp 12880 89
all 12881
imp 12882 89
+ 2435 5
= 12884 0
imp 12885 89
all 12886
imp 12887 89
imp 12888 89
imp 12883 12889
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
ind 372
+ 58 0
= 12896 0
imp 12897 89
all 12898
imp 12899 89
imp 12900 89
imp 293 12901
imp 12902 89
spec 12892 0 1365
mp 293 1365 11192
* 193 0
+ 12906 0
= 12907 0
spec 12898 0 1365
* 6 0
+ 12910 0
= 12911 1
mul0 193
law 12913
add0 12906
law 12915
subst 12912 12906 0 12914 12916
mp 12908 12909 12917
intro 12918
mp 12900 12905 12919
intro 12920
mp 12903 12904 12921
intro 12922
mp 12894 12895 12923
+ 628 5
= 12925 356
imp 12926 89
all 12927
imp 12928 89
imp 12929 89
imp 10289 12930
imp 12931 89
imp 12932 89
all 12933
imp 12934 89
mp 366 1365 1365
intro 12936
intro 12937
mp 368 1365 12938
intro 12939
dne 12940
+ 7475 5
= 12942 618
imp 12943 89
all 12944
imp 12945 89
imp 12946 89
imp 10380 12947
imp 12948 89
imp 12949 89
all 12950
imp 12951 89
= 6 356
imp 12953 89
= 5237 618
imp 12955 89
all 12956
imp 12957 89
+ 628 168
= 12959 356
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
imp 12958 12964
imp 12965 89
spec 12950 6 1365
imp 11226 89
= 5242 5
imp 12969 89
all 12970
imp 12971 89
imp 12968 12972
imp 2576 12973
spec 210 6 1365
spec 12974 356 12975
mp 6602 12976 1365
mp 12954 12977 1365
mp 12958 1365 12978
+ 361 6
= 12980 168
spec 12961 1 1365
+ 625 168
= 12983 1
s 362
s 7466
= 12986 193
refl 12985
law 12988
subst 12987 362 17 1365 12989
addS 361 5
law 12991
subst 12984 12985 168 12990 12992
mp 12981 12982 12993
intro 12994
mp 12963 12979 12995
intro 12996
mp 12966 12967 12997
intro 12998
mp 12952 1365 12999
intro 13000
+ 628 0
= 13002 356
imp 13003 89
all 13004
imp 13005 89
imp 13006 89
imp 2347 13007
imp 13008 89
spec 12950 0 1365
spec 293 112 1365
mp 2347 1365 13011
* 356 193
+ 13013 0
= 13014 168
spec 13004 193 1365
+ 7890 0
= 13017 1
+ 361 356
= 7735 1
+ 64 1
+ 64 168
= 13021 13022
= 1 618
= 1 168
refl 6
law 13026
subst 13025 6 356 1365 13027
refl 356
law 13029
subst 13024 356 6 13028 13030
+ 58 6
refl 13032
law 13033
subst 13023 6 356 13031 13034
subst 13020 12980 168 12993 13035
mulS 356 1
law 13037
add0 13013
law 13039
subst 13018 13013 13019 13038 13040
subst 13018 13019 168 13036 13041
mp 13015 13016 13042
intro 13043
mp 13006 13012 13044
intro 13045
mp 13009 13010 13046
intro 13047
mp 12952 1365 13048
intro 13049
mp 12954 13001 13050
intro 13051
dne 13052
mp 12952 1365 13053
intro 13054
gen 13055
mp 365 12941 13056
intro 13057
dne 13058
intro 13059
mp 368 1365 7625
intro 13061
dne 13062
mp 360 13060 13063
mp 12935 1365 13064
intro 13065
gen 13066
mp 371 1365 13067
intro 13068
dne 13069
intro 13070
gen 13071
mp 12879 12924 13072
gen 13073
mp 374 12867 13074
intro 13075
= 8 356
imp 13077 89
all 13078
imp 13079 89
imp 13080 341
imp 302 13081
all 13082
imp 13083 345
imp 13084 89
imp 13085 89
imp 302 13086
imp 13087 89
imp 13088 89
all 13089
imp 13090 89
imp 353 13091
all 13092
= 8 0
imp 13094 89
all 13095
imp 13096 89
imp 13097 341
imp 302 13098
all 13099
imp 13100 200
imp 13101 89
imp 13102 89
imp 302 13103
imp 13104 89
imp 13105 89
all 13106
imp 13107 89
ind 353
= 59 168
imp 13110 89
all 13111
imp 13112 89
imp 13097 13113
imp 302 13114
all 13115
imp 102 89
imp 13116 13117
imp 13118 89
imp 13119 89
imp 293 13120
imp 13121 89
spec 13106 193 1365
= 289 0
imp 13124 89
all 13125
imp 13126 89
spec 181 0 1365
spec 2356 1 2357
spec 2355 0 13129
mp 302 13130 1365
mp 13097 13131 1365
mp 13127 13128 13132
intro 13133
dne 13134
intro 13135
intro 13136
gen 13137
mp 13116 1365 13138
mp 102 13139 7259
intro 13140
mp 13119 12905 13141
intro 13142
mp 13122 13123 13143
intro 13144
mp 13108 13109 13145
= 8 618
imp 13147 89
all 13148
imp 13149 89
imp 13150 341
imp 302 13151
all 13152
imp 692 89
imp 13153 13154
imp 13155 89
imp 13156 89
imp 302 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
* 5 168
= 289 13163
imp 13164 89
all 13165
imp 13166 89
* 17 356
= 59 13168
imp 13169 89
all 13170
imp 13171 89
imp 13080 13172
imp 302 13173
all 13174
= 113 13163
imp 13176 89
all 13177
imp 13178 89
imp 13179 89
imp 13175 13180
imp 13181 89
imp 13182 89
imp 13167 13183
imp 13184 89
spec 13160 12445 1365
spec 309 1 1365
spec 308 6 13187
mp 302 13188 1365
spec 293 5 1365
mp 4811 13189 13190
mp 13167 1365 13191
imp 13025 89
= 70 112
imp 13194 89
all 13195
imp 13196 89
= 70 148
imp 13198 89
all 13199
imp 13200 89
imp 13197 13201
spec 322 1 1365
spec 321 5 13203
spec 13202 168 13204
imp 421 473
imp 302 13206
spec 13207 1 1365
mp 302 13208 1365
spec 324 17 10499
spec 209 168 7987
mp 13080 13211 1365
mp 13193 13212 1365
mp 360 13210 13213
mp 337 13209 13214
mp 341 13205 13215
mp 13172 1365 13216
intro 13217
= 64 13163
spec 13170 5 1365
= 4864 13168
subst 2300 1 168 1365 2309
* 1 356
= 361 13223
spec 66 168 1365
spec 13224 5 13225
subst 13221 168 1 13222 13226
mp 13219 13220 13227
intro 13228
mp 13172 1365 13229
intro 13230
mp 13193 13218 13231
intro 13232
dne 13233
intro 13234
intro 13235
gen 13236
mp 13175 1365 13237
= 8 13163
imp 13239 89
all 13240
imp 13241 89
spec 6391 1 6392
spec 8143 12445 13243
mp 121 13244 1365
spec 332 1 1365
spec 331 6 13246
mp 4811 13247 13190
mp 13242 13245 13248
mp 13179 13238 13249
intro 13250
mp 13182 13192 13251
intro 13252
mp 13185 13186 13253
intro 13254
intro 13255
mp 121 1365 1365
intro 13257
intro 13258
mp 346 1365 13259
intro 13260
dne 13261
mp 121 13256 13262
intro 13263
mp 344 1365 1365
intro 13265
intro 13266
mp 346 1365 13267
intro 13268
dne 13269
mp 344 13264 13270
intro 13271
mp 347 1365 1365
intro 13273
intro 13274
mp 349 1365 13275
intro 13276
dne 13277
mp 347 13272 13278
intro 13279
mp 349 1365 6559
intro 13281
dne 13282
mp 302 13280 13283
intro 13284
mp 350 13285 1365
mp 13162 1365 13286
intro 13287
gen 13288
mp 352 1365 13289
intro 13290
dne 13291
intro 13292
gen 13293
mp 13093 13146 13294
gen 13295
mp 355 13076 13296
intro 13297
+ 8670 1
= 13299 69
imp 13300 89
all 13301
imp 13302 89
= 25 8670
imp 13304 89
all 13305
imp 13306 89
= 113 9483
imp 13308 89
all 13309
imp 13310 89
+ 9483 1
= 13312 5
imp 13313 89
all 13314
imp 13315 89
imp 13316 121
imp 13311 13317
spec 8144 8667 8145
spec 13318 59 13319
= 5 8667
spec 7994 8667 7995
= 1 8670
refl 8667
law 13324
subst 13323 8667 5 8693 13325
mp 13321 13322 13326
mp 13307 13320 13327
= 13312 148
imp 13329 89
all 13330
imp 13331 89
imp 302 13332
imp 10311 13333
= 147 1243
imp 13335 89
all 13336
imp 13337 89
imp 108 13338
imp 8194 13339
all 13340
* 252 17
+ 13342 1
= 13343 148
imp 13344 89
all 13345
imp 13346 89
imp 108 13347
imp 2401 13348
all 13349
all 13350
spec 157 5 1365
spec 13351 5 13352
spec 13341 51 13353
spec 13334 1 13354
mp 6594 13355 6596
mp 302 13356 1365
mp 13303 13328 13357
intro 13358
gen 13359
gen 13360
mp 333 13298 13361
intro 13362
+ 11228 1
= 13364 1470
imp 13365 89
all 13366
imp 13367 89
= 4493 18
imp 13369 89
all 13370
imp 13371 89
imp 13372 8141
all 13373
spec 166 5 1365
spec 13374 1 13375
spec 164 51 13376
= 169 1470
imp 13378 89
all 13379
imp 13380 89
= 13364 168
imp 13382 89
all 13383
imp 13384 89
+ 9645 1
= 13386 356
imp 13387 89
all 13388
imp 13389 89
= 13386 5
imp 13391 89
all 13392
imp 13393 89
imp 2576 13394
imp 13390 13395
+ 8840 1
= 13397 17
imp 13398 89
all 13399
imp 13400 89
= 13397 5
imp 13402 89
all 13403
imp 13404 89
imp 108 13405
imp 13401 13406
all 13407
spec 125 1470 1365
spec 13408 6 13409
spec 13396 1468 13410
= 1470 6
imp 11230 13394
spec 110 1470 1365
spec 13413 6 13414
subst 13025 6 1512 11245 13027
subst 11230 1512 6 13416 11227
mp 13412 13415 13417
mp 13385 13411 13418
= 7 1470
imp 13420 89
all 13421
imp 13422 89
imp 186 2576
imp 2419 13424
spec 3462 193 3463
spec 13425 1468 13426
mp 173 13427 1365
= 193 1468
imp 4203 186
spec 110 193 1365
spec 13430 1468 13431
subst 4204 1468 289 1474 4219
subst 4203 289 1468 13433 4221
mp 13429 13432 13434
mp 13423 13428 13435
mp 13381 13419 13436
mp 13368 13377 13437
intro 13438
gen 13439
gen 13440
mp 326 13363 13441
intro 13442
= 1208 406
imp 13444 89
all 13445
imp 13446 89
* 112 64
= 13448 69
spec 13445 64 1365
* 127 1302
= 13451 1
* 311 5
* 1243 17
= 13454 4864
refl 13453
law 13456
subst 13455 311 17 1365 13457
= 1 13454
spec 10000 1 10001
spec 9528 5 13460
subst 13459 13453 13448 13461 13457
subst 13452 13453 69 13458 13462
mp 13449 13450 13463
intro 13464
mp 13447 1365 13465
intro 13466
gen 13467
mp 314 1365 13468
intro 13469
dne 13470
intro 13471
gen 13472
gen 13473
gen 13474
mp 323 13443 13475
intro 13476
+ 10788 1
= 13478 69
imp 13479 89
all 13480
imp 13481 89
= 289 10788
imp 13483 89
all 13484
imp 13485 89
= 13478 5
imp 13487 89
all 13488
imp 13489 89
imp 13490 302
imp 13486 13491
spec 2356 10788 2357
spec 13492 59 13493
= 51 10788
= 51 1
imp 13496 302
spec 110 51 1365
spec 13497 10788 13498
= 1 10788
refl 10788
law 13501
subst 13500 10788 51 10803 13502
mp 13495 13499 13503
mp 13486 13494 13504
= 13478 148
imp 13506 89
all 13507
imp 13508 89
imp 302 13509
imp 550 13510
= 8205 1243
imp 13512 89
all 13513
imp 13514 89
imp 108 13515
imp 417 13516
all 13517
spec 8220 5 8221
spec 13518 51 13519
spec 13511 1 13520
mp 298 13521 1365
mp 302 13522 1365
mp 13482 13505 13523
intro 13524
intro 13525
gen 13526
gen 13527
mp 310 13477 13528
intro 13529
gen 4818
mp 294 13530 13531
intro 13532
= 51 225
imp 13534 89
all 13535
imp 13536 89
imp 13537 89
imp 223 13538
imp 13539 89
= 51 244
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
imp 242 13545
imp 13546 89
s 1835
+ 13548 1
= 13549 258
imp 13550 89
all 13551
imp 13552 89
+ 263 1835
= 51 13554
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
imp 13553 13559
imp 13560 89
imp 13547 13561
imp 236 13562
all 13563
all 13564
imp 13540 89
imp 13565 13566
imp 13567 89
imp 13568 89
imp 13540 13569
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
spec 285 51 1365
s 10788
= 217 13576
imp 13577 89
all 13578
imp 13579 89
* 1 13576
+ 13581 51
= 51 13582
imp 13583 89
all 13584
imp 13585 89
imp 13586 89
imp 13580 13587
imp 13588 89
* 168 51
s 13590
= 7 13591
imp 13592 89
all 13593
imp 13594 89
* 1 13591
+ 13596 5
= 51 13597
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
imp 13595 13602
imp 13603 89
s 1282
+ 13605 1
* 256 51
s 13607
= 13606 13608
imp 13609 89
all 13610
imp 13611 89
* 1 13608
+ 13613 1282
= 51 13614
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 13612 13619
imp 13620 89
imp 13604 13621
imp 236 13622
all 13623
all 13624
imp 13589 89
imp 13625 13626
imp 13627 89
imp 13628 89
imp 13589 13629
imp 13630 89
spec 13572 51 1365
+ 216 0
= 13633 13576
spec 13578 0 1365
= 13633 1
= 1 13576
= 13576 1
= 13576 193
refl 13576
law 13640
subst 13639 10788 51 10803 13641
subst 13638 216 1491 1537 13642
subst 13637 13576 1491 13643 13641
+ 1491 0
add0 1491
law 13646
= 13633 1623
refl 13633
law 13649
subst 13648 216 1491 1537 13650
subst 13636 13645 1491 13647 13651
subst 13636 1491 13576 13644 13652
mp 13634 13635 13653
intro 13654
mp 13580 1365 13655
* 0 13576
+ 13657 51
= 51 13658
spec 13584 0 1365
= 1 13658
= 13658 1
+ 0 51
spec 3 51 1365
= 13658 1468
= 13657 1
* 0 1491
spec 49 1491 1365
= 13657 48
refl 13657
law 13670
subst 13669 13576 1491 13643 13671
subst 13666 13667 0 13668 13672
refl 13658
law 13674
subst 13665 13657 0 13673 13675
subst 13662 13663 51 13664 13676
subst 13661 13658 51 13677 13675
mp 13659 13660 13678
intro 13679
mp 13586 13656 13680
intro 13681
mp 13589 1365 13682
mp 13625 1365 6658
mp 13589 13684 13682
intro 13685
mp 13628 13683 13686
intro 13687
mp 13631 13632 13688
intro 13689
mp 13574 13575 13690
intro 13691
gen 13692
mp 288 13533 13693
intro 13694
spec 3462 1 3463
spec 10266 5 13696
spec 5523 1 5524
mp 108 13698 1365
mp 187 13699 1365
mp 186 13697 13700
mp 204 13701 1365
mp 6639 6640 13702
intro 13703
dne 13704
intro 13705
intro 13706
gen 13707
gen 13708
mp 215 13695 13709
intro 13710
mp 192 12760 1365
spec 924 1 1365
+ 618 5
= 13714 1
= 1 133
refl 135
law 13717
subst 13716 135 17 1365 13718
subst 2639 17 135 13719 2647
= 13714 128
+ 51 4482
+ 112 193
+ 127 6
= 1 13724
= 13724 1
+ 112 289
+ 127 1512
= 13728 1
+ 51 113
+ 51 4492
= 13731 289
spec 9059 1 9060
refl 13730
law 13734
subst 13732 113 4482 13733 13735
+ 127 289
+ 51 128
= 13737 13738
spec 9071 51 9072
spec 13739 1 13740
subst 13729 13730 13722 13736 13741
= 13724 128
refl 13723
law 13744
subst 13743 193 289 4221 13745
subst 13726 13727 13722 13742 13746
subst 13725 13723 13722 13747 13745
+ 9438 1
+ 8816 5
= 13750 1
+ 8816 1
= 13752 13738
spec 10664 112 10665
spec 13753 1 13754
subst 13751 13730 13722 13736 13755
= 13714 13
refl 722
law 13758
subst 13757 356 9438 9663 13759
subst 13715 13749 13722 13756 13760
subst 13715 13722 13723 13748 13761
subst 13721 193 5 12000 13762
subst 13715 135 17 13720 13763
mp 10261 13713 13764
intro 13765
mp 926 1365 13766
intro 13767
gen 13768
mp 196 13712 13769
intro 13770
dne 13771
mp 10264 1365 13772
intro 13773
= 112 113
= 1 9649
refl 11231
law 13777
subst 13776 11231 17 11620 13778
subst 13775 0 1 12763 13779
subst 2163 25 5 1365 13780
mp 37 1365 13781
intro 13782
dne 13783
mp 10264 1365 13784
intro 13785
mp 192 13774 13786
intro 13787
dne 13788
mp 10264 1365 13789
intro 13790
gen 13791
mp 107 1365 13792
intro 13793
dne 13794
intro 13795
intro 13796
gen 13797
gen 13798
mp 211 13711 13799
intro 13800
imp 186 89
= 8 168
imp 13803 89
all 13804
imp 13805 89
imp 13802 13806
all 13807
imp 206 13808
all 13809
imp 97 89
imp 13811 13097
all 13812
ind 206
mp 97 1365 4817
intro 13815
dne 13816
intro 13817
gen 13818
mp 13813 13814 13819
= 25 356
imp 13821 89
all 13822
imp 13823 89
spec 175 1 1365
spec 174 17 13825
imp 13154 421
spec 13827 1 1365
imp 692 2380
spec 175 17 1365
spec 13829 1 13830
mp 121 13831 1365
subst 2351 193 5 12000 13832
mp 10264 1365 13833
intro 13834
mp 345 13828 13835
mp 337 13826 13836
subst 13150 193 5 12000 13837
mp 13824 1365 13838
intro 13839
gen 13840
mp 196 13712 13841
intro 13842
dne 13843
mp 13806 1365 13844
intro 13845
spec 97 6 1365
subst 13080 0 1 12763 13847
mp 13806 1365 13848
intro 13849
mp 192 13846 13850
intro 13851
dne 13852
intro 13853
gen 13854
intro 13855
gen 13856
mp 13810 13820 13857
mp 207 13801 13858
intro 13859
= 193 0
imp 13861 89
= 6 193
imp 13863 89
all 13864
imp 13865 89
imp 13862 13866
imp 198 13867
all 13868
= 0 0
imp 13870 89
= 0 193
imp 13872 89
all 13873
imp 13874 89
imp 13871 13875
ind 198
mp 13870 1365 2075
intro 13878
dne 13879
intro 13880
mp 13876 13877 13881
= 193 193
spec 13864 1 1365
refl 193
law 13885
mp 13883 13884 13886
intro 13887
intro 13888
intro 13889
gen 13890
mp 13869 13882 13891
mp 199 13860 13892
intro 13893
mp 186 13697 1365
spec 110 1 1365
spec 109 5 13896
subst 1848 5 1 1365 2023
mp 2300 13897 13898
mp 204 13895 13899
mp 6639 6640 13900
intro 13901
intro 13902
gen 13903
gen 13904
mp 190 13894 13905
intro 13906
nz 1
law 13908
+ 5 193
= 13910 4207
+ 1 6
= 13912 1623
= 6 0
imp 13913 13914
+ 1 168
= 13916 13
= 168 5
imp 13917 13918
all 13919
spec 46 193 1365
spec 13920 0 13921
spec 13915 5 13922
+ 17 6
= 13924 1
= 1 11231
refl 4207
law 13927
subst 13926 4207 5 11235 13928
subst 11210 5 4207 13929 1365
+ 17 1512
= 13931 1
+ 17 289
= 13933 11220
spec 8914 51 8915
spec 13934 1 13935
subst 13932 1463 11207 11218 13936
= 13924 25
refl 13910
law 13939
subst 13938 193 289 4221 13940
subst 13925 1462 11207 13937 13941
subst 13925 11207 7 11250 13942
subst 13925 7 4207 13930 13943
mp 13911 13923 13944
mp 13861 13909 13945
mp 89 1365 13946
intro 13947
gen 13948
mp 179 1365 13949
intro 13950
dne 13951
intro 13952
gen 13953
mp 182 13907 13954
intro 13955
spec 2417 1 1365
= 4733 193
= 1 135
refl 25
law 13960
subst 13959 25 5 1365 13961
subst 1848 5 25 13962 2023
= 4733 1
+ 51 42
s 25
= 1 4734
= 4734 1
+ 42 51
+ 5 112
+ 13970 51
= 13971 1
+ 1 11211
spec 1464 17 1466
+ 1 11228
+ 5 9645
= 13976 8
refl 13975
law 13978
subst 13977 11228 11211 11615 13979
+ 13970 1
= 13981 4470
spec 22 17 1481
spec 13982 51 13983
subst 13972 13975 13973 13980 13984
subst 13972 13973 13965 13974 13985
s 42
= 1 13971
+ 42 0
s 13989
+ 13970 0
s 13991
= 13992 193
add0 42
law 13994
refl 13990
law 13996
subst 13993 13989 42 13995 13997
addS 42 0
law 13999
subst 13972 13990 13987 13998 14000
refl 13969
law 14002
subst 13988 13969 13987 14001 14003
= 4734 193
refl 13966
law 14006
subst 14005 25 42 4485 14007
subst 13968 13987 13969 14004 14008
subst 13968 13969 13965 13986 14009
subst 13967 13966 13965 14010 14007
+ 9438 5
= 14012 1
+ 51 135
= 14014 289
refl 11220
law 14016
subst 14015 25 42 4485 14017
= 13749 13730
spec 10664 17 10665
spec 14019 1 14020
subst 14013 11220 13965 14018 14021
= 4733 13
refl 169
law 14024
subst 14023 168 11211 11630 14025
subst 13964 11219 13965 14022 14026
subst 13964 13965 13966 14011 14027
subst 13958 25 5 13963 14028
mp 170 13957 14029
intro 14030
mp 2419 1365 14031
intro 14032
gen 14033
mp 107 1365 14034
intro 14035
dne 14036
intro 14037
gen 14038
gen 14039
mp 176 13956 14040
intro 14041
spec 130 1 1365
+ 113 5
= 14044 18
= 4493 113
= 4492 112
imp 14046 14047
= 6078 8
= 4101 5
imp 14049 14050
all 14051
spec 40 113 1365
spec 14052 17 14053
spec 14048 5 14054
+ 4492 17
= 14056 1
+ 1 13970
+ 133 5
= 1 14059
= 14059 1
+ 17 127
+ 14062 5
= 14063 1
+ 5 4482
spec 32 112 8930
+ 17 4492
= 14067 25
refl 4470
law 14069
subst 14068 113 4482 13733 14070
+ 14062 1
+ 17 128
= 14072 14073
spec 8574 112 8575
spec 14074 1 14075
subst 14064 4470 14065 14071 14076
subst 14064 14065 14058 14066 14077
= 14059 13
spec 9059 5 9060
refl 159
law 14081
subst 14079 135 13970 14080 14082
subst 14061 13981 14058 14078 14083
subst 14060 159 14058 14084 14082
+ 4482 5
+ 5 127
+ 14087 17
= 14088 1
+ 1 135
+ 5 133
= 14091 8
refl 14090
law 14093
subst 14092 135 13970 14080 14094
+ 14087 1
= 14096 4473
spec 22 112 1481
spec 14097 5 14098
subst 14089 14090 14058 14095 14099
= 14056 42
refl 14044
law 14102
subst 14101 113 4482 13733 14103
subst 14057 14086 14058 14100 14104
subst 14057 14058 159 14085 14105
subst 14057 159 18 1365 14106
mp 14045 14055 14107
mp 114 14043 14108
intro 14109
mp 132 1365 14110
intro 14111
gen 14112
mp 162 1365 14113
intro 14114
dne 14115
intro 14116
gen 14117
gen 14118
gen 14119
mp 167 14042 14120
intro 14121
= 2132 146
imp 14123 89
all 14124
imp 14125 89
* 569 127
+ 14127 1
= 14128 2131
imp 14129 89
all 14130
imp 14131 89
+ 1282 1208
+ 2131 14133
= 14134 146
spec 14130 14133 1365
+ 1703 64
+ 14127 14137
= 14138 1116
= 1 8462
refl 532
law 14141
subst 14140 532 127 1365 14142
subst 2542 127 532 14143 2544
* 8462 5
+ 1703 14145
+ 14127 14146
* 8462 1
= 14147 14148
= 1 4492
refl 113
law 14151
subst 14150 113 17 1365 14152
subst 2639 17 113 14153 2647
= 14147 1
+ 1282 854
+ 2605 14156
+ 64 14157
* 532 113
* 8462 4492
= 1 14160
= 14160 1
+ 5 252
* 14163 4482
+ 17 569
* 14165 14087
= 14166 1
+ 64 1282
+ 2605 854
+ 14168 14169
+ 1302 1703
+ 995 4362
+ 14171 14172
= 14173 1
+ 1282 14169
+ 64 14175
+ 1703 14172
+ 1302 14177
= 14178 1303
+ 1703 8545
+ 995 1704
= 14180 14181
spec 11673 2605 11674
spec 14182 854 14183
refl 14176
law 14185
subst 14179 14175 14157 14184 14186
+ 14171 1
+ 1302 1704
= 14188 14189
spec 9429 1282 9430
spec 14190 14169 14191
subst 14174 14176 14158 14187 14192
* 5 4482
* 252 4482
+ 14194 14195
* 17 14087
* 569 14087
+ 14197 14198
= 14199 1
+ 14168 14195
+ 14171 14198
= 14202 14188
= 14198 1
+ 2629 2131
+ 2156 14127
= 14206 1
+ 2605 2131
+ 995 14127
= 14209 8545
spec 9141 112 9142
refl 14208
law 14212
subst 14210 2131 854 14211 14213
+ 1 14127
= 14206 14215
refl 14205
law 14217
subst 14216 2629 2605 9143 14218
subst 14207 14208 14169 14214 14219
* 576 8
+ 2184 11817
= 14221 14222
all 14223
spec 74 252 1365
spec 14224 1 14225
spec 4195 112 14226
subst 14204 14205 14169 14220 14227
refl 14201
law 14229
subst 14203 14195 14169 14228 14230
+ 1 14198
= 14199 14232
= 14197 1
+ 59 1282
+ 69 1703
= 14236 11497
refl 14235
law 14238
subst 14237 59 64 10708 14239
spec 8684 1 8685
spec 72 112 14241
subst 14234 14235 14168 14240 14242
refl 14196
law 14244
subst 14233 14194 14168 14243 14245
subst 14200 14201 14170 14231 14246
* 14165 1
+ 70 2649
= 14248 14249
* 135 1
+ 311 59
= 14251 14252
all 14253
spec 80 5 1365
spec 14254 252 14255
spec 14250 4482 14256
subst 14167 14196 14170 14247 14257
subst 14167 14170 14158 14193 14258
* 14163 113
* 14165 4492
= 14261 14248
refl 14260
law 14263
subst 14262 113 4482 13733 14264
* 1 4492
= 14160 14266
spec 8778 5 8779
refl 14159
law 14269
subst 14267 532 14163 14268 14270
subst 14162 14260 14164 14265 14271
subst 14162 14164 14158 14259 14272
subst 14161 14159 14158 14273 14270
+ 2605 1282
+ 64 14275
+ 854 14276
+ 995 1703
+ 1302 14278
+ 4362 14279
= 14280 1
+ 854 14275
+ 64 14282
+ 4362 14278
+ 1302 14284
= 14285 1303
= 14284 1
+ 854 1282
+ 2605 14288
+ 4362 1703
+ 995 14290
= 14291 8545
+ 1 4362
= 4364 14293
spec 15 854 1365
spec 14294 1282 14295
refl 14289
law 14297
subst 14292 14288 14156 14296 14298
+ 4362 8545
+ 995 4364
= 14300 14301
+ 4984 8
+ 4984 1
+ 5 14304
= 14303 14305
all 14306
spec 34 854 1365
spec 14307 2605 14308
spec 14302 1282 14309
subst 14287 14289 14157 14299 14310
refl 14283
law 14312
subst 14286 14282 14157 14311 14313
+ 4362 1303
+ 1302 4364
= 14315 14316
spec 14307 64 14308
spec 14317 14275 14318
subst 14281 14283 14158 14314 14319
* 532 1
+ 1282 14321
+ 854 14322
+ 4362 14146
= 14324 4364
= 14146 1
+ 64 2605
+ 1282 14327
+ 1302 995
+ 1703 14329
= 14330 1
+ 1282 2605
+ 64 14332
+ 1703 995
+ 1302 14334
= 14335 1303
spec 11498 2605 11499
refl 14333
law 14338
subst 14336 14332 14275 14337 14339
+ 1703 1303
= 14341 14189
spec 11673 64 11674
spec 14342 2605 14343
subst 14331 14333 14276 14340 14344
= 14146 1704
= 14145 1
* 14163 1
* 14165 5
= 14349 1
+ 59 2629
+ 69 2156
= 14352 1
+ 64 2629
+ 1302 2156
= 14355 1303
refl 14354
law 14357
subst 14356 2629 2605 9143 14358
= 14352 9147
refl 14351
law 14361
subst 14360 59 64 10708 14362
subst 14353 14354 14327 14359 14363
spec 14250 1 14256
subst 14350 14351 14327 14364 14365
= 14145 64
refl 14321
law 14368
subst 14367 532 14163 14268 14369
subst 14347 14348 14327 14366 14370
refl 14322
law 14372
subst 14346 14321 14327 14371 14373
subst 14326 14328 14276 14345 14374
refl 14323
law 14376
subst 14325 14322 14276 14375 14377
+ 1 14146
= 14147 14379
+ 2131 14322
refl 14381
law 14382
subst 14380 2131 854 14211 14383
subst 14155 14323 14277 14378 14384
subst 14155 14277 14158 14320 14385
subst 14155 14158 14159 14274 14386
subst 14149 113 17 14154 14387
subst 14139 532 127 14144 14388
mp 14135 14136 14389
intro 14390
mp 14132 1365 14391
intro 14392
gen 14393
mp 116 1365 14394
intro 14395
dne 14396
mp 14126 1365 14397
intro 14398
gen 14399
mp 131 1365 14400
intro 14401
dne 14402
intro 14403
intro 14404
gen 14405
gen 14406
gen 14407
gen 14408
mp 158 14122 14409
intro 14410
+ 4700 1
= 14412 133
imp 14413 89
all 14414
imp 14415 89
+ 4719 1
= 14417 4700
imp 14418 89
all 14419
imp 14420 89
+ 4700 8
= 14422 133
spec 14419 8 1365
+ 4719 18
= 14425 4482
+ 8462 1
= 14425 14427
= 14425 1
+ 112 252
+ 5 14430
+ 1 14431
+ 532 113
+ 8462 4492
= 1 14434
= 14434 1
+ 14163 4482
+ 14165 14087
= 14438 1
+ 1 14430
+ 5 14440
spec 32 14430 8930
+ 252 4482
+ 5 14443
+ 569 14087
+ 17 14445
= 14446 25
= 14445 1
+ 1 4700
+ 5 4719
= 14450 8
spec 8778 112 8779
refl 14449
law 14453
subst 14451 4700 14430 14452 14454
+ 569 8
+ 5 2402
= 14456 14457
+ 576 8
+ 5 3444
= 14459 14460
all 14461
spec 34 252 1365
spec 14462 1 14463
spec 14458 112 14464
subst 14448 14449 14440 14455 14465
refl 14444
law 14467
subst 14447 14443 14440 14466 14468
+ 14165 1
+ 17 2402
= 14470 14471
spec 8574 252 8575
spec 14472 4482 14473
subst 14439 14444 14441 14469 14474
subst 14439 14441 14432 14442 14475
+ 14163 113
+ 14165 4492
= 14478 14470
refl 14477
law 14480
subst 14479 113 4482 13733 14481
+ 1 4492
= 14434 14483
refl 14433
law 14485
subst 14484 532 14163 14268 14486
subst 14436 14477 14437 14482 14487
subst 14436 14437 14432 14476 14488
subst 14435 14433 14432 14489 14486
+ 14430 13
+ 127 569
+ 14492 8625
= 14493 1
+ 1 14163
+ 112 14495
+ 5 14165
+ 127 14497
= 14498 1
+ 112 14163
+ 1 14500
+ 127 14165
+ 5 14502
= 14503 8
+ 127 25
= 14505 14073
spec 9071 5 9072
spec 14506 252 14507
refl 14501
law 14509
subst 14504 14500 14431 14508 14510
spec 4474 14163 9079
subst 14499 14501 14432 14511 14512
+ 252 13
+ 112 14514
+ 569 8625
+ 127 14516
= 14517 128
= 14516 1
+ 1 532
+ 5 8462
= 14521 8
refl 14520
law 14523
subst 14522 532 14163 14268 14524
spec 14458 5 14464
subst 14519 14520 14495 14525 14526
refl 14515
law 14528
subst 14518 14514 14495 14527 14529
+ 14492 1
+ 127 2402
= 14531 14532
+ 532 1
= 14534 9068
all 14535
spec 23 112 1365
spec 14536 252 14537
spec 14533 13 14538
subst 14494 14515 14496 14530 14539
subst 14494 14496 14432 14513 14540
+ 14430 8
+ 14492 18
= 14543 14531
refl 14542
law 14545
subst 14544 8 13 8874 14546
+ 1 18
= 14425 14548
refl 14422
law 14550
subst 14549 4700 14430 14452 14551
subst 14429 14542 14491 14547 14552
subst 14429 14491 14432 14541 14553
subst 14429 14432 14433 14490 14554
subst 14428 113 17 14154 14555
subst 14426 532 127 14144 14556
mp 14423 14424 14557
intro 14558
mp 14421 1365 14559
intro 14560
gen 14561
mp 116 1365 14562
intro 14563
dne 14564
mp 14416 1365 14565
intro 14566
gen 14567
mp 131 1365 14568
intro 14569
dne 14570
intro 14571
intro 14572
gen 14573
gen 14574
gen 14575
gen 14576
mp 145 14411 14577
intro 14578
= 4472 17
spec 2399 8 1365
+ 252 18
= 14582 1
= 14582 13
= 1 4101
subst 14585 4492 112 1365 6211
refl 112
law 14587
subst 10458 112 4492 14586 14588
+ 1 14087
+ 4101 5
= 1 14591
= 14591 1
+ 6395 5
= 14594 1
+ 5 2529
spec 32 127 8930
+ 17 532
= 14598 25
spec 4171 1 4172
refl 4473
law 14601
subst 14599 128 2529 14600 14602
+ 6395 1
+ 17 2397
= 14604 14605
spec 8574 127 8575
spec 14606 1 14607
subst 14595 4473 14596 14603 14608
subst 14595 14596 14590 14597 14609
= 14591 13
spec 4171 5 4172
refl 4493
law 14613
subst 14611 4492 14087 14612 14614
subst 14593 14096 14590 14610 14615
subst 14592 4493 14590 14616 14614
+ 127 13
+ 252 8625
= 14619 1
+ 5 4101
= 14621 8
refl 14483
law 14623
subst 14622 4492 14087 14612 14624
all 14458
spec 34 127 1365
spec 14626 1 14627
spec 9070 5 14628
subst 14620 14483 14590 14625 14629
= 14582 2397
refl 4472
law 14632
subst 14631 8 13 8874 14633
subst 14583 14618 14590 14630 14634
subst 14583 14590 4493 14617 14635
subst 14584 4492 112 14589 14636
subst 14583 113 17 14154 14637
mp 14580 14581 14638
intro 14639
mp 2401 1365 14640
intro 14641
gen 14642
mp 116 1365 14643
intro 14644
dne 14645
mp 8141 1365 14646
intro 14647
gen 14648
mp 116 1365 14649
intro 14650
dne 14651
intro 14652
intro 14653
gen 14654
gen 14655
gen 14656
mp 126 14579 14657
intro 14658
= 4207 1
spec 106 0 1365
= 11231 1
subst 14662 5 1 1365 11235
mp 14660 14661 14663
intro 14664
intro 14665
gen 14666
gen 14667
mp 111 14659 14668
intro 14669
= 1468 193
spec 100 51 1365
= 1 6
subst 14673 193 289 4221 13886
subst 4205 289 193 14674 1474
mp 14671 14672 14675
intro 14676
gen 14677
mp 103 14670 14678
intro 14679
spec 95 1 1365
spec 3 1 1365
mp 3 14681 14682
intro 14683
gen 14684
mp 98 14680 14685
intro 14686
= 1623 1
spec 90 0 1365
mp 14688 14689 4211
intro 14690
gen 14691
mp 93 14687 14692
intro 14693
* 69 193
* 5 193
* 17 14696
= 14695 14697
imp 84 14698
all 14699
* 59 0
* 1 0
* 5 14702
= 14701 14703
ind 84
* 69 0
= 14706 1
* 5 0
* 17 0
= 14709 70
= 1 14708
mul0 1
law 14712
refl 14702
law 14714
subst 14711 14702 0 14713 14715
refl 14708
law 14717
subst 14710 0 14702 14716 14718
= 1 14709
mul0 5
law 14721
subst 14720 14708 0 14722 14718
subst 2066 14708 14703 14719 14723
mul0 59
law 14725
subst 14707 0 14703 14724 14726
mp 14704 14705 14727
* 406 6
= 14729 1
+ 82 69
* 406 5
+ 14732 406
= 14733 1
+ 83 69
+ 11923 406
= 14736 1
+ 59 5
* 17 14738
+ 69 17
* 112 14740
= 14741 311
* 17 6
= 1 14743
mulS 5 1
law 14745
refl 14696
law 14747
subst 14744 14696 14738 14746 14748
refl 14739
law 14750
subst 14742 14738 14696 14749 14751
= 1 14741
* 112 894
+ 11923 311
= 14754 14755
spec 9496 59 9497
spec 14756 5 14757
subst 14753 14739 14735 14758 14751
subst 14737 14739 14697 14752 14759
= 14733 11012
refl 14731
law 14762
subst 14761 82 83 1365 14763
subst 14734 14735 14697 14760 14764
mulS 69 1
law 14766
subst 14730 14731 14697 14765 14767
intro 14768
gen 14769
mp 14700 14728 14770
gen 14771
gen 14772
mp 87 14694 14773
intro 14774
+ 112 17
* 14776 5
= 14777 1
* 1 18
* 5 14776
= 14780 1
+ 4864 64
+ 1282 1302
= 14783 1
+ 70 64
+ 148 1302
= 14786 1263
spec 66 1 1365
spec 65 5 14788
refl 14785
law 14790
subst 14787 64 59 14789 14791
+ 1 1302
= 14783 14793
spec 65 17 14788
refl 14782
law 14796
subst 14794 4864 70 14795 14797
subst 14784 14785 77 14792 14798
* 5 113
+ 1282 59
= 14800 14801
spec 73 17 8721
spec 14802 5 14803
subst 14781 14782 77 14799 14804
* 14776 1
* 1 14776
= 14806 14807
spec 66 18 1365
spec 14808 1 14809
subst 14778 14779 77 14805 14810
gen 14811
gen 14812
gen 14813
mp 81 14775 14814
intro 14815
* 17 13910
* 17 193
+ 69 14818
= 14817 14819
imp 72 14820
all 14821
* 5 1623
+ 59 14708
= 14823 14824
ind 72
* 17 4207
= 14827 1
= 69 1
+ 59 0
+ 69 0
= 14831 894
refl 14830
law 14833
subst 14832 0 14708 14723 14834
= 1 14831
add0 59
law 14837
subst 14836 14830 59 14838 14834
subst 14829 14830 14824 14835 14839
= 14827 70
refl 14823
law 14842
subst 14841 1623 1 4211 14843
subst 14828 59 14824 14840 14844
mp 14825 14826 14845
* 112 13924
= 14847 1
* 17 9
s 18
* 112 14850
= 14851 1
+ 68 17
* 112 18
+ 14854 112
= 14855 1
+ 71 17
+ 406 148
+ 14858 112
= 14859 1
+ 70 17
+ 69 14861
+ 148 112
+ 406 14863
= 14864 906
* 112 6
= 1 14866
mulS 17 1
law 14868
refl 14818
law 14870
subst 14867 14818 14861 14869 14871
refl 14862
law 14873
subst 14865 14861 14818 14872 14874
+ 14858 1
+ 406 1263
= 14876 14877
+ 2112 1
+ 1233 8
= 14879 14880
all 14881
spec 23 69 1365
spec 14882 70 14883
spec 14878 17 14884
subst 14860 14862 14819 14875 14885
= 14855 4482
refl 14853
law 14888
subst 14887 68 71 1365 14889
subst 14856 14857 14819 14886 14890
mulS 17 8
law 14892
subst 14852 14853 14819 14891 14893
= 14847 311
addS 5 1
law 14896
refl 14817
law 14898
subst 14895 13910 9 14897 14899
subst 14848 14849 14819 14894 14900
intro 14901
gen 14902
mp 14822 14846 14903
gen 14904
gen 14905
mp 75 14816 14906
intro 14907
= 14696 12783
imp 65 14909
all 14910
= 14702 48
ind 65
= 14708 1
* 0 5
= 1 14915
spec 49 1 1365
refl 48
law 14918
subst 14916 48 0 14917 14919
subst 14914 0 48 14920 14713
mp 14912 14913 14921
= 14743 1
= 14740 1
+ 64 5
* 6 17
= 1 14926
spec 62 1 1365
spec 61 5 14928
refl 12783
law 14930
subst 14927 12783 14925 14929 14931
= 14740 42
refl 14738
law 14934
subst 14933 59 64 1365 14935
subst 14924 14925 12783 14932 14936
subst 14923 14738 12783 14937 14746
intro 14938
gen 14939
mp 14911 14922 14940
gen 14941
mp 67 14908 14942
intro 14943
* 6 193
+ 14696 193
= 14945 14946
imp 61 14947
all 14948
+ 14702 0
= 12906 14950
ind 61
= 12910 1
+ 14708 0
= 1 14954
add0 14702
law 14956
refl 14950
law 14958
subst 14955 14950 14702 14957 14959
subst 2066 14702 14950 14960 14716
subst 14953 0 14950 14961 12914
mp 14951 14952 14962
* 168 6
= 14964 1
+ 2432 168
= 14966 1
+ 60 6
+ 69 5
+ 14969 168
= 14970 1
+ 60 5
s 14972
+ 14969 17
s 14974
= 14975 1
+ 14738 1
s 14977
+ 14740 5
s 14979
= 14980 1
+ 14738 193
+ 14740 6
= 14983 13912
refl 14982
law 14985
subst 14984 14738 14696 14749 14986
= 1 14983
addS 14738 1
law 14989
subst 14988 14982 14978 14990 14986
subst 14981 14982 14946 14987 14991
= 14975 193
+ 14969 1
+ 894 5
= 14994 14995
+ 502 1
+ 906 5
= 14997 14998
all 14999
spec 29 59 1365
spec 15000 1 15001
spec 14996 5 15002
refl 14973
law 15004
subst 14993 14972 14977 15003 15005
subst 14976 14978 14946 14992 15006
addS 60 5
law 15008
subst 14971 14973 14946 15007 15009
= 14966 13916
subst 15011 58 60 1365 13034
subst 14967 14968 14946 15010 15012
mulS 6 1
law 15014
subst 14965 13032 14946 15013 15015
intro 15016
gen 15017
mp 14949 14963 15018
gen 15019
mp 63 14944 15020
intro 15021
* 51 193
= 15023 193
imp 56 15024
all 15025
* 51 0
= 15027 0
ind 56
mul0 51
law 15030
mp 15028 15029 15031
* 51 6
= 15033 1
+ 55 51
+ 218 51
= 15036 1
+ 55 0
s 15038
+ 218 0
s 15040
= 15041 1
s 55
= 219 193
refl 15043
law 15045
subst 15044 55 1 1365 15046
= 15041 193
add0 55
law 15049
refl 15039
law 15051
subst 15048 15038 55 15050 15052
subst 15042 15043 193 15047 15053
addS 55 0
law 15055
subst 15037 15039 193 15054 15056
mulS 51 1
law 15058
subst 15034 15035 193 15057 15059
intro 15060
gen 15061
mp 15026 15032 15062
mp 57 15022 15063
intro 15064
= 8667 1
+ 14702 1
+ 14708 5
= 15068 1
= 15068 13
refl 15067
law 15071
subst 15070 14702 0 14713 15072
subst 15069 2 1 14682 15073
mulS 1 0
law 15075
subst 15066 15067 1 15074 15076
gen 15077
mp 54 15065 15078
intro 15079
* 0 193
= 15081 0
imp 49 15082
all 15083
* 0 0
= 15085 0
ind 49
mul0 0
law 15088
mp 15086 15087 15089
* 0 6
= 15091 1
+ 48 0
+ 14915 0
= 15094 1
add0 48
law 15096
subst 15095 48 0 1365 15097
mulS 0 1
law 15099
subst 15092 15093 0 15098 15100
intro 15101
gen 15102
mp 15084 15090 15103
mp 50 15080 15104
intro 15105
= 113 25
imp 15107 1686
= 128 8
= 127 5
imp 15109 15110
all 15111
spec 40 17 1365
spec 15112 5 15113
spec 15108 1 15114
= 135 1
= 13970 1
spec 14 5 1473
subst 15117 13 8 15118 1365
subst 15116 42 8 15119 4485
mp 36 15115 15120
intro 15121
gen 15122
gen 15123
gen 15124
mp 47 15106 15125
intro 15126
+ 17 193
= 15128 13910
imp 15129 37
imp 38 15130
all 15131
= 4207 1623
imp 15133 104
ind 38
subst 14662 1623 1 4211 1365
subst 1250 4207 1 15136 13929
intro 15137
mp 15134 15135 15138
= 13966 9
inj 25 8
law 15141
+ 112 6
= 15143 1
subst 15144 13910 9 14897 1365
= 1 15143
addS 17 1
law 15147
refl 15128
law 15149
subst 15146 15128 13966 15148 15150
subst 13968 15128 9 15145 15151
mp 15140 15142 15152
mp 36 1365 15153
intro 15154
intro 15155
gen 15156
mp 15132 15139 15157
gen 15158
gen 15159
mp 41 15127 15160
intro 15161
+ 112 18
= 15163 1
+ 14776 5
= 15165 1
+ 8625 1
+ 17 112
+ 15168 1
= 15169 9346
spec 8574 17 8575
spec 15170 1 15171
= 15165 13
spec 4483 5 4484
refl 19
law 15175
subst 15173 18 8625 15174 15176
subst 15166 15167 31 15172 15177
= 1 15165
+ 14776 1
= 15180 9345
spec 4495 5 4496
spec 15181 1 15182
subst 15179 19 20 15183 15176
subst 15164 19 31 15178 15184
gen 15185
gen 15186
gen 15187
mp 35 15162 15188
intro 15189
+ 17 13
+ 135 17
= 1 15192
spec 4495 1 4496
spec 8573 5 15194
refl 26
law 15196
subst 15193 26 15191 15195 15197
= 15163 113
refl 20
law 15200
subst 15199 8 13 8874 15201
subst 15164 15191 26 15198 15202
subst 15166 20 26 15203 15183
gen 15204
gen 15205
gen 15206
mp 30 15190 15207
intro 15208
+ 18 193
+ 17 13910
= 15210 15211
imp 21 15212
all 15213
+ 8 0
+ 5 1623
= 15215 15216
ind 21
+ 18 0
= 15219 1
= 18 25
= 1 4207
refl 1623
law 15223
subst 15222 1623 1 4211 15224
refl 8
law 15226
subst 15221 1 1623 15225 15227
add0 8
law 15229
subst 15220 8 15216 15228 15230
mp 15217 15218 15231
+ 14776 6
= 15233 1
s 19
s 15165
= 15236 1
s 20
s 15163
= 15239 1
+ 17 9
+ 112 14850
= 15242 113
= 1 13924
subst 15244 13910 9 14897 13940
refl 15241
law 15246
subst 15243 9 13910 15245 15247
= 1 15242
addS 17 8
law 15250
subst 15249 15241 15238 15251 15247
subst 15240 15241 15211 15248 15252
= 15236 193
refl 15235
law 15255
subst 15254 19 20 1365 15256
subst 15237 15238 15211 15253 15257
addS 18 1
law 15259
subst 15234 15235 15211 15258 15260
intro 15261
gen 15262
mp 15214 15232 15263
gen 15264
gen 15265
mp 24 15209 15266
intro 15267
= 13910 11202
imp 14 15269
all 15270
= 1623 2
ind 14
+ 0 5
= 1 15274
refl 2
law 15276
subst 15275 2 1 14682 15277
subst 14660 1 2 15278 4211
mp 15272 15273 15279
= 14850 1
s 13
= 1 11205
spec 11 1 1365
spec 10 5 15284
subst 15283 11202 15282 15285 11256
= 14850 193
refl 9
law 15288
subst 15287 8 13 1365 15289
subst 15281 15282 11202 15286 15290
subst 13925 9 11202 15291 14897
intro 15292
gen 15293
mp 15271 15280 15294
gen 15295
mp 16 15268 15296
intro 15297
+ 6 193
s 13910
= 15299 15300
imp 10 15301
all 15302
+ 193 0
= 15304 4206
ind 10
+ 6 0
= 15307 1
subst 13863 1 1623 15225 13886
add0 193
law 15310
subst 15308 193 4206 15309 15311
mp 15305 15306 15312
+ 168 6
= 15314 1
s 7
s 11208
= 15317 1
s 9
s 14850
= 15320 193
refl 15319
law 15322
subst 15321 9 13910 15245 15323
= 15317 193
refl 15316
law 15326
subst 15325 7 9 1365 15327
subst 15318 15319 15300 15324 15328
addS 6 1
law 15330
subst 15315 15316 15300 15329 15331
intro 15332
gen 15333
mp 15303 15313 15334
gen 15335
mp 12 15298 15336
intro 15337
+ 0 193
= 15339 193
imp 3 15340
all 15341
+ 0 0
= 15343 0
ind 3
add0 0
law 15346
mp 15344 15345 15347
+ 0 6
= 15349 1
s 2
s 15274
= 15352 193
refl 15351
law 15354
subst 15353 2 1 1365 15355
addS 0 1
law 15357
subst 15350 15351 193 15356 15358
intro 15359
gen 15360
mp 15342 15348 15361
mp 4 15338 15362"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → ((((n1 * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n4) = n2) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 * (Nat.succ (Nat.succ 0))) = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n1 * (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (n1 * (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((n1 * (Nat.succ (Nat.succ 0))) * n3) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (n0 * n4)) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n3 = (n0 * n4)) → False)) → False) → False)) → False) → (n2 = n3))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n4 = 0) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((((n4 * n2) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n4 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n4) → False)) → False) → ((((n4 * n3) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))))) → ((((∀ n0 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n0 = 0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n0) + n1) = (n0 + n0)) → False)) → False) → False)) → False)) → False)) → False)) → ((∀ n0 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n0 = 0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n0) + n1) = ((n0 + n0) + (Nat.succ 0))) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n0))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (((n1 * n2) + n4) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n4) = n2))))) → ((((n1 * (Nat.succ (Nat.succ 0))) = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n1 * (Nat.succ (Nat.succ 0))))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (n1 * (Nat.succ (Nat.succ 0))))) ∧ ((((n1 * (Nat.succ (Nat.succ 0))) * n3) + n4) = n0)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) ∧ (n2 = (n0 * n4)))) → ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) ∧ (n3 = (n0 * n4)))) → (n2 = n3))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) ∧ (((n4 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) ∧ (((n4 * n2) + n5) = n0))))))) → ((∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) ∧ (((n4 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n4)) ∧ (((n4 * n3) + n5) = n0))))))) → (n2 = n3))))))) ∧ ((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) = 0) → (n0 = 0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) → (∃ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n0) + n1) = (n0 + n0))))))) ∧ (∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) = 0) → (n0 = 0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) → (∃ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ n1) + n2) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n0) + n1) = ((n0 + n0) + (Nat.succ 0))))))))))))) :=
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
