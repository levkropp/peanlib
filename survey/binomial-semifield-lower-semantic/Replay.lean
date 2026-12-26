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
  peanis_table% "v n4
v n0
+ 0 1
v n5
z
s 4
+ 3 5
= 2 6
bot
imp 7 8
all 9
imp 10 8
v n3
v n2
+ 12 13
+ 0 5
= 14 15
imp 11 16
+ 6 1
= 18 0
imp 19 8
all 20
imp 21 8
= 13 4
imp 22 23
imp 24 8
imp 17 25
imp 26 8
s 5
+ 28 1
v n1
* 5 30
s 31
= 29 32
imp 33 8
all 34
imp 35 8
* 1 32
+ 37 5
= 13 38
imp 39 8
all 40
imp 41 8
imp 42 8
imp 36 43
imp 44 8
s 13
+ 46 1
v n8
= 47 48
imp 49 8
all 50
imp 51 8
s 30
+ 53 1
* 46 12
s 55
= 54 56
imp 57 8
all 58
imp 59 8
* 1 56
+ 61 30
= 0 62
imp 63 8
all 64
imp 65 8
imp 66 8
imp 60 67
imp 68 8
v n7
* 30 70
s 71
+ 72 1
s 46
* 74 12
s 75
= 73 76
imp 77 8
all 78
imp 79 8
* 1 76
+ 81 71
= 0 82
imp 83 8
all 84
imp 85 8
imp 86 8
imp 80 87
imp 88 8
imp 69 89
imp 52 90
all 91
all 92
s 0
+ 94 1
v n6
s 96
* 97 30
s 98
= 95 99
imp 100 8
all 101
imp 102 8
* 1 99
+ 104 0
= 13 105
imp 106 8
all 107
imp 108 8
imp 109 8
imp 103 110
imp 111 8
imp 112 8
imp 93 113
imp 114 8
imp 115 8
imp 45 116
imp 117 8
imp 118 8
all 119
imp 120 8
imp 121 8
all 122
imp 123 8
v n10
= 47 125
imp 126 8
all 127
imp 128 8
* 46 30
s 130
+ 131 1
= 132 76
imp 133 8
all 134
imp 135 8
+ 81 130
= 0 137
imp 138 8
all 139
imp 140 8
imp 141 8
imp 136 142
imp 143 8
imp 69 144
imp 129 145
all 146
all 147
s 48
* 149 30
s 150
= 95 151
imp 152 8
all 153
imp 154 8
* 1 151
+ 156 0
= 13 157
imp 158 8
all 159
imp 160 8
imp 161 8
imp 155 162
imp 163 8
imp 164 8
imp 148 165
imp 166 8
imp 167 8
imp 45 168
imp 169 8
imp 170 8
all 171
imp 172 8
imp 173 8
all 174
imp 175 8
s 70
+ 177 1
= 178 96
imp 179 8
all 180
imp 181 8
= 1 4
imp 182 183
+ 96 1
= 185 70
imp 186 8
all 187
imp 188 8
v n9
+ 190 12
= 191 125
v n15
= 47 193
imp 194 8
all 195
imp 196 8
imp 197 145
all 198
all 199
s 3
+ 201 1
v n13
s 203
* 204 30
s 205
= 202 206
imp 207 8
all 208
imp 209 8
* 1 206
+ 211 3
= 13 212
imp 213 8
all 214
imp 215 8
imp 216 8
imp 210 217
imp 218 8
imp 219 8
imp 200 220
imp 221 8
imp 222 8
imp 45 223
imp 224 8
imp 225 8
all 226
imp 227 8
imp 228 8
all 229
imp 230 8
v n14
= 47 232
imp 233 8
all 234
imp 235 8
imp 236 145
all 237
all 238
v n12
s 240
* 241 30
s 242
= 95 243
imp 244 8
all 245
imp 246 8
* 1 243
+ 248 0
= 13 249
imp 250 8
all 251
imp 252 8
imp 253 8
imp 247 254
imp 255 8
imp 256 8
imp 239 257
imp 258 8
imp 259 8
imp 45 260
imp 261 8
imp 262 8
all 263
imp 264 8
imp 265 8
all 266
imp 267 8
imp 52 145
all 269
all 270
s 12
+ 272 1
= 273 99
imp 274 8
all 275
imp 276 8
+ 104 12
= 13 278
imp 279 8
all 280
imp 281 8
imp 282 8
imp 277 283
imp 284 8
imp 285 8
imp 271 286
imp 287 8
imp 288 8
imp 45 289
imp 290 8
imp 291 8
all 292
imp 293 8
imp 294 8
all 295
imp 296 8
* 30 1
* 298 0
= 299 13
imp 300 8
imp 297 301
imp 302 8
imp 303 8
imp 268 304
imp 305 8
imp 306 8
imp 231 307
imp 308 8
imp 309 8
imp 192 310
imp 311 8
imp 312 8
all 313
imp 314 8
imp 315 8
all 316
imp 317 8
imp 318 8
all 319
imp 320 8
imp 321 8
all 322
imp 323 8
imp 189 324
imp 325 8
imp 184 326
imp 327 8
= 13 298
imp 329 8
imp 328 330
imp 331 8
imp 332 8
imp 176 333
imp 334 8
imp 335 8
all 336
imp 337 8
imp 338 8
all 339
imp 340 8
+ 13 1
= 342 30
imp 343 8
all 344
imp 345 8
imp 341 346
imp 124 347
imp 27 348
all 349
all 350
all 351
all 352
all 353
* 94 30
s 355
= 273 356
imp 357 8
all 358
imp 359 8
* 1 356
+ 361 12
= 13 362
imp 363 8
all 364
imp 365 8
imp 366 8
imp 360 367
imp 368 8
= 47 96
imp 370 8
all 371
imp 372 8
* 46 70
s 374
= 54 375
imp 376 8
all 377
imp 378 8
* 1 375
+ 380 30
= 48 381
imp 382 8
all 383
imp 384 8
imp 385 8
imp 379 386
imp 387 8
imp 388 69
imp 373 389
all 390
all 391
imp 392 8
imp 369 393
imp 394 8
imp 395 8
all 396
imp 397 8
imp 398 8
all 399
imp 400 8
all 401
all 402
all 403
all 404
+ 3 1
+ 96 5
= 406 407
imp 408 8
all 409
imp 410 8
+ 0 12
= 412 6
imp 411 413
+ 407 1
= 415 3
imp 416 8
all 417
imp 418 8
= 12 4
imp 419 420
imp 421 8
imp 414 422
imp 423 8
+ 97 1
= 425 3
imp 426 8
all 427
imp 428 8
imp 429 23
= 406 96
imp 431 8
all 432
imp 433 8
+ 48 12
= 435 190
= 202 243
imp 437 8
all 438
imp 439 8
+ 248 3
= 13 441
imp 442 8
all 443
imp 444 8
imp 445 8
imp 440 446
imp 447 8
imp 448 8
imp 239 449
imp 450 8
imp 451 8
imp 45 452
imp 453 8
imp 454 8
all 455
imp 456 8
imp 457 8
all 458
imp 459 8
= 47 203
imp 461 8
all 462
imp 463 8
imp 464 145
all 465
all 466
v n11
s 468
* 469 30
s 470
= 95 471
imp 472 8
all 473
imp 474 8
* 1 471
+ 476 0
= 13 477
imp 478 8
all 479
imp 480 8
imp 481 8
imp 475 482
imp 483 8
imp 484 8
imp 467 485
imp 486 8
imp 487 8
imp 45 488
imp 489 8
imp 490 8
all 491
imp 492 8
imp 493 8
all 494
imp 495 8
* 298 96
= 497 13
imp 498 8
imp 297 499
imp 500 8
imp 501 8
imp 496 502
imp 503 8
imp 504 8
imp 460 505
imp 506 8
imp 507 8
imp 436 508
imp 509 8
imp 510 8
all 511
imp 512 8
imp 513 8
all 514
imp 515 8
imp 516 8
all 517
imp 518 8
imp 519 8
all 520
imp 521 8
imp 434 522
imp 523 8
imp 430 524
imp 525 8
= 47 190
imp 527 8
all 528
imp 529 8
imp 530 145
all 531
all 532
* 177 30
s 534
= 95 535
imp 536 8
all 537
imp 538 8
* 1 535
+ 540 0
= 13 541
imp 542 8
all 543
imp 544 8
imp 545 8
imp 539 546
imp 547 8
imp 548 8
imp 533 549
imp 550 8
imp 551 8
imp 45 552
imp 553 8
imp 554 8
all 555
imp 556 8
imp 557 8
all 558
imp 559 8
* 30 48
s 561
+ 562 1
= 563 76
imp 564 8
all 565
imp 566 8
+ 81 561
= 0 568
imp 569 8
all 570
imp 571 8
imp 572 8
imp 567 573
imp 574 8
imp 69 575
imp 530 576
all 577
all 578
= 273 535
imp 580 8
all 581
imp 582 8
+ 540 12
= 13 584
imp 585 8
all 586
imp 587 8
imp 588 8
imp 583 589
imp 590 8
imp 591 8
imp 579 592
imp 593 8
imp 594 8
imp 45 595
imp 596 8
imp 597 8
all 598
imp 599 8
imp 600 8
all 601
imp 602 8
+ 30 1
* 13 12
= 604 605
imp 606 8
all 607
imp 608 8
imp 603 609
imp 560 610
imp 526 611
imp 424 612
all 613
all 614
all 615
all 616
all 617
all 618
imp 619 8
imp 405 620
imp 621 8
imp 354 622"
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
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
+ 364 1
+ 512 51
= 717 718
imp 719 89
all 720
imp 721 89
+ 127 112
+ 364 51
= 723 724
imp 722 725
+ 718 1
= 727 364
imp 728 89
all 729
imp 730 89
= 112 0
imp 731 732
imp 733 89
imp 726 734
imp 735 89
s 512
+ 737 1
= 738 364
imp 739 89
all 740
imp 741 89
= 17 0
imp 742 743
= 717 512
imp 745 89
all 746
imp 747 89
+ 690 112
v n9
= 749 750
s 51
+ 752 1
* 51 5
s 754
= 753 755
imp 756 89
all 757
imp 758 89
* 1 755
+ 760 51
= 17 761
imp 762 89
all 763
imp 764 89
imp 765 89
imp 759 766
imp 767 89
v n14
= 169 769
imp 770 89
all 771
imp 772 89
* 168 5
s 774
+ 775 1
s 168
* 777 112
s 778
= 776 779
imp 780 89
all 781
imp 782 89
* 1 779
+ 784 774
= 127 785
imp 786 89
all 787
imp 788 89
imp 789 89
imp 783 790
imp 791 89
imp 325 792
imp 773 793
all 794
all 795
+ 563 1
v n12
s 798
* 799 5
s 800
= 797 801
imp 802 89
all 803
imp 804 89
* 1 801
+ 806 364
= 17 807
imp 808 89
all 809
imp 810 89
imp 811 89
imp 805 812
imp 813 89
imp 814 89
imp 796 815
imp 816 89
imp 817 89
imp 768 818
imp 819 89
imp 820 89
all 821
imp 822 89
imp 823 89
all 824
imp 825 89
v n13
= 169 827
imp 828 89
all 829
imp 830 89
imp 831 793
all 832
all 833
v n11
s 835
* 836 5
s 837
= 562 838
imp 839 89
all 840
imp 841 89
* 1 838
+ 843 127
= 17 844
imp 845 89
all 846
imp 847 89
imp 848 89
imp 842 849
imp 850 89
imp 851 89
imp 834 852
imp 853 89
imp 854 89
imp 768 855
imp 856 89
imp 857 89
all 858
imp 859 89
imp 860 89
all 861
imp 862 89
= 169 690
imp 864 89
all 865
imp 866 89
imp 867 793
all 868
all 869
* 737 5
s 871
= 665 872
imp 873 89
all 874
imp 875 89
* 1 872
+ 877 112
= 17 878
imp 879 89
all 880
imp 881 89
imp 882 89
imp 876 883
imp 884 89
imp 885 89
imp 870 886
imp 887 89
imp 888 89
imp 768 889
imp 890 89
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
* 59 512
= 898 17
imp 899 89
imp 897 900
imp 901 89
imp 902 89
imp 863 903
imp 904 89
imp 905 89
imp 826 906
imp 907 89
imp 908 89
imp 751 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
imp 917 89
all 918
imp 919 89
imp 920 89
all 921
imp 922 89
imp 748 923
imp 924 89
imp 744 925
imp 926 89
= 169 750
imp 928 89
all 929
imp 930 89
imp 931 793
all 932
all 933
s 519
* 935 5
s 936
= 562 937
imp 938 89
all 939
imp 940 89
* 1 937
+ 942 127
= 17 943
imp 944 89
all 945
imp 946 89
imp 947 89
imp 941 948
imp 949 89
imp 950 89
imp 934 951
imp 952 89
imp 953 89
imp 768 954
imp 955 89
imp 956 89
all 957
imp 958 89
imp 959 89
all 960
imp 961 89
* 5 690
s 963
+ 964 1
= 965 779
imp 966 89
all 967
imp 968 89
+ 784 963
= 127 970
imp 971 89
all 972
imp 973 89
imp 974 89
imp 969 975
imp 976 89
imp 325 977
imp 931 978
all 979
all 980
= 665 937
imp 982 89
all 983
imp 984 89
+ 942 112
= 17 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 985 991
imp 992 89
imp 993 89
imp 981 994
imp 995 89
imp 996 89
imp 768 997
imp 998 89
imp 999 89
all 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
* 17 112
= 8 1006
imp 1007 89
all 1008
imp 1009 89
imp 1005 1010
imp 962 1011
imp 927 1012
imp 736 1013
all 1014
all 1015
all 1016
all 1017
all 1018
all 1019
hyp
mp 716 1021 1021
= 169 835
imp 1023 89
all 1024
imp 1025 89
imp 1026 793
all 1027
all 1028
s 750
* 1030 5
s 1031
= 562 1032
imp 1033 89
all 1034
imp 1035 89
* 1 1032
+ 1037 127
= 17 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
imp 1036 1043
imp 1044 89
imp 1045 89
imp 1029 1046
imp 1047 89
imp 1048 89
imp 768 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
s 690
+ 1058 1
= 1059 519
imp 1060 89
all 1061
imp 1062 89
imp 1063 191
+ 519 1
= 1065 690
imp 1066 89
all 1067
imp 1068 89
v n10
+ 1070 112
= 1071 835
v n16
= 169 1073
imp 1074 89
all 1075
imp 1076 89
imp 1077 793
all 1078
all 1079
s 769
* 1081 5
s 1082
= 797 1083
imp 1084 89
all 1085
imp 1086 89
* 1 1083
+ 1088 364
= 17 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 1087 1094
imp 1095 89
imp 1096 89
imp 1080 1097
imp 1098 89
imp 1099 89
imp 768 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
v n15
= 169 1109
imp 1110 89
all 1111
imp 1112 89
imp 1113 793
all 1114
all 1115
s 827
* 1117 5
s 1118
= 562 1119
imp 1120 89
all 1121
imp 1122 89
* 1 1119
+ 1124 127
= 17 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1123 1130
imp 1131 89
imp 1132 89
imp 1116 1133
imp 1134 89
imp 1135 89
imp 768 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
* 59 127
= 1145 17
imp 1146 89
imp 897 1147
imp 1148 89
imp 1149 89
imp 1144 1150
imp 1151 89
imp 1152 89
imp 1108 1153
imp 1154 89
imp 1155 89
imp 1072 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1069 1170
imp 1171 89
imp 1064 1172
imp 1173 89
* 112 127
= 1175 59
imp 1176 89
imp 1174 1177
imp 1178 89
imp 1179 89
imp 1057 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
+ 512 1
+ 519 51
= 1189 1190
imp 1191 89
all 1192
imp 1193 89
+ 364 127
= 1195 718
imp 1194 1196
+ 1190 1
= 1198 512
imp 1199 89
all 1200
imp 1201 89
= 127 0
imp 1202 1203
imp 1204 89
imp 1197 1205
imp 1206 89
= 169 1070
imp 1208 89
all 1209
imp 1210 89
* 5 750
s 1212
+ 1213 1
= 1214 779
imp 1215 89
all 1216
imp 1217 89
+ 784 1212
= 127 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1218 1224
imp 1225 89
imp 325 1226
imp 1211 1227
all 1228
all 1229
* 1058 5
s 1231
= 562 1232
imp 1233 89
all 1234
imp 1235 89
* 1 1232
+ 1237 127
= 17 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1236 1243
imp 1244 89
imp 1245 89
imp 1230 1246
imp 1247 89
imp 1248 89
imp 768 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
= 169 798
imp 1258 89
all 1259
imp 1260 89
imp 1261 793
all 1262
all 1263
s 1070
* 1265 5
s 1266
= 562 1267
imp 1268 89
all 1269
imp 1270 89
* 1 1267
+ 1272 127
= 17 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1271 1278
imp 1279 89
imp 1280 89
imp 1264 1281
imp 1282 89
imp 1283 89
imp 768 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
+ 1030 1
= 1293 690
imp 1294 89
all 1295
imp 1296 89
imp 1297 191
+ 690 1
= 1299 750
imp 1300 89
all 1301
imp 1302 89
+ 835 112
= 1304 798
v n17
= 169 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 793
all 1311
all 1312
s 1109
* 1314 5
s 1315
= 797 1316
imp 1317 89
all 1318
imp 1319 89
* 1 1316
+ 1321 364
= 17 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1320 1327
imp 1328 89
imp 1329 89
imp 1313 1330
imp 1331 89
imp 1332 89
imp 768 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
= 562 1083
imp 1342 89
all 1343
imp 1344 89
+ 1088 127
= 17 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 1345 1351
imp 1352 89
imp 1353 89
imp 1080 1354
imp 1355 89
imp 1356 89
imp 768 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
imp 1365 1150
imp 1366 89
imp 1367 89
imp 1341 1368
imp 1369 89
imp 1370 89
imp 1305 1371
imp 1372 89
imp 1373 89
all 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1303 1385
imp 1386 89
imp 1298 1387
imp 1388 89
= 17 59
imp 1390 89
imp 1389 1391
imp 1392 89
imp 1393 89
imp 1292 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 108
imp 1257 1403
imp 1207 1404
* 5 17
+ 690 51
= 1065 1407
imp 1408 89
all 1409
imp 1410 89
+ 512 364
= 1412 1190
imp 1411 1413
+ 1407 1
= 1415 519
imp 1416 89
all 1417
imp 1418 89
= 364 0
imp 1419 1420
imp 1421 89
imp 1414 1422
imp 1423 89
* 5 1070
s 1425
+ 1426 1
= 1427 779
imp 1428 89
all 1429
imp 1430 89
+ 784 1425
= 127 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1431 1437
imp 1438 89
imp 325 1439
imp 1026 1440
all 1441
all 1442
imp 1443 1046
imp 1444 89
imp 1445 89
imp 768 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
+ 1265 1
= 1455 750
imp 1456 89
all 1457
imp 1458 89
imp 1459 191
+ 750 1
= 1461 1070
imp 1462 89
all 1463
imp 1464 89
+ 798 112
= 1466 827
v n18
= 169 1468
imp 1469 89
all 1470
imp 1471 89
imp 1472 793
all 1473
all 1474
s 1073
* 1476 5
s 1477
= 797 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 364
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
imp 1491 89
imp 1475 1492
imp 1493 89
imp 1494 89
imp 768 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
= 562 1316
imp 1504 89
all 1505
imp 1506 89
+ 1321 127
= 17 1508
imp 1509 89
all 1510
imp 1511 89
imp 1512 89
imp 1507 1513
imp 1514 89
imp 1515 89
imp 1313 1516
imp 1517 89
imp 1518 89
imp 768 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 1150
imp 1528 89
imp 1529 89
imp 1503 1530
imp 1531 89
imp 1532 89
imp 1467 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1465 1547
imp 1548 89
imp 1460 1549
imp 1550 89
imp 1551 1391
imp 1552 89
imp 1553 89
imp 863 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 108
imp 1454 1563
imp 1424 1564
all 1565
+ 750 51
= 1299 1567
imp 1568 89
all 1569
imp 1570 89
+ 519 17
= 1572 1407
imp 1571 1573
+ 1567 1
= 1575 690
imp 1576 89
all 1577
imp 1578 89
imp 1579 743
imp 1580 89
imp 1574 1581
imp 1582 89
* 5 519
s 1584
+ 1585 1
= 1586 779
imp 1587 89
all 1588
imp 1589 89
+ 784 1584
= 127 1591
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
imp 1590 1596
imp 1597 89
imp 325 1598
imp 1261 1599
all 1600
all 1601
imp 1602 1281
imp 1603 89
imp 1604 89
imp 768 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
= 562 801
imp 1614 89
all 1615
imp 1616 89
+ 806 127
= 17 1618
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 1617 1623
imp 1624 89
imp 1625 89
imp 796 1626
imp 1627 89
imp 1628 89
imp 768 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
+ 836 1
= 1638 1070
imp 1639 89
all 1640
imp 1641 89
imp 1642 191
+ 1070 1
= 1644 835
imp 1645 89
all 1646
imp 1647 89
+ 827 112
= 1649 769
v n19
= 169 1651
imp 1652 89
all 1653
imp 1654 89
imp 1655 793
all 1656
all 1657
s 1306
* 1659 5
s 1660
= 797 1661
imp 1662 89
all 1663
imp 1664 89
* 1 1661
+ 1666 364
= 17 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1665 1672
imp 1673 89
imp 1674 89
imp 1658 1675
imp 1676 89
imp 1677 89
imp 768 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
= 562 1478
imp 1687 89
all 1688
imp 1689 89
+ 1483 127
= 17 1691
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
imp 1690 1696
imp 1697 89
imp 1698 89
imp 1475 1699
imp 1700 89
imp 1701 89
imp 768 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 1150
imp 1711 89
imp 1712 89
imp 1686 1713
imp 1714 89
imp 1715 89
imp 1650 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1648 1730
imp 1731 89
imp 1643 1732
imp 1733 89
imp 1734 1391
imp 1735 89
imp 1736 89
imp 1637 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 108
imp 1613 1746
imp 1583 1747
all 1748
all 1749
+ 1070 51
= 128 1751
imp 1752 89
all 1753
imp 1754 89
+ 112 17
= 1756 1567
imp 1755 1757
+ 1751 1
= 1759 127
imp 1760 89
all 1761
imp 1762 89
imp 1763 743
imp 1764 89
imp 1758 1765
imp 1766 89
imp 867 1599
all 1768
all 1769
= 562 872
imp 1771 89
all 1772
imp 1773 89
+ 877 127
= 17 1775
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 1774 1780
imp 1781 89
imp 1782 89
imp 1770 1783
imp 1784 89
imp 1785 89
imp 768 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1211 793
all 1795
all 1796
imp 1797 1246
imp 1798 89
imp 1799 89
imp 768 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
+ 799 1
= 1809 512
imp 1810 89
all 1811
imp 1812 89
imp 1813 191
= 1189 798
imp 1815 89
all 1816
imp 1817 89
+ 750 112
= 1819 1109
v n20
= 169 1821
imp 1822 89
all 1823
imp 1824 89
imp 1825 793
all 1826
all 1827
s 1468
* 1829 5
s 1830
= 797 1831
imp 1832 89
all 1833
imp 1834 89
* 1 1831
+ 1836 364
= 17 1837
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
imp 1835 1842
imp 1843 89
imp 1844 89
imp 1828 1845
imp 1846 89
imp 1847 89
imp 768 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1637 1150
imp 1857 89
imp 1858 89
imp 1856 1859
imp 1860 89
imp 1861 89
imp 1820 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1818 1876
imp 1877 89
imp 1814 1878
imp 1879 89
imp 1880 1391
imp 1881 89
imp 1882 89
imp 1808 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 108
imp 1794 1892
imp 1767 1893
all 1894
all 1895
all 1896
= 128 724
imp 1898 89
all 1899
imp 1900 89
+ 127 51
= 1756 1902
imp 1901 1903
+ 724 1
= 1905 127
imp 1906 89
all 1907
imp 1908 89
imp 1909 743
imp 1910 89
imp 1904 1911
imp 1912 89
+ 935 1
= 1914 512
imp 1915 89
all 1916
imp 1917 89
imp 1918 191
= 1189 519
imp 1920 89
all 1921
imp 1922 89
= 1819 1070
= 797 1119
imp 1925 89
all 1926
imp 1927 89
+ 1124 364
= 17 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
imp 1928 1934
imp 1935 89
imp 1936 89
imp 1116 1937
imp 1938 89
imp 1939 89
imp 768 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 1859
imp 1949 89
imp 1950 89
imp 1924 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1923 1965
imp 1966 89
imp 1919 1967
imp 1968 89
imp 1969 1391
imp 1970 89
imp 1971 89
imp 1808 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 108
imp 1794 1981
imp 1913 1982
all 1983
all 1984
all 1985
all 1986
spec 1987 364 1021
spec 1897 127 1988
spec 1750 112 1989
spec 1566 1 1990
spec 1405 1406 1991
mp 736 1992 1021
mp 1005 1993 1021
= 797 1232
imp 1995 89
all 1996
imp 1997 89
+ 1237 364
= 17 1999
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
imp 1998 2004
imp 2005 89
imp 2006 89
imp 1797 2007
imp 2008 89
imp 2009 89
imp 768 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
= 1006 70
imp 2019 89
imp 1969 2020
imp 2021 89
imp 2022 89
imp 2018 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
spec 1186 5 1021
= 1406 1406
imp 2030 89
imp 927 2031
imp 2032 89
imp 2033 89
imp 962 2034
imp 2035 89
spec 2026 17 1021
mp 962 1021 1021
mp 927 1021 1021
refl 1406
law 2040
mp 2030 2039 2041
intro 2042
mp 2033 2038 2043
intro 2044
mp 2036 2037 2045
intro 2046
mp 2028 2029 2047
intro 2048
mp 1188 1994 2049
intro 2050
intro 2051
intro 2052
intro 2053
gen 2054
gen 2055
gen 2056
gen 2057
gen 2058
gen 2059
mp 1020 1022 2060
intro 2061
intro 2062
intro 2063
imp 363 268
imp 229 2065
all 2066
+ 364 17
+ 2068 1
= 2069 5
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2067 2074
imp 2075 89
imp 2076 89
imp 229 2077
imp 2078 89
imp 2079 89
all 2080
+ 512 112
+ 2082 1
= 2083 5
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
imp 271 2088
imp 2089 89
imp 2090 89
imp 229 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
spec 281 113 1021
spec 2096 5 2097
* 563 5
s 2099
= 562 2100
imp 2101 89
all 2102
imp 2103 89
* 1 2100
+ 2105 127
= 17 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 2104 2111
imp 2112 89
= 169 519
imp 2114 89
all 2115
imp 2116 89
* 168 690
s 2118
= 7 2119
imp 2120 89
all 2121
imp 2122 89
* 1 2119
+ 2124 5
= 750 2125
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
imp 2123 2130
imp 2131 89
imp 2132 325
imp 2117 2133
all 2134
all 2135
imp 2136 89
imp 2113 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 699 650
imp 683 2146
all 2147
all 2148
imp 2149 89
all 2150
= 717 5
imp 2152 89
all 2153
imp 2154 89
= 8 364
imp 2156 89
all 2157
imp 2158 89
imp 2159 268
imp 229 2160
all 2161
= 1189 5
imp 2163 89
all 2164
imp 2165 89
imp 2132 650
imp 2117 2167
all 2168
all 2169
imp 2170 89
all 2171
imp 2172 89
imp 2166 2173
imp 2162 2174
imp 229 2175
= 1065 5
imp 2177 89
all 2178
imp 2179 89
* 168 750
s 2181
= 7 2182
imp 2183 89
all 2184
imp 2185 89
* 1 2182
+ 2187 5
= 1070 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
imp 2186 2193
imp 2194 89
imp 2195 650
imp 511 2196
all 2197
all 2198
imp 2199 89
all 2200
imp 2201 89
imp 2180 2202
imp 271 2203
imp 229 2204
all 2205
= 1299 5
imp 2207 89
all 2208
imp 2209 89
= 835 521
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 518 2215
imp 2216 89
imp 2217 650
imp 511 2218
all 2219
all 2220
imp 2221 89
all 2222
imp 2223 89
imp 2210 2224
imp 271 2225
imp 229 2226
all 2227
all 2228
spec 663 127 1021
spec 2229 112 2230
spec 2206 17 2231
spec 2176 1 2232
mp 229 2233 1021
mp 2067 2234 1021
= 717 2068
imp 2236 89
all 2237
imp 2238 89
= 1189 2082
imp 2240 89
all 2241
imp 2242 89
imp 2087 2166
imp 2243 2244
= 1065 17
imp 2246 89
all 2247
imp 2248 89
imp 108 2180
imp 2249 2250
all 2251
+ 127 5
spec 125 127 1021
spec 2252 2253 2254
spec 2245 1 2255
= 2253 2253
spec 2237 5 1021
refl 2253
law 2259
mp 2257 2258 2260
intro 2261
mp 2239 2256 2262
mp 2073 2263 1021
mp 2155 2235 2264
= 797 872
imp 2266 89
all 2267
imp 2268 89
+ 877 364
= 17 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2269 2275
imp 2276 89
imp 2195 325
imp 867 2278
all 2279
all 2280
imp 2281 89
imp 2277 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
* 563 112
s 2291
= 562 2292
imp 2293 89
all 2294
imp 2295 89
* 1 2292
+ 2297 127
= 5 2298
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
imp 2296 2303
imp 2304 89
= 7 381
imp 2306 89
all 2307
imp 2308 89
* 1 381
+ 2310 5
= 127 2311
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
imp 2309 2316
imp 2317 89
= 112 2311
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2309 2323
imp 2324 89
imp 2318 2325
imp 2117 2326
all 2327
all 2328
imp 2329 89
imp 2305 2330
imp 2331 89
imp 2332 89
all 2333
imp 2159 416
imp 229 2335
all 2336
= 8 512
imp 2338 89
all 2339
imp 2340 89
imp 2341 497
imp 229 2342
all 2343
* 737 127
s 2345
= 169 2346
imp 2347 89
all 2348
imp 2349 89
* 1 2346
+ 2351 17
= 5 2352
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
imp 2350 2357
imp 2358 89
= 364 521
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
imp 518 2364
imp 2365 89
imp 2366 535
imp 867 2367
all 2368
all 2369
imp 2370 89
imp 2359 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 264 2376
imp 2344 2377
imp 493 2378
imp 264 368
imp 229 2380
all 2381
= 169 384
imp 2383 89
all 2384
imp 2385 89
* 1 384
+ 2387 17
= 5 2388
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
imp 2386 2393
imp 2394 89
= 512 692
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
imp 689 2400
imp 2401 89
= 112 692
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 689 2407
imp 2408 89
imp 2402 2409
imp 511 2410
all 2411
all 2412
imp 2413 89
imp 2395 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 363 2419
imp 2382 2420
imp 359 2421
all 2422
spec 551 1 1021
spec 550 5 2424
spec 2423 112 2425
spec 2379 17 2426
mp 225 2427 1021
mp 2337 2428 1021
= 2083 17
imp 2430 89
all 2431
imp 2432 89
= 113 2082
imp 2434 89
all 2435
imp 2436 89
+ 519 127
= 128 2438
imp 2439 89
all 2440
imp 2441 89
+ 2438 1
= 2443 5
imp 2444 89
all 2445
imp 2446 89
imp 2447 635
imp 2442 2448
= 717 17
imp 2450 89
all 2451
imp 2452 89
imp 108 2155
imp 2453 2454
all 2455
spec 125 17 1021
spec 2456 2068 2457
spec 2449 5 2458
+ 17 364
= 2460 2068
spec 2435 364 1021
+ 1 112
= 113 2463
spec 15 17 1021
spec 2464 364 2465
mp 2461 2462 2466
intro 2467
mp 2437 2459 2468
mp 2433 2469 1021
mp 117 2429 2470
= 738 937
imp 2472 89
all 2473
imp 2474 89
+ 942 512
= 17 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 2475 2481
imp 2482 89
* 168 1070
s 2484
= 7 2485
imp 2486 89
all 2487
imp 2488 89
* 1 2485
+ 2490 5
= 835 2491
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
imp 2489 2496
imp 2497 89
imp 2498 325
imp 931 2499
all 2500
all 2501
imp 2502 89
imp 2483 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
spec 2509 1 1021
imp 2132 2325
imp 2117 2513
all 2514
all 2515
imp 2516 89
imp 2305 2517
imp 2518 89
spec 2285 17 1021
mp 2305 1021 1021
= 665 690
imp 2522 89
all 2523
imp 2524 89
* 283 512
s 2526
= 7 2527
imp 2528 89
all 2529
imp 2530 89
* 1 2527
+ 2532 5
= 364 2533
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
imp 2531 2538
imp 2539 89
= 127 2533
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
imp 2531 2545
imp 2546 89
imp 2540 2547
imp 2525 2548
= 364 692
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 689 2554
imp 2555 89
imp 2402 2556
imp 931 2557
all 2558
spec 2559 5 1021
spec 2549 1 2560
mp 2117 2561 1021
* 283 750
s 2563
= 7 2564
imp 2565 89
all 2566
imp 2567 89
* 1 2564
+ 2569 5
= 1070 2570
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
imp 2568 2575
imp 2576 89
imp 2577 2540
imp 2525 2578
imp 2498 2402
imp 931 2580
all 2581
spec 2582 5 1021
spec 2579 1 2583
mp 2117 2584 1021
mp 2132 2585 1021
mp 2318 2562 2586
intro 2587
intro 2588
gen 2589
gen 2590
mp 2516 2521 2591
intro 2592
mp 2519 2520 2593
intro 2594
mp 2287 2512 2595
intro 2596
intro 2597
mp 2329 1021 1021
intro 2599
intro 2600
mp 2331 1021 2601
intro 2602
dne 2603
mp 2329 2598 2604
intro 2605
intro 2521
intro 2607
mp 2331 1021 2608
intro 2609
dne 2610
mp 2305 2606 2611
intro 2612
mp 2332 2613 1021
mp 2511 1021 2614
intro 2615
gen 2616
mp 2334 2471 2617
intro 2618
dne 2619
mp 2290 1021 2620
intro 2621
gen 2622
mp 2151 2265 2623
intro 2624
dne 2625
intro 2626
mp 2073 1021 1021
intro 2628
intro 2629
mp 2075 1021 2630
intro 2631
dne 2632
mp 2073 2627 2633
intro 2634
mp 2067 1021 1021
intro 2636
intro 2637
mp 2075 1021 2638
intro 2639
dne 2640
mp 2067 2635 2641
intro 2642
mp 2076 1021 1021
intro 2644
intro 2645
mp 2078 1021 2646
intro 2647
dne 2648
mp 2076 2643 2649
intro 2650
mp 229 1021 1021
intro 2652
intro 2653
mp 2078 1021 2654
intro 2655
dne 2656
mp 229 2651 2657
intro 2658
mp 2079 2659 1021
mp 2145 1021 2660
intro 2661
gen 2662
mp 2081 2098 2663
intro 2664
dne 2665
gen 2666
gen 2667
gen 2668
gen 2669
mp 716 2064 2670
intro 2671
= 169 127
imp 2673 89
all 2674
imp 2675 89
imp 699 2325
imp 2676 2677
all 2678
all 2679
imp 2680 89
all 2681
imp 2682 89
imp 264 2683
all 2684
= 25 17
imp 2686 89
all 2687
imp 2688 89
spec 2684 5 1021
spec 92 5 1021
mp 2689 2690 2691
intro 2692
= 169 561
imp 2694 89
all 2695
imp 2696 89
imp 2697 2677
all 2698
all 2699
imp 2700 89
all 2701
imp 2702 89
imp 423 2703
imp 2684 2704
all 2705
= 2 17
imp 2707 89
all 2708
imp 2709 89
= 169 0
imp 2711 89
all 2712
imp 2713 89
imp 2714 651
all 2715
all 2716
imp 2717 89
all 2718
imp 2719 89
imp 2710 2720
ind 2684
= 512 2311
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2309 2727
imp 2728 89
= 0 318
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 307 2734
imp 2735 89
imp 2729 2736
imp 2714 2737
all 2738
all 2739
spec 2718 0 1021
= 169 17
imp 2742 89
all 2743
imp 2744 89
spec 181 5 1021
= 665 0
imp 2747 89
all 2748
imp 2749 89
= 665 5
imp 2751 89
all 2752
imp 2753 89
imp 97 2754
imp 2750 2755
= 562 17
imp 2757 89
all 2758
imp 2759 89
= 562 5
imp 2761 89
all 2762
imp 2763 89
imp 108 2764
imp 2760 2765
all 2766
spec 125 6 1021
spec 2767 0 2768
spec 2756 5 2769
mp 2714 2770 1021
spec 97 5 1021
mp 2710 2771 2772
mp 2745 2746 2773
intro 2774
dne 2775
intro 2776
intro 2777
gen 2778
gen 2779
mp 2740 2741 2780
intro 2781
intro 2782
mp 2721 2722 2783
mp 264 1021 1021
= 169 563
imp 2786 89
all 2787
imp 2788 89
imp 2132 535
imp 2789 2790
all 2791
all 2792
imp 2793 89
all 2794
imp 2795 89
= 519 2533
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
imp 2531 2801
imp 2802 89
imp 2803 89
all 2804
imp 699 89
all 2806
imp 2807 89
= 750 318
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
imp 307 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
all 2818
spec 335 364 1021
spec 2819 127 2820
spec 2808 5 2821
= 169 737
imp 2823 89
all 2824
imp 2825 89
imp 2195 2409
imp 2826 2827
all 2828
all 2829
imp 2830 89
all 2831
imp 2832 89
* 561 364
s 2834
= 169 2835
imp 2836 89
all 2837
imp 2838 89
* 1 2835
+ 2840 17
= 5 2841
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
imp 2839 2846
imp 2847 89
imp 2556 2409
imp 683 2849
all 2850
all 2851
imp 2852 89
imp 2848 2853
imp 2854 89
imp 2855 89
all 2856
= 216 364
imp 2858 89
all 2859
imp 2860 89
= 59 512
imp 2862 89
all 2863
imp 2864 89
imp 2159 2865
imp 229 2866
all 2867
* 563 512
s 2869
= 169 2870
imp 2871 89
all 2872
imp 2873 89
* 1 2870
+ 2875 17
= 5 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
imp 2874 2881
imp 2882 89
= 512 2125
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
imp 2123 2888
imp 2889 89
= 112 2125
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
imp 2123 2895
imp 2896 89
imp 2890 2897
imp 2117 2898
all 2899
all 2900
imp 2901 89
imp 2883 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2159 2907
imp 2868 2908
imp 2861 2909
= 216 512
imp 2911 89
all 2912
imp 2913 89
= 59 519
imp 2915 89
all 2916
imp 2917 89
imp 264 2918
imp 229 2919
all 2920
* 283 519
s 2922
= 169 2923
imp 2924 89
all 2925
imp 2926 89
* 1 2923
+ 2928 17
= 5 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2927 2934
imp 2935 89
= 519 2188
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 2186 2941
imp 2942 89
= 112 2188
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 2186 2948
imp 2949 89
imp 2943 2950
imp 511 2951
all 2952
all 2953
imp 2954 89
imp 2936 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2341 2960
imp 2921 2961
imp 2914 2962
all 2963
= 690 521
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 518 2969
imp 2970 89
imp 2971 535
imp 511 2972
all 2973
all 2974
imp 2975 89
imp 507 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 264 2981
imp 500 2982
imp 493 2983
all 2984
all 2985
spec 551 5 1021
spec 2986 112 2987
spec 2964 17 2988
spec 2910 1 2989
mp 359 2990 1021
= 8 519
imp 2992 89
all 2993
imp 2994 89
imp 2995 2865
imp 229 2996
spec 2997 1 1021
mp 229 2998 1021
= 128 512
imp 3000 89
all 3001
imp 3002 89
= 25 364
imp 3004 89
all 3005
imp 3006 89
imp 2155 108
imp 3007 3008
spec 125 1 1021
spec 124 112 3010
spec 3009 364 3011
mp 363 3012 1021
mp 3003 3013 1021
mp 2341 2999 3014
intro 3015
intro 3016
gen 3017
mp 371 2991 3018
= 1065 127
imp 3020 89
all 3021
imp 3022 89
= 25 690
imp 3024 89
all 3025
imp 3026 89
imp 2210 108
imp 3027 3028
spec 124 512 3010
spec 3029 112 3030
* 561 519
s 3032
= 7 3033
imp 3034 89
all 3035
imp 3036 89
* 1 3033
+ 3038 5
= 690 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 3037 3044
imp 3045 89
= 8 690
imp 3047 89
all 3048
imp 3049 89
imp 3046 3050
= 8 750
imp 3052 89
all 3053
imp 3054 89
imp 2132 3055
all 3056
= 1070 318
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 307 3062
imp 3063 89
= 8 1070
imp 3065 89
all 3066
imp 3067 89
imp 3064 3068
all 3069
all 3070
spec 556 512 1021
spec 3071 364 3072
spec 3057 17 3073
spec 3051 1 3074
mp 2803 3075 1021
mp 2995 3031 3076
mp 3023 3077 1021
mp 363 3019 3078
= 169 935
imp 3080 89
all 3081
imp 3082 89
imp 2498 2897
imp 3083 3084
all 3085
all 3086
imp 3087 89
all 3088
imp 3089 89
spec 3088 1 1021
= 5 364
imp 3092 89
= 665 519
imp 3094 89
all 3095
imp 3096 89
* 283 690
s 3098
= 7 3099
imp 3100 89
all 3101
imp 3102 89
* 1 3099
+ 3104 5
= 512 3105
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
imp 3103 3110
imp 3111 89
= 127 3105
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3103 3117
imp 3118 89
imp 3112 3119
imp 3097 3120
= 364 2188
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
imp 2186 3126
imp 3127 89
imp 2943 3128
imp 867 3129
all 3130
spec 3131 5 1021
spec 3121 1 3132
mp 683 3133 1021
* 283 1070
s 3135
= 7 3136
imp 3137 89
all 3138
imp 3139 89
* 1 3136
+ 3141 5
= 835 3142
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 3140 3147
imp 3148 89
imp 3149 3112
imp 3097 3150
* 168 835
s 3152
= 7 3153
imp 3154 89
all 3155
imp 3156 89
* 1 3153
+ 3158 5
= 798 3159
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 3157 3164
imp 3165 89
imp 3166 2943
imp 867 3167
all 3168
spec 3169 5 1021
spec 3151 1 3170
mp 683 3171 1021
mp 2195 3172 1021
mp 2556 3134 3173
intro 3174
= 25 512
imp 3176 89
all 3177
imp 3178 89
= 17 1
imp 3180 89
imp 3181 2754
imp 121 3182
spec 210 5 1021
spec 3183 364 3184
= 665 6
imp 3186 89
all 3187
imp 3188 89
imp 3189 121
spec 252 5 1021
spec 3190 364 3191
mp 2826 3192 1021
mp 3179 3185 3193
mp 3093 3194 1021
mp 683 3175 3195
mp 2409 1021 3196
intro 3197
* 6 690
s 3199
= 169 3200
imp 3201 89
all 3202
imp 3203 89
* 1 3200
+ 3205 17
= 127 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 3204 3211
imp 3212 89
= 1 17
refl 5
law 3215
subst 3214 5 364 1021 3216
* 737 750
s 3218
= 7 3219
imp 3220 89
all 3221
imp 3222 89
* 1 3219
+ 3224 5
= 1070 3225
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
imp 3223 3230
imp 3231 89
* 935 690
s 3233
= 7 3234
imp 3235 89
all 3236
imp 3237 89
* 1 3234
+ 3239 5
= 127 3240
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
imp 3238 3245
imp 3246 89
= 562 3219
imp 3248 89
all 3249
imp 3250 89
+ 3224 127
= 1070 3252
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
imp 3251 3257
imp 3258 89
* 935 1070
s 3260
= 797 3261
imp 3262 89
all 3263
imp 3264 89
* 1 3261
+ 3266 364
= 835 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3265 3272
imp 3273 89
= 7 3261
imp 3275 89
all 3276
imp 3277 89
+ 3266 5
= 835 3279
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
imp 3278 3284
imp 3285 89
= 127 1
imp 3286 3287
imp 3274 3288
* 1058 835
s 3290
= 169 3291
imp 3292 89
all 3293
imp 3294 89
* 1 3291
+ 3296 17
= 798 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3295 3302
imp 3303 89
= 7 3291
imp 3305 89
all 3306
imp 3307 89
+ 3296 5
= 798 3309
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
imp 3308 3314
imp 3315 89
imp 3316 104
imp 3304 3317
all 3318
* 283 798
s 3320
= 169 3321
imp 3322 89
all 3323
imp 3324 89
* 1 3321
+ 3326 17
= 827 3327
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
imp 3325 3332
imp 3333 89
= 7 3321
imp 3335 89
all 3336
imp 3337 89
+ 3326 5
= 827 3339
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 3338 3344
imp 3345 89
imp 3346 104
imp 3334 3347
all 3348
all 3349
= 769 462
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
imp 460 3355
imp 3356 89
= 769 617
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
imp 616 3362
imp 3363 89
imp 3364 104
imp 3357 3365
all 3366
all 3367
all 3368
spec 630 750 1021
spec 3369 690 3370
spec 3350 364 3371
spec 3319 112 3372
spec 3289 1 3373
mp 3259 3374 1021
mp 3232 3375 1021
subst 3247 112 1 3376 1021
intro 3377
* 6 1070
s 3379
= 169 3380
imp 3381 89
all 3382
imp 3383 89
* 1 3380
+ 3385 17
= 835 3386
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 3384 3391
imp 3392 89
= 1 512
refl 364
law 3395
subst 3394 364 5 3217 3396
subst 3393 5 364 3397 1021
mp 3232 3378 3398
subst 3213 364 5 3217 3399
mp 2409 1021 3400
intro 3401
mp 3093 3198 3402
intro 3403
dne 3404
intro 3405
intro 3406
gen 3407
gen 3408
mp 2830 3091 3409
intro 3410
intro 3411
mp 2852 1021 1021
intro 3413
intro 3414
mp 2854 1021 3415
intro 3416
dne 3417
mp 2852 3412 3418
intro 3419
mp 2848 1021 1021
intro 3421
intro 3422
mp 2854 1021 3423
intro 3424
dne 3425
mp 2848 3420 3426
intro 3427
mp 2855 3428 1021
mp 3090 1021 3429
intro 3430
gen 3431
mp 2857 3079 3432
intro 3433
dne 3434
mp 2833 1021 3435
intro 3436
gen 3437
mp 2805 2822 3438
intro 3439
dne 3440
mp 2796 1021 3441
intro 3442
gen 3443
mp 2682 2785 3444
intro 3445
dne 3446
intro 3447
= 25 168
imp 3449 89
all 3450
imp 3451 89
imp 186 108
imp 3452 3453
spec 124 193 3010
spec 3454 17 3455
spec 102 1 1021
mp 102 3456 3457
mp 423 3458 1021
mp 264 3448 3459
intro 3460
intro 3461
gen 3462
mp 2706 2784 3463
mp 2685 2693 3464
intro 3465
intro 3466
intro 3467
gen 3468
gen 3469
gen 3470
gen 3471
mp 664 2672 3472
intro 3473
+ 470 5
= 3475 364
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
imp 616 3480
imp 3481 89
+ 470 17
= 3483 364
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 460 3488
imp 3489 89
= 665 2835
imp 3491 89
all 3492
imp 3493 89
* 2835 1
+ 3495 112
= 3496 512
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
imp 3494 3501
imp 3502 89
= 7 2835
imp 3504 89
all 3505
imp 3506 89
+ 3495 5
= 3508 512
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 3507 3513
imp 3514 89
imp 3515 3180
imp 3503 3516
* 2870 1
+ 3518 17
= 3519 519
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
imp 2874 3524
imp 3525 89
= 7 2870
imp 3527 89
all 3528
imp 3529 89
+ 3518 5
= 3531 519
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
imp 3530 3536
imp 3537 89
imp 3538 104
imp 3526 3539
all 3540
= 587 690
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 586 3546
imp 3547 89
= 289 690
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 287 3553
imp 3554 89
imp 3555 104
imp 3548 3556
all 3557
all 3558
spec 606 127 1021
spec 3559 302 3560
spec 3541 5 3561
spec 3517 1 3562
+ 2840 5
= 512 3564
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
imp 3507 3569
imp 3570 89
imp 3571 3515
* 514 1
+ 3573 5
= 3574 519
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
imp 518 3579
imp 3580 89
imp 528 3581
all 3582
= 690 318
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 307 3588
imp 3589 89
= 309 690
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 307 3595
imp 3596 89
imp 3590 3597
all 3598
all 3599
spec 611 127 1021
spec 3600 112 3601
spec 3583 17 3602
spec 3572 5 3603
mp 469 3604 1021
mp 3490 3563 3605
spec 3572 1 3603
mp 624 3607 1021
mp 3482 3606 3608
intro 3609
intro 3610
gen 3611
gen 3612
gen 3613
gen 3614
gen 3615
mp 631 3474 3616
intro 3617
mp 307 1021 1021
intro 3619
intro 3620
mp 324 1021 3621
intro 3622
dne 3623
mp 307 1021 3624
mp 322 1021 1021
intro 3626
intro 3627
mp 324 1021 3628
intro 3629
dne 3630
spec 3485 1 1021
* 428 5
+ 3633 17
= 3634 1
= 1 364
refl 127
law 3637
subst 3636 127 318 1021 3638
= 3634 42
= 470 461
spec 66 303 1021
spec 3641 1 3642
refl 309
law 3644
subst 3640 308 317 3643 3645
subst 3635 318 127 3639 3646
mp 310 3632 3647
intro 3648
mp 3487 1021 3649
intro 3650
gen 3651
mp 321 3631 3652
intro 3653
dne 3654
mp 313 3625 3655
intro 3656
intro 3657
gen 3658
gen 3659
gen 3660
gen 3661
mp 612 3618 3662
intro 3663
imp 573 89
all 3665
= 112 17
+ 568 17
= 569 3668
+ 1 127
= 3670 2463
= 127 112
imp 3671 3672
+ 1 364
= 3674 13
= 364 5
imp 3675 3676
all 3677
spec 46 112 1021
spec 3678 17 3679
spec 3673 568 3680
* 563 17
+ 3682 127
= 3683 1
= 512 1
* 563 1
+ 3686 112
+ 3682 112
= 3687 3688
= 1 5
imp 264 3180
imp 121 3691
spec 214 5 1021
spec 3692 1 3693
= 665 563
imp 3695 89
all 3696
imp 3697 89
= 562 737
imp 3699 89
all 3700
imp 3701 89
+ 2099 112
= 3703 512
+ 3686 127
= 3705 512
imp 3706 204
imp 3704 3707
imp 3702 3708
= 797 935
imp 3710 89
all 3711
imp 3712 89
+ 871 127
= 3714 519
* 737 1
+ 3716 364
= 3717 519
imp 3718 204
imp 3715 3719
imp 3713 3720
all 3721
= 738 1058
imp 3723 89
all 3724
imp 3725 89
+ 936 364
= 3727 690
* 935 1
+ 3729 17
= 3730 690
imp 3731 204
imp 3728 3732
imp 3726 3733
all 3734
all 3735
= 562 1030
imp 3737 89
all 3738
imp 3739 89
+ 1231 112
= 3741 750
* 1058 1
+ 3743 17
= 3744 750
imp 3745 204
imp 3742 3746
imp 3740 3747
all 3748
all 3749
all 3750
= 569 1070
= 572 1070
imp 3753 204
imp 3752 3754
imp 567 3755
all 3756
all 3757
all 3758
all 3759
spec 581 364 1021
spec 3760 127 3761
spec 3751 17 3762
spec 3736 112 3763
spec 3722 1 3764
spec 3709 5 3765
mp 3698 3766 1021
mp 573 3767 1021
mp 570 3768 1021
mp 108 3694 3769
= 797 737
imp 3771 89
all 3772
imp 3773 89
= 3683 512
= 3687 512
imp 3776 264
imp 3775 3777
imp 3774 3778
= 738 935
imp 3780 89
all 3781
imp 3782 89
+ 871 364
= 3784 519
+ 3716 127
= 3786 519
imp 3787 204
imp 3785 3788
imp 3783 3789
all 3790
= 1914 1058
imp 3792 89
all 3793
imp 3794 89
+ 936 512
= 3796 690
imp 3797 3732
imp 3795 3798
all 3799
all 3800
spec 3751 112 3762
spec 3801 17 3802
spec 3791 5 3803
spec 3779 1 3804
mp 567 3805 1021
mp 570 3806 1021
mp 573 3807 1021
mp 204 3770 3808
subst 3214 5 1 3809 3216
refl 1
law 3811
subst 3690 1 5 3810 3812
refl 3668
law 3814
subst 3689 5 1 3813 3815
= 1 3703
refl 572
law 3818
subst 3817 572 364 1021 3819
subst 3685 572 3668 3816 3820
subst 3684 364 3668 3821 1021
mp 3669 3681 3822
mp 3667 1021 3823
intro 3824
gen 3825
mp 3666 1021 3826
intro 3827
dne 3828
mp 37 1021 3829
intro 3830
gen 3831
mp 590 1021 3832
intro 3833
dne 3834
intro 3835
mp 598 1021 1021
intro 3837
intro 3838
mp 600 1021 3839
intro 3840
dne 3841
mp 598 3836 3842
intro 3843
mp 287 1021 1021
intro 3845
intro 3846
mp 600 1021 3847
intro 3848
dne 3849
mp 287 3844 3850
intro 3851
mp 601 3852 1021
intro 3853
mp 591 1021 1021
intro 3855
intro 3856
mp 593 1021 3857
intro 3858
dne 3859
mp 591 3854 3860
intro 3861
mp 586 1021 1021
intro 3863
intro 3864
mp 593 1021 3865
intro 3866
dne 3867
mp 586 3862 3868
intro 3869
mp 594 3870 1021
intro 3871
intro 3872
gen 3873
gen 3874
gen 3875
gen 3876
mp 607 3664 3877
intro 3878
s 3683
+ 3880 1
= 3881 3683
imp 3882 89
all 3883
imp 3884 89
spec 181 569 1021
+ 3703 1
= 3887 3683
imp 3888 89
all 3889
imp 3890 89
= 3881 3703
imp 3892 89
all 3893
imp 3894 89
* 737 112
+ 3896 364
s 3897
+ 3898 1
* 737 17
+ 3900 127
= 3899 3901
imp 3902 89
all 3903
imp 3904 89
+ 3901 1
= 3906 5
imp 3907 89
all 3908
imp 3909 89
= 3899 5
imp 3911 89
all 3912
imp 3913 89
imp 3910 3914
imp 3905 3915
* 935 127
+ 3917 512
s 3918
+ 3919 1
= 3920 17
imp 3921 89
all 3922
imp 3923 89
= 3920 5
imp 3925 89
all 3926
imp 3927 89
imp 108 3928
imp 3924 3929
all 3930
s 569
spec 125 3932 1021
spec 3931 572 3933
spec 3916 569 3934
+ 3682 563
+ 3936 1
= 3937 3703
imp 3938 89
all 3939
imp 3940 89
= 3881 3936
imp 3942 89
all 3943
imp 3944 89
+ 3896 737
= 3899 3946
imp 3947 89
all 3948
imp 3949 89
+ 3946 1
= 3951 5
imp 3952 89
all 3953
imp 3954 89
imp 3955 3914
imp 3950 3956
+ 568 561
spec 3931 3958 3933
spec 3957 572 3959
+ 3682 561
+ 3961 1
= 3962 3936
imp 3963 89
all 3964
imp 3965 89
= 3881 3961
imp 3967 89
all 3968
imp 3969 89
+ 3896 563
= 3899 3971
imp 3972 89
all 3973
imp 3974 89
+ 3971 1
= 3976 5
imp 3977 89
all 3978
imp 3979 89
imp 3980 3914
imp 3975 3981
+ 568 283
spec 3931 3983 3933
spec 3982 3958 3984
= 3932 3983
= 3880 1
imp 3987 3914
spec 110 3932 1021
spec 3988 3983 3989
= 1 3961
addS 568 112
law 3992
refl 3983
law 3994
subst 3991 3983 3932 3993 3995
mp 3986 3990 3996
mp 3970 3985 3997
+ 3682 1
= 3999 3682
imp 4000 89
all 4001
imp 4002 89
+ 3896 1
= 4004 3896
imp 4005 89
all 4006
imp 4007 89
= 797 5
imp 4009 89
all 4010
imp 4011 89
+ 3896 5
= 3976 4013
imp 4014 89
all 4015
imp 4016 89
imp 4012 4017
imp 4008 4018
+ 3917 1
= 4020 3917
imp 4021 89
all 4022
imp 4023 89
+ 3917 17
+ 4025 1
+ 3917 5
= 4026 4027
imp 4028 89
all 4029
imp 4030 89
imp 108 4031
imp 4024 4032
all 4033
* 1058 364
+ 4035 1
= 4036 112
imp 4037 89
all 4038
imp 4039 89
+ 4035 17
+ 4041 1
= 4042 135
imp 4043 89
all 4044
imp 4045 89
imp 108 4046
imp 4040 4047
all 4048
all 4049
spec 144 568 1021
spec 4050 568 4051
spec 4034 283 4052
spec 4019 561 4053
spec 92 568 1021
mp 4003 4054 4055
mp 567 4056 1021
mp 3966 3998 4057
mp 3945 3960 4058
+ 2099 1
= 4060 3703
imp 4061 89
all 4062
imp 4063 89
= 3937 2099
imp 4065 89
all 4066
imp 4067 89
= 3951 3900
imp 4069 89
all 4070
imp 4071 89
+ 3900 1
= 4073 5
imp 4074 89
all 4075
imp 4076 89
imp 4077 3955
imp 4072 4078
+ 3917 935
+ 4080 1
= 4081 17
imp 4082 89
all 4083
imp 4084 89
= 4081 5
imp 4086 89
all 4087
imp 4088 89
imp 108 4089
imp 4085 4090
all 4091
spec 125 3958 1021
spec 4092 571 4093
spec 4079 572 4094
* 563 168
+ 4096 1
= 4097 2099
imp 4098 89
all 4099
imp 4100 89
= 3937 4096
imp 4102 89
all 4103
imp 4104 89
* 737 283
= 3951 4106
imp 4107 89
all 4108
imp 4109 89
+ 4106 1
= 4111 5
imp 4112 89
all 4113
imp 4114 89
imp 4115 3955
imp 4110 4116
* 561 6
spec 4092 4118 4093
spec 4117 571 4119
= 3958 4118
= 3936 1
imp 4122 3955
spec 110 3958 1021
spec 4123 4118 4124
= 1 4096
mulS 561 5
law 4127
refl 4118
law 4129
subst 4126 4118 3958 4128 4130
mp 4121 4125 4131
mp 4105 4120 4132
= 797 563
imp 4134 89
all 4135
imp 4136 89
= 738 737
imp 4138 89
all 4139
imp 4140 89
= 4111 871
imp 4142 89
all 4143
imp 4144 89
imp 2754 4145
imp 4141 4146
= 1914 935
imp 4148 89
all 4149
imp 4150 89
* 935 17
+ 4152 1
= 4153 936
imp 4154 89
all 4155
imp 4156 89
imp 108 4157
imp 4151 4158
all 4159
= 1059 112
imp 4161 89
all 4162
imp 4163 89
* 1058 17
+ 4165 1
= 4166 148
imp 4167 89
all 4168
imp 4169 89
imp 108 4170
imp 4164 4171
all 4172
all 4173
spec 157 561 1021
spec 4174 561 4175
spec 4160 6 4176
spec 4147 1 4177
spec 92 561 1021
mp 4137 4178 4179
mp 186 4180 1021
mp 4101 4133 4181
mp 4068 4095 4182
= 572 572
spec 4062 17 1021
mp 4184 4185 3819
intro 4186
mp 4064 4183 4187
mp 3941 4059 4188
mp 3895 3935 4189
= 572 569
= 3703 1
imp 4192 3910
spec 110 572 1021
spec 4193 569 4194
= 1 3683
refl 569
law 4197
subst 4196 569 364 1021 4198
subst 4192 364 569 4199 1021
mp 4191 4195 4200
mp 3891 4190 4201
mp 3885 3886 4202
intro 4203
imp 204 89
spec 559 1 1021
spec 558 5 4206
mp 4205 4207 1021
mp 186 4204 4208
intro 4209
dne 4210
intro 4211
intro 4212
intro 4213
gen 4214
gen 4215
gen 4216
gen 4217
gen 4218
gen 4219
mp 582 3879 4220
intro 4221
imp 3690 89
spec 210 1 1021
spec 209 5 4224
imp 272 264
spec 206 5 1021
spec 4226 1 4227
mp 200 4228 1021
mp 204 4225 4229
imp 3180 121
spec 110 5 1021
spec 4231 1 4232
subst 3690 1 5 1021 3812
mp 104 4233 4234
mp 108 1021 4235
intro 4236
mp 4223 4230 4237
intro 4238
gen 4239
gen 4240
mp 560 4222 4241
intro 4242
+ 5 317
= 4244 127
spec 3005 317 1021
* 5 428
+ 17 4247
= 4248 1
= 25 42
spec 15 5 1021
spec 4250 317 4251
subst 4249 318 127 3639 4252
mp 4245 4246 4253
intro 4254
mp 3007 1021 4255
intro 4256
gen 4257
mp 321 3631 4258
intro 4259
dne 4260
intro 4261
gen 4262
gen 4263
gen 4264
gen 4265
mp 557 4243 4266
intro 4267
= 7 127
imp 4269 89
all 4270
imp 4271 89
* 6 364
s 4273
* 4274 1
* 2835 17
s 4276
= 4275 4277
imp 4278 89
all 4279
imp 4280 89
imp 4272 4281
all 4282
imp 4283 89
all 4284
imp 204 368
imp 229 4286
all 4287
* 6 512
s 4289
* 4290 1
* 2527 17
s 4292
= 4291 4293
imp 4294 89
all 4295
imp 4296 89
imp 423 4297
all 4298
imp 4299 89
all 4300
imp 4301 89
imp 4288 4302
imp 359 4303
spec 442 17 1021
spec 4304 5 4305
mp 493 4306 1021
mp 500 4307 1021
+ 2840 112
= 5 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
imp 3494 4314
imp 4315 89
imp 699 2409
imp 683 4317
all 4318
all 4319
imp 4320 89
imp 4316 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
s 3633
* 427 364
+ 4328 17
* 4327 4329
+ 364 4330
= 4331 462
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
imp 460 4336
imp 4337 89
* 2870 112
s 4339
* 2869 519
+ 4341 127
* 4340 4342
+ 519 4343
= 4344 521
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
imp 518 4349
imp 4350 89
imp 528 4351
imp 511 4352
all 4353
all 4354
imp 4355 89
imp 4338 4356
imp 4357 89
s 308
* 302 127
+ 4360 5
* 4359 4361
+ 127 4362
spec 4324 4363 1021
= 25 427
imp 4365 89
all 4366
imp 4367 89
imp 121 3189
spec 175 5 1021
spec 4369 302 4370
= 128 427
imp 4372 89
all 4373
imp 4374 89
= 25 127
imp 4376 89
all 4377
imp 4378 89
= 113 364
imp 4380 89
all 4381
imp 4382 89
imp 2155 121
imp 4383 4384
= 128 17
imp 4386 89
all 4387
imp 4388 89
imp 108 635
imp 4389 4390
all 4391
spec 125 5 1021
spec 4392 112 4393
spec 4385 302 4394
mp 4379 4395 1021
* 51 127
+ 4397 1
= 4398 427
imp 4399 89
all 4400
imp 4401 89
= 128 4397
imp 4403 89
all 4404
imp 4405 89
* 51 364
= 717 4407
imp 4408 89
all 4409
imp 4410 89
+ 4407 1
= 4412 5
imp 4413 89
all 4414
imp 4415 89
imp 4416 2155
imp 4411 4417
= 1189 17
imp 4419 89
all 4420
imp 4421 89
imp 108 2166
imp 4422 4423
all 4424
* 51 112
spec 125 112 1021
spec 4425 4426 4427
spec 4418 302 4428
= 112 4426
imp 3287 2155
spec 110 112 1021
spec 4431 4426 4432
= 1 4397
spec 56 112 1021
refl 4426
law 4436
subst 4434 4426 112 4435 4437
mp 4430 4433 4438
mp 4406 4429 4439
= 128 127
imp 4441 89
all 4442
imp 4443 89
= 216 283
imp 4445 89
all 4446
imp 4447 89
= 216 561
imp 4449 89
all 4450
imp 4451 89
= 4412 568
imp 4453 89
all 4454
imp 4455 89
imp 2155 4456
imp 4452 4457
= 216 563
imp 4459 89
all 4460
imp 4461 89
* 51 17
+ 4463 1
= 4464 2099
imp 4465 89
all 4466
imp 4467 89
imp 108 4468
imp 4462 4469
all 4470
= 4464 148
imp 4472 89
all 4473
imp 4474 89
imp 108 4475
imp 493 4476
all 4477
all 4478
spec 157 51 1021
spec 4479 168 4480
spec 4471 112 4481
spec 4458 112 4482
spec 220 17 1021
mp 4448 4483 4484
spec 92 112 1021
mp 4444 4485 4486
mp 4402 4440 4487
mp 4375 4396 4488
mp 4368 4371 4489
mp 460 1021 4490
* 1 4361
+ 4492 127
* 4493 303
+ 4494 5
= 4363 4495
spec 4333 4493 1021
s 470
* 4498 4329
+ 364 4499
* 1 4329
+ 4501 364
* 4502 428
+ 4503 17
= 4500 4504
s 3495
* 2834 512
+ 4507 5
* 4506 4508
+ 512 4509
* 1 4508
+ 4511 512
* 4512 2835
+ 4513 5
= 4510 4514
all 4515
s 3518
* 2869 17
+ 4518 5
* 4517 4519
+ 17 4520
* 1 4519
+ 4522 17
* 4523 2870
+ 4524 5
= 4521 4525
all 4526
all 4527
spec 455 302 1021
spec 4528 127 4529
spec 4516 5 4530
spec 4505 1 4531
mp 4496 4497 4532
intro 4533
mp 4335 4491 4534
intro 4535
mp 4338 1021 4536
= 3573 4343
imp 4538 89
all 4539
imp 4540 89
= 690 2929
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 2927 4546
imp 4547 89
* 2923 1
= 4549 5
imp 4550 89
all 4551
imp 4552 89
+ 690 5
= 4554 2929
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
imp 2927 4559
imp 4560 89
imp 4553 4561
imp 4548 4562
+ 4507 112
* 4277 4564
* 561 690
s 4566
= 169 4567
imp 4568 89
all 4569
imp 4570 89
* 1 4567
+ 4572 17
= 750 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4571 4578
imp 4579 89
* 4567 1
= 4581 5
imp 4582 89
all 4583
imp 4584 89
+ 750 5
= 4586 4573
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
imp 4571 4591
imp 4592 89
imp 4585 4593
imp 4580 4594
all 4595
= 169 2564
imp 4597 89
all 4598
imp 4599 89
+ 2569 17
= 1070 4601
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
imp 4600 4606
imp 4607 89
* 2564 1
= 4609 5
imp 4610 89
all 4611
imp 4612 89
+ 1070 5
= 4614 4601
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
imp 4600 4619
imp 4620 89
imp 4613 4621
imp 4608 4622
all 4623
all 4624
= 835 462
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 460 4630
imp 4631 89
+ 835 5
= 4633 462
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 460 4638
imp 4639 89
imp 474 4640
imp 4632 4641
all 4642
all 4643
all 4644
spec 488 512 1021
spec 4645 364 4646
spec 4625 5 4647
spec 4596 1 4648
spec 4563 4565 4649
mp 528 4650 1021
= 3573 4340
imp 4652 89
all 4653
imp 4654 89
* 737 519
s 4656
* 4657 127
s 4658
= 4549 4659
imp 4660 89
all 4661
imp 4662 89
* 4659 5
= 4549 4664
imp 4665 89
all 4666
imp 4667 89
imp 4663 4668
= 4581 17
imp 4670 89
all 4671
imp 4672 89
= 4581 69
imp 4674 89
all 4675
imp 4676 89
imp 4673 4677
all 4678
spec 249 4274 1021
spec 4679 4277 4680
spec 4669 4564 4681
= 7 512
imp 4683 89
all 4684
imp 4685 89
* 6 519
s 4687
* 4688 1
= 4689 4659
imp 4690 89
all 4691
imp 4692 89
imp 4686 4693
spec 4694 5 1021
mp 511 4695 1021
mp 4655 4682 4696
mp 4541 4651 4697
intro 4698
intro 4699
gen 4700
gen 4701
mp 4355 4537 4702
intro 4703
mp 4358 4364 4704
intro 4705
mp 4326 1021 4706
intro 4707
gen 4708
mp 4285 4308 4709
intro 4710
dne 4711
intro 4712
intro 4713
intro 4714
gen 4715
gen 4716
gen 4717
gen 4718
mp 552 4268 4719
intro 4720
mp 460 1021 1021
intro 4722
intro 4723
mp 468 1021 4724
intro 4725
dne 4726
mp 460 1021 4727
mp 466 1021 1021
intro 4729
intro 4730
mp 468 1021 4731
intro 4732
dne 4733
+ 512 17
= 4735 4309
imp 4736 89
all 4737
imp 4738 89
= 3495 17
imp 4740 89
all 4741
+ 519 112
+ 2875 127
= 4743 4744
imp 4745 89
all 4746
imp 4747 89
* 8 2835
+ 4749 112
= 4735 4750
spec 4746 8 1021
* 18 2870
+ 4753 127
= 2463 4754
* 5 2835
+ 4756 112
= 1 519
refl 512
law 4759
subst 4758 512 4757 1021 4760
* 17 2870
+ 4762 127
+ 4763 1
= 4764 4754
= 1 112
* 2870 5
= 1 4767
refl 3495
law 4769
subst 4768 3495 17 1021 4770
refl 17
law 4772
subst 4766 17 3495 4771 4773
+ 4763 4767
= 4775 1
* 127 364
* 1 4777
* 1 364
* 5 4777
* 5 364
+ 4781 112
+ 4780 4782
+ 5 4783
+ 4779 4784
+ 4778 4785
+ 1 4786
= 1 4754
= 4754 1
+ 4780 4781
+ 5 4790
+ 4779 4791
+ 4778 4792
+ 1 4793
+ 4794 112
* 364 512
* 5 4796
* 5 512
* 17 4796
* 17 512
+ 4799 4800
+ 17 4801
+ 4798 4802
+ 4797 4803
+ 5 4804
+ 4805 127
= 4806 1
+ 4793 112
+ 1 4808
+ 4804 127
+ 5 4810
= 4811 8
= 4810 1
+ 4792 112
+ 4778 4814
+ 4803 127
+ 4797 4816
+ 4797 1
= 4817 4818
= 4816 1
+ 4791 112
+ 4779 4821
+ 4802 127
+ 4798 4823
+ 4798 1
= 4824 4825
= 4823 1
+ 4790 112
+ 5 4828
+ 4801 127
+ 17 4830
= 4831 25
+ 4801 1
+ 4800 1
+ 4799 4834
= 4833 4835
* 512 519
* 112 4837
+ 4838 5
+ 4839 1
+ 4838 8
= 4840 4841
all 4842
spec 23 4780 1021
spec 4843 4781 4844
spec 4836 112 4845
refl 4829
law 4847
subst 4832 4828 4783 4846 4848
+ 4802 1
+ 17 4833
= 4850 4851
+ 112 8
= 159 4853
all 4854
spec 23 5 1021
spec 4855 4790 4856
spec 4852 112 4857
subst 4827 4829 4784 4849 4858
refl 4822
law 4860
subst 4826 4821 4784 4859 4861
+ 4803 1
+ 4798 4850
= 4863 4864
* 17 519
+ 4866 5
+ 4867 1
+ 4866 8
= 4868 4869
all 4870
spec 23 4779 1021
spec 4871 4791 4872
spec 4865 112 4873
subst 4820 4822 4785 4862 4874
refl 4815
law 4876
subst 4819 4814 4785 4875 4877
+ 4804 1
+ 4797 4863
= 4879 4880
* 17 4837
+ 4882 5
+ 4883 1
+ 4882 8
= 4884 4885
all 4886
spec 23 4778 1021
spec 4887 4792 4888
spec 4881 112 4889
subst 4813 4815 4786 4878 4890
refl 4809
law 4892
subst 4812 4808 4786 4891 4893
+ 4805 1
+ 5 4879
= 4895 4896
spec 23 1 1021
spec 22 4793 4898
spec 4897 112 4899
subst 4807 4809 4787 4894 4900
= 4754 3670
= 4753 1
+ 4777 364
+ 51 4904
* 13 4905
+ 5 17
+ 4796 512
+ 51 4908
* 4907 4909
= 4910 1
+ 4778 4779
+ 1 4912
+ 4913 4791
+ 4797 4798
+ 5 4915
+ 4916 4802
= 4917 1
+ 4912 4791
+ 1 4919
+ 4915 4802
+ 5 4921
= 4922 8
+ 4915 1
+ 4797 4825
= 4924 4925
spec 4887 4779 4888
spec 4926 4791 4927
refl 4920
law 4929
subst 4923 4919 4793 4928 4930
+ 4916 1
+ 5 4924
= 4932 4933
spec 22 4912 4898
spec 4934 4791 4935
subst 4918 4920 4794 4931 4936
* 1 4905
* 5 4905
+ 4938 4939
* 5 4909
* 17 4909
+ 4941 4942
= 4943 1
+ 4913 4939
+ 4916 4942
= 4946 4932
= 4942 1
* 5 51
* 5 4904
+ 4949 4950
* 17 51
* 17 4908
+ 4952 4953
= 4954 1
+ 5 4950
+ 17 4953
= 4957 25
+ 4796 1
* 17 4959
+ 4799 70
= 4960 4961
* 112 8
+ 148 238
= 4963 4964
all 4965
spec 74 5 1021
spec 4966 4777 4967
spec 4962 364 4968
refl 4956
law 4970
subst 4958 4950 4790 4969 4971
+ 1 4953
= 4954 4973
spec 53 5 1021
refl 4951
law 4976
subst 4974 4949 5 4975 4977
subst 4955 4956 4791 4972 4978
* 17 216
+ 4952 70
= 4980 4981
spec 4966 51 4967
spec 4982 4904 4983
subst 4948 4951 4791 4979 4984
refl 4945
law 4986
subst 4947 4939 4791 4985 4987
+ 1 4942
= 4943 4989
= 4941 1
* 1 4904
+ 52 4992
* 5 4908
+ 4949 4994
= 4995 1
+ 1 4992
+ 5 4994
= 4998 8
* 5 4959
+ 4797 59
= 5000 5001
spec 74 1 1021
spec 73 4777 5003
spec 5002 364 5004
refl 4997
law 5006
subst 4999 4992 4912 5005 5007
+ 1 4994
= 4995 5009
spec 53 1 1021
refl 4993
law 5012
subst 5010 52 1 5011 5013
subst 4996 4997 4913 5008 5014
* 5 216
+ 4949 59
= 5016 5017
spec 73 51 5003
spec 5018 4904 5019
subst 4991 4993 4913 5015 5020
refl 4940
law 5022
subst 4990 4938 4913 5021 5023
subst 4944 4945 4914 4988 5024
* 4907 1
+ 59 70
= 5026 5027
spec 80 1 1021
spec 79 5 5029
spec 5028 4905 5030
subst 4911 4940 4914 5025 5031
subst 4911 4914 4794 4937 5032
* 13 2835
* 4907 2870
= 5035 5026
= 2870 1
+ 4904 51
+ 4908 51
= 5039 1
+ 51 364
+ 4777 5041
+ 4796 216
+ 51 4959
= 5043 5044
+ 4837 8
+ 4837 1
+ 5 5047
= 5046 5048
all 5049
spec 34 4777 1021
spec 5050 51 5051
spec 5045 364 5052
+ 4777 724
+ 4796 718
= 5055 4959
+ 1 512
= 1189 5057
spec 15 364 1021
spec 5058 51 5059
refl 5054
law 5061
subst 5056 724 5041 5060 5062
+ 4908 1
+ 4796 1189
= 5064 5065
+ 4837 5
+ 5067 1
= 5068 5046
all 5069
spec 23 4777 1021
spec 5070 364 5071
spec 5066 51 5072
subst 5040 5054 5042 5063 5073
subst 5040 5042 4905 5053 5074
s 4904
= 1 5039
+ 4904 0
s 5078
+ 4908 0
s 5080
= 5081 193
add0 4904
law 5083
refl 5079
law 5085
subst 5082 5078 4904 5084 5086
addS 4904 0
law 5088
subst 5040 5079 5076 5087 5089
refl 5038
law 5091
subst 5077 5038 5076 5090 5092
= 2870 193
= 2869 1
+ 51 127
* 5096 364
* 5041 512
= 5098 1
+ 364 4777
spec 5058 4777 5059
+ 4407 4777
* 51 512
+ 5103 4796
+ 1 4796
= 5104 5105
spec 56 364 1021
refl 5102
law 5108
subst 5106 4407 364 5107 5109
* 5041 1
* 364 1
+ 55 5112
= 5111 5113
+ 51 5
* 5115 1
+ 55 59
= 5116 5117
all 5118
spec 80 51 1021
spec 5119 127 5120
spec 5114 364 5121
subst 5099 5102 5100 5110 5122
subst 5099 5100 4904 5101 5123
* 1 512
= 2869 5125
= 563 1
= 717 3674
spec 15 127 1021
spec 5128 51 5129
= 1 724
= 724 1
+ 127 0
s 5133
+ 364 0
s 5135
= 5136 193
add0 127
law 5138
refl 5134
law 5140
subst 5137 5133 127 5139 5141
addS 127 0
law 5143
subst 5132 5134 561 5142 5144
refl 1902
law 5146
subst 5131 1902 561 5145 5147
subst 5127 1902 5096 5130 5148
refl 2834
law 5150
subst 5126 561 5096 5149 5151
subst 5095 5097 4904 5124 5152
refl 2835
law 5154
subst 5094 2834 4904 5153 5155
subst 5037 5076 5038 5093 5156
subst 5037 5038 4905 5075 5157
refl 5034
law 5159
subst 5036 2835 4905 5158 5160
= 4753 2875
spec 4250 1 4251
refl 4749
law 5164
subst 5162 8 13 5163 5165
subst 4903 5034 4906 5161 5166
subst 4903 4906 4794 5033 5167
refl 4750
law 5169
subst 4902 4749 4794 5168 5170
subst 4789 4795 4787 4901 5171
subst 4788 4750 4787 5172 5170
+ 4784 4913
+ 4800 127
+ 4799 5175
+ 17 5176
+ 5177 4916
= 5178 1
+ 4779 4783
+ 4778 5180
+ 1 5181
+ 5 5182
+ 4798 5176
+ 4797 5184
+ 5 5185
+ 17 5186
= 5187 1
+ 5 5181
+ 1 5189
+ 17 5185
+ 5 5191
= 5192 8
= 5191 1
+ 5 5180
+ 4778 5195
+ 17 5184
+ 4797 5197
= 5198 4818
+ 17 4825
+ 4798 25
= 5200 5201
+ 5 113
= 4853 5203
all 5204
spec 34 5 1021
spec 5205 4779 5206
spec 5202 4783 5207
refl 5196
law 5209
subst 5199 5195 4785 5208 5210
+ 17 4818
+ 4797 25
= 5212 5213
spec 5205 4778 5206
spec 5214 5180 5215
subst 5194 5196 4786 5211 5216
refl 5190
law 5218
subst 5193 5189 4786 5217 5219
spec 5205 1 5206
spec 32 5181 5221
subst 5188 5190 4787 5220 5222
+ 4783 4913
+ 5 5224
+ 5176 4916
+ 17 5226
= 5227 25
= 5226 1
+ 4779 4782
+ 4778 5230
+ 1 5231
+ 4780 5232
+ 4798 5175
+ 4797 5234
+ 5 5235
+ 4799 5236
= 5237 1
+ 4780 5231
+ 1 5239
+ 4799 5235
+ 5 5241
= 5242 8
= 5241 1
+ 4780 5230
+ 4778 5245
+ 4799 5234
+ 4797 5247
= 5248 4818
+ 4799 4825
+ 4799 1
+ 4798 5251
= 5250 5252
+ 4838 1
+ 5 5254
= 4841 5255
all 5256
spec 34 4780 1021
spec 5257 4779 5258
spec 5253 4782 5259
refl 5246
law 5261
subst 5249 5245 5180 5260 5262
+ 4799 4818
+ 4797 5251
= 5264 5265
spec 5257 4778 5258
spec 5266 5230 5267
subst 5244 5246 5181 5263 5268
refl 5240
law 5270
subst 5243 5239 5181 5269 5271
+ 4799 8
+ 5 5251
= 5273 5274
spec 5257 1 5258
spec 5275 5231 5276
subst 5238 5240 5182 5272 5277
+ 4782 4913
+ 4780 5279
+ 5175 4916
+ 4799 5281
= 5282 5251
= 5281 1
+ 4779 112
+ 4778 5285
+ 1 5286
+ 4781 5287
+ 4798 127
+ 4797 5289
+ 5 5290
+ 4800 5291
= 5292 1
+ 4781 5286
+ 1 5294
+ 4800 5290
+ 5 5296
= 5297 8
= 5296 1
+ 4781 5285
+ 4778 5300
+ 4800 5289
+ 4797 5302
= 5303 4818
+ 4800 4825
+ 4798 4834
= 5305 5306
* 112 519
+ 5308 8
+ 5308 1
+ 5 5310
= 5309 5311
all 5312
spec 34 4781 1021
spec 5313 4779 5314
spec 5307 112 5315
refl 5301
law 5317
subst 5304 5300 5230 5316 5318
+ 4800 4818
+ 4797 4834
= 5320 5321
spec 5313 4778 5314
spec 5322 5285 5323
subst 5299 5301 5231 5319 5324
refl 5295
law 5326
subst 5298 5294 5231 5325 5327
+ 4800 8
+ 5 4834
= 5329 5330
spec 5313 1 5314
spec 5331 5286 5332
subst 5293 5295 5232 5328 5333
+ 112 4913
+ 4781 5335
+ 127 4916
+ 4800 5337
= 5338 4834
= 5337 1
+ 112 4912
+ 1 5341
+ 127 4915
+ 5 5343
= 5344 8
= 5343 1
+ 112 4779
+ 4778 5347
+ 127 4798
+ 4797 5349
= 5350 4818
= 128 3670
spec 15 112 1021
spec 5352 4779 5353
refl 5348
law 5355
subst 5351 5347 5285 5354 5356
+ 127 4818
+ 4797 128
= 5358 5359
+ 364 8
+ 5 717
= 5361 5362
all 5363
spec 34 112 1021
spec 5364 4778 5365
spec 5360 4779 5366
subst 5346 5348 5286 5357 5367
refl 5342
law 5369
subst 5345 5341 5286 5368 5370
+ 127 8
+ 5 128
= 5372 5373
spec 5364 1 5365
spec 5374 4912 5375
subst 5340 5342 5287 5371 5376
refl 5336
law 5378
subst 5339 5335 5287 5377 5379
+ 5175 1
+ 4800 128
= 5381 5382
+ 5308 5
+ 5384 1
= 5385 5309
all 5386
spec 23 4781 1021
spec 5387 112 5388
spec 5383 4913 5389
subst 5284 5336 5288 5380 5390
subst 5284 5288 5232 5334 5391
refl 5280
law 5393
subst 5283 5279 5232 5392 5394
+ 5176 1
+ 4799 5381
= 5396 5397
spec 4843 4782 4844
spec 5398 4913 5399
subst 5229 5280 5233 5395 5400
subst 5229 5233 5182 5278 5401
refl 5225
law 5403
subst 5228 5224 5182 5402 5404
+ 5177 1
+ 17 5396
= 5406 5407
spec 4855 4783 4856
spec 5408 4913 5409
subst 5179 5225 5183 5405 5410
subst 5179 5183 4787 5223 5411
+ 4784 3495
+ 5177 4767
= 5414 5406
= 4767 1
* 4905 1
* 4909 5
= 5418 1
* 4904 1
+ 55 5420
* 4908 5
+ 754 5422
= 5423 1
+ 1 5420
+ 5 5422
= 5426 8
= 5422 1
* 4777 1
+ 5429 5112
* 4796 5
* 512 5
+ 5431 5432
= 5433 1
+ 4778 5112
+ 4797 5432
= 5436 4818
* 512 1
= 5438 5125
spec 66 364 1021
spec 5439 1 5440
refl 5435
law 5442
subst 5437 5112 4779 5441 5443
+ 1 5432
= 5433 5445
= 5431 1
* 127 4779
* 364 4798
= 5449 1
* 1 127
* 5451 364
* 4781 1
* 5 5112
= 5453 5454
spec 86 1 1021
spec 85 127 5456
spec 5455 364 5457
* 127 1
* 5459 364
* 364 5
* 5461 512
= 5462 5125
= 5112 4779
spec 66 127 1021
spec 5464 1 5465
refl 5460
law 5467
subst 5463 5459 5451 5466 5468
= 1 5462
* 5461 1
* 364 59
= 5471 5472
* 5432 1
* 512 59
= 5474 5475
all 5476
spec 86 127 1021
spec 5477 1 5478
spec 5473 364 5479
subst 5470 5460 5448 5480 5468
subst 5450 5460 5452 5469 5481
subst 5450 5452 4778 5458 5482
* 127 5112
* 364 5432
= 5485 5112
refl 5484
law 5487
subst 5486 5112 4779 5441 5488
* 4796 1
* 364 5438
= 5490 5491
spec 5477 364 5478
spec 5492 1 5493
subst 5447 5484 5448 5489 5494
subst 5447 5448 4778 5483 5495
refl 5430
law 5497
subst 5446 5429 4778 5496 5498
subst 5434 5435 4912 5444 5499
* 4908 1
+ 5490 5438
= 5501 5502
* 5067 1
* 4837 1
+ 5505 59
= 5504 5506
all 5507
spec 80 4777 1021
spec 5508 364 5509
spec 5503 1 5510
subst 5428 5430 4912 5500 5511
refl 5425
law 5513
subst 5427 5420 4912 5512 5514
+ 1 5422
= 5423 5516
spec 56 1 1021
refl 5421
law 5519
subst 5517 55 1 5518 5520
subst 5424 5425 4913 5515 5521
* 4909 1
+ 55 5501
= 5523 5524
spec 5119 4904 5120
spec 5525 1 5526
subst 5419 5421 4913 5522 5527
= 4767 64
subst 5529 2835 4905 5158 4770
subst 5416 5417 4913 5528 5530
refl 5413
law 5532
subst 5415 3495 4913 5531 5533
+ 1 4767
= 4775 5535
= 4763 1
= 4763 3670
= 4762 1
= 4762 70
refl 4756
law 5541
subst 5540 2835 4905 5158 5542
subst 5539 4939 4791 4985 5543
refl 4757
law 5545
subst 5538 4756 4791 5544 5546
subst 5537 4821 4784 4859 5547
+ 4757 3495
refl 5549
law 5550
subst 5536 4757 4784 5548 5551
subst 4776 5413 5174 5534 5552
subst 4776 5174 4787 5412 5553
subst 4776 4787 4750 5173 5554
subst 4765 3495 17 4774 5555
subst 4755 4757 512 4761 5556
mp 4751 4752 5557
intro 5558
mp 4748 1021 5559
intro 5560
gen 5561
mp 4742 1021 5562
intro 5563
dne 5564
mp 4739 1021 5565
intro 5566
gen 5567
mp 465 4734 5568
intro 5569
dne 5570
mp 479 4728 5571
intro 5572
intro 5573
intro 5574
gen 5575
gen 5576
gen 5577
gen 5578
gen 5579
mp 489 4721 5580
intro 5581
* 127 112
+ 5583 17
* 666 5584
+ 112 5585
= 5586 1
* 5 112
* 1 5588
* 1 1006
* 112 112
* 17 5591
* 1 5592
+ 17 1006
+ 5 5594
+ 5593 5595
+ 5590 5596
+ 5589 5597
+ 64 5598
* 5 5584
+ 5600 112
* 5601 561
+ 5602 17
= 1 5603
= 5603 1
+ 5593 5594
+ 5590 5606
+ 5589 5607
+ 64 5608
+ 5609 5
* 17 127
* 5 5611
* 5 1175
* 127 127
* 112 5614
* 5 5615
+ 112 1175
+ 5616 5617
+ 5613 5618
+ 5612 5619
+ 1406 5620
+ 5621 17
= 5622 1
+ 5608 5
+ 64 5624
+ 5620 17
+ 1406 5626
+ 1406 1
= 5627 5628
= 5626 1
+ 5607 5
+ 5589 5631
+ 5619 17
+ 5612 5633
+ 5612 1
= 5634 5635
= 5633 1
+ 5606 5
+ 5590 5638
+ 5618 17
+ 5613 5640
+ 5613 1
= 5641 5642
= 5640 1
+ 5594 5
+ 5593 5645
+ 5617 17
+ 5616 5647
+ 5616 1
= 5648 5649
= 5647 1
+ 5 1006
+ 17 5652
+ 112 25
+ 17 113
= 5654 5655
all 5374
spec 34 17 1021
spec 5657 5 5658
spec 5656 1006 5659
+ 1006 5
+ 17 5661
+ 1175 17
+ 112 5663
= 5664 113
+ 1175 1
+ 1 1175
= 5666 5667
spec 15 1006 1021
spec 5668 5 5669
refl 5662
law 5671
subst 5665 5661 5652 5670 5672
+ 5617 1
+ 112 5666
= 5674 5675
+ 2253 1
= 5677 5372
all 5678
spec 23 17 1021
spec 5679 1006 5680
spec 5676 5 5681
subst 5651 5662 5653 5673 5682
subst 5651 5653 5595 5660 5683
refl 5646
law 5685
subst 5650 5645 5595 5684 5686
+ 5618 1
+ 5616 5674
= 5688 5689
* 364 364
* 127 5691
* 17 5692
+ 5693 5
+ 5694 1
+ 5693 8
= 5695 5696
all 5697
spec 23 5593 1021
spec 5698 5594 5699
spec 5690 5 5700
subst 5644 5646 5596 5687 5701
refl 5639
law 5703
subst 5643 5638 5596 5702 5704
+ 5619 1
+ 5613 5688
= 5706 5707
* 17 4777
+ 5709 5
+ 5710 1
+ 5709 8
= 5711 5712
all 5713
spec 23 5590 1021
spec 5714 5606 5715
spec 5708 5 5716
subst 5637 5639 5597 5705 5717
refl 5632
law 5719
subst 5636 5631 5597 5718 5720
+ 5620 1
+ 5612 5706
= 5722 5723
* 112 364
* 17 5725
+ 5726 5
+ 5727 1
+ 5726 8
= 5728 5729
all 5730
spec 23 5589 1021
spec 5731 5607 5732
spec 5724 5 5733
subst 5630 5632 5598 5721 5734
refl 5625
law 5736
subst 5629 5624 5598 5735 5737
+ 5621 1
+ 1406 5722
= 5739 5740
+ 5661 1
+ 1006 8
= 5742 5743
all 5744
spec 23 64 1021
spec 5745 5608 5746
spec 5741 5 5747
subst 5623 5625 5599 5738 5748
= 5603 42
= 5602 1
+ 5590 17
+ 64 5752
+ 51 112
* 5753 5754
+ 5613 112
+ 1406 5756
* 5757 5096
= 5758 1
+ 64 5589
+ 5760 5607
+ 1406 5612
+ 5762 1
+ 1406 5635
= 5763 5764
spec 5745 5589 5746
spec 5765 5607 5766
* 64 5754
* 5752 5754
+ 5768 5769
* 1406 5096
* 5756 5096
+ 5771 5772
= 5773 1
+ 5760 5769
+ 5762 5772
= 5776 5763
= 5772 1
+ 5590 5593
+ 5779 5594
+ 5613 5616
+ 5781 1
+ 5613 5649
= 5782 5783
spec 5714 5593 5715
spec 5784 5594 5785
* 5590 5754
* 17 5754
+ 5787 5788
* 5613 5096
* 112 5096
+ 5790 5791
= 5792 1
+ 5779 5788
+ 5781 5791
= 5795 5782
= 5791 1
+ 4952 1006
* 112 51
+ 5799 1175
= 5800 5667
spec 53 17 1021
refl 5798
law 5803
subst 5801 4952 17 5802 5804
* 112 216
+ 5799 238
= 5806 5807
* 127 8
* 127 5
+ 5810 5459
= 5809 5811
all 5812
spec 74 17 1021
spec 5813 51 5814
spec 5808 112 5815
subst 5797 5798 5594 5805 5816
refl 5794
law 5818
subst 5796 5788 5594 5817 5819
+ 1 5791
= 5792 5821
= 5790 1
* 5590 51
* 5590 112
+ 5824 5825
* 5613 51
* 5613 127
+ 5827 5828
= 5829 1
+ 5590 5825
+ 5613 5828
= 5832 5642
= 5828 1
* 1006 112
* 1 5835
* 1175 127
* 5 5837
= 5838 59
* 1175 1
* 112 5459
= 5840 5841
* 5810 1
* 127 59
= 5843 5844
all 5845
spec 86 17 1021
spec 5846 112 5847
spec 5842 112 5848
refl 5836
law 5850
subst 5839 5835 5592 5849 5851
* 5613 1
* 5 5840
= 5853 5854
spec 85 1006 5456
spec 5855 112 5856
subst 5834 5836 5593 5852 5857
refl 5831
law 5859
subst 5833 5825 5593 5858 5860
+ 1 5828
= 5829 5862
spec 53 5590 1021
refl 5826
law 5865
subst 5863 5824 5590 5864 5866
subst 5830 5831 5779 5861 5867
* 5613 216
+ 5827 5853
= 5869 5870
* 5709 8
* 5709 5
* 5709 1
+ 5873 5874
= 5872 5875
all 5876
spec 74 5590 1021
spec 5877 51 5878
spec 5871 112 5879
subst 5823 5826 5779 5868 5880
refl 5789
law 5882
subst 5822 5787 5779 5881 5883
subst 5793 5794 5780 5820 5884
* 5756 1
+ 5853 238
= 5886 5887
* 5710 1
+ 5874 59
= 5889 5890
all 5891
spec 80 5590 1021
spec 5892 17 5893
spec 5888 5754 5894
subst 5778 5789 5780 5885 5895
subst 5778 5780 5607 5786 5896
refl 5775
law 5898
subst 5777 5769 5607 5897 5899
+ 1 5772
= 5773 5901
= 5771 1
* 64 51
* 64 112
+ 5904 5905
* 1406 51
* 1406 127
+ 5907 5908
= 5909 1
+ 64 5905
+ 1406 5908
= 5912 5628
* 1406 1
* 5 70
= 5914 5915
spec 85 5 5456
spec 5916 112 5917
refl 5911
law 5919
subst 5913 5905 5589 5918 5920
+ 1 5908
= 5909 5922
spec 53 64 1021
refl 5906
law 5925
subst 5923 5904 64 5924 5926
subst 5910 5911 5760 5921 5927
* 1406 216
+ 5907 5914
= 5929 5930
* 1006 8
* 1006 5
* 1006 1
+ 5933 5934
= 5932 5935
all 5936
spec 74 64 1021
spec 5937 51 5938
spec 5931 112 5939
subst 5903 5906 5760 5928 5940
refl 5770
law 5942
subst 5902 5768 5760 5941 5943
subst 5774 5775 5761 5900 5944
* 5757 1
+ 5914 5886
= 5946 5947
* 5661 1
+ 5934 59
= 5949 5950
all 5951
spec 80 64 1021
spec 5952 5752 5953
spec 5948 5754 5954
subst 5759 5770 5761 5945 5955
subst 5759 5761 5609 5767 5956
* 5753 283
* 5757 561
= 5959 5946
= 561 1
+ 112 51
spec 5352 51 5353
= 1 1902
= 1902 1
+ 112 0
s 5966
= 5134 193
add0 112
law 5969
refl 5967
law 5971
subst 5968 5966 112 5970 5972
addS 112 0
law 5974
subst 5965 5967 283 5973 5975
refl 5962
law 5977
subst 5964 5962 283 5976 5978
subst 5961 5962 5754 5963 5979
refl 5958
law 5981
subst 5960 283 5754 5980 5982
* 1 561
= 5602 5984
= 5601 1
+ 64 5590
+ 5987 17
+ 1406 5613
+ 5989 1
+ 1406 5642
= 5990 5991
spec 5745 5590 5746
spec 5992 17 5993
= 5601 2463
= 5600 1
* 1 5652
* 5 25
+ 1406 59
= 5998 5999
spec 73 5 5003
spec 6000 1006 6001
= 5600 59
= 5584 1
= 5584 42
= 5459 5451
spec 66 112 1021
spec 6006 17 6007
refl 445
law 6009
subst 6005 348 1006 6008 6010
subst 6004 5661 5652 5670 6011
refl 448
law 6013
subst 6003 445 5652 6012 6014
subst 5996 5997 5987 6002 6015
refl 449
law 6017
subst 5995 448 5987 6016 6018
subst 5986 5988 5753 5994 6019
refl 450
law 6021
subst 5985 449 5753 6020 6022
subst 5751 5958 5755 5983 6023
subst 5751 5755 5609 5957 6024
refl 451
law 6026
subst 5750 450 5609 6025 6027
subst 5605 5610 5599 5749 6028
subst 5604 451 5599 6029 6027
+ 5593 5652
+ 5590 6031
+ 5589 6032
+ 64 6033
+ 17 6034
+ 17 1175
+ 5616 6036
+ 5613 6037
+ 5612 6038
+ 1406 6039
+ 112 6040
= 6041 1
+ 17 6033
+ 64 6043
+ 112 6039
+ 1406 6045
= 6046 5628
= 6045 1
+ 17 6032
+ 5589 6049
+ 112 6038
+ 5612 6051
= 6052 5635
= 6051 1
+ 17 6031
+ 5590 6055
+ 112 6037
+ 5613 6057
= 6058 5642
= 6057 1
+ 5593 5653
+ 112 6036
+ 5616 6062
= 6063 5649
refl 6061
law 6065
subst 6064 5653 5595 5660 6066
+ 112 5649
+ 5616 113
= 6068 6069
spec 5657 5593 5658
spec 6070 5652 6071
subst 6060 6061 5596 6067 6072
refl 6056
law 6074
subst 6059 6055 5596 6073 6075
+ 112 5642
+ 5613 113
= 6077 6078
spec 5657 5590 5658
spec 6079 6031 6080
subst 6054 6056 5597 6076 6081
refl 6050
law 6083
subst 6053 6049 5597 6082 6084
+ 112 5635
+ 5612 113
= 6086 6087
spec 5657 5589 5658
spec 6088 6032 6089
subst 6048 6050 5598 6085 6090
refl 6044
law 6092
subst 6047 6043 5598 6091 6093
+ 112 5628
+ 1406 113
= 6095 6096
spec 5657 64 5658
spec 6097 6033 6098
subst 6042 6044 5599 6094 6099
= 5586 113
= 5585 1
* 1 112
+ 1 6103
+ 51 6104
* 6105 5652
* 5 127
+ 5 6107
+ 51 6108
* 6109 6036
= 6110 1
+ 5589 5779
+ 64 6112
+ 5652 6113
+ 5612 5781
+ 1406 6115
+ 6036 6116
= 6117 1
+ 5593 1006
+ 5590 6119
+ 5589 6120
+ 64 6121
+ 5 6122
+ 5616 1175
+ 5613 6124
+ 5612 6125
+ 1406 6126
+ 17 6127
= 6128 1
+ 5 6121
+ 64 6130
+ 17 6126
+ 1406 6132
= 6133 5628
= 6132 1
+ 5 6120
+ 5589 6136
+ 17 6125
+ 5612 6138
= 6139 5635
= 6138 1
+ 5 6119
+ 5590 6142
+ 17 6124
+ 5613 6144
= 6145 5642
+ 17 5649
+ 5616 25
= 6147 6148
spec 5205 5593 5206
spec 6149 1006 6150
refl 6143
law 6152
subst 6146 6142 6031 6151 6153
+ 17 5642
+ 5613 25
= 6155 6156
spec 5205 5590 5206
spec 6157 6119 6158
subst 6141 6143 6032 6154 6159
refl 6137
law 6161
subst 6140 6136 6032 6160 6162
+ 17 5635
+ 5612 25
= 6164 6165
spec 5205 5589 5206
spec 6166 6120 6167
subst 6135 6137 6033 6163 6168
refl 6131
law 6170
subst 6134 6130 6033 6169 6171
+ 17 5628
+ 1406 25
= 6173 6174
spec 5205 64 5206
spec 6175 6121 6176
subst 6129 6131 6034 6172 6177
+ 1006 6113
+ 5 6179
+ 1175 6116
+ 17 6181
= 6182 25
= 6181 1
+ 1006 6112
+ 64 6185
+ 1175 6115
+ 1406 6187
= 6188 5628
= 6187 1
+ 1006 5779
+ 5589 6191
+ 1175 5781
+ 5612 6193
= 6194 5635
= 6193 1
+ 1006 5593
+ 5590 6197
+ 1175 5616
+ 5613 6199
= 6200 5642
spec 5668 5593 5669
refl 6198
law 6203
subst 6201 6197 6119 6202 6204
+ 1175 5642
+ 5613 5666
= 6206 6207
+ 4777 8
+ 4777 1
+ 5 6210
= 6209 6211
all 6212
spec 34 1006 1021
spec 6213 5590 6214
spec 6208 5593 6215
subst 6196 6198 6120 6205 6216
refl 6192
law 6218
subst 6195 6191 6120 6217 6219
+ 1175 5635
+ 5612 5666
= 6221 6222
spec 6213 5589 6214
spec 6223 5779 6224
subst 6190 6192 6121 6220 6225
refl 6186
law 6227
subst 6189 6185 6121 6226 6228
+ 1175 5628
+ 1406 5666
= 6230 6231
spec 6213 64 6214
spec 6232 6112 6233
subst 6184 6186 6122 6229 6234
refl 6180
law 6236
subst 6183 6179 6122 6235 6237
+ 6036 1
+ 17 5666
= 6239 6240
spec 4855 1006 4856
spec 6241 6113 6242
subst 6118 6180 6123 6238 6243
subst 6118 6123 6034 6178 6244
* 51 5652
* 6104 5652
+ 6246 6247
* 51 6036
* 6108 6036
+ 6249 6250
= 6251 1
+ 5652 6247
+ 6036 6250
= 6254 6239
= 6250 1
+ 5589 5593
+ 5987 6257
+ 5612 5616
+ 5989 6259
= 6260 1
+ 5590 6257
+ 64 6262
+ 5613 6259
+ 1406 6264
= 6265 5628
+ 5613 5635
+ 5612 5642
= 6267 6268
+ 5709 1
+ 5 6270
= 5712 6271
all 6272
spec 34 5590 1021
spec 6273 5589 6274
spec 6269 5593 6275
refl 6263
law 6277
subst 6266 6262 6112 6276 6278
spec 5992 6257 5993
subst 6261 6263 6113 6279 6280
* 6103 5652
+ 5997 6282
* 5 6036
* 6107 6036
+ 6284 6285
= 6286 1
+ 5987 6282
+ 5989 6285
= 6289 5990
= 6285 1
* 6103 5
* 6103 1006
+ 6292 6293
* 6107 17
* 6107 1175
+ 6295 6296
= 6297 1
+ 5589 6293
+ 5612 6296
= 6300 5635
= 6296 1
* 112 1006
* 1 6303
* 127 1175
* 5 6305
= 6306 59
= 6305 1
* 348 112
* 5583 127
= 6310 5451
refl 6309
law 6312
subst 6311 348 1006 6008 6313
= 1 6310
* 5583 1
* 127 238
= 6316 6317
all 5473
spec 86 112 1021
spec 6319 17 6320
spec 6318 112 6321
subst 6315 6309 6303 6322 6313
subst 6308 6309 5835 6314 6323
subst 6308 5835 5592 5849 6324
refl 6304
law 6326
subst 6307 6303 5592 6325 6327
* 6107 1
* 5 5459
= 6329 6330
spec 85 112 5456
spec 6331 1006 6332
subst 6302 6304 5593 6328 6333
refl 6299
law 6335
subst 6301 6293 5593 6334 6336
+ 1 6296
= 6297 6338
= 6295 1
* 1 148
* 5 146
= 6342 59
spec 6006 5 6007
refl 6341
law 6345
subst 6343 148 5588 6344 6346
spec 6331 5 6332
subst 6340 6341 5589 6347 6348
refl 6294
law 6350
subst 6339 6292 5589 6349 6351
subst 6298 6299 6257 6337 6352
* 6107 25
+ 6295 6329
= 6354 6355
* 17 364
* 6357 8
* 6357 5
* 6357 1
+ 6359 6360
= 6358 6361
all 6362
spec 74 6103 1021
spec 6363 5 6364
spec 6356 1006 6365
subst 6291 6294 6257 6353 6366
refl 6288
law 6368
subst 6290 6282 6257 6367 6369
+ 1 6285
= 6286 6371
refl 6283
law 6373
subst 6372 5997 5987 6002 6374
subst 6287 6288 6258 6370 6375
* 6108 1
+ 59 6329
= 6377 6378
spec 79 6103 5029
spec 6379 5652 6380
subst 6256 6283 6258 6376 6381
subst 6256 6258 6113 6281 6382
refl 6253
law 6384
subst 6255 6247 6113 6383 6385
+ 1 6250
= 6251 6387
= 6249 1
* 51 1006
+ 754 6390
* 51 1175
+ 4463 6392
= 6393 1
+ 5 6390
+ 17 6392
= 6396 25
spec 56 1006 1021
refl 6395
law 6399
subst 6397 6390 1006 6398 6400
+ 1 6392
= 6393 6402
spec 56 5 1021
refl 6391
law 6405
subst 6403 754 5 6404 6406
subst 6394 6395 5652 6401 6407
* 51 25
+ 4463 55
= 6409 6410
* 51 8
+ 754 55
= 6412 6413
all 6414
spec 74 51 1021
spec 6415 5 6416
spec 6411 1006 6417
subst 6389 6391 5652 6408 6418
refl 6248
law 6420
subst 6388 6246 5652 6419 6421
subst 6252 6253 6114 6386 6422
* 6109 1
+ 55 6377
= 6424 6425
spec 5119 6104 5120
spec 6426 5652 6427
subst 6111 6248 6114 6423 6428
subst 6111 6114 6034 6245 6429
* 6105 445
* 6109 5584
= 6432 6424
refl 6431
law 6434
subst 6433 445 5652 6012 6435
* 1 5584
= 5585 6437
= 666 1
+ 6104 51
+ 6108 51
= 6441 1
+ 51 6103
+ 1 6443
+ 5 216
+ 51 8
= 6445 6446
spec 34 1 1021
spec 33 51 6448
spec 6447 6103 6449
+ 6103 51
+ 1 6451
+ 6107 51
+ 5 6453
= 6454 8
+ 6107 1
+ 1 6107
= 6456 6457
spec 15 6103 1021
spec 6458 51 6459
refl 6452
law 6461
subst 6455 6451 6443 6460 6462
+ 6108 1
+ 5 6456
= 6464 6465
spec 22 6103 4898
spec 6466 51 6467
subst 6442 6452 6444 6463 6468
subst 6442 6444 6105 6450 6469
s 6104
= 1 6441
+ 6104 0
s 6473
+ 6108 0
s 6475
= 6476 193
add0 6104
law 6478
refl 6474
law 6480
subst 6477 6473 6104 6479 6481
addS 6104 0
law 6483
subst 6442 6474 6471 6482 6484
refl 6440
law 6486
subst 6472 6440 6471 6485 6487
= 666 193
= 568 1
* 5754 1
* 5096 5
= 6492 1
+ 55 238
+ 754 5810
= 6495 1
+ 1 238
+ 5 5810
= 6498 8
spec 6006 1 6007
refl 6497
law 6501
subst 6499 238 6103 6500 6502
+ 1 5810
= 6495 6504
refl 6494
law 6506
subst 6505 55 1 5518 6507
subst 6496 6497 6104 6503 6508
* 5096 1
+ 55 5459
= 6510 6511
spec 5119 112 5120
spec 6512 1 6513
subst 6493 6494 6104 6509 6514
= 568 64
refl 288
law 6517
subst 6516 283 5754 5980 6518
subst 6490 6491 6104 6515 6519
refl 444
law 6521
subst 6489 288 6104 6520 6522
subst 6439 6471 6440 6488 6523
subst 6439 6440 6105 6470 6524
refl 446
law 6526
subst 6438 444 6105 6525 6527
subst 6102 6431 6106 6436 6528
subst 6102 6106 6034 6430 6529
refl 447
law 6531
subst 6101 446 6034 6530 6532
subst 5587 6035 5599 6100 6533
subst 5587 5599 451 6030 6534
gen 6535
gen 6536
gen 6537
gen 6538
mp 456 5582 6539
intro 6540
imp 423 4281
all 6542
imp 6543 89
all 6544
imp 6545 89
imp 204 6546
all 6547
spec 6547 1 1021
spec 92 1 1021
mp 92 6549 6550
intro 6551
imp 287 4281
all 6553
imp 6554 89
all 6555
imp 6556 89
imp 379 6557
imp 6547 6558
all 6559
= 7 0
imp 6561 89
all 6562
imp 6563 89
imp 6564 434
all 6565
imp 6566 89
all 6567
imp 6568 89
imp 97 6569
ind 6547
* 6 112
s 6572
* 6573 1
* 303 0
s 6575
= 6574 6576
imp 6577 89
all 6578
imp 6579 89
imp 6564 6580
all 6581
spec 6567 0 1021
spec 181 1 1021
imp 97 186
imp 2714 6585
= 665 17
imp 6587 89
all 6588
imp 6589 89
imp 108 2754
imp 6590 6591
all 6592
spec 125 193 1021
spec 6593 0 6594
spec 6586 1 6595
mp 6564 6596 1021
spec 97 1 1021
mp 97 6597 6598
mp 180 6584 6599
intro 6600
dne 6601
intro 6602
gen 6603
mp 6582 6583 6604
intro 6605
intro 6606
mp 6570 6571 6607
spec 3454 5 3455
mp 102 6609 3457
mp 379 6610 1021
mp 204 1021 6611
= 7 561
imp 6613 89
all 6614
imp 6615 89
* 2870 17
s 6617
= 4291 6618
imp 6619 89
all 6620
imp 6621 89
imp 6616 6622
all 6623
imp 6624 89
all 6625
imp 6626 89
* 384 5
= 6628 4506
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
all 6633
= 169 112
imp 6635 89
all 6636
imp 6637 89
= 113 112
imp 6639 89
all 6640
imp 6641 89
* 514 5
= 6643 4517
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 4272 6650
imp 4444 6651
imp 2868 6652
imp 2861 6653
imp 2341 2918
imp 229 6655
all 6656
* 685 5
s 4549
= 6658 6659
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 379 6666
imp 3007 6667
imp 6657 6668
imp 2914 6669
all 6670
= 216 519
imp 6672 89
all 6673
imp 6674 89
= 59 690
imp 6676 89
all 6677
imp 6678 89
imp 363 6679
imp 229 6680
all 6681
* 2119 5
* 3099 1
s 6684
= 6683 6685
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 379 6692
imp 375 6693
imp 6682 6694
imp 6675 6695
all 6696
all 6697
spec 400 112 1021
spec 6698 17 6699
spec 6671 17 6700
spec 6654 5 6701
mp 359 6702 1021
mp 371 6703 1021
spec 92 17 1021
mp 6642 6704 6705
mp 6638 6706 1021
= 7 563
imp 6708 89
all 6709
imp 6710 89
* 4657 17
s 6712
= 4689 6713
imp 6714 89
all 6715
imp 6716 89
imp 6711 6717
all 6718
imp 6719 89
all 6720
imp 6721 89
= 7 737
imp 6723 89
all 6724
imp 6725 89
* 3200 1
* 3234 17
s 6728
= 6727 6729
imp 6730 89
all 6731
imp 6732 89
imp 6726 6733
all 6734
imp 6735 89
all 6736
imp 6737 89
* 127 6713
+ 6739 17
* 4657 6740
s 6741
= 4689 6742
imp 6743 89
all 6744
imp 6745 89
imp 6711 6746
all 6747
* 17 4506
+ 6749 1
spec 6736 6750 1021
* 2119 1
= 6752 5
imp 6753 89
all 6754
imp 6755 89
s 4767
* 4340 6757
* 112 6757
+ 6759 5
* 2870 6760
s 6761
= 1 6742
* 4657 1
s 6764
* 127 6765
+ 6766 1
* 4657 6767
s 6768
* 4659 6765
= 6769 6770
* 3234 1
s 6772
* 5 6773
+ 6774 1
* 3234 6775
s 6776
* 3234 5
s 6778
* 6779 6773
= 6777 6780
all 6781
spec 411 2870 1021
spec 6782 112 6783
spec 6771 5 6784
refl 6762
law 6786
subst 6763 6762 6758 6785 6787
= 1 127
imp 6789 89
* 4659 6713
= 4689 6791
imp 6792 89
all 6793
imp 6794 89
* 3234 364
s 6796
= 6752 6797
imp 6798 89
all 6799
imp 6800 89
* 6797 5
= 6752 6802
imp 6803 89
all 6804
imp 6805 89
imp 6801 6806
= 4609 17
imp 6808 89
all 6809
imp 6810 89
= 4609 69
imp 6812 89
all 6813
imp 6814 89
imp 6811 6815
all 6816
* 193 512
s 6818
spec 249 6819 1021
spec 6817 4340 6820
spec 6807 6757 6821
= 7 364
imp 6823 89
all 6824
imp 6825 89
= 6727 6797
imp 6827 89
all 6828
imp 6829 89
imp 4686 6830
spec 6831 1 1021
spec 209 127 4224
spec 252 1 1021
spec 251 127 6834
mp 6711 6835 1021
mp 2159 6833 6836
mp 6790 6837 1021
mp 6826 6832 6838
mp 4693 6822 6839
mp 6795 1021 6840
intro 6841
* 3234 112
s 6843
* 6797 6844
= 6727 6845
imp 6846 89
all 6847
imp 6848 89
subst 3690 1 127 1021 3812
* 737 690
s 6851
* 6852 1
= 6853 5
imp 6854 89
all 6855
imp 6856 89
* 6757 4340
= 1 6791
* 4659 1
* 1 4659
= 6860 6861
spec 66 4340 1021
spec 6862 6757 6863
refl 6758
law 6865
subst 6859 6758 6858 6864 6866
* 563 519
s 6868
* 6869 1
= 6870 6713
imp 6871 89
all 6872
imp 6873 89
= 6853 6844
imp 6875 89
all 6876
imp 6877 89
* 6844 5
= 6853 6879
imp 6880 89
all 6881
imp 6882 89
imp 6878 6883
* 935 750
s 6885
* 6886 1
= 6887 17
imp 6888 89
all 6889
imp 6890 89
= 6887 69
imp 6892 89
all 6893
imp 6894 89
imp 6891 6895
all 6896
* 561 512
s 6898
spec 249 6899 1021
spec 6897 6757 6900
spec 6884 4340 6901
* 6899 17
= 6903 6757
spec 6872 17 1021
mp 6904 6905 1021
intro 6906
mp 6874 6902 6907
subst 6857 6858 6758 6867 6908
subst 6849 127 1 6850 6909
mp 6795 1021 6910
intro 6911
mp 6790 6842 6912
intro 6913
dne 6914
subst 6756 6758 6762 6788 6915
intro 6916
gen 6917
mp 6748 6751 6918
intro 6919
mp 6738 1021 6920
intro 6921
gen 6922
mp 6631 1021 6923
intro 6924
dne 6925
mp 6722 1021 6926
intro 6927
gen 6928
mp 6634 6707 6929
intro 6930
dne 6931
mp 6627 1021 6932
intro 6933
gen 6934
mp 6545 6612 6935
intro 6936
dne 6937
intro 6938
intro 6939
gen 6940
mp 6560 6608 6941
mp 6548 6552 6942
intro 6943
intro 6944
gen 6945
gen 6946
mp 443 6541 6947
intro 6948
s 148
* 17 6950
+ 6951 5
* 112 6952
s 6953
= 6954 1
* 17 17
* 5 6956
* 1 6957
* 1 17
+ 6959 1406
+ 6958 6960
+ 51 6961
s 348
* 6963 6950
= 1 6964
= 6964 1
+ 51 1406
+ 51 6959
* 6967 6968
+ 51 1006
+ 51 5588
* 6970 6971
= 6972 1
+ 6958 1406
+ 6968 6974
* 5 5592
+ 6976 1006
+ 6971 6977
= 6978 1
+ 6959 6974
+ 51 6980
+ 5588 6977
+ 51 6982
= 6983 216
+ 6976 1
+ 5588 6985
+ 5588 1
+ 6976 6987
= 6986 6988
+ 5611 8
+ 5611 1
+ 5 6991
= 6990 6992
all 6993
spec 34 6959 1021
spec 6994 6958 6995
spec 6989 1406 6996
refl 6981
law 6998
subst 6984 6980 6961 6997 6999
+ 6971 1
+ 51 6987
= 7001 7002
+ 5115 1
= 7004 6446
all 7005
spec 23 51 1021
spec 7006 6959 7007
spec 7003 6974 7008
subst 6979 6981 6962 7000 7009
* 51 6968
* 1406 6968
+ 7011 7012
* 51 6971
* 1006 6971
+ 7014 7015
= 7016 1
+ 6968 7012
+ 6971 7015
= 7019 7001
= 7015 1
+ 1406 6958
+ 1006 1
+ 1 1006
= 7023 7024
spec 15 1406 1021
spec 7025 6958 7026
* 1406 6959
+ 5907 7028
* 1006 51
* 1006 5588
+ 7030 7031
= 7032 1
+ 1406 7028
+ 1006 7031
= 7035 7023
= 7031 1
* 1 6956
* 5 7038
* 5 5591
* 17 7040
= 7041 1
* 64 6956
spec 5916 6956 5917
* 59 6956
* 69 5591
* 1 5591
= 7046 7047
= 70 6959
spec 66 5 1021
spec 7049 1 7050
refl 7045
law 7052
subst 7048 59 64 7051 7053
= 1 7046
* 148 1
* 112 59
= 7056 7057
all 7058
spec 86 5 1021
spec 7059 1 7060
spec 84 6956 7061
subst 7055 7045 7039 7062 7053
subst 7042 7045 7043 7054 7063
subst 7042 7043 6958 7044 7064
* 17 6959
* 5 7066
* 112 5588
* 17 7068
= 7069 70
= 7068 1
* 6959 17
* 5588 1
* 5 238
= 7073 7074
spec 85 17 5456
spec 7075 17 7076
* 70 17
* 148 112
= 7079 6103
= 238 6103
spec 66 17 1021
spec 7081 1 7082
refl 7078
law 7084
subst 7080 70 6959 7083 7085
= 1 7079
spec 5846 1 5847
spec 7058 17 7088
subst 7087 7078 7066 7089 7085
subst 7071 7078 7072 7086 7090
subst 7071 7072 7038 7077 7091
refl 7067
law 7093
subst 7070 7066 7038 7092 7094
* 17 238
= 5934 7096
spec 7059 17 7060
spec 7097 6959 7098
subst 7037 7067 7039 7095 7099
subst 7037 7039 6958 7065 7100
refl 7034
law 7102
subst 7036 7028 6958 7101 7103
+ 1 7031
= 7032 7105
spec 53 1406 1021
refl 7029
law 7108
subst 7106 5907 1406 7107 7109
subst 7033 7034 7022 7104 7110
* 1006 216
+ 7030 5934
= 7112 7113
* 1175 8
* 1175 5
+ 7116 5840
= 7115 7117
all 7118
spec 74 1406 1021
spec 7119 51 7120
spec 7114 6959 7121
subst 7021 7029 7022 7111 7122
subst 7021 7022 6974 7027 7123
refl 7018
law 7125
subst 7020 7012 6974 7124 7126
+ 1 7015
= 7016 7128
= 7014 1
* 51 51
* 51 6959
+ 7131 7132
* 51 5588
+ 7131 7134
= 7135 1
+ 51 7132
+ 51 7134
= 7138 216
spec 56 6959 1021
refl 7137
law 7141
subst 7139 7132 6959 7140 7142
+ 1 7134
= 7135 7144
spec 56 51 1021
refl 7133
law 7147
subst 7145 7131 51 7146 7148
subst 7136 7137 6968 7143 7149
* 51 216
+ 7131 55
= 7151 7152
spec 6415 51 6416
spec 7153 6959 7154
subst 7130 7133 6968 7150 7155
refl 7013
law 7157
subst 7129 7011 6968 7156 7158
subst 7017 7018 6975 7127 7159
* 6970 1
+ 55 5934
= 7161 7162
spec 5119 1406 5120
spec 7163 6968 7164
subst 6973 7013 6975 7160 7165
subst 6973 6975 6962 7010 7166
* 6967 402
* 6970 6950
= 7169 7161
= 6950 1
+ 6959 51
+ 1 5588
= 6987 7173
spec 15 6959 1021
spec 7174 51 7175
s 6959
+ 5588 51
= 1 7178
= 7178 1
+ 6959 0
s 7181
+ 5588 0
s 7183
= 7184 193
add0 6959
law 7186
refl 7182
law 7188
subst 7185 7181 6959 7187 7189
addS 6959 0
law 7191
subst 7180 7182 7177 7190 7192
refl 7172
law 7194
subst 7179 7172 7177 7193 7195
= 6950 193
refl 402
law 7198
subst 7197 70 6959 7083 7199
subst 7171 7177 7172 7196 7200
subst 7171 7172 6968 7176 7201
refl 7168
law 7203
subst 7170 402 6968 7202 7204
* 1 6950
= 6964 7206
= 6963 1
+ 1406 51
spec 7025 51 7026
s 1406
+ 1006 51
= 1 7212
= 7212 1
+ 1406 0
s 7215
+ 1006 0
s 7217
= 7218 193
add0 1406
law 7220
refl 7216
law 7222
subst 7219 7215 1406 7221 7223
addS 1406 0
law 7225
subst 7214 7216 7211 7224 7226
refl 7209
law 7228
subst 7213 7209 7211 7227 7229
= 6963 193
spec 7081 5 7082
refl 407
law 7233
subst 7231 69 1406 7232 7234
subst 7208 7211 7209 7230 7235
subst 7208 7209 6967 7210 7236
refl 408
law 7238
subst 7207 407 6967 7237 7239
subst 6966 7168 6969 7205 7240
subst 6966 6969 6962 7167 7241
subst 6965 408 6962 7242 7239
+ 6961 51
+ 5588 1006
+ 6976 7245
+ 7246 51
= 7247 1
+ 51 6960
+ 6958 7249
+ 6976 216
+ 51 6985
= 7251 7252
* 17 5615
+ 7254 8
+ 7254 1
+ 5 7256
= 7255 7257
all 7258
spec 34 6958 1021
spec 7259 51 7260
spec 7253 6960 7261
+ 6960 51
+ 6958 7263
+ 7245 51
+ 6976 7265
= 7266 6985
= 7265 1
+ 6959 6967
+ 5588 216
= 7270 7002
spec 6994 51 6995
spec 7271 1406 7272
+ 6959 7209
+ 5588 7212
= 7275 6987
refl 7274
law 7277
subst 7276 7209 6967 7210 7278
+ 7245 1
+ 5588 7023
= 7280 7281
+ 5611 5
+ 7283 1
= 7284 6990
all 7285
spec 23 6959 1021
spec 7286 1406 7287
spec 7282 51 7288
subst 7268 7274 7269 7279 7289
subst 7268 7269 7249 7273 7290
refl 7264
law 7292
subst 7267 7263 7249 7291 7293
+ 7246 1
+ 6976 7280
= 7295 7296
+ 7254 5
+ 7298 1
= 7299 7255
all 7300
spec 23 6958 1021
spec 7301 6960 7302
spec 7297 51 7303
subst 7248 7264 7250 7294 7304
subst 7248 7250 6962 7262 7305
s 6961
= 1 7247
+ 6961 0
s 7309
+ 7246 0
s 7311
= 7312 193
add0 6961
law 7314
refl 7310
law 7316
subst 7313 7309 6961 7315 7317
addS 6961 0
law 7319
subst 7248 7310 7307 7318 7320
refl 7244
law 7322
subst 7308 7244 7307 7321 7323
= 6954 193
= 6953 1
* 1 1406
+ 7327 5
+ 1 7328
* 17 7329
* 5 1006
+ 7331 17
+ 5 7332
* 112 7333
= 7334 1
* 17 7328
+ 70 7336
* 112 7332
+ 148 7338
= 7339 1
+ 6959 7336
+ 5588 7338
= 7342 6987
= 7338 1
* 17 7327
+ 7345 69
* 112 7331
+ 7347 348
= 7348 1
+ 6958 69
+ 6976 348
= 7351 6985
refl 7350
law 7353
subst 7352 69 1406 7232 7354
+ 1 348
= 7348 7356
= 7347 1
* 17 1406
* 1 7359
* 5 6303
= 7361 59
= 6303 1
* 1406 17
spec 7097 17 7098
* 69 17
= 6309 6103
refl 7366
law 7368
subst 7367 69 1406 7232 7369
= 1 6309
* 348 1
* 112 70
= 7372 7373
spec 5846 5 5847
spec 7374 17 7375
subst 7371 7366 7359 7376 7369
subst 7363 7366 7364 7370 7377
subst 7363 7364 6957 7365 7378
refl 7360
law 7380
subst 7362 7359 6957 7379 7381
* 6959 1406
spec 7075 1406 7076
* 70 1406
* 148 1006
= 7386 5590
refl 7385
law 7388
subst 7387 70 6959 7083 7389
= 1 7386
spec 7058 1406 7088
subst 7391 7385 7345 7392 7389
subst 7358 7385 7383 7390 7393
subst 7358 7383 7360 7384 7394
subst 7358 7360 6958 7382 7395
refl 7346
law 7397
subst 7357 7345 6958 7396 7398
subst 7349 7350 6974 7355 7399
+ 7331 1
* 112 7401
+ 7347 238
= 7402 7403
spec 5813 7327 5814
spec 7404 5 7405
subst 7344 7346 6974 7400 7406
refl 7341
law 7408
subst 7343 7336 6974 7407 7409
+ 1 7338
= 7339 7411
refl 7337
law 7413
subst 7412 70 6959 7083 7414
subst 7340 7341 6980 7410 7415
spec 5813 1 5814
spec 4965 7328 7417
subst 7335 7337 6980 7416 7418
subst 7335 6980 6961 6997 7419
= 6953 238
= 6952 1
+ 7328 1
+ 7332 5
= 7424 1
+ 7327 13
+ 7331 8
+ 5 7401
= 7427 7428
* 17 1175
+ 7430 8
+ 7430 1
+ 5 7432
= 7431 7433
all 7434
spec 34 7327 1021
spec 7435 1 7436
spec 7429 5 7437
+ 7327 8
+ 7331 18
= 7440 7401
refl 7439
law 7442
subst 7441 8 13 5163 7443
+ 7332 1
+ 7331 25
= 7445 7446
+ 7430 5
+ 7448 1
= 7449 7431
all 7450
spec 23 7327 1021
spec 7451 5 7452
spec 7447 1 7453
subst 7425 7439 7426 7444 7454
subst 7425 7426 7329 7438 7455
= 6952 13
= 6951 1
* 5 6968
* 17 6971
= 7460 1
+ 5 7327
spec 4250 7327 4251
* 5 6959
+ 4949 7464
* 17 5588
+ 4952 7466
= 7467 1
+ 5 7464
+ 17 7466
= 7470 25
= 7466 1
* 64 17
spec 5916 17 5917
* 59 17
* 69 112
= 7476 6103
refl 7475
law 7478
subst 7477 59 64 7051 7479
= 1 7476
spec 84 17 7061
subst 7481 7475 7464 7482 7479
subst 7472 7475 7473 7480 7483
subst 7472 7473 7327 7474 7484
refl 7469
law 7486
subst 7471 7464 7327 7485 7487
+ 1 7466
= 7467 7489
refl 7465
law 7491
subst 7490 4949 5 4975 7492
subst 7468 7469 7462 7488 7493
spec 4982 6959 4983
subst 7461 7465 7462 7494 7495
subst 7461 7462 7328 7463 7496
= 6951 70
refl 403
law 7499
subst 7498 402 6968 7202 7500
subst 7458 7459 7328 7497 7501
refl 404
law 7503
subst 7457 403 7328 7502 7504
subst 7422 7423 7329 7456 7505
refl 405
law 7507
subst 7421 404 7329 7506 7508
subst 7326 7330 6961 7420 7509
refl 406
law 7511
subst 7325 405 6961 7510 7512
subst 6955 7307 7244 7324 7513
subst 6955 7244 6962 7306 7514
subst 6955 6962 408 7243 7515
gen 7516
gen 7517
gen 7518
mp 412 6949 7519
intro 7520
* 2527 5
* 6899 1
s 7523
= 7522 7524
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
= 58 364
imp 7532 89
all 7533
spec 2867 193 1021
spec 220 1 1021
mp 220 7535 7536
= 113 127
imp 7538 89
all 7539
imp 7540 89
imp 635 186
imp 2676 7542
spec 6593 17 6594
spec 7543 112 7544
+ 193 5
= 7546 17
spec 421 5 1021
+ 6 17
= 7549 1
+ 51 13
+ 168 5
= 1 7552
= 7552 1
+ 51 17
+ 7555 5
= 7556 1
+ 51 18
= 7558 216
refl 6446
law 7560
subst 7559 8 13 5163 7561
+ 7555 1
+ 51 25
= 7563 7564
spec 7006 5 7007
spec 7565 1 7566
subst 7557 6446 7551 7562 7567
= 7552 13
= 168 1
+ 5 51
spec 4250 51 4251
+ 17 51
= 1 7573
= 7573 1
+ 5 0
s 7576
+ 17 0
s 7578
= 7579 193
add0 5
law 7581
refl 7577
law 7583
subst 7580 7576 5 7582 7584
addS 5 0
law 7586
subst 7575 7577 6 7585 7587
refl 7571
law 7589
subst 7574 7571 6 7588 7590
subst 7570 7571 5115 7572 7591
refl 7
law 7593
subst 7569 6 5115 7592 7594
subst 7554 7004 7551 7568 7595
subst 7553 7 7551 7596 7594
+ 216 5
spec 7006 1 7007
spec 7005 5 7599
= 7549 42
= 6 1
+ 1 51
spec 15 1 1021
spec 14 51 7604
= 1 7571
= 7571 1
+ 1 0
s 7608
= 7577 193
add0 1
law 7611
refl 7609
law 7613
subst 7610 7608 1 7612 7614
addS 1 0
law 7616
subst 7607 7609 193 7615 7617
refl 7603
law 7619
subst 7606 7603 193 7618 7620
subst 7602 7603 216 7605 7621
refl 7546
law 7623
subst 7601 193 216 7622 7624
subst 7550 7598 7551 7600 7625
subst 7550 7551 7 7597 7626
subst 7550 7 17 1021 7627
mp 7547 7548 7628
intro 7629
mp 423 7545 7630
mp 7541 7631 1021
mp 4272 7537 7632
* 3033 5
s 6870
= 7634 7635
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
* 2527 1
* 2526 2526
* 2526 7644
s 7645
= 7643 7646
imp 7647 89
all 7648
= 216 2526
imp 7650 89
all 7651
imp 7652 89
spec 346 380 1021
= 216 568
imp 7655 89
all 7656
imp 7657 89
imp 229 7658
imp 4452 7659
spec 236 168 1021
spec 7660 364 7661
mp 4448 7662 4484
mp 2914 7663 1021
mp 7653 7654 7664
* 563 690
s 7666
* 7667 5
s 6853
= 7668 7669
imp 7670 89
all 7671
imp 7672 89
imp 7673 89
all 7674
imp 7675 89
* 561 17
* 561 3032
* 7677 7678
+ 7679 5
* 3033 7680
= 7681 7635
imp 7682 89
all 7683
imp 7684 89
* 283 5
* 283 2526
* 7686 7687
+ 7688 1
spec 7674 7689 1021
* 2527 7689
* 6899 7688
s 7692
= 7691 7693
spec 7683 7688 1021
= 7681 1
* 2527 7688
+ 7697 7643
* 3033 7679
+ 7699 7634
= 7700 1
+ 7697 7646
* 3032 3032
* 3032 7703
s 7704
+ 7699 7705
= 7706 1
* 513 7688
s 7708
+ 7697 7709
* 2922 7679
s 7711
+ 7699 7712
= 7713 1
+ 2527 513
* 7715 7688
s 7716
+ 3033 2922
* 7718 7679
s 7719
* 1 7679
s 7721
= 7720 7722
= 1 6869
= 6869 1
+ 283 168
* 7726 512
s 7727
+ 561 283
* 7729 519
s 7730
= 7731 1
+ 2526 513
s 7733
= 1 7718
+ 3033 1
+ 3032 1
s 7737
= 7736 7738
spec 11 2526 1021
spec 7739 513 7740
refl 7715
law 7742
subst 7735 7715 7734 7741 7743
= 7731 193
* 7729 1
+ 571 288
= 7746 7747
+ 563 5
* 7749 1
+ 3686 59
= 7750 7751
all 7752
spec 80 283 1021
spec 7753 168 7754
spec 7748 512 7755
refl 7728
law 7757
subst 7745 7727 7733 7756 7758
subst 7732 7734 7715 7744 7759
* 1 519
s 7761
= 6869 7762
+ 283 17
s 7764
= 1 7729
addS 283 17
law 7767
refl 7726
law 7769
subst 7766 7726 7765 7768 7770
= 563 193
+ 561 112
= 1 7773
refl 7764
law 7775
subst 7774 7764 127 1021 7776
refl 561
law 7778
subst 7772 127 7764 7777 7779
subst 5127 7765 7726 7771 7780
refl 6899
law 7782
subst 7763 561 7726 7781 7783
subst 7725 7728 7715 7760 7784
subst 7724 6899 7715 7785 7783
refl 7717
law 7787
subst 7723 7715 6899 7786 7788
+ 7697 7708
s 7790
+ 7699 7711
s 7792
= 7793 193
= 1 7719
* 7718 1
* 3033 1
* 2922 1
+ 7797 7798
= 7796 7799
+ 7667 5
* 7801 1
* 7667 1
+ 7803 59
= 7802 7804
all 7805
spec 80 2527 1021
spec 7806 513 7807
spec 7800 7688 7808
refl 7716
law 7810
subst 7795 7716 7790 7809 7811
refl 7791
law 7813
subst 7794 7790 7716 7812 7814
addS 7697 7708
law 7816
subst 7714 7791 7717 7815 7817
subst 7714 7717 7693 7789 7818
+ 7699 193
= 7706 7820
= 1 7711
= 7711 1
* 168 7686
* 512 7687
* 7824 7825
* 519 7678
* 1 7827
= 7828 7704
* 283 7677
= 1 7830
= 7830 1
* 283 774
* 283 17
* 561 7834
= 7835 571
refl 7833
law 7837
subst 7836 774 512 1021 7838
+ 7331 5588
+ 1406 7840
+ 5 7841
= 1 7835
= 7835 1
+ 5 1406
* 5754 7845
* 5096 5594
= 7847 1
+ 7845 7840
+ 5594 1
+ 17 7023
= 7850 7851
spec 4855 1406 4856
spec 7852 7840 7853
* 51 7845
* 112 7845
+ 7855 7856
* 51 5594
* 127 5594
+ 7858 7859
= 7860 1
+ 7845 7856
+ 5594 7859
= 7863 7850
= 7859 1
+ 5588 7331
+ 1 5611
= 6991 7867
spec 15 5588 1021
spec 7868 7331 7869
* 112 1406
+ 148 7871
* 127 1006
+ 146 7873
= 7874 1
+ 5588 7871
+ 5611 7873
= 7877 6991
= 7873 1
* 5 348
* 17 5583
= 7881 70
refl 7880
law 7883
subst 7882 348 1006 6008 7884
* 5588 17
* 5611 1
* 17 5459
= 7887 7888
spec 7059 112 7060
spec 7889 17 7890
* 148 17
* 146 112
= 7893 6103
refl 7892
law 7895
subst 7894 148 5588 6344 7896
= 1 7893
* 146 1
* 127 70
= 7899 7900
spec 6319 5 6320
spec 7901 17 7902
subst 7898 7892 7871 7903 7896
subst 7879 7892 7886 7897 7904
subst 7879 7886 7880 7891 7905
subst 7879 7880 7331 7885 7906
refl 7876
law 7908
subst 7878 7871 7331 7907 7909
+ 1 7873
= 7874 7911
refl 7872
law 7913
subst 7912 148 5588 6344 7914
subst 7875 7876 7866 7910 7915
* 127 25
+ 146 5459
= 7917 7918
* 364 8
+ 5461 5112
= 7920 7921
all 7922
spec 74 112 1021
spec 7923 5 7924
spec 7919 1406 7925
subst 7865 7872 7866 7916 7926
subst 7865 7866 7840 7870 7927
refl 7862
law 7929
subst 7864 7856 7840 7928 7930
+ 1 7859
= 7860 7932
= 7858 1
* 51 1406
+ 754 7935
+ 4463 6390
= 7937 1
+ 5 7935
+ 17 6390
= 7940 25
spec 56 1406 1021
refl 7939
law 7943
subst 7941 7935 1406 7942 7944
+ 1 6390
= 7937 7946
refl 7936
law 7948
subst 7947 754 5 6404 7949
subst 7938 7939 7845 7945 7950
spec 6411 1406 6417
subst 7934 7936 7845 7951 7952
refl 7857
law 7954
subst 7933 7855 7845 7953 7955
subst 7861 7862 7849 7931 7956
spec 6512 7845 6513
subst 7848 7857 7849 7957 7958
subst 7848 7849 7842 7854 7959
* 5754 774
* 5096 7834
= 7962 6510
= 7834 1
* 7555 5
* 5754 17
= 7966 1
+ 754 69
+ 4463 348
= 7969 1
+ 5 69
+ 17 348
= 7972 25
refl 7971
law 7974
subst 7973 69 1406 7232 7975
= 7969 7356
refl 7968
law 7978
subst 7977 754 5 6404 7979
subst 7970 7971 7845 7976 7980
= 6491 6494
spec 5119 17 5120
spec 7982 5 7983
subst 7967 7968 7845 7981 7984
= 7834 6959
= 283 1
spec 2464 51 2465
= 1 5962
= 5962 1
= 5967 193
add0 17
law 7992
refl 7579
law 7994
subst 7991 7578 17 7993 7995
addS 17 0
law 7997
subst 7990 7579 168 7996 7998
refl 7573
law 8000
subst 7989 7573 168 7999 8001
subst 7987 7573 7555 7988 8002
refl 774
law 8004
subst 7986 168 7555 8003 8005
subst 7964 7965 7845 7985 8006
refl 7961
law 8008
subst 7963 774 7845 8007 8009
* 1 7834
= 7835 8011
subst 8012 283 5754 5980 7838
subst 7844 7961 7846 8010 8013
subst 7844 7846 7842 7960 8014
subst 7843 7833 7842 8015 7838
+ 5 5588
* 7555 8017
+ 17 5611
* 5754 8019
= 8020 1
+ 1406 7331
+ 8017 8022
+ 1006 7430
+ 8019 8024
= 8025 1
+ 5588 8022
+ 5 8027
+ 5611 8024
+ 17 8029
= 8030 25
= 8029 1
+ 1406 7866
+ 5611 7430
+ 1006 8034
= 8035 7023
refl 8033
law 8037
subst 8036 7866 7840 7870 8038
+ 5611 7023
+ 1006 6991
= 8040 8041
+ 5725 8
+ 5725 1
+ 5 8044
= 8043 8045
all 8046
spec 34 5588 1021
spec 8047 1406 8048
spec 8042 7331 8049
subst 8032 8033 7841 8039 8050
refl 8028
law 8052
subst 8031 8027 7841 8051 8053
+ 8019 1
+ 17 6991
= 8055 8056
spec 4855 5588 4856
spec 8057 8022 8058
subst 8026 8028 7842 8054 8059
* 51 8017
* 17 8017
+ 8061 8062
* 51 8019
* 112 8019
+ 8064 8065
= 8066 1
+ 8017 8062
+ 8019 8065
= 8069 8055
= 8065 1
+ 69 7466
* 112 5611
+ 348 8073
= 8074 1
+ 1406 7466
+ 1006 8073
= 8077 7023
= 8073 1
* 1406 112
spec 7097 112 7098
* 348 127
= 8082 5451
refl 7476
law 8084
subst 8083 69 1406 7232 8085
= 1 8082
spec 7374 112 7375
subst 8087 7476 7466 8088 8085
subst 8079 7476 8080 8086 8089
subst 8079 8080 7331 8081 8090
refl 8076
law 8092
subst 8078 7466 7331 8091 8093
+ 1 8073
= 8074 8095
refl 8072
law 8097
subst 8096 69 1406 7232 8098
subst 8075 8076 8022 8094 8099
* 112 25
+ 348 238
= 8101 8102
spec 5813 5 5814
spec 8103 5588 8104
subst 8071 8072 8022 8100 8105
refl 8068
law 8107
subst 8070 8062 8022 8106 8108
+ 1 8065
= 8066 8110
= 8064 1
+ 754 7134
* 51 5611
+ 4463 8114
= 8115 1
+ 5 7134
+ 17 8114
= 8118 25
spec 56 5588 1021
refl 8117
law 8121
subst 8119 7134 5588 8120 8122
+ 1 8114
= 8115 8124
refl 8113
law 8126
subst 8125 754 5 6404 8127
subst 8116 8117 8017 8123 8128
spec 6411 5588 6417
subst 8112 8113 8017 8129 8130
refl 8063
law 8132
subst 8111 8061 8017 8131 8133
subst 8067 8068 8023 8109 8134
spec 7982 8017 7983
subst 8021 8063 8023 8135 8136
subst 8021 8023 7842 8060 8137
* 7555 7686
* 5754 7677
= 8140 6491
= 7677 1
* 5754 5
* 5096 17
= 8144 1
+ 754 148
+ 4463 146
= 8147 1
+ 5 148
+ 17 146
= 8150 25
refl 8149
law 8152
subst 8151 148 5588 6344 8153
+ 1 146
= 8147 8155
refl 8146
law 8157
subst 8156 754 5 6404 8158
subst 8148 8149 8017 8154 8159
spec 6512 5 6513
subst 8145 8146 8017 8160 8161
= 7677 6959
refl 7686
law 8164
subst 8163 283 5754 5980 8165
subst 8142 8143 8017 8162 8166
refl 8139
law 8168
subst 8141 7686 8017 8167 8169
* 1 7677
= 7830 8171
refl 7824
law 8173
subst 8172 168 7555 8003 8174
subst 7832 8139 8018 8170 8175
subst 7832 8018 7842 8138 8176
subst 7832 7842 7833 8016 8177
subst 7832 7833 2526 7839 8178
subst 7831 7824 2526 8179 8174
* 3032 1
= 8181 7704
= 1 7827
= 7827 1
* 512 283
* 8185 2526
* 519 561
* 8187 3032
* 1 3032
= 8188 8189
* 519 1
= 8191 7761
spec 66 512 1021
spec 8192 283 8193
refl 8186
law 8195
subst 8190 8185 2526 8194 8196
= 1 8188
* 8187 1
* 519 571
= 8199 8200
* 690 5
* 8202 1
* 690 59
= 8203 8204
all 8205
spec 86 512 1021
spec 8206 283 8207
spec 8201 2526 8208
subst 8198 8186 7825 8209 8196
subst 8184 8186 7644 8197 8210
refl 7825
law 8212
subst 8183 7825 7644 8211 8213
refl 7645
law 8215
subst 8182 7644 7825 8214 8216
subst 7829 2526 7824 8180 8217
* 7677 1
* 2922 8219
* 7830 8191
= 8220 8221
* 4566 59
* 690 1
* 568 8224
= 8223 8225
all 8226
* 3682 59
* 2099 70
= 8228 8229
all 8230
all 8231
spec 354 168 1021
spec 8232 512 8233
spec 8227 7686 8234
spec 8222 7687 8235
subst 7823 7826 7645 8218 8236
refl 7708
law 8238
subst 7822 7708 7645 8237 8239
refl 7702
law 8241
subst 7821 7645 7708 8240 8242
subst 7707 7710 7693 7819 8243
+ 7699 1
= 7700 8245
refl 7698
law 8247
subst 8246 7643 7646 1021 8248
subst 7701 7702 7693 8244 8249
+ 7679 1
* 3033 8251
+ 7699 7797
= 8252 8253
* 7667 8
+ 7668 7803
= 8255 8256
all 8257
spec 74 2527 1021
spec 8258 7688 8259
spec 8254 1 8260
subst 7696 7698 7693 8250 8261
mp 7694 7695 8262
intro 8263
mp 7685 7690 8264
intro 8265
mp 7676 1021 8266
intro 8267
gen 8268
mp 7649 7665 8269
intro 8270
dne 8271
mp 7642 1021 8272
intro 8273
gen 8274
mp 7534 7633 8275
intro 8276
dne 8277
mp 7531 1021 8278
intro 8279
gen 8280
mp 378 1021 8281
intro 8282
dne 8283
intro 8284
intro 8285
intro 8286
intro 8287
gen 8288
gen 8289
gen 8290
gen 8291
mp 401 7521 8292
intro 8293
* 5583 69
= 8295 1
* 112 83
* 112 69
* 127 8298
= 8299 1
* 112 5915
* 146 148
= 1 8302
spec 7901 70 7902
refl 350
law 8305
subst 8303 350 8301 8304 8306
= 8299 5459
= 8298 1
* 17 148
= 1 8310
= 8310 1
= 8310 70
refl 5915
law 8314
subst 8313 70 6959 7083 8315
subst 8312 7464 7327 7485 8316
subst 8311 5915 7327 8317 8315
* 17 64
= 7871 1
* 1 69
= 7880 59
refl 8321
law 8323
subst 8322 69 1406 7232 8324
* 6959 5
spec 7075 5 7076
* 70 5
= 7892 6959
refl 8328
law 8330
subst 8329 70 6959 7083 8331
= 1 7892
spec 7058 5 7088
subst 8333 8328 8319 8334 8331
subst 8320 8328 8326 8332 8335
subst 8320 8326 8321 8327 8336
subst 8320 8321 7327 8325 8337
= 8298 238
refl 83
law 8340
subst 8339 59 64 7051 8341
subst 8309 8319 7327 8338 8342
subst 8309 7327 5915 8318 8343
refl 8297
law 8345
subst 8308 83 5915 8344 8346
subst 8300 8301 350 8307 8347
spec 6318 59 6321
subst 8296 8297 350 8348 8349
gen 8350
gen 8351
gen 8352
gen 8353
mp 355 8294 8354
intro 8355
spec 337 1 1021
mp 229 8357 1021
* 168 1
* 17 6956
s 8360
= 8359 8361
imp 8362 89
all 8363
imp 8364 89
s 59
* 6 8366
= 8367 341
spec 8363 8366 1021
s 64
* 193 8370
* 1 1
* 1 8372
s 8373
= 8371 8374
subst 3214 5 193 1021 3216
s 6
* 6 5
s 8378
* 8377 8379
= 8380 1
+ 8372 8373
+ 8372 8382
+ 8372 8383
+ 1 8384
+ 1 8385
+ 1 8386
+ 51 8387
+ 51 8388
* 193 193
* 193 8390
s 8391
* 6 6
* 6 8393
s 8394
= 1 8395
= 8395 1
+ 8388 51
+ 339 340
+ 339 8399
+ 339 8400
+ 5 8401
+ 5 8402
+ 5 8403
+ 51 8404
+ 8405 51
= 8406 1
+ 8387 51
+ 51 8408
+ 8404 51
+ 51 8410
= 8411 216
= 8410 1
+ 51 8386
+ 1 8414
spec 6447 8386 6449
+ 8386 51
+ 1 8417
+ 8403 51
+ 5 8419
= 8420 8
= 8419 1
+ 51 8385
+ 1 8423
spec 6447 8385 6449
+ 8385 51
+ 1 8426
+ 8402 51
+ 5 8428
= 8429 8
= 8428 1
+ 51 8384
+ 1 8432
spec 6447 8384 6449
+ 8384 51
+ 1 8435
+ 8401 51
+ 5 8437
= 8438 8
= 8437 1
+ 51 8383
+ 8372 8441
+ 339 216
+ 339 1
+ 51 8444
= 8443 8445
+ 6956 8
+ 6956 1
+ 5 8448
= 8447 8449
all 8450
spec 34 8372 1021
spec 8451 51 8452
spec 8446 8383 8453
+ 8383 51
+ 8372 8455
+ 8400 51
+ 339 8457
= 8458 8444
= 8457 1
+ 51 8382
+ 8372 8461
spec 8446 8382 8453
+ 8382 51
+ 8372 8464
+ 8399 51
+ 339 8466
= 8467 8444
= 8466 1
+ 51 8373
+ 8372 8470
spec 8446 8373 8453
+ 8373 51
+ 8372 8473
+ 340 51
+ 339 8475
= 8476 8444
+ 340 1
+ 1 340
= 8478 8479
spec 15 8373 1021
spec 8480 51 8481
refl 8474
law 8483
subst 8477 8473 8470 8482 8484
+ 8399 1
+ 339 8478
= 8486 8487
+ 6956 5
+ 8489 1
= 8490 8447
all 8491
spec 23 8372 1021
spec 8492 8373 8493
spec 8488 51 8494
subst 8469 8474 8471 8485 8495
subst 8469 8471 8461 8472 8496
refl 8465
law 8498
subst 8468 8464 8461 8497 8499
+ 8400 1
+ 339 8486
= 8501 8502
spec 8492 8382 8493
spec 8503 51 8504
subst 8460 8465 8462 8500 8505
subst 8460 8462 8441 8463 8506
refl 8456
law 8508
subst 8459 8455 8441 8507 8509
+ 8401 1
+ 339 8501
= 8511 8512
spec 8492 8383 8493
spec 8513 51 8514
subst 8440 8456 8442 8510 8515
subst 8440 8442 8432 8454 8516
refl 8436
law 8518
subst 8439 8435 8432 8517 8519
+ 8402 1
+ 5 8511
= 8521 8522
spec 22 8384 4898
spec 8523 51 8524
subst 8431 8436 8433 8520 8525
subst 8431 8433 8423 8434 8526
refl 8427
law 8528
subst 8430 8426 8423 8527 8529
+ 8403 1
+ 5 8521
= 8531 8532
spec 22 8385 4898
spec 8533 51 8534
subst 8422 8427 8424 8530 8535
subst 8422 8424 8414 8425 8536
refl 8418
law 8538
subst 8421 8417 8414 8537 8539
+ 8404 1
+ 5 8531
= 8541 8542
spec 22 8386 4898
spec 8543 51 8544
subst 8413 8418 8415 8540 8545
subst 8413 8415 8388 8416 8546
refl 8409
law 8548
subst 8412 8408 8388 8547 8549
+ 8405 1
+ 51 8541
= 8551 8552
spec 7006 8387 7007
spec 8553 51 8554
subst 8407 8409 8389 8550 8555
s 8388
= 1 8406
+ 8388 0
s 8559
+ 8405 0
s 8561
= 8562 193
add0 8388
law 8564
refl 8560
law 8566
subst 8563 8559 8388 8565 8567
addS 8388 0
law 8569
subst 8407 8560 8557 8568 8570
refl 8398
law 8572
subst 8558 8398 8557 8571 8573
= 8395 193
= 8394 1
+ 1 8372
+ 1 8577
+ 51 8578
* 216 8579
+ 5 339
+ 5 8581
+ 51 8582
* 5115 8583
= 8584 1
+ 1 8383
+ 8579 8586
+ 5 8400
+ 8583 8588
= 8589 1
+ 8578 8586
+ 51 8591
+ 8582 8588
+ 51 8593
= 8594 216
= 8593 1
+ 8577 8586
+ 1 8597
+ 8581 8588
+ 5 8599
= 8600 8
= 8599 1
+ 8372 8586
+ 1 8603
+ 339 8588
+ 5 8605
= 8606 8
+ 339 8
+ 5 8444
= 8608 8609
spec 8451 1 8452
spec 8610 8383 8611
refl 8604
law 8613
subst 8607 8603 8385 8612 8614
+ 8581 1
= 8616 8609
spec 22 8372 4898
spec 8617 8586 8618
subst 8602 8604 8386 8615 8619
refl 8598
law 8621
subst 8601 8597 8386 8620 8622
+ 8582 1
+ 5 8616
= 8624 8625
spec 22 8577 4898
spec 8626 8586 8627
subst 8596 8598 8387 8623 8628
refl 8592
law 8630
subst 8595 8591 8387 8629 8631
+ 8583 1
+ 51 8624
= 8633 8634
spec 7006 8578 7007
spec 8635 8586 8636
subst 8590 8592 8388 8632 8637
* 51 8579
* 1 8579
+ 8639 8640
* 51 8583
* 5 8583
+ 8642 8643
= 8644 1
+ 8579 8640
+ 8583 8643
= 8647 8633
= 8643 1
* 1 8578
+ 52 8650
* 5 8582
+ 4949 8652
= 8653 1
+ 1 8650
+ 5 8652
= 8656 8
= 8652 1
* 1 8577
+ 8372 8659
* 5 8581
+ 339 8661
= 8662 8444
* 5 8
+ 339 59
= 8664 8665
spec 73 1 5003
spec 8666 8372 8667
refl 8660
law 8669
subst 8663 8659 8382 8668 8670
spec 8666 8577 8667
subst 8658 8660 8383 8671 8672
refl 8655
law 8674
subst 8657 8650 8383 8673 8675
+ 1 8652
= 8653 8677
refl 8651
law 8679
subst 8678 52 1 5011 8680
subst 8654 8655 8586 8676 8681
spec 5018 8578 5019
subst 8649 8651 8586 8682 8683
refl 8646
law 8685
subst 8648 8640 8586 8684 8686
+ 1 8643
= 8644 8688
= 8642 1
* 51 8578
+ 7131 8691
* 51 8582
+ 7131 8693
= 8694 1
+ 51 8691
+ 51 8693
= 8697 216
= 8693 1
* 51 8577
+ 55 8700
* 51 8581
+ 754 8702
= 8703 1
+ 1 8700
+ 5 8702
= 8706 8
= 8702 1
* 51 8372
+ 55 8709
* 51 339
+ 754 8711
= 8712 1
+ 1 8709
+ 5 8711
= 8715 8
spec 56 8372 1021
refl 8714
law 8718
subst 8716 8709 8372 8717 8719
+ 1 8711
= 8712 8721
refl 8710
law 8723
subst 8722 55 1 5518 8724
subst 8713 8714 8577 8720 8725
spec 6415 1 6416
spec 6414 8372 8727
subst 8708 8710 8577 8726 8728
refl 8705
law 8730
subst 8707 8700 8577 8729 8731
+ 1 8702
= 8703 8733
refl 8701
law 8735
subst 8734 55 1 5518 8736
subst 8704 8705 8578 8732 8737
spec 6414 8577 8727
subst 8699 8701 8578 8738 8739
refl 8696
law 8741
subst 8698 8691 8578 8740 8742
+ 1 8693
= 8694 8744
refl 8692
law 8746
subst 8745 7131 51 7146 8747
subst 8695 8696 8579 8743 8748
spec 7153 8578 7154
subst 8690 8692 8579 8749 8750
refl 8641
law 8752
subst 8689 8639 8579 8751 8753
subst 8645 8646 8587 8687 8754
spec 5119 1 5120
spec 5118 8579 8756
subst 8585 8641 8587 8755 8757
subst 8585 8587 8388 8638 8758
* 216 8390
* 5115 8393
= 8761 5116
= 8393 1
* 216 216
* 5115 5115
= 8765 1
+ 216 8577
spec 7005 8577 7599
* 1 216
+ 7151 8769
* 51 5115
* 5 5115
+ 8771 8772
= 8773 1
+ 216 8769
+ 5115 8772
= 8776 7004
= 8772 1
+ 52 8372
+ 4949 339
+ 1 339
= 8780 8781
refl 8779
law 8783
subst 8782 52 1 5011 8784
spec 5018 1 5019
subst 8778 8779 8577 8785 8786
refl 8775
law 8788
subst 8777 8769 8577 8787 8789
+ 1 8772
= 8773 8791
= 8771 1
+ 7131 754
= 8794 1
+ 51 55
+ 51 754
= 8797 216
refl 8796
law 8799
subst 8798 55 1 5518 8800
+ 1 754
= 8794 8802
refl 7152
law 8804
subst 8803 7131 51 7146 8805
subst 8795 8796 216 8801 8806
spec 7153 1 7154
subst 8793 7152 216 8807 8808
refl 8770
law 8810
subst 8792 7151 216 8809 8811
subst 8774 8775 8767 8790 8812
spec 5118 216 8756
subst 8766 8770 8767 8813 8814
subst 8766 8767 8579 8768 8815
* 216 193
* 5115 6
= 8818 5116
refl 8817
law 8820
subst 8819 193 216 7622 8821
* 1 6
= 8393 8823
refl 8390
law 8825
subst 8824 193 216 7622 8826
subst 8763 8817 8764 8822 8827
subst 8763 8764 8579 8816 8828
refl 8760
law 8830
subst 8762 8390 8579 8829 8831
* 1 8393
= 8394 8833
refl 8391
law 8835
subst 8834 193 216 7622 8836
subst 8576 8760 8580 8832 8837
subst 8576 8580 8388 8759 8838
refl 8392
law 8840
subst 8575 8391 8388 8839 8841
subst 8397 8557 8398 8574 8842
subst 8397 8398 8389 8556 8843
subst 8396 8392 8389 8844 8841
+ 51 216
+ 51 8577
* 8846 8847
+ 51 5115
+ 51 8581
* 8849 8850
= 8851 1
+ 1 8586
+ 51 8853
+ 8847 8854
+ 5 8588
+ 51 8856
+ 8850 8857
= 8858 1
+ 8577 8854
+ 51 8860
+ 8581 8857
+ 51 8862
= 8863 216
= 8862 1
+ 8372 8854
+ 1 8866
+ 339 8857
+ 5 8868
= 8869 8
= 8868 1
+ 8372 8853
+ 51 8872
+ 339 8856
+ 51 8874
= 8875 216
= 8874 1
spec 8610 8586 8611
subst 8877 8604 8386 8615 8878
refl 8873
law 8880
subst 8876 8872 8386 8879 8881
spec 8446 8853 8453
subst 8871 8873 8414 8882 8883
refl 8867
law 8885
subst 8870 8866 8414 8884 8886
spec 8617 8854 8618
subst 8865 8867 8415 8887 8888
subst 8865 8415 8388 8416 8889
refl 8861
law 8891
subst 8864 8860 8388 8890 8892
+ 8850 1
+ 51 8616
= 8894 8895
spec 7006 8577 7007
spec 8896 8854 8897
subst 8859 8861 8389 8893 8898
* 51 8847
* 216 8847
+ 8900 8901
* 51 8850
* 5115 8850
+ 8903 8904
= 8905 1
+ 8847 8901
+ 8850 8904
= 8908 8894
= 8904 1
+ 1 8382
+ 8847 8911
+ 5 8399
+ 8850 8913
= 8914 1
+ 8577 8911
+ 51 8916
+ 8581 8913
+ 51 8918
= 8919 216
= 8918 1
+ 8372 8911
+ 1 8922
+ 339 8913
+ 5 8924
= 8925 8
spec 8610 8382 8611
refl 8923
law 8928
subst 8926 8922 8586 8927 8929
spec 8617 8911 8618
subst 8921 8923 8853 8930 8931
refl 8917
law 8933
subst 8920 8916 8853 8932 8934
spec 8896 8911 8897
subst 8915 8917 8854 8935 8936
* 1 8847
+ 8900 8938
* 5 8850
+ 8903 8940
= 8941 1
+ 8847 8938
+ 8850 8940
= 8944 8894
= 8940 1
+ 52 8659
+ 4949 8661
= 8948 1
+ 1 8659
+ 5 8661
= 8951 8
refl 8950
law 8953
subst 8952 8659 8382 8668 8954
+ 1 8661
= 8948 8956
refl 8947
law 8958
subst 8957 52 1 5011 8959
subst 8949 8950 8911 8955 8960
spec 5018 8577 5019
subst 8946 8947 8911 8961 8962
refl 8943
law 8964
subst 8945 8938 8911 8963 8965
+ 1 8940
= 8941 8967
= 8903 1
+ 7131 8700
+ 7131 8702
= 8971 1
+ 51 8700
+ 51 8702
= 8974 216
refl 8973
law 8976
subst 8975 8700 8577 8729 8977
= 8971 8733
refl 8970
law 8980
subst 8979 7131 51 7146 8981
subst 8972 8973 8847 8978 8982
spec 7153 8577 7154
subst 8969 8970 8847 8983 8984
refl 8939
law 8986
subst 8968 8900 8847 8985 8987
subst 8942 8943 8912 8966 8988
spec 5118 8847 8756
subst 8910 8939 8912 8989 8990
subst 8910 8912 8854 8937 8991
refl 8907
law 8993
subst 8909 8901 8854 8992 8994
+ 1 8904
= 8905 8996
refl 8902
law 8998
subst 8997 8900 8847 8985 8999
subst 8906 8907 8855 8995 9000
* 8849 1
+ 55 5116
= 9002 9003
spec 5119 216 5120
spec 9004 8847 9005
subst 8852 8902 8855 9001 9006
subst 8852 8855 8389 8899 9007
* 193 1
s 9009
* 8846 9010
* 8849 8379
= 9012 9002
= 8379 1
+ 8577 51
+ 8581 51
= 9016 1
+ 51 8372
+ 1 9018
spec 6447 8372 6449
+ 8372 51
+ 1 9021
+ 339 51
+ 5 9023
= 9024 8
= 8444 8781
spec 15 8372 1021
spec 9026 51 9027
refl 9022
law 9029
subst 9025 9021 9018 9028 9030
spec 8617 51 8618
subst 9017 9022 9019 9031 9032
subst 9017 9019 8847 9020 9033
s 8577
= 1 9016
+ 8577 0
s 9037
+ 8581 0
s 9039
= 9040 193
add0 8577
law 9042
refl 9038
law 9044
subst 9041 9037 8577 9043 9045
addS 8577 0
law 9047
subst 9017 9038 9035 9046 9048
refl 9015
law 9050
subst 9036 9015 9035 9049 9051
= 8379 193
= 8378 1
* 216 1
* 5115 5
= 9056 1
+ 55 8372
+ 754 339
= 9059 8781
refl 9058
law 9061
subst 9060 55 1 5518 9062
spec 5118 1 8756
subst 9057 9058 8577 9063 9064
= 8378 64
refl 9009
law 9067
subst 9066 193 216 7622 9068
subst 9054 9055 8577 9065 9069
refl 9010
law 9071
subst 9053 9009 8577 9070 9072
subst 9014 9035 9015 9052 9073
subst 9014 9015 8847 9034 9074
refl 9011
law 9076
subst 9013 9010 8847 9075 9077
* 1 8379
= 8380 9079
s 193
= 8377 1
+ 216 51
+ 5115 51
= 9084 1
+ 51 7603
+ 51 7571
= 9087 216
refl 9086
law 9089
subst 9088 7603 216 7605 9090
spec 7005 51 7599
subst 9085 9086 8846 9091 9092
s 216
= 1 9084
+ 216 0
s 9096
+ 5115 0
s 9098
= 9099 193
add0 216
law 9101
refl 9097
law 9103
subst 9100 9096 216 9102 9104
addS 216 0
law 9106
subst 9085 9097 9094 9105 9107
refl 9083
law 9109
subst 9095 9083 9094 9108 9110
= 8377 193
refl 9081
law 9113
subst 9112 193 216 7622 9114
subst 9082 9094 9083 9111 9115
subst 9082 9083 8846 9093 9116
* 9081 9010
refl 9118
law 9119
subst 9080 9081 8846 9117 9120
subst 8381 9011 8848 9078 9121
subst 8381 8848 8389 9008 9122
subst 8381 8389 8392 8845 9123
subst 8375 193 5 8376 9124
mp 8368 8369 9125
intro 9126
mp 8365 1021 9127
intro 9128
gen 9129
mp 196 8358 9130
intro 9131
dne 9132
intro 9133
gen 9134
mp 347 8356 9135
intro 9136
spec 198 1 1021
= 0 1
imp 9139 89
imp 229 9140
spec 189 0 1021
spec 9141 1 9142
mp 229 9143 1021
subst 3690 1 0 1021 3812
mp 9139 9144 9145
intro 9146
mp 192 9138 9147
intro 9148
gen 9149
mp 338 9137 9150
intro 9151
imp 316 89
all 9153
= 3475 17
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
imp 616 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
* 193 5
spec 300 9165 1021
spec 9164 17 9166
imp 624 89
all 9168
imp 9169 89
spec 9168 1 1021
imp 3482 624
* 381 1
+ 9173 5
= 9174 512
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
imp 2309 9179
imp 9180 89
imp 9181 2729
all 9182
= 309 519
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
imp 307 9188
imp 9189 89
= 519 318
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
imp 307 9195
imp 9196 89
imp 9190 9197
all 9198
all 9199
spec 329 112 1021
spec 9200 17 9201
spec 9183 5 9202
spec 9172 1 9203
mp 316 9204 1021
mp 325 9171 9205
intro 9206
mp 9170 1021 9207
intro 9208
gen 9209
mp 9154 9167 9210
intro 9211
dne 9212
gen 9213
gen 9214
gen 9215
mp 336 9152 9216
intro 9217
mp 315 1021 3621
intro 9219
dne 9220
mp 307 1021 9221
mp 313 1021 1021
intro 9223
intro 9224
mp 315 1021 9225
intro 9226
dne 9227
spec 464 1 1021
= 364 1
= 1 3634
subst 9231 309 127 1021 3645
subst 9230 309 318 3646 9232
mp 319 9229 9233
intro 9234
mp 466 1021 9235
intro 9236
gen 9237
mp 312 9228 9238
intro 9239
dne 9240
mp 322 9222 9241
intro 9242
intro 9243
gen 9244
gen 9245
gen 9246
gen 9247
mp 330 9218 9248
intro 9249
= 289 168
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
imp 287 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
imp 299 9260
all 9261
= 7 168
imp 9263 89
all 9264
imp 9265 89
+ 8359 5
= 9267 0
imp 9268 89
all 9269
imp 9270 89
imp 9271 89
imp 9266 9272
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
ind 299
+ 58 0
= 9279 0
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
imp 220 9284
imp 9285 89
spec 9275 0 1021
mp 220 1021 7536
* 193 0
+ 9289 0
= 9290 0
spec 9281 0 1021
* 6 0
+ 9293 0
= 9294 1
mul0 193
law 9296
add0 9289
law 9298
subst 9295 9289 0 9297 9299
mp 9291 9292 9300
intro 9301
mp 9283 9288 9302
intro 9303
mp 9286 9287 9304
intro 9305
mp 9277 9278 9306
+ 571 5
= 9308 283
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
imp 6616 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
mp 293 1021 1021
intro 9319
intro 9320
mp 295 1021 9321
intro 9322
dne 9323
+ 3686 5
= 9325 561
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
imp 6711 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
= 6 283
imp 9336 89
+ 777 1
= 9338 561
imp 9339 89
all 9340
imp 9341 89
+ 571 168
= 9343 283
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
imp 9342 9348
imp 9349 89
spec 9333 6 1021
imp 7570 89
s 283
+ 9353 1
= 9354 5
imp 9355 89
all 9356
imp 9357 89
imp 9352 9358
imp 2754 9359
spec 210 6 1021
spec 9360 283 9361
mp 2697 9362 1021
mp 9337 9363 1021
mp 9342 1021 9364
+ 288 6
= 9366 168
spec 9345 1 1021
+ 568 168
= 9369 1
s 289
s 3668
= 9372 193
refl 9371
law 9374
subst 9373 289 17 1021 9375
addS 288 5
law 9377
subst 9370 9371 168 9376 9378
mp 9367 9368 9379
intro 9380
mp 9347 9365 9381
intro 9382
mp 9350 9351 9383
intro 9384
mp 9335 1021 9385
intro 9386
+ 571 0
= 9388 283
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
imp 4452 9393
imp 9394 89
spec 9333 0 1021
spec 220 112 1021
mp 4452 1021 9397
* 283 193
+ 9399 0
= 9400 168
spec 9390 193 1021
+ 4118 0
= 9403 1
+ 288 283
= 3958 1
+ 64 1
+ 64 168
= 9407 9408
= 1 561
= 1 168
refl 6
law 9412
subst 9411 6 283 1021 9413
refl 283
law 9415
subst 9410 283 6 9414 9416
+ 58 6
refl 9418
law 9419
subst 9409 6 283 9417 9420
subst 9406 9366 168 9379 9421
mulS 283 1
law 9423
add0 9399
law 9425
subst 9404 9399 9405 9424 9426
subst 9404 9405 168 9422 9427
mp 9401 9402 9428
intro 9429
mp 9392 9398 9430
intro 9431
mp 9395 9396 9432
intro 9433
mp 9335 1021 9434
intro 9435
mp 9337 9387 9436
intro 9437
dne 9438
mp 9335 1021 9439
intro 9440
gen 9441
mp 292 9324 9442
intro 9443
dne 9444
intro 9445
mp 295 1021 3847
intro 9447
dne 9448
mp 287 9446 9449
mp 9318 1021 9450
intro 9451
gen 9452
mp 298 1021 9453
intro 9454
dne 9455
intro 9456
gen 9457
mp 9262 9307 9458
gen 9459
mp 301 9250 9460
intro 9461
= 8 283
imp 9463 89
all 9464
imp 9465 89
imp 9466 268
imp 229 9467
all 9468
imp 9469 272
imp 9470 89
imp 9471 89
imp 229 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 280 9477
all 9478
= 8 0
imp 9480 89
all 9481
imp 9482 89
imp 9483 268
imp 229 9484
all 9485
imp 9486 200
imp 9487 89
imp 9488 89
imp 229 9489
imp 9490 89
imp 9491 89
all 9492
imp 9493 89
ind 280
= 59 168
imp 9496 89
all 9497
imp 9498 89
imp 9483 9499
imp 229 9500
all 9501
imp 102 89
imp 9502 9503
imp 9504 89
imp 9505 89
imp 220 9506
imp 9507 89
spec 9492 193 1021
= 216 0
imp 9510 89
all 9511
imp 9512 89
spec 181 0 1021
imp 108 229
imp 225 9515
all 9516
spec 125 51 1021
spec 9517 1 9518
spec 9516 0 9519
mp 229 9520 1021
mp 9483 9521 1021
mp 9513 9514 9522
intro 9523
dne 9524
intro 9525
intro 9526
gen 9527
mp 9502 1021 9528
mp 102 9529 3457
intro 9530
mp 9505 9288 9531
intro 9532
mp 9508 9509 9533
intro 9534
mp 9494 9495 9535
= 8 561
imp 9537 89
all 9538
imp 9539 89
imp 9540 268
imp 229 9541
all 9542
imp 635 89
imp 9543 9544
imp 9545 89
imp 9546 89
imp 229 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
* 5 168
= 216 9553
imp 9554 89
all 9555
imp 9556 89
* 17 283
= 59 9558
imp 9559 89
all 9560
imp 9561 89
imp 9466 9562
imp 229 9563
all 9564
= 113 9553
imp 9566 89
all 9567
imp 9568 89
imp 9569 89
imp 9565 9570
imp 9571 89
imp 9572 89
imp 9557 9573
imp 9574 89
spec 9550 8823 1021
= 216 168
imp 9577 89
all 9578
imp 9579 89
spec 236 1 1021
spec 235 6 9581
mp 229 9582 1021
spec 220 5 1021
mp 9580 9583 9584
mp 9557 1021 9585
imp 9411 89
= 70 112
imp 9588 89
all 9589
imp 9590 89
= 70 148
imp 9592 89
all 9593
imp 9594 89
imp 9591 9595
spec 249 1 1021
spec 248 5 9597
spec 9596 168 9598
imp 363 416
imp 229 9600
spec 9601 1 1021
mp 229 9602 1021
spec 251 17 6834
spec 209 168 4224
mp 9466 9605 1021
mp 9587 9606 1021
mp 287 9604 9607
mp 264 9603 9608
mp 268 9599 9609
mp 9562 1021 9610
intro 9611
= 64 9553
spec 9560 5 1021
= 6959 9558
subst 3690 1 168 1021 3812
* 1 283
= 288 9617
spec 66 168 1021
spec 9618 5 9619
subst 9615 168 1 9616 9620
mp 9613 9614 9621
intro 9622
mp 9562 1021 9623
intro 9624
mp 9587 9612 9625
intro 9626
dne 9627
intro 9628
intro 9629
gen 9630
mp 9565 1021 9631
= 8 9553
imp 9633 89
all 9634
imp 9635 89
spec 2456 1 2457
spec 4391 8823 9637
mp 121 9638 1021
spec 259 1 1021
spec 258 6 9640
mp 9580 9641 9584
mp 9636 9639 9642
mp 9569 9632 9643
intro 9644
mp 9572 9586 9645
intro 9646
mp 9575 9576 9647
intro 9648
intro 9649
mp 121 1021 1021
intro 9651
intro 9652
mp 273 1021 9653
intro 9654
dne 9655
mp 121 9650 9656
intro 9657
mp 271 1021 1021
intro 9659
intro 9660
mp 273 1021 9661
intro 9662
dne 9663
mp 271 9658 9664
intro 9665
mp 274 1021 1021
intro 9667
intro 9668
mp 276 1021 9669
intro 9670
dne 9671
mp 274 9666 9672
intro 9673
mp 276 1021 2654
intro 9675
dne 9676
mp 229 9674 9677
intro 9678
mp 277 9679 1021
mp 9552 1021 9680
intro 9681
gen 9682
mp 279 1021 9683
intro 9684
dne 9685
intro 9686
gen 9687
mp 9479 9536 9688
gen 9689
mp 282 9462 9690
intro 9691
+ 4952 1
= 9693 69
imp 9694 89
all 9695
imp 9696 89
= 25 4952
imp 9698 89
all 9699
imp 9700 89
= 113 5799
imp 9702 89
all 9703
imp 9704 89
+ 5799 1
= 9706 5
imp 9707 89
all 9708
imp 9709 89
imp 9710 121
imp 9705 9711
spec 4392 4949 4393
spec 9712 59 9713
= 5 4949
spec 4231 4949 4232
= 1 4952
refl 4949
law 9718
subst 9717 4949 5 4975 9719
mp 9715 9716 9720
mp 9701 9714 9721
= 9706 148
imp 9723 89
all 9724
imp 9725 89
imp 229 9726
imp 6642 9727
= 147 5810
imp 9729 89
all 9730
imp 9731 89
imp 108 9732
imp 4444 9733
all 9734
= 717 112
imp 9736 89
all 9737
imp 9738 89
* 364 17
+ 9740 1
= 9741 148
imp 9742 89
all 9743
imp 9744 89
imp 108 9745
imp 9739 9746
all 9747
all 9748
spec 157 5 1021
spec 9749 5 9750
spec 9735 51 9751
spec 9728 1 9752
mp 2689 9753 2691
mp 229 9754 1021
mp 9697 9722 9755
intro 9756
gen 9757
gen 9758
mp 260 9692 9759
intro 9760
+ 7573 1
= 9762 7571
imp 9763 89
all 9764
imp 9765 89
= 5677 18
imp 9767 89
all 9768
imp 9769 89
imp 9770 4389
all 9771
spec 166 5 1021
spec 9772 1 9773
spec 164 51 9774
= 169 7571
imp 9776 89
all 9777
imp 9778 89
= 9762 168
imp 9780 89
all 9781
imp 9782 89
+ 5962 1
= 9784 283
imp 9785 89
all 9786
imp 9787 89
= 9784 5
imp 9789 89
all 9790
imp 9791 89
imp 2754 9792
imp 9788 9793
+ 1902 1
= 9795 17
imp 9796 89
all 9797
imp 9798 89
= 9795 5
imp 9800 89
all 9801
imp 9802 89
imp 108 9803
imp 9799 9804
all 9805
spec 125 7571 1021
spec 9806 6 9807
spec 9794 7603 9808
= 7571 6
imp 7575 9792
spec 110 7571 1021
spec 9811 6 9812
subst 9411 6 5115 7592 9413
subst 7575 5115 6 9814 7572
mp 9810 9813 9815
mp 9783 9809 9816
= 7 7571
imp 9818 89
all 9819
imp 9820 89
= 665 168
imp 9822 89
all 9823
imp 9824 89
imp 186 2754
imp 9825 9826
spec 2767 193 2768
spec 9827 7603 9828
mp 173 9829 1021
= 193 7603
imp 7602 186
spec 110 193 1021
spec 9832 7603 9833
subst 7606 7603 216 7605 7620
subst 7602 216 7603 9835 7622
mp 9831 9834 9836
mp 9821 9830 9837
mp 9779 9817 9838
mp 9766 9775 9839
intro 9840
gen 9841
gen 9842
mp 253 9761 9843
intro 9844
= 5459 348
imp 9846 89
all 9847
imp 9848 89
* 112 64
= 9850 69
spec 9847 64 1021
* 127 1406
= 9853 1
* 238 5
* 5810 17
= 9856 6959
refl 9855
law 9858
subst 9857 238 17 1021 9859
= 1 9856
spec 6319 1 6320
spec 5845 5 9862
subst 9861 9855 9850 9863 9859
subst 9854 9855 69 9860 9864
mp 9851 9852 9865
intro 9866
mp 9849 1021 9867
intro 9868
gen 9869
mp 241 1021 9870
intro 9871
dne 9872
intro 9873
gen 9874
gen 9875
gen 9876
mp 250 9845 9877
intro 9878
+ 7131 1
= 9880 69
imp 9881 89
all 9882
imp 9883 89
= 216 7131
imp 9885 89
all 9886
imp 9887 89
= 9880 5
imp 9889 89
all 9890
imp 9891 89
imp 9892 229
imp 9888 9893
spec 9517 7131 9518
spec 9894 59 9895
= 51 7131
= 51 1
imp 9898 229
spec 110 51 1021
spec 9899 7131 9900
= 1 7131
refl 7131
law 9903
subst 9902 7131 51 7146 9904
mp 9897 9901 9905
mp 9888 9896 9906
= 9880 148
imp 9908 89
all 9909
imp 9910 89
imp 229 9911
imp 493 9912
= 4464 5810
imp 9914 89
all 9915
imp 9916 89
imp 108 9917
imp 359 9918
all 9919
spec 4479 5 4480
spec 9920 51 9921
spec 9913 1 9922
mp 225 9923 1021
mp 229 9924 1021
mp 9884 9907 9925
intro 9926
intro 9927
gen 9928
gen 9929
mp 237 9879 9930
intro 9931
imp 97 220
spec 175 0 1021
spec 9933 1 9934
mp 97 9935 6598
gen 9936
mp 221 9932 9937
intro 9938
spec 2767 1 2768
spec 6592 5 9940
spec 3183 1 3184
mp 108 9942 1021
mp 187 9943 1021
mp 186 9941 9944
mp 204 9945 1021
mp 2745 2746 9946
intro 9947
dne 9948
intro 9949
intro 9950
gen 9951
gen 9952
mp 215 9939 9953
intro 9954
mp 192 9138 1021
= 562 112
imp 9957 89
all 9958
imp 9959 89
spec 9958 1 1021
+ 561 5
= 9962 1
= 1 133
refl 135
law 9965
subst 9964 135 17 1021 9966
subst 4766 17 135 9967 4773
= 9962 128
+ 51 2463
+ 112 193
+ 127 6
= 1 9972
= 9972 1
+ 112 216
+ 127 5115
= 9976 1
+ 51 113
+ 51 2253
= 9979 216
spec 5352 1 5353
refl 9978
law 9982
subst 9980 113 2463 9981 9983
+ 127 216
+ 51 128
= 9985 9986
spec 5364 51 5365
spec 9987 1 9988
subst 9977 9978 9970 9984 9989
= 9972 128
refl 9971
law 9992
subst 9991 193 216 7622 9993
subst 9974 9975 9970 9990 9994
subst 9973 9971 9970 9995 9993
+ 5754 1
+ 5096 5
= 9998 1
+ 5096 1
= 10000 9986
spec 7006 112 7007
spec 10001 1 10002
subst 9999 9978 9970 9984 10003
= 9962 13
refl 665
law 10006
subst 10005 283 5754 5980 10007
subst 9963 9997 9970 10004 10008
subst 9963 9970 9971 9996 10009
subst 9969 193 5 8376 10010
subst 9963 135 17 9968 10011
mp 6587 9961 10012
intro 10013
mp 9960 1021 10014
intro 10015
gen 10016
mp 196 9956 10017
intro 10018
dne 10019
mp 6590 1021 10020
intro 10021
= 112 1
= 112 113
= 1 5966
refl 7578
law 10026
subst 10025 7578 17 7993 10027
subst 10024 0 1 9145 10028
subst 10023 25 5 1021 10029
mp 37 1021 10030
intro 10031
dne 10032
mp 6590 1021 10033
intro 10034
mp 192 10022 10035
intro 10036
dne 10037
mp 6590 1021 10038
intro 10039
gen 10040
mp 107 1021 10041
intro 10042
dne 10043
intro 10044
intro 10045
gen 10046
gen 10047
mp 211 9955 10048
intro 10049
imp 186 89
= 8 168
imp 10052 89
all 10053
imp 10054 89
imp 10051 10055
all 10056
imp 206 10057
all 10058
imp 97 89
imp 10060 9483
all 10061
ind 206
mp 97 1021 6598
intro 10064
dne 10065
intro 10066
gen 10067
mp 10062 10063 10068
= 25 283
imp 10070 89
all 10071
imp 10072 89
spec 175 1 1021
spec 174 17 10074
imp 9544 363
spec 10076 1 1021
= 562 6
imp 10078 89
all 10079
imp 10080 89
imp 635 10081
spec 175 17 1021
spec 10082 1 10083
mp 121 10084 1021
subst 2764 193 5 8376 10085
mp 6590 1021 10086
intro 10087
mp 272 10077 10088
mp 264 10075 10089
subst 9540 193 5 8376 10090
mp 10073 1021 10091
intro 10092
gen 10093
mp 196 9956 10094
intro 10095
dne 10096
mp 10055 1021 10097
intro 10098
spec 97 6 1021
subst 9466 0 1 9145 10100
mp 10055 1021 10101
intro 10102
mp 192 10099 10103
intro 10104
dne 10105
intro 10106
gen 10107
intro 10108
gen 10109
mp 10059 10069 10110
mp 207 10050 10111
intro 10112
= 193 0
imp 10114 89
= 6 193
imp 10116 89
all 10117
imp 10118 89
imp 10115 10119
imp 198 10120
all 10121
= 0 0
imp 10123 89
= 0 193
imp 10125 89
all 10126
imp 10127 89
imp 10124 10128
ind 198
refl 0
law 10131
mp 10123 1021 10132
intro 10133
dne 10134
intro 10135
mp 10129 10130 10136
= 193 193
spec 10117 1 1021
refl 193
law 10140
mp 10138 10139 10141
intro 10142
intro 10143
intro 10144
gen 10145
mp 10122 10137 10146
mp 199 10113 10147
intro 10148
mp 186 9941 1021
spec 110 1 1021
spec 109 5 10151
subst 3214 5 1 1021 3216
mp 3690 10152 10153
mp 204 10150 10154
mp 2745 2746 10155
intro 10156
intro 10157
gen 10158
gen 10159
mp 190 10149 10160
intro 10161
nz 1
law 10163
+ 5 193
= 10165 7576
+ 1 6
= 10167 7608
= 6 0
imp 10168 10169
+ 1 168
= 10171 13
= 168 5
imp 10172 10173
all 10174
spec 46 193 1021
spec 10175 0 10176
spec 10170 5 10177
+ 17 6
= 10179 1
= 1 7578
refl 7576
law 10182
subst 10181 7576 5 7582 10183
subst 7554 5 7576 10184 1021
+ 17 5115
= 10186 1
+ 17 216
= 10188 7564
spec 5205 51 5206
spec 10189 1 10190
subst 10187 6446 7551 7562 10191
= 10179 25
refl 10165
law 10194
subst 10193 193 216 7622 10195
subst 10180 6445 7551 10192 10196
subst 10180 7551 7 7597 10197
subst 10180 7 7576 10185 10198
mp 10166 10178 10199
mp 10114 10164 10200
mp 89 1021 10201
intro 10202
gen 10203
mp 179 1021 10204
intro 10205
dne 10206
intro 10207
gen 10208
mp 182 10162 10209
intro 10210
spec 9823 1 1021
+ 283 5
= 10213 193
= 1 135
refl 25
law 10216
subst 10215 25 5 1021 10217
subst 3214 5 25 10218 3216
= 10213 1
+ 51 42
s 25
s 135
= 1 10223
= 10223 1
+ 42 51
+ 5 112
+ 10227 51
= 10228 1
+ 1 7555
spec 6447 17 6449
+ 1 7573
+ 5 5962
= 10233 8
refl 10232
law 10235
subst 10234 7573 7555 7988 10236
+ 10227 1
= 10238 5203
spec 22 17 4898
spec 10239 51 10240
subst 10229 10232 10230 10237 10241
subst 10229 10230 10221 10231 10242
s 42
= 1 10228
+ 42 0
s 10246
+ 10227 0
s 10248
= 10249 193
add0 42
law 10251
refl 10247
law 10253
subst 10250 10246 42 10252 10254
addS 42 0
law 10256
subst 10229 10247 10244 10255 10257
refl 10226
law 10259
subst 10245 10226 10244 10258 10260
= 10223 193
spec 2464 1 2465
refl 10222
law 10264
subst 10262 25 42 10263 10265
subst 10225 10244 10226 10261 10266
subst 10225 10226 10221 10243 10267
subst 10224 10222 10221 10268 10265
+ 5754 5
= 10270 1
+ 51 135
= 10272 216
refl 7564
law 10274
subst 10273 25 42 10263 10275
= 9997 9978
spec 7006 17 7007
spec 10277 1 10278
subst 10271 7564 10221 10276 10279
= 10213 13
refl 169
law 10282
subst 10281 168 7555 8003 10283
subst 10220 7563 10221 10280 10284
subst 10220 10221 10222 10269 10285
subst 10214 25 5 10219 10286
mp 170 10212 10287
intro 10288
mp 9825 1021 10289
intro 10290
gen 10291
mp 107 1021 10292
intro 10293
dne 10294
intro 10295
gen 10296
gen 10297
mp 176 10211 10298
intro 10299
spec 130 1 1021
+ 113 5
= 10302 18
= 5677 113
= 2253 112
imp 10304 10305
= 2069 8
= 2068 5
imp 10307 10308
all 10309
spec 40 113 1021
spec 10310 17 10311
spec 10306 5 10312
+ 2253 17
= 10314 1
+ 1 10227
+ 133 5
= 1 10317
= 10317 1
+ 17 127
+ 10320 5
= 10321 1
+ 5 2463
spec 32 112 5221
+ 17 2253
= 10325 25
refl 5203
law 10327
subst 10326 113 2463 9981 10328
+ 10320 1
+ 17 128
= 10330 10331
spec 4855 112 4856
spec 10332 1 10333
subst 10322 5203 10323 10329 10334
subst 10322 10323 10316 10324 10335
= 10317 13
spec 5352 5 5353
refl 159
law 10339
subst 10337 135 10227 10338 10340
subst 10319 10238 10316 10336 10341
subst 10318 159 10316 10342 10340
+ 2463 5
+ 5 127
+ 10345 17
= 10346 1
+ 1 135
+ 5 133
= 10349 8
refl 10348
law 10351
subst 10350 135 10227 10338 10352
+ 10345 1
= 10354 5373
spec 22 112 4898
spec 10355 5 10356
subst 10347 10348 10316 10353 10357
= 10314 42
refl 10302
law 10360
subst 10359 113 2463 9981 10361
subst 10315 10344 10316 10358 10362
subst 10315 10316 159 10343 10363
subst 10315 159 18 1021 10364
mp 10303 10313 10365
mp 114 10301 10366
intro 10367
mp 132 1021 10368
intro 10369
gen 10370
mp 162 1021 10371
intro 10372
dne 10373
intro 10374
gen 10375
gen 10376
gen 10377
mp 167 10300 10378
intro 10379
* 364 112
+ 10381 1
= 10382 146
imp 10383 89
all 10384
imp 10385 89
* 512 127
+ 10387 1
= 10388 10381
imp 10389 89
all 10390
imp 10391 89
+ 5588 5459
+ 10381 10393
= 10394 146
spec 10390 10393 1021
+ 5611 64
+ 10387 10397
= 10398 6103
= 1 4735
refl 475
law 10401
subst 10400 475 127 1021 10402
subst 3636 127 475 10403 3638
* 4735 5
+ 5611 10405
+ 10387 10406
* 4735 1
= 10407 10408
= 1 2253
refl 113
law 10411
subst 10410 113 17 1021 10412
subst 4766 17 113 10413 4773
= 10407 1
+ 5588 5725
+ 4779 10416
+ 64 10417
* 475 113
* 4735 2253
= 1 10420
= 10420 1
+ 5 364
* 10423 2463
+ 17 512
* 10425 10345
= 10426 1
+ 64 5588
+ 4779 5725
+ 10428 10429
+ 1406 5611
* 127 512
+ 4798 10432
+ 10431 10433
= 10434 1
+ 5588 10429
+ 64 10436
+ 5611 10433
+ 1406 10438
= 10439 5628
+ 5611 4825
+ 4798 6991
= 10441 10442
spec 8047 4779 8048
spec 10443 5725 10444
refl 10437
law 10446
subst 10440 10436 10417 10445 10447
+ 10431 1
+ 1406 6991
= 10449 10450
spec 5745 5588 5746
spec 10451 10429 10452
subst 10435 10437 10418 10448 10453
* 5 2463
* 364 2463
+ 10455 10456
* 17 10345
* 512 10345
+ 10458 10459
= 10460 1
+ 10428 10456
+ 10431 10459
= 10463 10449
= 10459 1
+ 5112 10381
+ 5432 10387
= 10467 1
+ 4779 10381
+ 4798 10387
= 10470 4825
spec 5439 112 5440
refl 10469
law 10473
subst 10471 10381 5725 10472 10474
+ 1 10387
= 10467 10476
refl 10466
law 10478
subst 10477 5112 4779 5441 10479
subst 10468 10469 10429 10475 10480
* 512 8
+ 5432 5438
= 10482 10483
* 519 8
* 519 5
+ 10486 8191
= 10485 10487
all 10488
spec 74 364 1021
spec 10489 1 10490
spec 10484 112 10491
subst 10465 10466 10429 10481 10492
refl 10462
law 10494
subst 10464 10456 10429 10493 10495
+ 1 10459
= 10460 10497
= 10458 1
+ 59 5588
+ 69 5611
= 10501 7867
refl 10500
law 10503
subst 10502 59 64 7051 10504
spec 4966 1 4967
spec 72 112 10506
subst 10499 10500 10428 10505 10507
refl 10457
law 10509
subst 10498 10455 10428 10508 10510
subst 10461 10462 10430 10496 10511
* 10425 1
+ 70 5438
= 10513 10514
* 135 1
+ 238 59
= 10516 10517
all 10518
spec 80 5 1021
spec 10519 364 10520
spec 10515 2463 10521
subst 10427 10457 10430 10512 10522
subst 10427 10430 10418 10454 10523
* 10423 113
* 10425 2253
= 10526 10513
refl 10525
law 10528
subst 10527 113 2463 9981 10529
* 1 2253
= 10420 10531
spec 5058 5 5059
refl 10419
law 10534
subst 10532 475 10423 10533 10535
subst 10422 10525 10424 10530 10536
subst 10422 10424 10418 10524 10537
subst 10421 10419 10418 10538 10535
+ 4779 5588
+ 64 10540
+ 5725 10541
+ 4798 5611
+ 1406 10543
+ 10432 10544
= 10545 1
+ 5725 10540
+ 64 10547
+ 10432 10543
+ 1406 10549
= 10550 5628
= 10549 1
+ 5725 5588
+ 4779 10553
+ 10432 5611
+ 4798 10555
= 10556 4825
+ 10432 1
+ 1 10432
= 10558 10559
spec 15 5725 1021
spec 10560 5588 10561
refl 10554
law 10563
subst 10557 10553 10416 10562 10564
+ 10432 4825
+ 4798 10558
= 10566 10567
* 364 519
+ 10569 8
+ 10569 1
+ 5 10571
= 10570 10572
all 10573
spec 34 5725 1021
spec 10574 4779 10575
spec 10568 5588 10576
subst 10552 10554 10417 10565 10577
refl 10548
law 10579
subst 10551 10547 10417 10578 10580
+ 10432 5628
+ 1406 10558
= 10582 10583
spec 10574 64 10575
spec 10584 10540 10585
subst 10546 10548 10418 10581 10586
* 475 1
+ 5588 10588
+ 5725 10589
+ 10432 10406
= 10591 10558
= 10406 1
+ 64 4779
+ 5588 10594
+ 1406 4798
+ 5611 10596
= 10597 1
+ 5588 4779
+ 64 10599
+ 5611 4798
+ 1406 10601
= 10602 5628
spec 7868 4779 7869
refl 10600
law 10605
subst 10603 10599 10540 10604 10606
+ 5611 5628
= 10608 10450
spec 8047 64 8048
spec 10609 4779 10610
subst 10598 10600 10541 10607 10611
= 10406 6991
= 10405 1
* 10423 1
* 10425 5
= 10616 1
+ 59 5112
+ 69 5432
= 10619 1
+ 64 5112
+ 1406 5432
= 10622 5628
refl 10621
law 10624
subst 10623 5112 4779 5441 10625
= 10619 5445
refl 10618
law 10628
subst 10627 59 64 7051 10629
subst 10620 10621 10594 10626 10630
spec 10515 1 10521
subst 10617 10618 10594 10631 10632
= 10405 64
refl 10588
law 10635
subst 10634 475 10423 10533 10636
subst 10614 10615 10594 10633 10637
refl 10589
law 10639
subst 10613 10588 10594 10638 10640
subst 10593 10595 10541 10612 10641
refl 10590
law 10643
subst 10592 10589 10541 10642 10644
+ 1 10406
= 10407 10646
+ 10381 10589
refl 10648
law 10649
subst 10647 10381 5725 10472 10650
subst 10415 10590 10542 10645 10651
subst 10415 10542 10418 10587 10652
subst 10415 10418 10419 10539 10653
subst 10409 113 17 10414 10654
subst 10399 475 127 10404 10655
mp 10395 10396 10656
intro 10657
mp 10392 1021 10658
intro 10659
gen 10660
mp 116 1021 10661
intro 10662
dne 10663
mp 10386 1021 10664
intro 10665
gen 10666
mp 131 1021 10667
intro 10668
dne 10669
intro 10670
intro 10671
gen 10672
gen 10673
gen 10674
gen 10675
mp 158 10380 10676
intro 10677
+ 364 112
+ 10679 1
= 10680 133
imp 10681 89
all 10682
imp 10683 89
+ 512 127
+ 10685 1
= 10686 10679
imp 10687 89
all 10688
imp 10689 89
+ 10679 8
= 10691 133
spec 10688 8 1021
+ 10685 18
= 10694 2463
+ 4735 1
= 10694 10696
= 10694 1
+ 112 364
+ 5 10699
+ 1 10700
+ 475 113
+ 4735 2253
= 1 10703
= 10703 1
+ 10423 2463
+ 10425 10345
= 10707 1
+ 1 10699
+ 5 10709
spec 32 10699 5221
+ 364 2463
+ 5 10712
+ 512 10345
+ 17 10714
= 10715 25
= 10714 1
+ 1 10679
+ 5 10685
= 10719 8
spec 5058 112 5059
refl 10718
law 10722
subst 10720 10679 10699 10721 10723
+ 512 8
+ 5 1189
= 10725 10726
+ 519 8
+ 5 1065
= 10728 10729
all 10730
spec 34 364 1021
spec 10731 1 10732
spec 10727 112 10733
subst 10717 10718 10709 10724 10734
refl 10713
law 10736
subst 10716 10712 10709 10735 10737
+ 10425 1
+ 17 1189
= 10739 10740
spec 4855 364 4856
spec 10741 2463 10742
subst 10708 10713 10710 10738 10743
subst 10708 10710 10701 10711 10744
+ 10423 113
+ 10425 2253
= 10747 10739
refl 10746
law 10749
subst 10748 113 2463 9981 10750
+ 1 2253
= 10703 10752
refl 10702
law 10754
subst 10753 475 10423 10533 10755
subst 10705 10746 10706 10751 10756
subst 10705 10706 10701 10745 10757
subst 10704 10702 10701 10758 10755
+ 10699 13
+ 127 512
+ 10761 4907
= 10762 1
+ 1 10423
+ 112 10764
+ 5 10425
+ 127 10766
= 10767 1
+ 112 10423
+ 1 10769
+ 127 10425
+ 5 10771
= 10772 8
+ 127 25
= 10774 10331
spec 5364 5 5365
spec 10775 364 10776
refl 10770
law 10778
subst 10773 10769 10700 10777 10779
spec 5374 10423 5375
subst 10768 10770 10701 10780 10781
+ 364 13
+ 112 10783
+ 512 4907
+ 127 10785
= 10786 128
= 10785 1
+ 1 475
+ 5 4735
= 10790 8
refl 10789
law 10792
subst 10791 475 10423 10533 10793
spec 10727 5 10733
subst 10788 10789 10764 10794 10795
refl 10784
law 10797
subst 10787 10783 10764 10796 10798
+ 10761 1
+ 127 1189
= 10800 10801
+ 475 1
= 10803 5361
all 10804
spec 23 112 1021
spec 10805 364 10806
spec 10802 13 10807
subst 10763 10784 10765 10799 10808
subst 10763 10765 10701 10782 10809
+ 10699 8
+ 10761 18
= 10812 10800
refl 10811
law 10814
subst 10813 8 13 5163 10815
+ 1 18
= 10694 10817
refl 10691
law 10819
subst 10818 10679 10699 10721 10820
subst 10698 10811 10760 10816 10821
subst 10698 10760 10701 10810 10822
subst 10698 10701 10702 10759 10823
subst 10697 113 17 10414 10824
subst 10695 475 127 10404 10825
mp 10692 10693 10826
intro 10827
mp 10690 1021 10828
intro 10829
gen 10830
mp 116 1021 10831
intro 10832
dne 10833
mp 10684 1021 10834
intro 10835
gen 10836
mp 131 1021 10837
intro 10838
dne 10839
intro 10840
intro 10841
gen 10842
gen 10843
gen 10844
gen 10845
mp 145 10678 10846
intro 10847
= 5372 17
spec 9737 8 1021
+ 364 18
= 10851 1
= 10851 13
= 1 2068
subst 10854 2253 112 1021 2260
refl 112
law 10856
subst 6789 112 2253 10855 10857
+ 1 10345
+ 2068 5
= 1 10860
= 10860 1
+ 2460 5
= 10863 1
+ 5 3670
spec 32 127 5221
+ 17 475
= 10867 25
spec 5128 1 5129
refl 5373
law 10870
subst 10868 128 3670 10869 10871
+ 2460 1
+ 17 717
= 10873 10874
spec 4855 127 4856
spec 10875 1 10876
subst 10864 5373 10865 10872 10877
subst 10864 10865 10859 10866 10878
= 10860 13
spec 5128 5 5129
refl 5677
law 10882
subst 10880 2253 10345 10881 10883
subst 10862 10354 10859 10879 10884
subst 10861 5677 10859 10885 10883
+ 127 13
+ 364 4907
= 10888 1
+ 5 2068
= 10890 8
refl 10752
law 10892
subst 10891 2253 10345 10881 10893
all 10727
spec 34 127 1021
spec 10895 1 10896
spec 5363 5 10897
subst 10889 10752 10859 10894 10898
= 10851 717
refl 5372
law 10901
subst 10900 8 13 5163 10902
subst 10852 10887 10859 10899 10903
subst 10852 10859 5677 10886 10904
subst 10853 2253 112 10858 10905
subst 10852 113 17 10414 10906
mp 10849 10850 10907
intro 10908
mp 9739 1021 10909
intro 10910
gen 10911
mp 116 1021 10912
intro 10913
dne 10914
mp 4389 1021 10915
intro 10916
gen 10917
mp 116 1021 10918
intro 10919
dne 10920
intro 10921
intro 10922
gen 10923
gen 10924
gen 10925
mp 126 10848 10926
intro 10927
= 7576 1
spec 106 0 1021
= 7578 1
subst 10931 5 1 1021 7582
mp 10929 10930 10932
intro 10933
intro 10934
gen 10935
gen 10936
mp 111 10928 10937
intro 10938
= 7603 193
spec 100 51 1021
= 1 6
subst 10942 193 216 7622 10141
subst 7607 216 193 10943 7605
mp 10940 10941 10944
intro 10945
gen 10946
mp 103 10939 10947
intro 10948
spec 95 1 1021
spec 3 1 1021
mp 3 10950 10951
intro 10952
gen 10953
mp 98 10949 10954
intro 10955
= 7608 1
spec 90 0 1021
mp 10957 10958 7612
intro 10959
gen 10960
mp 93 10956 10961
intro 10962
* 69 193
* 5 193
* 17 10965
= 10964 10966
imp 84 10967
all 10968
* 59 0
* 1 0
* 5 10971
= 10970 10972
ind 84
* 69 0
= 10975 1
* 5 0
* 17 0
= 10978 70
= 1 10977
mul0 1
law 10981
refl 10971
law 10983
subst 10980 10971 0 10982 10984
refl 10977
law 10986
subst 10979 0 10971 10985 10987
= 1 10978
mul0 5
law 10990
subst 10989 10977 0 10991 10987
subst 9139 10977 10972 10988 10992
mul0 59
law 10994
subst 10976 0 10972 10993 10995
mp 10973 10974 10996
* 348 6
= 10998 1
+ 82 69
* 348 5
+ 11001 348
= 11002 1
+ 83 69
+ 8298 348
= 11005 1
+ 59 5
* 17 11007
+ 69 17
* 112 11009
= 11010 238
* 17 6
= 1 11012
mulS 5 1
law 11014
refl 10965
law 11016
subst 11013 10965 11007 11015 11017
refl 11008
law 11019
subst 11011 11007 10965 11018 11020
= 1 11010
+ 69 1
* 112 11023
+ 8298 238
= 11024 11025
spec 5813 59 5814
spec 11026 5 11027
subst 11022 11008 11004 11028 11020
subst 11006 11008 10966 11021 11029
= 11002 7356
refl 11000
law 11032
subst 11031 82 83 1021 11033
subst 11003 11004 10966 11030 11034
mulS 69 1
law 11036
subst 10999 11000 10966 11035 11037
intro 11038
gen 11039
mp 10969 10997 11040
gen 11041
gen 11042
mp 87 10963 11043
intro 11044
* 1756 5
= 11046 1
* 1 18
* 5 1756
= 11049 1
+ 6959 64
+ 5588 1406
= 11052 1
+ 70 64
+ 148 1406
+ 148 1
= 11055 11056
spec 66 1 1021
spec 65 5 11058
refl 11054
law 11060
subst 11057 64 59 11059 11061
+ 1 1406
= 11052 11063
spec 65 17 11058
refl 11051
law 11066
subst 11064 6959 70 11065 11067
subst 11053 11054 77 11062 11068
* 5 113
+ 5588 59
= 11070 11071
spec 73 17 5003
spec 11072 5 11073
subst 11050 11051 77 11069 11074
* 1756 1
* 1 1756
= 11076 11077
spec 66 18 1021
spec 11078 1 11079
subst 11047 11048 77 11075 11080
gen 11081
gen 11082
gen 11083
mp 81 11045 11084
intro 11085
* 17 10165
* 17 193
+ 69 11088
= 11087 11089
imp 72 11090
all 11091
* 5 7608
+ 59 10977
= 11093 11094
ind 72
* 17 7576
= 11097 1
= 69 1
+ 59 0
+ 69 0
= 11101 11023
refl 11100
law 11103
subst 11102 0 10977 10992 11104
= 1 11101
add0 59
law 11107
subst 11106 11100 59 11108 11104
subst 11099 11100 11094 11105 11109
= 11097 70
refl 11093
law 11112
subst 11111 7608 1 7612 11113
subst 11098 59 11094 11110 11114
mp 11095 11096 11115
* 112 10179
= 11117 1
* 17 9
s 18
* 112 11120
= 11121 1
+ 68 17
* 112 18
+ 11124 112
= 11125 1
+ 71 17
+ 348 148
+ 11128 112
= 11129 1
+ 70 17
+ 69 11131
+ 148 112
+ 348 11133
+ 348 1
= 11134 11135
* 112 6
= 1 11137
mulS 17 1
law 11139
refl 11088
law 11141
subst 11138 11088 11131 11140 11142
refl 11132
law 11144
subst 11136 11131 11088 11143 11145
+ 11128 1
+ 348 11056
= 11147 11148
+ 5583 5
+ 11150 1
+ 5583 8
= 11151 11152
all 11153
spec 23 69 1021
spec 11154 70 11155
spec 11149 17 11156
subst 11130 11132 11089 11146 11157
= 11125 2463
refl 11123
law 11160
subst 11159 68 71 1021 11161
subst 11126 11127 11089 11158 11162
mulS 17 8
law 11164
subst 11122 11123 11089 11163 11165
= 11117 238
addS 5 1
law 11168
refl 11087
law 11170
subst 11167 10165 9 11169 11171
subst 11118 11119 11089 11166 11172
intro 11173
gen 11174
mp 11092 11116 11175
gen 11176
gen 11177
mp 75 11086 11178
intro 11179
= 10965 9165
imp 65 11181
all 11182
= 10971 48
ind 65
= 10977 1
* 0 5
= 1 11187
spec 49 1 1021
refl 48
law 11190
subst 11188 48 0 11189 11191
subst 11186 0 48 11192 10982
mp 11184 11185 11193
= 11012 1
= 11009 1
+ 64 5
* 6 17
= 1 11198
spec 62 1 1021
spec 61 5 11200
refl 9165
law 11202
subst 11199 9165 11197 11201 11203
= 11009 42
refl 11007
law 11206
subst 11205 59 64 1021 11207
subst 11196 11197 9165 11204 11208
subst 11195 11007 9165 11209 11015
intro 11210
gen 11211
mp 11183 11194 11212
gen 11213
mp 67 11180 11214
intro 11215
* 6 193
+ 10965 193
= 11217 11218
imp 61 11219
all 11220
+ 10971 0
= 9289 11222
ind 61
= 9293 1
+ 10977 0
= 1 11226
add0 10971
law 11228
refl 11222
law 11230
subst 11227 11222 10971 11229 11231
subst 9139 10971 11222 11232 10985
subst 11225 0 11222 11233 9297
mp 11223 11224 11234
* 168 6
= 11236 1
+ 774 168
= 11238 1
+ 60 6
+ 69 5
+ 11241 168
= 11242 1
+ 60 5
s 11244
+ 11241 17
s 11246
= 11247 1
+ 11007 1
s 11249
+ 11009 5
s 11251
= 11252 1
+ 11007 193
+ 11009 6
= 11255 10167
refl 11254
law 11257
subst 11256 11007 10965 11018 11258
= 1 11255
addS 11007 1
law 11261
subst 11260 11254 11250 11262 11258
subst 11253 11254 11218 11259 11263
= 11247 193
+ 11241 1
+ 11023 5
= 11266 11267
+ 445 1
+ 11135 5
= 11269 11270
all 11271
spec 29 59 1021
spec 11272 1 11273
spec 11268 5 11274
refl 11245
law 11276
subst 11265 11244 11249 11275 11277
subst 11248 11250 11218 11264 11278
addS 60 5
law 11280
subst 11243 11245 11218 11279 11281
= 11238 10171
subst 11283 58 60 1021 9420
subst 11239 11240 11218 11282 11284
mulS 6 1
law 11286
subst 11237 9418 11218 11285 11287
intro 11288
gen 11289
mp 11221 11235 11290
gen 11291
mp 63 11216 11292
intro 11293
* 51 193
= 11295 193
imp 56 11296
all 11297
* 51 0
= 11299 0
ind 56
mul0 51
law 11302
mp 11300 11301 11303
* 51 6
= 11305 1
+ 55 51
+ 754 51
= 11308 1
+ 55 0
s 11310
+ 754 0
s 11312
= 11313 1
s 55
= 755 193
refl 11315
law 11317
subst 11316 55 1 1021 11318
= 11313 193
add0 55
law 11321
refl 11311
law 11323
subst 11320 11310 55 11322 11324
subst 11314 11315 193 11319 11325
addS 55 0
law 11327
subst 11309 11311 193 11326 11328
mulS 51 1
law 11330
subst 11306 11307 193 11329 11331
intro 11332
gen 11333
mp 11298 11304 11334
mp 57 11294 11335
intro 11336
= 4949 1
+ 10971 1
+ 10977 5
= 11340 1
= 11340 13
refl 11339
law 11343
subst 11342 10971 0 10982 11344
subst 11341 2 1 10951 11345
mulS 1 0
law 11347
subst 11338 11339 1 11346 11348
gen 11349
mp 54 11337 11350
intro 11351
* 0 193
= 11353 0
imp 49 11354
all 11355
* 0 0
= 11357 0
ind 49
mul0 0
law 11360
mp 11358 11359 11361
* 0 6
= 11363 1
+ 48 0
+ 11187 0
= 11366 1
add0 48
law 11368
subst 11367 48 0 1021 11369
mulS 0 1
law 11371
subst 11364 11365 0 11370 11372
intro 11373
gen 11374
mp 11356 11362 11375
mp 50 11352 11376
intro 11377
= 113 25
imp 11379 3667
= 128 8
= 127 5
imp 11381 11382
all 11383
spec 40 17 1021
spec 11384 5 11385
spec 11380 1 11386
= 135 1
= 10227 1
spec 14 5 7604
subst 11389 13 8 11390 1021
subst 11388 42 8 11391 10263
mp 36 11387 11392
intro 11393
gen 11394
gen 11395
gen 11396
mp 47 11378 11397
intro 11398
+ 17 193
= 11400 10165
imp 11401 37
imp 38 11402
all 11403
= 7576 7608
imp 11405 104
ind 38
subst 10931 7608 1 7612 1021
subst 3180 7576 1 11408 10184
intro 11409
mp 11406 11407 11410
= 10222 9
inj 25 8
law 11413
+ 112 6
= 11415 1
subst 11416 10165 9 11169 1021
= 1 11415
addS 17 1
law 11419
refl 11400
law 11421
subst 11418 11400 10222 11420 11422
subst 10225 11400 9 11417 11423
mp 11412 11414 11424
mp 36 1021 11425
intro 11426
intro 11427
gen 11428
mp 11404 11411 11429
gen 11430
gen 11431
mp 41 11399 11432
intro 11433
+ 112 18
= 11435 1
+ 1756 5
= 11437 1
+ 4907 1
+ 17 112
+ 11440 1
= 11441 5655
spec 4855 17 4856
spec 11442 1 11443
= 11437 13
spec 2464 5 2465
refl 19
law 11447
subst 11445 18 4907 11446 11448
subst 11438 11439 31 11444 11449
= 1 11437
+ 1756 1
= 11452 5654
spec 5679 5 5680
spec 11453 1 11454
subst 11451 19 20 11455 11448
subst 11436 19 31 11450 11456
gen 11457
gen 11458
gen 11459
mp 35 11434 11460
intro 11461
+ 17 13
+ 135 17
= 1 11464
spec 5679 1 5680
spec 4854 5 11466
refl 26
law 11468
subst 11465 26 11463 11467 11469
= 11435 113
refl 20
law 11472
subst 11471 8 13 5163 11473
subst 11436 11463 26 11470 11474
subst 11438 20 26 11475 11455
gen 11476
gen 11477
gen 11478
mp 30 11462 11479
intro 11480
+ 18 193
+ 17 10165
= 11482 11483
imp 21 11484
all 11485
+ 8 0
+ 5 7608
= 11487 11488
ind 21
+ 18 0
= 11491 1
= 18 25
= 1 7576
refl 7608
law 11495
subst 11494 7608 1 7612 11496
refl 8
law 11498
subst 11493 1 7608 11497 11499
add0 8
law 11501
subst 11492 8 11488 11500 11502
mp 11489 11490 11503
+ 1756 6
= 11505 1
s 19
s 11437
= 11508 1
s 20
s 11435
= 11511 1
+ 17 9
+ 112 11120
= 11514 113
= 1 10179
subst 11516 10165 9 11169 10195
refl 11513
law 11518
subst 11515 9 10165 11517 11519
= 1 11514
addS 17 8
law 11522
subst 11521 11513 11510 11523 11519
subst 11512 11513 11483 11520 11524
= 11508 193
refl 11507
law 11527
subst 11526 19 20 1021 11528
subst 11509 11510 11483 11525 11529
addS 18 1
law 11531
subst 11506 11507 11483 11530 11532
intro 11533
gen 11534
mp 11486 11504 11535
gen 11536
gen 11537
mp 24 11481 11538
intro 11539
= 10165 7546
imp 14 11541
all 11542
= 7608 2
ind 14
+ 0 5
= 1 11546
refl 2
law 11548
subst 11547 2 1 10951 11549
subst 10929 1 2 11550 7612
mp 11544 11545 11551
= 11120 1
s 13
= 1 7549
spec 11 1 1021
spec 10 5 11556
subst 11555 7546 11554 11557 7624
= 11120 193
refl 9
law 11560
subst 11559 8 13 1021 11561
subst 11553 11554 7546 11558 11562
subst 10180 9 7546 11563 11169
intro 11564
gen 11565
mp 11543 11552 11566
gen 11567
mp 16 11540 11568
intro 11569
+ 6 193
s 10165
= 11571 11572
imp 10 11573
all 11574
+ 193 0
= 11576 7609
ind 10
+ 6 0
= 11579 1
subst 10116 1 7608 11497 10141
add0 193
law 11582
subst 11580 193 7609 11581 11583
mp 11577 11578 11584
+ 168 6
= 11586 1
s 7
s 7552
= 11589 1
s 9
s 11120
= 11592 193
refl 11591
law 11594
subst 11593 9 10165 11517 11595
= 11589 193
refl 11588
law 11598
subst 11597 7 9 1021 11599
subst 11590 11591 11572 11596 11600
addS 6 1
law 11602
subst 11587 11588 11572 11601 11603
intro 11604
gen 11605
mp 11575 11585 11606
gen 11607
mp 12 11570 11608
intro 11609
+ 0 193
= 11611 193
imp 3 11612
all 11613
+ 0 0
= 11615 0
ind 3
add0 0
law 11618
mp 11616 11617 11619
+ 0 6
= 11621 1
s 2
s 11546
= 11624 193
refl 11623
law 11626
subst 11625 2 1 1021 11627
addS 0 1
law 11629
subst 11622 11623 193 11628 11630
intro 11631
gen 11632
mp 11614 11620 11633
mp 4 11610 11634"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n1 + n5) = (n0 + (Nat.succ 0))) → False)) → False) → ((n1 + n2) = (n0 + (Nat.succ 0)))) → ((((∀ n5 : Nat, ((((n0 + (Nat.succ 0)) + n5) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n1) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n0) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n4 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n1 + n6) = (n0 + (Nat.succ 0))) → False)) → False) → ((n1 + n2) = (n0 + (Nat.succ 0)))) → ((((∀ n6 : Nat, ((((n0 + (Nat.succ 0)) + n6) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n3) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n5 + n6) = (n4 * n3)) → False)) → False))))))))))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n1 + n5) = (n0 + (Nat.succ 0)))) → ((n1 + n2) = (n0 + (Nat.succ 0)))) ∧ ((∃ n5 : Nat, (((n0 + (Nat.succ 0)) + n5) = n1)) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n2)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n2))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ n0) + n7) = n1)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n0)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n0) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (n4 = (n5 * n6)))))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n1 + n6) = (n0 + (Nat.succ 0)))) → ((n1 + n2) = (n0 + (Nat.succ 0)))) ∧ ((∃ n6 : Nat, (((n0 + (Nat.succ 0)) + n6) = n1)) → (n2 = 0))) → ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → (n3 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n3) = n7))))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n2)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n2))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)))))))) → (∃ n6 : Nat, ((n5 + n6) = (n4 * n3))))))))))))))) :=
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
