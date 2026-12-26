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
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
+ 10 2
v n3
= 11 12
imp 13 6
all 14
imp 15 6
v n1
* 1 17
s 18
= 11 19
imp 20 6
all 21
imp 22 6
v n2
* 2 19
+ 25 1
= 24 26
imp 27 6
all 28
imp 29 6
imp 30 6
imp 23 31
imp 32 6
s 24
+ 34 2
v n9
= 35 36
imp 37 6
all 38
imp 39 6
s 17
+ 41 2
* 34 12
s 43
= 42 44
imp 45 6
all 46
imp 47 6
* 2 44
+ 49 17
= 4 50
imp 51 6
all 52
imp 53 6
imp 54 6
imp 48 55
imp 56 6
* 34 17
s 58
+ 59 2
s 34
* 61 12
s 62
= 60 63
imp 64 6
all 65
imp 66 6
* 2 63
+ 68 58
= 4 69
imp 70 6
all 71
imp 72 6
imp 73 6
imp 67 74
imp 75 6
imp 57 76
imp 40 77
all 78
all 79
s 4
+ 81 2
v n7
s 83
* 84 17
s 85
= 82 86
imp 87 6
all 88
imp 89 6
* 2 86
+ 91 4
= 24 92
imp 93 6
all 94
imp 95 6
imp 96 6
imp 90 97
imp 98 6
imp 99 6
imp 80 100
imp 101 6
imp 102 6
imp 33 103
imp 104 6
imp 105 6
all 106
imp 107 6
imp 108 6
all 109
imp 110 6
v n6
s 112
+ 113 2
v n5
= 114 115
imp 116 6
all 117
imp 118 6
= 2 0
imp 119 120
+ 115 2
= 122 112
imp 123 6
all 124
imp 125 6
v n8
+ 127 12
= 128 36
v n14
= 35 130
imp 131 6
all 132
imp 133 6
imp 134 77
all 135
all 136
s 115
+ 138 2
v n12
s 140
* 141 17
s 142
= 139 143
imp 144 6
all 145
imp 146 6
* 2 143
+ 148 115
= 24 149
imp 150 6
all 151
imp 152 6
imp 153 6
imp 147 154
imp 155 6
imp 156 6
imp 137 157
imp 158 6
imp 159 6
imp 33 160
imp 161 6
imp 162 6
all 163
imp 164 6
imp 165 6
all 166
imp 167 6
v n13
= 35 169
imp 170 6
all 171
imp 172 6
imp 173 77
all 174
all 175
v n11
s 177
* 178 17
s 179
= 82 180
imp 181 6
all 182
imp 183 6
* 2 180
+ 185 4
= 24 186
imp 187 6
all 188
imp 189 6
imp 190 6
imp 184 191
imp 192 6
imp 193 6
imp 176 194
imp 195 6
imp 196 6
imp 33 197
imp 198 6
imp 199 6
all 200
imp 201 6
imp 202 6
all 203
imp 204 6
= 35 127
imp 206 6
all 207
imp 208 6
imp 209 77
all 210
all 211
s 12
+ 213 2
* 113 17
s 215
= 214 216
imp 217 6
all 218
imp 219 6
* 2 216
+ 221 12
= 24 222
imp 223 6
all 224
imp 225 6
imp 226 6
imp 220 227
imp 228 6
imp 229 6
imp 212 230
imp 231 6
imp 232 6
imp 33 233
imp 234 6
imp 235 6
all 236
imp 237 6
imp 238 6
all 239
imp 240 6
* 17 2
* 242 4
= 243 24
imp 244 6
imp 241 245
imp 246 6
imp 247 6
imp 205 248
imp 249 6
imp 250 6
imp 168 251
imp 252 6
imp 253 6
imp 129 254
imp 255 6
imp 256 6
all 257
imp 258 6
imp 259 6
all 260
imp 261 6
imp 262 6
all 263
imp 264 6
imp 265 6
all 266
imp 267 6
imp 126 268
imp 269 6
imp 121 270
imp 271 6
= 12 242
imp 273 6
imp 272 274
imp 275 6
imp 276 6
imp 111 277
imp 278 6
imp 279 6
all 280
imp 281 6
imp 282 6
all 283
imp 284 6
= 35 83
imp 286 6
all 287
imp 288 6
* 17 127
s 290
+ 291 2
= 292 63
imp 293 6
all 294
imp 295 6
+ 68 290
= 4 297
imp 298 6
all 299
imp 300 6
imp 301 6
imp 296 302
imp 303 6
imp 57 304
imp 289 305
all 306
all 307
* 138 17
s 309
= 214 310
imp 311 6
all 312
imp 313 6
* 2 310
+ 315 12
= 24 316
imp 317 6
all 318
imp 319 6
imp 320 6
imp 314 321
imp 322 6
imp 323 6
imp 308 324
imp 325 6
imp 326 6
imp 33 327
imp 328 6
imp 329 6
all 330
imp 331 6
imp 332 6
all 333
imp 334 6
= 35 17
imp 336 6
all 337
imp 338 6
imp 335 339
imp 285 340
imp 16 341
imp 9 342
all 343
all 344
all 345
all 346
* 81 17
s 348
= 214 349
imp 350 6
all 351
imp 352 6
* 2 349
+ 354 12
= 24 355
imp 356 6
all 357
imp 358 6
imp 359 6
imp 353 360
imp 361 6
= 35 112
imp 363 6
all 364
imp 365 6
* 34 83
s 367
= 42 368
imp 369 6
all 370
imp 371 6
* 2 368
+ 373 17
= 127 374
imp 375 6
all 376
imp 377 6
imp 378 6
imp 372 379
imp 380 6
imp 381 57
imp 366 382
all 383
all 384
imp 385 6
imp 362 386
imp 387 6
imp 388 6
all 389
imp 390 6
imp 391 6
all 392
imp 393 6
all 394
all 395
all 396
all 397
= 4 0
imp 399 6
= 11 4
imp 401 6
all 402
imp 403 6
= 139 4
imp 405 6
all 406
imp 407 6
= 24 0
imp 408 409
+ 4 2
= 411 115
imp 412 6
all 413
imp 414 6
+ 83 12
= 416 127
= 139 180
imp 418 6
all 419
imp 420 6
+ 185 115
= 24 422
imp 423 6
all 424
imp 425 6
imp 426 6
imp 421 427
imp 428 6
imp 429 6
imp 176 430
imp 431 6
imp 432 6
imp 33 433
imp 434 6
imp 435 6
all 436
imp 437 6
imp 438 6
all 439
imp 440 6
= 35 140
imp 442 6
all 443
imp 444 6
imp 445 77
all 446
all 447
v n10
s 449
* 450 17
s 451
= 82 452
imp 453 6
all 454
imp 455 6
* 2 452
+ 457 4
= 24 458
imp 459 6
all 460
imp 461 6
imp 462 6
imp 456 463
imp 464 6
imp 465 6
imp 448 466
imp 467 6
imp 468 6
imp 33 469
imp 470 6
imp 471 6
all 472
imp 473 6
imp 474 6
all 475
imp 476 6
* 242 112
= 478 24
imp 479 6
imp 241 480
imp 481 6
imp 482 6
imp 477 483
imp 484 6
imp 485 6
imp 441 486
imp 487 6
imp 488 6
imp 417 489
imp 490 6
imp 491 6
all 492
imp 493 6
imp 494 6
all 495
imp 496 6
imp 497 6
all 498
imp 499 6
imp 500 6
all 501
imp 502 6
imp 415 503
imp 504 6
imp 410 505
imp 506 6
= 82 216
imp 508 6
all 509
imp 510 6
+ 221 4
= 24 512
imp 513 6
all 514
imp 515 6
imp 516 6
imp 511 517
imp 518 6
imp 519 6
imp 212 520
imp 521 6
imp 522 6
imp 33 523
imp 524 6
imp 525 6
all 526
imp 527 6
imp 528 6
all 529
imp 530 6
* 17 36
s 532
+ 533 2
= 534 63
imp 535 6
all 536
imp 537 6
+ 68 532
= 4 539
imp 540 6
all 541
imp 542 6
imp 543 6
imp 538 544
imp 545 6
imp 57 546
imp 209 547
all 548
all 549
imp 550 230
imp 551 6
imp 552 6
imp 33 553
imp 554 6
imp 555 6
all 556
imp 557 6
imp 558 6
all 559
imp 560 6
* 24 12
s 562
+ 563 2
= 564 17
imp 565 6
all 566
imp 567 6
imp 561 568
imp 531 569
imp 507 570
imp 404 571
imp 400 572
all 573
all 574
all 575
all 576
all 577
imp 578 6
imp 398 579
imp 580 6
imp 347 581"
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
= 127 0
imp 717 89
s 51
+ 719 1
= 720 127
imp 721 89
all 722
imp 723 89
+ 563 1
= 725 127
imp 726 89
all 727
imp 728 89
= 17 0
imp 729 730
= 128 364
imp 732 89
all 733
imp 734 89
+ 519 112
= 736 690
* 51 5
s 738
= 720 739
imp 740 89
all 741
imp 742 89
* 1 739
+ 744 51
= 17 745
imp 746 89
all 747
imp 748 89
imp 749 89
imp 743 750
imp 751 89
v n13
= 169 753
imp 754 89
all 755
imp 756 89
* 168 5
s 758
+ 759 1
s 168
* 761 112
s 762
= 760 763
imp 764 89
all 765
imp 766 89
* 1 763
+ 768 758
= 127 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 767 774
imp 775 89
imp 325 776
imp 757 777
all 778
all 779
v n11
s 781
* 782 5
s 783
= 725 784
imp 785 89
all 786
imp 787 89
* 1 784
+ 789 364
= 17 790
imp 791 89
all 792
imp 793 89
imp 794 89
imp 788 795
imp 796 89
imp 797 89
imp 780 798
imp 799 89
imp 800 89
imp 752 801
imp 802 89
imp 803 89
all 804
imp 805 89
imp 806 89
all 807
imp 808 89
v n12
= 169 810
imp 811 89
all 812
imp 813 89
imp 814 777
all 815
all 816
v n10
s 818
* 819 5
s 820
= 562 821
imp 822 89
all 823
imp 824 89
* 1 821
+ 826 127
= 17 827
imp 828 89
all 829
imp 830 89
imp 831 89
imp 825 832
imp 833 89
imp 834 89
imp 817 835
imp 836 89
imp 837 89
imp 752 838
imp 839 89
imp 840 89
all 841
imp 842 89
imp 843 89
all 844
imp 845 89
= 169 690
imp 847 89
all 848
imp 849 89
imp 850 777
all 851
all 852
s 512
* 854 5
s 855
= 665 856
imp 857 89
all 858
imp 859 89
* 1 856
+ 861 112
= 17 862
imp 863 89
all 864
imp 865 89
imp 866 89
imp 860 867
imp 868 89
imp 869 89
imp 853 870
imp 871 89
imp 872 89
imp 752 873
imp 874 89
imp 875 89
all 876
imp 877 89
imp 878 89
all 879
imp 880 89
* 59 512
= 882 17
imp 883 89
imp 881 884
imp 885 89
imp 886 89
imp 846 887
imp 888 89
imp 889 89
imp 809 890
imp 891 89
imp 892 89
imp 737 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 904 89
all 905
imp 906 89
imp 735 907
imp 908 89
imp 731 909
imp 910 89
= 562 856
imp 912 89
all 913
imp 914 89
+ 861 127
= 17 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 915 921
imp 922 89
imp 923 89
imp 853 924
imp 925 89
imp 926 89
imp 752 927
imp 928 89
imp 929 89
all 930
imp 931 89
imp 932 89
all 933
imp 934 89
v n9
* 5 936
s 937
+ 938 1
= 939 763
imp 940 89
all 941
imp 942 89
+ 768 937
= 127 944
imp 945 89
all 946
imp 947 89
imp 948 89
imp 943 949
imp 950 89
imp 325 951
imp 850 952
all 953
all 954
imp 955 870
imp 956 89
imp 957 89
imp 752 958
imp 959 89
imp 960 89
all 961
imp 962 89
imp 963 89
all 964
imp 965 89
* 17 112
s 967
+ 968 1
= 969 5
imp 970 89
all 971
imp 972 89
imp 966 973
imp 935 974
imp 911 975
imp 724 976
imp 718 977
all 978
all 979
all 980
all 981
all 982
hyp
mp 716 984 984
= 169 818
imp 986 89
all 987
imp 988 89
imp 989 777
all 990
all 991
s 690
* 993 5
s 994
= 562 995
imp 996 89
all 997
imp 998 89
* 1 995
+ 1000 127
= 17 1001
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
imp 999 1006
imp 1007 89
imp 1008 89
imp 992 1009
imp 1010 89
imp 1011 89
imp 752 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
s 519
+ 1021 1
= 1022 512
imp 1023 89
all 1024
imp 1025 89
imp 1026 191
+ 512 1
= 1028 519
imp 1029 89
all 1030
imp 1031 89
+ 936 112
= 1033 818
v n15
= 169 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 777
all 1040
all 1041
s 753
* 1043 5
s 1044
= 725 1045
imp 1046 89
all 1047
imp 1048 89
* 1 1045
+ 1050 364
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1049 1056
imp 1057 89
imp 1058 89
imp 1042 1059
imp 1060 89
imp 1061 89
imp 752 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
v n14
= 169 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 777
all 1076
all 1077
s 810
* 1079 5
s 1080
= 562 1081
imp 1082 89
all 1083
imp 1084 89
* 1 1081
+ 1086 127
= 17 1087
imp 1088 89
all 1089
imp 1090 89
imp 1091 89
imp 1085 1092
imp 1093 89
imp 1094 89
imp 1078 1095
imp 1096 89
imp 1097 89
imp 752 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
* 59 127
= 1107 17
imp 1108 89
imp 881 1109
imp 1110 89
imp 1111 89
imp 1106 1112
imp 1113 89
imp 1114 89
imp 1070 1115
imp 1116 89
imp 1117 89
imp 1034 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1032 1132
imp 1133 89
imp 1027 1134
imp 1135 89
* 112 127
= 1137 59
imp 1138 89
imp 1136 1139
imp 1140 89
imp 1141 89
imp 1020 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
= 216 364
imp 1151 89
all 1152
imp 1153 89
= 216 512
imp 1155 89
all 1156
imp 1157 89
= 720 364
imp 1159 89
all 1160
imp 1161 89
= 169 781
imp 1163 89
all 1164
imp 1165 89
imp 1166 777
all 1167
all 1168
s 936
* 1170 5
s 1171
= 562 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 127
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 89
imp 1169 1186
imp 1187 89
imp 1188 89
imp 752 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
+ 993 1
= 1198 519
imp 1199 89
all 1200
imp 1201 89
imp 1202 191
+ 519 1
= 1204 690
imp 1205 89
all 1206
imp 1207 89
+ 818 112
= 1209 781
v n16
= 169 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 777
all 1216
all 1217
s 1071
* 1219 5
s 1220
= 725 1221
imp 1222 89
all 1223
imp 1224 89
* 1 1221
+ 1226 364
= 17 1227
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
imp 1225 1232
imp 1233 89
imp 1234 89
imp 1218 1235
imp 1236 89
imp 1237 89
imp 752 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
= 562 1045
imp 1247 89
all 1248
imp 1249 89
+ 1050 127
= 17 1251
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
imp 1250 1256
imp 1257 89
imp 1258 89
imp 1042 1259
imp 1260 89
imp 1261 89
imp 752 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1270 1112
imp 1271 89
imp 1272 89
imp 1246 1273
imp 1274 89
imp 1275 89
imp 1210 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 1208 1290
imp 1291 89
imp 1203 1292
imp 1293 89
* 127 364
= 1295 59
imp 1296 89
imp 1294 1297
imp 1298 89
imp 1299 89
imp 1197 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
= 169 936
imp 1309 89
all 1310
imp 1311 89
* 5 818
s 1313
+ 1314 1
= 1315 763
imp 1316 89
all 1317
imp 1318 89
+ 768 1313
= 127 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 1319 1325
imp 1326 89
imp 325 1327
imp 1312 1328
all 1329
all 1330
* 1021 5
s 1332
= 665 1333
imp 1334 89
all 1335
imp 1336 89
* 1 1333
+ 1338 112
= 17 1339
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 1337 1344
imp 1345 89
imp 1346 89
imp 1331 1347
imp 1348 89
imp 1349 89
imp 752 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
s 1137
+ 1359 1
= 1360 5
imp 1361 89
all 1362
imp 1363 89
imp 1358 1364
imp 1308 1365
imp 1162 1366
imp 1158 1367
= 216 519
imp 1369 89
all 1370
imp 1371 89
= 720 512
imp 1373 89
all 1374
imp 1375 89
+ 1170 1
= 1377 690
imp 1378 89
all 1379
imp 1380 89
imp 1381 191
+ 690 1
= 1383 936
imp 1384 89
all 1385
imp 1386 89
+ 781 112
= 1388 810
v n17
= 169 1390
imp 1391 89
all 1392
imp 1393 89
imp 1394 777
all 1395
all 1396
s 1035
* 1398 5
s 1399
= 725 1400
imp 1401 89
all 1402
imp 1403 89
* 1 1400
+ 1405 364
= 17 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
imp 1404 1411
imp 1412 89
imp 1413 89
imp 1397 1414
imp 1415 89
imp 1416 89
imp 752 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
= 562 1221
imp 1426 89
all 1427
imp 1428 89
+ 1226 127
= 17 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 1429 1435
imp 1436 89
imp 1437 89
imp 1218 1438
imp 1439 89
imp 1440 89
imp 752 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1449 1112
imp 1450 89
imp 1451 89
imp 1425 1452
imp 1453 89
imp 1454 89
imp 1389 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 1387 1469
imp 1470 89
imp 1382 1471
imp 1472 89
= 112 59
imp 1474 89
imp 1473 1475
imp 1476 89
imp 1477 89
imp 846 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
* 5 781
s 1487
+ 1488 1
= 1489 763
imp 1490 89
all 1491
imp 1492 89
+ 768 1487
= 127 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1493 1499
imp 1500 89
imp 325 1501
imp 989 1502
all 1503
all 1504
= 665 995
imp 1506 89
all 1507
imp 1508 89
+ 1000 112
= 17 1510
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
imp 1509 1515
imp 1516 89
imp 1517 89
imp 1505 1518
imp 1519 89
imp 1520 89
imp 752 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1529 186
imp 1486 1530
imp 1376 1531
imp 1372 1532
all 1533
* 5 17
= 216 690
imp 1536 89
all 1537
imp 1538 89
= 720 112
imp 1540 89
all 1541
imp 1542 89
imp 1312 777
all 1544
all 1545
= 562 1333
imp 1547 89
all 1548
imp 1549 89
+ 1338 127
= 17 1551
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
imp 1550 1556
imp 1557 89
imp 1558 89
imp 1546 1559
imp 1560 89
imp 1561 89
imp 752 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
+ 819 1
= 1571 364
imp 1572 89
all 1573
imp 1574 89
imp 1575 191
+ 364 1
= 1577 818
imp 1578 89
all 1579
imp 1580 89
+ 690 112
= 1582 753
v n18
= 169 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 777
all 1589
all 1590
s 1211
* 1592 5
s 1593
= 725 1594
imp 1595 89
all 1596
imp 1597 89
* 1 1594
+ 1599 364
= 17 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 1598 1605
imp 1606 89
imp 1607 89
imp 1591 1608
imp 1609 89
imp 1610 89
imp 752 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
= 562 784
imp 1620 89
all 1621
imp 1622 89
+ 789 127
= 17 1624
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
imp 1623 1629
imp 1630 89
imp 1631 89
imp 780 1632
imp 1633 89
imp 1634 89
imp 752 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1643 1112
imp 1644 89
imp 1645 89
imp 1619 1646
imp 1647 89
imp 1648 89
imp 1583 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1581 1663
imp 1664 89
imp 1576 1665
imp 1666 89
imp 1667 1475
imp 1668 89
imp 1669 89
imp 1570 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
= 169 519
imp 1679 89
all 1680
imp 1681 89
* 5 810
s 1683
+ 1684 1
= 1685 763
imp 1686 89
all 1687
imp 1688 89
+ 768 1683
= 127 1690
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 1689 1695
imp 1696 89
imp 325 1697
imp 1682 1698
all 1699
all 1700
* 563 5
s 1702
= 665 1703
imp 1704 89
all 1705
imp 1706 89
* 1 1703
+ 1708 112
= 17 1709
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
imp 1707 1714
imp 1715 89
imp 1716 89
imp 1701 1717
imp 1718 89
imp 1719 89
imp 752 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 186
imp 1678 1729
imp 1543 1730
imp 1539 1731
all 1732
all 1733
+ 854 1
= 1735 364
imp 1736 89
all 1737
imp 1738 89
imp 1739 191
= 1577 512
imp 1741 89
all 1742
imp 1743 89
= 1582 936
= 725 1081
imp 1746 89
all 1747
imp 1748 89
+ 1086 364
= 17 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1749 1755
imp 1756 89
imp 1757 89
imp 1078 1758
imp 1759 89
imp 1760 89
imp 752 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1769 1646
imp 1770 89
imp 1771 89
imp 1745 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1744 1786
imp 1787 89
imp 1740 1788
imp 1789 89
imp 1790 1475
imp 1791 89
imp 1792 89
imp 1570 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
* 5 690
s 1802
+ 1803 1
= 1804 763
imp 1805 89
all 1806
imp 1807 89
+ 768 1802
= 127 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1808 1814
imp 1815 89
imp 325 1816
imp 1682 1817
all 1818
all 1819
imp 1820 1717
imp 1821 89
imp 1822 89
imp 752 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 186
imp 1801 1832
imp 1543 1833
imp 359 1834
all 1835
all 1836
all 1837
spec 1838 127 984
spec 1734 112 1839
spec 1534 1535 1840
spec 1368 1 1841
= 0 127
imp 1843 89
= 2 364
imp 1845 89
all 1846
imp 1847 89
= 0 1
imp 1849 89
imp 1850 229
imp 97 1851
spec 210 0 984
spec 1852 127 1853
spec 97 127 984
mp 1848 1854 1855
refl 0
law 1857
subst 191 0 127 984 1858
mp 717 984 1859
intro 1860
mp 1844 1856 1861
mp 1154 1842 1862
mp 724 1863 984
= 725 1333
imp 1865 89
all 1866
imp 1867 89
+ 1338 364
= 17 1869
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
imp 1868 1874
imp 1875 89
imp 1876 89
imp 1546 1877
imp 1878 89
imp 1879 89
imp 752 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
= 967 70
imp 1889 89
imp 1790 1890
imp 1891 89
imp 1892 89
imp 1888 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
spec 1148 5 984
= 1535 1535
imp 1900 89
imp 911 1901
imp 1902 89
imp 1903 89
imp 935 1904
imp 1905 89
spec 1896 17 984
mp 935 984 984
mp 911 984 984
refl 1535
law 1910
mp 1900 1909 1911
intro 1912
mp 1903 1908 1913
intro 1914
mp 1906 1907 1915
intro 1916
mp 1898 1899 1917
intro 1918
mp 1150 1864 1919
mp 966 1920 984
intro 1921
intro 1922
intro 1923
intro 1924
intro 1925
gen 1926
gen 1927
gen 1928
gen 1929
gen 1930
mp 983 985 1931
intro 1932
intro 1933
intro 1934
imp 363 268
imp 229 1936
all 1937
+ 364 17
+ 1939 1
= 1940 5
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
imp 1938 1945
imp 1946 89
imp 1947 89
imp 229 1948
imp 1949 89
imp 1950 89
all 1951
+ 512 112
+ 1953 1
= 1954 5
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
imp 271 1959
imp 1960 89
imp 1961 89
imp 229 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
spec 281 113 984
spec 1967 5 1968
= 562 1703
imp 1970 89
all 1971
imp 1972 89
+ 1708 127
= 17 1974
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
imp 1973 1979
imp 1980 89
* 168 690
s 1982
= 7 1983
imp 1984 89
all 1985
imp 1986 89
* 1 1983
+ 1988 5
= 936 1989
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1987 1994
imp 1995 89
imp 1996 325
imp 1682 1997
all 1998
all 1999
imp 2000 89
imp 1981 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 699 650
imp 683 2010
all 2011
all 2012
imp 2013 89
all 2014
= 1577 5
imp 2016 89
all 2017
imp 2018 89
= 8 364
imp 2020 89
all 2021
imp 2022 89
imp 2023 268
imp 229 2024
all 2025
= 1028 5
imp 2027 89
all 2028
imp 2029 89
imp 1996 650
imp 1682 2031
all 2032
all 2033
imp 2034 89
all 2035
imp 2036 89
imp 2030 2037
imp 2026 2038
imp 229 2039
= 1204 5
imp 2041 89
all 2042
imp 2043 89
* 168 936
s 2045
= 7 2046
imp 2047 89
all 2048
imp 2049 89
* 1 2046
+ 2051 5
= 818 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
imp 2050 2057
imp 2058 89
imp 2059 650
imp 511 2060
all 2061
all 2062
imp 2063 89
all 2064
imp 2065 89
imp 2044 2066
imp 271 2067
imp 229 2068
all 2069
= 1383 5
imp 2071 89
all 2072
imp 2073 89
= 781 521
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
imp 518 2079
imp 2080 89
imp 2081 650
imp 511 2082
all 2083
all 2084
imp 2085 89
all 2086
imp 2087 89
imp 2074 2088
imp 271 2089
imp 229 2090
all 2091
all 2092
spec 663 127 984
spec 2093 112 2094
spec 2070 17 2095
spec 2040 1 2096
mp 229 2097 984
mp 1938 2098 984
= 1577 1939
imp 2100 89
all 2101
imp 2102 89
= 1028 1953
imp 2104 89
all 2105
imp 2106 89
imp 1958 2030
imp 2107 2108
= 1204 17
imp 2110 89
all 2111
imp 2112 89
imp 108 2044
imp 2113 2114
all 2115
+ 127 5
spec 125 127 984
spec 2116 2117 2118
spec 2109 1 2119
= 2117 2117
spec 2101 5 984
refl 2117
law 2123
mp 2121 2122 2124
intro 2125
mp 2103 2120 2126
mp 1944 2127 984
mp 2019 2099 2128
= 725 856
imp 2130 89
all 2131
imp 2132 89
+ 861 364
= 17 2134
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
imp 2133 2139
imp 2140 89
imp 2059 325
imp 850 2142
all 2143
all 2144
imp 2145 89
imp 2141 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
* 563 112
s 2155
= 562 2156
imp 2157 89
all 2158
imp 2159 89
* 1 2156
+ 2161 127
= 5 2162
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
imp 2160 2167
imp 2168 89
= 7 381
imp 2170 89
all 2171
imp 2172 89
* 1 381
+ 2174 5
= 127 2175
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 2173 2180
imp 2181 89
= 112 2175
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 2173 2187
imp 2188 89
imp 2182 2189
imp 1682 2190
all 2191
all 2192
imp 2193 89
imp 2169 2194
imp 2195 89
imp 2196 89
all 2197
imp 2023 416
imp 229 2199
all 2200
= 8 512
imp 2202 89
all 2203
imp 2204 89
imp 2205 497
imp 229 2206
all 2207
* 854 127
s 2209
= 169 2210
imp 2211 89
all 2212
imp 2213 89
* 1 2210
+ 2215 17
= 5 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
imp 2214 2221
imp 2222 89
= 364 521
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
imp 518 2228
imp 2229 89
imp 2230 535
imp 850 2231
all 2232
all 2233
imp 2234 89
imp 2223 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 264 2240
imp 2208 2241
imp 493 2242
imp 264 368
imp 229 2244
all 2245
= 169 384
imp 2247 89
all 2248
imp 2249 89
* 1 384
+ 2251 17
= 5 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
imp 2250 2257
imp 2258 89
= 512 692
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 689 2264
imp 2265 89
= 112 692
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
imp 689 2271
imp 2272 89
imp 2266 2273
imp 511 2274
all 2275
all 2276
imp 2277 89
imp 2259 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 363 2283
imp 2246 2284
imp 359 2285
all 2286
spec 551 1 984
spec 550 5 2288
spec 2287 112 2289
spec 2243 17 2290
mp 225 2291 984
mp 2201 2292 984
= 1954 17
imp 2294 89
all 2295
imp 2296 89
= 113 1953
imp 2298 89
all 2299
imp 2300 89
+ 519 127
= 128 2302
imp 2303 89
all 2304
imp 2305 89
+ 2302 1
= 2307 5
imp 2308 89
all 2309
imp 2310 89
imp 2311 635
imp 2306 2312
= 1577 17
imp 2314 89
all 2315
imp 2316 89
imp 108 2019
imp 2317 2318
all 2319
spec 125 17 984
spec 2320 1939 2321
spec 2313 5 2322
+ 17 364
= 2324 1939
spec 2299 364 984
+ 1 112
= 113 2327
spec 15 17 984
spec 2328 364 2329
mp 2325 2326 2330
intro 2331
mp 2301 2323 2332
mp 2297 2333 984
mp 117 2293 2334
= 1735 1333
imp 2336 89
all 2337
imp 2338 89
+ 1338 512
= 17 2340
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
imp 2339 2345
imp 2346 89
* 168 818
s 2348
= 7 2349
imp 2350 89
all 2351
imp 2352 89
* 1 2349
+ 2354 5
= 781 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 2353 2360
imp 2361 89
imp 2362 325
imp 1312 2363
all 2364
all 2365
imp 2366 89
imp 2347 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
spec 2373 1 984
imp 1996 2189
imp 1682 2377
all 2378
all 2379
imp 2380 89
imp 2169 2381
imp 2382 89
spec 2149 17 984
mp 2169 984 984
= 665 690
imp 2386 89
all 2387
imp 2388 89
* 283 512
s 2390
= 7 2391
imp 2392 89
all 2393
imp 2394 89
* 1 2391
+ 2396 5
= 364 2397
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 2395 2402
imp 2403 89
= 127 2397
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2395 2409
imp 2410 89
imp 2404 2411
imp 2389 2412
= 364 692
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 689 2418
imp 2419 89
imp 2266 2420
imp 1312 2421
all 2422
spec 2423 5 984
spec 2413 1 2424
mp 1682 2425 984
* 283 936
s 2427
= 7 2428
imp 2429 89
all 2430
imp 2431 89
* 1 2428
+ 2433 5
= 818 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2432 2439
imp 2440 89
imp 2441 2404
imp 2389 2442
imp 2362 2266
imp 1312 2444
all 2445
spec 2446 5 984
spec 2443 1 2447
mp 1682 2448 984
mp 1996 2449 984
mp 2182 2426 2450
intro 2451
intro 2452
gen 2453
gen 2454
mp 2380 2385 2455
intro 2456
mp 2383 2384 2457
intro 2458
mp 2151 2376 2459
intro 2460
intro 2461
mp 2193 984 984
intro 2463
intro 2464
mp 2195 984 2465
intro 2466
dne 2467
mp 2193 2462 2468
intro 2469
intro 2385
intro 2471
mp 2195 984 2472
intro 2473
dne 2474
mp 2169 2470 2475
intro 2476
mp 2196 2477 984
mp 2375 984 2478
intro 2479
gen 2480
mp 2198 2335 2481
intro 2482
dne 2483
mp 2154 984 2484
intro 2485
gen 2486
mp 2015 2129 2487
intro 2488
dne 2489
intro 2490
mp 1944 984 984
intro 2492
intro 2493
mp 1946 984 2494
intro 2495
dne 2496
mp 1944 2491 2497
intro 2498
mp 1938 984 984
intro 2500
intro 2501
mp 1946 984 2502
intro 2503
dne 2504
mp 1938 2499 2505
intro 2506
mp 1947 984 984
intro 2508
intro 2509
mp 1949 984 2510
intro 2511
dne 2512
mp 1947 2507 2513
intro 2514
mp 229 984 984
intro 2516
intro 2517
mp 1949 984 2518
intro 2519
dne 2520
mp 229 2515 2521
intro 2522
mp 1950 2523 984
mp 2009 984 2524
intro 2525
gen 2526
mp 1952 1969 2527
intro 2528
dne 2529
gen 2530
gen 2531
gen 2532
gen 2533
mp 716 1935 2534
intro 2535
= 169 127
imp 2537 89
all 2538
imp 2539 89
imp 699 2189
imp 2540 2541
all 2542
all 2543
imp 2544 89
all 2545
imp 2546 89
imp 264 2547
all 2548
= 25 17
imp 2550 89
all 2551
imp 2552 89
spec 2548 5 984
spec 92 5 984
mp 2553 2554 2555
intro 2556
= 169 561
imp 2558 89
all 2559
imp 2560 89
imp 2561 2541
all 2562
all 2563
imp 2564 89
all 2565
imp 2566 89
imp 423 2567
imp 2548 2568
all 2569
= 2 17
imp 2571 89
all 2572
imp 2573 89
= 169 0
imp 2575 89
all 2576
imp 2577 89
imp 2578 651
all 2579
all 2580
imp 2581 89
all 2582
imp 2583 89
imp 2574 2584
ind 2548
= 512 2175
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2173 2591
imp 2592 89
= 0 318
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 307 2598
imp 2599 89
imp 2593 2600
imp 2578 2601
all 2602
all 2603
spec 2582 0 984
= 169 17
imp 2606 89
all 2607
imp 2608 89
spec 181 5 984
= 665 0
imp 2611 89
all 2612
imp 2613 89
= 665 5
imp 2615 89
all 2616
imp 2617 89
imp 97 2618
imp 2614 2619
= 562 17
imp 2621 89
all 2622
imp 2623 89
= 562 5
imp 2625 89
all 2626
imp 2627 89
imp 108 2628
imp 2624 2629
all 2630
spec 125 6 984
spec 2631 0 2632
spec 2620 5 2633
mp 2578 2634 984
spec 97 5 984
mp 2574 2635 2636
mp 2609 2610 2637
intro 2638
dne 2639
intro 2640
intro 2641
gen 2642
gen 2643
mp 2604 2605 2644
intro 2645
intro 2646
mp 2585 2586 2647
mp 264 984 984
= 169 563
imp 2650 89
all 2651
imp 2652 89
imp 1996 535
imp 2653 2654
all 2655
all 2656
imp 2657 89
all 2658
imp 2659 89
= 519 2397
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
imp 2395 2665
imp 2666 89
imp 2667 89
all 2668
imp 699 89
all 2670
imp 2671 89
= 936 318
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 307 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
all 2682
spec 335 364 984
spec 2683 127 2684
spec 2672 5 2685
= 169 854
imp 2687 89
all 2688
imp 2689 89
imp 2059 2273
imp 2690 2691
all 2692
all 2693
imp 2694 89
all 2695
imp 2696 89
* 561 364
s 2698
= 169 2699
imp 2700 89
all 2701
imp 2702 89
* 1 2699
+ 2704 17
= 5 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2703 2710
imp 2711 89
imp 2420 2273
imp 683 2713
all 2714
all 2715
imp 2716 89
imp 2712 2717
imp 2718 89
imp 2719 89
all 2720
= 59 512
imp 2722 89
all 2723
imp 2724 89
imp 2023 2725
imp 229 2726
all 2727
* 563 512
s 2729
= 169 2730
imp 2731 89
all 2732
imp 2733 89
* 1 2730
+ 2735 17
= 5 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 2734 2741
imp 2742 89
= 512 1989
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 1987 2748
imp 2749 89
= 112 1989
imp 2751 89
all 2752
imp 2753 89
imp 2754 89
imp 1987 2755
imp 2756 89
imp 2750 2757
imp 1682 2758
all 2759
all 2760
imp 2761 89
imp 2743 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2023 2767
imp 2728 2768
imp 1154 2769
= 59 519
imp 2771 89
all 2772
imp 2773 89
imp 264 2774
imp 229 2775
all 2776
* 283 519
s 2778
= 169 2779
imp 2780 89
all 2781
imp 2782 89
* 1 2779
+ 2784 17
= 5 2785
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
imp 2783 2790
imp 2791 89
= 519 2052
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
imp 2050 2797
imp 2798 89
= 112 2052
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
imp 2050 2804
imp 2805 89
imp 2799 2806
imp 511 2807
all 2808
all 2809
imp 2810 89
imp 2792 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2205 2816
imp 2777 2817
imp 1158 2818
all 2819
= 690 521
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
imp 518 2825
imp 2826 89
imp 2827 535
imp 511 2828
all 2829
all 2830
imp 2831 89
imp 507 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 264 2837
imp 500 2838
imp 493 2839
all 2840
all 2841
spec 551 5 984
spec 2842 112 2843
spec 2820 17 2844
spec 2770 1 2845
mp 359 2846 984
= 8 519
imp 2848 89
all 2849
imp 2850 89
imp 2851 2725
imp 229 2852
spec 2853 1 984
mp 229 2854 984
= 128 512
imp 2856 89
all 2857
imp 2858 89
= 25 364
imp 2860 89
all 2861
imp 2862 89
imp 2019 108
imp 2863 2864
spec 125 1 984
spec 124 112 2866
spec 2865 364 2867
mp 363 2868 984
mp 2859 2869 984
mp 2205 2855 2870
intro 2871
intro 2872
gen 2873
mp 371 2847 2874
= 1204 127
imp 2876 89
all 2877
imp 2878 89
= 25 690
imp 2880 89
all 2881
imp 2882 89
imp 2074 108
imp 2883 2884
spec 124 512 2866
spec 2885 112 2886
* 561 519
s 2888
= 7 2889
imp 2890 89
all 2891
imp 2892 89
* 1 2889
+ 2894 5
= 690 2895
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
imp 2893 2900
imp 2901 89
= 8 690
imp 2903 89
all 2904
imp 2905 89
imp 2902 2906
= 8 936
imp 2908 89
all 2909
imp 2910 89
imp 1996 2911
all 2912
= 818 318
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 307 2918
imp 2919 89
= 8 818
imp 2921 89
all 2922
imp 2923 89
imp 2920 2924
all 2925
all 2926
spec 556 512 984
spec 2927 364 2928
spec 2913 17 2929
spec 2907 1 2930
mp 2667 2931 984
mp 2851 2887 2932
mp 2879 2933 984
mp 363 2875 2934
= 169 1021
imp 2936 89
all 2937
imp 2938 89
imp 2362 2757
imp 2939 2940
all 2941
all 2942
imp 2943 89
all 2944
imp 2945 89
spec 2944 1 984
= 5 364
imp 2948 89
= 665 519
imp 2950 89
all 2951
imp 2952 89
* 283 690
s 2954
= 7 2955
imp 2956 89
all 2957
imp 2958 89
* 1 2955
+ 2960 5
= 512 2961
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
imp 2959 2966
imp 2967 89
= 127 2961
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 2959 2973
imp 2974 89
imp 2968 2975
imp 2953 2976
= 364 2052
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
imp 2050 2982
imp 2983 89
imp 2799 2984
imp 850 2985
all 2986
spec 2987 5 984
spec 2977 1 2988
mp 683 2989 984
* 283 818
s 2991
= 7 2992
imp 2993 89
all 2994
imp 2995 89
* 1 2992
+ 2997 5
= 781 2998
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
imp 2996 3003
imp 3004 89
imp 3005 2968
imp 2953 3006
* 168 781
s 3008
= 7 3009
imp 3010 89
all 3011
imp 3012 89
* 1 3009
+ 3014 5
= 810 3015
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 3013 3020
imp 3021 89
imp 3022 2799
imp 850 3023
all 3024
spec 3025 5 984
spec 3007 1 3026
mp 683 3027 984
mp 2059 3028 984
mp 2420 2990 3029
intro 3030
= 25 512
imp 3032 89
all 3033
imp 3034 89
= 17 1
imp 3036 89
imp 3037 2618
imp 121 3038
spec 210 5 984
spec 3039 364 3040
= 665 6
imp 3042 89
all 3043
imp 3044 89
imp 3045 121
spec 252 5 984
spec 3046 364 3047
mp 2690 3048 984
mp 3035 3041 3049
mp 2949 3050 984
mp 683 3031 3051
mp 2273 984 3052
intro 3053
* 6 690
s 3055
= 169 3056
imp 3057 89
all 3058
imp 3059 89
* 1 3056
+ 3061 17
= 127 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3060 3067
imp 3068 89
= 1 17
refl 5
law 3071
subst 3070 5 364 984 3072
* 854 936
s 3074
= 7 3075
imp 3076 89
all 3077
imp 3078 89
* 1 3075
+ 3080 5
= 818 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3079 3086
imp 3087 89
* 1021 690
s 3089
= 7 3090
imp 3091 89
all 3092
imp 3093 89
* 1 3090
+ 3095 5
= 127 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3094 3101
imp 3102 89
= 562 3075
imp 3104 89
all 3105
imp 3106 89
+ 3080 127
= 818 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3107 3113
imp 3114 89
* 1021 818
s 3116
= 725 3117
imp 3118 89
all 3119
imp 3120 89
* 1 3117
+ 3122 364
= 781 3123
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
imp 3121 3128
imp 3129 89
= 7 3117
imp 3131 89
all 3132
imp 3133 89
+ 3122 5
= 781 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
imp 3134 3140
imp 3141 89
= 127 1
imp 3142 3143
imp 3130 3144
* 993 781
s 3146
= 169 3147
imp 3148 89
all 3149
imp 3150 89
* 1 3147
+ 3152 17
= 810 3153
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 3151 3158
imp 3159 89
= 7 3147
imp 3161 89
all 3162
imp 3163 89
+ 3152 5
= 810 3165
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
imp 3164 3170
imp 3171 89
imp 3172 104
imp 3160 3173
all 3174
* 283 810
s 3176
= 169 3177
imp 3178 89
all 3179
imp 3180 89
* 1 3177
+ 3182 17
= 753 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
imp 3181 3188
imp 3189 89
= 7 3177
imp 3191 89
all 3192
imp 3193 89
+ 3182 5
= 753 3195
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
imp 3194 3200
imp 3201 89
imp 3202 104
imp 3190 3203
all 3204
all 3205
= 1071 462
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 460 3211
imp 3212 89
= 1071 617
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 616 3218
imp 3219 89
imp 3220 104
imp 3213 3221
all 3222
all 3223
all 3224
spec 630 936 984
spec 3225 690 3226
spec 3206 364 3227
spec 3175 112 3228
spec 3145 1 3229
mp 3115 3230 984
mp 3088 3231 984
subst 3103 112 1 3232 984
intro 3233
* 6 818
s 3235
= 169 3236
imp 3237 89
all 3238
imp 3239 89
* 1 3236
+ 3241 17
= 781 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3240 3247
imp 3248 89
= 1 512
refl 364
law 3251
subst 3250 364 5 3073 3252
subst 3249 5 364 3253 984
mp 3088 3234 3254
subst 3069 364 5 3073 3255
mp 2273 984 3256
intro 3257
mp 2949 3054 3258
intro 3259
dne 3260
intro 3261
intro 3262
gen 3263
gen 3264
mp 2694 2947 3265
intro 3266
intro 3267
mp 2716 984 984
intro 3269
intro 3270
mp 2718 984 3271
intro 3272
dne 3273
mp 2716 3268 3274
intro 3275
mp 2712 984 984
intro 3277
intro 3278
mp 2718 984 3279
intro 3280
dne 3281
mp 2712 3276 3282
intro 3283
mp 2719 3284 984
mp 2946 984 3285
intro 3286
gen 3287
mp 2721 2935 3288
intro 3289
dne 3290
mp 2697 984 3291
intro 3292
gen 3293
mp 2669 2686 3294
intro 3295
dne 3296
mp 2660 984 3297
intro 3298
gen 3299
mp 2546 2649 3300
intro 3301
dne 3302
intro 3303
= 25 168
imp 3305 89
all 3306
imp 3307 89
imp 186 108
imp 3308 3309
spec 124 193 2866
spec 3310 17 3311
spec 102 1 984
mp 102 3312 3313
mp 423 3314 984
mp 264 3304 3315
intro 3316
intro 3317
gen 3318
mp 2570 2648 3319
mp 2549 2557 3320
intro 3321
intro 3322
intro 3323
gen 3324
gen 3325
gen 3326
gen 3327
mp 664 2536 3328
intro 3329
+ 470 5
= 3331 364
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
imp 616 3336
imp 3337 89
+ 470 17
= 3339 364
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
imp 460 3344
imp 3345 89
= 665 2699
imp 3347 89
all 3348
imp 3349 89
* 2699 1
+ 3351 112
= 3352 512
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 3350 3357
imp 3358 89
= 7 2699
imp 3360 89
all 3361
imp 3362 89
+ 3351 5
= 3364 512
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 3363 3369
imp 3370 89
imp 3371 3036
imp 3359 3372
* 2730 1
+ 3374 17
= 3375 519
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
imp 2734 3380
imp 3381 89
= 7 2730
imp 3383 89
all 3384
imp 3385 89
+ 3374 5
= 3387 519
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 3386 3392
imp 3393 89
imp 3394 104
imp 3382 3395
all 3396
= 587 690
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
imp 586 3402
imp 3403 89
= 289 690
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
imp 287 3409
imp 3410 89
imp 3411 104
imp 3404 3412
all 3413
all 3414
spec 606 127 984
spec 3415 302 3416
spec 3397 5 3417
spec 3373 1 3418
+ 2704 5
= 512 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 3363 3425
imp 3426 89
imp 3427 3371
* 514 1
+ 3429 5
= 3430 519
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 518 3435
imp 3436 89
imp 528 3437
all 3438
= 690 318
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 307 3444
imp 3445 89
= 309 690
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
imp 307 3451
imp 3452 89
imp 3446 3453
all 3454
all 3455
spec 611 127 984
spec 3456 112 3457
spec 3439 17 3458
spec 3428 5 3459
mp 469 3460 984
mp 3346 3419 3461
spec 3428 1 3459
mp 624 3463 984
mp 3338 3462 3464
intro 3465
intro 3466
gen 3467
gen 3468
gen 3469
gen 3470
gen 3471
mp 631 3330 3472
intro 3473
mp 307 984 984
intro 3475
intro 3476
mp 324 984 3477
intro 3478
dne 3479
mp 307 984 3480
mp 322 984 984
intro 3482
intro 3483
mp 324 984 3484
intro 3485
dne 3486
spec 3341 1 984
* 428 5
+ 3489 17
= 3490 1
= 1 364
refl 127
law 3493
subst 3492 127 318 984 3494
= 3490 42
= 470 461
spec 66 303 984
spec 3497 1 3498
refl 309
law 3500
subst 3496 308 317 3499 3501
subst 3491 318 127 3495 3502
mp 310 3488 3503
intro 3504
mp 3343 984 3505
intro 3506
gen 3507
mp 321 3487 3508
intro 3509
dne 3510
mp 313 3481 3511
intro 3512
intro 3513
gen 3514
gen 3515
gen 3516
gen 3517
mp 612 3474 3518
intro 3519
imp 573 89
all 3521
= 112 17
+ 568 17
= 569 3524
+ 1 127
= 3526 2327
= 127 112
imp 3527 3528
+ 1 364
= 3530 13
= 364 5
imp 3531 3532
all 3533
spec 46 112 984
spec 3534 17 3535
spec 3529 568 3536
* 563 17
+ 3538 127
= 3539 1
= 512 1
* 563 1
+ 3542 112
+ 3538 112
= 3543 3544
= 1 5
imp 264 3036
imp 121 3547
spec 214 5 984
spec 3548 1 3549
= 665 563
imp 3551 89
all 3552
imp 3553 89
= 562 854
imp 3555 89
all 3556
imp 3557 89
+ 1702 112
= 3559 512
+ 3542 127
= 3561 512
imp 3562 204
imp 3560 3563
imp 3558 3564
= 725 1021
imp 3566 89
all 3567
imp 3568 89
+ 855 127
= 3570 519
* 854 1
+ 3572 364
= 3573 519
imp 3574 204
imp 3571 3575
imp 3569 3576
all 3577
= 1735 993
imp 3579 89
all 3580
imp 3581 89
+ 1332 364
= 3583 690
* 1021 1
+ 3585 17
= 3586 690
imp 3587 204
imp 3584 3588
imp 3582 3589
all 3590
all 3591
= 562 1170
imp 3593 89
all 3594
imp 3595 89
+ 994 112
= 3597 936
* 993 1
+ 3599 17
= 3600 936
imp 3601 204
imp 3598 3602
imp 3596 3603
all 3604
all 3605
all 3606
= 569 818
= 572 818
imp 3609 204
imp 3608 3610
imp 567 3611
all 3612
all 3613
all 3614
all 3615
spec 581 364 984
spec 3616 127 3617
spec 3607 17 3618
spec 3592 112 3619
spec 3578 1 3620
spec 3565 5 3621
mp 3554 3622 984
mp 573 3623 984
mp 570 3624 984
mp 108 3550 3625
= 725 854
imp 3627 89
all 3628
imp 3629 89
= 3539 512
= 3543 512
imp 3632 264
imp 3631 3633
imp 3630 3634
= 1735 1021
imp 3636 89
all 3637
imp 3638 89
+ 855 364
= 3640 519
+ 3572 127
= 3642 519
imp 3643 204
imp 3641 3644
imp 3639 3645
all 3646
= 1022 993
imp 3648 89
all 3649
imp 3650 89
+ 1332 512
= 3652 690
imp 3653 3588
imp 3651 3654
all 3655
all 3656
spec 3607 112 3618
spec 3657 17 3658
spec 3647 5 3659
spec 3635 1 3660
mp 567 3661 984
mp 570 3662 984
mp 573 3663 984
mp 204 3626 3664
subst 3070 5 1 3665 3072
refl 1
law 3667
subst 3546 1 5 3666 3668
refl 3524
law 3670
subst 3545 5 1 3669 3671
= 1 3559
refl 572
law 3674
subst 3673 572 364 984 3675
subst 3541 572 3524 3672 3676
subst 3540 364 3524 3677 984
mp 3525 3537 3678
mp 3523 984 3679
intro 3680
gen 3681
mp 3522 984 3682
intro 3683
dne 3684
mp 37 984 3685
intro 3686
gen 3687
mp 590 984 3688
intro 3689
dne 3690
intro 3691
mp 598 984 984
intro 3693
intro 3694
mp 600 984 3695
intro 3696
dne 3697
mp 598 3692 3698
intro 3699
mp 287 984 984
intro 3701
intro 3702
mp 600 984 3703
intro 3704
dne 3705
mp 287 3700 3706
intro 3707
mp 601 3708 984
intro 3709
mp 591 984 984
intro 3711
intro 3712
mp 593 984 3713
intro 3714
dne 3715
mp 591 3710 3716
intro 3717
mp 586 984 984
intro 3719
intro 3720
mp 593 984 3721
intro 3722
dne 3723
mp 586 3718 3724
intro 3725
mp 594 3726 984
intro 3727
intro 3728
gen 3729
gen 3730
gen 3731
gen 3732
mp 607 3520 3733
intro 3734
s 3539
+ 3736 1
= 3737 3539
imp 3738 89
all 3739
imp 3740 89
spec 181 569 984
+ 3559 1
= 3743 3539
imp 3744 89
all 3745
imp 3746 89
= 3737 3559
imp 3748 89
all 3749
imp 3750 89
* 854 112
+ 3752 364
s 3753
+ 3754 1
* 854 17
+ 3756 127
= 3755 3757
imp 3758 89
all 3759
imp 3760 89
+ 3757 1
= 3762 5
imp 3763 89
all 3764
imp 3765 89
= 3755 5
imp 3767 89
all 3768
imp 3769 89
imp 3766 3770
imp 3761 3771
* 1021 127
+ 3773 512
s 3774
+ 3775 1
= 3776 17
imp 3777 89
all 3778
imp 3779 89
= 3776 5
imp 3781 89
all 3782
imp 3783 89
imp 108 3784
imp 3780 3785
all 3786
s 569
spec 125 3788 984
spec 3787 572 3789
spec 3772 569 3790
+ 3538 563
+ 3792 1
= 3793 3559
imp 3794 89
all 3795
imp 3796 89
= 3737 3792
imp 3798 89
all 3799
imp 3800 89
+ 3752 854
= 3755 3802
imp 3803 89
all 3804
imp 3805 89
+ 3802 1
= 3807 5
imp 3808 89
all 3809
imp 3810 89
imp 3811 3770
imp 3806 3812
+ 568 561
spec 3787 3814 3789
spec 3813 572 3815
+ 3538 561
+ 3817 1
= 3818 3792
imp 3819 89
all 3820
imp 3821 89
= 3737 3817
imp 3823 89
all 3824
imp 3825 89
+ 3752 563
= 3755 3827
imp 3828 89
all 3829
imp 3830 89
+ 3827 1
= 3832 5
imp 3833 89
all 3834
imp 3835 89
imp 3836 3770
imp 3831 3837
+ 568 283
spec 3787 3839 3789
spec 3838 3814 3840
= 3788 3839
= 3736 1
imp 3843 3770
spec 110 3788 984
spec 3844 3839 3845
= 1 3817
addS 568 112
law 3848
refl 3839
law 3850
subst 3847 3839 3788 3849 3851
mp 3842 3846 3852
mp 3826 3841 3853
+ 3538 1
= 3855 3538
imp 3856 89
all 3857
imp 3858 89
+ 3752 1
= 3860 3752
imp 3861 89
all 3862
imp 3863 89
= 725 5
imp 3865 89
all 3866
imp 3867 89
+ 3752 5
= 3832 3869
imp 3870 89
all 3871
imp 3872 89
imp 3868 3873
imp 3864 3874
+ 3773 1
= 3876 3773
imp 3877 89
all 3878
imp 3879 89
+ 3773 17
+ 3881 1
+ 3773 5
= 3882 3883
imp 3884 89
all 3885
imp 3886 89
imp 108 3887
imp 3880 3888
all 3889
* 993 364
+ 3891 1
= 3892 112
imp 3893 89
all 3894
imp 3895 89
+ 3891 17
+ 3897 1
= 3898 135
imp 3899 89
all 3900
imp 3901 89
imp 108 3902
imp 3896 3903
all 3904
all 3905
spec 144 568 984
spec 3906 568 3907
spec 3890 283 3908
spec 3875 561 3909
spec 92 568 984
mp 3859 3910 3911
mp 567 3912 984
mp 3822 3854 3913
mp 3801 3816 3914
+ 1702 1
= 3916 3559
imp 3917 89
all 3918
imp 3919 89
= 3793 1702
imp 3921 89
all 3922
imp 3923 89
= 3807 3756
imp 3925 89
all 3926
imp 3927 89
+ 3756 1
= 3929 5
imp 3930 89
all 3931
imp 3932 89
imp 3933 3811
imp 3928 3934
+ 3773 1021
+ 3936 1
= 3937 17
imp 3938 89
all 3939
imp 3940 89
= 3937 5
imp 3942 89
all 3943
imp 3944 89
imp 108 3945
imp 3941 3946
all 3947
spec 125 3814 984
spec 3948 571 3949
spec 3935 572 3950
* 563 168
+ 3952 1
= 3953 1702
imp 3954 89
all 3955
imp 3956 89
= 3793 3952
imp 3958 89
all 3959
imp 3960 89
* 854 283
= 3807 3962
imp 3963 89
all 3964
imp 3965 89
+ 3962 1
= 3967 5
imp 3968 89
all 3969
imp 3970 89
imp 3971 3811
imp 3966 3972
* 561 6
spec 3948 3974 3949
spec 3973 571 3975
= 3814 3974
= 3792 1
imp 3978 3811
spec 110 3814 984
spec 3979 3974 3980
= 1 3952
mulS 561 5
law 3983
refl 3974
law 3985
subst 3982 3974 3814 3984 3986
mp 3977 3981 3987
mp 3961 3976 3988
= 725 563
imp 3990 89
all 3991
imp 3992 89
= 1735 854
imp 3994 89
all 3995
imp 3996 89
= 3967 855
imp 3998 89
all 3999
imp 4000 89
imp 2618 4001
imp 3997 4002
= 1022 1021
imp 4004 89
all 4005
imp 4006 89
* 1021 17
+ 4008 1
= 4009 1332
imp 4010 89
all 4011
imp 4012 89
imp 108 4013
imp 4007 4014
all 4015
= 1198 112
imp 4017 89
all 4018
imp 4019 89
* 993 17
+ 4021 1
= 4022 148
imp 4023 89
all 4024
imp 4025 89
imp 108 4026
imp 4020 4027
all 4028
all 4029
spec 157 561 984
spec 4030 561 4031
spec 4016 6 4032
spec 4003 1 4033
spec 92 561 984
mp 3993 4034 4035
mp 186 4036 984
mp 3957 3989 4037
mp 3924 3951 4038
= 572 572
spec 3918 17 984
mp 4040 4041 3675
intro 4042
mp 3920 4039 4043
mp 3797 3915 4044
mp 3751 3791 4045
= 572 569
= 3559 1
imp 4048 3766
spec 110 572 984
spec 4049 569 4050
= 1 3539
refl 569
law 4053
subst 4052 569 364 984 4054
subst 4048 364 569 4055 984
mp 4047 4051 4056
mp 3747 4046 4057
mp 3741 3742 4058
intro 4059
imp 204 89
spec 559 1 984
spec 558 5 4062
mp 4061 4063 984
mp 186 4060 4064
intro 4065
dne 4066
intro 4067
intro 4068
intro 4069
gen 4070
gen 4071
gen 4072
gen 4073
gen 4074
gen 4075
mp 582 3735 4076
intro 4077
imp 3546 89
spec 210 1 984
spec 209 5 4080
imp 272 264
spec 206 5 984
spec 4082 1 4083
mp 200 4084 984
mp 204 4081 4085
imp 3036 121
spec 110 5 984
spec 4087 1 4088
subst 3546 1 5 984 3668
mp 104 4089 4090
mp 108 984 4091
intro 4092
mp 4079 4086 4093
intro 4094
gen 4095
gen 4096
mp 560 4078 4097
intro 4098
+ 5 317
= 4100 127
spec 2861 317 984
* 5 428
+ 17 4103
= 4104 1
= 25 42
spec 15 5 984
spec 4106 317 4107
subst 4105 318 127 3495 4108
mp 4101 4102 4109
intro 4110
mp 2863 984 4111
intro 4112
gen 4113
mp 321 3487 4114
intro 4115
dne 4116
intro 4117
gen 4118
gen 4119
gen 4120
gen 4121
mp 557 4099 4122
intro 4123
= 7 127
imp 4125 89
all 4126
imp 4127 89
* 6 364
s 4129
* 4130 1
* 2699 17
s 4132
= 4131 4133
imp 4134 89
all 4135
imp 4136 89
imp 4128 4137
all 4138
imp 4139 89
all 4140
imp 204 368
imp 229 4142
all 4143
* 6 512
s 4145
* 4146 1
* 2391 17
s 4148
= 4147 4149
imp 4150 89
all 4151
imp 4152 89
imp 423 4153
all 4154
imp 4155 89
all 4156
imp 4157 89
imp 4144 4158
imp 359 4159
spec 442 17 984
spec 4160 5 4161
mp 493 4162 984
mp 500 4163 984
+ 2704 112
= 5 4165
imp 4166 89
all 4167
imp 4168 89
imp 4169 89
imp 3350 4170
imp 4171 89
imp 699 2273
imp 683 4173
all 4174
all 4175
imp 4176 89
imp 4172 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
s 3489
* 427 364
+ 4184 17
* 4183 4185
+ 364 4186
= 4187 462
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
imp 460 4192
imp 4193 89
* 2730 112
s 4195
* 2729 519
+ 4197 127
* 4196 4198
+ 519 4199
= 4200 521
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
imp 518 4205
imp 4206 89
imp 528 4207
imp 511 4208
all 4209
all 4210
imp 4211 89
imp 4194 4212
imp 4213 89
s 308
* 302 127
+ 4216 5
* 4215 4217
+ 127 4218
spec 4180 4219 984
= 25 427
imp 4221 89
all 4222
imp 4223 89
imp 121 3045
spec 175 5 984
spec 4225 302 4226
= 128 427
imp 4228 89
all 4229
imp 4230 89
= 25 127
imp 4232 89
all 4233
imp 4234 89
= 113 364
imp 4236 89
all 4237
imp 4238 89
imp 2019 121
imp 4239 4240
= 128 17
imp 4242 89
all 4243
imp 4244 89
imp 108 635
imp 4245 4246
all 4247
spec 125 5 984
spec 4248 112 4249
spec 4241 302 4250
mp 4235 4251 984
* 51 127
+ 4253 1
= 4254 427
imp 4255 89
all 4256
imp 4257 89
= 128 4253
imp 4259 89
all 4260
imp 4261 89
* 51 364
= 1577 4263
imp 4264 89
all 4265
imp 4266 89
+ 4263 1
= 4268 5
imp 4269 89
all 4270
imp 4271 89
imp 4272 2019
imp 4267 4273
= 1028 17
imp 4275 89
all 4276
imp 4277 89
imp 108 2030
imp 4278 4279
all 4280
* 51 112
spec 125 112 984
spec 4281 4282 4283
spec 4274 302 4284
= 112 4282
imp 3143 2019
spec 110 112 984
spec 4287 4282 4288
= 1 4253
spec 56 112 984
refl 4282
law 4292
subst 4290 4282 112 4291 4293
mp 4286 4289 4294
mp 4262 4285 4295
= 128 127
imp 4297 89
all 4298
imp 4299 89
= 216 283
imp 4301 89
all 4302
imp 4303 89
= 216 561
imp 4305 89
all 4306
imp 4307 89
= 4268 568
imp 4309 89
all 4310
imp 4311 89
imp 2019 4312
imp 4308 4313
= 216 563
imp 4315 89
all 4316
imp 4317 89
* 51 17
+ 4319 1
= 4320 1702
imp 4321 89
all 4322
imp 4323 89
imp 108 4324
imp 4318 4325
all 4326
= 4320 148
imp 4328 89
all 4329
imp 4330 89
imp 108 4331
imp 493 4332
all 4333
all 4334
spec 157 51 984
spec 4335 168 4336
spec 4327 112 4337
spec 4314 112 4338
spec 220 17 984
mp 4304 4339 4340
spec 92 112 984
mp 4300 4341 4342
mp 4258 4296 4343
mp 4231 4252 4344
mp 4224 4227 4345
mp 460 984 4346
* 1 4217
+ 4348 127
* 4349 303
+ 4350 5
= 4219 4351
spec 4189 4349 984
s 470
* 4354 4185
+ 364 4355
* 1 4185
+ 4357 364
* 4358 428
+ 4359 17
= 4356 4360
s 3351
* 2698 512
+ 4363 5
* 4362 4364
+ 512 4365
* 1 4364
+ 4367 512
* 4368 2699
+ 4369 5
= 4366 4370
all 4371
s 3374
* 2729 17
+ 4374 5
* 4373 4375
+ 17 4376
* 1 4375
+ 4378 17
* 4379 2730
+ 4380 5
= 4377 4381
all 4382
all 4383
spec 455 302 984
spec 4384 127 4385
spec 4372 5 4386
spec 4361 1 4387
mp 4352 4353 4388
intro 4389
mp 4191 4347 4390
intro 4391
mp 4194 984 4392
= 3429 4199
imp 4394 89
all 4395
imp 4396 89
= 690 2785
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
imp 2783 4402
imp 4403 89
* 2779 1
= 4405 5
imp 4406 89
all 4407
imp 4408 89
+ 690 5
= 4410 2785
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 2783 4415
imp 4416 89
imp 4409 4417
imp 4404 4418
+ 4363 112
* 4133 4420
* 561 690
s 4422
= 169 4423
imp 4424 89
all 4425
imp 4426 89
* 1 4423
+ 4428 17
= 936 4429
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
imp 4427 4434
imp 4435 89
* 4423 1
= 4437 5
imp 4438 89
all 4439
imp 4440 89
+ 936 5
= 4442 4429
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
imp 4427 4447
imp 4448 89
imp 4441 4449
imp 4436 4450
all 4451
= 169 2428
imp 4453 89
all 4454
imp 4455 89
+ 2433 17
= 818 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4456 4462
imp 4463 89
* 2428 1
= 4465 5
imp 4466 89
all 4467
imp 4468 89
+ 818 5
= 4470 4457
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
imp 4456 4475
imp 4476 89
imp 4469 4477
imp 4464 4478
all 4479
all 4480
= 781 462
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 460 4486
imp 4487 89
+ 781 5
= 4489 462
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 460 4494
imp 4495 89
imp 474 4496
imp 4488 4497
all 4498
all 4499
all 4500
spec 488 512 984
spec 4501 364 4502
spec 4481 5 4503
spec 4452 1 4504
spec 4419 4421 4505
mp 528 4506 984
= 3429 4196
imp 4508 89
all 4509
imp 4510 89
* 854 519
s 4512
* 4513 127
s 4514
= 4405 4515
imp 4516 89
all 4517
imp 4518 89
* 4515 5
= 4405 4520
imp 4521 89
all 4522
imp 4523 89
imp 4519 4524
= 4437 17
imp 4526 89
all 4527
imp 4528 89
= 4437 69
imp 4530 89
all 4531
imp 4532 89
imp 4529 4533
all 4534
spec 249 4130 984
spec 4535 4133 4536
spec 4525 4420 4537
= 7 512
imp 4539 89
all 4540
imp 4541 89
* 6 519
s 4543
* 4544 1
= 4545 4515
imp 4546 89
all 4547
imp 4548 89
imp 4542 4549
spec 4550 5 984
mp 511 4551 984
mp 4511 4538 4552
mp 4397 4507 4553
intro 4554
intro 4555
gen 4556
gen 4557
mp 4211 4393 4558
intro 4559
mp 4214 4220 4560
intro 4561
mp 4182 984 4562
intro 4563
gen 4564
mp 4141 4164 4565
intro 4566
dne 4567
intro 4568
intro 4569
intro 4570
gen 4571
gen 4572
gen 4573
gen 4574
mp 552 4124 4575
intro 4576
mp 460 984 984
intro 4578
intro 4579
mp 468 984 4580
intro 4581
dne 4582
mp 460 984 4583
mp 466 984 984
intro 4585
intro 4586
mp 468 984 4587
intro 4588
dne 4589
+ 512 17
= 4591 4165
imp 4592 89
all 4593
imp 4594 89
= 3351 17
imp 4596 89
all 4597
+ 2735 127
= 736 4599
imp 4600 89
all 4601
imp 4602 89
* 8 2699
+ 4604 112
= 4591 4605
spec 4601 8 984
* 18 2730
+ 4608 127
= 2327 4609
* 5 2699
+ 4611 112
= 1 519
refl 512
law 4614
subst 4613 512 4612 984 4615
* 17 2730
+ 4617 127
+ 4618 1
= 4619 4609
= 1 112
* 2730 5
= 1 4622
refl 3351
law 4624
subst 4623 3351 17 984 4625
refl 17
law 4627
subst 4621 17 3351 4626 4628
+ 4618 4622
= 4630 1
* 1 1295
* 1 364
* 5 1295
* 5 364
+ 4635 112
+ 4634 4636
+ 5 4637
+ 4633 4638
+ 4632 4639
+ 1 4640
= 1 4609
= 4609 1
+ 4634 4635
+ 5 4644
+ 4633 4645
+ 4632 4646
+ 1 4647
+ 4648 112
* 364 512
* 5 4650
* 5 512
* 17 4650
* 17 512
+ 4653 4654
+ 17 4655
+ 4652 4656
+ 4651 4657
+ 5 4658
+ 4659 127
= 4660 1
+ 4647 112
+ 1 4662
+ 4658 127
+ 5 4664
= 4665 8
= 4664 1
+ 4646 112
+ 4632 4668
+ 4657 127
+ 4651 4670
+ 4651 1
= 4671 4672
= 4670 1
+ 4645 112
+ 4633 4675
+ 4656 127
+ 4652 4677
+ 4652 1
= 4678 4679
= 4677 1
+ 4644 112
+ 5 4682
+ 4655 127
+ 17 4684
= 4685 25
+ 4655 1
+ 4654 1
+ 4653 4688
= 4687 4689
* 512 519
* 112 4691
+ 4692 5
+ 4693 1
+ 4692 8
= 4694 4695
all 4696
spec 23 4634 984
spec 4697 4635 4698
spec 4690 112 4699
refl 4683
law 4701
subst 4686 4682 4637 4700 4702
+ 4656 1
+ 17 4687
= 4704 4705
+ 112 8
= 159 4707
all 4708
spec 23 5 984
spec 4709 4644 4710
spec 4706 112 4711
subst 4681 4683 4638 4703 4712
refl 4676
law 4714
subst 4680 4675 4638 4713 4715
+ 4657 1
+ 4652 4704
= 4717 4718
* 17 519
+ 4720 5
+ 4721 1
+ 4720 8
= 4722 4723
all 4724
spec 23 4633 984
spec 4725 4645 4726
spec 4719 112 4727
subst 4674 4676 4639 4716 4728
refl 4669
law 4730
subst 4673 4668 4639 4729 4731
+ 4658 1
+ 4651 4717
= 4733 4734
* 17 4691
+ 4736 5
+ 4737 1
+ 4736 8
= 4738 4739
all 4740
spec 23 4632 984
spec 4741 4646 4742
spec 4735 112 4743
subst 4667 4669 4640 4732 4744
refl 4663
law 4746
subst 4666 4662 4640 4745 4747
+ 4659 1
+ 5 4733
= 4749 4750
spec 23 1 984
spec 22 4647 4752
spec 4751 112 4753
subst 4661 4663 4641 4748 4754
= 4609 3526
= 4608 1
+ 1295 364
+ 51 4758
* 13 4759
+ 5 17
+ 4650 512
+ 51 4762
* 4761 4763
= 4764 1
+ 4632 4633
+ 1 4766
+ 4767 4645
+ 4651 4652
+ 5 4769
+ 4770 4656
= 4771 1
+ 4766 4645
+ 1 4773
+ 4769 4656
+ 5 4775
= 4776 8
+ 4769 1
+ 4651 4679
= 4778 4779
spec 4741 4633 4742
spec 4780 4645 4781
refl 4774
law 4783
subst 4777 4773 4647 4782 4784
+ 4770 1
+ 5 4778
= 4786 4787
spec 22 4766 4752
spec 4788 4645 4789
subst 4772 4774 4648 4785 4790
* 1 4759
* 5 4759
+ 4792 4793
* 5 4763
* 17 4763
+ 4795 4796
= 4797 1
+ 4767 4793
+ 4770 4796
= 4800 4786
= 4796 1
* 5 51
* 5 4758
+ 4803 4804
* 17 51
* 17 4762
+ 4806 4807
= 4808 1
+ 5 4804
+ 17 4807
= 4811 25
+ 4650 1
* 17 4813
+ 4653 70
= 4814 4815
* 112 8
+ 148 238
= 4817 4818
all 4819
spec 74 5 984
spec 4820 1295 4821
spec 4816 364 4822
refl 4810
law 4824
subst 4812 4804 4644 4823 4825
+ 1 4807
= 4808 4827
spec 53 5 984
refl 4805
law 4830
subst 4828 4803 5 4829 4831
subst 4809 4810 4645 4826 4832
* 17 216
+ 4806 70
= 4834 4835
spec 4820 51 4821
spec 4836 4758 4837
subst 4802 4805 4645 4833 4838
refl 4799
law 4840
subst 4801 4793 4645 4839 4841
+ 1 4796
= 4797 4843
= 4795 1
* 1 4758
+ 52 4846
* 5 4762
+ 4803 4848
= 4849 1
+ 1 4846
+ 5 4848
= 4852 8
* 5 4813
+ 4651 59
= 4854 4855
spec 74 1 984
spec 73 1295 4857
spec 4856 364 4858
refl 4851
law 4860
subst 4853 4846 4766 4859 4861
+ 1 4848
= 4849 4863
spec 53 1 984
refl 4847
law 4866
subst 4864 52 1 4865 4867
subst 4850 4851 4767 4862 4868
* 5 216
+ 4803 59
= 4870 4871
spec 73 51 4857
spec 4872 4758 4873
subst 4845 4847 4767 4869 4874
refl 4794
law 4876
subst 4844 4792 4767 4875 4877
subst 4798 4799 4768 4842 4878
* 4761 1
+ 59 70
= 4880 4881
spec 80 1 984
spec 79 5 4883
spec 4882 4759 4884
subst 4765 4794 4768 4879 4885
subst 4765 4768 4648 4791 4886
* 13 2699
* 4761 2730
= 4889 4880
= 2730 1
+ 4758 51
+ 4762 51
= 4893 1
+ 51 364
+ 1295 4895
+ 4650 216
+ 51 4813
= 4897 4898
+ 4691 8
+ 4691 1
+ 5 4901
= 4900 4902
all 4903
spec 34 1295 984
spec 4904 51 4905
spec 4899 364 4906
+ 364 51
+ 1295 4908
+ 512 51
+ 4650 4910
= 4911 4813
+ 1 512
= 1028 4913
spec 15 364 984
spec 4914 51 4915
refl 4909
law 4917
subst 4912 4908 4895 4916 4918
+ 4762 1
+ 4650 1028
= 4920 4921
+ 4691 5
+ 4923 1
= 4924 4900
all 4925
spec 23 1295 984
spec 4926 364 4927
spec 4922 51 4928
subst 4894 4909 4896 4919 4929
subst 4894 4896 4759 4907 4930
s 4758
= 1 4893
+ 4758 0
s 4934
+ 4762 0
s 4936
= 4937 193
add0 4758
law 4939
refl 4935
law 4941
subst 4938 4934 4758 4940 4942
addS 4758 0
law 4944
subst 4894 4935 4932 4943 4945
refl 4892
law 4947
subst 4933 4892 4932 4946 4948
= 2730 193
= 2729 1
+ 51 127
* 4952 364
* 4895 512
= 4954 1
+ 364 1295
spec 4914 1295 4915
+ 4263 1295
* 51 512
+ 4959 4650
+ 1 4650
= 4960 4961
spec 56 364 984
refl 4958
law 4964
subst 4962 4263 364 4963 4965
* 4895 1
* 364 1
+ 55 4968
= 4967 4969
+ 51 5
* 4971 1
+ 55 59
= 4972 4973
all 4974
spec 80 51 984
spec 4975 127 4976
spec 4970 364 4977
subst 4955 4958 4956 4966 4978
subst 4955 4956 4758 4957 4979
* 1 512
= 2729 4981
= 563 1
+ 127 51
= 1577 3530
spec 15 127 984
spec 4985 51 4986
= 1 4908
= 4908 1
+ 127 0
s 4990
+ 364 0
s 4992
= 4993 193
add0 127
law 4995
refl 4991
law 4997
subst 4994 4990 127 4996 4998
addS 127 0
law 5000
subst 4989 4991 561 4999 5001
refl 4984
law 5003
subst 4988 4984 561 5002 5004
subst 4983 4984 4952 4987 5005
refl 2698
law 5007
subst 4982 561 4952 5006 5008
subst 4951 4953 4758 4980 5009
refl 2699
law 5011
subst 4950 2698 4758 5010 5012
subst 4891 4932 4892 4949 5013
subst 4891 4892 4759 4931 5014
refl 4888
law 5016
subst 4890 2699 4759 5015 5017
= 4608 2735
spec 4106 1 4107
refl 4604
law 5021
subst 5019 8 13 5020 5022
subst 4757 4888 4760 5018 5023
subst 4757 4760 4648 4887 5024
refl 4605
law 5026
subst 4756 4604 4648 5025 5027
subst 4643 4649 4641 4755 5028
subst 4642 4605 4641 5029 5027
+ 4638 4767
+ 4654 127
+ 4653 5032
+ 17 5033
+ 5034 4770
= 5035 1
+ 4633 4637
+ 4632 5037
+ 1 5038
+ 5 5039
+ 4652 5033
+ 4651 5041
+ 5 5042
+ 17 5043
= 5044 1
+ 5 5038
+ 1 5046
+ 17 5042
+ 5 5048
= 5049 8
= 5048 1
+ 5 5037
+ 4632 5052
+ 17 5041
+ 4651 5054
= 5055 4672
+ 17 4679
+ 4652 25
= 5057 5058
+ 5 113
= 4707 5060
all 5061
spec 34 5 984
spec 5062 4633 5063
spec 5059 4637 5064
refl 5053
law 5066
subst 5056 5052 4639 5065 5067
+ 17 4672
+ 4651 25
= 5069 5070
spec 5062 4632 5063
spec 5071 5037 5072
subst 5051 5053 4640 5068 5073
refl 5047
law 5075
subst 5050 5046 4640 5074 5076
spec 5062 1 5063
spec 32 5038 5078
subst 5045 5047 4641 5077 5079
+ 4637 4767
+ 5 5081
+ 5033 4770
+ 17 5083
= 5084 25
= 5083 1
+ 4633 4636
+ 4632 5087
+ 1 5088
+ 4634 5089
+ 4652 5032
+ 4651 5091
+ 5 5092
+ 4653 5093
= 5094 1
+ 4634 5088
+ 1 5096
+ 4653 5092
+ 5 5098
= 5099 8
= 5098 1
+ 4634 5087
+ 4632 5102
+ 4653 5091
+ 4651 5104
= 5105 4672
+ 4653 4679
+ 4653 1
+ 4652 5108
= 5107 5109
+ 4692 1
+ 5 5111
= 4695 5112
all 5113
spec 34 4634 984
spec 5114 4633 5115
spec 5110 4636 5116
refl 5103
law 5118
subst 5106 5102 5037 5117 5119
+ 4653 4672
+ 4651 5108
= 5121 5122
spec 5114 4632 5115
spec 5123 5087 5124
subst 5101 5103 5038 5120 5125
refl 5097
law 5127
subst 5100 5096 5038 5126 5128
+ 4653 8
+ 5 5108
= 5130 5131
spec 5114 1 5115
spec 5132 5088 5133
subst 5095 5097 5039 5129 5134
+ 4636 4767
+ 4634 5136
+ 5032 4770
+ 4653 5138
= 5139 5108
= 5138 1
+ 4633 112
+ 4632 5142
+ 1 5143
+ 4635 5144
+ 4652 127
+ 4651 5146
+ 5 5147
+ 4654 5148
= 5149 1
+ 4635 5143
+ 1 5151
+ 4654 5147
+ 5 5153
= 5154 8
= 5153 1
+ 4635 5142
+ 4632 5157
+ 4654 5146
+ 4651 5159
= 5160 4672
+ 4654 4679
+ 4652 4688
= 5162 5163
* 112 519
+ 5165 8
+ 5165 1
+ 5 5167
= 5166 5168
all 5169
spec 34 4635 984
spec 5170 4633 5171
spec 5164 112 5172
refl 5158
law 5174
subst 5161 5157 5087 5173 5175
+ 4654 4672
+ 4651 4688
= 5177 5178
spec 5170 4632 5171
spec 5179 5142 5180
subst 5156 5158 5088 5176 5181
refl 5152
law 5183
subst 5155 5151 5088 5182 5184
+ 4654 8
+ 5 4688
= 5186 5187
spec 5170 1 5171
spec 5188 5143 5189
subst 5150 5152 5089 5185 5190
+ 112 4767
+ 4635 5192
+ 127 4770
+ 4654 5194
= 5195 4688
= 5194 1
+ 112 4766
+ 1 5198
+ 127 4769
+ 5 5200
= 5201 8
= 5200 1
+ 112 4633
+ 4632 5204
+ 127 4652
+ 4651 5206
= 5207 4672
= 128 3526
spec 15 112 984
spec 5209 4633 5210
refl 5205
law 5212
subst 5208 5204 5142 5211 5213
+ 127 4672
+ 4651 128
= 5215 5216
+ 364 8
+ 5 1577
= 5218 5219
all 5220
spec 34 112 984
spec 5221 4632 5222
spec 5217 4633 5223
subst 5203 5205 5143 5214 5224
refl 5199
law 5226
subst 5202 5198 5143 5225 5227
+ 127 8
+ 5 128
= 5229 5230
spec 5221 1 5222
spec 5231 4766 5232
subst 5197 5199 5144 5228 5233
refl 5193
law 5235
subst 5196 5192 5144 5234 5236
+ 5032 1
+ 4654 128
= 5238 5239
+ 5165 5
+ 5241 1
= 5242 5166
all 5243
spec 23 4635 984
spec 5244 112 5245
spec 5240 4767 5246
subst 5141 5193 5145 5237 5247
subst 5141 5145 5089 5191 5248
refl 5137
law 5250
subst 5140 5136 5089 5249 5251
+ 5033 1
+ 4653 5238
= 5253 5254
spec 4697 4636 4698
spec 5255 4767 5256
subst 5086 5137 5090 5252 5257
subst 5086 5090 5039 5135 5258
refl 5082
law 5260
subst 5085 5081 5039 5259 5261
+ 5034 1
+ 17 5253
= 5263 5264
spec 4709 4637 4710
spec 5265 4767 5266
subst 5036 5082 5040 5262 5267
subst 5036 5040 4641 5080 5268
+ 4638 3351
+ 5034 4622
= 5271 5263
= 4622 1
* 4759 1
* 4763 5
= 5275 1
* 4758 1
+ 55 5277
* 4762 5
+ 738 5279
= 5280 1
+ 1 5277
+ 5 5279
= 5283 8
= 5279 1
* 1295 1
+ 5286 4968
* 4650 5
* 512 5
+ 5288 5289
= 5290 1
+ 4632 4968
+ 4651 5289
= 5293 4672
* 512 1
= 5295 4981
spec 66 364 984
spec 5296 1 5297
refl 5292
law 5299
subst 5294 4968 4633 5298 5300
+ 1 5289
= 5290 5302
= 5288 1
* 127 4633
* 364 4652
= 5306 1
* 1 127
* 5308 364
* 4635 1
* 5 4968
= 5310 5311
spec 86 1 984
spec 85 127 5313
spec 5312 364 5314
* 127 1
* 5316 364
* 364 5
* 5318 512
= 5319 4981
= 4968 4633
spec 66 127 984
spec 5321 1 5322
refl 5317
law 5324
subst 5320 5316 5308 5323 5325
= 1 5319
* 5318 1
* 364 59
= 5328 5329
* 5289 1
* 512 59
= 5331 5332
all 5333
spec 86 127 984
spec 5334 1 5335
spec 5330 364 5336
subst 5327 5317 5305 5337 5325
subst 5307 5317 5309 5326 5338
subst 5307 5309 4632 5315 5339
* 127 4968
* 364 5289
= 5342 4968
refl 5341
law 5344
subst 5343 4968 4633 5298 5345
* 4650 1
* 364 5295
= 5347 5348
spec 5334 364 5335
spec 5349 1 5350
subst 5304 5341 5305 5346 5351
subst 5304 5305 4632 5340 5352
refl 5287
law 5354
subst 5303 5286 4632 5353 5355
subst 5291 5292 4766 5301 5356
* 4762 1
+ 5347 5295
= 5358 5359
* 4923 1
* 4691 1
+ 5362 59
= 5361 5363
all 5364
spec 80 1295 984
spec 5365 364 5366
spec 5360 1 5367
subst 5285 5287 4766 5357 5368
refl 5282
law 5370
subst 5284 5277 4766 5369 5371
+ 1 5279
= 5280 5373
spec 56 1 984
refl 5278
law 5376
subst 5374 55 1 5375 5377
subst 5281 5282 4767 5372 5378
* 4763 1
+ 55 5358
= 5380 5381
spec 4975 4758 4976
spec 5382 1 5383
subst 5276 5278 4767 5379 5384
= 4622 64
subst 5386 2699 4759 5015 4625
subst 5273 5274 4767 5385 5387
refl 5270
law 5389
subst 5272 3351 4767 5388 5390
+ 1 4622
= 4630 5392
= 4618 1
= 4618 3526
= 4617 1
= 4617 70
refl 4611
law 5398
subst 5397 2699 4759 5015 5399
subst 5396 4793 4645 4839 5400
refl 4612
law 5402
subst 5395 4611 4645 5401 5403
subst 5394 4675 4638 4713 5404
+ 4612 3351
refl 5406
law 5407
subst 5393 4612 4638 5405 5408
subst 4631 5270 5031 5391 5409
subst 4631 5031 4641 5269 5410
subst 4631 4641 4605 5030 5411
subst 4620 3351 17 4629 5412
subst 4610 4612 512 4616 5413
mp 4606 4607 5414
intro 5415
mp 4603 984 5416
intro 5417
gen 5418
mp 4598 984 5419
intro 5420
dne 5421
mp 4595 984 5422
intro 5423
gen 5424
mp 465 4590 5425
intro 5426
dne 5427
mp 479 4584 5428
intro 5429
intro 5430
intro 5431
gen 5432
gen 5433
gen 5434
gen 5435
gen 5436
mp 489 4577 5437
intro 5438
* 127 112
+ 5440 17
* 666 5441
+ 112 5442
= 5443 1
* 5 112
* 1 5445
* 1 967
* 112 112
* 17 5448
* 1 5449
+ 17 967
+ 5 5451
+ 5450 5452
+ 5447 5453
+ 5446 5454
+ 64 5455
* 5 5441
+ 5457 112
* 5458 561
+ 5459 17
= 1 5460
= 5460 1
+ 5450 5451
+ 5447 5463
+ 5446 5464
+ 64 5465
+ 5466 5
* 17 127
* 5 5468
* 5 1137
* 127 127
* 112 5471
* 5 5472
+ 112 1137
+ 5473 5474
+ 5470 5475
+ 5469 5476
+ 1535 5477
+ 5478 17
= 5479 1
+ 5465 5
+ 64 5481
+ 5477 17
+ 1535 5483
+ 1535 1
= 5484 5485
= 5483 1
+ 5464 5
+ 5446 5488
+ 5476 17
+ 5469 5490
+ 5469 1
= 5491 5492
= 5490 1
+ 5463 5
+ 5447 5495
+ 5475 17
+ 5470 5497
+ 5470 1
= 5498 5499
= 5497 1
+ 5451 5
+ 5450 5502
+ 5474 17
+ 5473 5504
+ 5473 1
= 5505 5506
= 5504 1
+ 5 967
+ 17 5509
+ 112 25
+ 17 113
= 5511 5512
all 5231
spec 34 17 984
spec 5514 5 5515
spec 5513 967 5516
+ 967 5
+ 17 5518
+ 1137 17
+ 112 5520
= 5521 113
+ 1137 1
+ 1 1137
= 5523 5524
spec 15 967 984
spec 5525 5 5526
refl 5519
law 5528
subst 5522 5518 5509 5527 5529
+ 5474 1
+ 112 5523
= 5531 5532
+ 2117 1
= 5534 5229
all 5535
spec 23 17 984
spec 5536 967 5537
spec 5533 5 5538
subst 5508 5519 5510 5530 5539
subst 5508 5510 5452 5517 5540
refl 5503
law 5542
subst 5507 5502 5452 5541 5543
+ 5475 1
+ 5473 5531
= 5545 5546
* 364 364
* 127 5548
* 17 5549
+ 5550 5
+ 5551 1
+ 5550 8
= 5552 5553
all 5554
spec 23 5450 984
spec 5555 5451 5556
spec 5547 5 5557
subst 5501 5503 5453 5544 5558
refl 5496
law 5560
subst 5500 5495 5453 5559 5561
+ 5476 1
+ 5470 5545
= 5563 5564
* 17 1295
+ 5566 5
+ 5567 1
+ 5566 8
= 5568 5569
all 5570
spec 23 5447 984
spec 5571 5463 5572
spec 5565 5 5573
subst 5494 5496 5454 5562 5574
refl 5489
law 5576
subst 5493 5488 5454 5575 5577
+ 5477 1
+ 5469 5563
= 5579 5580
* 112 364
* 17 5582
+ 5583 5
+ 5584 1
+ 5583 8
= 5585 5586
all 5587
spec 23 5446 984
spec 5588 5464 5589
spec 5581 5 5590
subst 5487 5489 5455 5578 5591
refl 5482
law 5593
subst 5486 5481 5455 5592 5594
+ 5478 1
+ 1535 5579
= 5596 5597
+ 5518 1
+ 967 8
= 5599 5600
all 5601
spec 23 64 984
spec 5602 5465 5603
spec 5598 5 5604
subst 5480 5482 5456 5595 5605
= 5460 42
= 5459 1
+ 5447 17
+ 64 5609
+ 51 112
* 5610 5611
+ 5470 112
+ 1535 5613
* 5614 4952
= 5615 1
+ 64 5446
+ 5617 5464
+ 1535 5469
+ 5619 1
+ 1535 5492
= 5620 5621
spec 5602 5446 5603
spec 5622 5464 5623
* 64 5611
* 5609 5611
+ 5625 5626
* 1535 4952
* 5613 4952
+ 5628 5629
= 5630 1
+ 5617 5626
+ 5619 5629
= 5633 5620
= 5629 1
+ 5447 5450
+ 5636 5451
+ 5470 5473
+ 5638 1
+ 5470 5506
= 5639 5640
spec 5571 5450 5572
spec 5641 5451 5642
* 5447 5611
* 17 5611
+ 5644 5645
* 5470 4952
* 112 4952
+ 5647 5648
= 5649 1
+ 5636 5645
+ 5638 5648
= 5652 5639
= 5648 1
+ 4806 967
* 112 51
+ 5656 1137
= 5657 5524
spec 53 17 984
refl 5655
law 5660
subst 5658 4806 17 5659 5661
* 112 216
+ 5656 238
= 5663 5664
* 127 8
* 127 5
+ 5667 5316
= 5666 5668
all 5669
spec 74 17 984
spec 5670 51 5671
spec 5665 112 5672
subst 5654 5655 5451 5662 5673
refl 5651
law 5675
subst 5653 5645 5451 5674 5676
+ 1 5648
= 5649 5678
= 5647 1
* 5447 51
* 5447 112
+ 5681 5682
* 5470 51
* 5470 127
+ 5684 5685
= 5686 1
+ 5447 5682
+ 5470 5685
= 5689 5499
= 5685 1
* 967 112
* 1 5692
* 1137 127
* 5 5694
= 5695 59
* 1137 1
* 112 5316
= 5697 5698
* 5667 1
* 127 59
= 5700 5701
all 5702
spec 86 17 984
spec 5703 112 5704
spec 5699 112 5705
refl 5693
law 5707
subst 5696 5692 5449 5706 5708
* 5470 1
* 5 5697
= 5710 5711
spec 85 967 5313
spec 5712 112 5713
subst 5691 5693 5450 5709 5714
refl 5688
law 5716
subst 5690 5682 5450 5715 5717
+ 1 5685
= 5686 5719
spec 53 5447 984
refl 5683
law 5722
subst 5720 5681 5447 5721 5723
subst 5687 5688 5636 5718 5724
* 5470 216
+ 5684 5710
= 5726 5727
* 5566 8
* 5566 5
* 5566 1
+ 5730 5731
= 5729 5732
all 5733
spec 74 5447 984
spec 5734 51 5735
spec 5728 112 5736
subst 5680 5683 5636 5725 5737
refl 5646
law 5739
subst 5679 5644 5636 5738 5740
subst 5650 5651 5637 5677 5741
* 5613 1
+ 5710 238
= 5743 5744
* 5567 1
+ 5731 59
= 5746 5747
all 5748
spec 80 5447 984
spec 5749 17 5750
spec 5745 5611 5751
subst 5635 5646 5637 5742 5752
subst 5635 5637 5464 5643 5753
refl 5632
law 5755
subst 5634 5626 5464 5754 5756
+ 1 5629
= 5630 5758
= 5628 1
* 64 51
* 64 112
+ 5761 5762
* 1535 51
* 1535 127
+ 5764 5765
= 5766 1
+ 64 5762
+ 1535 5765
= 5769 5485
* 1535 1
* 5 70
= 5771 5772
spec 85 5 5313
spec 5773 112 5774
refl 5768
law 5776
subst 5770 5762 5446 5775 5777
+ 1 5765
= 5766 5779
spec 53 64 984
refl 5763
law 5782
subst 5780 5761 64 5781 5783
subst 5767 5768 5617 5778 5784
* 1535 216
+ 5764 5771
= 5786 5787
* 967 8
* 967 5
* 967 1
+ 5790 5791
= 5789 5792
all 5793
spec 74 64 984
spec 5794 51 5795
spec 5788 112 5796
subst 5760 5763 5617 5785 5797
refl 5627
law 5799
subst 5759 5625 5617 5798 5800
subst 5631 5632 5618 5757 5801
* 5614 1
+ 5771 5743
= 5803 5804
* 5518 1
+ 5791 59
= 5806 5807
all 5808
spec 80 64 984
spec 5809 5609 5810
spec 5805 5611 5811
subst 5616 5627 5618 5802 5812
subst 5616 5618 5466 5624 5813
* 5610 283
* 5614 561
= 5816 5803
= 561 1
+ 112 51
spec 5209 51 5210
= 1 4984
= 4984 1
+ 112 0
s 5823
= 4991 193
add0 112
law 5826
refl 5824
law 5828
subst 5825 5823 112 5827 5829
addS 112 0
law 5831
subst 5822 5824 283 5830 5832
refl 5819
law 5834
subst 5821 5819 283 5833 5835
subst 5818 5819 5611 5820 5836
refl 5815
law 5838
subst 5817 283 5611 5837 5839
* 1 561
= 5459 5841
= 5458 1
+ 64 5447
+ 5844 17
+ 1535 5470
+ 5846 1
+ 1535 5499
= 5847 5848
spec 5602 5447 5603
spec 5849 17 5850
= 5458 2327
= 5457 1
* 1 5509
* 5 25
+ 1535 59
= 5855 5856
spec 73 5 4857
spec 5857 967 5858
= 5457 59
= 5441 1
= 5441 42
= 5316 5308
spec 66 112 984
spec 5863 17 5864
refl 445
law 5866
subst 5862 348 967 5865 5867
subst 5861 5518 5509 5527 5868
refl 448
law 5870
subst 5860 445 5509 5869 5871
subst 5853 5854 5844 5859 5872
refl 449
law 5874
subst 5852 448 5844 5873 5875
subst 5843 5845 5610 5851 5876
refl 450
law 5878
subst 5842 449 5610 5877 5879
subst 5608 5815 5612 5840 5880
subst 5608 5612 5466 5814 5881
refl 451
law 5883
subst 5607 450 5466 5882 5884
subst 5462 5467 5456 5606 5885
subst 5461 451 5456 5886 5884
+ 5450 5509
+ 5447 5888
+ 5446 5889
+ 64 5890
+ 17 5891
+ 17 1137
+ 5473 5893
+ 5470 5894
+ 5469 5895
+ 1535 5896
+ 112 5897
= 5898 1
+ 17 5890
+ 64 5900
+ 112 5896
+ 1535 5902
= 5903 5485
= 5902 1
+ 17 5889
+ 5446 5906
+ 112 5895
+ 5469 5908
= 5909 5492
= 5908 1
+ 17 5888
+ 5447 5912
+ 112 5894
+ 5470 5914
= 5915 5499
= 5914 1
+ 5450 5510
+ 112 5893
+ 5473 5919
= 5920 5506
refl 5918
law 5922
subst 5921 5510 5452 5517 5923
+ 112 5506
+ 5473 113
= 5925 5926
spec 5514 5450 5515
spec 5927 5509 5928
subst 5917 5918 5453 5924 5929
refl 5913
law 5931
subst 5916 5912 5453 5930 5932
+ 112 5499
+ 5470 113
= 5934 5935
spec 5514 5447 5515
spec 5936 5888 5937
subst 5911 5913 5454 5933 5938
refl 5907
law 5940
subst 5910 5906 5454 5939 5941
+ 112 5492
+ 5469 113
= 5943 5944
spec 5514 5446 5515
spec 5945 5889 5946
subst 5905 5907 5455 5942 5947
refl 5901
law 5949
subst 5904 5900 5455 5948 5950
+ 112 5485
+ 1535 113
= 5952 5953
spec 5514 64 5515
spec 5954 5890 5955
subst 5899 5901 5456 5951 5956
= 5443 113
= 5442 1
* 1 112
+ 1 5960
+ 51 5961
* 5962 5509
* 5 127
+ 5 5964
+ 51 5965
* 5966 5893
= 5967 1
+ 5446 5636
+ 64 5969
+ 5509 5970
+ 5469 5638
+ 1535 5972
+ 5893 5973
= 5974 1
+ 5450 967
+ 5447 5976
+ 5446 5977
+ 64 5978
+ 5 5979
+ 5473 1137
+ 5470 5981
+ 5469 5982
+ 1535 5983
+ 17 5984
= 5985 1
+ 5 5978
+ 64 5987
+ 17 5983
+ 1535 5989
= 5990 5485
= 5989 1
+ 5 5977
+ 5446 5993
+ 17 5982
+ 5469 5995
= 5996 5492
= 5995 1
+ 5 5976
+ 5447 5999
+ 17 5981
+ 5470 6001
= 6002 5499
+ 17 5506
+ 5473 25
= 6004 6005
spec 5062 5450 5063
spec 6006 967 6007
refl 6000
law 6009
subst 6003 5999 5888 6008 6010
+ 17 5499
+ 5470 25
= 6012 6013
spec 5062 5447 5063
spec 6014 5976 6015
subst 5998 6000 5889 6011 6016
refl 5994
law 6018
subst 5997 5993 5889 6017 6019
+ 17 5492
+ 5469 25
= 6021 6022
spec 5062 5446 5063
spec 6023 5977 6024
subst 5992 5994 5890 6020 6025
refl 5988
law 6027
subst 5991 5987 5890 6026 6028
+ 17 5485
+ 1535 25
= 6030 6031
spec 5062 64 5063
spec 6032 5978 6033
subst 5986 5988 5891 6029 6034
+ 967 5970
+ 5 6036
+ 1137 5973
+ 17 6038
= 6039 25
= 6038 1
+ 967 5969
+ 64 6042
+ 1137 5972
+ 1535 6044
= 6045 5485
= 6044 1
+ 967 5636
+ 5446 6048
+ 1137 5638
+ 5469 6050
= 6051 5492
= 6050 1
+ 967 5450
+ 5447 6054
+ 1137 5473
+ 5470 6056
= 6057 5499
spec 5525 5450 5526
refl 6055
law 6060
subst 6058 6054 5976 6059 6061
+ 1137 5499
+ 5470 5523
= 6063 6064
+ 1295 8
+ 1295 1
+ 5 6067
= 6066 6068
all 6069
spec 34 967 984
spec 6070 5447 6071
spec 6065 5450 6072
subst 6053 6055 5977 6062 6073
refl 6049
law 6075
subst 6052 6048 5977 6074 6076
+ 1137 5492
+ 5469 5523
= 6078 6079
spec 6070 5446 6071
spec 6080 5636 6081
subst 6047 6049 5978 6077 6082
refl 6043
law 6084
subst 6046 6042 5978 6083 6085
+ 1137 5485
+ 1535 5523
= 6087 6088
spec 6070 64 6071
spec 6089 5969 6090
subst 6041 6043 5979 6086 6091
refl 6037
law 6093
subst 6040 6036 5979 6092 6094
+ 5893 1
+ 17 5523
= 6096 6097
spec 4709 967 4710
spec 6098 5970 6099
subst 5975 6037 5980 6095 6100
subst 5975 5980 5891 6035 6101
* 51 5509
* 5961 5509
+ 6103 6104
* 51 5893
* 5965 5893
+ 6106 6107
= 6108 1
+ 5509 6104
+ 5893 6107
= 6111 6096
= 6107 1
+ 5446 5450
+ 5844 6114
+ 5469 5473
+ 5846 6116
= 6117 1
+ 5447 6114
+ 64 6119
+ 5470 6116
+ 1535 6121
= 6122 5485
+ 5470 5492
+ 5469 5499
= 6124 6125
+ 5566 1
+ 5 6127
= 5569 6128
all 6129
spec 34 5447 984
spec 6130 5446 6131
spec 6126 5450 6132
refl 6120
law 6134
subst 6123 6119 5969 6133 6135
spec 5849 6114 5850
subst 6118 6120 5970 6136 6137
* 5960 5509
+ 5854 6139
* 5 5893
* 5964 5893
+ 6141 6142
= 6143 1
+ 5844 6139
+ 5846 6142
= 6146 5847
= 6142 1
* 5960 5
* 5960 967
+ 6149 6150
* 5964 17
* 5964 1137
+ 6152 6153
= 6154 1
+ 5446 6150
+ 5469 6153
= 6157 5492
= 6153 1
* 112 967
* 1 6160
* 127 1137
* 5 6162
= 6163 59
= 6162 1
* 348 112
* 5440 127
= 6167 5308
refl 6166
law 6169
subst 6168 348 967 5865 6170
= 1 6167
* 5440 1
* 127 238
= 6173 6174
all 5330
spec 86 112 984
spec 6176 17 6177
spec 6175 112 6178
subst 6172 6166 6160 6179 6170
subst 6165 6166 5692 6171 6180
subst 6165 5692 5449 5706 6181
refl 6161
law 6183
subst 6164 6160 5449 6182 6184
* 5964 1
* 5 5316
= 6186 6187
spec 85 112 5313
spec 6188 967 6189
subst 6159 6161 5450 6185 6190
refl 6156
law 6192
subst 6158 6150 5450 6191 6193
+ 1 6153
= 6154 6195
= 6152 1
* 1 148
* 5 146
= 6199 59
spec 5863 5 5864
refl 6198
law 6202
subst 6200 148 5445 6201 6203
spec 6188 5 6189
subst 6197 6198 5446 6204 6205
refl 6151
law 6207
subst 6196 6149 5446 6206 6208
subst 6155 6156 6114 6194 6209
* 5964 25
+ 6152 6186
= 6211 6212
* 17 364
* 6214 8
* 6214 5
* 6214 1
+ 6216 6217
= 6215 6218
all 6219
spec 74 5960 984
spec 6220 5 6221
spec 6213 967 6222
subst 6148 6151 6114 6210 6223
refl 6145
law 6225
subst 6147 6139 6114 6224 6226
+ 1 6142
= 6143 6228
refl 6140
law 6230
subst 6229 5854 5844 5859 6231
subst 6144 6145 6115 6227 6232
* 5965 1
+ 59 6186
= 6234 6235
spec 79 5960 4883
spec 6236 5509 6237
subst 6113 6140 6115 6233 6238
subst 6113 6115 5970 6138 6239
refl 6110
law 6241
subst 6112 6104 5970 6240 6242
+ 1 6107
= 6108 6244
= 6106 1
* 51 967
+ 738 6247
* 51 1137
+ 4319 6249
= 6250 1
+ 5 6247
+ 17 6249
= 6253 25
spec 56 967 984
refl 6252
law 6256
subst 6254 6247 967 6255 6257
+ 1 6249
= 6250 6259
spec 56 5 984
refl 6248
law 6262
subst 6260 738 5 6261 6263
subst 6251 6252 5509 6258 6264
* 51 25
+ 4319 55
= 6266 6267
* 51 8
+ 738 55
= 6269 6270
all 6271
spec 74 51 984
spec 6272 5 6273
spec 6268 967 6274
subst 6246 6248 5509 6265 6275
refl 6105
law 6277
subst 6245 6103 5509 6276 6278
subst 6109 6110 5971 6243 6279
* 5966 1
+ 55 6234
= 6281 6282
spec 4975 5961 4976
spec 6283 5509 6284
subst 5968 6105 5971 6280 6285
subst 5968 5971 5891 6102 6286
* 5962 445
* 5966 5441
= 6289 6281
refl 6288
law 6291
subst 6290 445 5509 5869 6292
* 1 5441
= 5442 6294
= 666 1
+ 5961 51
+ 5965 51
= 6298 1
+ 51 5960
+ 1 6300
+ 5 216
+ 51 8
= 6302 6303
spec 34 1 984
spec 33 51 6305
spec 6304 5960 6306
+ 5960 51
+ 1 6308
+ 5964 51
+ 5 6310
= 6311 8
+ 5964 1
+ 1 5964
= 6313 6314
spec 15 5960 984
spec 6315 51 6316
refl 6309
law 6318
subst 6312 6308 6300 6317 6319
+ 5965 1
+ 5 6313
= 6321 6322
spec 22 5960 4752
spec 6323 51 6324
subst 6299 6309 6301 6320 6325
subst 6299 6301 5962 6307 6326
s 5961
= 1 6298
+ 5961 0
s 6330
+ 5965 0
s 6332
= 6333 193
add0 5961
law 6335
refl 6331
law 6337
subst 6334 6330 5961 6336 6338
addS 5961 0
law 6340
subst 6299 6331 6328 6339 6341
refl 6297
law 6343
subst 6329 6297 6328 6342 6344
= 666 193
= 568 1
* 5611 1
* 4952 5
= 6349 1
+ 55 238
+ 738 5667
= 6352 1
+ 1 238
+ 5 5667
= 6355 8
spec 5863 1 5864
refl 6354
law 6358
subst 6356 238 5960 6357 6359
+ 1 5667
= 6352 6361
refl 6351
law 6363
subst 6362 55 1 5375 6364
subst 6353 6354 5961 6360 6365
* 4952 1
+ 55 5316
= 6367 6368
spec 4975 112 4976
spec 6369 1 6370
subst 6350 6351 5961 6366 6371
= 568 64
refl 288
law 6374
subst 6373 283 5611 5837 6375
subst 6347 6348 5961 6372 6376
refl 444
law 6378
subst 6346 288 5961 6377 6379
subst 6296 6328 6297 6345 6380
subst 6296 6297 5962 6327 6381
refl 446
law 6383
subst 6295 444 5962 6382 6384
subst 5959 6288 5963 6293 6385
subst 5959 5963 5891 6287 6386
refl 447
law 6388
subst 5958 446 5891 6387 6389
subst 5444 5892 5456 5957 6390
subst 5444 5456 451 5887 6391
gen 6392
gen 6393
gen 6394
gen 6395
mp 456 5439 6396
intro 6397
imp 423 4137
all 6399
imp 6400 89
all 6401
imp 6402 89
imp 204 6403
all 6404
spec 6404 1 984
spec 92 1 984
mp 92 6406 6407
intro 6408
imp 287 4137
all 6410
imp 6411 89
all 6412
imp 6413 89
imp 379 6414
imp 6404 6415
all 6416
= 7 0
imp 6418 89
all 6419
imp 6420 89
imp 6421 434
all 6422
imp 6423 89
all 6424
imp 6425 89
imp 97 6426
ind 6404
* 6 112
s 6429
* 6430 1
* 303 0
s 6432
= 6431 6433
imp 6434 89
all 6435
imp 6436 89
imp 6421 6437
all 6438
spec 6424 0 984
spec 181 1 984
imp 97 186
imp 2578 6442
= 665 17
imp 6444 89
all 6445
imp 6446 89
imp 108 2618
imp 6447 6448
all 6449
spec 125 193 984
spec 6450 0 6451
spec 6443 1 6452
mp 6421 6453 984
spec 97 1 984
mp 97 6454 6455
mp 180 6441 6456
intro 6457
dne 6458
intro 6459
gen 6460
mp 6439 6440 6461
intro 6462
intro 6463
mp 6427 6428 6464
spec 3310 5 3311
mp 102 6466 3313
mp 379 6467 984
mp 204 984 6468
= 7 561
imp 6470 89
all 6471
imp 6472 89
* 2730 17
s 6474
= 4147 6475
imp 6476 89
all 6477
imp 6478 89
imp 6473 6479
all 6480
imp 6481 89
all 6482
imp 6483 89
* 384 5
= 6485 4362
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
all 6490
= 169 112
imp 6492 89
all 6493
imp 6494 89
= 113 112
imp 6496 89
all 6497
imp 6498 89
* 514 5
= 6500 4373
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 4128 6507
imp 4300 6508
imp 2728 6509
imp 1154 6510
imp 2205 2774
imp 229 6512
all 6513
* 685 5
s 4405
= 6515 6516
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 379 6523
imp 2863 6524
imp 6514 6525
imp 1158 6526
all 6527
= 59 690
imp 6529 89
all 6530
imp 6531 89
imp 363 6532
imp 229 6533
all 6534
* 1983 5
* 2955 1
s 6537
= 6536 6538
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 379 6545
imp 375 6546
imp 6535 6547
imp 1372 6548
all 6549
all 6550
spec 400 112 984
spec 6551 17 6552
spec 6528 17 6553
spec 6511 5 6554
mp 359 6555 984
mp 371 6556 984
spec 92 17 984
mp 6499 6557 6558
mp 6495 6559 984
= 7 563
imp 6561 89
all 6562
imp 6563 89
* 4513 17
s 6565
= 4545 6566
imp 6567 89
all 6568
imp 6569 89
imp 6564 6570
all 6571
imp 6572 89
all 6573
imp 6574 89
= 7 854
imp 6576 89
all 6577
imp 6578 89
* 3056 1
* 3090 17
s 6581
= 6580 6582
imp 6583 89
all 6584
imp 6585 89
imp 6579 6586
all 6587
imp 6588 89
all 6589
imp 6590 89
* 127 6566
+ 6592 17
* 4513 6593
s 6594
= 4545 6595
imp 6596 89
all 6597
imp 6598 89
imp 6564 6599
all 6600
* 17 4362
+ 6602 1
spec 6589 6603 984
* 1983 1
= 6605 5
imp 6606 89
all 6607
imp 6608 89
s 4622
* 4196 6610
* 112 6610
+ 6612 5
* 2730 6613
s 6614
= 1 6595
* 4513 1
s 6617
* 127 6618
+ 6619 1
* 4513 6620
s 6621
* 4515 6618
= 6622 6623
* 3090 1
s 6625
* 5 6626
+ 6627 1
* 3090 6628
s 6629
* 3090 5
s 6631
* 6632 6626
= 6630 6633
all 6634
spec 411 2730 984
spec 6635 112 6636
spec 6624 5 6637
refl 6615
law 6639
subst 6616 6615 6611 6638 6640
= 1 127
imp 6642 89
* 4515 6566
= 4545 6644
imp 6645 89
all 6646
imp 6647 89
* 3090 364
s 6649
= 6605 6650
imp 6651 89
all 6652
imp 6653 89
* 6650 5
= 6605 6655
imp 6656 89
all 6657
imp 6658 89
imp 6654 6659
= 4465 17
imp 6661 89
all 6662
imp 6663 89
= 4465 69
imp 6665 89
all 6666
imp 6667 89
imp 6664 6668
all 6669
* 193 512
s 6671
spec 249 6672 984
spec 6670 4196 6673
spec 6660 6610 6674
= 7 364
imp 6676 89
all 6677
imp 6678 89
= 6580 6650
imp 6680 89
all 6681
imp 6682 89
imp 4542 6683
spec 6684 1 984
spec 209 127 4080
spec 252 1 984
spec 251 127 6687
mp 6564 6688 984
mp 2023 6686 6689
mp 6643 6690 984
mp 6679 6685 6691
mp 4549 6675 6692
mp 6648 984 6693
intro 6694
* 3090 112
s 6696
* 6650 6697
= 6580 6698
imp 6699 89
all 6700
imp 6701 89
subst 3546 1 127 984 3668
* 854 690
s 6704
* 6705 1
= 6706 5
imp 6707 89
all 6708
imp 6709 89
* 6610 4196
= 1 6644
* 4515 1
* 1 4515
= 6713 6714
spec 66 4196 984
spec 6715 6610 6716
refl 6611
law 6718
subst 6712 6611 6711 6717 6719
* 563 519
s 6721
* 6722 1
= 6723 6566
imp 6724 89
all 6725
imp 6726 89
= 6706 6697
imp 6728 89
all 6729
imp 6730 89
* 6697 5
= 6706 6732
imp 6733 89
all 6734
imp 6735 89
imp 6731 6736
* 1021 936
s 6738
* 6739 1
= 6740 17
imp 6741 89
all 6742
imp 6743 89
= 6740 69
imp 6745 89
all 6746
imp 6747 89
imp 6744 6748
all 6749
* 561 512
s 6751
spec 249 6752 984
spec 6750 6610 6753
spec 6737 4196 6754
* 6752 17
= 6756 6610
spec 6725 17 984
mp 6757 6758 984
intro 6759
mp 6727 6755 6760
subst 6710 6711 6611 6720 6761
subst 6702 127 1 6703 6762
mp 6648 984 6763
intro 6764
mp 6643 6695 6765
intro 6766
dne 6767
subst 6609 6611 6615 6641 6768
intro 6769
gen 6770
mp 6601 6604 6771
intro 6772
mp 6591 984 6773
intro 6774
gen 6775
mp 6488 984 6776
intro 6777
dne 6778
mp 6575 984 6779
intro 6780
gen 6781
mp 6491 6560 6782
intro 6783
dne 6784
mp 6484 984 6785
intro 6786
gen 6787
mp 6402 6469 6788
intro 6789
dne 6790
intro 6791
intro 6792
gen 6793
mp 6417 6465 6794
mp 6405 6409 6795
intro 6796
intro 6797
gen 6798
gen 6799
mp 443 6398 6800
intro 6801
s 148
* 17 6803
+ 6804 5
* 112 6805
s 6806
= 6807 1
* 17 17
* 5 6809
* 1 6810
* 1 17
+ 6812 1535
+ 6811 6813
+ 51 6814
s 348
* 6816 6803
= 1 6817
= 6817 1
+ 51 1535
+ 51 6812
* 6820 6821
+ 51 967
+ 51 5445
* 6823 6824
= 6825 1
+ 6811 1535
+ 6821 6827
* 5 5449
+ 6829 967
+ 6824 6830
= 6831 1
+ 6812 6827
+ 51 6833
+ 5445 6830
+ 51 6835
= 6836 216
+ 6829 1
+ 5445 6838
+ 5445 1
+ 6829 6840
= 6839 6841
+ 5468 8
+ 5468 1
+ 5 6844
= 6843 6845
all 6846
spec 34 6812 984
spec 6847 6811 6848
spec 6842 1535 6849
refl 6834
law 6851
subst 6837 6833 6814 6850 6852
+ 6824 1
+ 51 6840
= 6854 6855
+ 4971 1
= 6857 6303
all 6858
spec 23 51 984
spec 6859 6812 6860
spec 6856 6827 6861
subst 6832 6834 6815 6853 6862
* 51 6821
* 1535 6821
+ 6864 6865
* 51 6824
* 967 6824
+ 6867 6868
= 6869 1
+ 6821 6865
+ 6824 6868
= 6872 6854
= 6868 1
+ 1535 6811
+ 967 1
+ 1 967
= 6876 6877
spec 15 1535 984
spec 6878 6811 6879
* 1535 6812
+ 5764 6881
* 967 51
* 967 5445
+ 6883 6884
= 6885 1
+ 1535 6881
+ 967 6884
= 6888 6876
= 6884 1
* 1 6809
* 5 6891
* 5 5448
* 17 6893
= 6894 1
* 64 6809
spec 5773 6809 5774
* 59 6809
* 69 5448
* 1 5448
= 6899 6900
= 70 6812
spec 66 5 984
spec 6902 1 6903
refl 6898
law 6905
subst 6901 59 64 6904 6906
= 1 6899
* 148 1
* 112 59
= 6909 6910
all 6911
spec 86 5 984
spec 6912 1 6913
spec 84 6809 6914
subst 6908 6898 6892 6915 6906
subst 6895 6898 6896 6907 6916
subst 6895 6896 6811 6897 6917
* 17 6812
* 5 6919
* 112 5445
* 17 6921
= 6922 70
= 6921 1
* 6812 17
* 5445 1
* 5 238
= 6926 6927
spec 85 17 5313
spec 6928 17 6929
* 70 17
* 148 112
= 6932 5960
= 238 5960
spec 66 17 984
spec 6934 1 6935
refl 6931
law 6937
subst 6933 70 6812 6936 6938
= 1 6932
spec 5703 1 5704
spec 6911 17 6941
subst 6940 6931 6919 6942 6938
subst 6924 6931 6925 6939 6943
subst 6924 6925 6891 6930 6944
refl 6920
law 6946
subst 6923 6919 6891 6945 6947
* 17 238
= 5791 6949
spec 6912 17 6913
spec 6950 6812 6951
subst 6890 6920 6892 6948 6952
subst 6890 6892 6811 6918 6953
refl 6887
law 6955
subst 6889 6881 6811 6954 6956
+ 1 6884
= 6885 6958
spec 53 1535 984
refl 6882
law 6961
subst 6959 5764 1535 6960 6962
subst 6886 6887 6875 6957 6963
* 967 216
+ 6883 5791
= 6965 6966
* 1137 8
* 1137 5
+ 6969 5697
= 6968 6970
all 6971
spec 74 1535 984
spec 6972 51 6973
spec 6967 6812 6974
subst 6874 6882 6875 6964 6975
subst 6874 6875 6827 6880 6976
refl 6871
law 6978
subst 6873 6865 6827 6977 6979
+ 1 6868
= 6869 6981
= 6867 1
* 51 51
* 51 6812
+ 6984 6985
* 51 5445
+ 6984 6987
= 6988 1
+ 51 6985
+ 51 6987
= 6991 216
spec 56 6812 984
refl 6990
law 6994
subst 6992 6985 6812 6993 6995
+ 1 6987
= 6988 6997
spec 56 51 984
refl 6986
law 7000
subst 6998 6984 51 6999 7001
subst 6989 6990 6821 6996 7002
* 51 216
+ 6984 55
= 7004 7005
spec 6272 51 6273
spec 7006 6812 7007
subst 6983 6986 6821 7003 7008
refl 6866
law 7010
subst 6982 6864 6821 7009 7011
subst 6870 6871 6828 6980 7012
* 6823 1
+ 55 5791
= 7014 7015
spec 4975 1535 4976
spec 7016 6821 7017
subst 6826 6866 6828 7013 7018
subst 6826 6828 6815 6863 7019
* 6820 402
* 6823 6803
= 7022 7014
= 6803 1
+ 6812 51
+ 1 5445
= 6840 7026
spec 15 6812 984
spec 7027 51 7028
s 6812
+ 5445 51
= 1 7031
= 7031 1
+ 6812 0
s 7034
+ 5445 0
s 7036
= 7037 193
add0 6812
law 7039
refl 7035
law 7041
subst 7038 7034 6812 7040 7042
addS 6812 0
law 7044
subst 7033 7035 7030 7043 7045
refl 7025
law 7047
subst 7032 7025 7030 7046 7048
= 6803 193
refl 402
law 7051
subst 7050 70 6812 6936 7052
subst 7024 7030 7025 7049 7053
subst 7024 7025 6821 7029 7054
refl 7021
law 7056
subst 7023 402 6821 7055 7057
* 1 6803
= 6817 7059
= 6816 1
+ 1535 51
spec 6878 51 6879
s 1535
+ 967 51
= 1 7065
= 7065 1
+ 1535 0
s 7068
+ 967 0
s 7070
= 7071 193
add0 1535
law 7073
refl 7069
law 7075
subst 7072 7068 1535 7074 7076
addS 1535 0
law 7078
subst 7067 7069 7064 7077 7079
refl 7062
law 7081
subst 7066 7062 7064 7080 7082
= 6816 193
spec 6934 5 6935
refl 407
law 7086
subst 7084 69 1535 7085 7087
subst 7061 7064 7062 7083 7088
subst 7061 7062 6820 7063 7089
refl 408
law 7091
subst 7060 407 6820 7090 7092
subst 6819 7021 6822 7058 7093
subst 6819 6822 6815 7020 7094
subst 6818 408 6815 7095 7092
+ 6814 51
+ 5445 967
+ 6829 7098
+ 7099 51
= 7100 1
+ 51 6813
+ 6811 7102
+ 6829 216
+ 51 6838
= 7104 7105
* 17 5472
+ 7107 8
+ 7107 1
+ 5 7109
= 7108 7110
all 7111
spec 34 6811 984
spec 7112 51 7113
spec 7106 6813 7114
+ 6813 51
+ 6811 7116
+ 7098 51
+ 6829 7118
= 7119 6838
= 7118 1
+ 6812 6820
+ 5445 216
= 7123 6855
spec 6847 51 6848
spec 7124 1535 7125
+ 6812 7062
+ 5445 7065
= 7128 6840
refl 7127
law 7130
subst 7129 7062 6820 7063 7131
+ 7098 1
+ 5445 6876
= 7133 7134
+ 5468 5
+ 7136 1
= 7137 6843
all 7138
spec 23 6812 984
spec 7139 1535 7140
spec 7135 51 7141
subst 7121 7127 7122 7132 7142
subst 7121 7122 7102 7126 7143
refl 7117
law 7145
subst 7120 7116 7102 7144 7146
+ 7099 1
+ 6829 7133
= 7148 7149
+ 7107 5
+ 7151 1
= 7152 7108
all 7153
spec 23 6811 984
spec 7154 6813 7155
spec 7150 51 7156
subst 7101 7117 7103 7147 7157
subst 7101 7103 6815 7115 7158
s 6814
= 1 7100
+ 6814 0
s 7162
+ 7099 0
s 7164
= 7165 193
add0 6814
law 7167
refl 7163
law 7169
subst 7166 7162 6814 7168 7170
addS 6814 0
law 7172
subst 7101 7163 7160 7171 7173
refl 7097
law 7175
subst 7161 7097 7160 7174 7176
= 6807 193
= 6806 1
* 1 1535
+ 7180 5
+ 1 7181
* 17 7182
* 5 967
+ 7184 17
+ 5 7185
* 112 7186
= 7187 1
* 17 7181
+ 70 7189
* 112 7185
+ 148 7191
= 7192 1
+ 6812 7189
+ 5445 7191
= 7195 6840
= 7191 1
* 17 7180
+ 7198 69
* 112 7184
+ 7200 348
= 7201 1
+ 6811 69
+ 6829 348
= 7204 6838
refl 7203
law 7206
subst 7205 69 1535 7085 7207
+ 1 348
= 7201 7209
= 7200 1
* 17 1535
* 1 7212
* 5 6160
= 7214 59
= 6160 1
* 1535 17
spec 6950 17 6951
* 69 17
= 6166 5960
refl 7219
law 7221
subst 7220 69 1535 7085 7222
= 1 6166
* 348 1
* 112 70
= 7225 7226
spec 5703 5 5704
spec 7227 17 7228
subst 7224 7219 7212 7229 7222
subst 7216 7219 7217 7223 7230
subst 7216 7217 6810 7218 7231
refl 7213
law 7233
subst 7215 7212 6810 7232 7234
* 6812 1535
spec 6928 1535 6929
* 70 1535
* 148 967
= 7239 5447
refl 7238
law 7241
subst 7240 70 6812 6936 7242
= 1 7239
spec 6911 1535 6941
subst 7244 7238 7198 7245 7242
subst 7211 7238 7236 7243 7246
subst 7211 7236 7213 7237 7247
subst 7211 7213 6811 7235 7248
refl 7199
law 7250
subst 7210 7198 6811 7249 7251
subst 7202 7203 6827 7208 7252
+ 7184 1
* 112 7254
+ 7200 238
= 7255 7256
spec 5670 7180 5671
spec 7257 5 7258
subst 7197 7199 6827 7253 7259
refl 7194
law 7261
subst 7196 7189 6827 7260 7262
+ 1 7191
= 7192 7264
refl 7190
law 7266
subst 7265 70 6812 6936 7267
subst 7193 7194 6833 7263 7268
spec 5670 1 5671
spec 4819 7181 7270
subst 7188 7190 6833 7269 7271
subst 7188 6833 6814 6850 7272
= 6806 238
= 6805 1
+ 7181 1
+ 7185 5
= 7277 1
+ 7180 13
+ 7184 8
+ 5 7254
= 7280 7281
* 17 1137
+ 7283 8
+ 7283 1
+ 5 7285
= 7284 7286
all 7287
spec 34 7180 984
spec 7288 1 7289
spec 7282 5 7290
+ 7180 8
+ 7184 18
= 7293 7254
refl 7292
law 7295
subst 7294 8 13 5020 7296
+ 7185 1
+ 7184 25
= 7298 7299
+ 7283 5
+ 7301 1
= 7302 7284
all 7303
spec 23 7180 984
spec 7304 5 7305
spec 7300 1 7306
subst 7278 7292 7279 7297 7307
subst 7278 7279 7182 7291 7308
= 6805 13
= 6804 1
* 5 6821
* 17 6824
= 7313 1
+ 5 7180
spec 4106 7180 4107
* 5 6812
+ 4803 7317
* 17 5445
+ 4806 7319
= 7320 1
+ 5 7317
+ 17 7319
= 7323 25
= 7319 1
* 64 17
spec 5773 17 5774
* 59 17
* 69 112
= 7329 5960
refl 7328
law 7331
subst 7330 59 64 6904 7332
= 1 7329
spec 84 17 6914
subst 7334 7328 7317 7335 7332
subst 7325 7328 7326 7333 7336
subst 7325 7326 7180 7327 7337
refl 7322
law 7339
subst 7324 7317 7180 7338 7340
+ 1 7319
= 7320 7342
refl 7318
law 7344
subst 7343 4803 5 4829 7345
subst 7321 7322 7315 7341 7346
spec 4836 6812 4837
subst 7314 7318 7315 7347 7348
subst 7314 7315 7181 7316 7349
= 6804 70
refl 403
law 7352
subst 7351 402 6821 7055 7353
subst 7311 7312 7181 7350 7354
refl 404
law 7356
subst 7310 403 7181 7355 7357
subst 7275 7276 7182 7309 7358
refl 405
law 7360
subst 7274 404 7182 7359 7361
subst 7179 7183 6814 7273 7362
refl 406
law 7364
subst 7178 405 6814 7363 7365
subst 6808 7160 7097 7177 7366
subst 6808 7097 6815 7159 7367
subst 6808 6815 408 7096 7368
gen 7369
gen 7370
gen 7371
mp 412 6802 7372
intro 7373
* 2391 5
* 6752 1
s 7376
= 7375 7377
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
= 58 364
imp 7385 89
all 7386
spec 2727 193 984
spec 220 1 984
mp 220 7388 7389
= 113 127
imp 7391 89
all 7392
imp 7393 89
imp 635 186
imp 2540 7395
spec 6450 17 6451
spec 7396 112 7397
+ 193 5
= 7399 17
spec 421 5 984
+ 6 17
= 7402 1
+ 51 13
+ 168 5
= 1 7405
= 7405 1
+ 51 17
+ 7408 5
= 7409 1
+ 51 18
= 7411 216
refl 6303
law 7413
subst 7412 8 13 5020 7414
+ 7408 1
+ 51 25
= 7416 7417
spec 6859 5 6860
spec 7418 1 7419
subst 7410 6303 7404 7415 7420
= 7405 13
= 168 1
+ 5 51
spec 4106 51 4107
+ 17 51
= 1 7426
= 7426 1
+ 5 0
s 7429
+ 17 0
s 7431
= 7432 193
add0 5
law 7434
refl 7430
law 7436
subst 7433 7429 5 7435 7437
addS 5 0
law 7439
subst 7428 7430 6 7438 7440
refl 7424
law 7442
subst 7427 7424 6 7441 7443
subst 7423 7424 4971 7425 7444
refl 7
law 7446
subst 7422 6 4971 7445 7447
subst 7407 6857 7404 7421 7448
subst 7406 7 7404 7449 7447
+ 216 5
spec 6859 1 6860
spec 6858 5 7452
= 7402 42
= 6 1
+ 1 51
spec 15 1 984
spec 14 51 7457
= 1 7424
= 7424 1
+ 1 0
s 7461
= 7430 193
add0 1
law 7464
refl 7462
law 7466
subst 7463 7461 1 7465 7467
addS 1 0
law 7469
subst 7460 7462 193 7468 7470
refl 7456
law 7472
subst 7459 7456 193 7471 7473
subst 7455 7456 216 7458 7474
refl 7399
law 7476
subst 7454 193 216 7475 7477
subst 7403 7451 7404 7453 7478
subst 7403 7404 7 7450 7479
subst 7403 7 17 984 7480
mp 7400 7401 7481
intro 7482
mp 423 7398 7483
mp 7394 7484 984
mp 4128 7390 7485
* 2889 5
s 6723
= 7487 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
all 7493
imp 7494 89
* 2391 1
* 2390 2390
* 2390 7497
s 7498
= 7496 7499
imp 7500 89
all 7501
= 216 2390
imp 7503 89
all 7504
imp 7505 89
spec 346 380 984
= 216 568
imp 7508 89
all 7509
imp 7510 89
imp 229 7511
imp 4308 7512
spec 236 168 984
spec 7513 364 7514
mp 4304 7515 4340
mp 1158 7516 984
mp 7506 7507 7517
* 563 690
s 7519
* 7520 5
s 6706
= 7521 7522
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
* 561 17
* 561 2888
* 7530 7531
+ 7532 5
* 2889 7533
= 7534 7488
imp 7535 89
all 7536
imp 7537 89
* 283 5
* 283 2390
* 7539 7540
+ 7541 1
spec 7527 7542 984
* 2391 7542
* 6752 7541
s 7545
= 7544 7546
spec 7536 7541 984
= 7534 1
* 2391 7541
+ 7550 7496
* 2889 7532
+ 7552 7487
= 7553 1
+ 7550 7499
* 2888 2888
* 2888 7556
s 7557
+ 7552 7558
= 7559 1
* 513 7541
s 7561
+ 7550 7562
* 2778 7532
s 7564
+ 7552 7565
= 7566 1
+ 2391 513
* 7568 7541
s 7569
+ 2889 2778
* 7571 7532
s 7572
* 1 7532
s 7574
= 7573 7575
= 1 6722
= 6722 1
+ 283 168
* 7579 512
s 7580
+ 561 283
* 7582 519
s 7583
= 7584 1
+ 2390 513
s 7586
= 1 7571
+ 2889 1
+ 2888 1
s 7590
= 7589 7591
spec 11 2390 984
spec 7592 513 7593
refl 7568
law 7595
subst 7588 7568 7587 7594 7596
= 7584 193
* 7582 1
+ 571 288
= 7599 7600
+ 563 5
* 7602 1
+ 3542 59
= 7603 7604
all 7605
spec 80 283 984
spec 7606 168 7607
spec 7601 512 7608
refl 7581
law 7610
subst 7598 7580 7586 7609 7611
subst 7585 7587 7568 7597 7612
* 1 519
s 7614
= 6722 7615
+ 283 17
s 7617
= 1 7582
addS 283 17
law 7620
refl 7579
law 7622
subst 7619 7579 7618 7621 7623
= 563 193
+ 561 112
= 1 7626
refl 7617
law 7628
subst 7627 7617 127 984 7629
refl 561
law 7631
subst 7625 127 7617 7630 7632
subst 4983 7618 7579 7624 7633
refl 6752
law 7635
subst 7616 561 7579 7634 7636
subst 7578 7581 7568 7613 7637
subst 7577 6752 7568 7638 7636
refl 7570
law 7640
subst 7576 7568 6752 7639 7641
+ 7550 7561
s 7643
+ 7552 7564
s 7645
= 7646 193
= 1 7572
* 7571 1
* 2889 1
* 2778 1
+ 7650 7651
= 7649 7652
+ 7520 5
* 7654 1
* 7520 1
+ 7656 59
= 7655 7657
all 7658
spec 80 2391 984
spec 7659 513 7660
spec 7653 7541 7661
refl 7569
law 7663
subst 7648 7569 7643 7662 7664
refl 7644
law 7666
subst 7647 7643 7569 7665 7667
addS 7550 7561
law 7669
subst 7567 7644 7570 7668 7670
subst 7567 7570 7546 7642 7671
+ 7552 193
= 7559 7673
= 1 7564
= 7564 1
* 168 7539
* 512 7540
* 7677 7678
* 519 7531
* 1 7680
= 7681 7557
* 283 7530
= 1 7683
= 7683 1
* 283 758
* 283 17
* 561 7687
= 7688 571
refl 7686
law 7690
subst 7689 758 512 984 7691
+ 7184 5445
+ 1535 7693
+ 5 7694
= 1 7688
= 7688 1
+ 5 1535
* 5611 7698
* 4952 5451
= 7700 1
+ 7698 7693
+ 5451 1
+ 17 6876
= 7703 7704
spec 4709 1535 4710
spec 7705 7693 7706
* 51 7698
* 112 7698
+ 7708 7709
* 51 5451
* 127 5451
+ 7711 7712
= 7713 1
+ 7698 7709
+ 5451 7712
= 7716 7703
= 7712 1
+ 5445 7184
+ 1 5468
= 6844 7720
spec 15 5445 984
spec 7721 7184 7722
* 112 1535
+ 148 7724
* 127 967
+ 146 7726
= 7727 1
+ 5445 7724
+ 5468 7726
= 7730 6844
= 7726 1
* 5 348
* 17 5440
= 7734 70
refl 7733
law 7736
subst 7735 348 967 5865 7737
* 5445 17
* 5468 1
* 17 5316
= 7740 7741
spec 6912 112 6913
spec 7742 17 7743
* 148 17
* 146 112
= 7746 5960
refl 7745
law 7748
subst 7747 148 5445 6201 7749
= 1 7746
* 146 1
* 127 70
= 7752 7753
spec 6176 5 6177
spec 7754 17 7755
subst 7751 7745 7724 7756 7749
subst 7732 7745 7739 7750 7757
subst 7732 7739 7733 7744 7758
subst 7732 7733 7184 7738 7759
refl 7729
law 7761
subst 7731 7724 7184 7760 7762
+ 1 7726
= 7727 7764
refl 7725
law 7766
subst 7765 148 5445 6201 7767
subst 7728 7729 7719 7763 7768
* 127 25
+ 146 5316
= 7770 7771
* 364 8
+ 5318 4968
= 7773 7774
all 7775
spec 74 112 984
spec 7776 5 7777
spec 7772 1535 7778
subst 7718 7725 7719 7769 7779
subst 7718 7719 7693 7723 7780
refl 7715
law 7782
subst 7717 7709 7693 7781 7783
+ 1 7712
= 7713 7785
= 7711 1
* 51 1535
+ 738 7788
+ 4319 6247
= 7790 1
+ 5 7788
+ 17 6247
= 7793 25
spec 56 1535 984
refl 7792
law 7796
subst 7794 7788 1535 7795 7797
+ 1 6247
= 7790 7799
refl 7789
law 7801
subst 7800 738 5 6261 7802
subst 7791 7792 7698 7798 7803
spec 6268 1535 6274
subst 7787 7789 7698 7804 7805
refl 7710
law 7807
subst 7786 7708 7698 7806 7808
subst 7714 7715 7702 7784 7809
spec 6369 7698 6370
subst 7701 7710 7702 7810 7811
subst 7701 7702 7695 7707 7812
* 5611 758
* 4952 7687
= 7815 6367
= 7687 1
* 7408 5
* 5611 17
= 7819 1
+ 738 69
+ 4319 348
= 7822 1
+ 5 69
+ 17 348
= 7825 25
refl 7824
law 7827
subst 7826 69 1535 7085 7828
= 7822 7209
refl 7821
law 7831
subst 7830 738 5 6261 7832
subst 7823 7824 7698 7829 7833
= 6348 6351
spec 4975 17 4976
spec 7835 5 7836
subst 7820 7821 7698 7834 7837
= 7687 6812
= 283 1
spec 2328 51 2329
= 1 5819
= 5819 1
= 5824 193
add0 17
law 7845
refl 7432
law 7847
subst 7844 7431 17 7846 7848
addS 17 0
law 7850
subst 7843 7432 168 7849 7851
refl 7426
law 7853
subst 7842 7426 168 7852 7854
subst 7840 7426 7408 7841 7855
refl 758
law 7857
subst 7839 168 7408 7856 7858
subst 7817 7818 7698 7838 7859
refl 7814
law 7861
subst 7816 758 7698 7860 7862
* 1 7687
= 7688 7864
subst 7865 283 5611 5837 7691
subst 7697 7814 7699 7863 7866
subst 7697 7699 7695 7813 7867
subst 7696 7686 7695 7868 7691
+ 5 5445
* 7408 7870
+ 17 5468
* 5611 7872
= 7873 1
+ 1535 7184
+ 7870 7875
+ 967 7283
+ 7872 7877
= 7878 1
+ 5445 7875
+ 5 7880
+ 5468 7877
+ 17 7882
= 7883 25
= 7882 1
+ 1535 7719
+ 5468 7283
+ 967 7887
= 7888 6876
refl 7886
law 7890
subst 7889 7719 7693 7723 7891
+ 5468 6876
+ 967 6844
= 7893 7894
+ 5582 8
+ 5582 1
+ 5 7897
= 7896 7898
all 7899
spec 34 5445 984
spec 7900 1535 7901
spec 7895 7184 7902
subst 7885 7886 7694 7892 7903
refl 7881
law 7905
subst 7884 7880 7694 7904 7906
+ 7872 1
+ 17 6844
= 7908 7909
spec 4709 5445 4710
spec 7910 7875 7911
subst 7879 7881 7695 7907 7912
* 51 7870
* 17 7870
+ 7914 7915
* 51 7872
* 112 7872
+ 7917 7918
= 7919 1
+ 7870 7915
+ 7872 7918
= 7922 7908
= 7918 1
+ 69 7319
* 112 5468
+ 348 7926
= 7927 1
+ 1535 7319
+ 967 7926
= 7930 6876
= 7926 1
* 1535 112
spec 6950 112 6951
* 348 127
= 7935 5308
refl 7329
law 7937
subst 7936 69 1535 7085 7938
= 1 7935
spec 7227 112 7228
subst 7940 7329 7319 7941 7938
subst 7932 7329 7933 7939 7942
subst 7932 7933 7184 7934 7943
refl 7929
law 7945
subst 7931 7319 7184 7944 7946
+ 1 7926
= 7927 7948
refl 7925
law 7950
subst 7949 69 1535 7085 7951
subst 7928 7929 7875 7947 7952
* 112 25
+ 348 238
= 7954 7955
spec 5670 5 5671
spec 7956 5445 7957
subst 7924 7925 7875 7953 7958
refl 7921
law 7960
subst 7923 7915 7875 7959 7961
+ 1 7918
= 7919 7963
= 7917 1
+ 738 6987
* 51 5468
+ 4319 7967
= 7968 1
+ 5 6987
+ 17 7967
= 7971 25
spec 56 5445 984
refl 7970
law 7974
subst 7972 6987 5445 7973 7975
+ 1 7967
= 7968 7977
refl 7966
law 7979
subst 7978 738 5 6261 7980
subst 7969 7970 7870 7976 7981
spec 6268 5445 6274
subst 7965 7966 7870 7982 7983
refl 7916
law 7985
subst 7964 7914 7870 7984 7986
subst 7920 7921 7876 7962 7987
spec 7835 7870 7836
subst 7874 7916 7876 7988 7989
subst 7874 7876 7695 7913 7990
* 7408 7539
* 5611 7530
= 7993 6348
= 7530 1
* 5611 5
* 4952 17
= 7997 1
+ 738 148
+ 4319 146
= 8000 1
+ 5 148
+ 17 146
= 8003 25
refl 8002
law 8005
subst 8004 148 5445 6201 8006
+ 1 146
= 8000 8008
refl 7999
law 8010
subst 8009 738 5 6261 8011
subst 8001 8002 7870 8007 8012
spec 6369 5 6370
subst 7998 7999 7870 8013 8014
= 7530 6812
refl 7539
law 8017
subst 8016 283 5611 5837 8018
subst 7995 7996 7870 8015 8019
refl 7992
law 8021
subst 7994 7539 7870 8020 8022
* 1 7530
= 7683 8024
refl 7677
law 8026
subst 8025 168 7408 7856 8027
subst 7685 7992 7871 8023 8028
subst 7685 7871 7695 7991 8029
subst 7685 7695 7686 7869 8030
subst 7685 7686 2390 7692 8031
subst 7684 7677 2390 8032 8027
* 2888 1
= 8034 7557
= 1 7680
= 7680 1
* 512 283
* 8038 2390
* 519 561
* 8040 2888
* 1 2888
= 8041 8042
* 519 1
= 8044 7614
spec 66 512 984
spec 8045 283 8046
refl 8039
law 8048
subst 8043 8038 2390 8047 8049
= 1 8041
* 8040 1
* 519 571
= 8052 8053
* 690 5
* 8055 1
* 690 59
= 8056 8057
all 8058
spec 86 512 984
spec 8059 283 8060
spec 8054 2390 8061
subst 8051 8039 7678 8062 8049
subst 8037 8039 7497 8050 8063
refl 7678
law 8065
subst 8036 7678 7497 8064 8066
refl 7498
law 8068
subst 8035 7497 7678 8067 8069
subst 7682 2390 7677 8033 8070
* 7530 1
* 2778 8072
* 7683 8044
= 8073 8074
* 4422 59
* 690 1
* 568 8077
= 8076 8078
all 8079
* 3538 59
* 1702 70
= 8081 8082
all 8083
all 8084
spec 354 168 984
spec 8085 512 8086
spec 8080 7539 8087
spec 8075 7540 8088
subst 7676 7679 7498 8071 8089
refl 7561
law 8091
subst 7675 7561 7498 8090 8092
refl 7555
law 8094
subst 7674 7498 7561 8093 8095
subst 7560 7563 7546 7672 8096
+ 7552 1
= 7553 8098
refl 7551
law 8100
subst 8099 7496 7499 984 8101
subst 7554 7555 7546 8097 8102
+ 7532 1
* 2889 8104
+ 7552 7650
= 8105 8106
* 7520 8
+ 7521 7656
= 8108 8109
all 8110
spec 74 2391 984
spec 8111 7541 8112
spec 8107 1 8113
subst 7549 7551 7546 8103 8114
mp 7547 7548 8115
intro 8116
mp 7538 7543 8117
intro 8118
mp 7529 984 8119
intro 8120
gen 8121
mp 7502 7518 8122
intro 8123
dne 8124
mp 7495 984 8125
intro 8126
gen 8127
mp 7387 7486 8128
intro 8129
dne 8130
mp 7384 984 8131
intro 8132
gen 8133
mp 378 984 8134
intro 8135
dne 8136
intro 8137
intro 8138
intro 8139
intro 8140
gen 8141
gen 8142
gen 8143
gen 8144
mp 401 7374 8145
intro 8146
* 5440 69
= 8148 1
* 112 83
* 112 69
* 127 8151
= 8152 1
* 112 5772
* 146 148
= 1 8155
spec 7754 70 7755
refl 350
law 8158
subst 8156 350 8154 8157 8159
= 8152 5316
= 8151 1
* 17 148
= 1 8163
= 8163 1
= 8163 70
refl 5772
law 8167
subst 8166 70 6812 6936 8168
subst 8165 7317 7180 7338 8169
subst 8164 5772 7180 8170 8168
* 17 64
= 7724 1
* 1 69
= 7733 59
refl 8174
law 8176
subst 8175 69 1535 7085 8177
* 6812 5
spec 6928 5 6929
* 70 5
= 7745 6812
refl 8181
law 8183
subst 8182 70 6812 6936 8184
= 1 7745
spec 6911 5 6941
subst 8186 8181 8172 8187 8184
subst 8173 8181 8179 8185 8188
subst 8173 8179 8174 8180 8189
subst 8173 8174 7180 8178 8190
= 8151 238
refl 83
law 8193
subst 8192 59 64 6904 8194
subst 8162 8172 7180 8191 8195
subst 8162 7180 5772 8171 8196
refl 8150
law 8198
subst 8161 83 5772 8197 8199
subst 8153 8154 350 8160 8200
spec 6175 59 6178
subst 8149 8150 350 8201 8202
gen 8203
gen 8204
gen 8205
gen 8206
mp 355 8147 8207
intro 8208
spec 337 1 984
mp 229 8210 984
* 168 1
* 17 6809
s 8213
= 8212 8214
imp 8215 89
all 8216
imp 8217 89
s 59
* 6 8219
= 8220 341
spec 8216 8219 984
s 64
* 193 8223
* 1 1
* 1 8225
s 8226
= 8224 8227
subst 3070 5 193 984 3072
s 6
* 6 5
s 8231
* 8230 8232
= 8233 1
+ 8225 8226
+ 8225 8235
+ 8225 8236
+ 1 8237
+ 1 8238
+ 1 8239
+ 51 8240
+ 51 8241
* 193 193
* 193 8243
s 8244
* 6 6
* 6 8246
s 8247
= 1 8248
= 8248 1
+ 8241 51
+ 339 340
+ 339 8252
+ 339 8253
+ 5 8254
+ 5 8255
+ 5 8256
+ 51 8257
+ 8258 51
= 8259 1
+ 8240 51
+ 51 8261
+ 8257 51
+ 51 8263
= 8264 216
= 8263 1
+ 51 8239
+ 1 8267
spec 6304 8239 6306
+ 8239 51
+ 1 8270
+ 8256 51
+ 5 8272
= 8273 8
= 8272 1
+ 51 8238
+ 1 8276
spec 6304 8238 6306
+ 8238 51
+ 1 8279
+ 8255 51
+ 5 8281
= 8282 8
= 8281 1
+ 51 8237
+ 1 8285
spec 6304 8237 6306
+ 8237 51
+ 1 8288
+ 8254 51
+ 5 8290
= 8291 8
= 8290 1
+ 51 8236
+ 8225 8294
+ 339 216
+ 339 1
+ 51 8297
= 8296 8298
+ 6809 8
+ 6809 1
+ 5 8301
= 8300 8302
all 8303
spec 34 8225 984
spec 8304 51 8305
spec 8299 8236 8306
+ 8236 51
+ 8225 8308
+ 8253 51
+ 339 8310
= 8311 8297
= 8310 1
+ 51 8235
+ 8225 8314
spec 8299 8235 8306
+ 8235 51
+ 8225 8317
+ 8252 51
+ 339 8319
= 8320 8297
= 8319 1
+ 51 8226
+ 8225 8323
spec 8299 8226 8306
+ 8226 51
+ 8225 8326
+ 340 51
+ 339 8328
= 8329 8297
+ 340 1
+ 1 340
= 8331 8332
spec 15 8226 984
spec 8333 51 8334
refl 8327
law 8336
subst 8330 8326 8323 8335 8337
+ 8252 1
+ 339 8331
= 8339 8340
+ 6809 5
+ 8342 1
= 8343 8300
all 8344
spec 23 8225 984
spec 8345 8226 8346
spec 8341 51 8347
subst 8322 8327 8324 8338 8348
subst 8322 8324 8314 8325 8349
refl 8318
law 8351
subst 8321 8317 8314 8350 8352
+ 8253 1
+ 339 8339
= 8354 8355
spec 8345 8235 8346
spec 8356 51 8357
subst 8313 8318 8315 8353 8358
subst 8313 8315 8294 8316 8359
refl 8309
law 8361
subst 8312 8308 8294 8360 8362
+ 8254 1
+ 339 8354
= 8364 8365
spec 8345 8236 8346
spec 8366 51 8367
subst 8293 8309 8295 8363 8368
subst 8293 8295 8285 8307 8369
refl 8289
law 8371
subst 8292 8288 8285 8370 8372
+ 8255 1
+ 5 8364
= 8374 8375
spec 22 8237 4752
spec 8376 51 8377
subst 8284 8289 8286 8373 8378
subst 8284 8286 8276 8287 8379
refl 8280
law 8381
subst 8283 8279 8276 8380 8382
+ 8256 1
+ 5 8374
= 8384 8385
spec 22 8238 4752
spec 8386 51 8387
subst 8275 8280 8277 8383 8388
subst 8275 8277 8267 8278 8389
refl 8271
law 8391
subst 8274 8270 8267 8390 8392
+ 8257 1
+ 5 8384
= 8394 8395
spec 22 8239 4752
spec 8396 51 8397
subst 8266 8271 8268 8393 8398
subst 8266 8268 8241 8269 8399
refl 8262
law 8401
subst 8265 8261 8241 8400 8402
+ 8258 1
+ 51 8394
= 8404 8405
spec 6859 8240 6860
spec 8406 51 8407
subst 8260 8262 8242 8403 8408
s 8241
= 1 8259
+ 8241 0
s 8412
+ 8258 0
s 8414
= 8415 193
add0 8241
law 8417
refl 8413
law 8419
subst 8416 8412 8241 8418 8420
addS 8241 0
law 8422
subst 8260 8413 8410 8421 8423
refl 8251
law 8425
subst 8411 8251 8410 8424 8426
= 8248 193
= 8247 1
+ 1 8225
+ 1 8430
+ 51 8431
* 216 8432
+ 5 339
+ 5 8434
+ 51 8435
* 4971 8436
= 8437 1
+ 1 8236
+ 8432 8439
+ 5 8253
+ 8436 8441
= 8442 1
+ 8431 8439
+ 51 8444
+ 8435 8441
+ 51 8446
= 8447 216
= 8446 1
+ 8430 8439
+ 1 8450
+ 8434 8441
+ 5 8452
= 8453 8
= 8452 1
+ 8225 8439
+ 1 8456
+ 339 8441
+ 5 8458
= 8459 8
+ 339 8
+ 5 8297
= 8461 8462
spec 8304 1 8305
spec 8463 8236 8464
refl 8457
law 8466
subst 8460 8456 8238 8465 8467
+ 8434 1
= 8469 8462
spec 22 8225 4752
spec 8470 8439 8471
subst 8455 8457 8239 8468 8472
refl 8451
law 8474
subst 8454 8450 8239 8473 8475
+ 8435 1
+ 5 8469
= 8477 8478
spec 22 8430 4752
spec 8479 8439 8480
subst 8449 8451 8240 8476 8481
refl 8445
law 8483
subst 8448 8444 8240 8482 8484
+ 8436 1
+ 51 8477
= 8486 8487
spec 6859 8431 6860
spec 8488 8439 8489
subst 8443 8445 8241 8485 8490
* 51 8432
* 1 8432
+ 8492 8493
* 51 8436
* 5 8436
+ 8495 8496
= 8497 1
+ 8432 8493
+ 8436 8496
= 8500 8486
= 8496 1
* 1 8431
+ 52 8503
* 5 8435
+ 4803 8505
= 8506 1
+ 1 8503
+ 5 8505
= 8509 8
= 8505 1
* 1 8430
+ 8225 8512
* 5 8434
+ 339 8514
= 8515 8297
* 5 8
+ 339 59
= 8517 8518
spec 73 1 4857
spec 8519 8225 8520
refl 8513
law 8522
subst 8516 8512 8235 8521 8523
spec 8519 8430 8520
subst 8511 8513 8236 8524 8525
refl 8508
law 8527
subst 8510 8503 8236 8526 8528
+ 1 8505
= 8506 8530
refl 8504
law 8532
subst 8531 52 1 4865 8533
subst 8507 8508 8439 8529 8534
spec 4872 8431 4873
subst 8502 8504 8439 8535 8536
refl 8499
law 8538
subst 8501 8493 8439 8537 8539
+ 1 8496
= 8497 8541
= 8495 1
* 51 8431
+ 6984 8544
* 51 8435
+ 6984 8546
= 8547 1
+ 51 8544
+ 51 8546
= 8550 216
= 8546 1
* 51 8430
+ 55 8553
* 51 8434
+ 738 8555
= 8556 1
+ 1 8553
+ 5 8555
= 8559 8
= 8555 1
* 51 8225
+ 55 8562
* 51 339
+ 738 8564
= 8565 1
+ 1 8562
+ 5 8564
= 8568 8
spec 56 8225 984
refl 8567
law 8571
subst 8569 8562 8225 8570 8572
+ 1 8564
= 8565 8574
refl 8563
law 8576
subst 8575 55 1 5375 8577
subst 8566 8567 8430 8573 8578
spec 6272 1 6273
spec 6271 8225 8580
subst 8561 8563 8430 8579 8581
refl 8558
law 8583
subst 8560 8553 8430 8582 8584
+ 1 8555
= 8556 8586
refl 8554
law 8588
subst 8587 55 1 5375 8589
subst 8557 8558 8431 8585 8590
spec 6271 8430 8580
subst 8552 8554 8431 8591 8592
refl 8549
law 8594
subst 8551 8544 8431 8593 8595
+ 1 8546
= 8547 8597
refl 8545
law 8599
subst 8598 6984 51 6999 8600
subst 8548 8549 8432 8596 8601
spec 7006 8431 7007
subst 8543 8545 8432 8602 8603
refl 8494
law 8605
subst 8542 8492 8432 8604 8606
subst 8498 8499 8440 8540 8607
spec 4975 1 4976
spec 4974 8432 8609
subst 8438 8494 8440 8608 8610
subst 8438 8440 8241 8491 8611
* 216 8243
* 4971 8246
= 8614 4972
= 8246 1
* 216 216
* 4971 4971
= 8618 1
+ 216 8430
spec 6858 8430 7452
* 1 216
+ 7004 8622
* 51 4971
* 5 4971
+ 8624 8625
= 8626 1
+ 216 8622
+ 4971 8625
= 8629 6857
= 8625 1
+ 52 8225
+ 4803 339
+ 1 339
= 8633 8634
refl 8632
law 8636
subst 8635 52 1 4865 8637
spec 4872 1 4873
subst 8631 8632 8430 8638 8639
refl 8628
law 8641
subst 8630 8622 8430 8640 8642
+ 1 8625
= 8626 8644
= 8624 1
+ 6984 738
= 8647 1
+ 51 55
+ 51 738
= 8650 216
refl 8649
law 8652
subst 8651 55 1 5375 8653
+ 1 738
= 8647 8655
refl 7005
law 8657
subst 8656 6984 51 6999 8658
subst 8648 8649 216 8654 8659
spec 7006 1 7007
subst 8646 7005 216 8660 8661
refl 8623
law 8663
subst 8645 7004 216 8662 8664
subst 8627 8628 8620 8643 8665
spec 4974 216 8609
subst 8619 8623 8620 8666 8667
subst 8619 8620 8432 8621 8668
* 216 193
* 4971 6
= 8671 4972
refl 8670
law 8673
subst 8672 193 216 7475 8674
* 1 6
= 8246 8676
refl 8243
law 8678
subst 8677 193 216 7475 8679
subst 8616 8670 8617 8675 8680
subst 8616 8617 8432 8669 8681
refl 8613
law 8683
subst 8615 8243 8432 8682 8684
* 1 8246
= 8247 8686
refl 8244
law 8688
subst 8687 193 216 7475 8689
subst 8429 8613 8433 8685 8690
subst 8429 8433 8241 8612 8691
refl 8245
law 8693
subst 8428 8244 8241 8692 8694
subst 8250 8410 8251 8427 8695
subst 8250 8251 8242 8409 8696
subst 8249 8245 8242 8697 8694
+ 51 216
+ 51 8430
* 8699 8700
+ 51 4971
+ 51 8434
* 8702 8703
= 8704 1
+ 1 8439
+ 51 8706
+ 8700 8707
+ 5 8441
+ 51 8709
+ 8703 8710
= 8711 1
+ 8430 8707
+ 51 8713
+ 8434 8710
+ 51 8715
= 8716 216
= 8715 1
+ 8225 8707
+ 1 8719
+ 339 8710
+ 5 8721
= 8722 8
= 8721 1
+ 8225 8706
+ 51 8725
+ 339 8709
+ 51 8727
= 8728 216
= 8727 1
spec 8463 8439 8464
subst 8730 8457 8239 8468 8731
refl 8726
law 8733
subst 8729 8725 8239 8732 8734
spec 8299 8706 8306
subst 8724 8726 8267 8735 8736
refl 8720
law 8738
subst 8723 8719 8267 8737 8739
spec 8470 8707 8471
subst 8718 8720 8268 8740 8741
subst 8718 8268 8241 8269 8742
refl 8714
law 8744
subst 8717 8713 8241 8743 8745
+ 8703 1
+ 51 8469
= 8747 8748
spec 6859 8430 6860
spec 8749 8707 8750
subst 8712 8714 8242 8746 8751
* 51 8700
* 216 8700
+ 8753 8754
* 51 8703
* 4971 8703
+ 8756 8757
= 8758 1
+ 8700 8754
+ 8703 8757
= 8761 8747
= 8757 1
+ 1 8235
+ 8700 8764
+ 5 8252
+ 8703 8766
= 8767 1
+ 8430 8764
+ 51 8769
+ 8434 8766
+ 51 8771
= 8772 216
= 8771 1
+ 8225 8764
+ 1 8775
+ 339 8766
+ 5 8777
= 8778 8
spec 8463 8235 8464
refl 8776
law 8781
subst 8779 8775 8439 8780 8782
spec 8470 8764 8471
subst 8774 8776 8706 8783 8784
refl 8770
law 8786
subst 8773 8769 8706 8785 8787
spec 8749 8764 8750
subst 8768 8770 8707 8788 8789
* 1 8700
+ 8753 8791
* 5 8703
+ 8756 8793
= 8794 1
+ 8700 8791
+ 8703 8793
= 8797 8747
= 8793 1
+ 52 8512
+ 4803 8514
= 8801 1
+ 1 8512
+ 5 8514
= 8804 8
refl 8803
law 8806
subst 8805 8512 8235 8521 8807
+ 1 8514
= 8801 8809
refl 8800
law 8811
subst 8810 52 1 4865 8812
subst 8802 8803 8764 8808 8813
spec 4872 8430 4873
subst 8799 8800 8764 8814 8815
refl 8796
law 8817
subst 8798 8791 8764 8816 8818
+ 1 8793
= 8794 8820
= 8756 1
+ 6984 8553
+ 6984 8555
= 8824 1
+ 51 8553
+ 51 8555
= 8827 216
refl 8826
law 8829
subst 8828 8553 8430 8582 8830
= 8824 8586
refl 8823
law 8833
subst 8832 6984 51 6999 8834
subst 8825 8826 8700 8831 8835
spec 7006 8430 7007
subst 8822 8823 8700 8836 8837
refl 8792
law 8839
subst 8821 8753 8700 8838 8840
subst 8795 8796 8765 8819 8841
spec 4974 8700 8609
subst 8763 8792 8765 8842 8843
subst 8763 8765 8707 8790 8844
refl 8760
law 8846
subst 8762 8754 8707 8845 8847
+ 1 8757
= 8758 8849
refl 8755
law 8851
subst 8850 8753 8700 8838 8852
subst 8759 8760 8708 8848 8853
* 8702 1
+ 55 4972
= 8855 8856
spec 4975 216 4976
spec 8857 8700 8858
subst 8705 8755 8708 8854 8859
subst 8705 8708 8242 8752 8860
* 193 1
s 8862
* 8699 8863
* 8702 8232
= 8865 8855
= 8232 1
+ 8430 51
+ 8434 51
= 8869 1
+ 51 8225
+ 1 8871
spec 6304 8225 6306
+ 8225 51
+ 1 8874
+ 339 51
+ 5 8876
= 8877 8
= 8297 8634
spec 15 8225 984
spec 8879 51 8880
refl 8875
law 8882
subst 8878 8874 8871 8881 8883
spec 8470 51 8471
subst 8870 8875 8872 8884 8885
subst 8870 8872 8700 8873 8886
s 8430
= 1 8869
+ 8430 0
s 8890
+ 8434 0
s 8892
= 8893 193
add0 8430
law 8895
refl 8891
law 8897
subst 8894 8890 8430 8896 8898
addS 8430 0
law 8900
subst 8870 8891 8888 8899 8901
refl 8868
law 8903
subst 8889 8868 8888 8902 8904
= 8232 193
= 8231 1
* 216 1
* 4971 5
= 8909 1
+ 55 8225
+ 738 339
= 8912 8634
refl 8911
law 8914
subst 8913 55 1 5375 8915
spec 4974 1 8609
subst 8910 8911 8430 8916 8917
= 8231 64
refl 8862
law 8920
subst 8919 193 216 7475 8921
subst 8907 8908 8430 8918 8922
refl 8863
law 8924
subst 8906 8862 8430 8923 8925
subst 8867 8888 8868 8905 8926
subst 8867 8868 8700 8887 8927
refl 8864
law 8929
subst 8866 8863 8700 8928 8930
* 1 8232
= 8233 8932
s 193
= 8230 1
+ 216 51
+ 4971 51
= 8937 1
+ 51 7456
+ 51 7424
= 8940 216
refl 8939
law 8942
subst 8941 7456 216 7458 8943
spec 6858 51 7452
subst 8938 8939 8699 8944 8945
s 216
= 1 8937
+ 216 0
s 8949
+ 4971 0
s 8951
= 8952 193
add0 216
law 8954
refl 8950
law 8956
subst 8953 8949 216 8955 8957
addS 216 0
law 8959
subst 8938 8950 8947 8958 8960
refl 8936
law 8962
subst 8948 8936 8947 8961 8963
= 8230 193
refl 8934
law 8966
subst 8965 193 216 7475 8967
subst 8935 8947 8936 8964 8968
subst 8935 8936 8699 8946 8969
* 8934 8863
refl 8971
law 8972
subst 8933 8934 8699 8970 8973
subst 8234 8864 8701 8931 8974
subst 8234 8701 8242 8861 8975
subst 8234 8242 8245 8698 8976
subst 8228 193 5 8229 8977
mp 8221 8222 8978
intro 8979
mp 8218 984 8980
intro 8981
gen 8982
mp 196 8211 8983
intro 8984
dne 8985
intro 8986
gen 8987
mp 347 8209 8988
intro 8989
spec 198 1 984
imp 229 1850
spec 189 0 984
spec 8992 1 8993
mp 229 8994 984
subst 3546 1 0 984 3668
mp 1849 8995 8996
intro 8997
mp 192 8991 8998
intro 8999
gen 9000
mp 338 8990 9001
intro 9002
imp 316 89
all 9004
= 3331 17
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
imp 616 9010
imp 9011 89
imp 9012 89
all 9013
imp 9014 89
* 193 5
spec 300 9016 984
spec 9015 17 9017
imp 624 89
all 9019
imp 9020 89
spec 9019 1 984
imp 3338 624
* 381 1
+ 9024 5
= 9025 512
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
imp 2173 9030
imp 9031 89
imp 9032 2593
all 9033
= 309 519
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
imp 307 9039
imp 9040 89
= 519 318
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
imp 307 9046
imp 9047 89
imp 9041 9048
all 9049
all 9050
spec 329 112 984
spec 9051 17 9052
spec 9034 5 9053
spec 9023 1 9054
mp 316 9055 984
mp 325 9022 9056
intro 9057
mp 9021 984 9058
intro 9059
gen 9060
mp 9005 9018 9061
intro 9062
dne 9063
gen 9064
gen 9065
gen 9066
mp 336 9003 9067
intro 9068
mp 315 984 3477
intro 9070
dne 9071
mp 307 984 9072
mp 313 984 984
intro 9074
intro 9075
mp 315 984 9076
intro 9077
dne 9078
spec 464 1 984
= 364 1
= 1 3490
subst 9082 309 127 984 3501
subst 9081 309 318 3502 9083
mp 319 9080 9084
intro 9085
mp 466 984 9086
intro 9087
gen 9088
mp 312 9079 9089
intro 9090
dne 9091
mp 322 9073 9092
intro 9093
intro 9094
gen 9095
gen 9096
gen 9097
gen 9098
mp 330 9069 9099
intro 9100
= 289 168
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
imp 287 9106
imp 9107 89
imp 9108 89
all 9109
imp 9110 89
imp 299 9111
all 9112
= 7 168
imp 9114 89
all 9115
imp 9116 89
+ 8212 5
= 9118 0
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
imp 9117 9123
imp 9124 89
imp 9125 89
all 9126
imp 9127 89
ind 299
+ 58 0
= 9130 0
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
imp 220 9135
imp 9136 89
spec 9126 0 984
mp 220 984 7389
* 193 0
+ 9140 0
= 9141 0
spec 9132 0 984
* 6 0
+ 9144 0
= 9145 1
mul0 193
law 9147
add0 9140
law 9149
subst 9146 9140 0 9148 9150
mp 9142 9143 9151
intro 9152
mp 9134 9139 9153
intro 9154
mp 9137 9138 9155
intro 9156
mp 9128 9129 9157
+ 571 5
= 9159 283
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
imp 6473 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
mp 293 984 984
intro 9170
intro 9171
mp 295 984 9172
intro 9173
dne 9174
+ 3542 5
= 9176 561
imp 9177 89
all 9178
imp 9179 89
imp 9180 89
imp 6564 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
= 6 283
imp 9187 89
+ 761 1
= 9189 561
imp 9190 89
all 9191
imp 9192 89
+ 571 168
= 9194 283
imp 9195 89
all 9196
imp 9197 89
imp 9198 89
imp 9193 9199
imp 9200 89
spec 9184 6 984
imp 7423 89
s 283
+ 9204 1
= 9205 5
imp 9206 89
all 9207
imp 9208 89
imp 9203 9209
imp 2618 9210
spec 210 6 984
spec 9211 283 9212
mp 2561 9213 984
mp 9188 9214 984
mp 9193 984 9215
+ 288 6
= 9217 168
spec 9196 1 984
+ 568 168
= 9220 1
s 289
s 3524
= 9223 193
refl 9222
law 9225
subst 9224 289 17 984 9226
addS 288 5
law 9228
subst 9221 9222 168 9227 9229
mp 9218 9219 9230
intro 9231
mp 9198 9216 9232
intro 9233
mp 9201 9202 9234
intro 9235
mp 9186 984 9236
intro 9237
+ 571 0
= 9239 283
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
imp 4308 9244
imp 9245 89
spec 9184 0 984
spec 220 112 984
mp 4308 984 9248
* 283 193
+ 9250 0
= 9251 168
spec 9241 193 984
+ 3974 0
= 9254 1
+ 288 283
= 3814 1
+ 64 1
+ 64 168
= 9258 9259
= 1 561
= 1 168
refl 6
law 9263
subst 9262 6 283 984 9264
refl 283
law 9266
subst 9261 283 6 9265 9267
+ 58 6
refl 9269
law 9270
subst 9260 6 283 9268 9271
subst 9257 9217 168 9230 9272
mulS 283 1
law 9274
add0 9250
law 9276
subst 9255 9250 9256 9275 9277
subst 9255 9256 168 9273 9278
mp 9252 9253 9279
intro 9280
mp 9243 9249 9281
intro 9282
mp 9246 9247 9283
intro 9284
mp 9186 984 9285
intro 9286
mp 9188 9238 9287
intro 9288
dne 9289
mp 9186 984 9290
intro 9291
gen 9292
mp 292 9175 9293
intro 9294
dne 9295
intro 9296
mp 295 984 3703
intro 9298
dne 9299
mp 287 9297 9300
mp 9169 984 9301
intro 9302
gen 9303
mp 298 984 9304
intro 9305
dne 9306
intro 9307
gen 9308
mp 9113 9158 9309
gen 9310
mp 301 9101 9311
intro 9312
= 8 283
imp 9314 89
all 9315
imp 9316 89
imp 9317 268
imp 229 9318
all 9319
imp 9320 272
imp 9321 89
imp 9322 89
imp 229 9323
imp 9324 89
imp 9325 89
all 9326
imp 9327 89
imp 280 9328
all 9329
= 8 0
imp 9331 89
all 9332
imp 9333 89
imp 9334 268
imp 229 9335
all 9336
imp 9337 200
imp 9338 89
imp 9339 89
imp 229 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
ind 280
= 59 168
imp 9347 89
all 9348
imp 9349 89
imp 9334 9350
imp 229 9351
all 9352
imp 102 89
imp 9353 9354
imp 9355 89
imp 9356 89
imp 220 9357
imp 9358 89
spec 9343 193 984
= 216 0
imp 9361 89
all 9362
imp 9363 89
spec 181 0 984
imp 108 229
imp 225 9366
all 9367
spec 125 51 984
spec 9368 1 9369
spec 9367 0 9370
mp 229 9371 984
mp 9334 9372 984
mp 9364 9365 9373
intro 9374
dne 9375
intro 9376
intro 9377
gen 9378
mp 9353 984 9379
mp 102 9380 3313
intro 9381
mp 9356 9139 9382
intro 9383
mp 9359 9360 9384
intro 9385
mp 9345 9346 9386
= 8 561
imp 9388 89
all 9389
imp 9390 89
imp 9391 268
imp 229 9392
all 9393
imp 635 89
imp 9394 9395
imp 9396 89
imp 9397 89
imp 229 9398
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
* 5 168
= 216 9404
imp 9405 89
all 9406
imp 9407 89
* 17 283
= 59 9409
imp 9410 89
all 9411
imp 9412 89
imp 9317 9413
imp 229 9414
all 9415
= 113 9404
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
imp 9416 9421
imp 9422 89
imp 9423 89
imp 9408 9424
imp 9425 89
spec 9401 8676 984
= 216 168
imp 9428 89
all 9429
imp 9430 89
spec 236 1 984
spec 235 6 9432
mp 229 9433 984
spec 220 5 984
mp 9431 9434 9435
mp 9408 984 9436
imp 9262 89
= 70 112
imp 9439 89
all 9440
imp 9441 89
= 70 148
imp 9443 89
all 9444
imp 9445 89
imp 9442 9446
spec 249 1 984
spec 248 5 9448
spec 9447 168 9449
imp 363 416
imp 229 9451
spec 9452 1 984
mp 229 9453 984
spec 251 17 6687
spec 209 168 4080
mp 9317 9456 984
mp 9438 9457 984
mp 287 9455 9458
mp 264 9454 9459
mp 268 9450 9460
mp 9413 984 9461
intro 9462
= 64 9404
spec 9411 5 984
= 6812 9409
subst 3546 1 168 984 3668
* 1 283
= 288 9468
spec 66 168 984
spec 9469 5 9470
subst 9466 168 1 9467 9471
mp 9464 9465 9472
intro 9473
mp 9413 984 9474
intro 9475
mp 9438 9463 9476
intro 9477
dne 9478
intro 9479
intro 9480
gen 9481
mp 9416 984 9482
= 8 9404
imp 9484 89
all 9485
imp 9486 89
spec 2320 1 2321
spec 4247 8676 9488
mp 121 9489 984
spec 259 1 984
spec 258 6 9491
mp 9431 9492 9435
mp 9487 9490 9493
mp 9420 9483 9494
intro 9495
mp 9423 9437 9496
intro 9497
mp 9426 9427 9498
intro 9499
intro 9500
mp 121 984 984
intro 9502
intro 9503
mp 273 984 9504
intro 9505
dne 9506
mp 121 9501 9507
intro 9508
mp 271 984 984
intro 9510
intro 9511
mp 273 984 9512
intro 9513
dne 9514
mp 271 9509 9515
intro 9516
mp 274 984 984
intro 9518
intro 9519
mp 276 984 9520
intro 9521
dne 9522
mp 274 9517 9523
intro 9524
mp 276 984 2518
intro 9526
dne 9527
mp 229 9525 9528
intro 9529
mp 277 9530 984
mp 9403 984 9531
intro 9532
gen 9533
mp 279 984 9534
intro 9535
dne 9536
intro 9537
gen 9538
mp 9330 9387 9539
gen 9540
mp 282 9313 9541
intro 9542
+ 4806 1
= 9544 69
imp 9545 89
all 9546
imp 9547 89
= 25 4806
imp 9549 89
all 9550
imp 9551 89
= 113 5656
imp 9553 89
all 9554
imp 9555 89
+ 5656 1
= 9557 5
imp 9558 89
all 9559
imp 9560 89
imp 9561 121
imp 9556 9562
spec 4248 4803 4249
spec 9563 59 9564
= 5 4803
spec 4087 4803 4088
= 1 4806
refl 4803
law 9569
subst 9568 4803 5 4829 9570
mp 9566 9567 9571
mp 9552 9565 9572
= 9557 148
imp 9574 89
all 9575
imp 9576 89
imp 229 9577
imp 6499 9578
= 147 5667
imp 9580 89
all 9581
imp 9582 89
imp 108 9583
imp 4300 9584
all 9585
= 1577 112
imp 9587 89
all 9588
imp 9589 89
* 364 17
+ 9591 1
= 9592 148
imp 9593 89
all 9594
imp 9595 89
imp 108 9596
imp 9590 9597
all 9598
all 9599
spec 157 5 984
spec 9600 5 9601
spec 9586 51 9602
spec 9579 1 9603
mp 2553 9604 2555
mp 229 9605 984
mp 9548 9573 9606
intro 9607
gen 9608
gen 9609
mp 260 9543 9610
intro 9611
+ 7426 1
= 9613 7424
imp 9614 89
all 9615
imp 9616 89
= 5534 18
imp 9618 89
all 9619
imp 9620 89
imp 9621 4245
all 9622
spec 166 5 984
spec 9623 1 9624
spec 164 51 9625
= 169 7424
imp 9627 89
all 9628
imp 9629 89
= 9613 168
imp 9631 89
all 9632
imp 9633 89
+ 5819 1
= 9635 283
imp 9636 89
all 9637
imp 9638 89
= 9635 5
imp 9640 89
all 9641
imp 9642 89
imp 2618 9643
imp 9639 9644
+ 4984 1
= 9646 17
imp 9647 89
all 9648
imp 9649 89
= 9646 5
imp 9651 89
all 9652
imp 9653 89
imp 108 9654
imp 9650 9655
all 9656
spec 125 7424 984
spec 9657 6 9658
spec 9645 7456 9659
= 7424 6
imp 7428 9643
spec 110 7424 984
spec 9662 6 9663
subst 9262 6 4971 7445 9264
subst 7428 4971 6 9665 7425
mp 9661 9664 9666
mp 9634 9660 9667
= 7 7424
imp 9669 89
all 9670
imp 9671 89
= 665 168
imp 9673 89
all 9674
imp 9675 89
imp 186 2618
imp 9676 9677
spec 2631 193 2632
spec 9678 7456 9679
mp 173 9680 984
= 193 7456
imp 7455 186
spec 110 193 984
spec 9683 7456 9684
subst 7459 7456 216 7458 7473
subst 7455 216 7456 9686 7475
mp 9682 9685 9687
mp 9672 9681 9688
mp 9630 9668 9689
mp 9617 9626 9690
intro 9691
gen 9692
gen 9693
mp 253 9612 9694
intro 9695
= 5316 348
imp 9697 89
all 9698
imp 9699 89
* 112 64
= 9701 69
spec 9698 64 984
* 127 1535
= 9704 1
* 238 5
* 5667 17
= 9707 6812
refl 9706
law 9709
subst 9708 238 17 984 9710
= 1 9707
spec 6176 1 6177
spec 5702 5 9713
subst 9712 9706 9701 9714 9710
subst 9705 9706 69 9711 9715
mp 9702 9703 9716
intro 9717
mp 9700 984 9718
intro 9719
gen 9720
mp 241 984 9721
intro 9722
dne 9723
intro 9724
gen 9725
gen 9726
gen 9727
mp 250 9696 9728
intro 9729
+ 6984 1
= 9731 69
imp 9732 89
all 9733
imp 9734 89
= 216 6984
imp 9736 89
all 9737
imp 9738 89
= 9731 5
imp 9740 89
all 9741
imp 9742 89
imp 9743 229
imp 9739 9744
spec 9368 6984 9369
spec 9745 59 9746
= 51 6984
= 51 1
imp 9749 229
spec 110 51 984
spec 9750 6984 9751
= 1 6984
refl 6984
law 9754
subst 9753 6984 51 6999 9755
mp 9748 9752 9756
mp 9739 9747 9757
= 9731 148
imp 9759 89
all 9760
imp 9761 89
imp 229 9762
imp 493 9763
= 4320 5667
imp 9765 89
all 9766
imp 9767 89
imp 108 9768
imp 359 9769
all 9770
spec 4335 5 4336
spec 9771 51 9772
spec 9764 1 9773
mp 225 9774 984
mp 229 9775 984
mp 9735 9758 9776
intro 9777
intro 9778
gen 9779
gen 9780
mp 237 9730 9781
intro 9782
imp 97 220
spec 175 0 984
spec 9784 1 9785
mp 97 9786 6455
gen 9787
mp 221 9783 9788
intro 9789
spec 2631 1 2632
spec 6449 5 9791
spec 3039 1 3040
mp 108 9793 984
mp 187 9794 984
mp 186 9792 9795
mp 204 9796 984
mp 2609 2610 9797
intro 9798
dne 9799
intro 9800
intro 9801
gen 9802
gen 9803
mp 215 9790 9804
intro 9805
mp 192 8991 984
= 562 112
imp 9808 89
all 9809
imp 9810 89
spec 9809 1 984
+ 561 5
= 9813 1
= 1 133
refl 135
law 9816
subst 9815 135 17 984 9817
subst 4621 17 135 9818 4628
= 9813 128
+ 51 2327
+ 112 193
+ 127 6
= 1 9823
= 9823 1
+ 112 216
+ 127 4971
= 9827 1
+ 51 113
+ 51 2117
= 9830 216
spec 5209 1 5210
refl 9829
law 9833
subst 9831 113 2327 9832 9834
+ 127 216
+ 51 128
= 9836 9837
spec 5221 51 5222
spec 9838 1 9839
subst 9828 9829 9821 9835 9840
= 9823 128
refl 9822
law 9843
subst 9842 193 216 7475 9844
subst 9825 9826 9821 9841 9845
subst 9824 9822 9821 9846 9844
+ 5611 1
+ 4952 5
= 9849 1
+ 4952 1
= 9851 9837
spec 6859 112 6860
spec 9852 1 9853
subst 9850 9829 9821 9835 9854
= 9813 13
refl 665
law 9857
subst 9856 283 5611 5837 9858
subst 9814 9848 9821 9855 9859
subst 9814 9821 9822 9847 9860
subst 9820 193 5 8229 9861
subst 9814 135 17 9819 9862
mp 6444 9812 9863
intro 9864
mp 9811 984 9865
intro 9866
gen 9867
mp 196 9807 9868
intro 9869
dne 9870
mp 6447 984 9871
intro 9872
= 112 1
= 112 113
= 1 5823
refl 7431
law 9877
subst 9876 7431 17 7846 9878
subst 9875 0 1 8996 9879
subst 9874 25 5 984 9880
mp 37 984 9881
intro 9882
dne 9883
mp 6447 984 9884
intro 9885
mp 192 9873 9886
intro 9887
dne 9888
mp 6447 984 9889
intro 9890
gen 9891
mp 107 984 9892
intro 9893
dne 9894
intro 9895
intro 9896
gen 9897
gen 9898
mp 211 9806 9899
intro 9900
imp 186 89
= 8 168
imp 9903 89
all 9904
imp 9905 89
imp 9902 9906
all 9907
imp 206 9908
all 9909
imp 97 89
imp 9911 9334
all 9912
ind 206
mp 97 984 6455
intro 9915
dne 9916
intro 9917
gen 9918
mp 9913 9914 9919
= 25 283
imp 9921 89
all 9922
imp 9923 89
spec 175 1 984
spec 174 17 9925
imp 9395 363
spec 9927 1 984
= 562 6
imp 9929 89
all 9930
imp 9931 89
imp 635 9932
spec 175 17 984
spec 9933 1 9934
mp 121 9935 984
subst 2628 193 5 8229 9936
mp 6447 984 9937
intro 9938
mp 272 9928 9939
mp 264 9926 9940
subst 9391 193 5 8229 9941
mp 9924 984 9942
intro 9943
gen 9944
mp 196 9807 9945
intro 9946
dne 9947
mp 9906 984 9948
intro 9949
spec 97 6 984
subst 9317 0 1 8996 9951
mp 9906 984 9952
intro 9953
mp 192 9950 9954
intro 9955
dne 9956
intro 9957
gen 9958
intro 9959
gen 9960
mp 9910 9920 9961
mp 207 9901 9962
intro 9963
= 193 0
imp 9965 89
= 6 193
imp 9967 89
all 9968
imp 9969 89
imp 9966 9970
imp 198 9971
all 9972
= 0 0
imp 9974 89
= 0 193
imp 9976 89
all 9977
imp 9978 89
imp 9975 9979
ind 198
mp 9974 984 1858
intro 9982
dne 9983
intro 9984
mp 9980 9981 9985
= 193 193
spec 9968 1 984
refl 193
law 9989
mp 9987 9988 9990
intro 9991
intro 9992
intro 9993
gen 9994
mp 9973 9986 9995
mp 199 9964 9996
intro 9997
mp 186 9792 984
spec 110 1 984
spec 109 5 10000
subst 3070 5 1 984 3072
mp 3546 10001 10002
mp 204 9999 10003
mp 2609 2610 10004
intro 10005
intro 10006
gen 10007
gen 10008
mp 190 9998 10009
intro 10010
nz 1
law 10012
+ 5 193
= 10014 7429
+ 1 6
= 10016 7461
= 6 0
imp 10017 10018
+ 1 168
= 10020 13
= 168 5
imp 10021 10022
all 10023
spec 46 193 984
spec 10024 0 10025
spec 10019 5 10026
+ 17 6
= 10028 1
= 1 7431
refl 7429
law 10031
subst 10030 7429 5 7435 10032
subst 7407 5 7429 10033 984
+ 17 4971
= 10035 1
+ 17 216
= 10037 7417
spec 5062 51 5063
spec 10038 1 10039
subst 10036 6303 7404 7415 10040
= 10028 25
refl 10014
law 10043
subst 10042 193 216 7475 10044
subst 10029 6302 7404 10041 10045
subst 10029 7404 7 7450 10046
subst 10029 7 7429 10034 10047
mp 10015 10027 10048
mp 9965 10013 10049
mp 89 984 10050
intro 10051
gen 10052
mp 179 984 10053
intro 10054
dne 10055
intro 10056
gen 10057
mp 182 10011 10058
intro 10059
spec 9674 1 984
+ 283 5
= 10062 193
= 1 135
refl 25
law 10065
subst 10064 25 5 984 10066
subst 3070 5 25 10067 3072
= 10062 1
+ 51 42
s 25
s 135
= 1 10072
= 10072 1
+ 42 51
+ 5 112
+ 10076 51
= 10077 1
+ 1 7408
spec 6304 17 6306
+ 1 7426
+ 5 5819
= 10082 8
refl 10081
law 10084
subst 10083 7426 7408 7841 10085
+ 10076 1
= 10087 5060
spec 22 17 4752
spec 10088 51 10089
subst 10078 10081 10079 10086 10090
subst 10078 10079 10070 10080 10091
s 42
= 1 10077
+ 42 0
s 10095
+ 10076 0
s 10097
= 10098 193
add0 42
law 10100
refl 10096
law 10102
subst 10099 10095 42 10101 10103
addS 42 0
law 10105
subst 10078 10096 10093 10104 10106
refl 10075
law 10108
subst 10094 10075 10093 10107 10109
= 10072 193
spec 2328 1 2329
refl 10071
law 10113
subst 10111 25 42 10112 10114
subst 10074 10093 10075 10110 10115
subst 10074 10075 10070 10092 10116
subst 10073 10071 10070 10117 10114
+ 5611 5
= 10119 1
+ 51 135
= 10121 216
refl 7417
law 10123
subst 10122 25 42 10112 10124
= 9848 9829
spec 6859 17 6860
spec 10126 1 10127
subst 10120 7417 10070 10125 10128
= 10062 13
refl 169
law 10131
subst 10130 168 7408 7856 10132
subst 10069 7416 10070 10129 10133
subst 10069 10070 10071 10118 10134
subst 10063 25 5 10068 10135
mp 170 10061 10136
intro 10137
mp 9676 984 10138
intro 10139
gen 10140
mp 107 984 10141
intro 10142
dne 10143
intro 10144
gen 10145
gen 10146
mp 176 10060 10147
intro 10148
spec 130 1 984
+ 113 5
= 10151 18
= 5534 113
= 2117 112
imp 10153 10154
= 1940 8
= 1939 5
imp 10156 10157
all 10158
spec 40 113 984
spec 10159 17 10160
spec 10155 5 10161
+ 2117 17
= 10163 1
+ 1 10076
+ 133 5
= 1 10166
= 10166 1
+ 17 127
+ 10169 5
= 10170 1
+ 5 2327
spec 32 112 5078
+ 17 2117
= 10174 25
refl 5060
law 10176
subst 10175 113 2327 9832 10177
+ 10169 1
+ 17 128
= 10179 10180
spec 4709 112 4710
spec 10181 1 10182
subst 10171 5060 10172 10178 10183
subst 10171 10172 10165 10173 10184
= 10166 13
spec 5209 5 5210
refl 159
law 10188
subst 10186 135 10076 10187 10189
subst 10168 10087 10165 10185 10190
subst 10167 159 10165 10191 10189
+ 2327 5
+ 5 127
+ 10194 17
= 10195 1
+ 1 135
+ 5 133
= 10198 8
refl 10197
law 10200
subst 10199 135 10076 10187 10201
+ 10194 1
= 10203 5230
spec 22 112 4752
spec 10204 5 10205
subst 10196 10197 10165 10202 10206
= 10163 42
refl 10151
law 10209
subst 10208 113 2327 9832 10210
subst 10164 10193 10165 10207 10211
subst 10164 10165 159 10192 10212
subst 10164 159 18 984 10213
mp 10152 10162 10214
mp 114 10150 10215
intro 10216
mp 132 984 10217
intro 10218
gen 10219
mp 162 984 10220
intro 10221
dne 10222
intro 10223
gen 10224
gen 10225
gen 10226
mp 167 10149 10227
intro 10228
* 364 112
+ 10230 1
= 10231 146
imp 10232 89
all 10233
imp 10234 89
* 512 127
+ 10236 1
= 10237 10230
imp 10238 89
all 10239
imp 10240 89
+ 5445 5316
+ 10230 10242
= 10243 146
spec 10239 10242 984
+ 5468 64
+ 10236 10246
= 10247 5960
= 1 4591
refl 475
law 10250
subst 10249 475 127 984 10251
subst 3492 127 475 10252 3494
* 4591 5
+ 5468 10254
+ 10236 10255
* 4591 1
= 10256 10257
= 1 2117
refl 113
law 10260
subst 10259 113 17 984 10261
subst 4621 17 113 10262 4628
= 10256 1
+ 5445 5582
+ 4633 10265
+ 64 10266
* 475 113
* 4591 2117
= 1 10269
= 10269 1
+ 5 364
* 10272 2327
+ 17 512
* 10274 10194
= 10275 1
+ 64 5445
+ 4633 5582
+ 10277 10278
+ 1535 5468
* 127 512
+ 4652 10281
+ 10280 10282
= 10283 1
+ 5445 10278
+ 64 10285
+ 5468 10282
+ 1535 10287
= 10288 5485
+ 5468 4679
+ 4652 6844
= 10290 10291
spec 7900 4633 7901
spec 10292 5582 10293
refl 10286
law 10295
subst 10289 10285 10266 10294 10296
+ 10280 1
+ 1535 6844
= 10298 10299
spec 5602 5445 5603
spec 10300 10278 10301
subst 10284 10286 10267 10297 10302
* 5 2327
* 364 2327
+ 10304 10305
* 17 10194
* 512 10194
+ 10307 10308
= 10309 1
+ 10277 10305
+ 10280 10308
= 10312 10298
= 10308 1
+ 4968 10230
+ 5289 10236
= 10316 1
+ 4633 10230
+ 4652 10236
= 10319 4679
spec 5296 112 5297
refl 10318
law 10322
subst 10320 10230 5582 10321 10323
+ 1 10236
= 10316 10325
refl 10315
law 10327
subst 10326 4968 4633 5298 10328
subst 10317 10318 10278 10324 10329
* 512 8
+ 5289 5295
= 10331 10332
* 519 8
* 519 5
+ 10335 8044
= 10334 10336
all 10337
spec 74 364 984
spec 10338 1 10339
spec 10333 112 10340
subst 10314 10315 10278 10330 10341
refl 10311
law 10343
subst 10313 10305 10278 10342 10344
+ 1 10308
= 10309 10346
= 10307 1
+ 59 5445
+ 69 5468
= 10350 7720
refl 10349
law 10352
subst 10351 59 64 6904 10353
spec 4820 1 4821
spec 72 112 10355
subst 10348 10349 10277 10354 10356
refl 10306
law 10358
subst 10347 10304 10277 10357 10359
subst 10310 10311 10279 10345 10360
* 10274 1
+ 70 5295
= 10362 10363
* 135 1
+ 238 59
= 10365 10366
all 10367
spec 80 5 984
spec 10368 364 10369
spec 10364 2327 10370
subst 10276 10306 10279 10361 10371
subst 10276 10279 10267 10303 10372
* 10272 113
* 10274 2117
= 10375 10362
refl 10374
law 10377
subst 10376 113 2327 9832 10378
* 1 2117
= 10269 10380
spec 4914 5 4915
refl 10268
law 10383
subst 10381 475 10272 10382 10384
subst 10271 10374 10273 10379 10385
subst 10271 10273 10267 10373 10386
subst 10270 10268 10267 10387 10384
+ 4633 5445
+ 64 10389
+ 5582 10390
+ 4652 5468
+ 1535 10392
+ 10281 10393
= 10394 1
+ 5582 10389
+ 64 10396
+ 10281 10392
+ 1535 10398
= 10399 5485
= 10398 1
+ 5582 5445
+ 4633 10402
+ 10281 5468
+ 4652 10404
= 10405 4679
+ 10281 1
+ 1 10281
= 10407 10408
spec 15 5582 984
spec 10409 5445 10410
refl 10403
law 10412
subst 10406 10402 10265 10411 10413
+ 10281 4679
+ 4652 10407
= 10415 10416
* 364 519
+ 10418 8
+ 10418 1
+ 5 10420
= 10419 10421
all 10422
spec 34 5582 984
spec 10423 4633 10424
spec 10417 5445 10425
subst 10401 10403 10266 10414 10426
refl 10397
law 10428
subst 10400 10396 10266 10427 10429
+ 10281 5485
+ 1535 10407
= 10431 10432
spec 10423 64 10424
spec 10433 10389 10434
subst 10395 10397 10267 10430 10435
* 475 1
+ 5445 10437
+ 5582 10438
+ 10281 10255
= 10440 10407
= 10255 1
+ 64 4633
+ 5445 10443
+ 1535 4652
+ 5468 10445
= 10446 1
+ 5445 4633
+ 64 10448
+ 5468 4652
+ 1535 10450
= 10451 5485
spec 7721 4633 7722
refl 10449
law 10454
subst 10452 10448 10389 10453 10455
+ 5468 5485
= 10457 10299
spec 7900 64 7901
spec 10458 4633 10459
subst 10447 10449 10390 10456 10460
= 10255 6844
= 10254 1
* 10272 1
* 10274 5
= 10465 1
+ 59 4968
+ 69 5289
= 10468 1
+ 64 4968
+ 1535 5289
= 10471 5485
refl 10470
law 10473
subst 10472 4968 4633 5298 10474
= 10468 5302
refl 10467
law 10477
subst 10476 59 64 6904 10478
subst 10469 10470 10443 10475 10479
spec 10364 1 10370
subst 10466 10467 10443 10480 10481
= 10254 64
refl 10437
law 10484
subst 10483 475 10272 10382 10485
subst 10463 10464 10443 10482 10486
refl 10438
law 10488
subst 10462 10437 10443 10487 10489
subst 10442 10444 10390 10461 10490
refl 10439
law 10492
subst 10441 10438 10390 10491 10493
+ 1 10255
= 10256 10495
+ 10230 10438
refl 10497
law 10498
subst 10496 10230 5582 10321 10499
subst 10264 10439 10391 10494 10500
subst 10264 10391 10267 10436 10501
subst 10264 10267 10268 10388 10502
subst 10258 113 17 10263 10503
subst 10248 475 127 10253 10504
mp 10244 10245 10505
intro 10506
mp 10241 984 10507
intro 10508
gen 10509
mp 116 984 10510
intro 10511
dne 10512
mp 10235 984 10513
intro 10514
gen 10515
mp 131 984 10516
intro 10517
dne 10518
intro 10519
intro 10520
gen 10521
gen 10522
gen 10523
gen 10524
mp 158 10229 10525
intro 10526
+ 364 112
+ 10528 1
= 10529 133
imp 10530 89
all 10531
imp 10532 89
+ 512 127
+ 10534 1
= 10535 10528
imp 10536 89
all 10537
imp 10538 89
+ 10528 8
= 10540 133
spec 10537 8 984
+ 10534 18
= 10543 2327
+ 4591 1
= 10543 10545
= 10543 1
+ 112 364
+ 5 10548
+ 1 10549
+ 475 113
+ 4591 2117
= 1 10552
= 10552 1
+ 10272 2327
+ 10274 10194
= 10556 1
+ 1 10548
+ 5 10558
spec 32 10548 5078
+ 364 2327
+ 5 10561
+ 512 10194
+ 17 10563
= 10564 25
= 10563 1
+ 1 10528
+ 5 10534
= 10568 8
spec 4914 112 4915
refl 10567
law 10571
subst 10569 10528 10548 10570 10572
+ 512 8
+ 5 1028
= 10574 10575
+ 519 8
+ 5 1204
= 10577 10578
all 10579
spec 34 364 984
spec 10580 1 10581
spec 10576 112 10582
subst 10566 10567 10558 10573 10583
refl 10562
law 10585
subst 10565 10561 10558 10584 10586
+ 10274 1
+ 17 1028
= 10588 10589
spec 4709 364 4710
spec 10590 2327 10591
subst 10557 10562 10559 10587 10592
subst 10557 10559 10550 10560 10593
+ 10272 113
+ 10274 2117
= 10596 10588
refl 10595
law 10598
subst 10597 113 2327 9832 10599
+ 1 2117
= 10552 10601
refl 10551
law 10603
subst 10602 475 10272 10382 10604
subst 10554 10595 10555 10600 10605
subst 10554 10555 10550 10594 10606
subst 10553 10551 10550 10607 10604
+ 10548 13
+ 127 512
+ 10610 4761
= 10611 1
+ 1 10272
+ 112 10613
+ 5 10274
+ 127 10615
= 10616 1
+ 112 10272
+ 1 10618
+ 127 10274
+ 5 10620
= 10621 8
+ 127 25
= 10623 10180
spec 5221 5 5222
spec 10624 364 10625
refl 10619
law 10627
subst 10622 10618 10549 10626 10628
spec 5231 10272 5232
subst 10617 10619 10550 10629 10630
+ 364 13
+ 112 10632
+ 512 4761
+ 127 10634
= 10635 128
= 10634 1
+ 1 475
+ 5 4591
= 10639 8
refl 10638
law 10641
subst 10640 475 10272 10382 10642
spec 10576 5 10582
subst 10637 10638 10613 10643 10644
refl 10633
law 10646
subst 10636 10632 10613 10645 10647
+ 10610 1
+ 127 1028
= 10649 10650
+ 475 1
= 10652 5218
all 10653
spec 23 112 984
spec 10654 364 10655
spec 10651 13 10656
subst 10612 10633 10614 10648 10657
subst 10612 10614 10550 10631 10658
+ 10548 8
+ 10610 18
= 10661 10649
refl 10660
law 10663
subst 10662 8 13 5020 10664
+ 1 18
= 10543 10666
refl 10540
law 10668
subst 10667 10528 10548 10570 10669
subst 10547 10660 10609 10665 10670
subst 10547 10609 10550 10659 10671
subst 10547 10550 10551 10608 10672
subst 10546 113 17 10263 10673
subst 10544 475 127 10253 10674
mp 10541 10542 10675
intro 10676
mp 10539 984 10677
intro 10678
gen 10679
mp 116 984 10680
intro 10681
dne 10682
mp 10533 984 10683
intro 10684
gen 10685
mp 131 984 10686
intro 10687
dne 10688
intro 10689
intro 10690
gen 10691
gen 10692
gen 10693
gen 10694
mp 145 10527 10695
intro 10696
= 5229 17
spec 9588 8 984
+ 364 18
= 10700 1
= 10700 13
= 1 1939
subst 10703 2117 112 984 2124
refl 112
law 10705
subst 6642 112 2117 10704 10706
+ 1 10194
+ 1939 5
= 1 10709
= 10709 1
+ 2324 5
= 10712 1
+ 5 3526
spec 32 127 5078
+ 17 475
= 10716 25
spec 4985 1 4986
refl 5230
law 10719
subst 10717 128 3526 10718 10720
+ 2324 1
+ 17 1577
= 10722 10723
spec 4709 127 4710
spec 10724 1 10725
subst 10713 5230 10714 10721 10726
subst 10713 10714 10708 10715 10727
= 10709 13
spec 4985 5 4986
refl 5534
law 10731
subst 10729 2117 10194 10730 10732
subst 10711 10203 10708 10728 10733
subst 10710 5534 10708 10734 10732
+ 127 13
+ 364 4761
= 10737 1
+ 5 1939
= 10739 8
refl 10601
law 10741
subst 10740 2117 10194 10730 10742
all 10576
spec 34 127 984
spec 10744 1 10745
spec 5220 5 10746
subst 10738 10601 10708 10743 10747
= 10700 1577
refl 5229
law 10750
subst 10749 8 13 5020 10751
subst 10701 10736 10708 10748 10752
subst 10701 10708 5534 10735 10753
subst 10702 2117 112 10707 10754
subst 10701 113 17 10263 10755
mp 10698 10699 10756
intro 10757
mp 9590 984 10758
intro 10759
gen 10760
mp 116 984 10761
intro 10762
dne 10763
mp 4245 984 10764
intro 10765
gen 10766
mp 116 984 10767
intro 10768
dne 10769
intro 10770
intro 10771
gen 10772
gen 10773
gen 10774
mp 126 10697 10775
intro 10776
= 7429 1
spec 106 0 984
= 7431 1
subst 10780 5 1 984 7435
mp 10778 10779 10781
intro 10782
intro 10783
gen 10784
gen 10785
mp 111 10777 10786
intro 10787
= 7456 193
spec 100 51 984
= 1 6
subst 10791 193 216 7475 9990
subst 7460 216 193 10792 7458
mp 10789 10790 10793
intro 10794
gen 10795
mp 103 10788 10796
intro 10797
spec 95 1 984
spec 3 1 984
mp 3 10799 10800
intro 10801
gen 10802
mp 98 10798 10803
intro 10804
= 7461 1
spec 90 0 984
mp 10806 10807 7465
intro 10808
gen 10809
mp 93 10805 10810
intro 10811
* 69 193
* 5 193
* 17 10814
= 10813 10815
imp 84 10816
all 10817
* 59 0
* 1 0
* 5 10820
= 10819 10821
ind 84
* 69 0
= 10824 1
* 5 0
* 17 0
= 10827 70
= 1 10826
mul0 1
law 10830
refl 10820
law 10832
subst 10829 10820 0 10831 10833
refl 10826
law 10835
subst 10828 0 10820 10834 10836
= 1 10827
mul0 5
law 10839
subst 10838 10826 0 10840 10836
subst 1849 10826 10821 10837 10841
mul0 59
law 10843
subst 10825 0 10821 10842 10844
mp 10822 10823 10845
* 348 6
= 10847 1
+ 82 69
* 348 5
+ 10850 348
= 10851 1
+ 83 69
+ 8151 348
= 10854 1
+ 59 5
* 17 10856
+ 69 17
* 112 10858
= 10859 238
* 17 6
= 1 10861
mulS 5 1
law 10863
refl 10814
law 10865
subst 10862 10814 10856 10864 10866
refl 10857
law 10868
subst 10860 10856 10814 10867 10869
= 1 10859
+ 69 1
* 112 10872
+ 8151 238
= 10873 10874
spec 5670 59 5671
spec 10875 5 10876
subst 10871 10857 10853 10877 10869
subst 10855 10857 10815 10870 10878
= 10851 7209
refl 10849
law 10881
subst 10880 82 83 984 10882
subst 10852 10853 10815 10879 10883
mulS 69 1
law 10885
subst 10848 10849 10815 10884 10886
intro 10887
gen 10888
mp 10818 10846 10889
gen 10890
gen 10891
mp 87 10812 10892
intro 10893
+ 112 17
* 10895 5
= 10896 1
* 1 18
* 5 10895
= 10899 1
+ 6812 64
+ 5445 1535
= 10902 1
+ 70 64
+ 148 1535
+ 148 1
= 10905 10906
spec 66 1 984
spec 65 5 10908
refl 10904
law 10910
subst 10907 64 59 10909 10911
+ 1 1535
= 10902 10913
spec 65 17 10908
refl 10901
law 10916
subst 10914 6812 70 10915 10917
subst 10903 10904 77 10912 10918
* 5 113
+ 5445 59
= 10920 10921
spec 73 17 4857
spec 10922 5 10923
subst 10900 10901 77 10919 10924
* 10895 1
* 1 10895
= 10926 10927
spec 66 18 984
spec 10928 1 10929
subst 10897 10898 77 10925 10930
gen 10931
gen 10932
gen 10933
mp 81 10894 10934
intro 10935
* 17 10014
* 17 193
+ 69 10938
= 10937 10939
imp 72 10940
all 10941
* 5 7461
+ 59 10826
= 10943 10944
ind 72
* 17 7429
= 10947 1
= 69 1
+ 59 0
+ 69 0
= 10951 10872
refl 10950
law 10953
subst 10952 0 10826 10841 10954
= 1 10951
add0 59
law 10957
subst 10956 10950 59 10958 10954
subst 10949 10950 10944 10955 10959
= 10947 70
refl 10943
law 10962
subst 10961 7461 1 7465 10963
subst 10948 59 10944 10960 10964
mp 10945 10946 10965
* 112 10028
= 10967 1
* 17 9
s 18
* 112 10970
= 10971 1
+ 68 17
* 112 18
+ 10974 112
= 10975 1
+ 71 17
+ 348 148
+ 10978 112
= 10979 1
+ 70 17
+ 69 10981
+ 148 112
+ 348 10983
+ 348 1
= 10984 10985
* 112 6
= 1 10987
mulS 17 1
law 10989
refl 10938
law 10991
subst 10988 10938 10981 10990 10992
refl 10982
law 10994
subst 10986 10981 10938 10993 10995
+ 10978 1
+ 348 10906
= 10997 10998
+ 5440 5
+ 11000 1
+ 5440 8
= 11001 11002
all 11003
spec 23 69 984
spec 11004 70 11005
spec 10999 17 11006
subst 10980 10982 10939 10996 11007
= 10975 2327
refl 10973
law 11010
subst 11009 68 71 984 11011
subst 10976 10977 10939 11008 11012
mulS 17 8
law 11014
subst 10972 10973 10939 11013 11015
= 10967 238
addS 5 1
law 11018
refl 10937
law 11020
subst 11017 10014 9 11019 11021
subst 10968 10969 10939 11016 11022
intro 11023
gen 11024
mp 10942 10966 11025
gen 11026
gen 11027
mp 75 10936 11028
intro 11029
= 10814 9016
imp 65 11031
all 11032
= 10820 48
ind 65
= 10826 1
* 0 5
= 1 11037
spec 49 1 984
refl 48
law 11040
subst 11038 48 0 11039 11041
subst 11036 0 48 11042 10831
mp 11034 11035 11043
= 10861 1
= 10858 1
+ 64 5
* 6 17
= 1 11048
spec 62 1 984
spec 61 5 11050
refl 9016
law 11052
subst 11049 9016 11047 11051 11053
= 10858 42
refl 10856
law 11056
subst 11055 59 64 984 11057
subst 11046 11047 9016 11054 11058
subst 11045 10856 9016 11059 10864
intro 11060
gen 11061
mp 11033 11044 11062
gen 11063
mp 67 11030 11064
intro 11065
* 6 193
+ 10814 193
= 11067 11068
imp 61 11069
all 11070
+ 10820 0
= 9140 11072
ind 61
= 9144 1
+ 10826 0
= 1 11076
add0 10820
law 11078
refl 11072
law 11080
subst 11077 11072 10820 11079 11081
subst 1849 10820 11072 11082 10834
subst 11075 0 11072 11083 9148
mp 11073 11074 11084
* 168 6
= 11086 1
+ 758 168
= 11088 1
+ 60 6
+ 69 5
+ 11091 168
= 11092 1
+ 60 5
s 11094
+ 11091 17
s 11096
= 11097 1
+ 10856 1
s 11099
+ 10858 5
s 11101
= 11102 1
+ 10856 193
+ 10858 6
= 11105 10016
refl 11104
law 11107
subst 11106 10856 10814 10867 11108
= 1 11105
addS 10856 1
law 11111
subst 11110 11104 11100 11112 11108
subst 11103 11104 11068 11109 11113
= 11097 193
+ 11091 1
+ 10872 5
= 11116 11117
+ 445 1
+ 10985 5
= 11119 11120
all 11121
spec 29 59 984
spec 11122 1 11123
spec 11118 5 11124
refl 11095
law 11126
subst 11115 11094 11099 11125 11127
subst 11098 11100 11068 11114 11128
addS 60 5
law 11130
subst 11093 11095 11068 11129 11131
= 11088 10020
subst 11133 58 60 984 9271
subst 11089 11090 11068 11132 11134
mulS 6 1
law 11136
subst 11087 9269 11068 11135 11137
intro 11138
gen 11139
mp 11071 11085 11140
gen 11141
mp 63 11066 11142
intro 11143
* 51 193
= 11145 193
imp 56 11146
all 11147
* 51 0
= 11149 0
ind 56
mul0 51
law 11152
mp 11150 11151 11153
* 51 6
= 11155 1
+ 55 51
+ 738 51
= 11158 1
+ 55 0
s 11160
+ 738 0
s 11162
= 11163 1
s 55
= 739 193
refl 11165
law 11167
subst 11166 55 1 984 11168
= 11163 193
add0 55
law 11171
refl 11161
law 11173
subst 11170 11160 55 11172 11174
subst 11164 11165 193 11169 11175
addS 55 0
law 11177
subst 11159 11161 193 11176 11178
mulS 51 1
law 11180
subst 11156 11157 193 11179 11181
intro 11182
gen 11183
mp 11148 11154 11184
mp 57 11144 11185
intro 11186
= 4803 1
+ 10820 1
+ 10826 5
= 11190 1
= 11190 13
refl 11189
law 11193
subst 11192 10820 0 10831 11194
subst 11191 2 1 10800 11195
mulS 1 0
law 11197
subst 11188 11189 1 11196 11198
gen 11199
mp 54 11187 11200
intro 11201
* 0 193
= 11203 0
imp 49 11204
all 11205
* 0 0
= 11207 0
ind 49
mul0 0
law 11210
mp 11208 11209 11211
* 0 6
= 11213 1
+ 48 0
+ 11037 0
= 11216 1
add0 48
law 11218
subst 11217 48 0 984 11219
mulS 0 1
law 11221
subst 11214 11215 0 11220 11222
intro 11223
gen 11224
mp 11206 11212 11225
mp 50 11202 11226
intro 11227
= 113 25
imp 11229 3523
= 128 8
= 127 5
imp 11231 11232
all 11233
spec 40 17 984
spec 11234 5 11235
spec 11230 1 11236
= 135 1
= 10076 1
spec 14 5 7457
subst 11239 13 8 11240 984
subst 11238 42 8 11241 10112
mp 36 11237 11242
intro 11243
gen 11244
gen 11245
gen 11246
mp 47 11228 11247
intro 11248
+ 17 193
= 11250 10014
imp 11251 37
imp 38 11252
all 11253
= 7429 7461
imp 11255 104
ind 38
subst 10780 7461 1 7465 984
subst 3036 7429 1 11258 10033
intro 11259
mp 11256 11257 11260
= 10071 9
inj 25 8
law 11263
+ 112 6
= 11265 1
subst 11266 10014 9 11019 984
= 1 11265
addS 17 1
law 11269
refl 11250
law 11271
subst 11268 11250 10071 11270 11272
subst 10074 11250 9 11267 11273
mp 11262 11264 11274
mp 36 984 11275
intro 11276
intro 11277
gen 11278
mp 11254 11261 11279
gen 11280
gen 11281
mp 41 11249 11282
intro 11283
+ 112 18
= 11285 1
+ 10895 5
= 11287 1
+ 4761 1
+ 17 112
+ 11290 1
= 11291 5512
spec 4709 17 4710
spec 11292 1 11293
= 11287 13
spec 2328 5 2329
refl 19
law 11297
subst 11295 18 4761 11296 11298
subst 11288 11289 31 11294 11299
= 1 11287
+ 10895 1
= 11302 5511
spec 5536 5 5537
spec 11303 1 11304
subst 11301 19 20 11305 11298
subst 11286 19 31 11300 11306
gen 11307
gen 11308
gen 11309
mp 35 11284 11310
intro 11311
+ 17 13
+ 135 17
= 1 11314
spec 5536 1 5537
spec 4708 5 11316
refl 26
law 11318
subst 11315 26 11313 11317 11319
= 11285 113
refl 20
law 11322
subst 11321 8 13 5020 11323
subst 11286 11313 26 11320 11324
subst 11288 20 26 11325 11305
gen 11326
gen 11327
gen 11328
mp 30 11312 11329
intro 11330
+ 18 193
+ 17 10014
= 11332 11333
imp 21 11334
all 11335
+ 8 0
+ 5 7461
= 11337 11338
ind 21
+ 18 0
= 11341 1
= 18 25
= 1 7429
refl 7461
law 11345
subst 11344 7461 1 7465 11346
refl 8
law 11348
subst 11343 1 7461 11347 11349
add0 8
law 11351
subst 11342 8 11338 11350 11352
mp 11339 11340 11353
+ 10895 6
= 11355 1
s 19
s 11287
= 11358 1
s 20
s 11285
= 11361 1
+ 17 9
+ 112 10970
= 11364 113
= 1 10028
subst 11366 10014 9 11019 10044
refl 11363
law 11368
subst 11365 9 10014 11367 11369
= 1 11364
addS 17 8
law 11372
subst 11371 11363 11360 11373 11369
subst 11362 11363 11333 11370 11374
= 11358 193
refl 11357
law 11377
subst 11376 19 20 984 11378
subst 11359 11360 11333 11375 11379
addS 18 1
law 11381
subst 11356 11357 11333 11380 11382
intro 11383
gen 11384
mp 11336 11354 11385
gen 11386
gen 11387
mp 24 11331 11388
intro 11389
= 10014 7399
imp 14 11391
all 11392
= 7461 2
ind 14
+ 0 5
= 1 11396
refl 2
law 11398
subst 11397 2 1 10800 11399
subst 10778 1 2 11400 7465
mp 11394 11395 11401
= 10970 1
s 13
= 1 7402
spec 11 1 984
spec 10 5 11406
subst 11405 7399 11404 11407 7477
= 10970 193
refl 9
law 11410
subst 11409 8 13 984 11411
subst 11403 11404 7399 11408 11412
subst 10029 9 7399 11413 11019
intro 11414
gen 11415
mp 11393 11402 11416
gen 11417
mp 16 11390 11418
intro 11419
+ 6 193
s 10014
= 11421 11422
imp 10 11423
all 11424
+ 193 0
= 11426 7462
ind 10
+ 6 0
= 11429 1
subst 9967 1 7461 11347 9990
add0 193
law 11432
subst 11430 193 7462 11431 11433
mp 11427 11428 11434
+ 168 6
= 11436 1
s 7
s 7405
= 11439 1
s 9
s 10970
= 11442 193
refl 11441
law 11444
subst 11443 9 10014 11367 11445
= 11439 193
refl 11438
law 11448
subst 11447 7 9 984 11449
subst 11440 11441 11422 11446 11450
addS 6 1
law 11452
subst 11437 11438 11422 11451 11453
intro 11454
gen 11455
mp 11425 11435 11456
gen 11457
mp 12 11420 11458
intro 11459
+ 0 193
= 11461 193
imp 3 11462
all 11463
+ 0 0
= 11465 0
ind 3
add0 0
law 11468
mp 11466 11467 11469
+ 0 6
= 11471 1
s 2
s 11396
= 11474 193
refl 11473
law 11476
subst 11475 2 1 984 11477
addS 0 1
law 11479
subst 11472 11473 193 11478 11480
intro 11481
gen 11482
mp 11464 11470 11483
mp 4 11460 11484"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n0 = 0) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n2) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ (n3 * n2)) + n5) = n4) → False)) → False))))))))))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (n2 = (n4 * n5)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n0 = 0) → False) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n2 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n2) = n6))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) → (∃ n5 : Nat, (((Nat.succ (n3 * n2)) + n5) = n4)))))))))))))) :=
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
