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
v n9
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
* 23 5
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
s 39
+ 72 3
v n7
s 74
* 75 5
s 76
= 73 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 39
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 71 91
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
v n6
s 103
+ 104 3
v n5
= 105 106
imp 107 9
all 108
imp 109 9
= 3 0
imp 110 111
+ 106 3
= 113 103
imp 114 9
all 115
imp 116 9
v n8
+ 118 32
= 119 25
v n14
= 24 121
imp 122 9
all 123
imp 124 9
imp 125 68
all 126
all 127
s 106
+ 129 3
v n12
s 131
* 132 5
s 133
= 130 134
imp 135 9
all 136
imp 137 9
* 3 134
+ 139 106
= 13 140
imp 141 9
all 142
imp 143 9
imp 144 9
imp 138 145
imp 146 9
imp 147 9
imp 128 148
imp 149 9
imp 150 9
imp 22 151
imp 152 9
imp 153 9
all 154
imp 155 9
imp 156 9
all 157
imp 158 9
v n13
= 24 160
imp 161 9
all 162
imp 163 9
imp 164 68
all 165
all 166
v n11
s 168
* 169 5
s 170
= 73 171
imp 172 9
all 173
imp 174 9
* 3 171
+ 176 39
= 13 177
imp 178 9
all 179
imp 180 9
imp 181 9
imp 175 182
imp 183 9
imp 184 9
imp 167 185
imp 186 9
imp 187 9
imp 22 188
imp 189 9
imp 190 9
all 191
imp 192 9
imp 193 9
all 194
imp 195 9
= 24 118
imp 197 9
all 198
imp 199 9
imp 200 68
all 201
all 202
s 32
+ 204 3
* 104 5
s 206
= 205 207
imp 208 9
all 209
imp 210 9
* 3 207
+ 212 32
= 13 213
imp 214 9
all 215
imp 216 9
imp 217 9
imp 211 218
imp 219 9
imp 220 9
imp 203 221
imp 222 9
imp 223 9
imp 22 224
imp 225 9
imp 226 9
all 227
imp 228 9
imp 229 9
all 230
imp 231 9
* 5 3
* 233 39
= 234 13
imp 235 9
imp 232 236
imp 237 9
imp 238 9
imp 196 239
imp 240 9
imp 241 9
imp 159 242
imp 243 9
imp 244 9
imp 120 245
imp 246 9
imp 247 9
all 248
imp 249 9
imp 250 9
all 251
imp 252 9
imp 253 9
all 254
imp 255 9
imp 256 9
all 257
imp 258 9
imp 117 259
imp 260 9
imp 112 261
imp 262 9
= 32 233
imp 264 9
imp 263 265
imp 266 9
imp 267 9
imp 102 268
imp 269 9
imp 270 9
all 271
imp 272 9
imp 273 9
all 274
imp 275 9
= 24 74
imp 277 9
all 278
imp 279 9
* 5 118
s 281
+ 282 3
= 283 54
imp 284 9
all 285
imp 286 9
+ 59 281
= 39 288
imp 289 9
all 290
imp 291 9
imp 292 9
imp 287 293
imp 294 9
imp 48 295
imp 280 296
all 297
all 298
* 129 5
s 300
= 205 301
imp 302 9
all 303
imp 304 9
* 3 301
+ 306 32
= 13 307
imp 308 9
all 309
imp 310 9
imp 311 9
imp 305 312
imp 313 9
imp 314 9
imp 299 315
imp 316 9
imp 317 9
imp 22 318
imp 319 9
imp 320 9
all 321
imp 322 9
imp 323 9
all 324
imp 325 9
+ 13 3
= 327 5
imp 328 9
all 329
imp 330 9
imp 326 331
imp 276 332
all 333
all 334
all 335
all 336
* 72 5
s 338
= 205 339
imp 340 9
all 341
imp 342 9
* 3 339
+ 344 32
= 13 345
imp 346 9
all 347
imp 348 9
imp 349 9
imp 343 350
imp 351 9
= 24 103
imp 353 9
all 354
imp 355 9
* 23 74
s 357
= 31 358
imp 359 9
all 360
imp 361 9
* 3 358
+ 363 5
= 118 364
imp 365 9
all 366
imp 367 9
imp 368 9
imp 362 369
imp 370 9
imp 371 48
imp 356 372
all 373
all 374
imp 375 9
imp 352 376
imp 377 9
imp 378 9
all 379
imp 380 9
imp 381 9
all 382
imp 383 9
all 384
all 385
all 386
all 387
= 130 39
imp 389 9
all 390
imp 391 9
= 13 0
imp 392 393
+ 39 3
= 395 106
imp 396 9
all 397
imp 398 9
+ 74 32
= 400 118
= 130 171
imp 402 9
all 403
imp 404 9
+ 176 106
= 13 406
imp 407 9
all 408
imp 409 9
imp 410 9
imp 405 411
imp 412 9
imp 413 9
imp 167 414
imp 415 9
imp 416 9
imp 22 417
imp 418 9
imp 419 9
all 420
imp 421 9
imp 422 9
all 423
imp 424 9
= 24 131
imp 426 9
all 427
imp 428 9
imp 429 68
all 430
all 431
v n10
s 433
* 434 5
s 435
= 73 436
imp 437 9
all 438
imp 439 9
* 3 436
+ 441 39
= 13 442
imp 443 9
all 444
imp 445 9
imp 446 9
imp 440 447
imp 448 9
imp 449 9
imp 432 450
imp 451 9
imp 452 9
imp 22 453
imp 454 9
imp 455 9
all 456
imp 457 9
imp 458 9
all 459
imp 460 9
* 233 103
= 462 13
imp 463 9
imp 232 464
imp 465 9
imp 466 9
imp 461 467
imp 468 9
imp 469 9
imp 425 470
imp 471 9
imp 472 9
imp 401 473
imp 474 9
imp 475 9
all 476
imp 477 9
imp 478 9
all 479
imp 480 9
imp 481 9
all 482
imp 483 9
imp 484 9
all 485
imp 486 9
imp 399 487
imp 488 9
imp 394 489
imp 490 9
= 73 207
imp 492 9
all 493
imp 494 9
+ 212 39
= 13 496
imp 497 9
all 498
imp 499 9
imp 500 9
imp 495 501
imp 502 9
imp 503 9
imp 203 504
imp 505 9
imp 506 9
imp 22 507
imp 508 9
imp 509 9
all 510
imp 511 9
imp 512 9
all 513
imp 514 9
* 5 25
s 516
+ 517 3
= 518 54
imp 519 9
all 520
imp 521 9
+ 59 516
= 39 523
imp 524 9
all 525
imp 526 9
imp 527 9
imp 522 528
imp 529 9
imp 48 530
imp 200 531
all 532
all 533
imp 534 221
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
* 13 32
+ 546 3
= 547 5
imp 548 9
all 549
imp 550 9
imp 545 551
imp 515 552
imp 491 553
all 554
all 555
all 556
all 557
all 558
imp 559 9
imp 388 560
imp 561 9
imp 337 562"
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
+ 563 1
= 717 127
imp 718 89
all 719
imp 720 89
= 17 0
imp 721 722
= 128 364
imp 724 89
all 725
imp 726 89
+ 519 112
= 728 690
s 51
+ 730 1
* 51 5
s 732
= 731 733
imp 734 89
all 735
imp 736 89
* 1 733
+ 738 51
= 17 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
v n13
= 169 747
imp 748 89
all 749
imp 750 89
* 168 5
s 752
+ 753 1
s 168
* 755 112
s 756
= 754 757
imp 758 89
all 759
imp 760 89
* 1 757
+ 762 752
= 127 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 761 768
imp 769 89
imp 325 770
imp 751 771
all 772
all 773
v n11
s 775
* 776 5
s 777
= 717 778
imp 779 89
all 780
imp 781 89
* 1 778
+ 783 364
= 17 784
imp 785 89
all 786
imp 787 89
imp 788 89
imp 782 789
imp 790 89
imp 791 89
imp 774 792
imp 793 89
imp 794 89
imp 746 795
imp 796 89
imp 797 89
all 798
imp 799 89
imp 800 89
all 801
imp 802 89
v n12
= 169 804
imp 805 89
all 806
imp 807 89
imp 808 771
all 809
all 810
v n10
s 812
* 813 5
s 814
= 562 815
imp 816 89
all 817
imp 818 89
* 1 815
+ 820 127
= 17 821
imp 822 89
all 823
imp 824 89
imp 825 89
imp 819 826
imp 827 89
imp 828 89
imp 811 829
imp 830 89
imp 831 89
imp 746 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 837 89
all 838
imp 839 89
= 169 690
imp 841 89
all 842
imp 843 89
imp 844 771
all 845
all 846
s 512
* 848 5
s 849
= 665 850
imp 851 89
all 852
imp 853 89
* 1 850
+ 855 112
= 17 856
imp 857 89
all 858
imp 859 89
imp 860 89
imp 854 861
imp 862 89
imp 863 89
imp 847 864
imp 865 89
imp 866 89
imp 746 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
* 59 512
= 876 17
imp 877 89
imp 875 878
imp 879 89
imp 880 89
imp 840 881
imp 882 89
imp 883 89
imp 803 884
imp 885 89
imp 886 89
imp 729 887
imp 888 89
imp 889 89
all 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 898 89
all 899
imp 900 89
imp 727 901
imp 902 89
imp 723 903
imp 904 89
= 562 850
imp 906 89
all 907
imp 908 89
+ 855 127
= 17 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 909 915
imp 916 89
imp 917 89
imp 847 918
imp 919 89
imp 920 89
imp 746 921
imp 922 89
imp 923 89
all 924
imp 925 89
imp 926 89
all 927
imp 928 89
v n9
* 5 930
s 931
+ 932 1
= 933 757
imp 934 89
all 935
imp 936 89
+ 762 931
= 127 938
imp 939 89
all 940
imp 941 89
imp 942 89
imp 937 943
imp 944 89
imp 325 945
imp 844 946
all 947
all 948
imp 949 864
imp 950 89
imp 951 89
imp 746 952
imp 953 89
imp 954 89
all 955
imp 956 89
imp 957 89
all 958
imp 959 89
* 17 112
+ 961 1
= 962 5
imp 963 89
all 964
imp 965 89
imp 960 966
imp 929 967
imp 905 968
all 969
all 970
all 971
all 972
all 973
hyp
mp 716 975 975
= 169 812
imp 977 89
all 978
imp 979 89
imp 980 771
all 981
all 982
s 690
* 984 5
s 985
= 562 986
imp 987 89
all 988
imp 989 89
* 1 986
+ 991 127
= 17 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 990 997
imp 998 89
imp 999 89
imp 983 1000
imp 1001 89
imp 1002 89
imp 746 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
s 519
+ 1012 1
= 1013 512
imp 1014 89
all 1015
imp 1016 89
imp 1017 191
+ 512 1
= 1019 519
imp 1020 89
all 1021
imp 1022 89
+ 930 112
= 1024 812
v n15
= 169 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 771
all 1031
all 1032
s 747
* 1034 5
s 1035
= 717 1036
imp 1037 89
all 1038
imp 1039 89
* 1 1036
+ 1041 364
= 17 1042
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
imp 1040 1047
imp 1048 89
imp 1049 89
imp 1033 1050
imp 1051 89
imp 1052 89
imp 746 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
v n14
= 169 1062
imp 1063 89
all 1064
imp 1065 89
imp 1066 771
all 1067
all 1068
s 804
* 1070 5
s 1071
= 562 1072
imp 1073 89
all 1074
imp 1075 89
* 1 1072
+ 1077 127
= 17 1078
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
imp 1076 1083
imp 1084 89
imp 1085 89
imp 1069 1086
imp 1087 89
imp 1088 89
imp 746 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
* 59 127
= 1098 17
imp 1099 89
imp 875 1100
imp 1101 89
imp 1102 89
imp 1097 1103
imp 1104 89
imp 1105 89
imp 1061 1106
imp 1107 89
imp 1108 89
imp 1025 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
imp 1114 89
all 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
imp 1023 1123
imp 1124 89
imp 1018 1125
imp 1126 89
* 112 127
= 1128 59
imp 1129 89
imp 1127 1130
imp 1131 89
imp 1132 89
imp 1011 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
= 169 775
imp 1142 89
all 1143
imp 1144 89
imp 1145 771
all 1146
all 1147
s 930
* 1149 5
s 1150
= 562 1151
imp 1152 89
all 1153
imp 1154 89
* 1 1151
+ 1156 127
= 17 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
imp 1155 1162
imp 1163 89
imp 1164 89
imp 1148 1165
imp 1166 89
imp 1167 89
imp 746 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
+ 984 1
= 1177 519
imp 1178 89
all 1179
imp 1180 89
imp 1181 191
+ 519 1
= 1183 690
imp 1184 89
all 1185
imp 1186 89
+ 812 112
= 1188 775
v n16
= 169 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 771
all 1195
all 1196
s 1062
* 1198 5
s 1199
= 717 1200
imp 1201 89
all 1202
imp 1203 89
* 1 1200
+ 1205 364
= 17 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
imp 1204 1211
imp 1212 89
imp 1213 89
imp 1197 1214
imp 1215 89
imp 1216 89
imp 746 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
= 562 1036
imp 1226 89
all 1227
imp 1228 89
+ 1041 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1229 1235
imp 1236 89
imp 1237 89
imp 1033 1238
imp 1239 89
imp 1240 89
imp 746 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 1103
imp 1250 89
imp 1251 89
imp 1225 1252
imp 1253 89
imp 1254 89
imp 1189 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1187 1269
imp 1270 89
imp 1182 1271
imp 1272 89
* 127 364
= 1274 59
imp 1275 89
imp 1273 1276
imp 1277 89
imp 1278 89
imp 1176 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
= 169 930
imp 1288 89
all 1289
imp 1290 89
* 5 812
s 1292
+ 1293 1
= 1294 757
imp 1295 89
all 1296
imp 1297 89
+ 762 1292
= 127 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1298 1304
imp 1305 89
imp 325 1306
imp 1291 1307
all 1308
all 1309
* 1012 5
s 1311
= 665 1312
imp 1313 89
all 1314
imp 1315 89
* 1 1312
+ 1317 112
= 17 1318
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
imp 1316 1323
imp 1324 89
imp 1325 89
imp 1310 1326
imp 1327 89
imp 1328 89
imp 746 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
imp 1334 89
all 1335
imp 1336 89
+ 1128 1
= 1338 5
imp 1339 89
all 1340
imp 1341 89
imp 1337 1342
imp 1287 1343
+ 1149 1
= 1345 690
imp 1346 89
all 1347
imp 1348 89
imp 1349 191
+ 690 1
= 1351 930
imp 1352 89
all 1353
imp 1354 89
+ 775 112
= 1356 804
v n17
= 169 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 771
all 1363
all 1364
s 1026
* 1366 5
s 1367
= 717 1368
imp 1369 89
all 1370
imp 1371 89
* 1 1368
+ 1373 364
= 17 1374
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
imp 1372 1379
imp 1380 89
imp 1381 89
imp 1365 1382
imp 1383 89
imp 1384 89
imp 746 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
all 1391
imp 1392 89
= 562 1200
imp 1394 89
all 1395
imp 1396 89
+ 1205 127
= 17 1398
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 1397 1403
imp 1404 89
imp 1405 89
imp 1197 1406
imp 1407 89
imp 1408 89
imp 746 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 1103
imp 1418 89
imp 1419 89
imp 1393 1420
imp 1421 89
imp 1422 89
imp 1357 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1355 1437
imp 1438 89
imp 1350 1439
imp 1440 89
= 112 59
imp 1442 89
imp 1441 1443
imp 1444 89
imp 1445 89
imp 840 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
* 5 775
s 1455
+ 1456 1
= 1457 757
imp 1458 89
all 1459
imp 1460 89
+ 762 1455
= 127 1462
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
imp 1461 1467
imp 1468 89
imp 325 1469
imp 980 1470
all 1471
all 1472
= 665 986
imp 1474 89
all 1475
imp 1476 89
+ 991 112
= 17 1478
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
imp 1477 1483
imp 1484 89
imp 1485 89
imp 1473 1486
imp 1487 89
imp 1488 89
imp 746 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
imp 1497 108
imp 1454 1498
all 1499
* 5 17
imp 1291 771
all 1502
all 1503
= 562 1312
imp 1505 89
all 1506
imp 1507 89
+ 1317 127
= 17 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1508 1514
imp 1515 89
imp 1516 89
imp 1504 1517
imp 1518 89
imp 1519 89
imp 746 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
+ 813 1
= 1529 364
imp 1530 89
all 1531
imp 1532 89
imp 1533 191
+ 364 1
= 1535 812
imp 1536 89
all 1537
imp 1538 89
+ 690 112
= 1540 747
v n18
= 169 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 771
all 1547
all 1548
s 1190
* 1550 5
s 1551
= 717 1552
imp 1553 89
all 1554
imp 1555 89
* 1 1552
+ 1557 364
= 17 1558
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
imp 1556 1563
imp 1564 89
imp 1565 89
imp 1549 1566
imp 1567 89
imp 1568 89
imp 746 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
= 562 778
imp 1578 89
all 1579
imp 1580 89
+ 783 127
= 17 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
imp 1581 1587
imp 1588 89
imp 1589 89
imp 774 1590
imp 1591 89
imp 1592 89
imp 746 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1601 1103
imp 1602 89
imp 1603 89
imp 1577 1604
imp 1605 89
imp 1606 89
imp 1541 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1539 1621
imp 1622 89
imp 1534 1623
imp 1624 89
imp 1625 1443
imp 1626 89
imp 1627 89
imp 1528 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
= 169 519
imp 1637 89
all 1638
imp 1639 89
* 5 804
s 1641
+ 1642 1
= 1643 757
imp 1644 89
all 1645
imp 1646 89
+ 762 1641
= 127 1648
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
imp 1647 1653
imp 1654 89
imp 325 1655
imp 1640 1656
all 1657
all 1658
* 563 5
s 1660
= 665 1661
imp 1662 89
all 1663
imp 1664 89
* 1 1661
+ 1666 112
= 17 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1665 1672
imp 1673 89
imp 1674 89
imp 1659 1675
imp 1676 89
imp 1677 89
imp 746 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 108
imp 1636 1687
all 1688
all 1689
+ 848 1
= 1691 364
imp 1692 89
all 1693
imp 1694 89
imp 1695 191
= 1535 512
imp 1697 89
all 1698
imp 1699 89
= 1540 930
= 717 1072
imp 1702 89
all 1703
imp 1704 89
+ 1077 364
= 17 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
imp 1705 1711
imp 1712 89
imp 1713 89
imp 1069 1714
imp 1715 89
imp 1716 89
imp 746 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 1604
imp 1726 89
imp 1727 89
imp 1701 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 1700 1742
imp 1743 89
imp 1696 1744
imp 1745 89
imp 1746 1443
imp 1747 89
imp 1748 89
imp 1528 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
* 5 690
s 1758
+ 1759 1
= 1760 757
imp 1761 89
all 1762
imp 1763 89
+ 762 1758
= 127 1765
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
imp 1764 1770
imp 1771 89
imp 325 1772
imp 1640 1773
all 1774
all 1775
imp 1776 1675
imp 1777 89
imp 1778 89
imp 746 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1787 108
imp 1757 1788
all 1789
all 1790
all 1791
spec 1792 127 975
spec 1690 112 1793
spec 1500 1501 1794
spec 1344 1 1795
= 717 1312
imp 1797 89
all 1798
imp 1799 89
+ 1317 364
= 17 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
imp 1808 89
imp 1504 1809
imp 1810 89
imp 1811 89
imp 746 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
= 961 70
imp 1821 89
imp 1746 1822
imp 1823 89
imp 1824 89
imp 1820 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
spec 1139 5 975
= 1501 1501
imp 1832 89
imp 905 1833
imp 1834 89
imp 1835 89
imp 929 1836
imp 1837 89
spec 1828 17 975
mp 929 975 975
mp 905 975 975
refl 1501
law 1842
mp 1832 1841 1843
intro 1844
mp 1835 1840 1845
intro 1846
mp 1838 1839 1847
intro 1848
mp 1830 1831 1849
intro 1850
mp 1141 1796 1851
mp 960 1852 975
intro 1853
intro 1854
intro 1855
gen 1856
gen 1857
gen 1858
gen 1859
gen 1860
mp 974 976 1861
intro 1862
intro 1863
intro 1864
imp 363 268
imp 229 1866
all 1867
+ 364 17
+ 1869 1
= 1870 5
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
imp 1868 1875
imp 1876 89
imp 1877 89
imp 229 1878
imp 1879 89
imp 1880 89
all 1881
+ 512 112
+ 1883 1
= 1884 5
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
imp 271 1889
imp 1890 89
imp 1891 89
imp 229 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
spec 281 113 975
spec 1897 5 1898
= 562 1661
imp 1900 89
all 1901
imp 1902 89
+ 1666 127
= 17 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1903 1909
imp 1910 89
* 168 690
s 1912
= 7 1913
imp 1914 89
all 1915
imp 1916 89
* 1 1913
+ 1918 5
= 930 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1917 1924
imp 1925 89
imp 1926 325
imp 1640 1927
all 1928
all 1929
imp 1930 89
imp 1911 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 699 650
imp 683 1940
all 1941
all 1942
imp 1943 89
all 1944
= 1535 5
imp 1946 89
all 1947
imp 1948 89
= 8 364
imp 1950 89
all 1951
imp 1952 89
imp 1953 268
imp 229 1954
all 1955
= 1019 5
imp 1957 89
all 1958
imp 1959 89
imp 1926 650
imp 1640 1961
all 1962
all 1963
imp 1964 89
all 1965
imp 1966 89
imp 1960 1967
imp 1956 1968
imp 229 1969
= 1183 5
imp 1971 89
all 1972
imp 1973 89
* 168 930
s 1975
= 7 1976
imp 1977 89
all 1978
imp 1979 89
* 1 1976
+ 1981 5
= 812 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1980 1987
imp 1988 89
imp 1989 650
imp 511 1990
all 1991
all 1992
imp 1993 89
all 1994
imp 1995 89
imp 1974 1996
imp 271 1997
imp 229 1998
all 1999
= 1351 5
imp 2001 89
all 2002
imp 2003 89
= 775 521
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
imp 518 2009
imp 2010 89
imp 2011 650
imp 511 2012
all 2013
all 2014
imp 2015 89
all 2016
imp 2017 89
imp 2004 2018
imp 271 2019
imp 229 2020
all 2021
all 2022
spec 663 127 975
spec 2023 112 2024
spec 2000 17 2025
spec 1970 1 2026
mp 229 2027 975
mp 1868 2028 975
= 1535 1869
imp 2030 89
all 2031
imp 2032 89
= 1019 1883
imp 2034 89
all 2035
imp 2036 89
imp 1888 1960
imp 2037 2038
= 1183 17
imp 2040 89
all 2041
imp 2042 89
imp 108 1974
imp 2043 2044
all 2045
+ 127 5
spec 125 127 975
spec 2046 2047 2048
spec 2039 1 2049
= 2047 2047
spec 2031 5 975
refl 2047
law 2053
mp 2051 2052 2054
intro 2055
mp 2033 2050 2056
mp 1874 2057 975
mp 1949 2029 2058
= 717 850
imp 2060 89
all 2061
imp 2062 89
+ 855 364
= 17 2064
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
imp 2063 2069
imp 2070 89
imp 1989 325
imp 844 2072
all 2073
all 2074
imp 2075 89
imp 2071 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
* 563 112
s 2085
= 562 2086
imp 2087 89
all 2088
imp 2089 89
* 1 2086
+ 2091 127
= 5 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 2090 2097
imp 2098 89
= 7 381
imp 2100 89
all 2101
imp 2102 89
* 1 381
+ 2104 5
= 127 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2103 2110
imp 2111 89
= 112 2105
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
imp 2103 2117
imp 2118 89
imp 2112 2119
imp 1640 2120
all 2121
all 2122
imp 2123 89
imp 2099 2124
imp 2125 89
imp 2126 89
all 2127
imp 1953 416
imp 229 2129
all 2130
= 8 512
imp 2132 89
all 2133
imp 2134 89
imp 2135 497
imp 229 2136
all 2137
* 848 127
s 2139
= 169 2140
imp 2141 89
all 2142
imp 2143 89
* 1 2140
+ 2145 17
= 5 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2144 2151
imp 2152 89
= 364 521
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
imp 518 2158
imp 2159 89
imp 2160 535
imp 844 2161
all 2162
all 2163
imp 2164 89
imp 2153 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 264 2170
imp 2138 2171
imp 493 2172
imp 264 368
imp 229 2174
all 2175
= 169 384
imp 2177 89
all 2178
imp 2179 89
* 1 384
+ 2181 17
= 5 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 2180 2187
imp 2188 89
= 512 692
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 689 2194
imp 2195 89
= 112 692
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
imp 689 2201
imp 2202 89
imp 2196 2203
imp 511 2204
all 2205
all 2206
imp 2207 89
imp 2189 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 363 2213
imp 2176 2214
imp 359 2215
all 2216
spec 551 1 975
spec 550 5 2218
spec 2217 112 2219
spec 2173 17 2220
mp 225 2221 975
mp 2131 2222 975
= 1884 17
imp 2224 89
all 2225
imp 2226 89
= 113 1883
imp 2228 89
all 2229
imp 2230 89
+ 519 127
= 128 2232
imp 2233 89
all 2234
imp 2235 89
+ 2232 1
= 2237 5
imp 2238 89
all 2239
imp 2240 89
imp 2241 635
imp 2236 2242
= 1535 17
imp 2244 89
all 2245
imp 2246 89
imp 108 1949
imp 2247 2248
all 2249
spec 125 17 975
spec 2250 1869 2251
spec 2243 5 2252
+ 17 364
= 2254 1869
spec 2229 364 975
+ 1 112
= 113 2257
spec 15 17 975
spec 2258 364 2259
mp 2255 2256 2260
intro 2261
mp 2231 2253 2262
mp 2227 2263 975
mp 117 2223 2264
= 1691 1312
imp 2266 89
all 2267
imp 2268 89
+ 1317 512
= 17 2270
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
imp 2269 2275
imp 2276 89
* 168 812
s 2278
= 7 2279
imp 2280 89
all 2281
imp 2282 89
* 1 2279
+ 2284 5
= 775 2285
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
imp 2283 2290
imp 2291 89
imp 2292 325
imp 1291 2293
all 2294
all 2295
imp 2296 89
imp 2277 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
spec 2303 1 975
imp 1926 2119
imp 1640 2307
all 2308
all 2309
imp 2310 89
imp 2099 2311
imp 2312 89
spec 2079 17 975
mp 2099 975 975
= 665 690
imp 2316 89
all 2317
imp 2318 89
* 283 512
s 2320
= 7 2321
imp 2322 89
all 2323
imp 2324 89
* 1 2321
+ 2326 5
= 364 2327
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
imp 2325 2332
imp 2333 89
= 127 2327
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2325 2339
imp 2340 89
imp 2334 2341
imp 2319 2342
= 364 692
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 689 2348
imp 2349 89
imp 2196 2350
imp 1291 2351
all 2352
spec 2353 5 975
spec 2343 1 2354
mp 1640 2355 975
* 283 930
s 2357
= 7 2358
imp 2359 89
all 2360
imp 2361 89
* 1 2358
+ 2363 5
= 812 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
imp 2362 2369
imp 2370 89
imp 2371 2334
imp 2319 2372
imp 2292 2196
imp 1291 2374
all 2375
spec 2376 5 975
spec 2373 1 2377
mp 1640 2378 975
mp 1926 2379 975
mp 2112 2356 2380
intro 2381
intro 2382
gen 2383
gen 2384
mp 2310 2315 2385
intro 2386
mp 2313 2314 2387
intro 2388
mp 2081 2306 2389
intro 2390
intro 2391
mp 2123 975 975
intro 2393
intro 2394
mp 2125 975 2395
intro 2396
dne 2397
mp 2123 2392 2398
intro 2399
intro 2315
intro 2401
mp 2125 975 2402
intro 2403
dne 2404
mp 2099 2400 2405
intro 2406
mp 2126 2407 975
mp 2305 975 2408
intro 2409
gen 2410
mp 2128 2265 2411
intro 2412
dne 2413
mp 2084 975 2414
intro 2415
gen 2416
mp 1945 2059 2417
intro 2418
dne 2419
intro 2420
mp 1874 975 975
intro 2422
intro 2423
mp 1876 975 2424
intro 2425
dne 2426
mp 1874 2421 2427
intro 2428
mp 1868 975 975
intro 2430
intro 2431
mp 1876 975 2432
intro 2433
dne 2434
mp 1868 2429 2435
intro 2436
mp 1877 975 975
intro 2438
intro 2439
mp 1879 975 2440
intro 2441
dne 2442
mp 1877 2437 2443
intro 2444
mp 229 975 975
intro 2446
intro 2447
mp 1879 975 2448
intro 2449
dne 2450
mp 229 2445 2451
intro 2452
mp 1880 2453 975
mp 1939 975 2454
intro 2455
gen 2456
mp 1882 1899 2457
intro 2458
dne 2459
gen 2460
gen 2461
gen 2462
gen 2463
mp 716 1865 2464
intro 2465
= 169 127
imp 2467 89
all 2468
imp 2469 89
imp 699 2119
imp 2470 2471
all 2472
all 2473
imp 2474 89
all 2475
imp 2476 89
imp 264 2477
all 2478
= 25 17
imp 2480 89
all 2481
imp 2482 89
spec 2478 5 975
spec 92 5 975
mp 2483 2484 2485
intro 2486
= 169 561
imp 2488 89
all 2489
imp 2490 89
imp 2491 2471
all 2492
all 2493
imp 2494 89
all 2495
imp 2496 89
imp 423 2497
imp 2478 2498
all 2499
= 2 17
imp 2501 89
all 2502
imp 2503 89
= 169 0
imp 2505 89
all 2506
imp 2507 89
imp 2508 651
all 2509
all 2510
imp 2511 89
all 2512
imp 2513 89
imp 2504 2514
ind 2478
= 512 2105
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
imp 2103 2521
imp 2522 89
= 0 318
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 307 2528
imp 2529 89
imp 2523 2530
imp 2508 2531
all 2532
all 2533
spec 2512 0 975
= 169 17
imp 2536 89
all 2537
imp 2538 89
spec 181 5 975
= 665 0
imp 2541 89
all 2542
imp 2543 89
= 665 5
imp 2545 89
all 2546
imp 2547 89
imp 97 2548
imp 2544 2549
= 562 17
imp 2551 89
all 2552
imp 2553 89
= 562 5
imp 2555 89
all 2556
imp 2557 89
imp 108 2558
imp 2554 2559
all 2560
spec 125 6 975
spec 2561 0 2562
spec 2550 5 2563
mp 2508 2564 975
spec 97 5 975
mp 2504 2565 2566
mp 2539 2540 2567
intro 2568
dne 2569
intro 2570
intro 2571
gen 2572
gen 2573
mp 2534 2535 2574
intro 2575
intro 2576
mp 2515 2516 2577
mp 264 975 975
= 169 563
imp 2580 89
all 2581
imp 2582 89
imp 1926 535
imp 2583 2584
all 2585
all 2586
imp 2587 89
all 2588
imp 2589 89
= 519 2327
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
imp 2325 2595
imp 2596 89
imp 2597 89
all 2598
imp 699 89
all 2600
imp 2601 89
= 930 318
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 307 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
all 2612
spec 335 364 975
spec 2613 127 2614
spec 2602 5 2615
= 169 848
imp 2617 89
all 2618
imp 2619 89
imp 1989 2203
imp 2620 2621
all 2622
all 2623
imp 2624 89
all 2625
imp 2626 89
* 561 364
s 2628
= 169 2629
imp 2630 89
all 2631
imp 2632 89
* 1 2629
+ 2634 17
= 5 2635
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
imp 2633 2640
imp 2641 89
imp 2350 2203
imp 683 2643
all 2644
all 2645
imp 2646 89
imp 2642 2647
imp 2648 89
imp 2649 89
all 2650
= 216 364
imp 2652 89
all 2653
imp 2654 89
= 59 512
imp 2656 89
all 2657
imp 2658 89
imp 1953 2659
imp 229 2660
all 2661
* 563 512
s 2663
= 169 2664
imp 2665 89
all 2666
imp 2667 89
* 1 2664
+ 2669 17
= 5 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2668 2675
imp 2676 89
= 512 1919
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 1917 2682
imp 2683 89
= 112 1919
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
imp 1917 2689
imp 2690 89
imp 2684 2691
imp 1640 2692
all 2693
all 2694
imp 2695 89
imp 2677 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 1953 2701
imp 2662 2702
imp 2655 2703
= 216 512
imp 2705 89
all 2706
imp 2707 89
= 59 519
imp 2709 89
all 2710
imp 2711 89
imp 264 2712
imp 229 2713
all 2714
* 283 519
s 2716
= 169 2717
imp 2718 89
all 2719
imp 2720 89
* 1 2717
+ 2722 17
= 5 2723
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
imp 2721 2728
imp 2729 89
= 519 1982
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 1980 2735
imp 2736 89
= 112 1982
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 1980 2742
imp 2743 89
imp 2737 2744
imp 511 2745
all 2746
all 2747
imp 2748 89
imp 2730 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2135 2754
imp 2715 2755
imp 2708 2756
all 2757
= 690 521
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 518 2763
imp 2764 89
imp 2765 535
imp 511 2766
all 2767
all 2768
imp 2769 89
imp 507 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 264 2775
imp 500 2776
imp 493 2777
all 2778
all 2779
spec 551 5 975
spec 2780 112 2781
spec 2758 17 2782
spec 2704 1 2783
mp 359 2784 975
= 8 519
imp 2786 89
all 2787
imp 2788 89
imp 2789 2659
imp 229 2790
spec 2791 1 975
mp 229 2792 975
= 128 512
imp 2794 89
all 2795
imp 2796 89
= 25 364
imp 2798 89
all 2799
imp 2800 89
imp 1949 108
imp 2801 2802
spec 125 1 975
spec 124 112 2804
spec 2803 364 2805
mp 363 2806 975
mp 2797 2807 975
mp 2135 2793 2808
intro 2809
intro 2810
gen 2811
mp 371 2785 2812
= 1183 127
imp 2814 89
all 2815
imp 2816 89
= 25 690
imp 2818 89
all 2819
imp 2820 89
imp 2004 108
imp 2821 2822
spec 124 512 2804
spec 2823 112 2824
* 561 519
s 2826
= 7 2827
imp 2828 89
all 2829
imp 2830 89
* 1 2827
+ 2832 5
= 690 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2831 2838
imp 2839 89
= 8 690
imp 2841 89
all 2842
imp 2843 89
imp 2840 2844
= 8 930
imp 2846 89
all 2847
imp 2848 89
imp 1926 2849
all 2850
= 812 318
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 307 2856
imp 2857 89
= 8 812
imp 2859 89
all 2860
imp 2861 89
imp 2858 2862
all 2863
all 2864
spec 556 512 975
spec 2865 364 2866
spec 2851 17 2867
spec 2845 1 2868
mp 2597 2869 975
mp 2789 2825 2870
mp 2817 2871 975
mp 363 2813 2872
= 169 1012
imp 2874 89
all 2875
imp 2876 89
imp 2292 2691
imp 2877 2878
all 2879
all 2880
imp 2881 89
all 2882
imp 2883 89
spec 2882 1 975
= 5 364
imp 2886 89
= 665 519
imp 2888 89
all 2889
imp 2890 89
* 283 690
s 2892
= 7 2893
imp 2894 89
all 2895
imp 2896 89
* 1 2893
+ 2898 5
= 512 2899
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 2897 2904
imp 2905 89
= 127 2899
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 2897 2911
imp 2912 89
imp 2906 2913
imp 2891 2914
= 364 1982
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 1980 2920
imp 2921 89
imp 2737 2922
imp 844 2923
all 2924
spec 2925 5 975
spec 2915 1 2926
mp 683 2927 975
* 283 812
s 2929
= 7 2930
imp 2931 89
all 2932
imp 2933 89
* 1 2930
+ 2935 5
= 775 2936
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 2934 2941
imp 2942 89
imp 2943 2906
imp 2891 2944
* 168 775
s 2946
= 7 2947
imp 2948 89
all 2949
imp 2950 89
* 1 2947
+ 2952 5
= 804 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
imp 2951 2958
imp 2959 89
imp 2960 2737
imp 844 2961
all 2962
spec 2963 5 975
spec 2945 1 2964
mp 683 2965 975
mp 1989 2966 975
mp 2350 2928 2967
intro 2968
= 25 512
imp 2970 89
all 2971
imp 2972 89
= 17 1
imp 2974 89
imp 2975 2548
imp 121 2976
spec 210 5 975
spec 2977 364 2978
= 665 6
imp 2980 89
all 2981
imp 2982 89
imp 2983 121
spec 252 5 975
spec 2984 364 2985
mp 2620 2986 975
mp 2973 2979 2987
mp 2887 2988 975
mp 683 2969 2989
mp 2203 975 2990
intro 2991
* 6 690
s 2993
= 169 2994
imp 2995 89
all 2996
imp 2997 89
* 1 2994
+ 2999 17
= 127 3000
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
imp 2998 3005
imp 3006 89
= 1 17
refl 5
law 3009
subst 3008 5 364 975 3010
* 848 930
s 3012
= 7 3013
imp 3014 89
all 3015
imp 3016 89
* 1 3013
+ 3018 5
= 812 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
imp 3017 3024
imp 3025 89
* 1012 690
s 3027
= 7 3028
imp 3029 89
all 3030
imp 3031 89
* 1 3028
+ 3033 5
= 127 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 3032 3039
imp 3040 89
= 562 3013
imp 3042 89
all 3043
imp 3044 89
+ 3018 127
= 812 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 3045 3051
imp 3052 89
* 1012 812
s 3054
= 717 3055
imp 3056 89
all 3057
imp 3058 89
* 1 3055
+ 3060 364
= 775 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3059 3066
imp 3067 89
= 7 3055
imp 3069 89
all 3070
imp 3071 89
+ 3060 5
= 775 3073
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
imp 3072 3078
imp 3079 89
= 127 1
imp 3080 3081
imp 3068 3082
* 984 775
s 3084
= 169 3085
imp 3086 89
all 3087
imp 3088 89
* 1 3085
+ 3090 17
= 804 3091
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 3089 3096
imp 3097 89
= 7 3085
imp 3099 89
all 3100
imp 3101 89
+ 3090 5
= 804 3103
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
imp 3102 3108
imp 3109 89
imp 3110 104
imp 3098 3111
all 3112
* 283 804
s 3114
= 169 3115
imp 3116 89
all 3117
imp 3118 89
* 1 3115
+ 3120 17
= 747 3121
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
imp 3119 3126
imp 3127 89
= 7 3115
imp 3129 89
all 3130
imp 3131 89
+ 3120 5
= 747 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3132 3138
imp 3139 89
imp 3140 104
imp 3128 3141
all 3142
all 3143
= 1062 462
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
imp 460 3149
imp 3150 89
= 1062 617
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 616 3156
imp 3157 89
imp 3158 104
imp 3151 3159
all 3160
all 3161
all 3162
spec 630 930 975
spec 3163 690 3164
spec 3144 364 3165
spec 3113 112 3166
spec 3083 1 3167
mp 3053 3168 975
mp 3026 3169 975
subst 3041 112 1 3170 975
intro 3171
* 6 812
s 3173
= 169 3174
imp 3175 89
all 3176
imp 3177 89
* 1 3174
+ 3179 17
= 775 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 3178 3185
imp 3186 89
= 1 512
refl 364
law 3189
subst 3188 364 5 3011 3190
subst 3187 5 364 3191 975
mp 3026 3172 3192
subst 3007 364 5 3011 3193
mp 2203 975 3194
intro 3195
mp 2887 2992 3196
intro 3197
dne 3198
intro 3199
intro 3200
gen 3201
gen 3202
mp 2624 2885 3203
intro 3204
intro 3205
mp 2646 975 975
intro 3207
intro 3208
mp 2648 975 3209
intro 3210
dne 3211
mp 2646 3206 3212
intro 3213
mp 2642 975 975
intro 3215
intro 3216
mp 2648 975 3217
intro 3218
dne 3219
mp 2642 3214 3220
intro 3221
mp 2649 3222 975
mp 2884 975 3223
intro 3224
gen 3225
mp 2651 2873 3226
intro 3227
dne 3228
mp 2627 975 3229
intro 3230
gen 3231
mp 2599 2616 3232
intro 3233
dne 3234
mp 2590 975 3235
intro 3236
gen 3237
mp 2476 2579 3238
intro 3239
dne 3240
intro 3241
= 25 168
imp 3243 89
all 3244
imp 3245 89
imp 186 108
imp 3246 3247
spec 124 193 2804
spec 3248 17 3249
spec 102 1 975
mp 102 3250 3251
mp 423 3252 975
mp 264 3242 3253
intro 3254
intro 3255
gen 3256
mp 2500 2578 3257
mp 2479 2487 3258
intro 3259
intro 3260
intro 3261
gen 3262
gen 3263
gen 3264
gen 3265
mp 664 2466 3266
intro 3267
+ 470 5
= 3269 364
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
imp 616 3274
imp 3275 89
+ 470 17
= 3277 364
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 460 3282
imp 3283 89
= 665 2629
imp 3285 89
all 3286
imp 3287 89
* 2629 1
+ 3289 112
= 3290 512
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
imp 3288 3295
imp 3296 89
= 7 2629
imp 3298 89
all 3299
imp 3300 89
+ 3289 5
= 3302 512
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
imp 3301 3307
imp 3308 89
imp 3309 2974
imp 3297 3310
* 2664 1
+ 3312 17
= 3313 519
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 2668 3318
imp 3319 89
= 7 2664
imp 3321 89
all 3322
imp 3323 89
+ 3312 5
= 3325 519
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
imp 3324 3330
imp 3331 89
imp 3332 104
imp 3320 3333
all 3334
= 587 690
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 586 3340
imp 3341 89
= 289 690
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 287 3347
imp 3348 89
imp 3349 104
imp 3342 3350
all 3351
all 3352
spec 606 127 975
spec 3353 302 3354
spec 3335 5 3355
spec 3311 1 3356
+ 2634 5
= 512 3358
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
imp 3301 3363
imp 3364 89
imp 3365 3309
* 514 1
+ 3367 5
= 3368 519
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 518 3373
imp 3374 89
imp 528 3375
all 3376
= 690 318
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
imp 307 3382
imp 3383 89
= 309 690
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 307 3389
imp 3390 89
imp 3384 3391
all 3392
all 3393
spec 611 127 975
spec 3394 112 3395
spec 3377 17 3396
spec 3366 5 3397
mp 469 3398 975
mp 3284 3357 3399
spec 3366 1 3397
mp 624 3401 975
mp 3276 3400 3402
intro 3403
intro 3404
gen 3405
gen 3406
gen 3407
gen 3408
gen 3409
mp 631 3268 3410
intro 3411
mp 307 975 975
intro 3413
intro 3414
mp 324 975 3415
intro 3416
dne 3417
mp 307 975 3418
mp 322 975 975
intro 3420
intro 3421
mp 324 975 3422
intro 3423
dne 3424
spec 3279 1 975
* 428 5
+ 3427 17
= 3428 1
= 1 364
refl 127
law 3431
subst 3430 127 318 975 3432
= 3428 42
= 470 461
spec 66 303 975
spec 3435 1 3436
refl 309
law 3438
subst 3434 308 317 3437 3439
subst 3429 318 127 3433 3440
mp 310 3426 3441
intro 3442
mp 3281 975 3443
intro 3444
gen 3445
mp 321 3425 3446
intro 3447
dne 3448
mp 313 3419 3449
intro 3450
intro 3451
gen 3452
gen 3453
gen 3454
gen 3455
mp 612 3412 3456
intro 3457
imp 573 89
all 3459
= 112 17
+ 568 17
= 569 3462
+ 1 127
= 3464 2257
= 127 112
imp 3465 3466
+ 1 364
= 3468 13
= 364 5
imp 3469 3470
all 3471
spec 46 112 975
spec 3472 17 3473
spec 3467 568 3474
* 563 17
+ 3476 127
= 3477 1
= 512 1
* 563 1
+ 3480 112
+ 3476 112
= 3481 3482
= 1 5
imp 264 2974
imp 121 3485
spec 214 5 975
spec 3486 1 3487
= 665 563
imp 3489 89
all 3490
imp 3491 89
= 562 848
imp 3493 89
all 3494
imp 3495 89
+ 1660 112
= 3497 512
+ 3480 127
= 3499 512
imp 3500 204
imp 3498 3501
imp 3496 3502
= 717 1012
imp 3504 89
all 3505
imp 3506 89
+ 849 127
= 3508 519
* 848 1
+ 3510 364
= 3511 519
imp 3512 204
imp 3509 3513
imp 3507 3514
all 3515
= 1691 984
imp 3517 89
all 3518
imp 3519 89
+ 1311 364
= 3521 690
* 1012 1
+ 3523 17
= 3524 690
imp 3525 204
imp 3522 3526
imp 3520 3527
all 3528
all 3529
= 562 1149
imp 3531 89
all 3532
imp 3533 89
+ 985 112
= 3535 930
* 984 1
+ 3537 17
= 3538 930
imp 3539 204
imp 3536 3540
imp 3534 3541
all 3542
all 3543
all 3544
= 569 812
= 572 812
imp 3547 204
imp 3546 3548
imp 567 3549
all 3550
all 3551
all 3552
all 3553
spec 581 364 975
spec 3554 127 3555
spec 3545 17 3556
spec 3530 112 3557
spec 3516 1 3558
spec 3503 5 3559
mp 3492 3560 975
mp 573 3561 975
mp 570 3562 975
mp 108 3488 3563
= 717 848
imp 3565 89
all 3566
imp 3567 89
= 3477 512
= 3481 512
imp 3570 264
imp 3569 3571
imp 3568 3572
= 1691 1012
imp 3574 89
all 3575
imp 3576 89
+ 849 364
= 3578 519
+ 3510 127
= 3580 519
imp 3581 204
imp 3579 3582
imp 3577 3583
all 3584
= 1013 984
imp 3586 89
all 3587
imp 3588 89
+ 1311 512
= 3590 690
imp 3591 3526
imp 3589 3592
all 3593
all 3594
spec 3545 112 3556
spec 3595 17 3596
spec 3585 5 3597
spec 3573 1 3598
mp 567 3599 975
mp 570 3600 975
mp 573 3601 975
mp 204 3564 3602
subst 3008 5 1 3603 3010
refl 1
law 3605
subst 3484 1 5 3604 3606
refl 3462
law 3608
subst 3483 5 1 3607 3609
= 1 3497
refl 572
law 3612
subst 3611 572 364 975 3613
subst 3479 572 3462 3610 3614
subst 3478 364 3462 3615 975
mp 3463 3475 3616
mp 3461 975 3617
intro 3618
gen 3619
mp 3460 975 3620
intro 3621
dne 3622
mp 37 975 3623
intro 3624
gen 3625
mp 590 975 3626
intro 3627
dne 3628
intro 3629
mp 598 975 975
intro 3631
intro 3632
mp 600 975 3633
intro 3634
dne 3635
mp 598 3630 3636
intro 3637
mp 287 975 975
intro 3639
intro 3640
mp 600 975 3641
intro 3642
dne 3643
mp 287 3638 3644
intro 3645
mp 601 3646 975
intro 3647
mp 591 975 975
intro 3649
intro 3650
mp 593 975 3651
intro 3652
dne 3653
mp 591 3648 3654
intro 3655
mp 586 975 975
intro 3657
intro 3658
mp 593 975 3659
intro 3660
dne 3661
mp 586 3656 3662
intro 3663
mp 594 3664 975
intro 3665
intro 3666
gen 3667
gen 3668
gen 3669
gen 3670
mp 607 3458 3671
intro 3672
s 3477
+ 3674 1
= 3675 3477
imp 3676 89
all 3677
imp 3678 89
spec 181 569 975
+ 3497 1
= 3681 3477
imp 3682 89
all 3683
imp 3684 89
= 3675 3497
imp 3686 89
all 3687
imp 3688 89
* 848 112
+ 3690 364
s 3691
+ 3692 1
* 848 17
+ 3694 127
= 3693 3695
imp 3696 89
all 3697
imp 3698 89
+ 3695 1
= 3700 5
imp 3701 89
all 3702
imp 3703 89
= 3693 5
imp 3705 89
all 3706
imp 3707 89
imp 3704 3708
imp 3699 3709
* 1012 127
+ 3711 512
s 3712
+ 3713 1
= 3714 17
imp 3715 89
all 3716
imp 3717 89
= 3714 5
imp 3719 89
all 3720
imp 3721 89
imp 108 3722
imp 3718 3723
all 3724
s 569
spec 125 3726 975
spec 3725 572 3727
spec 3710 569 3728
+ 3476 563
+ 3730 1
= 3731 3497
imp 3732 89
all 3733
imp 3734 89
= 3675 3730
imp 3736 89
all 3737
imp 3738 89
+ 3690 848
= 3693 3740
imp 3741 89
all 3742
imp 3743 89
+ 3740 1
= 3745 5
imp 3746 89
all 3747
imp 3748 89
imp 3749 3708
imp 3744 3750
+ 568 561
spec 3725 3752 3727
spec 3751 572 3753
+ 3476 561
+ 3755 1
= 3756 3730
imp 3757 89
all 3758
imp 3759 89
= 3675 3755
imp 3761 89
all 3762
imp 3763 89
+ 3690 563
= 3693 3765
imp 3766 89
all 3767
imp 3768 89
+ 3765 1
= 3770 5
imp 3771 89
all 3772
imp 3773 89
imp 3774 3708
imp 3769 3775
+ 568 283
spec 3725 3777 3727
spec 3776 3752 3778
= 3726 3777
= 3674 1
imp 3781 3708
spec 110 3726 975
spec 3782 3777 3783
= 1 3755
addS 568 112
law 3786
refl 3777
law 3788
subst 3785 3777 3726 3787 3789
mp 3780 3784 3790
mp 3764 3779 3791
+ 3476 1
= 3793 3476
imp 3794 89
all 3795
imp 3796 89
+ 3690 1
= 3798 3690
imp 3799 89
all 3800
imp 3801 89
= 717 5
imp 3803 89
all 3804
imp 3805 89
+ 3690 5
= 3770 3807
imp 3808 89
all 3809
imp 3810 89
imp 3806 3811
imp 3802 3812
+ 3711 1
= 3814 3711
imp 3815 89
all 3816
imp 3817 89
+ 3711 17
+ 3819 1
+ 3711 5
= 3820 3821
imp 3822 89
all 3823
imp 3824 89
imp 108 3825
imp 3818 3826
all 3827
* 984 364
+ 3829 1
= 3830 112
imp 3831 89
all 3832
imp 3833 89
+ 3829 17
+ 3835 1
= 3836 135
imp 3837 89
all 3838
imp 3839 89
imp 108 3840
imp 3834 3841
all 3842
all 3843
spec 144 568 975
spec 3844 568 3845
spec 3828 283 3846
spec 3813 561 3847
spec 92 568 975
mp 3797 3848 3849
mp 567 3850 975
mp 3760 3792 3851
mp 3739 3754 3852
+ 1660 1
= 3854 3497
imp 3855 89
all 3856
imp 3857 89
= 3731 1660
imp 3859 89
all 3860
imp 3861 89
= 3745 3694
imp 3863 89
all 3864
imp 3865 89
+ 3694 1
= 3867 5
imp 3868 89
all 3869
imp 3870 89
imp 3871 3749
imp 3866 3872
+ 3711 1012
+ 3874 1
= 3875 17
imp 3876 89
all 3877
imp 3878 89
= 3875 5
imp 3880 89
all 3881
imp 3882 89
imp 108 3883
imp 3879 3884
all 3885
spec 125 3752 975
spec 3886 571 3887
spec 3873 572 3888
* 563 168
+ 3890 1
= 3891 1660
imp 3892 89
all 3893
imp 3894 89
= 3731 3890
imp 3896 89
all 3897
imp 3898 89
* 848 283
= 3745 3900
imp 3901 89
all 3902
imp 3903 89
+ 3900 1
= 3905 5
imp 3906 89
all 3907
imp 3908 89
imp 3909 3749
imp 3904 3910
* 561 6
spec 3886 3912 3887
spec 3911 571 3913
= 3752 3912
= 3730 1
imp 3916 3749
spec 110 3752 975
spec 3917 3912 3918
= 1 3890
mulS 561 5
law 3921
refl 3912
law 3923
subst 3920 3912 3752 3922 3924
mp 3915 3919 3925
mp 3899 3914 3926
= 717 563
imp 3928 89
all 3929
imp 3930 89
= 1691 848
imp 3932 89
all 3933
imp 3934 89
= 3905 849
imp 3936 89
all 3937
imp 3938 89
imp 2548 3939
imp 3935 3940
= 1013 1012
imp 3942 89
all 3943
imp 3944 89
* 1012 17
+ 3946 1
= 3947 1311
imp 3948 89
all 3949
imp 3950 89
imp 108 3951
imp 3945 3952
all 3953
= 1177 112
imp 3955 89
all 3956
imp 3957 89
* 984 17
+ 3959 1
= 3960 148
imp 3961 89
all 3962
imp 3963 89
imp 108 3964
imp 3958 3965
all 3966
all 3967
spec 157 561 975
spec 3968 561 3969
spec 3954 6 3970
spec 3941 1 3971
spec 92 561 975
mp 3931 3972 3973
mp 186 3974 975
mp 3895 3927 3975
mp 3862 3889 3976
= 572 572
spec 3856 17 975
mp 3978 3979 3613
intro 3980
mp 3858 3977 3981
mp 3735 3853 3982
mp 3689 3729 3983
= 572 569
= 3497 1
imp 3986 3704
spec 110 572 975
spec 3987 569 3988
= 1 3477
refl 569
law 3991
subst 3990 569 364 975 3992
subst 3986 364 569 3993 975
mp 3985 3989 3994
mp 3685 3984 3995
mp 3679 3680 3996
intro 3997
imp 204 89
spec 559 1 975
spec 558 5 4000
mp 3999 4001 975
mp 186 3998 4002
intro 4003
dne 4004
intro 4005
intro 4006
intro 4007
gen 4008
gen 4009
gen 4010
gen 4011
gen 4012
gen 4013
mp 582 3673 4014
intro 4015
imp 3484 89
spec 210 1 975
spec 209 5 4018
imp 272 264
spec 206 5 975
spec 4020 1 4021
mp 200 4022 975
mp 204 4019 4023
imp 2974 121
spec 110 5 975
spec 4025 1 4026
subst 3484 1 5 975 3606
mp 104 4027 4028
mp 108 975 4029
intro 4030
mp 4017 4024 4031
intro 4032
gen 4033
gen 4034
mp 560 4016 4035
intro 4036
+ 5 317
= 4038 127
spec 2799 317 975
* 5 428
+ 17 4041
= 4042 1
= 25 42
spec 15 5 975
spec 4044 317 4045
subst 4043 318 127 3433 4046
mp 4039 4040 4047
intro 4048
mp 2801 975 4049
intro 4050
gen 4051
mp 321 3425 4052
intro 4053
dne 4054
intro 4055
gen 4056
gen 4057
gen 4058
gen 4059
mp 557 4037 4060
intro 4061
= 7 127
imp 4063 89
all 4064
imp 4065 89
* 6 364
s 4067
* 4068 1
* 2629 17
s 4070
= 4069 4071
imp 4072 89
all 4073
imp 4074 89
imp 4066 4075
all 4076
imp 4077 89
all 4078
imp 204 368
imp 229 4080
all 4081
* 6 512
s 4083
* 4084 1
* 2321 17
s 4086
= 4085 4087
imp 4088 89
all 4089
imp 4090 89
imp 423 4091
all 4092
imp 4093 89
all 4094
imp 4095 89
imp 4082 4096
imp 359 4097
spec 442 17 975
spec 4098 5 4099
mp 493 4100 975
mp 500 4101 975
+ 2634 112
= 5 4103
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
imp 3288 4108
imp 4109 89
imp 699 2203
imp 683 4111
all 4112
all 4113
imp 4114 89
imp 4110 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
s 3427
* 427 364
+ 4122 17
* 4121 4123
+ 364 4124
= 4125 462
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 460 4130
imp 4131 89
* 2664 112
s 4133
* 2663 519
+ 4135 127
* 4134 4136
+ 519 4137
= 4138 521
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
imp 518 4143
imp 4144 89
imp 528 4145
imp 511 4146
all 4147
all 4148
imp 4149 89
imp 4132 4150
imp 4151 89
s 308
* 302 127
+ 4154 5
* 4153 4155
+ 127 4156
spec 4118 4157 975
= 25 427
imp 4159 89
all 4160
imp 4161 89
imp 121 2983
spec 175 5 975
spec 4163 302 4164
= 128 427
imp 4166 89
all 4167
imp 4168 89
= 25 127
imp 4170 89
all 4171
imp 4172 89
= 113 364
imp 4174 89
all 4175
imp 4176 89
imp 1949 121
imp 4177 4178
= 128 17
imp 4180 89
all 4181
imp 4182 89
imp 108 635
imp 4183 4184
all 4185
spec 125 5 975
spec 4186 112 4187
spec 4179 302 4188
mp 4173 4189 975
* 51 127
+ 4191 1
= 4192 427
imp 4193 89
all 4194
imp 4195 89
= 128 4191
imp 4197 89
all 4198
imp 4199 89
* 51 364
= 1535 4201
imp 4202 89
all 4203
imp 4204 89
+ 4201 1
= 4206 5
imp 4207 89
all 4208
imp 4209 89
imp 4210 1949
imp 4205 4211
= 1019 17
imp 4213 89
all 4214
imp 4215 89
imp 108 1960
imp 4216 4217
all 4218
* 51 112
spec 125 112 975
spec 4219 4220 4221
spec 4212 302 4222
= 112 4220
imp 3081 1949
spec 110 112 975
spec 4225 4220 4226
= 1 4191
spec 56 112 975
refl 4220
law 4230
subst 4228 4220 112 4229 4231
mp 4224 4227 4232
mp 4200 4223 4233
= 128 127
imp 4235 89
all 4236
imp 4237 89
= 216 283
imp 4239 89
all 4240
imp 4241 89
= 216 561
imp 4243 89
all 4244
imp 4245 89
= 4206 568
imp 4247 89
all 4248
imp 4249 89
imp 1949 4250
imp 4246 4251
= 216 563
imp 4253 89
all 4254
imp 4255 89
* 51 17
+ 4257 1
= 4258 1660
imp 4259 89
all 4260
imp 4261 89
imp 108 4262
imp 4256 4263
all 4264
= 4258 148
imp 4266 89
all 4267
imp 4268 89
imp 108 4269
imp 493 4270
all 4271
all 4272
spec 157 51 975
spec 4273 168 4274
spec 4265 112 4275
spec 4252 112 4276
spec 220 17 975
mp 4242 4277 4278
spec 92 112 975
mp 4238 4279 4280
mp 4196 4234 4281
mp 4169 4190 4282
mp 4162 4165 4283
mp 460 975 4284
* 1 4155
+ 4286 127
* 4287 303
+ 4288 5
= 4157 4289
spec 4127 4287 975
s 470
* 4292 4123
+ 364 4293
* 1 4123
+ 4295 364
* 4296 428
+ 4297 17
= 4294 4298
s 3289
* 2628 512
+ 4301 5
* 4300 4302
+ 512 4303
* 1 4302
+ 4305 512
* 4306 2629
+ 4307 5
= 4304 4308
all 4309
s 3312
* 2663 17
+ 4312 5
* 4311 4313
+ 17 4314
* 1 4313
+ 4316 17
* 4317 2664
+ 4318 5
= 4315 4319
all 4320
all 4321
spec 455 302 975
spec 4322 127 4323
spec 4310 5 4324
spec 4299 1 4325
mp 4290 4291 4326
intro 4327
mp 4129 4285 4328
intro 4329
mp 4132 975 4330
= 3367 4137
imp 4332 89
all 4333
imp 4334 89
= 690 2723
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
imp 2721 4340
imp 4341 89
* 2717 1
= 4343 5
imp 4344 89
all 4345
imp 4346 89
+ 690 5
= 4348 2723
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 2721 4353
imp 4354 89
imp 4347 4355
imp 4342 4356
+ 4301 112
* 4071 4358
* 561 690
s 4360
= 169 4361
imp 4362 89
all 4363
imp 4364 89
* 1 4361
+ 4366 17
= 930 4367
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
imp 4365 4372
imp 4373 89
* 4361 1
= 4375 5
imp 4376 89
all 4377
imp 4378 89
+ 930 5
= 4380 4367
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
imp 4365 4385
imp 4386 89
imp 4379 4387
imp 4374 4388
all 4389
= 169 2358
imp 4391 89
all 4392
imp 4393 89
+ 2363 17
= 812 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4394 4400
imp 4401 89
* 2358 1
= 4403 5
imp 4404 89
all 4405
imp 4406 89
+ 812 5
= 4408 4395
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
imp 4394 4413
imp 4414 89
imp 4407 4415
imp 4402 4416
all 4417
all 4418
= 775 462
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
imp 460 4424
imp 4425 89
+ 775 5
= 4427 462
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 460 4432
imp 4433 89
imp 474 4434
imp 4426 4435
all 4436
all 4437
all 4438
spec 488 512 975
spec 4439 364 4440
spec 4419 5 4441
spec 4390 1 4442
spec 4357 4359 4443
mp 528 4444 975
= 3367 4134
imp 4446 89
all 4447
imp 4448 89
* 848 519
s 4450
* 4451 127
s 4452
= 4343 4453
imp 4454 89
all 4455
imp 4456 89
* 4453 5
= 4343 4458
imp 4459 89
all 4460
imp 4461 89
imp 4457 4462
= 4375 17
imp 4464 89
all 4465
imp 4466 89
= 4375 69
imp 4468 89
all 4469
imp 4470 89
imp 4467 4471
all 4472
spec 249 4068 975
spec 4473 4071 4474
spec 4463 4358 4475
= 7 512
imp 4477 89
all 4478
imp 4479 89
* 6 519
s 4481
* 4482 1
= 4483 4453
imp 4484 89
all 4485
imp 4486 89
imp 4480 4487
spec 4488 5 975
mp 511 4489 975
mp 4449 4476 4490
mp 4335 4445 4491
intro 4492
intro 4493
gen 4494
gen 4495
mp 4149 4331 4496
intro 4497
mp 4152 4158 4498
intro 4499
mp 4120 975 4500
intro 4501
gen 4502
mp 4079 4102 4503
intro 4504
dne 4505
intro 4506
intro 4507
intro 4508
gen 4509
gen 4510
gen 4511
gen 4512
mp 552 4062 4513
intro 4514
mp 460 975 975
intro 4516
intro 4517
mp 468 975 4518
intro 4519
dne 4520
mp 460 975 4521
mp 466 975 975
intro 4523
intro 4524
mp 468 975 4525
intro 4526
dne 4527
+ 512 17
= 4529 4103
imp 4530 89
all 4531
imp 4532 89
= 3289 17
imp 4534 89
all 4535
+ 2669 127
= 728 4537
imp 4538 89
all 4539
imp 4540 89
* 8 2629
+ 4542 112
= 4529 4543
spec 4539 8 975
* 18 2664
+ 4546 127
= 2257 4547
* 5 2629
+ 4549 112
= 1 519
refl 512
law 4552
subst 4551 512 4550 975 4553
* 17 2664
+ 4555 127
+ 4556 1
= 4557 4547
= 1 112
* 2664 5
= 1 4560
refl 3289
law 4562
subst 4561 3289 17 975 4563
refl 17
law 4565
subst 4559 17 3289 4564 4566
+ 4556 4560
= 4568 1
* 1 1274
* 1 364
* 5 1274
* 5 364
+ 4573 112
+ 4572 4574
+ 5 4575
+ 4571 4576
+ 4570 4577
+ 1 4578
= 1 4547
= 4547 1
+ 4572 4573
+ 5 4582
+ 4571 4583
+ 4570 4584
+ 1 4585
+ 4586 112
* 364 512
* 5 4588
* 5 512
* 17 4588
* 17 512
+ 4591 4592
+ 17 4593
+ 4590 4594
+ 4589 4595
+ 5 4596
+ 4597 127
= 4598 1
+ 4585 112
+ 1 4600
+ 4596 127
+ 5 4602
= 4603 8
= 4602 1
+ 4584 112
+ 4570 4606
+ 4595 127
+ 4589 4608
+ 4589 1
= 4609 4610
= 4608 1
+ 4583 112
+ 4571 4613
+ 4594 127
+ 4590 4615
+ 4590 1
= 4616 4617
= 4615 1
+ 4582 112
+ 5 4620
+ 4593 127
+ 17 4622
= 4623 25
+ 4593 1
+ 4592 1
+ 4591 4626
= 4625 4627
* 512 519
* 112 4629
+ 4630 5
+ 4631 1
+ 4630 8
= 4632 4633
all 4634
spec 23 4572 975
spec 4635 4573 4636
spec 4628 112 4637
refl 4621
law 4639
subst 4624 4620 4575 4638 4640
+ 4594 1
+ 17 4625
= 4642 4643
+ 112 8
= 159 4645
all 4646
spec 23 5 975
spec 4647 4582 4648
spec 4644 112 4649
subst 4619 4621 4576 4641 4650
refl 4614
law 4652
subst 4618 4613 4576 4651 4653
+ 4595 1
+ 4590 4642
= 4655 4656
* 17 519
+ 4658 5
+ 4659 1
+ 4658 8
= 4660 4661
all 4662
spec 23 4571 975
spec 4663 4583 4664
spec 4657 112 4665
subst 4612 4614 4577 4654 4666
refl 4607
law 4668
subst 4611 4606 4577 4667 4669
+ 4596 1
+ 4589 4655
= 4671 4672
* 17 4629
+ 4674 5
+ 4675 1
+ 4674 8
= 4676 4677
all 4678
spec 23 4570 975
spec 4679 4584 4680
spec 4673 112 4681
subst 4605 4607 4578 4670 4682
refl 4601
law 4684
subst 4604 4600 4578 4683 4685
+ 4597 1
+ 5 4671
= 4687 4688
spec 23 1 975
spec 22 4585 4690
spec 4689 112 4691
subst 4599 4601 4579 4686 4692
= 4547 3464
= 4546 1
+ 1274 364
+ 51 4696
* 13 4697
+ 5 17
+ 4588 512
+ 51 4700
* 4699 4701
= 4702 1
+ 4570 4571
+ 1 4704
+ 4705 4583
+ 4589 4590
+ 5 4707
+ 4708 4594
= 4709 1
+ 4704 4583
+ 1 4711
+ 4707 4594
+ 5 4713
= 4714 8
+ 4707 1
+ 4589 4617
= 4716 4717
spec 4679 4571 4680
spec 4718 4583 4719
refl 4712
law 4721
subst 4715 4711 4585 4720 4722
+ 4708 1
+ 5 4716
= 4724 4725
spec 22 4704 4690
spec 4726 4583 4727
subst 4710 4712 4586 4723 4728
* 1 4697
* 5 4697
+ 4730 4731
* 5 4701
* 17 4701
+ 4733 4734
= 4735 1
+ 4705 4731
+ 4708 4734
= 4738 4724
= 4734 1
* 5 51
* 5 4696
+ 4741 4742
* 17 51
* 17 4700
+ 4744 4745
= 4746 1
+ 5 4742
+ 17 4745
= 4749 25
+ 4588 1
* 17 4751
+ 4591 70
= 4752 4753
* 112 8
+ 148 238
= 4755 4756
all 4757
spec 74 5 975
spec 4758 1274 4759
spec 4754 364 4760
refl 4748
law 4762
subst 4750 4742 4582 4761 4763
+ 1 4745
= 4746 4765
spec 53 5 975
refl 4743
law 4768
subst 4766 4741 5 4767 4769
subst 4747 4748 4583 4764 4770
* 17 216
+ 4744 70
= 4772 4773
spec 4758 51 4759
spec 4774 4696 4775
subst 4740 4743 4583 4771 4776
refl 4737
law 4778
subst 4739 4731 4583 4777 4779
+ 1 4734
= 4735 4781
= 4733 1
* 1 4696
+ 52 4784
* 5 4700
+ 4741 4786
= 4787 1
+ 1 4784
+ 5 4786
= 4790 8
* 5 4751
+ 4589 59
= 4792 4793
spec 74 1 975
spec 73 1274 4795
spec 4794 364 4796
refl 4789
law 4798
subst 4791 4784 4704 4797 4799
+ 1 4786
= 4787 4801
spec 53 1 975
refl 4785
law 4804
subst 4802 52 1 4803 4805
subst 4788 4789 4705 4800 4806
* 5 216
+ 4741 59
= 4808 4809
spec 73 51 4795
spec 4810 4696 4811
subst 4783 4785 4705 4807 4812
refl 4732
law 4814
subst 4782 4730 4705 4813 4815
subst 4736 4737 4706 4780 4816
* 4699 1
+ 59 70
= 4818 4819
spec 80 1 975
spec 79 5 4821
spec 4820 4697 4822
subst 4703 4732 4706 4817 4823
subst 4703 4706 4586 4729 4824
* 13 2629
* 4699 2664
= 4827 4818
= 2664 1
+ 4696 51
+ 4700 51
= 4831 1
+ 51 364
+ 1274 4833
+ 4588 216
+ 51 4751
= 4835 4836
+ 4629 8
+ 4629 1
+ 5 4839
= 4838 4840
all 4841
spec 34 1274 975
spec 4842 51 4843
spec 4837 364 4844
+ 364 51
+ 1274 4846
+ 512 51
+ 4588 4848
= 4849 4751
+ 1 512
= 1019 4851
spec 15 364 975
spec 4852 51 4853
refl 4847
law 4855
subst 4850 4846 4833 4854 4856
+ 4700 1
+ 4588 1019
= 4858 4859
+ 4629 5
+ 4861 1
= 4862 4838
all 4863
spec 23 1274 975
spec 4864 364 4865
spec 4860 51 4866
subst 4832 4847 4834 4857 4867
subst 4832 4834 4697 4845 4868
s 4696
= 1 4831
+ 4696 0
s 4872
+ 4700 0
s 4874
= 4875 193
add0 4696
law 4877
refl 4873
law 4879
subst 4876 4872 4696 4878 4880
addS 4696 0
law 4882
subst 4832 4873 4870 4881 4883
refl 4830
law 4885
subst 4871 4830 4870 4884 4886
= 2664 193
= 2663 1
+ 51 127
* 4890 364
* 4833 512
= 4892 1
+ 364 1274
spec 4852 1274 4853
+ 4201 1274
* 51 512
+ 4897 4588
+ 1 4588
= 4898 4899
spec 56 364 975
refl 4896
law 4902
subst 4900 4201 364 4901 4903
* 4833 1
* 364 1
+ 55 4906
= 4905 4907
+ 51 5
* 4909 1
+ 55 59
= 4910 4911
all 4912
spec 80 51 975
spec 4913 127 4914
spec 4908 364 4915
subst 4893 4896 4894 4904 4916
subst 4893 4894 4696 4895 4917
* 1 512
= 2663 4919
= 563 1
+ 127 51
= 1535 3468
spec 15 127 975
spec 4923 51 4924
= 1 4846
= 4846 1
+ 127 0
s 4928
+ 364 0
s 4930
= 4931 193
add0 127
law 4933
refl 4929
law 4935
subst 4932 4928 127 4934 4936
addS 127 0
law 4938
subst 4927 4929 561 4937 4939
refl 4922
law 4941
subst 4926 4922 561 4940 4942
subst 4921 4922 4890 4925 4943
refl 2628
law 4945
subst 4920 561 4890 4944 4946
subst 4889 4891 4696 4918 4947
refl 2629
law 4949
subst 4888 2628 4696 4948 4950
subst 4829 4870 4830 4887 4951
subst 4829 4830 4697 4869 4952
refl 4826
law 4954
subst 4828 2629 4697 4953 4955
= 4546 2669
spec 4044 1 4045
refl 4542
law 4959
subst 4957 8 13 4958 4960
subst 4695 4826 4698 4956 4961
subst 4695 4698 4586 4825 4962
refl 4543
law 4964
subst 4694 4542 4586 4963 4965
subst 4581 4587 4579 4693 4966
subst 4580 4543 4579 4967 4965
+ 4576 4705
+ 4592 127
+ 4591 4970
+ 17 4971
+ 4972 4708
= 4973 1
+ 4571 4575
+ 4570 4975
+ 1 4976
+ 5 4977
+ 4590 4971
+ 4589 4979
+ 5 4980
+ 17 4981
= 4982 1
+ 5 4976
+ 1 4984
+ 17 4980
+ 5 4986
= 4987 8
= 4986 1
+ 5 4975
+ 4570 4990
+ 17 4979
+ 4589 4992
= 4993 4610
+ 17 4617
+ 4590 25
= 4995 4996
+ 5 113
= 4645 4998
all 4999
spec 34 5 975
spec 5000 4571 5001
spec 4997 4575 5002
refl 4991
law 5004
subst 4994 4990 4577 5003 5005
+ 17 4610
+ 4589 25
= 5007 5008
spec 5000 4570 5001
spec 5009 4975 5010
subst 4989 4991 4578 5006 5011
refl 4985
law 5013
subst 4988 4984 4578 5012 5014
spec 5000 1 5001
spec 32 4976 5016
subst 4983 4985 4579 5015 5017
+ 4575 4705
+ 5 5019
+ 4971 4708
+ 17 5021
= 5022 25
= 5021 1
+ 4571 4574
+ 4570 5025
+ 1 5026
+ 4572 5027
+ 4590 4970
+ 4589 5029
+ 5 5030
+ 4591 5031
= 5032 1
+ 4572 5026
+ 1 5034
+ 4591 5030
+ 5 5036
= 5037 8
= 5036 1
+ 4572 5025
+ 4570 5040
+ 4591 5029
+ 4589 5042
= 5043 4610
+ 4591 4617
+ 4591 1
+ 4590 5046
= 5045 5047
+ 4630 1
+ 5 5049
= 4633 5050
all 5051
spec 34 4572 975
spec 5052 4571 5053
spec 5048 4574 5054
refl 5041
law 5056
subst 5044 5040 4975 5055 5057
+ 4591 4610
+ 4589 5046
= 5059 5060
spec 5052 4570 5053
spec 5061 5025 5062
subst 5039 5041 4976 5058 5063
refl 5035
law 5065
subst 5038 5034 4976 5064 5066
+ 4591 8
+ 5 5046
= 5068 5069
spec 5052 1 5053
spec 5070 5026 5071
subst 5033 5035 4977 5067 5072
+ 4574 4705
+ 4572 5074
+ 4970 4708
+ 4591 5076
= 5077 5046
= 5076 1
+ 4571 112
+ 4570 5080
+ 1 5081
+ 4573 5082
+ 4590 127
+ 4589 5084
+ 5 5085
+ 4592 5086
= 5087 1
+ 4573 5081
+ 1 5089
+ 4592 5085
+ 5 5091
= 5092 8
= 5091 1
+ 4573 5080
+ 4570 5095
+ 4592 5084
+ 4589 5097
= 5098 4610
+ 4592 4617
+ 4590 4626
= 5100 5101
* 112 519
+ 5103 8
+ 5103 1
+ 5 5105
= 5104 5106
all 5107
spec 34 4573 975
spec 5108 4571 5109
spec 5102 112 5110
refl 5096
law 5112
subst 5099 5095 5025 5111 5113
+ 4592 4610
+ 4589 4626
= 5115 5116
spec 5108 4570 5109
spec 5117 5080 5118
subst 5094 5096 5026 5114 5119
refl 5090
law 5121
subst 5093 5089 5026 5120 5122
+ 4592 8
+ 5 4626
= 5124 5125
spec 5108 1 5109
spec 5126 5081 5127
subst 5088 5090 5027 5123 5128
+ 112 4705
+ 4573 5130
+ 127 4708
+ 4592 5132
= 5133 4626
= 5132 1
+ 112 4704
+ 1 5136
+ 127 4707
+ 5 5138
= 5139 8
= 5138 1
+ 112 4571
+ 4570 5142
+ 127 4590
+ 4589 5144
= 5145 4610
= 128 3464
spec 15 112 975
spec 5147 4571 5148
refl 5143
law 5150
subst 5146 5142 5080 5149 5151
+ 127 4610
+ 4589 128
= 5153 5154
+ 364 8
+ 5 1535
= 5156 5157
all 5158
spec 34 112 975
spec 5159 4570 5160
spec 5155 4571 5161
subst 5141 5143 5081 5152 5162
refl 5137
law 5164
subst 5140 5136 5081 5163 5165
+ 127 8
+ 5 128
= 5167 5168
spec 5159 1 5160
spec 5169 4704 5170
subst 5135 5137 5082 5166 5171
refl 5131
law 5173
subst 5134 5130 5082 5172 5174
+ 4970 1
+ 4592 128
= 5176 5177
+ 5103 5
+ 5179 1
= 5180 5104
all 5181
spec 23 4573 975
spec 5182 112 5183
spec 5178 4705 5184
subst 5079 5131 5083 5175 5185
subst 5079 5083 5027 5129 5186
refl 5075
law 5188
subst 5078 5074 5027 5187 5189
+ 4971 1
+ 4591 5176
= 5191 5192
spec 4635 4574 4636
spec 5193 4705 5194
subst 5024 5075 5028 5190 5195
subst 5024 5028 4977 5073 5196
refl 5020
law 5198
subst 5023 5019 4977 5197 5199
+ 4972 1
+ 17 5191
= 5201 5202
spec 4647 4575 4648
spec 5203 4705 5204
subst 4974 5020 4978 5200 5205
subst 4974 4978 4579 5018 5206
+ 4576 3289
+ 4972 4560
= 5209 5201
= 4560 1
* 4697 1
* 4701 5
= 5213 1
* 4696 1
+ 55 5215
* 4700 5
+ 732 5217
= 5218 1
+ 1 5215
+ 5 5217
= 5221 8
= 5217 1
* 1274 1
+ 5224 4906
* 4588 5
* 512 5
+ 5226 5227
= 5228 1
+ 4570 4906
+ 4589 5227
= 5231 4610
* 512 1
= 5233 4919
spec 66 364 975
spec 5234 1 5235
refl 5230
law 5237
subst 5232 4906 4571 5236 5238
+ 1 5227
= 5228 5240
= 5226 1
* 127 4571
* 364 4590
= 5244 1
* 1 127
* 5246 364
* 4573 1
* 5 4906
= 5248 5249
spec 86 1 975
spec 85 127 5251
spec 5250 364 5252
* 127 1
* 5254 364
* 364 5
* 5256 512
= 5257 4919
= 4906 4571
spec 66 127 975
spec 5259 1 5260
refl 5255
law 5262
subst 5258 5254 5246 5261 5263
= 1 5257
* 5256 1
* 364 59
= 5266 5267
* 5227 1
* 512 59
= 5269 5270
all 5271
spec 86 127 975
spec 5272 1 5273
spec 5268 364 5274
subst 5265 5255 5243 5275 5263
subst 5245 5255 5247 5264 5276
subst 5245 5247 4570 5253 5277
* 127 4906
* 364 5227
= 5280 4906
refl 5279
law 5282
subst 5281 4906 4571 5236 5283
* 4588 1
* 364 5233
= 5285 5286
spec 5272 364 5273
spec 5287 1 5288
subst 5242 5279 5243 5284 5289
subst 5242 5243 4570 5278 5290
refl 5225
law 5292
subst 5241 5224 4570 5291 5293
subst 5229 5230 4704 5239 5294
* 4700 1
+ 5285 5233
= 5296 5297
* 4861 1
* 4629 1
+ 5300 59
= 5299 5301
all 5302
spec 80 1274 975
spec 5303 364 5304
spec 5298 1 5305
subst 5223 5225 4704 5295 5306
refl 5220
law 5308
subst 5222 5215 4704 5307 5309
+ 1 5217
= 5218 5311
spec 56 1 975
refl 5216
law 5314
subst 5312 55 1 5313 5315
subst 5219 5220 4705 5310 5316
* 4701 1
+ 55 5296
= 5318 5319
spec 4913 4696 4914
spec 5320 1 5321
subst 5214 5216 4705 5317 5322
= 4560 64
subst 5324 2629 4697 4953 4563
subst 5211 5212 4705 5323 5325
refl 5208
law 5327
subst 5210 3289 4705 5326 5328
+ 1 4560
= 4568 5330
= 4556 1
= 4556 3464
= 4555 1
= 4555 70
refl 4549
law 5336
subst 5335 2629 4697 4953 5337
subst 5334 4731 4583 4777 5338
refl 4550
law 5340
subst 5333 4549 4583 5339 5341
subst 5332 4613 4576 4651 5342
+ 4550 3289
refl 5344
law 5345
subst 5331 4550 4576 5343 5346
subst 4569 5208 4969 5329 5347
subst 4569 4969 4579 5207 5348
subst 4569 4579 4543 4968 5349
subst 4558 3289 17 4567 5350
subst 4548 4550 512 4554 5351
mp 4544 4545 5352
intro 5353
mp 4541 975 5354
intro 5355
gen 5356
mp 4536 975 5357
intro 5358
dne 5359
mp 4533 975 5360
intro 5361
gen 5362
mp 465 4528 5363
intro 5364
dne 5365
mp 479 4522 5366
intro 5367
intro 5368
intro 5369
gen 5370
gen 5371
gen 5372
gen 5373
gen 5374
mp 489 4515 5375
intro 5376
* 127 112
+ 5378 17
* 666 5379
+ 112 5380
= 5381 1
* 5 112
* 1 5383
* 1 961
* 112 112
* 17 5386
* 1 5387
+ 17 961
+ 5 5389
+ 5388 5390
+ 5385 5391
+ 5384 5392
+ 64 5393
* 5 5379
+ 5395 112
* 5396 561
+ 5397 17
= 1 5398
= 5398 1
+ 5388 5389
+ 5385 5401
+ 5384 5402
+ 64 5403
+ 5404 5
* 17 127
* 5 5406
* 5 1128
* 127 127
* 112 5409
* 5 5410
+ 112 1128
+ 5411 5412
+ 5408 5413
+ 5407 5414
+ 1501 5415
+ 5416 17
= 5417 1
+ 5403 5
+ 64 5419
+ 5415 17
+ 1501 5421
+ 1501 1
= 5422 5423
= 5421 1
+ 5402 5
+ 5384 5426
+ 5414 17
+ 5407 5428
+ 5407 1
= 5429 5430
= 5428 1
+ 5401 5
+ 5385 5433
+ 5413 17
+ 5408 5435
+ 5408 1
= 5436 5437
= 5435 1
+ 5389 5
+ 5388 5440
+ 5412 17
+ 5411 5442
+ 5411 1
= 5443 5444
= 5442 1
+ 5 961
+ 17 5447
+ 112 25
+ 17 113
= 5449 5450
all 5169
spec 34 17 975
spec 5452 5 5453
spec 5451 961 5454
+ 961 5
+ 17 5456
+ 1128 17
+ 112 5458
= 5459 113
+ 1 1128
= 1338 5461
spec 15 961 975
spec 5462 5 5463
refl 5457
law 5465
subst 5460 5456 5447 5464 5466
+ 5412 1
+ 112 1338
= 5468 5469
+ 2047 1
= 5471 5167
all 5472
spec 23 17 975
spec 5473 961 5474
spec 5470 5 5475
subst 5446 5457 5448 5467 5476
subst 5446 5448 5390 5455 5477
refl 5441
law 5479
subst 5445 5440 5390 5478 5480
+ 5413 1
+ 5411 5468
= 5482 5483
* 364 364
* 127 5485
* 17 5486
+ 5487 5
+ 5488 1
+ 5487 8
= 5489 5490
all 5491
spec 23 5388 975
spec 5492 5389 5493
spec 5484 5 5494
subst 5439 5441 5391 5481 5495
refl 5434
law 5497
subst 5438 5433 5391 5496 5498
+ 5414 1
+ 5408 5482
= 5500 5501
* 17 1274
+ 5503 5
+ 5504 1
+ 5503 8
= 5505 5506
all 5507
spec 23 5385 975
spec 5508 5401 5509
spec 5502 5 5510
subst 5432 5434 5392 5499 5511
refl 5427
law 5513
subst 5431 5426 5392 5512 5514
+ 5415 1
+ 5407 5500
= 5516 5517
* 112 364
* 17 5519
+ 5520 5
+ 5521 1
+ 5520 8
= 5522 5523
all 5524
spec 23 5384 975
spec 5525 5402 5526
spec 5518 5 5527
subst 5425 5427 5393 5515 5528
refl 5420
law 5530
subst 5424 5419 5393 5529 5531
+ 5416 1
+ 1501 5516
= 5533 5534
+ 5456 1
+ 961 8
= 5536 5537
all 5538
spec 23 64 975
spec 5539 5403 5540
spec 5535 5 5541
subst 5418 5420 5394 5532 5542
= 5398 42
= 5397 1
+ 5385 17
+ 64 5546
+ 51 112
* 5547 5548
+ 5408 112
+ 1501 5550
* 5551 4890
= 5552 1
+ 64 5384
+ 5554 5402
+ 1501 5407
+ 5556 1
+ 1501 5430
= 5557 5558
spec 5539 5384 5540
spec 5559 5402 5560
* 64 5548
* 5546 5548
+ 5562 5563
* 1501 4890
* 5550 4890
+ 5565 5566
= 5567 1
+ 5554 5563
+ 5556 5566
= 5570 5557
= 5566 1
+ 5385 5388
+ 5573 5389
+ 5408 5411
+ 5575 1
+ 5408 5444
= 5576 5577
spec 5508 5388 5509
spec 5578 5389 5579
* 5385 5548
* 17 5548
+ 5581 5582
* 5408 4890
* 112 4890
+ 5584 5585
= 5586 1
+ 5573 5582
+ 5575 5585
= 5589 5576
= 5585 1
+ 4744 961
* 112 51
+ 5593 1128
= 5594 5461
spec 53 17 975
refl 5592
law 5597
subst 5595 4744 17 5596 5598
* 112 216
+ 5593 238
= 5600 5601
* 127 8
* 127 5
+ 5604 5254
= 5603 5605
all 5606
spec 74 17 975
spec 5607 51 5608
spec 5602 112 5609
subst 5591 5592 5389 5599 5610
refl 5588
law 5612
subst 5590 5582 5389 5611 5613
+ 1 5585
= 5586 5615
= 5584 1
* 5385 51
* 5385 112
+ 5618 5619
* 5408 51
* 5408 127
+ 5621 5622
= 5623 1
+ 5385 5619
+ 5408 5622
= 5626 5437
= 5622 1
* 961 112
* 1 5629
* 1128 127
* 5 5631
= 5632 59
* 1128 1
* 112 5254
= 5634 5635
* 5604 1
* 127 59
= 5637 5638
all 5639
spec 86 17 975
spec 5640 112 5641
spec 5636 112 5642
refl 5630
law 5644
subst 5633 5629 5387 5643 5645
* 5408 1
* 5 5634
= 5647 5648
spec 85 961 5251
spec 5649 112 5650
subst 5628 5630 5388 5646 5651
refl 5625
law 5653
subst 5627 5619 5388 5652 5654
+ 1 5622
= 5623 5656
spec 53 5385 975
refl 5620
law 5659
subst 5657 5618 5385 5658 5660
subst 5624 5625 5573 5655 5661
* 5408 216
+ 5621 5647
= 5663 5664
* 5503 8
* 5503 5
* 5503 1
+ 5667 5668
= 5666 5669
all 5670
spec 74 5385 975
spec 5671 51 5672
spec 5665 112 5673
subst 5617 5620 5573 5662 5674
refl 5583
law 5676
subst 5616 5581 5573 5675 5677
subst 5587 5588 5574 5614 5678
* 5550 1
+ 5647 238
= 5680 5681
* 5504 1
+ 5668 59
= 5683 5684
all 5685
spec 80 5385 975
spec 5686 17 5687
spec 5682 5548 5688
subst 5572 5583 5574 5679 5689
subst 5572 5574 5402 5580 5690
refl 5569
law 5692
subst 5571 5563 5402 5691 5693
+ 1 5566
= 5567 5695
= 5565 1
* 64 51
* 64 112
+ 5698 5699
* 1501 51
* 1501 127
+ 5701 5702
= 5703 1
+ 64 5699
+ 1501 5702
= 5706 5423
* 1501 1
* 5 70
= 5708 5709
spec 85 5 5251
spec 5710 112 5711
refl 5705
law 5713
subst 5707 5699 5384 5712 5714
+ 1 5702
= 5703 5716
spec 53 64 975
refl 5700
law 5719
subst 5717 5698 64 5718 5720
subst 5704 5705 5554 5715 5721
* 1501 216
+ 5701 5708
= 5723 5724
* 961 8
* 961 5
* 961 1
+ 5727 5728
= 5726 5729
all 5730
spec 74 64 975
spec 5731 51 5732
spec 5725 112 5733
subst 5697 5700 5554 5722 5734
refl 5564
law 5736
subst 5696 5562 5554 5735 5737
subst 5568 5569 5555 5694 5738
* 5551 1
+ 5708 5680
= 5740 5741
* 5456 1
+ 5728 59
= 5743 5744
all 5745
spec 80 64 975
spec 5746 5546 5747
spec 5742 5548 5748
subst 5553 5564 5555 5739 5749
subst 5553 5555 5404 5561 5750
* 5547 283
* 5551 561
= 5753 5740
= 561 1
+ 112 51
spec 5147 51 5148
= 1 4922
= 4922 1
+ 112 0
s 5760
= 4929 193
add0 112
law 5763
refl 5761
law 5765
subst 5762 5760 112 5764 5766
addS 112 0
law 5768
subst 5759 5761 283 5767 5769
refl 5756
law 5771
subst 5758 5756 283 5770 5772
subst 5755 5756 5548 5757 5773
refl 5752
law 5775
subst 5754 283 5548 5774 5776
* 1 561
= 5397 5778
= 5396 1
+ 64 5385
+ 5781 17
+ 1501 5408
+ 5783 1
+ 1501 5437
= 5784 5785
spec 5539 5385 5540
spec 5786 17 5787
= 5396 2257
= 5395 1
* 1 5447
* 5 25
+ 1501 59
= 5792 5793
spec 73 5 4795
spec 5794 961 5795
= 5395 59
= 5379 1
= 5379 42
= 5254 5246
spec 66 112 975
spec 5800 17 5801
refl 445
law 5803
subst 5799 348 961 5802 5804
subst 5798 5456 5447 5464 5805
refl 448
law 5807
subst 5797 445 5447 5806 5808
subst 5790 5791 5781 5796 5809
refl 449
law 5811
subst 5789 448 5781 5810 5812
subst 5780 5782 5547 5788 5813
refl 450
law 5815
subst 5779 449 5547 5814 5816
subst 5545 5752 5549 5777 5817
subst 5545 5549 5404 5751 5818
refl 451
law 5820
subst 5544 450 5404 5819 5821
subst 5400 5405 5394 5543 5822
subst 5399 451 5394 5823 5821
+ 5388 5447
+ 5385 5825
+ 5384 5826
+ 64 5827
+ 17 5828
+ 17 1128
+ 5411 5830
+ 5408 5831
+ 5407 5832
+ 1501 5833
+ 112 5834
= 5835 1
+ 17 5827
+ 64 5837
+ 112 5833
+ 1501 5839
= 5840 5423
= 5839 1
+ 17 5826
+ 5384 5843
+ 112 5832
+ 5407 5845
= 5846 5430
= 5845 1
+ 17 5825
+ 5385 5849
+ 112 5831
+ 5408 5851
= 5852 5437
= 5851 1
+ 5388 5448
+ 112 5830
+ 5411 5856
= 5857 5444
refl 5855
law 5859
subst 5858 5448 5390 5455 5860
+ 112 5444
+ 5411 113
= 5862 5863
spec 5452 5388 5453
spec 5864 5447 5865
subst 5854 5855 5391 5861 5866
refl 5850
law 5868
subst 5853 5849 5391 5867 5869
+ 112 5437
+ 5408 113
= 5871 5872
spec 5452 5385 5453
spec 5873 5825 5874
subst 5848 5850 5392 5870 5875
refl 5844
law 5877
subst 5847 5843 5392 5876 5878
+ 112 5430
+ 5407 113
= 5880 5881
spec 5452 5384 5453
spec 5882 5826 5883
subst 5842 5844 5393 5879 5884
refl 5838
law 5886
subst 5841 5837 5393 5885 5887
+ 112 5423
+ 1501 113
= 5889 5890
spec 5452 64 5453
spec 5891 5827 5892
subst 5836 5838 5394 5888 5893
= 5381 113
= 5380 1
* 1 112
+ 1 5897
+ 51 5898
* 5899 5447
* 5 127
+ 5 5901
+ 51 5902
* 5903 5830
= 5904 1
+ 5384 5573
+ 64 5906
+ 5447 5907
+ 5407 5575
+ 1501 5909
+ 5830 5910
= 5911 1
+ 5388 961
+ 5385 5913
+ 5384 5914
+ 64 5915
+ 5 5916
+ 5411 1128
+ 5408 5918
+ 5407 5919
+ 1501 5920
+ 17 5921
= 5922 1
+ 5 5915
+ 64 5924
+ 17 5920
+ 1501 5926
= 5927 5423
= 5926 1
+ 5 5914
+ 5384 5930
+ 17 5919
+ 5407 5932
= 5933 5430
= 5932 1
+ 5 5913
+ 5385 5936
+ 17 5918
+ 5408 5938
= 5939 5437
+ 17 5444
+ 5411 25
= 5941 5942
spec 5000 5388 5001
spec 5943 961 5944
refl 5937
law 5946
subst 5940 5936 5825 5945 5947
+ 17 5437
+ 5408 25
= 5949 5950
spec 5000 5385 5001
spec 5951 5913 5952
subst 5935 5937 5826 5948 5953
refl 5931
law 5955
subst 5934 5930 5826 5954 5956
+ 17 5430
+ 5407 25
= 5958 5959
spec 5000 5384 5001
spec 5960 5914 5961
subst 5929 5931 5827 5957 5962
refl 5925
law 5964
subst 5928 5924 5827 5963 5965
+ 17 5423
+ 1501 25
= 5967 5968
spec 5000 64 5001
spec 5969 5915 5970
subst 5923 5925 5828 5966 5971
+ 961 5907
+ 5 5973
+ 1128 5910
+ 17 5975
= 5976 25
= 5975 1
+ 961 5906
+ 64 5979
+ 1128 5909
+ 1501 5981
= 5982 5423
= 5981 1
+ 961 5573
+ 5384 5985
+ 1128 5575
+ 5407 5987
= 5988 5430
= 5987 1
+ 961 5388
+ 5385 5991
+ 1128 5411
+ 5408 5993
= 5994 5437
spec 5462 5388 5463
refl 5992
law 5997
subst 5995 5991 5913 5996 5998
+ 1128 5437
+ 5408 1338
= 6000 6001
+ 1274 8
+ 1274 1
+ 5 6004
= 6003 6005
all 6006
spec 34 961 975
spec 6007 5385 6008
spec 6002 5388 6009
subst 5990 5992 5914 5999 6010
refl 5986
law 6012
subst 5989 5985 5914 6011 6013
+ 1128 5430
+ 5407 1338
= 6015 6016
spec 6007 5384 6008
spec 6017 5573 6018
subst 5984 5986 5915 6014 6019
refl 5980
law 6021
subst 5983 5979 5915 6020 6022
+ 1128 5423
+ 1501 1338
= 6024 6025
spec 6007 64 6008
spec 6026 5906 6027
subst 5978 5980 5916 6023 6028
refl 5974
law 6030
subst 5977 5973 5916 6029 6031
+ 5830 1
+ 17 1338
= 6033 6034
spec 4647 961 4648
spec 6035 5907 6036
subst 5912 5974 5917 6032 6037
subst 5912 5917 5828 5972 6038
* 51 5447
* 5898 5447
+ 6040 6041
* 51 5830
* 5902 5830
+ 6043 6044
= 6045 1
+ 5447 6041
+ 5830 6044
= 6048 6033
= 6044 1
+ 5384 5388
+ 5781 6051
+ 5407 5411
+ 5783 6053
= 6054 1
+ 5385 6051
+ 64 6056
+ 5408 6053
+ 1501 6058
= 6059 5423
+ 5408 5430
+ 5407 5437
= 6061 6062
+ 5503 1
+ 5 6064
= 5506 6065
all 6066
spec 34 5385 975
spec 6067 5384 6068
spec 6063 5388 6069
refl 6057
law 6071
subst 6060 6056 5906 6070 6072
spec 5786 6051 5787
subst 6055 6057 5907 6073 6074
* 5897 5447
+ 5791 6076
* 5 5830
* 5901 5830
+ 6078 6079
= 6080 1
+ 5781 6076
+ 5783 6079
= 6083 5784
= 6079 1
* 5897 5
* 5897 961
+ 6086 6087
* 5901 17
* 5901 1128
+ 6089 6090
= 6091 1
+ 5384 6087
+ 5407 6090
= 6094 5430
= 6090 1
* 112 961
* 1 6097
* 127 1128
* 5 6099
= 6100 59
= 6099 1
* 348 112
* 5378 127
= 6104 5246
refl 6103
law 6106
subst 6105 348 961 5802 6107
= 1 6104
* 5378 1
* 127 238
= 6110 6111
all 5268
spec 86 112 975
spec 6113 17 6114
spec 6112 112 6115
subst 6109 6103 6097 6116 6107
subst 6102 6103 5629 6108 6117
subst 6102 5629 5387 5643 6118
refl 6098
law 6120
subst 6101 6097 5387 6119 6121
* 5901 1
* 5 5254
= 6123 6124
spec 85 112 5251
spec 6125 961 6126
subst 6096 6098 5388 6122 6127
refl 6093
law 6129
subst 6095 6087 5388 6128 6130
+ 1 6090
= 6091 6132
= 6089 1
* 1 148
* 5 146
= 6136 59
spec 5800 5 5801
refl 6135
law 6139
subst 6137 148 5383 6138 6140
spec 6125 5 6126
subst 6134 6135 5384 6141 6142
refl 6088
law 6144
subst 6133 6086 5384 6143 6145
subst 6092 6093 6051 6131 6146
* 5901 25
+ 6089 6123
= 6148 6149
* 17 364
* 6151 8
* 6151 5
* 6151 1
+ 6153 6154
= 6152 6155
all 6156
spec 74 5897 975
spec 6157 5 6158
spec 6150 961 6159
subst 6085 6088 6051 6147 6160
refl 6082
law 6162
subst 6084 6076 6051 6161 6163
+ 1 6079
= 6080 6165
refl 6077
law 6167
subst 6166 5791 5781 5796 6168
subst 6081 6082 6052 6164 6169
* 5902 1
+ 59 6123
= 6171 6172
spec 79 5897 4821
spec 6173 5447 6174
subst 6050 6077 6052 6170 6175
subst 6050 6052 5907 6075 6176
refl 6047
law 6178
subst 6049 6041 5907 6177 6179
+ 1 6044
= 6045 6181
= 6043 1
* 51 961
+ 732 6184
* 51 1128
+ 4257 6186
= 6187 1
+ 5 6184
+ 17 6186
= 6190 25
spec 56 961 975
refl 6189
law 6193
subst 6191 6184 961 6192 6194
+ 1 6186
= 6187 6196
spec 56 5 975
refl 6185
law 6199
subst 6197 732 5 6198 6200
subst 6188 6189 5447 6195 6201
* 51 25
+ 4257 55
= 6203 6204
* 51 8
+ 732 55
= 6206 6207
all 6208
spec 74 51 975
spec 6209 5 6210
spec 6205 961 6211
subst 6183 6185 5447 6202 6212
refl 6042
law 6214
subst 6182 6040 5447 6213 6215
subst 6046 6047 5908 6180 6216
* 5903 1
+ 55 6171
= 6218 6219
spec 4913 5898 4914
spec 6220 5447 6221
subst 5905 6042 5908 6217 6222
subst 5905 5908 5828 6039 6223
* 5899 445
* 5903 5379
= 6226 6218
refl 6225
law 6228
subst 6227 445 5447 5806 6229
* 1 5379
= 5380 6231
= 666 1
+ 5898 51
+ 5902 51
= 6235 1
+ 51 5897
+ 1 6237
+ 5 216
+ 51 8
= 6239 6240
spec 34 1 975
spec 33 51 6242
spec 6241 5897 6243
+ 5897 51
+ 1 6245
+ 5901 51
+ 5 6247
= 6248 8
+ 5901 1
+ 1 5901
= 6250 6251
spec 15 5897 975
spec 6252 51 6253
refl 6246
law 6255
subst 6249 6245 6237 6254 6256
+ 5902 1
+ 5 6250
= 6258 6259
spec 22 5897 4690
spec 6260 51 6261
subst 6236 6246 6238 6257 6262
subst 6236 6238 5899 6244 6263
s 5898
= 1 6235
+ 5898 0
s 6267
+ 5902 0
s 6269
= 6270 193
add0 5898
law 6272
refl 6268
law 6274
subst 6271 6267 5898 6273 6275
addS 5898 0
law 6277
subst 6236 6268 6265 6276 6278
refl 6234
law 6280
subst 6266 6234 6265 6279 6281
= 666 193
= 568 1
* 5548 1
* 4890 5
= 6286 1
+ 55 238
+ 732 5604
= 6289 1
+ 1 238
+ 5 5604
= 6292 8
spec 5800 1 5801
refl 6291
law 6295
subst 6293 238 5897 6294 6296
+ 1 5604
= 6289 6298
refl 6288
law 6300
subst 6299 55 1 5313 6301
subst 6290 6291 5898 6297 6302
* 4890 1
+ 55 5254
= 6304 6305
spec 4913 112 4914
spec 6306 1 6307
subst 6287 6288 5898 6303 6308
= 568 64
refl 288
law 6311
subst 6310 283 5548 5774 6312
subst 6284 6285 5898 6309 6313
refl 444
law 6315
subst 6283 288 5898 6314 6316
subst 6233 6265 6234 6282 6317
subst 6233 6234 5899 6264 6318
refl 446
law 6320
subst 6232 444 5899 6319 6321
subst 5896 6225 5900 6230 6322
subst 5896 5900 5828 6224 6323
refl 447
law 6325
subst 5895 446 5828 6324 6326
subst 5382 5829 5394 5894 6327
subst 5382 5394 451 5824 6328
gen 6329
gen 6330
gen 6331
gen 6332
mp 456 5377 6333
intro 6334
imp 423 4075
all 6336
imp 6337 89
all 6338
imp 6339 89
imp 204 6340
all 6341
spec 6341 1 975
spec 92 1 975
mp 92 6343 6344
intro 6345
imp 287 4075
all 6347
imp 6348 89
all 6349
imp 6350 89
imp 379 6351
imp 6341 6352
all 6353
= 7 0
imp 6355 89
all 6356
imp 6357 89
imp 6358 434
all 6359
imp 6360 89
all 6361
imp 6362 89
imp 97 6363
ind 6341
* 6 112
s 6366
* 6367 1
* 303 0
s 6369
= 6368 6370
imp 6371 89
all 6372
imp 6373 89
imp 6358 6374
all 6375
spec 6361 0 975
spec 181 1 975
imp 97 186
imp 2508 6379
= 665 17
imp 6381 89
all 6382
imp 6383 89
imp 108 2548
imp 6384 6385
all 6386
spec 125 193 975
spec 6387 0 6388
spec 6380 1 6389
mp 6358 6390 975
spec 97 1 975
mp 97 6391 6392
mp 180 6378 6393
intro 6394
dne 6395
intro 6396
gen 6397
mp 6376 6377 6398
intro 6399
intro 6400
mp 6364 6365 6401
spec 3248 5 3249
mp 102 6403 3251
mp 379 6404 975
mp 204 975 6405
= 7 561
imp 6407 89
all 6408
imp 6409 89
* 2664 17
s 6411
= 4085 6412
imp 6413 89
all 6414
imp 6415 89
imp 6410 6416
all 6417
imp 6418 89
all 6419
imp 6420 89
* 384 5
= 6422 4300
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
= 169 112
imp 6429 89
all 6430
imp 6431 89
= 113 112
imp 6433 89
all 6434
imp 6435 89
* 514 5
= 6437 4311
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 4066 6444
imp 4238 6445
imp 2662 6446
imp 2655 6447
imp 2135 2712
imp 229 6449
all 6450
* 685 5
s 4343
= 6452 6453
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
imp 379 6460
imp 2801 6461
imp 6451 6462
imp 2708 6463
all 6464
= 216 519
imp 6466 89
all 6467
imp 6468 89
= 59 690
imp 6470 89
all 6471
imp 6472 89
imp 363 6473
imp 229 6474
all 6475
* 1913 5
* 2893 1
s 6478
= 6477 6479
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 379 6486
imp 375 6487
imp 6476 6488
imp 6469 6489
all 6490
all 6491
spec 400 112 975
spec 6492 17 6493
spec 6465 17 6494
spec 6448 5 6495
mp 359 6496 975
mp 371 6497 975
spec 92 17 975
mp 6436 6498 6499
mp 6432 6500 975
= 7 563
imp 6502 89
all 6503
imp 6504 89
* 4451 17
s 6506
= 4483 6507
imp 6508 89
all 6509
imp 6510 89
imp 6505 6511
all 6512
imp 6513 89
all 6514
imp 6515 89
= 7 848
imp 6517 89
all 6518
imp 6519 89
* 2994 1
* 3028 17
s 6522
= 6521 6523
imp 6524 89
all 6525
imp 6526 89
imp 6520 6527
all 6528
imp 6529 89
all 6530
imp 6531 89
* 127 6507
+ 6533 17
* 4451 6534
s 6535
= 4483 6536
imp 6537 89
all 6538
imp 6539 89
imp 6505 6540
all 6541
* 17 4300
+ 6543 1
spec 6530 6544 975
* 1913 1
= 6546 5
imp 6547 89
all 6548
imp 6549 89
s 4560
* 4134 6551
* 112 6551
+ 6553 5
* 2664 6554
s 6555
= 1 6536
* 4451 1
s 6558
* 127 6559
+ 6560 1
* 4451 6561
s 6562
* 4453 6559
= 6563 6564
* 3028 1
s 6566
* 5 6567
+ 6568 1
* 3028 6569
s 6570
* 3028 5
s 6572
* 6573 6567
= 6571 6574
all 6575
spec 411 2664 975
spec 6576 112 6577
spec 6565 5 6578
refl 6556
law 6580
subst 6557 6556 6552 6579 6581
= 1 127
imp 6583 89
* 4453 6507
= 4483 6585
imp 6586 89
all 6587
imp 6588 89
* 3028 364
s 6590
= 6546 6591
imp 6592 89
all 6593
imp 6594 89
* 6591 5
= 6546 6596
imp 6597 89
all 6598
imp 6599 89
imp 6595 6600
= 4403 17
imp 6602 89
all 6603
imp 6604 89
= 4403 69
imp 6606 89
all 6607
imp 6608 89
imp 6605 6609
all 6610
* 193 512
s 6612
spec 249 6613 975
spec 6611 4134 6614
spec 6601 6551 6615
= 7 364
imp 6617 89
all 6618
imp 6619 89
= 6521 6591
imp 6621 89
all 6622
imp 6623 89
imp 4480 6624
spec 6625 1 975
spec 209 127 4018
spec 252 1 975
spec 251 127 6628
mp 6505 6629 975
mp 1953 6627 6630
mp 6584 6631 975
mp 6620 6626 6632
mp 4487 6616 6633
mp 6589 975 6634
intro 6635
* 3028 112
s 6637
* 6591 6638
= 6521 6639
imp 6640 89
all 6641
imp 6642 89
subst 3484 1 127 975 3606
* 848 690
s 6645
* 6646 1
= 6647 5
imp 6648 89
all 6649
imp 6650 89
* 6551 4134
= 1 6585
* 4453 1
* 1 4453
= 6654 6655
spec 66 4134 975
spec 6656 6551 6657
refl 6552
law 6659
subst 6653 6552 6652 6658 6660
* 563 519
s 6662
* 6663 1
= 6664 6507
imp 6665 89
all 6666
imp 6667 89
= 6647 6638
imp 6669 89
all 6670
imp 6671 89
* 6638 5
= 6647 6673
imp 6674 89
all 6675
imp 6676 89
imp 6672 6677
* 1012 930
s 6679
* 6680 1
= 6681 17
imp 6682 89
all 6683
imp 6684 89
= 6681 69
imp 6686 89
all 6687
imp 6688 89
imp 6685 6689
all 6690
* 561 512
s 6692
spec 249 6693 975
spec 6691 6551 6694
spec 6678 4134 6695
* 6693 17
= 6697 6551
spec 6666 17 975
mp 6698 6699 975
intro 6700
mp 6668 6696 6701
subst 6651 6652 6552 6661 6702
subst 6643 127 1 6644 6703
mp 6589 975 6704
intro 6705
mp 6584 6636 6706
intro 6707
dne 6708
subst 6550 6552 6556 6582 6709
intro 6710
gen 6711
mp 6542 6545 6712
intro 6713
mp 6532 975 6714
intro 6715
gen 6716
mp 6425 975 6717
intro 6718
dne 6719
mp 6516 975 6720
intro 6721
gen 6722
mp 6428 6501 6723
intro 6724
dne 6725
mp 6421 975 6726
intro 6727
gen 6728
mp 6339 6406 6729
intro 6730
dne 6731
intro 6732
intro 6733
gen 6734
mp 6354 6402 6735
mp 6342 6346 6736
intro 6737
intro 6738
gen 6739
gen 6740
mp 443 6335 6741
intro 6742
s 148
* 17 6744
+ 6745 5
* 112 6746
s 6747
= 6748 1
* 17 17
* 5 6750
* 1 6751
* 1 17
+ 6753 1501
+ 6752 6754
+ 51 6755
s 348
* 6757 6744
= 1 6758
= 6758 1
+ 51 1501
+ 51 6753
* 6761 6762
+ 51 961
+ 51 5383
* 6764 6765
= 6766 1
+ 6752 1501
+ 6762 6768
* 5 5387
+ 6770 961
+ 6765 6771
= 6772 1
+ 6753 6768
+ 51 6774
+ 5383 6771
+ 51 6776
= 6777 216
+ 6770 1
+ 5383 6779
+ 5383 1
+ 6770 6781
= 6780 6782
+ 5406 8
+ 5406 1
+ 5 6785
= 6784 6786
all 6787
spec 34 6753 975
spec 6788 6752 6789
spec 6783 1501 6790
refl 6775
law 6792
subst 6778 6774 6755 6791 6793
+ 6765 1
+ 51 6781
= 6795 6796
+ 4909 1
= 6798 6240
all 6799
spec 23 51 975
spec 6800 6753 6801
spec 6797 6768 6802
subst 6773 6775 6756 6794 6803
* 51 6762
* 1501 6762
+ 6805 6806
* 51 6765
* 961 6765
+ 6808 6809
= 6810 1
+ 6762 6806
+ 6765 6809
= 6813 6795
= 6809 1
+ 1501 6752
+ 1 961
= 962 6817
spec 15 1501 975
spec 6818 6752 6819
* 1501 6753
+ 5701 6821
* 961 51
* 961 5383
+ 6823 6824
= 6825 1
+ 1501 6821
+ 961 6824
= 6828 962
= 6824 1
* 1 6750
* 5 6831
* 5 5386
* 17 6833
= 6834 1
* 64 6750
spec 5710 6750 5711
* 59 6750
* 69 5386
* 1 5386
= 6839 6840
= 70 6753
spec 66 5 975
spec 6842 1 6843
refl 6838
law 6845
subst 6841 59 64 6844 6846
= 1 6839
* 148 1
* 112 59
= 6849 6850
all 6851
spec 86 5 975
spec 6852 1 6853
spec 84 6750 6854
subst 6848 6838 6832 6855 6846
subst 6835 6838 6836 6847 6856
subst 6835 6836 6752 6837 6857
* 17 6753
* 5 6859
* 112 5383
* 17 6861
= 6862 70
= 6861 1
* 6753 17
* 5383 1
* 5 238
= 6866 6867
spec 85 17 5251
spec 6868 17 6869
* 70 17
* 148 112
= 6872 5897
= 238 5897
spec 66 17 975
spec 6874 1 6875
refl 6871
law 6877
subst 6873 70 6753 6876 6878
= 1 6872
spec 5640 1 5641
spec 6851 17 6881
subst 6880 6871 6859 6882 6878
subst 6864 6871 6865 6879 6883
subst 6864 6865 6831 6870 6884
refl 6860
law 6886
subst 6863 6859 6831 6885 6887
* 17 238
= 5728 6889
spec 6852 17 6853
spec 6890 6753 6891
subst 6830 6860 6832 6888 6892
subst 6830 6832 6752 6858 6893
refl 6827
law 6895
subst 6829 6821 6752 6894 6896
+ 1 6824
= 6825 6898
spec 53 1501 975
refl 6822
law 6901
subst 6899 5701 1501 6900 6902
subst 6826 6827 6816 6897 6903
* 961 216
+ 6823 5728
= 6905 6906
* 1128 8
* 1128 5
+ 6909 5634
= 6908 6910
all 6911
spec 74 1501 975
spec 6912 51 6913
spec 6907 6753 6914
subst 6815 6822 6816 6904 6915
subst 6815 6816 6768 6820 6916
refl 6812
law 6918
subst 6814 6806 6768 6917 6919
+ 1 6809
= 6810 6921
= 6808 1
* 51 51
* 51 6753
+ 6924 6925
* 51 5383
+ 6924 6927
= 6928 1
+ 51 6925
+ 51 6927
= 6931 216
spec 56 6753 975
refl 6930
law 6934
subst 6932 6925 6753 6933 6935
+ 1 6927
= 6928 6937
spec 56 51 975
refl 6926
law 6940
subst 6938 6924 51 6939 6941
subst 6929 6930 6762 6936 6942
* 51 216
+ 6924 55
= 6944 6945
spec 6209 51 6210
spec 6946 6753 6947
subst 6923 6926 6762 6943 6948
refl 6807
law 6950
subst 6922 6805 6762 6949 6951
subst 6811 6812 6769 6920 6952
* 6764 1
+ 55 5728
= 6954 6955
spec 4913 1501 4914
spec 6956 6762 6957
subst 6767 6807 6769 6953 6958
subst 6767 6769 6756 6804 6959
* 6761 402
* 6764 6744
= 6962 6954
= 6744 1
+ 6753 51
+ 1 5383
= 6781 6966
spec 15 6753 975
spec 6967 51 6968
s 6753
+ 5383 51
= 1 6971
= 6971 1
+ 6753 0
s 6974
+ 5383 0
s 6976
= 6977 193
add0 6753
law 6979
refl 6975
law 6981
subst 6978 6974 6753 6980 6982
addS 6753 0
law 6984
subst 6973 6975 6970 6983 6985
refl 6965
law 6987
subst 6972 6965 6970 6986 6988
= 6744 193
refl 402
law 6991
subst 6990 70 6753 6876 6992
subst 6964 6970 6965 6989 6993
subst 6964 6965 6762 6969 6994
refl 6961
law 6996
subst 6963 402 6762 6995 6997
* 1 6744
= 6758 6999
= 6757 1
+ 1501 51
spec 6818 51 6819
s 1501
+ 961 51
= 1 7005
= 7005 1
+ 1501 0
s 7008
+ 961 0
s 7010
= 7011 193
add0 1501
law 7013
refl 7009
law 7015
subst 7012 7008 1501 7014 7016
addS 1501 0
law 7018
subst 7007 7009 7004 7017 7019
refl 7002
law 7021
subst 7006 7002 7004 7020 7022
= 6757 193
spec 6874 5 6875
refl 407
law 7026
subst 7024 69 1501 7025 7027
subst 7001 7004 7002 7023 7028
subst 7001 7002 6761 7003 7029
refl 408
law 7031
subst 7000 407 6761 7030 7032
subst 6760 6961 6763 6998 7033
subst 6760 6763 6756 6960 7034
subst 6759 408 6756 7035 7032
+ 6755 51
+ 5383 961
+ 6770 7038
+ 7039 51
= 7040 1
+ 51 6754
+ 6752 7042
+ 6770 216
+ 51 6779
= 7044 7045
* 17 5410
+ 7047 8
+ 7047 1
+ 5 7049
= 7048 7050
all 7051
spec 34 6752 975
spec 7052 51 7053
spec 7046 6754 7054
+ 6754 51
+ 6752 7056
+ 7038 51
+ 6770 7058
= 7059 6779
= 7058 1
+ 6753 6761
+ 5383 216
= 7063 6796
spec 6788 51 6789
spec 7064 1501 7065
+ 6753 7002
+ 5383 7005
= 7068 6781
refl 7067
law 7070
subst 7069 7002 6761 7003 7071
+ 7038 1
+ 5383 962
= 7073 7074
+ 5406 5
+ 7076 1
= 7077 6784
all 7078
spec 23 6753 975
spec 7079 1501 7080
spec 7075 51 7081
subst 7061 7067 7062 7072 7082
subst 7061 7062 7042 7066 7083
refl 7057
law 7085
subst 7060 7056 7042 7084 7086
+ 7039 1
+ 6770 7073
= 7088 7089
+ 7047 5
+ 7091 1
= 7092 7048
all 7093
spec 23 6752 975
spec 7094 6754 7095
spec 7090 51 7096
subst 7041 7057 7043 7087 7097
subst 7041 7043 6756 7055 7098
s 6755
= 1 7040
+ 6755 0
s 7102
+ 7039 0
s 7104
= 7105 193
add0 6755
law 7107
refl 7103
law 7109
subst 7106 7102 6755 7108 7110
addS 6755 0
law 7112
subst 7041 7103 7100 7111 7113
refl 7037
law 7115
subst 7101 7037 7100 7114 7116
= 6748 193
= 6747 1
* 1 1501
+ 7120 5
+ 1 7121
* 17 7122
* 5 961
+ 7124 17
+ 5 7125
* 112 7126
= 7127 1
* 17 7121
+ 70 7129
* 112 7125
+ 148 7131
= 7132 1
+ 6753 7129
+ 5383 7131
= 7135 6781
= 7131 1
* 17 7120
+ 7138 69
* 112 7124
+ 7140 348
= 7141 1
+ 6752 69
+ 6770 348
= 7144 6779
refl 7143
law 7146
subst 7145 69 1501 7025 7147
+ 1 348
= 7141 7149
= 7140 1
* 17 1501
* 1 7152
* 5 6097
= 7154 59
= 6097 1
* 1501 17
spec 6890 17 6891
* 69 17
= 6103 5897
refl 7159
law 7161
subst 7160 69 1501 7025 7162
= 1 6103
* 348 1
* 112 70
= 7165 7166
spec 5640 5 5641
spec 7167 17 7168
subst 7164 7159 7152 7169 7162
subst 7156 7159 7157 7163 7170
subst 7156 7157 6751 7158 7171
refl 7153
law 7173
subst 7155 7152 6751 7172 7174
* 6753 1501
spec 6868 1501 6869
* 70 1501
* 148 961
= 7179 5385
refl 7178
law 7181
subst 7180 70 6753 6876 7182
= 1 7179
spec 6851 1501 6881
subst 7184 7178 7138 7185 7182
subst 7151 7178 7176 7183 7186
subst 7151 7176 7153 7177 7187
subst 7151 7153 6752 7175 7188
refl 7139
law 7190
subst 7150 7138 6752 7189 7191
subst 7142 7143 6768 7148 7192
+ 7124 1
* 112 7194
+ 7140 238
= 7195 7196
spec 5607 7120 5608
spec 7197 5 7198
subst 7137 7139 6768 7193 7199
refl 7134
law 7201
subst 7136 7129 6768 7200 7202
+ 1 7131
= 7132 7204
refl 7130
law 7206
subst 7205 70 6753 6876 7207
subst 7133 7134 6774 7203 7208
spec 5607 1 5608
spec 4757 7121 7210
subst 7128 7130 6774 7209 7211
subst 7128 6774 6755 6791 7212
= 6747 238
= 6746 1
+ 7121 1
+ 7125 5
= 7217 1
+ 7120 13
+ 7124 8
+ 5 7194
= 7220 7221
* 17 1128
+ 7223 8
+ 7223 1
+ 5 7225
= 7224 7226
all 7227
spec 34 7120 975
spec 7228 1 7229
spec 7222 5 7230
+ 7120 8
+ 7124 18
= 7233 7194
refl 7232
law 7235
subst 7234 8 13 4958 7236
+ 7125 1
+ 7124 25
= 7238 7239
+ 7223 5
+ 7241 1
= 7242 7224
all 7243
spec 23 7120 975
spec 7244 5 7245
spec 7240 1 7246
subst 7218 7232 7219 7237 7247
subst 7218 7219 7122 7231 7248
= 6746 13
= 6745 1
* 5 6762
* 17 6765
= 7253 1
+ 5 7120
spec 4044 7120 4045
* 5 6753
+ 4741 7257
* 17 5383
+ 4744 7259
= 7260 1
+ 5 7257
+ 17 7259
= 7263 25
= 7259 1
* 64 17
spec 5710 17 5711
* 59 17
* 69 112
= 7269 5897
refl 7268
law 7271
subst 7270 59 64 6844 7272
= 1 7269
spec 84 17 6854
subst 7274 7268 7257 7275 7272
subst 7265 7268 7266 7273 7276
subst 7265 7266 7120 7267 7277
refl 7262
law 7279
subst 7264 7257 7120 7278 7280
+ 1 7259
= 7260 7282
refl 7258
law 7284
subst 7283 4741 5 4767 7285
subst 7261 7262 7255 7281 7286
spec 4774 6753 4775
subst 7254 7258 7255 7287 7288
subst 7254 7255 7121 7256 7289
= 6745 70
refl 403
law 7292
subst 7291 402 6762 6995 7293
subst 7251 7252 7121 7290 7294
refl 404
law 7296
subst 7250 403 7121 7295 7297
subst 7215 7216 7122 7249 7298
refl 405
law 7300
subst 7214 404 7122 7299 7301
subst 7119 7123 6755 7213 7302
refl 406
law 7304
subst 7118 405 6755 7303 7305
subst 6749 7100 7037 7117 7306
subst 6749 7037 6756 7099 7307
subst 6749 6756 408 7036 7308
gen 7309
gen 7310
gen 7311
mp 412 6743 7312
intro 7313
* 2321 5
* 6693 1
s 7316
= 7315 7317
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
= 58 364
imp 7325 89
all 7326
spec 2661 193 975
spec 220 1 975
mp 220 7328 7329
= 113 127
imp 7331 89
all 7332
imp 7333 89
imp 635 186
imp 2470 7335
spec 6387 17 6388
spec 7336 112 7337
+ 193 5
= 7339 17
spec 421 5 975
+ 6 17
= 7342 1
+ 51 13
+ 168 5
= 1 7345
= 7345 1
+ 51 17
+ 7348 5
= 7349 1
+ 51 18
= 7351 216
refl 6240
law 7353
subst 7352 8 13 4958 7354
+ 7348 1
+ 51 25
= 7356 7357
spec 6800 5 6801
spec 7358 1 7359
subst 7350 6240 7344 7355 7360
= 7345 13
= 168 1
+ 5 51
spec 4044 51 4045
+ 17 51
= 1 7366
= 7366 1
+ 5 0
s 7369
+ 17 0
s 7371
= 7372 193
add0 5
law 7374
refl 7370
law 7376
subst 7373 7369 5 7375 7377
addS 5 0
law 7379
subst 7368 7370 6 7378 7380
refl 7364
law 7382
subst 7367 7364 6 7381 7383
subst 7363 7364 4909 7365 7384
refl 7
law 7386
subst 7362 6 4909 7385 7387
subst 7347 6798 7344 7361 7388
subst 7346 7 7344 7389 7387
+ 216 5
spec 6800 1 6801
spec 6799 5 7392
= 7342 42
= 6 1
+ 1 51
spec 15 1 975
spec 14 51 7397
= 1 7364
= 7364 1
+ 1 0
s 7401
= 7370 193
add0 1
law 7404
refl 7402
law 7406
subst 7403 7401 1 7405 7407
addS 1 0
law 7409
subst 7400 7402 193 7408 7410
refl 7396
law 7412
subst 7399 7396 193 7411 7413
subst 7395 7396 216 7398 7414
refl 7339
law 7416
subst 7394 193 216 7415 7417
subst 7343 7391 7344 7393 7418
subst 7343 7344 7 7390 7419
subst 7343 7 17 975 7420
mp 7340 7341 7421
intro 7422
mp 423 7338 7423
mp 7334 7424 975
mp 4066 7330 7425
* 2827 5
s 6664
= 7427 7428
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
* 2321 1
* 2320 2320
* 2320 7437
s 7438
= 7436 7439
imp 7440 89
all 7441
= 216 2320
imp 7443 89
all 7444
imp 7445 89
spec 346 380 975
= 216 568
imp 7448 89
all 7449
imp 7450 89
imp 229 7451
imp 4246 7452
spec 236 168 975
spec 7453 364 7454
mp 4242 7455 4278
mp 2708 7456 975
mp 7446 7447 7457
* 563 690
s 7459
* 7460 5
s 6647
= 7461 7462
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
* 561 17
* 561 2826
* 7470 7471
+ 7472 5
* 2827 7473
= 7474 7428
imp 7475 89
all 7476
imp 7477 89
* 283 5
* 283 2320
* 7479 7480
+ 7481 1
spec 7467 7482 975
* 2321 7482
* 6693 7481
s 7485
= 7484 7486
spec 7476 7481 975
= 7474 1
* 2321 7481
+ 7490 7436
* 2827 7472
+ 7492 7427
= 7493 1
+ 7490 7439
* 2826 2826
* 2826 7496
s 7497
+ 7492 7498
= 7499 1
* 513 7481
s 7501
+ 7490 7502
* 2716 7472
s 7504
+ 7492 7505
= 7506 1
+ 2321 513
* 7508 7481
s 7509
+ 2827 2716
* 7511 7472
s 7512
* 1 7472
s 7514
= 7513 7515
= 1 6663
= 6663 1
+ 283 168
* 7519 512
s 7520
+ 561 283
* 7522 519
s 7523
= 7524 1
+ 2320 513
s 7526
= 1 7511
+ 2827 1
+ 2826 1
s 7530
= 7529 7531
spec 11 2320 975
spec 7532 513 7533
refl 7508
law 7535
subst 7528 7508 7527 7534 7536
= 7524 193
* 7522 1
+ 571 288
= 7539 7540
+ 563 5
* 7542 1
+ 3480 59
= 7543 7544
all 7545
spec 80 283 975
spec 7546 168 7547
spec 7541 512 7548
refl 7521
law 7550
subst 7538 7520 7526 7549 7551
subst 7525 7527 7508 7537 7552
* 1 519
s 7554
= 6663 7555
+ 283 17
s 7557
= 1 7522
addS 283 17
law 7560
refl 7519
law 7562
subst 7559 7519 7558 7561 7563
= 563 193
+ 561 112
= 1 7566
refl 7557
law 7568
subst 7567 7557 127 975 7569
refl 561
law 7571
subst 7565 127 7557 7570 7572
subst 4921 7558 7519 7564 7573
refl 6693
law 7575
subst 7556 561 7519 7574 7576
subst 7518 7521 7508 7553 7577
subst 7517 6693 7508 7578 7576
refl 7510
law 7580
subst 7516 7508 6693 7579 7581
+ 7490 7501
s 7583
+ 7492 7504
s 7585
= 7586 193
= 1 7512
* 7511 1
* 2827 1
* 2716 1
+ 7590 7591
= 7589 7592
+ 7460 5
* 7594 1
* 7460 1
+ 7596 59
= 7595 7597
all 7598
spec 80 2321 975
spec 7599 513 7600
spec 7593 7481 7601
refl 7509
law 7603
subst 7588 7509 7583 7602 7604
refl 7584
law 7606
subst 7587 7583 7509 7605 7607
addS 7490 7501
law 7609
subst 7507 7584 7510 7608 7610
subst 7507 7510 7486 7582 7611
+ 7492 193
= 7499 7613
= 1 7504
= 7504 1
* 168 7479
* 512 7480
* 7617 7618
* 519 7471
* 1 7620
= 7621 7497
* 283 7470
= 1 7623
= 7623 1
* 283 752
* 283 17
* 561 7627
= 7628 571
refl 7626
law 7630
subst 7629 752 512 975 7631
+ 7124 5383
+ 1501 7633
+ 5 7634
= 1 7628
= 7628 1
+ 5 1501
* 5548 7638
* 4890 5389
= 7640 1
+ 7638 7633
+ 5389 1
+ 17 962
= 7643 7644
spec 4647 1501 4648
spec 7645 7633 7646
* 51 7638
* 112 7638
+ 7648 7649
* 51 5389
* 127 5389
+ 7651 7652
= 7653 1
+ 7638 7649
+ 5389 7652
= 7656 7643
= 7652 1
+ 5383 7124
+ 1 5406
= 6785 7660
spec 15 5383 975
spec 7661 7124 7662
* 112 1501
+ 148 7664
* 127 961
+ 146 7666
= 7667 1
+ 5383 7664
+ 5406 7666
= 7670 6785
= 7666 1
* 5 348
* 17 5378
= 7674 70
refl 7673
law 7676
subst 7675 348 961 5802 7677
* 5383 17
* 5406 1
* 17 5254
= 7680 7681
spec 6852 112 6853
spec 7682 17 7683
* 148 17
* 146 112
= 7686 5897
refl 7685
law 7688
subst 7687 148 5383 6138 7689
= 1 7686
* 146 1
* 127 70
= 7692 7693
spec 6113 5 6114
spec 7694 17 7695
subst 7691 7685 7664 7696 7689
subst 7672 7685 7679 7690 7697
subst 7672 7679 7673 7684 7698
subst 7672 7673 7124 7678 7699
refl 7669
law 7701
subst 7671 7664 7124 7700 7702
+ 1 7666
= 7667 7704
refl 7665
law 7706
subst 7705 148 5383 6138 7707
subst 7668 7669 7659 7703 7708
* 127 25
+ 146 5254
= 7710 7711
* 364 8
+ 5256 4906
= 7713 7714
all 7715
spec 74 112 975
spec 7716 5 7717
spec 7712 1501 7718
subst 7658 7665 7659 7709 7719
subst 7658 7659 7633 7663 7720
refl 7655
law 7722
subst 7657 7649 7633 7721 7723
+ 1 7652
= 7653 7725
= 7651 1
* 51 1501
+ 732 7728
+ 4257 6184
= 7730 1
+ 5 7728
+ 17 6184
= 7733 25
spec 56 1501 975
refl 7732
law 7736
subst 7734 7728 1501 7735 7737
+ 1 6184
= 7730 7739
refl 7729
law 7741
subst 7740 732 5 6198 7742
subst 7731 7732 7638 7738 7743
spec 6205 1501 6211
subst 7727 7729 7638 7744 7745
refl 7650
law 7747
subst 7726 7648 7638 7746 7748
subst 7654 7655 7642 7724 7749
spec 6306 7638 6307
subst 7641 7650 7642 7750 7751
subst 7641 7642 7635 7647 7752
* 5548 752
* 4890 7627
= 7755 6304
= 7627 1
* 7348 5
* 5548 17
= 7759 1
+ 732 69
+ 4257 348
= 7762 1
+ 5 69
+ 17 348
= 7765 25
refl 7764
law 7767
subst 7766 69 1501 7025 7768
= 7762 7149
refl 7761
law 7771
subst 7770 732 5 6198 7772
subst 7763 7764 7638 7769 7773
= 6285 6288
spec 4913 17 4914
spec 7775 5 7776
subst 7760 7761 7638 7774 7777
= 7627 6753
= 283 1
spec 2258 51 2259
= 1 5756
= 5756 1
= 5761 193
add0 17
law 7785
refl 7372
law 7787
subst 7784 7371 17 7786 7788
addS 17 0
law 7790
subst 7783 7372 168 7789 7791
refl 7366
law 7793
subst 7782 7366 168 7792 7794
subst 7780 7366 7348 7781 7795
refl 752
law 7797
subst 7779 168 7348 7796 7798
subst 7757 7758 7638 7778 7799
refl 7754
law 7801
subst 7756 752 7638 7800 7802
* 1 7627
= 7628 7804
subst 7805 283 5548 5774 7631
subst 7637 7754 7639 7803 7806
subst 7637 7639 7635 7753 7807
subst 7636 7626 7635 7808 7631
+ 5 5383
* 7348 7810
+ 17 5406
* 5548 7812
= 7813 1
+ 1501 7124
+ 7810 7815
+ 961 7223
+ 7812 7817
= 7818 1
+ 5383 7815
+ 5 7820
+ 5406 7817
+ 17 7822
= 7823 25
= 7822 1
+ 1501 7659
+ 5406 7223
+ 961 7827
= 7828 962
refl 7826
law 7830
subst 7829 7659 7633 7663 7831
+ 5406 962
+ 961 6785
= 7833 7834
+ 5519 8
+ 5519 1
+ 5 7837
= 7836 7838
all 7839
spec 34 5383 975
spec 7840 1501 7841
spec 7835 7124 7842
subst 7825 7826 7634 7832 7843
refl 7821
law 7845
subst 7824 7820 7634 7844 7846
+ 7812 1
+ 17 6785
= 7848 7849
spec 4647 5383 4648
spec 7850 7815 7851
subst 7819 7821 7635 7847 7852
* 51 7810
* 17 7810
+ 7854 7855
* 51 7812
* 112 7812
+ 7857 7858
= 7859 1
+ 7810 7855
+ 7812 7858
= 7862 7848
= 7858 1
+ 69 7259
* 112 5406
+ 348 7866
= 7867 1
+ 1501 7259
+ 961 7866
= 7870 962
= 7866 1
* 1501 112
spec 6890 112 6891
* 348 127
= 7875 5246
refl 7269
law 7877
subst 7876 69 1501 7025 7878
= 1 7875
spec 7167 112 7168
subst 7880 7269 7259 7881 7878
subst 7872 7269 7873 7879 7882
subst 7872 7873 7124 7874 7883
refl 7869
law 7885
subst 7871 7259 7124 7884 7886
+ 1 7866
= 7867 7888
refl 7865
law 7890
subst 7889 69 1501 7025 7891
subst 7868 7869 7815 7887 7892
* 112 25
+ 348 238
= 7894 7895
spec 5607 5 5608
spec 7896 5383 7897
subst 7864 7865 7815 7893 7898
refl 7861
law 7900
subst 7863 7855 7815 7899 7901
+ 1 7858
= 7859 7903
= 7857 1
+ 732 6927
* 51 5406
+ 4257 7907
= 7908 1
+ 5 6927
+ 17 7907
= 7911 25
spec 56 5383 975
refl 7910
law 7914
subst 7912 6927 5383 7913 7915
+ 1 7907
= 7908 7917
refl 7906
law 7919
subst 7918 732 5 6198 7920
subst 7909 7910 7810 7916 7921
spec 6205 5383 6211
subst 7905 7906 7810 7922 7923
refl 7856
law 7925
subst 7904 7854 7810 7924 7926
subst 7860 7861 7816 7902 7927
spec 7775 7810 7776
subst 7814 7856 7816 7928 7929
subst 7814 7816 7635 7853 7930
* 7348 7479
* 5548 7470
= 7933 6285
= 7470 1
* 5548 5
* 4890 17
= 7937 1
+ 732 148
+ 4257 146
= 7940 1
+ 5 148
+ 17 146
= 7943 25
refl 7942
law 7945
subst 7944 148 5383 6138 7946
+ 1 146
= 7940 7948
refl 7939
law 7950
subst 7949 732 5 6198 7951
subst 7941 7942 7810 7947 7952
spec 6306 5 6307
subst 7938 7939 7810 7953 7954
= 7470 6753
refl 7479
law 7957
subst 7956 283 5548 5774 7958
subst 7935 7936 7810 7955 7959
refl 7932
law 7961
subst 7934 7479 7810 7960 7962
* 1 7470
= 7623 7964
refl 7617
law 7966
subst 7965 168 7348 7796 7967
subst 7625 7932 7811 7963 7968
subst 7625 7811 7635 7931 7969
subst 7625 7635 7626 7809 7970
subst 7625 7626 2320 7632 7971
subst 7624 7617 2320 7972 7967
* 2826 1
= 7974 7497
= 1 7620
= 7620 1
* 512 283
* 7978 2320
* 519 561
* 7980 2826
* 1 2826
= 7981 7982
* 519 1
= 7984 7554
spec 66 512 975
spec 7985 283 7986
refl 7979
law 7988
subst 7983 7978 2320 7987 7989
= 1 7981
* 7980 1
* 519 571
= 7992 7993
* 690 5
* 7995 1
* 690 59
= 7996 7997
all 7998
spec 86 512 975
spec 7999 283 8000
spec 7994 2320 8001
subst 7991 7979 7618 8002 7989
subst 7977 7979 7437 7990 8003
refl 7618
law 8005
subst 7976 7618 7437 8004 8006
refl 7438
law 8008
subst 7975 7437 7618 8007 8009
subst 7622 2320 7617 7973 8010
* 7470 1
* 2716 8012
* 7623 7984
= 8013 8014
* 4360 59
* 690 1
* 568 8017
= 8016 8018
all 8019
* 3476 59
* 1660 70
= 8021 8022
all 8023
all 8024
spec 354 168 975
spec 8025 512 8026
spec 8020 7479 8027
spec 8015 7480 8028
subst 7616 7619 7438 8011 8029
refl 7501
law 8031
subst 7615 7501 7438 8030 8032
refl 7495
law 8034
subst 7614 7438 7501 8033 8035
subst 7500 7503 7486 7612 8036
+ 7492 1
= 7493 8038
refl 7491
law 8040
subst 8039 7436 7439 975 8041
subst 7494 7495 7486 8037 8042
+ 7472 1
* 2827 8044
+ 7492 7590
= 8045 8046
* 7460 8
+ 7461 7596
= 8048 8049
all 8050
spec 74 2321 975
spec 8051 7481 8052
spec 8047 1 8053
subst 7489 7491 7486 8043 8054
mp 7487 7488 8055
intro 8056
mp 7478 7483 8057
intro 8058
mp 7469 975 8059
intro 8060
gen 8061
mp 7442 7458 8062
intro 8063
dne 8064
mp 7435 975 8065
intro 8066
gen 8067
mp 7327 7426 8068
intro 8069
dne 8070
mp 7324 975 8071
intro 8072
gen 8073
mp 378 975 8074
intro 8075
dne 8076
intro 8077
intro 8078
intro 8079
intro 8080
gen 8081
gen 8082
gen 8083
gen 8084
mp 401 7314 8085
intro 8086
* 5378 69
= 8088 1
* 112 83
* 112 69
* 127 8091
= 8092 1
* 112 5709
* 146 148
= 1 8095
spec 7694 70 7695
refl 350
law 8098
subst 8096 350 8094 8097 8099
= 8092 5254
= 8091 1
* 17 148
= 1 8103
= 8103 1
= 8103 70
refl 5709
law 8107
subst 8106 70 6753 6876 8108
subst 8105 7257 7120 7278 8109
subst 8104 5709 7120 8110 8108
* 17 64
= 7664 1
* 1 69
= 7673 59
refl 8114
law 8116
subst 8115 69 1501 7025 8117
* 6753 5
spec 6868 5 6869
* 70 5
= 7685 6753
refl 8121
law 8123
subst 8122 70 6753 6876 8124
= 1 7685
spec 6851 5 6881
subst 8126 8121 8112 8127 8124
subst 8113 8121 8119 8125 8128
subst 8113 8119 8114 8120 8129
subst 8113 8114 7120 8118 8130
= 8091 238
refl 83
law 8133
subst 8132 59 64 6844 8134
subst 8102 8112 7120 8131 8135
subst 8102 7120 5709 8111 8136
refl 8090
law 8138
subst 8101 83 5709 8137 8139
subst 8093 8094 350 8100 8140
spec 6112 59 6115
subst 8089 8090 350 8141 8142
gen 8143
gen 8144
gen 8145
gen 8146
mp 355 8087 8147
intro 8148
spec 337 1 975
mp 229 8150 975
* 168 1
* 17 6750
s 8153
= 8152 8154
imp 8155 89
all 8156
imp 8157 89
s 59
* 6 8159
= 8160 341
spec 8156 8159 975
s 64
* 193 8163
* 1 1
* 1 8165
s 8166
= 8164 8167
subst 3008 5 193 975 3010
s 6
* 6 5
s 8171
* 8170 8172
= 8173 1
+ 8165 8166
+ 8165 8175
+ 8165 8176
+ 1 8177
+ 1 8178
+ 1 8179
+ 51 8180
+ 51 8181
* 193 193
* 193 8183
s 8184
* 6 6
* 6 8186
s 8187
= 1 8188
= 8188 1
+ 8181 51
+ 339 340
+ 339 8192
+ 339 8193
+ 5 8194
+ 5 8195
+ 5 8196
+ 51 8197
+ 8198 51
= 8199 1
+ 8180 51
+ 51 8201
+ 8197 51
+ 51 8203
= 8204 216
= 8203 1
+ 51 8179
+ 1 8207
spec 6241 8179 6243
+ 8179 51
+ 1 8210
+ 8196 51
+ 5 8212
= 8213 8
= 8212 1
+ 51 8178
+ 1 8216
spec 6241 8178 6243
+ 8178 51
+ 1 8219
+ 8195 51
+ 5 8221
= 8222 8
= 8221 1
+ 51 8177
+ 1 8225
spec 6241 8177 6243
+ 8177 51
+ 1 8228
+ 8194 51
+ 5 8230
= 8231 8
= 8230 1
+ 51 8176
+ 8165 8234
+ 339 216
+ 339 1
+ 51 8237
= 8236 8238
+ 6750 8
+ 6750 1
+ 5 8241
= 8240 8242
all 8243
spec 34 8165 975
spec 8244 51 8245
spec 8239 8176 8246
+ 8176 51
+ 8165 8248
+ 8193 51
+ 339 8250
= 8251 8237
= 8250 1
+ 51 8175
+ 8165 8254
spec 8239 8175 8246
+ 8175 51
+ 8165 8257
+ 8192 51
+ 339 8259
= 8260 8237
= 8259 1
+ 51 8166
+ 8165 8263
spec 8239 8166 8246
+ 8166 51
+ 8165 8266
+ 340 51
+ 339 8268
= 8269 8237
+ 340 1
+ 1 340
= 8271 8272
spec 15 8166 975
spec 8273 51 8274
refl 8267
law 8276
subst 8270 8266 8263 8275 8277
+ 8192 1
+ 339 8271
= 8279 8280
+ 6750 5
+ 8282 1
= 8283 8240
all 8284
spec 23 8165 975
spec 8285 8166 8286
spec 8281 51 8287
subst 8262 8267 8264 8278 8288
subst 8262 8264 8254 8265 8289
refl 8258
law 8291
subst 8261 8257 8254 8290 8292
+ 8193 1
+ 339 8279
= 8294 8295
spec 8285 8175 8286
spec 8296 51 8297
subst 8253 8258 8255 8293 8298
subst 8253 8255 8234 8256 8299
refl 8249
law 8301
subst 8252 8248 8234 8300 8302
+ 8194 1
+ 339 8294
= 8304 8305
spec 8285 8176 8286
spec 8306 51 8307
subst 8233 8249 8235 8303 8308
subst 8233 8235 8225 8247 8309
refl 8229
law 8311
subst 8232 8228 8225 8310 8312
+ 8195 1
+ 5 8304
= 8314 8315
spec 22 8177 4690
spec 8316 51 8317
subst 8224 8229 8226 8313 8318
subst 8224 8226 8216 8227 8319
refl 8220
law 8321
subst 8223 8219 8216 8320 8322
+ 8196 1
+ 5 8314
= 8324 8325
spec 22 8178 4690
spec 8326 51 8327
subst 8215 8220 8217 8323 8328
subst 8215 8217 8207 8218 8329
refl 8211
law 8331
subst 8214 8210 8207 8330 8332
+ 8197 1
+ 5 8324
= 8334 8335
spec 22 8179 4690
spec 8336 51 8337
subst 8206 8211 8208 8333 8338
subst 8206 8208 8181 8209 8339
refl 8202
law 8341
subst 8205 8201 8181 8340 8342
+ 8198 1
+ 51 8334
= 8344 8345
spec 6800 8180 6801
spec 8346 51 8347
subst 8200 8202 8182 8343 8348
s 8181
= 1 8199
+ 8181 0
s 8352
+ 8198 0
s 8354
= 8355 193
add0 8181
law 8357
refl 8353
law 8359
subst 8356 8352 8181 8358 8360
addS 8181 0
law 8362
subst 8200 8353 8350 8361 8363
refl 8191
law 8365
subst 8351 8191 8350 8364 8366
= 8188 193
= 8187 1
+ 1 8165
+ 1 8370
+ 51 8371
* 216 8372
+ 5 339
+ 5 8374
+ 51 8375
* 4909 8376
= 8377 1
+ 1 8176
+ 8372 8379
+ 5 8193
+ 8376 8381
= 8382 1
+ 8371 8379
+ 51 8384
+ 8375 8381
+ 51 8386
= 8387 216
= 8386 1
+ 8370 8379
+ 1 8390
+ 8374 8381
+ 5 8392
= 8393 8
= 8392 1
+ 8165 8379
+ 1 8396
+ 339 8381
+ 5 8398
= 8399 8
+ 339 8
+ 5 8237
= 8401 8402
spec 8244 1 8245
spec 8403 8176 8404
refl 8397
law 8406
subst 8400 8396 8178 8405 8407
+ 8374 1
= 8409 8402
spec 22 8165 4690
spec 8410 8379 8411
subst 8395 8397 8179 8408 8412
refl 8391
law 8414
subst 8394 8390 8179 8413 8415
+ 8375 1
+ 5 8409
= 8417 8418
spec 22 8370 4690
spec 8419 8379 8420
subst 8389 8391 8180 8416 8421
refl 8385
law 8423
subst 8388 8384 8180 8422 8424
+ 8376 1
+ 51 8417
= 8426 8427
spec 6800 8371 6801
spec 8428 8379 8429
subst 8383 8385 8181 8425 8430
* 51 8372
* 1 8372
+ 8432 8433
* 51 8376
* 5 8376
+ 8435 8436
= 8437 1
+ 8372 8433
+ 8376 8436
= 8440 8426
= 8436 1
* 1 8371
+ 52 8443
* 5 8375
+ 4741 8445
= 8446 1
+ 1 8443
+ 5 8445
= 8449 8
= 8445 1
* 1 8370
+ 8165 8452
* 5 8374
+ 339 8454
= 8455 8237
* 5 8
+ 339 59
= 8457 8458
spec 73 1 4795
spec 8459 8165 8460
refl 8453
law 8462
subst 8456 8452 8175 8461 8463
spec 8459 8370 8460
subst 8451 8453 8176 8464 8465
refl 8448
law 8467
subst 8450 8443 8176 8466 8468
+ 1 8445
= 8446 8470
refl 8444
law 8472
subst 8471 52 1 4803 8473
subst 8447 8448 8379 8469 8474
spec 4810 8371 4811
subst 8442 8444 8379 8475 8476
refl 8439
law 8478
subst 8441 8433 8379 8477 8479
+ 1 8436
= 8437 8481
= 8435 1
* 51 8371
+ 6924 8484
* 51 8375
+ 6924 8486
= 8487 1
+ 51 8484
+ 51 8486
= 8490 216
= 8486 1
* 51 8370
+ 55 8493
* 51 8374
+ 732 8495
= 8496 1
+ 1 8493
+ 5 8495
= 8499 8
= 8495 1
* 51 8165
+ 55 8502
* 51 339
+ 732 8504
= 8505 1
+ 1 8502
+ 5 8504
= 8508 8
spec 56 8165 975
refl 8507
law 8511
subst 8509 8502 8165 8510 8512
+ 1 8504
= 8505 8514
refl 8503
law 8516
subst 8515 55 1 5313 8517
subst 8506 8507 8370 8513 8518
spec 6209 1 6210
spec 6208 8165 8520
subst 8501 8503 8370 8519 8521
refl 8498
law 8523
subst 8500 8493 8370 8522 8524
+ 1 8495
= 8496 8526
refl 8494
law 8528
subst 8527 55 1 5313 8529
subst 8497 8498 8371 8525 8530
spec 6208 8370 8520
subst 8492 8494 8371 8531 8532
refl 8489
law 8534
subst 8491 8484 8371 8533 8535
+ 1 8486
= 8487 8537
refl 8485
law 8539
subst 8538 6924 51 6939 8540
subst 8488 8489 8372 8536 8541
spec 6946 8371 6947
subst 8483 8485 8372 8542 8543
refl 8434
law 8545
subst 8482 8432 8372 8544 8546
subst 8438 8439 8380 8480 8547
spec 4913 1 4914
spec 4912 8372 8549
subst 8378 8434 8380 8548 8550
subst 8378 8380 8181 8431 8551
* 216 8183
* 4909 8186
= 8554 4910
= 8186 1
* 216 216
* 4909 4909
= 8558 1
+ 216 8370
spec 6799 8370 7392
* 1 216
+ 6944 8562
* 51 4909
* 5 4909
+ 8564 8565
= 8566 1
+ 216 8562
+ 4909 8565
= 8569 6798
= 8565 1
+ 52 8165
+ 4741 339
+ 1 339
= 8573 8574
refl 8572
law 8576
subst 8575 52 1 4803 8577
spec 4810 1 4811
subst 8571 8572 8370 8578 8579
refl 8568
law 8581
subst 8570 8562 8370 8580 8582
+ 1 8565
= 8566 8584
= 8564 1
+ 6924 732
= 8587 1
+ 51 55
+ 51 732
= 8590 216
refl 8589
law 8592
subst 8591 55 1 5313 8593
+ 1 732
= 8587 8595
refl 6945
law 8597
subst 8596 6924 51 6939 8598
subst 8588 8589 216 8594 8599
spec 6946 1 6947
subst 8586 6945 216 8600 8601
refl 8563
law 8603
subst 8585 6944 216 8602 8604
subst 8567 8568 8560 8583 8605
spec 4912 216 8549
subst 8559 8563 8560 8606 8607
subst 8559 8560 8372 8561 8608
* 216 193
* 4909 6
= 8611 4910
refl 8610
law 8613
subst 8612 193 216 7415 8614
* 1 6
= 8186 8616
refl 8183
law 8618
subst 8617 193 216 7415 8619
subst 8556 8610 8557 8615 8620
subst 8556 8557 8372 8609 8621
refl 8553
law 8623
subst 8555 8183 8372 8622 8624
* 1 8186
= 8187 8626
refl 8184
law 8628
subst 8627 193 216 7415 8629
subst 8369 8553 8373 8625 8630
subst 8369 8373 8181 8552 8631
refl 8185
law 8633
subst 8368 8184 8181 8632 8634
subst 8190 8350 8191 8367 8635
subst 8190 8191 8182 8349 8636
subst 8189 8185 8182 8637 8634
+ 51 216
+ 51 8370
* 8639 8640
+ 51 4909
+ 51 8374
* 8642 8643
= 8644 1
+ 1 8379
+ 51 8646
+ 8640 8647
+ 5 8381
+ 51 8649
+ 8643 8650
= 8651 1
+ 8370 8647
+ 51 8653
+ 8374 8650
+ 51 8655
= 8656 216
= 8655 1
+ 8165 8647
+ 1 8659
+ 339 8650
+ 5 8661
= 8662 8
= 8661 1
+ 8165 8646
+ 51 8665
+ 339 8649
+ 51 8667
= 8668 216
= 8667 1
spec 8403 8379 8404
subst 8670 8397 8179 8408 8671
refl 8666
law 8673
subst 8669 8665 8179 8672 8674
spec 8239 8646 8246
subst 8664 8666 8207 8675 8676
refl 8660
law 8678
subst 8663 8659 8207 8677 8679
spec 8410 8647 8411
subst 8658 8660 8208 8680 8681
subst 8658 8208 8181 8209 8682
refl 8654
law 8684
subst 8657 8653 8181 8683 8685
+ 8643 1
+ 51 8409
= 8687 8688
spec 6800 8370 6801
spec 8689 8647 8690
subst 8652 8654 8182 8686 8691
* 51 8640
* 216 8640
+ 8693 8694
* 51 8643
* 4909 8643
+ 8696 8697
= 8698 1
+ 8640 8694
+ 8643 8697
= 8701 8687
= 8697 1
+ 1 8175
+ 8640 8704
+ 5 8192
+ 8643 8706
= 8707 1
+ 8370 8704
+ 51 8709
+ 8374 8706
+ 51 8711
= 8712 216
= 8711 1
+ 8165 8704
+ 1 8715
+ 339 8706
+ 5 8717
= 8718 8
spec 8403 8175 8404
refl 8716
law 8721
subst 8719 8715 8379 8720 8722
spec 8410 8704 8411
subst 8714 8716 8646 8723 8724
refl 8710
law 8726
subst 8713 8709 8646 8725 8727
spec 8689 8704 8690
subst 8708 8710 8647 8728 8729
* 1 8640
+ 8693 8731
* 5 8643
+ 8696 8733
= 8734 1
+ 8640 8731
+ 8643 8733
= 8737 8687
= 8733 1
+ 52 8452
+ 4741 8454
= 8741 1
+ 1 8452
+ 5 8454
= 8744 8
refl 8743
law 8746
subst 8745 8452 8175 8461 8747
+ 1 8454
= 8741 8749
refl 8740
law 8751
subst 8750 52 1 4803 8752
subst 8742 8743 8704 8748 8753
spec 4810 8370 4811
subst 8739 8740 8704 8754 8755
refl 8736
law 8757
subst 8738 8731 8704 8756 8758
+ 1 8733
= 8734 8760
= 8696 1
+ 6924 8493
+ 6924 8495
= 8764 1
+ 51 8493
+ 51 8495
= 8767 216
refl 8766
law 8769
subst 8768 8493 8370 8522 8770
= 8764 8526
refl 8763
law 8773
subst 8772 6924 51 6939 8774
subst 8765 8766 8640 8771 8775
spec 6946 8370 6947
subst 8762 8763 8640 8776 8777
refl 8732
law 8779
subst 8761 8693 8640 8778 8780
subst 8735 8736 8705 8759 8781
spec 4912 8640 8549
subst 8703 8732 8705 8782 8783
subst 8703 8705 8647 8730 8784
refl 8700
law 8786
subst 8702 8694 8647 8785 8787
+ 1 8697
= 8698 8789
refl 8695
law 8791
subst 8790 8693 8640 8778 8792
subst 8699 8700 8648 8788 8793
* 8642 1
+ 55 4910
= 8795 8796
spec 4913 216 4914
spec 8797 8640 8798
subst 8645 8695 8648 8794 8799
subst 8645 8648 8182 8692 8800
* 193 1
s 8802
* 8639 8803
* 8642 8172
= 8805 8795
= 8172 1
+ 8370 51
+ 8374 51
= 8809 1
+ 51 8165
+ 1 8811
spec 6241 8165 6243
+ 8165 51
+ 1 8814
+ 339 51
+ 5 8816
= 8817 8
= 8237 8574
spec 15 8165 975
spec 8819 51 8820
refl 8815
law 8822
subst 8818 8814 8811 8821 8823
spec 8410 51 8411
subst 8810 8815 8812 8824 8825
subst 8810 8812 8640 8813 8826
s 8370
= 1 8809
+ 8370 0
s 8830
+ 8374 0
s 8832
= 8833 193
add0 8370
law 8835
refl 8831
law 8837
subst 8834 8830 8370 8836 8838
addS 8370 0
law 8840
subst 8810 8831 8828 8839 8841
refl 8808
law 8843
subst 8829 8808 8828 8842 8844
= 8172 193
= 8171 1
* 216 1
* 4909 5
= 8849 1
+ 55 8165
+ 732 339
= 8852 8574
refl 8851
law 8854
subst 8853 55 1 5313 8855
spec 4912 1 8549
subst 8850 8851 8370 8856 8857
= 8171 64
refl 8802
law 8860
subst 8859 193 216 7415 8861
subst 8847 8848 8370 8858 8862
refl 8803
law 8864
subst 8846 8802 8370 8863 8865
subst 8807 8828 8808 8845 8866
subst 8807 8808 8640 8827 8867
refl 8804
law 8869
subst 8806 8803 8640 8868 8870
* 1 8172
= 8173 8872
s 193
= 8170 1
+ 216 51
+ 4909 51
= 8877 1
+ 51 7396
+ 51 7364
= 8880 216
refl 8879
law 8882
subst 8881 7396 216 7398 8883
spec 6799 51 7392
subst 8878 8879 8639 8884 8885
s 216
= 1 8877
+ 216 0
s 8889
+ 4909 0
s 8891
= 8892 193
add0 216
law 8894
refl 8890
law 8896
subst 8893 8889 216 8895 8897
addS 216 0
law 8899
subst 8878 8890 8887 8898 8900
refl 8876
law 8902
subst 8888 8876 8887 8901 8903
= 8170 193
refl 8874
law 8906
subst 8905 193 216 7415 8907
subst 8875 8887 8876 8904 8908
subst 8875 8876 8639 8886 8909
* 8874 8803
refl 8911
law 8912
subst 8873 8874 8639 8910 8913
subst 8174 8804 8641 8871 8914
subst 8174 8641 8182 8801 8915
subst 8174 8182 8185 8638 8916
subst 8168 193 5 8169 8917
mp 8161 8162 8918
intro 8919
mp 8158 975 8920
intro 8921
gen 8922
mp 196 8151 8923
intro 8924
dne 8925
intro 8926
gen 8927
mp 347 8149 8928
intro 8929
spec 198 1 975
= 0 1
imp 8932 89
imp 229 8933
spec 189 0 975
spec 8934 1 8935
mp 229 8936 975
subst 3484 1 0 975 3606
mp 8932 8937 8938
intro 8939
mp 192 8931 8940
intro 8941
gen 8942
mp 338 8930 8943
intro 8944
imp 316 89
all 8946
= 3269 17
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
imp 616 8952
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
* 193 5
spec 300 8958 975
spec 8957 17 8959
imp 624 89
all 8961
imp 8962 89
spec 8961 1 975
imp 3276 624
* 381 1
+ 8966 5
= 8967 512
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
imp 2103 8972
imp 8973 89
imp 8974 2523
all 8975
= 309 519
imp 8977 89
all 8978
imp 8979 89
imp 8980 89
imp 307 8981
imp 8982 89
= 519 318
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
imp 307 8988
imp 8989 89
imp 8983 8990
all 8991
all 8992
spec 329 112 975
spec 8993 17 8994
spec 8976 5 8995
spec 8965 1 8996
mp 316 8997 975
mp 325 8964 8998
intro 8999
mp 8963 975 9000
intro 9001
gen 9002
mp 8947 8960 9003
intro 9004
dne 9005
gen 9006
gen 9007
gen 9008
mp 336 8945 9009
intro 9010
mp 315 975 3415
intro 9012
dne 9013
mp 307 975 9014
mp 313 975 975
intro 9016
intro 9017
mp 315 975 9018
intro 9019
dne 9020
spec 464 1 975
= 364 1
= 1 3428
subst 9024 309 127 975 3439
subst 9023 309 318 3440 9025
mp 319 9022 9026
intro 9027
mp 466 975 9028
intro 9029
gen 9030
mp 312 9021 9031
intro 9032
dne 9033
mp 322 9015 9034
intro 9035
intro 9036
gen 9037
gen 9038
gen 9039
gen 9040
mp 330 9011 9041
intro 9042
= 289 168
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
imp 287 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 299 9053
all 9054
= 7 168
imp 9056 89
all 9057
imp 9058 89
+ 8152 5
= 9060 0
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
imp 9059 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
ind 299
+ 58 0
= 9072 0
imp 9073 89
all 9074
imp 9075 89
imp 9076 89
imp 220 9077
imp 9078 89
spec 9068 0 975
mp 220 975 7329
* 193 0
+ 9082 0
= 9083 0
spec 9074 0 975
* 6 0
+ 9086 0
= 9087 1
mul0 193
law 9089
add0 9082
law 9091
subst 9088 9082 0 9090 9092
mp 9084 9085 9093
intro 9094
mp 9076 9081 9095
intro 9096
mp 9079 9080 9097
intro 9098
mp 9070 9071 9099
+ 571 5
= 9101 283
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
imp 6410 9106
imp 9107 89
imp 9108 89
all 9109
imp 9110 89
mp 293 975 975
intro 9112
intro 9113
mp 295 975 9114
intro 9115
dne 9116
+ 3480 5
= 9118 561
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
imp 6505 9123
imp 9124 89
imp 9125 89
all 9126
imp 9127 89
= 6 283
imp 9129 89
+ 755 1
= 9131 561
imp 9132 89
all 9133
imp 9134 89
+ 571 168
= 9136 283
imp 9137 89
all 9138
imp 9139 89
imp 9140 89
imp 9135 9141
imp 9142 89
spec 9126 6 975
imp 7363 89
s 283
+ 9146 1
= 9147 5
imp 9148 89
all 9149
imp 9150 89
imp 9145 9151
imp 2548 9152
spec 210 6 975
spec 9153 283 9154
mp 2491 9155 975
mp 9130 9156 975
mp 9135 975 9157
+ 288 6
= 9159 168
spec 9138 1 975
+ 568 168
= 9162 1
s 289
s 3462
= 9165 193
refl 9164
law 9167
subst 9166 289 17 975 9168
addS 288 5
law 9170
subst 9163 9164 168 9169 9171
mp 9160 9161 9172
intro 9173
mp 9140 9158 9174
intro 9175
mp 9143 9144 9176
intro 9177
mp 9128 975 9178
intro 9179
+ 571 0
= 9181 283
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
imp 4246 9186
imp 9187 89
spec 9126 0 975
spec 220 112 975
mp 4246 975 9190
* 283 193
+ 9192 0
= 9193 168
spec 9183 193 975
+ 3912 0
= 9196 1
+ 288 283
= 3752 1
+ 64 1
+ 64 168
= 9200 9201
= 1 561
= 1 168
refl 6
law 9205
subst 9204 6 283 975 9206
refl 283
law 9208
subst 9203 283 6 9207 9209
+ 58 6
refl 9211
law 9212
subst 9202 6 283 9210 9213
subst 9199 9159 168 9172 9214
mulS 283 1
law 9216
add0 9192
law 9218
subst 9197 9192 9198 9217 9219
subst 9197 9198 168 9215 9220
mp 9194 9195 9221
intro 9222
mp 9185 9191 9223
intro 9224
mp 9188 9189 9225
intro 9226
mp 9128 975 9227
intro 9228
mp 9130 9180 9229
intro 9230
dne 9231
mp 9128 975 9232
intro 9233
gen 9234
mp 292 9117 9235
intro 9236
dne 9237
intro 9238
mp 295 975 3641
intro 9240
dne 9241
mp 287 9239 9242
mp 9111 975 9243
intro 9244
gen 9245
mp 298 975 9246
intro 9247
dne 9248
intro 9249
gen 9250
mp 9055 9100 9251
gen 9252
mp 301 9043 9253
intro 9254
= 8 283
imp 9256 89
all 9257
imp 9258 89
imp 9259 268
imp 229 9260
all 9261
imp 9262 272
imp 9263 89
imp 9264 89
imp 229 9265
imp 9266 89
imp 9267 89
all 9268
imp 9269 89
imp 280 9270
all 9271
= 8 0
imp 9273 89
all 9274
imp 9275 89
imp 9276 268
imp 229 9277
all 9278
imp 9279 200
imp 9280 89
imp 9281 89
imp 229 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
ind 280
= 59 168
imp 9289 89
all 9290
imp 9291 89
imp 9276 9292
imp 229 9293
all 9294
imp 102 89
imp 9295 9296
imp 9297 89
imp 9298 89
imp 220 9299
imp 9300 89
spec 9285 193 975
= 216 0
imp 9303 89
all 9304
imp 9305 89
spec 181 0 975
imp 108 229
imp 225 9308
all 9309
spec 125 51 975
spec 9310 1 9311
spec 9309 0 9312
mp 229 9313 975
mp 9276 9314 975
mp 9306 9307 9315
intro 9316
dne 9317
intro 9318
intro 9319
gen 9320
mp 9295 975 9321
mp 102 9322 3251
intro 9323
mp 9298 9081 9324
intro 9325
mp 9301 9302 9326
intro 9327
mp 9287 9288 9328
= 8 561
imp 9330 89
all 9331
imp 9332 89
imp 9333 268
imp 229 9334
all 9335
imp 635 89
imp 9336 9337
imp 9338 89
imp 9339 89
imp 229 9340
imp 9341 89
imp 9342 89
all 9343
imp 9344 89
* 5 168
= 216 9346
imp 9347 89
all 9348
imp 9349 89
* 17 283
= 59 9351
imp 9352 89
all 9353
imp 9354 89
imp 9259 9355
imp 229 9356
all 9357
= 113 9346
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
imp 9358 9363
imp 9364 89
imp 9365 89
imp 9350 9366
imp 9367 89
spec 9343 8616 975
= 216 168
imp 9370 89
all 9371
imp 9372 89
spec 236 1 975
spec 235 6 9374
mp 229 9375 975
spec 220 5 975
mp 9373 9376 9377
mp 9350 975 9378
imp 9204 89
= 70 112
imp 9381 89
all 9382
imp 9383 89
= 70 148
imp 9385 89
all 9386
imp 9387 89
imp 9384 9388
spec 249 1 975
spec 248 5 9390
spec 9389 168 9391
imp 363 416
imp 229 9393
spec 9394 1 975
mp 229 9395 975
spec 251 17 6628
spec 209 168 4018
mp 9259 9398 975
mp 9380 9399 975
mp 287 9397 9400
mp 264 9396 9401
mp 268 9392 9402
mp 9355 975 9403
intro 9404
= 64 9346
spec 9353 5 975
= 6753 9351
subst 3484 1 168 975 3606
* 1 283
= 288 9410
spec 66 168 975
spec 9411 5 9412
subst 9408 168 1 9409 9413
mp 9406 9407 9414
intro 9415
mp 9355 975 9416
intro 9417
mp 9380 9405 9418
intro 9419
dne 9420
intro 9421
intro 9422
gen 9423
mp 9358 975 9424
= 8 9346
imp 9426 89
all 9427
imp 9428 89
spec 2250 1 2251
spec 4185 8616 9430
mp 121 9431 975
spec 259 1 975
spec 258 6 9433
mp 9373 9434 9377
mp 9429 9432 9435
mp 9362 9425 9436
intro 9437
mp 9365 9379 9438
intro 9439
mp 9368 9369 9440
intro 9441
intro 9442
mp 121 975 975
intro 9444
intro 9445
mp 273 975 9446
intro 9447
dne 9448
mp 121 9443 9449
intro 9450
mp 271 975 975
intro 9452
intro 9453
mp 273 975 9454
intro 9455
dne 9456
mp 271 9451 9457
intro 9458
mp 274 975 975
intro 9460
intro 9461
mp 276 975 9462
intro 9463
dne 9464
mp 274 9459 9465
intro 9466
mp 276 975 2448
intro 9468
dne 9469
mp 229 9467 9470
intro 9471
mp 277 9472 975
mp 9345 975 9473
intro 9474
gen 9475
mp 279 975 9476
intro 9477
dne 9478
intro 9479
gen 9480
mp 9272 9329 9481
gen 9482
mp 282 9255 9483
intro 9484
+ 4744 1
= 9486 69
imp 9487 89
all 9488
imp 9489 89
= 25 4744
imp 9491 89
all 9492
imp 9493 89
= 113 5593
imp 9495 89
all 9496
imp 9497 89
+ 5593 1
= 9499 5
imp 9500 89
all 9501
imp 9502 89
imp 9503 121
imp 9498 9504
spec 4186 4741 4187
spec 9505 59 9506
= 5 4741
spec 4025 4741 4026
= 1 4744
refl 4741
law 9511
subst 9510 4741 5 4767 9512
mp 9508 9509 9513
mp 9494 9507 9514
= 9499 148
imp 9516 89
all 9517
imp 9518 89
imp 229 9519
imp 6436 9520
= 147 5604
imp 9522 89
all 9523
imp 9524 89
imp 108 9525
imp 4238 9526
all 9527
= 1535 112
imp 9529 89
all 9530
imp 9531 89
* 364 17
+ 9533 1
= 9534 148
imp 9535 89
all 9536
imp 9537 89
imp 108 9538
imp 9532 9539
all 9540
all 9541
spec 157 5 975
spec 9542 5 9543
spec 9528 51 9544
spec 9521 1 9545
mp 2483 9546 2485
mp 229 9547 975
mp 9490 9515 9548
intro 9549
gen 9550
gen 9551
mp 260 9485 9552
intro 9553
+ 7366 1
= 9555 7364
imp 9556 89
all 9557
imp 9558 89
= 5471 18
imp 9560 89
all 9561
imp 9562 89
imp 9563 4183
all 9564
spec 166 5 975
spec 9565 1 9566
spec 164 51 9567
= 169 7364
imp 9569 89
all 9570
imp 9571 89
= 9555 168
imp 9573 89
all 9574
imp 9575 89
+ 5756 1
= 9577 283
imp 9578 89
all 9579
imp 9580 89
= 9577 5
imp 9582 89
all 9583
imp 9584 89
imp 2548 9585
imp 9581 9586
+ 4922 1
= 9588 17
imp 9589 89
all 9590
imp 9591 89
= 9588 5
imp 9593 89
all 9594
imp 9595 89
imp 108 9596
imp 9592 9597
all 9598
spec 125 7364 975
spec 9599 6 9600
spec 9587 7396 9601
= 7364 6
imp 7368 9585
spec 110 7364 975
spec 9604 6 9605
subst 9204 6 4909 7385 9206
subst 7368 4909 6 9607 7365
mp 9603 9606 9608
mp 9576 9602 9609
= 7 7364
imp 9611 89
all 9612
imp 9613 89
= 665 168
imp 9615 89
all 9616
imp 9617 89
imp 186 2548
imp 9618 9619
spec 2561 193 2562
spec 9620 7396 9621
mp 173 9622 975
= 193 7396
imp 7395 186
spec 110 193 975
spec 9625 7396 9626
subst 7399 7396 216 7398 7413
subst 7395 216 7396 9628 7415
mp 9624 9627 9629
mp 9614 9623 9630
mp 9572 9610 9631
mp 9559 9568 9632
intro 9633
gen 9634
gen 9635
mp 253 9554 9636
intro 9637
= 5254 348
imp 9639 89
all 9640
imp 9641 89
* 112 64
= 9643 69
spec 9640 64 975
* 127 1501
= 9646 1
* 238 5
* 5604 17
= 9649 6753
refl 9648
law 9651
subst 9650 238 17 975 9652
= 1 9649
spec 6113 1 6114
spec 5639 5 9655
subst 9654 9648 9643 9656 9652
subst 9647 9648 69 9653 9657
mp 9644 9645 9658
intro 9659
mp 9642 975 9660
intro 9661
gen 9662
mp 241 975 9663
intro 9664
dne 9665
intro 9666
gen 9667
gen 9668
gen 9669
mp 250 9638 9670
intro 9671
+ 6924 1
= 9673 69
imp 9674 89
all 9675
imp 9676 89
= 216 6924
imp 9678 89
all 9679
imp 9680 89
= 9673 5
imp 9682 89
all 9683
imp 9684 89
imp 9685 229
imp 9681 9686
spec 9310 6924 9311
spec 9687 59 9688
= 51 6924
= 51 1
imp 9691 229
spec 110 51 975
spec 9692 6924 9693
= 1 6924
refl 6924
law 9696
subst 9695 6924 51 6939 9697
mp 9690 9694 9698
mp 9681 9689 9699
= 9673 148
imp 9701 89
all 9702
imp 9703 89
imp 229 9704
imp 493 9705
= 4258 5604
imp 9707 89
all 9708
imp 9709 89
imp 108 9710
imp 359 9711
all 9712
spec 4273 5 4274
spec 9713 51 9714
spec 9706 1 9715
mp 225 9716 975
mp 229 9717 975
mp 9677 9700 9718
intro 9719
intro 9720
gen 9721
gen 9722
mp 237 9672 9723
intro 9724
imp 97 220
spec 175 0 975
spec 9726 1 9727
mp 97 9728 6392
gen 9729
mp 221 9725 9730
intro 9731
spec 2561 1 2562
spec 6386 5 9733
spec 2977 1 2978
mp 108 9735 975
mp 187 9736 975
mp 186 9734 9737
mp 204 9738 975
mp 2539 2540 9739
intro 9740
dne 9741
intro 9742
intro 9743
gen 9744
gen 9745
mp 215 9732 9746
intro 9747
mp 192 8931 975
= 562 112
imp 9750 89
all 9751
imp 9752 89
spec 9751 1 975
+ 561 5
= 9755 1
= 1 133
refl 135
law 9758
subst 9757 135 17 975 9759
subst 4559 17 135 9760 4566
= 9755 128
+ 51 2257
+ 112 193
+ 127 6
= 1 9765
= 9765 1
+ 112 216
+ 127 4909
= 9769 1
+ 51 113
+ 51 2047
= 9772 216
spec 5147 1 5148
refl 9771
law 9775
subst 9773 113 2257 9774 9776
+ 127 216
+ 51 128
= 9778 9779
spec 5159 51 5160
spec 9780 1 9781
subst 9770 9771 9763 9777 9782
= 9765 128
refl 9764
law 9785
subst 9784 193 216 7415 9786
subst 9767 9768 9763 9783 9787
subst 9766 9764 9763 9788 9786
+ 5548 1
+ 4890 5
= 9791 1
+ 4890 1
= 9793 9779
spec 6800 112 6801
spec 9794 1 9795
subst 9792 9771 9763 9777 9796
= 9755 13
refl 665
law 9799
subst 9798 283 5548 5774 9800
subst 9756 9790 9763 9797 9801
subst 9756 9763 9764 9789 9802
subst 9762 193 5 8169 9803
subst 9756 135 17 9761 9804
mp 6381 9754 9805
intro 9806
mp 9753 975 9807
intro 9808
gen 9809
mp 196 9749 9810
intro 9811
dne 9812
mp 6384 975 9813
intro 9814
= 112 1
= 112 113
= 1 5760
refl 7371
law 9819
subst 9818 7371 17 7786 9820
subst 9817 0 1 8938 9821
subst 9816 25 5 975 9822
mp 37 975 9823
intro 9824
dne 9825
mp 6384 975 9826
intro 9827
mp 192 9815 9828
intro 9829
dne 9830
mp 6384 975 9831
intro 9832
gen 9833
mp 107 975 9834
intro 9835
dne 9836
intro 9837
intro 9838
gen 9839
gen 9840
mp 211 9748 9841
intro 9842
imp 186 89
= 8 168
imp 9845 89
all 9846
imp 9847 89
imp 9844 9848
all 9849
imp 206 9850
all 9851
imp 97 89
imp 9853 9276
all 9854
ind 206
mp 97 975 6392
intro 9857
dne 9858
intro 9859
gen 9860
mp 9855 9856 9861
= 25 283
imp 9863 89
all 9864
imp 9865 89
spec 175 1 975
spec 174 17 9867
imp 9337 363
spec 9869 1 975
= 562 6
imp 9871 89
all 9872
imp 9873 89
imp 635 9874
spec 175 17 975
spec 9875 1 9876
mp 121 9877 975
subst 2558 193 5 8169 9878
mp 6384 975 9879
intro 9880
mp 272 9870 9881
mp 264 9868 9882
subst 9333 193 5 8169 9883
mp 9866 975 9884
intro 9885
gen 9886
mp 196 9749 9887
intro 9888
dne 9889
mp 9848 975 9890
intro 9891
spec 97 6 975
subst 9259 0 1 8938 9893
mp 9848 975 9894
intro 9895
mp 192 9892 9896
intro 9897
dne 9898
intro 9899
gen 9900
intro 9901
gen 9902
mp 9852 9862 9903
mp 207 9843 9904
intro 9905
= 193 0
imp 9907 89
= 6 193
imp 9909 89
all 9910
imp 9911 89
imp 9908 9912
imp 198 9913
all 9914
= 0 0
imp 9916 89
= 0 193
imp 9918 89
all 9919
imp 9920 89
imp 9917 9921
ind 198
refl 0
law 9924
mp 9916 975 9925
intro 9926
dne 9927
intro 9928
mp 9922 9923 9929
= 193 193
spec 9910 1 975
refl 193
law 9933
mp 9931 9932 9934
intro 9935
intro 9936
intro 9937
gen 9938
mp 9915 9930 9939
mp 199 9906 9940
intro 9941
mp 186 9734 975
spec 110 1 975
spec 109 5 9944
subst 3008 5 1 975 3010
mp 3484 9945 9946
mp 204 9943 9947
mp 2539 2540 9948
intro 9949
intro 9950
gen 9951
gen 9952
mp 190 9942 9953
intro 9954
nz 1
law 9956
+ 5 193
= 9958 7369
+ 1 6
= 9960 7401
= 6 0
imp 9961 9962
+ 1 168
= 9964 13
= 168 5
imp 9965 9966
all 9967
spec 46 193 975
spec 9968 0 9969
spec 9963 5 9970
+ 17 6
= 9972 1
= 1 7371
refl 7369
law 9975
subst 9974 7369 5 7375 9976
subst 7347 5 7369 9977 975
+ 17 4909
= 9979 1
+ 17 216
= 9981 7357
spec 5000 51 5001
spec 9982 1 9983
subst 9980 6240 7344 7355 9984
= 9972 25
refl 9958
law 9987
subst 9986 193 216 7415 9988
subst 9973 6239 7344 9985 9989
subst 9973 7344 7 7390 9990
subst 9973 7 7369 9978 9991
mp 9959 9971 9992
mp 9907 9957 9993
mp 89 975 9994
intro 9995
gen 9996
mp 179 975 9997
intro 9998
dne 9999
intro 10000
gen 10001
mp 182 9955 10002
intro 10003
spec 9616 1 975
+ 283 5
= 10006 193
= 1 135
refl 25
law 10009
subst 10008 25 5 975 10010
subst 3008 5 25 10011 3010
= 10006 1
+ 51 42
s 25
s 135
= 1 10016
= 10016 1
+ 42 51
+ 5 112
+ 10020 51
= 10021 1
+ 1 7348
spec 6241 17 6243
+ 1 7366
+ 5 5756
= 10026 8
refl 10025
law 10028
subst 10027 7366 7348 7781 10029
+ 10020 1
= 10031 4998
spec 22 17 4690
spec 10032 51 10033
subst 10022 10025 10023 10030 10034
subst 10022 10023 10014 10024 10035
s 42
= 1 10021
+ 42 0
s 10039
+ 10020 0
s 10041
= 10042 193
add0 42
law 10044
refl 10040
law 10046
subst 10043 10039 42 10045 10047
addS 42 0
law 10049
subst 10022 10040 10037 10048 10050
refl 10019
law 10052
subst 10038 10019 10037 10051 10053
= 10016 193
spec 2258 1 2259
refl 10015
law 10057
subst 10055 25 42 10056 10058
subst 10018 10037 10019 10054 10059
subst 10018 10019 10014 10036 10060
subst 10017 10015 10014 10061 10058
+ 5548 5
= 10063 1
+ 51 135
= 10065 216
refl 7357
law 10067
subst 10066 25 42 10056 10068
= 9790 9771
spec 6800 17 6801
spec 10070 1 10071
subst 10064 7357 10014 10069 10072
= 10006 13
refl 169
law 10075
subst 10074 168 7348 7796 10076
subst 10013 7356 10014 10073 10077
subst 10013 10014 10015 10062 10078
subst 10007 25 5 10012 10079
mp 170 10005 10080
intro 10081
mp 9618 975 10082
intro 10083
gen 10084
mp 107 975 10085
intro 10086
dne 10087
intro 10088
gen 10089
gen 10090
mp 176 10004 10091
intro 10092
spec 130 1 975
+ 113 5
= 10095 18
= 5471 113
= 2047 112
imp 10097 10098
= 1870 8
= 1869 5
imp 10100 10101
all 10102
spec 40 113 975
spec 10103 17 10104
spec 10099 5 10105
+ 2047 17
= 10107 1
+ 1 10020
+ 133 5
= 1 10110
= 10110 1
+ 17 127
+ 10113 5
= 10114 1
+ 5 2257
spec 32 112 5016
+ 17 2047
= 10118 25
refl 4998
law 10120
subst 10119 113 2257 9774 10121
+ 10113 1
+ 17 128
= 10123 10124
spec 4647 112 4648
spec 10125 1 10126
subst 10115 4998 10116 10122 10127
subst 10115 10116 10109 10117 10128
= 10110 13
spec 5147 5 5148
refl 159
law 10132
subst 10130 135 10020 10131 10133
subst 10112 10031 10109 10129 10134
subst 10111 159 10109 10135 10133
+ 2257 5
+ 5 127
+ 10138 17
= 10139 1
+ 1 135
+ 5 133
= 10142 8
refl 10141
law 10144
subst 10143 135 10020 10131 10145
+ 10138 1
= 10147 5168
spec 22 112 4690
spec 10148 5 10149
subst 10140 10141 10109 10146 10150
= 10107 42
refl 10095
law 10153
subst 10152 113 2257 9774 10154
subst 10108 10137 10109 10151 10155
subst 10108 10109 159 10136 10156
subst 10108 159 18 975 10157
mp 10096 10106 10158
mp 114 10094 10159
intro 10160
mp 132 975 10161
intro 10162
gen 10163
mp 162 975 10164
intro 10165
dne 10166
intro 10167
gen 10168
gen 10169
gen 10170
mp 167 10093 10171
intro 10172
* 364 112
+ 10174 1
= 10175 146
imp 10176 89
all 10177
imp 10178 89
* 512 127
+ 10180 1
= 10181 10174
imp 10182 89
all 10183
imp 10184 89
+ 5383 5254
+ 10174 10186
= 10187 146
spec 10183 10186 975
+ 5406 64
+ 10180 10190
= 10191 5897
= 1 4529
refl 475
law 10194
subst 10193 475 127 975 10195
subst 3430 127 475 10196 3432
* 4529 5
+ 5406 10198
+ 10180 10199
* 4529 1
= 10200 10201
= 1 2047
refl 113
law 10204
subst 10203 113 17 975 10205
subst 4559 17 113 10206 4566
= 10200 1
+ 5383 5519
+ 4571 10209
+ 64 10210
* 475 113
* 4529 2047
= 1 10213
= 10213 1
+ 5 364
* 10216 2257
+ 17 512
* 10218 10138
= 10219 1
+ 64 5383
+ 4571 5519
+ 10221 10222
+ 1501 5406
* 127 512
+ 4590 10225
+ 10224 10226
= 10227 1
+ 5383 10222
+ 64 10229
+ 5406 10226
+ 1501 10231
= 10232 5423
+ 5406 4617
+ 4590 6785
= 10234 10235
spec 7840 4571 7841
spec 10236 5519 10237
refl 10230
law 10239
subst 10233 10229 10210 10238 10240
+ 10224 1
+ 1501 6785
= 10242 10243
spec 5539 5383 5540
spec 10244 10222 10245
subst 10228 10230 10211 10241 10246
* 5 2257
* 364 2257
+ 10248 10249
* 17 10138
* 512 10138
+ 10251 10252
= 10253 1
+ 10221 10249
+ 10224 10252
= 10256 10242
= 10252 1
+ 4906 10174
+ 5227 10180
= 10260 1
+ 4571 10174
+ 4590 10180
= 10263 4617
spec 5234 112 5235
refl 10262
law 10266
subst 10264 10174 5519 10265 10267
+ 1 10180
= 10260 10269
refl 10259
law 10271
subst 10270 4906 4571 5236 10272
subst 10261 10262 10222 10268 10273
* 512 8
+ 5227 5233
= 10275 10276
* 519 8
* 519 5
+ 10279 7984
= 10278 10280
all 10281
spec 74 364 975
spec 10282 1 10283
spec 10277 112 10284
subst 10258 10259 10222 10274 10285
refl 10255
law 10287
subst 10257 10249 10222 10286 10288
+ 1 10252
= 10253 10290
= 10251 1
+ 59 5383
+ 69 5406
= 10294 7660
refl 10293
law 10296
subst 10295 59 64 6844 10297
spec 4758 1 4759
spec 72 112 10299
subst 10292 10293 10221 10298 10300
refl 10250
law 10302
subst 10291 10248 10221 10301 10303
subst 10254 10255 10223 10289 10304
* 10218 1
+ 70 5233
= 10306 10307
* 135 1
+ 238 59
= 10309 10310
all 10311
spec 80 5 975
spec 10312 364 10313
spec 10308 2257 10314
subst 10220 10250 10223 10305 10315
subst 10220 10223 10211 10247 10316
* 10216 113
* 10218 2047
= 10319 10306
refl 10318
law 10321
subst 10320 113 2257 9774 10322
* 1 2047
= 10213 10324
spec 4852 5 4853
refl 10212
law 10327
subst 10325 475 10216 10326 10328
subst 10215 10318 10217 10323 10329
subst 10215 10217 10211 10317 10330
subst 10214 10212 10211 10331 10328
+ 4571 5383
+ 64 10333
+ 5519 10334
+ 4590 5406
+ 1501 10336
+ 10225 10337
= 10338 1
+ 5519 10333
+ 64 10340
+ 10225 10336
+ 1501 10342
= 10343 5423
= 10342 1
+ 5519 5383
+ 4571 10346
+ 10225 5406
+ 4590 10348
= 10349 4617
+ 10225 1
+ 1 10225
= 10351 10352
spec 15 5519 975
spec 10353 5383 10354
refl 10347
law 10356
subst 10350 10346 10209 10355 10357
+ 10225 4617
+ 4590 10351
= 10359 10360
* 364 519
+ 10362 8
+ 10362 1
+ 5 10364
= 10363 10365
all 10366
spec 34 5519 975
spec 10367 4571 10368
spec 10361 5383 10369
subst 10345 10347 10210 10358 10370
refl 10341
law 10372
subst 10344 10340 10210 10371 10373
+ 10225 5423
+ 1501 10351
= 10375 10376
spec 10367 64 10368
spec 10377 10333 10378
subst 10339 10341 10211 10374 10379
* 475 1
+ 5383 10381
+ 5519 10382
+ 10225 10199
= 10384 10351
= 10199 1
+ 64 4571
+ 5383 10387
+ 1501 4590
+ 5406 10389
= 10390 1
+ 5383 4571
+ 64 10392
+ 5406 4590
+ 1501 10394
= 10395 5423
spec 7661 4571 7662
refl 10393
law 10398
subst 10396 10392 10333 10397 10399
+ 5406 5423
= 10401 10243
spec 7840 64 7841
spec 10402 4571 10403
subst 10391 10393 10334 10400 10404
= 10199 6785
= 10198 1
* 10216 1
* 10218 5
= 10409 1
+ 59 4906
+ 69 5227
= 10412 1
+ 64 4906
+ 1501 5227
= 10415 5423
refl 10414
law 10417
subst 10416 4906 4571 5236 10418
= 10412 5240
refl 10411
law 10421
subst 10420 59 64 6844 10422
subst 10413 10414 10387 10419 10423
spec 10308 1 10314
subst 10410 10411 10387 10424 10425
= 10198 64
refl 10381
law 10428
subst 10427 475 10216 10326 10429
subst 10407 10408 10387 10426 10430
refl 10382
law 10432
subst 10406 10381 10387 10431 10433
subst 10386 10388 10334 10405 10434
refl 10383
law 10436
subst 10385 10382 10334 10435 10437
+ 1 10199
= 10200 10439
+ 10174 10382
refl 10441
law 10442
subst 10440 10174 5519 10265 10443
subst 10208 10383 10335 10438 10444
subst 10208 10335 10211 10380 10445
subst 10208 10211 10212 10332 10446
subst 10202 113 17 10207 10447
subst 10192 475 127 10197 10448
mp 10188 10189 10449
intro 10450
mp 10185 975 10451
intro 10452
gen 10453
mp 116 975 10454
intro 10455
dne 10456
mp 10179 975 10457
intro 10458
gen 10459
mp 131 975 10460
intro 10461
dne 10462
intro 10463
intro 10464
gen 10465
gen 10466
gen 10467
gen 10468
mp 158 10173 10469
intro 10470
+ 364 112
+ 10472 1
= 10473 133
imp 10474 89
all 10475
imp 10476 89
+ 512 127
+ 10478 1
= 10479 10472
imp 10480 89
all 10481
imp 10482 89
+ 10472 8
= 10484 133
spec 10481 8 975
+ 10478 18
= 10487 2257
+ 4529 1
= 10487 10489
= 10487 1
+ 112 364
+ 5 10492
+ 1 10493
+ 475 113
+ 4529 2047
= 1 10496
= 10496 1
+ 10216 2257
+ 10218 10138
= 10500 1
+ 1 10492
+ 5 10502
spec 32 10492 5016
+ 364 2257
+ 5 10505
+ 512 10138
+ 17 10507
= 10508 25
= 10507 1
+ 1 10472
+ 5 10478
= 10512 8
spec 4852 112 4853
refl 10511
law 10515
subst 10513 10472 10492 10514 10516
+ 512 8
+ 5 1019
= 10518 10519
+ 519 8
+ 5 1183
= 10521 10522
all 10523
spec 34 364 975
spec 10524 1 10525
spec 10520 112 10526
subst 10510 10511 10502 10517 10527
refl 10506
law 10529
subst 10509 10505 10502 10528 10530
+ 10218 1
+ 17 1019
= 10532 10533
spec 4647 364 4648
spec 10534 2257 10535
subst 10501 10506 10503 10531 10536
subst 10501 10503 10494 10504 10537
+ 10216 113
+ 10218 2047
= 10540 10532
refl 10539
law 10542
subst 10541 113 2257 9774 10543
+ 1 2047
= 10496 10545
refl 10495
law 10547
subst 10546 475 10216 10326 10548
subst 10498 10539 10499 10544 10549
subst 10498 10499 10494 10538 10550
subst 10497 10495 10494 10551 10548
+ 10492 13
+ 127 512
+ 10554 4699
= 10555 1
+ 1 10216
+ 112 10557
+ 5 10218
+ 127 10559
= 10560 1
+ 112 10216
+ 1 10562
+ 127 10218
+ 5 10564
= 10565 8
+ 127 25
= 10567 10124
spec 5159 5 5160
spec 10568 364 10569
refl 10563
law 10571
subst 10566 10562 10493 10570 10572
spec 5169 10216 5170
subst 10561 10563 10494 10573 10574
+ 364 13
+ 112 10576
+ 512 4699
+ 127 10578
= 10579 128
= 10578 1
+ 1 475
+ 5 4529
= 10583 8
refl 10582
law 10585
subst 10584 475 10216 10326 10586
spec 10520 5 10526
subst 10581 10582 10557 10587 10588
refl 10577
law 10590
subst 10580 10576 10557 10589 10591
+ 10554 1
+ 127 1019
= 10593 10594
+ 475 1
= 10596 5156
all 10597
spec 23 112 975
spec 10598 364 10599
spec 10595 13 10600
subst 10556 10577 10558 10592 10601
subst 10556 10558 10494 10575 10602
+ 10492 8
+ 10554 18
= 10605 10593
refl 10604
law 10607
subst 10606 8 13 4958 10608
+ 1 18
= 10487 10610
refl 10484
law 10612
subst 10611 10472 10492 10514 10613
subst 10491 10604 10553 10609 10614
subst 10491 10553 10494 10603 10615
subst 10491 10494 10495 10552 10616
subst 10490 113 17 10207 10617
subst 10488 475 127 10197 10618
mp 10485 10486 10619
intro 10620
mp 10483 975 10621
intro 10622
gen 10623
mp 116 975 10624
intro 10625
dne 10626
mp 10477 975 10627
intro 10628
gen 10629
mp 131 975 10630
intro 10631
dne 10632
intro 10633
intro 10634
gen 10635
gen 10636
gen 10637
gen 10638
mp 145 10471 10639
intro 10640
= 5167 17
spec 9530 8 975
+ 364 18
= 10644 1
= 10644 13
= 1 1869
subst 10647 2047 112 975 2054
refl 112
law 10649
subst 6583 112 2047 10648 10650
+ 1 10138
+ 1869 5
= 1 10653
= 10653 1
+ 2254 5
= 10656 1
+ 5 3464
spec 32 127 5016
+ 17 475
= 10660 25
spec 4923 1 4924
refl 5168
law 10663
subst 10661 128 3464 10662 10664
+ 2254 1
+ 17 1535
= 10666 10667
spec 4647 127 4648
spec 10668 1 10669
subst 10657 5168 10658 10665 10670
subst 10657 10658 10652 10659 10671
= 10653 13
spec 4923 5 4924
refl 5471
law 10675
subst 10673 2047 10138 10674 10676
subst 10655 10147 10652 10672 10677
subst 10654 5471 10652 10678 10676
+ 127 13
+ 364 4699
= 10681 1
+ 5 1869
= 10683 8
refl 10545
law 10685
subst 10684 2047 10138 10674 10686
all 10520
spec 34 127 975
spec 10688 1 10689
spec 5158 5 10690
subst 10682 10545 10652 10687 10691
= 10644 1535
refl 5167
law 10694
subst 10693 8 13 4958 10695
subst 10645 10680 10652 10692 10696
subst 10645 10652 5471 10679 10697
subst 10646 2047 112 10651 10698
subst 10645 113 17 10207 10699
mp 10642 10643 10700
intro 10701
mp 9532 975 10702
intro 10703
gen 10704
mp 116 975 10705
intro 10706
dne 10707
mp 4183 975 10708
intro 10709
gen 10710
mp 116 975 10711
intro 10712
dne 10713
intro 10714
intro 10715
gen 10716
gen 10717
gen 10718
mp 126 10641 10719
intro 10720
= 7369 1
spec 106 0 975
= 7371 1
subst 10724 5 1 975 7375
mp 10722 10723 10725
intro 10726
intro 10727
gen 10728
gen 10729
mp 111 10721 10730
intro 10731
= 7396 193
spec 100 51 975
= 1 6
subst 10735 193 216 7415 9934
subst 7400 216 193 10736 7398
mp 10733 10734 10737
intro 10738
gen 10739
mp 103 10732 10740
intro 10741
spec 95 1 975
spec 3 1 975
mp 3 10743 10744
intro 10745
gen 10746
mp 98 10742 10747
intro 10748
= 7401 1
spec 90 0 975
mp 10750 10751 7405
intro 10752
gen 10753
mp 93 10749 10754
intro 10755
* 69 193
* 5 193
* 17 10758
= 10757 10759
imp 84 10760
all 10761
* 59 0
* 1 0
* 5 10764
= 10763 10765
ind 84
* 69 0
= 10768 1
* 5 0
* 17 0
= 10771 70
= 1 10770
mul0 1
law 10774
refl 10764
law 10776
subst 10773 10764 0 10775 10777
refl 10770
law 10779
subst 10772 0 10764 10778 10780
= 1 10771
mul0 5
law 10783
subst 10782 10770 0 10784 10780
subst 8932 10770 10765 10781 10785
mul0 59
law 10787
subst 10769 0 10765 10786 10788
mp 10766 10767 10789
* 348 6
= 10791 1
+ 82 69
* 348 5
+ 10794 348
= 10795 1
+ 83 69
+ 8091 348
= 10798 1
+ 59 5
* 17 10800
+ 69 17
* 112 10802
= 10803 238
* 17 6
= 1 10805
mulS 5 1
law 10807
refl 10758
law 10809
subst 10806 10758 10800 10808 10810
refl 10801
law 10812
subst 10804 10800 10758 10811 10813
= 1 10803
+ 69 1
* 112 10816
+ 8091 238
= 10817 10818
spec 5607 59 5608
spec 10819 5 10820
subst 10815 10801 10797 10821 10813
subst 10799 10801 10759 10814 10822
= 10795 7149
refl 10793
law 10825
subst 10824 82 83 975 10826
subst 10796 10797 10759 10823 10827
mulS 69 1
law 10829
subst 10792 10793 10759 10828 10830
intro 10831
gen 10832
mp 10762 10790 10833
gen 10834
gen 10835
mp 87 10756 10836
intro 10837
+ 112 17
* 10839 5
= 10840 1
* 1 18
* 5 10839
= 10843 1
+ 6753 64
+ 5383 1501
= 10846 1
+ 70 64
+ 148 1501
+ 148 1
= 10849 10850
spec 66 1 975
spec 65 5 10852
refl 10848
law 10854
subst 10851 64 59 10853 10855
+ 1 1501
= 10846 10857
spec 65 17 10852
refl 10845
law 10860
subst 10858 6753 70 10859 10861
subst 10847 10848 77 10856 10862
* 5 113
+ 5383 59
= 10864 10865
spec 73 17 4795
spec 10866 5 10867
subst 10844 10845 77 10863 10868
* 10839 1
* 1 10839
= 10870 10871
spec 66 18 975
spec 10872 1 10873
subst 10841 10842 77 10869 10874
gen 10875
gen 10876
gen 10877
mp 81 10838 10878
intro 10879
* 17 9958
* 17 193
+ 69 10882
= 10881 10883
imp 72 10884
all 10885
* 5 7401
+ 59 10770
= 10887 10888
ind 72
* 17 7369
= 10891 1
= 69 1
+ 59 0
+ 69 0
= 10895 10816
refl 10894
law 10897
subst 10896 0 10770 10785 10898
= 1 10895
add0 59
law 10901
subst 10900 10894 59 10902 10898
subst 10893 10894 10888 10899 10903
= 10891 70
refl 10887
law 10906
subst 10905 7401 1 7405 10907
subst 10892 59 10888 10904 10908
mp 10889 10890 10909
* 112 9972
= 10911 1
* 17 9
s 18
* 112 10914
= 10915 1
+ 68 17
* 112 18
+ 10918 112
= 10919 1
+ 71 17
+ 348 148
+ 10922 112
= 10923 1
+ 70 17
+ 69 10925
+ 148 112
+ 348 10927
+ 348 1
= 10928 10929
* 112 6
= 1 10931
mulS 17 1
law 10933
refl 10882
law 10935
subst 10932 10882 10925 10934 10936
refl 10926
law 10938
subst 10930 10925 10882 10937 10939
+ 10922 1
+ 348 10850
= 10941 10942
+ 5378 5
+ 10944 1
+ 5378 8
= 10945 10946
all 10947
spec 23 69 975
spec 10948 70 10949
spec 10943 17 10950
subst 10924 10926 10883 10940 10951
= 10919 2257
refl 10917
law 10954
subst 10953 68 71 975 10955
subst 10920 10921 10883 10952 10956
mulS 17 8
law 10958
subst 10916 10917 10883 10957 10959
= 10911 238
addS 5 1
law 10962
refl 10881
law 10964
subst 10961 9958 9 10963 10965
subst 10912 10913 10883 10960 10966
intro 10967
gen 10968
mp 10886 10910 10969
gen 10970
gen 10971
mp 75 10880 10972
intro 10973
= 10758 8958
imp 65 10975
all 10976
= 10764 48
ind 65
= 10770 1
* 0 5
= 1 10981
spec 49 1 975
refl 48
law 10984
subst 10982 48 0 10983 10985
subst 10980 0 48 10986 10775
mp 10978 10979 10987
= 10805 1
= 10802 1
+ 64 5
* 6 17
= 1 10992
spec 62 1 975
spec 61 5 10994
refl 8958
law 10996
subst 10993 8958 10991 10995 10997
= 10802 42
refl 10800
law 11000
subst 10999 59 64 975 11001
subst 10990 10991 8958 10998 11002
subst 10989 10800 8958 11003 10808
intro 11004
gen 11005
mp 10977 10988 11006
gen 11007
mp 67 10974 11008
intro 11009
* 6 193
+ 10758 193
= 11011 11012
imp 61 11013
all 11014
+ 10764 0
= 9082 11016
ind 61
= 9086 1
+ 10770 0
= 1 11020
add0 10764
law 11022
refl 11016
law 11024
subst 11021 11016 10764 11023 11025
subst 8932 10764 11016 11026 10778
subst 11019 0 11016 11027 9090
mp 11017 11018 11028
* 168 6
= 11030 1
+ 752 168
= 11032 1
+ 60 6
+ 69 5
+ 11035 168
= 11036 1
+ 60 5
s 11038
+ 11035 17
s 11040
= 11041 1
+ 10800 1
s 11043
+ 10802 5
s 11045
= 11046 1
+ 10800 193
+ 10802 6
= 11049 9960
refl 11048
law 11051
subst 11050 10800 10758 10811 11052
= 1 11049
addS 10800 1
law 11055
subst 11054 11048 11044 11056 11052
subst 11047 11048 11012 11053 11057
= 11041 193
+ 11035 1
+ 10816 5
= 11060 11061
+ 445 1
+ 10929 5
= 11063 11064
all 11065
spec 29 59 975
spec 11066 1 11067
spec 11062 5 11068
refl 11039
law 11070
subst 11059 11038 11043 11069 11071
subst 11042 11044 11012 11058 11072
addS 60 5
law 11074
subst 11037 11039 11012 11073 11075
= 11032 9964
subst 11077 58 60 975 9213
subst 11033 11034 11012 11076 11078
mulS 6 1
law 11080
subst 11031 9211 11012 11079 11081
intro 11082
gen 11083
mp 11015 11029 11084
gen 11085
mp 63 11010 11086
intro 11087
* 51 193
= 11089 193
imp 56 11090
all 11091
* 51 0
= 11093 0
ind 56
mul0 51
law 11096
mp 11094 11095 11097
* 51 6
= 11099 1
+ 55 51
+ 732 51
= 11102 1
+ 55 0
s 11104
+ 732 0
s 11106
= 11107 1
s 55
= 733 193
refl 11109
law 11111
subst 11110 55 1 975 11112
= 11107 193
add0 55
law 11115
refl 11105
law 11117
subst 11114 11104 55 11116 11118
subst 11108 11109 193 11113 11119
addS 55 0
law 11121
subst 11103 11105 193 11120 11122
mulS 51 1
law 11124
subst 11100 11101 193 11123 11125
intro 11126
gen 11127
mp 11092 11098 11128
mp 57 11088 11129
intro 11130
= 4741 1
+ 10764 1
+ 10770 5
= 11134 1
= 11134 13
refl 11133
law 11137
subst 11136 10764 0 10775 11138
subst 11135 2 1 10744 11139
mulS 1 0
law 11141
subst 11132 11133 1 11140 11142
gen 11143
mp 54 11131 11144
intro 11145
* 0 193
= 11147 0
imp 49 11148
all 11149
* 0 0
= 11151 0
ind 49
mul0 0
law 11154
mp 11152 11153 11155
* 0 6
= 11157 1
+ 48 0
+ 10981 0
= 11160 1
add0 48
law 11162
subst 11161 48 0 975 11163
mulS 0 1
law 11165
subst 11158 11159 0 11164 11166
intro 11167
gen 11168
mp 11150 11156 11169
mp 50 11146 11170
intro 11171
= 113 25
imp 11173 3461
= 128 8
= 127 5
imp 11175 11176
all 11177
spec 40 17 975
spec 11178 5 11179
spec 11174 1 11180
= 135 1
= 10020 1
spec 14 5 7397
subst 11183 13 8 11184 975
subst 11182 42 8 11185 10056
mp 36 11181 11186
intro 11187
gen 11188
gen 11189
gen 11190
mp 47 11172 11191
intro 11192
+ 17 193
= 11194 9958
imp 11195 37
imp 38 11196
all 11197
= 7369 7401
imp 11199 104
ind 38
subst 10724 7401 1 7405 975
subst 2974 7369 1 11202 9977
intro 11203
mp 11200 11201 11204
= 10015 9
inj 25 8
law 11207
+ 112 6
= 11209 1
subst 11210 9958 9 10963 975
= 1 11209
addS 17 1
law 11213
refl 11194
law 11215
subst 11212 11194 10015 11214 11216
subst 10018 11194 9 11211 11217
mp 11206 11208 11218
mp 36 975 11219
intro 11220
intro 11221
gen 11222
mp 11198 11205 11223
gen 11224
gen 11225
mp 41 11193 11226
intro 11227
+ 112 18
= 11229 1
+ 10839 5
= 11231 1
+ 4699 1
+ 17 112
+ 11234 1
= 11235 5450
spec 4647 17 4648
spec 11236 1 11237
= 11231 13
spec 2258 5 2259
refl 19
law 11241
subst 11239 18 4699 11240 11242
subst 11232 11233 31 11238 11243
= 1 11231
+ 10839 1
= 11246 5449
spec 5473 5 5474
spec 11247 1 11248
subst 11245 19 20 11249 11242
subst 11230 19 31 11244 11250
gen 11251
gen 11252
gen 11253
mp 35 11228 11254
intro 11255
+ 17 13
+ 135 17
= 1 11258
spec 5473 1 5474
spec 4646 5 11260
refl 26
law 11262
subst 11259 26 11257 11261 11263
= 11229 113
refl 20
law 11266
subst 11265 8 13 4958 11267
subst 11230 11257 26 11264 11268
subst 11232 20 26 11269 11249
gen 11270
gen 11271
gen 11272
mp 30 11256 11273
intro 11274
+ 18 193
+ 17 9958
= 11276 11277
imp 21 11278
all 11279
+ 8 0
+ 5 7401
= 11281 11282
ind 21
+ 18 0
= 11285 1
= 18 25
= 1 7369
refl 7401
law 11289
subst 11288 7401 1 7405 11290
refl 8
law 11292
subst 11287 1 7401 11291 11293
add0 8
law 11295
subst 11286 8 11282 11294 11296
mp 11283 11284 11297
+ 10839 6
= 11299 1
s 19
s 11231
= 11302 1
s 20
s 11229
= 11305 1
+ 17 9
+ 112 10914
= 11308 113
= 1 9972
subst 11310 9958 9 10963 9988
refl 11307
law 11312
subst 11309 9 9958 11311 11313
= 1 11308
addS 17 8
law 11316
subst 11315 11307 11304 11317 11313
subst 11306 11307 11277 11314 11318
= 11302 193
refl 11301
law 11321
subst 11320 19 20 975 11322
subst 11303 11304 11277 11319 11323
addS 18 1
law 11325
subst 11300 11301 11277 11324 11326
intro 11327
gen 11328
mp 11280 11298 11329
gen 11330
gen 11331
mp 24 11275 11332
intro 11333
= 9958 7339
imp 14 11335
all 11336
= 7401 2
ind 14
+ 0 5
= 1 11340
refl 2
law 11342
subst 11341 2 1 10744 11343
subst 10722 1 2 11344 7405
mp 11338 11339 11345
= 10914 1
s 13
= 1 7342
spec 11 1 975
spec 10 5 11350
subst 11349 7339 11348 11351 7417
= 10914 193
refl 9
law 11354
subst 11353 8 13 975 11355
subst 11347 11348 7339 11352 11356
subst 9973 9 7339 11357 10963
intro 11358
gen 11359
mp 11337 11346 11360
gen 11361
mp 16 11334 11362
intro 11363
+ 6 193
s 9958
= 11365 11366
imp 10 11367
all 11368
+ 193 0
= 11370 7402
ind 10
+ 6 0
= 11373 1
subst 9909 1 7401 11291 9934
add0 193
law 11376
subst 11374 193 7402 11375 11377
mp 11371 11372 11378
+ 168 6
= 11380 1
s 7
s 7345
= 11383 1
s 9
s 10914
= 11386 193
refl 11385
law 11388
subst 11387 9 9958 11311 11389
= 11383 193
refl 11382
law 11392
subst 11391 7 9 975 11393
subst 11384 11385 11366 11390 11394
addS 6 1
law 11396
subst 11381 11382 11366 11395 11397
intro 11398
gen 11399
mp 11369 11379 11400
gen 11401
mp 12 11364 11402
intro 11403
+ 0 193
= 11405 193
imp 3 11406
all 11407
+ 0 0
= 11409 0
ind 3
add0 0
law 11412
mp 11410 11411 11413
+ 0 6
= 11415 1
s 2
s 11340
= 11418 193
refl 11417
law 11420
subst 11419 2 1 975 11421
addS 0 1
law 11423
subst 11416 11417 193 11422 11424
intro 11425
gen 11426
mp 11408 11414 11427
mp 4 11404 11428"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n2) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, ((((n3 * n2) + n5) = n4) → False)) → False))))))))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (n2 = (n4 * n5)))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n2 + n4) = n3)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n2 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n2) = n6))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) → (∃ n5 : Nat, (((n3 * n2) + n5) = n4)))))))))))) :=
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
