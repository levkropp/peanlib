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
  peanis_table% "v n1
v n0
* 0 1
v n5
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n4
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
+ 15 1
* 15 0
s 21
= 20 22
imp 23 5
all 24
imp 25 5
v n2
* 1 22
+ 28 14
= 27 29
imp 30 5
all 31
imp 32 5
imp 33 5
imp 26 34
imp 35 5
s 27
+ 37 1
v n8
= 38 39
imp 40 5
all 41
imp 42 5
s 0
+ 44 1
v n3
* 37 46
s 47
= 45 48
imp 49 5
all 50
imp 51 5
* 1 48
+ 53 0
= 9 54
imp 55 5
all 56
imp 57 5
imp 58 5
imp 52 59
imp 60 5
v n9
= 2 62
imp 63 5
all 64
imp 65 5
= 2 46
imp 67 5
all 68
imp 69 5
imp 70 16
imp 66 71
all 72
s 44
+ 74 1
s 37
* 76 46
s 77
= 75 78
imp 79 5
all 80
imp 81 5
* 1 78
+ 83 44
= 9 84
imp 85 5
all 86
imp 87 5
imp 88 5
imp 82 89
imp 90 5
imp 73 91
imp 73 5
= 45 78
imp 94 5
all 95
imp 96 5
+ 83 0
= 9 98
imp 99 5
all 100
imp 101 5
imp 102 5
imp 97 103
imp 104 5
imp 93 105
imp 106 5
imp 92 107
imp 108 5
imp 61 109
imp 43 110
all 111
all 112
s 9
+ 114 1
v n6
s 116
* 117 0
s 118
= 115 119
imp 120 5
all 121
imp 122 5
* 1 119
+ 124 9
= 27 125
imp 126 5
all 127
imp 128 5
imp 129 5
imp 123 130
imp 131 5
imp 132 5
imp 113 133
imp 134 5
imp 135 5
imp 36 136
imp 137 5
imp 138 5
all 139
imp 140 5
imp 141 5
all 142
imp 143 5
s 15
+ 145 1
= 146 22
imp 147 5
all 148
imp 149 5
+ 28 15
= 27 151
imp 152 5
all 153
imp 154 5
imp 155 5
imp 150 156
imp 157 5
= 38 116
imp 159 5
all 160
imp 161 5
v n7
* 0 163
s 164
+ 165 1
= 166 78
imp 167 5
all 168
imp 169 5
+ 83 164
= 9 171
imp 172 5
all 173
imp 174 5
imp 175 5
imp 170 176
imp 177 5
imp 61 178
imp 162 179
all 180
all 181
s 46
+ 183 1
* 114 0
s 185
= 184 186
imp 187 5
all 188
imp 189 5
* 1 186
+ 191 46
= 27 192
imp 193 5
all 194
imp 195 5
imp 196 5
imp 190 197
imp 198 5
imp 199 5
imp 182 200
imp 201 5
imp 202 5
imp 158 203
imp 204 5
imp 205 5
all 206
imp 207 5
imp 208 5
all 209
imp 210 5
* 3 0
+ 27 212
* 3 1
+ 15 214
= 213 215
imp 216 5
all 217
imp 218 5
imp 219 5
all 220
imp 221 5
imp 211 222
imp 144 223
imp 19 224
all 225
all 226
all 227
all 228
= 0 14
= 1 14
imp 230 231
= 20 27
imp 233 5
all 234
imp 235 5
= 20 0
imp 237 5
all 238
imp 239 5
imp 8 71
all 241
= 38 163
imp 243 5
all 244
imp 245 5
* 0 116
s 247
+ 248 1
= 249 78
imp 250 5
all 251
imp 252 5
+ 83 247
= 9 254
imp 255 5
all 256
imp 257 5
imp 258 5
imp 253 259
imp 260 5
imp 61 261
imp 246 262
all 263
all 264
s 3
* 266 0
s 267
= 184 268
imp 269 5
all 270
imp 271 5
* 1 268
+ 273 46
= 27 274
imp 275 5
all 276
imp 277 5
imp 278 5
imp 272 279
imp 280 5
imp 281 5
imp 265 282
imp 283 5
imp 284 5
imp 158 285
imp 286 5
imp 287 5
all 288
imp 289 5
imp 290 5
all 291
imp 292 5
imp 293 222
imp 242 294
all 295
all 296
imp 297 5
imp 240 298
imp 299 5
= 2 116
imp 301 5
all 302
imp 303 5
imp 304 71
all 305
* 116 0
+ 27 307
* 116 1
+ 15 309
= 308 310
imp 311 5
all 312
imp 313 5
imp 314 5
all 315
imp 316 5
imp 293 317
imp 306 318
all 319
all 320
imp 321 5
imp 240 322
imp 323 5
+ 27 1
= 325 0
imp 326 5
all 327
imp 328 5
imp 324 329
all 330
imp 331 5
imp 300 332
imp 333 5
imp 236 334
imp 335 5
imp 232 336
imp 337 5
imp 338 5
all 339
imp 340 5
all 341
= 27 14
imp 343 230
= 20 46
imp 345 5
all 346
imp 347 5
imp 43 262
all 349
all 350
= 184 119
imp 352 5
all 353
imp 354 5
+ 124 46
= 27 356
imp 357 5
all 358
imp 359 5
imp 360 5
imp 355 361
imp 362 5
imp 363 5
imp 351 364
imp 365 5
imp 366 5
imp 158 367
imp 368 5
imp 369 5
all 370
imp 371 5
imp 372 5
all 373
imp 374 5
imp 375 317
imp 306 376
all 377
all 378
imp 379 5
imp 236 380
imp 381 5
= 2 163
imp 383 5
all 384
imp 385 5
imp 386 71
all 387
* 163 0
+ 27 389
* 163 1
+ 15 391
= 390 392
imp 393 5
all 394
imp 395 5
imp 396 5
all 397
imp 398 5
imp 293 399
imp 388 400
all 401
all 402
imp 403 5
imp 240 404
imp 405 5
+ 46 1
= 407 0
imp 408 5
all 409
imp 410 5
imp 406 411
all 412
imp 413 5
imp 382 414
imp 415 5
imp 348 416
imp 417 5
imp 344 418
imp 419 5
imp 343 231
imp 406 329
all 422
imp 423 5
imp 324 424
imp 425 5
imp 348 426
imp 427 5
imp 421 428
imp 429 5
= 0 1
imp 430 431
imp 420 432
all 433
all 434
all 435
= 2 39
imp 437 5
all 438
imp 439 5
imp 440 71
all 441
imp 442 91
imp 442 5
imp 444 105
imp 445 5
imp 443 446
imp 447 5
imp 61 448
imp 246 449
all 450
all 451
imp 452 282
imp 453 5
imp 454 5
imp 36 455
imp 456 5
imp 457 5
all 458
imp 459 5
imp 460 5
all 461
imp 462 5
* 27 1
= 464 0
imp 465 5
all 466
imp 467 5
imp 463 468
imp 420 469
all 470
all 471
all 472
imp 321 468
imp 416 474
all 475
all 476
all 477
imp 478 5
imp 473 479
imp 480 5
imp 481 5
imp 436 482
imp 483 5
imp 484 5
imp 342 485
imp 486 5
imp 229 487"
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
+ 51 1
* 51 5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 1 233
+ 238 0
= 17 239
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
= 184 0
imp 247 89
all 248
imp 249 89
* 183 127
s 251
= 7 252
imp 253 89
all 254
imp 255 89
* 1 252
+ 257 5
= 142 258
imp 259 89
all 260
imp 261 89
imp 262 89
imp 256 263
imp 264 89
v n6
= 59 266
imp 267 89
all 268
imp 269 89
= 59 127
imp 271 89
all 272
imp 273 89
= 1 51
imp 274 275
imp 270 276
all 277
s 6
+ 279 1
s 183
* 281 127
s 282
= 280 283
imp 284 89
all 285
imp 286 89
* 1 283
+ 288 6
= 142 289
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 278 296
imp 278 89
= 7 283
imp 299 89
all 300
imp 301 89
+ 288 5
= 142 303
imp 304 89
all 305
imp 306 89
imp 307 89
imp 302 308
imp 309 89
imp 298 310
imp 311 89
imp 297 312
imp 313 89
imp 265 314
imp 250 315
all 316
all 317
imp 246 89
imp 318 319
imp 320 89
imp 321 89
imp 246 322
imp 323 89
imp 324 89
all 325
imp 326 89
imp 327 89
all 328
imp 329 89
all 330
= 231 6
imp 332 89
all 333
imp 334 89
all 335
= 231 17
imp 337 89
all 338
imp 339 89
= 231 5
imp 341 89
all 342
imp 343 89
= 231 69
imp 345 89
all 346
imp 347 89
imp 344 348
imp 340 349
all 350
all 351
* 127 1
= 353 17
imp 354 89
all 355
imp 356 89
= 353 69
imp 358 89
all 359
imp 360 89
imp 357 361
all 362
all 363
all 364
imp 188 123
all 366
all 367
= 25 69
imp 369 89
all 370
imp 371 89
imp 344 372
all 373
all 374
= 8 127
imp 376 89
all 377
imp 378 89
= 59 17
imp 380 89
all 381
imp 382 89
imp 379 383
imp 344 384
all 385
imp 136 89
imp 386 387
imp 388 89
imp 389 89
imp 344 390
imp 391 89
imp 392 89
all 393
imp 394 89
all 395
all 396
s 127
= 7 398
imp 399 89
all 400
imp 401 89
* 398 1
+ 403 5
= 404 17
imp 405 89
all 406
imp 407 89
imp 408 89
imp 402 409
imp 410 89
imp 411 89
all 412
imp 413 89
all 414
all 415
* 252 1
+ 417 5
= 418 142
imp 419 89
all 420
imp 421 89
imp 422 89
imp 256 423
imp 424 89
imp 425 265
all 426
all 427
all 428
all 429
imp 265 89
all 431
imp 432 89
all 433
all 434
all 435
imp 344 212
all 437
* 5 5
* 5 439
s 440
= 58 441
imp 442 89
all 443
imp 444 89
imp 344 445
all 446
* 127 17
* 448 59
* 163 70
= 449 450
all 451
all 452
all 453
all 454
= 231 142
imp 456 89
all 457
imp 458 89
= 8 142
imp 460 89
all 461
imp 462 89
v n5
= 59 464
imp 465 89
all 466
imp 467 89
imp 463 468
imp 344 469
all 470
= 25 127
imp 472 89
all 473
imp 474 89
= 7 17
imp 476 89
all 477
imp 478 89
* 183 464
s 480
* 481 5
* 398 464
s 483
* 484 1
s 485
= 482 486
imp 487 89
all 488
imp 489 89
imp 490 89
all 491
imp 492 89
imp 479 493
imp 475 494
imp 471 495
imp 459 496
all 497
all 498
all 499
all 500
s 70
* 5 502
+ 503 1
* 17 504
s 505
s 69
* 507 502
= 506 508
all 509
all 510
all 511
imp 219 274
imp 344 513
all 514
= 7 127
imp 516 89
all 517
imp 518 89
* 6 142
s 520
* 521 1
* 398 142
s 523
* 524 17
s 525
= 522 526
imp 527 89
all 528
imp 529 89
imp 519 530
all 531
imp 532 89
all 533
imp 534 89
imp 515 535
imp 340 536
all 537
all 538
s 403
+ 448 5
* 540 541
+ 17 542
* 1 541
+ 544 17
* 545 398
+ 546 5
= 543 547
all 548
all 549
all 550
all 551
= 184 524
imp 553 89
all 554
imp 555 89
* 1 524
+ 557 17
= 464 558
imp 559 89
all 560
imp 561 89
imp 562 89
imp 556 563
imp 564 89
* 524 1
= 566 5
imp 567 89
all 568
imp 569 89
+ 464 5
= 571 558
imp 572 89
all 573
imp 574 89
imp 575 89
imp 556 576
imp 577 89
imp 570 578
imp 565 579
all 580
all 581
all 582
all 583
all 584
= 231 127
imp 586 89
all 587
imp 588 89
= 59 142
imp 590 89
all 591
imp 592 89
imp 379 593
imp 344 594
all 595
= 5 558
imp 597 89
all 598
imp 599 89
imp 600 89
imp 556 601
imp 602 89
= 184 464
imp 604 89
all 605
imp 606 89
* 183 266
s 608
= 7 609
imp 610 89
all 611
imp 612 89
v n7
* 1 609
+ 615 5
= 614 616
imp 617 89
all 618
imp 619 89
imp 620 89
imp 613 621
imp 622 89
= 127 616
imp 624 89
all 625
imp 626 89
imp 627 89
imp 613 628
imp 629 89
imp 623 630
imp 607 631
all 632
all 633
imp 634 89
imp 603 635
imp 636 89
imp 637 89
all 638
imp 639 89
imp 379 640
imp 596 641
imp 589 642
all 643
all 644
all 645
all 646
imp 265 463
all 648
all 649
all 650
all 651
imp 215 479
all 653
all 654
s 142
+ 656 1
s 464
= 657 658
imp 659 89
all 660
imp 661 89
* 656 5
+ 663 127
= 664 464
* 656 1
+ 666 17
= 667 464
imp 668 219
imp 665 669
imp 662 670
all 671
all 672
all 673
all 674
all 675
all 676
= 184 398
imp 678 89
all 679
imp 680 89
+ 403 17
= 682 142
imp 683 89
all 684
imp 685 89
imp 686 89
imp 681 687
imp 688 89
= 404 142
imp 690 89
all 691
imp 692 89
imp 693 89
imp 402 694
imp 695 89
imp 696 119
imp 689 697
all 698
all 699
all 700
all 701
imp 265 425
all 703
all 704
all 705
all 706
= 7 524
imp 708 89
all 709
imp 710 89
+ 557 5
= 464 712
imp 713 89
all 714
imp 715 89
imp 716 89
imp 711 717
imp 718 89
imp 719 119
imp 565 720
all 721
all 722
all 723
all 724
all 725
= 143 5
imp 727 89
all 728
imp 729 89
* 183 142
s 731
= 7 732
imp 733 89
all 734
imp 735 89
* 1 732
+ 737 5
= 127 738
imp 739 89
all 740
imp 741 89
imp 742 89
imp 736 743
imp 744 89
imp 623 745
imp 607 746
all 747
all 748
imp 749 89
all 750
imp 751 89
imp 730 752
imp 386 753
imp 344 754
all 755
all 756
all 757
all 758
+ 398 1
s 663
= 760 761
imp 762 89
all 763
imp 764 89
* 1 761
+ 766 127
= 17 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 765 772
imp 773 89
= 184 266
imp 775 89
all 776
imp 777 89
* 183 614
s 779
= 7 780
imp 781 89
all 782
imp 783 89
v n8
* 1 780
+ 786 5
= 785 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 784 792
imp 793 89
imp 794 265
imp 778 795
all 796
all 797
imp 798 89
imp 774 799
imp 800 89
imp 801 89
all 802
imp 803 89
imp 804 89
all 805
imp 806 89
all 807
all 808
all 809
all 810
* 183 785
s 812
= 7 813
imp 814 89
all 815
imp 816 89
v n9
* 1 813
+ 819 5
= 818 820
imp 821 89
all 822
imp 823 89
imp 824 89
imp 817 825
imp 826 89
imp 827 623
imp 607 828
all 829
all 830
= 184 127
imp 832 89
all 833
imp 834 89
= 464 738
imp 836 89
all 837
imp 838 89
imp 839 89
imp 736 840
imp 841 89
imp 842 623
imp 835 843
imp 831 844
all 845
all 846
all 847
all 848
all 849
all 850
all 851
= 59 785
imp 853 89
all 854
imp 855 89
imp 856 276
all 857
imp 858 296
imp 858 89
imp 860 310
imp 861 89
imp 859 862
imp 863 89
imp 265 864
imp 778 865
all 866
all 867
imp 774 89
imp 868 869
imp 870 89
imp 871 89
imp 246 872
imp 873 89
imp 874 89
all 875
imp 876 89
imp 877 89
all 878
imp 879 89
imp 593 276
all 881
imp 882 89
s 266
= 184 884
imp 885 89
all 886
imp 887 89
imp 888 865
all 889
all 890
s 656
* 892 5
s 893
= 760 894
imp 895 89
all 896
imp 897 89
* 1 894
+ 899 127
= 17 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 898 905
imp 906 89
imp 907 89
imp 891 908
imp 909 89
imp 910 89
imp 246 911
imp 912 89
imp 913 89
all 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 883 919
imp 880 920
all 921
all 922
all 923
s 398
+ 925 1
= 926 894
imp 927 89
all 928
imp 929 89
+ 899 398
= 17 931
imp 932 89
all 933
imp 934 89
imp 935 89
imp 930 936
imp 937 89
imp 938 89
imp 891 939
imp 940 89
imp 941 89
imp 246 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 882 950
imp 880 951
all 952
all 953
all 954
imp 880 89
all 956
imp 957 89
all 958
all 959
= 59 614
imp 961 89
all 962
imp 963 89
imp 964 276
all 965
imp 966 296
imp 966 89
imp 968 310
imp 969 89
imp 967 970
imp 971 89
imp 265 972
imp 778 973
all 974
all 975
imp 976 869
imp 977 89
imp 978 89
imp 246 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 984 89
all 985
imp 986 89
imp 987 89
all 988
imp 989 89
all 990
s 51
+ 992 1
= 993 233
imp 994 89
all 995
imp 996 89
+ 238 51
= 17 998
imp 999 89
all 1000
imp 1001 89
imp 1002 89
imp 997 1003
imp 1004 89
= 184 614
imp 1006 89
all 1007
imp 1008 89
* 5 266
s 1010
+ 1011 1
= 1012 283
imp 1013 89
all 1014
imp 1015 89
+ 288 1010
= 142 1017
imp 1018 89
all 1019
imp 1020 89
imp 1021 89
imp 1016 1022
imp 1023 89
imp 265 1024
imp 1009 1025
all 1026
all 1027
* 658 5
s 1029
= 760 1030
imp 1031 89
all 1032
imp 1033 89
* 1 1030
+ 1035 127
= 17 1036
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
imp 1034 1041
imp 1042 89
imp 1043 89
imp 1028 1044
imp 1045 89
imp 1046 89
imp 1005 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
* 266 5
+ 17 1056
* 266 1
+ 51 1058
= 1057 1059
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
imp 1055 1066
imp 278 1067
all 1068
all 1069
imp 1070 89
imp 344 1071
imp 1072 89
* 614 5
+ 17 1074
* 614 1
+ 51 1076
= 1075 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
imp 1055 1084
imp 966 1085
all 1086
all 1087
imp 1088 89
imp 344 1089
imp 1090 89
imp 1091 123
all 1092
imp 1093 89
imp 1073 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1073 89
imp 219 1101
all 1102
imp 1100 1103
all 1104
all 1105
imp 468 276
all 1107
* 464 5
+ 17 1109
* 464 1
+ 51 1111
= 1110 1112
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
imp 1055 1119
imp 1108 1120
all 1121
all 1122
imp 1123 89
imp 344 1124
imp 1125 89
imp 1126 1099
all 1127
all 1128
imp 250 973
all 1130
all 1131
= 760 233
imp 1133 89
all 1134
imp 1135 89
+ 238 127
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1136 1142
imp 1143 89
imp 1144 89
imp 1132 1145
imp 1146 89
imp 1147 89
imp 246 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1156 206
all 1157
all 1158
= 59 818
imp 1160 89
all 1161
imp 1162 89
imp 1163 276
all 1164
imp 1165 296
imp 1165 89
imp 1167 310
imp 1168 89
imp 1166 1169
imp 1170 89
imp 265 1171
imp 1009 1172
all 1173
all 1174
imp 1175 1044
imp 1176 89
imp 1177 89
imp 246 1178
imp 1179 89
imp 1180 89
all 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 593 275
imp 468 1187
all 1188
imp 1189 209
imp 1189 89
imp 1191 119
imp 1192 89
imp 1190 1193
imp 1194 89
imp 1195 89
imp 1186 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 919 1201
all 1202
all 1203
all 1204
= 657 1030
imp 1206 89
all 1207
imp 1208 89
+ 1035 142
= 17 1210
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
imp 1209 1215
imp 1216 89
imp 1217 89
imp 1175 1218
imp 1219 89
imp 1220 89
imp 246 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1186 119
imp 1229 1230
all 1231
all 1232
all 1233
all 1234
s 614
= 184 1236
imp 1237 89
all 1238
imp 1239 89
imp 1240 1172
all 1241
all 1242
s 658
* 1244 5
s 1245
= 760 1246
imp 1247 89
all 1248
imp 1249 89
* 1 1246
+ 1251 127
= 17 1252
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
imp 1250 1257
imp 1258 89
imp 1259 89
imp 1243 1260
imp 1261 89
imp 1262 89
imp 246 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
= 1 6
imp 1189 1272
= 1 5
imp 1191 1274
imp 1275 89
imp 1273 1276
imp 1277 89
imp 1271 1278
imp 1229 1279
all 1280
all 1281
all 1282
all 1283
+ 785 266
= 184 1285
imp 1286 89
all 1287
imp 1288 89
v n10
= 59 1290
imp 1291 89
all 1292
imp 1293 89
imp 1294 276
all 1295
imp 1296 296
imp 1296 89
imp 1298 310
imp 1299 89
imp 1297 1300
imp 1301 89
imp 265 1302
imp 1289 1303
all 1304
all 1305
+ 266 142
s 1307
* 1308 5
s 1309
= 760 1310
imp 1311 89
all 1312
imp 1313 89
* 1 1310
+ 1315 127
= 17 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
imp 1314 1321
imp 1322 89
imp 1323 89
imp 1306 1324
imp 1325 89
imp 1326 89
imp 246 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
+ 127 17
= 8 1336
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
imp 136 1341
imp 1342 89
imp 1335 1343
all 1344
all 1345
imp 880 1346
all 1347
all 1348
all 1349
= 184 785
imp 1351 89
all 1352
imp 1353 89
imp 1354 1303
all 1355
all 1356
* 884 5
s 1358
= 657 1359
imp 1360 89
all 1361
imp 1362 89
* 1 1359
+ 1364 142
= 17 1365
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
imp 1363 1370
imp 1371 89
imp 1372 89
imp 1357 1373
imp 1374 89
imp 1375 89
imp 246 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1009 1303
all 1385
all 1386
imp 1387 1044
imp 1388 89
imp 1389 89
imp 246 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1398 123
imp 1384 1399
imp 147 1400
all 1401
all 1402
all 1403
all 1404
all 1405
= 70 5
imp 1407 89
all 1408
imp 1409 89
imp 207 123
imp 1410 1411
all 1412
all 1413
= 48 5
imp 1415 89
all 1416
imp 1417 89
imp 1418 206
all 1419
imp 383 119
imp 1410 1421
all 1422
all 1423
= 59 51
imp 1425 89
all 1426
imp 1427 89
imp 1428 275
all 1429
imp 383 1429
all 1431
imp 89 89
imp 1432 1433
imp 1433 1432
imp 1435 89
imp 1434 1436
imp 1437 89
all 1438
imp 383 275
imp 1428 1440
all 1441
imp 1442 1433
imp 1433 1442
imp 1444 89
imp 1443 1445
imp 1446 89
all 1447
= 184 51
imp 1449 89
all 1450
imp 1451 89
imp 1428 276
all 1453
imp 1454 296
imp 1454 89
imp 1456 310
imp 1457 89
imp 1455 1458
imp 1459 89
imp 265 1460
imp 1452 1461
all 1462
all 1463
* 992 5
s 1465
= 760 1466
imp 1467 89
all 1468
imp 1469 89
* 1 1466
+ 1471 127
= 17 1472
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
imp 1470 1477
imp 1478 89
imp 1479 89
imp 1464 1480
imp 1481 89
imp 1482 89
imp 246 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1491 275
all 1492
imp 987 344
imp 340 1494
all 1495
all 1496
imp 1354 1172
all 1498
all 1499
imp 1500 1373
imp 1501 89
imp 1502 89
imp 246 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
* 5 614
s 1512
+ 1513 1
= 1514 283
imp 1515 89
all 1516
imp 1517 89
+ 288 1512
= 142 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1518 1524
imp 1525 89
imp 265 1526
imp 778 1527
all 1528
all 1529
imp 1530 869
imp 1531 89
imp 1532 89
imp 1005 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
imp 1541 1119
imp 1511 1542
imp 1189 1543
all 1544
all 1545
all 1546
all 1547
= 5 0
imp 1549 206
imp 1073 123
all 1551
imp 1552 89
imp 1126 1553
imp 1554 89
imp 340 1555
imp 1556 89
imp 1550 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1548 1562
all 1563
imp 1354 1025
all 1565
all 1566
= 760 1359
imp 1568 89
all 1569
imp 1570 89
+ 1364 127
= 17 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1571 1577
imp 1578 89
imp 1579 89
imp 1567 1580
imp 1581 89
imp 1582 89
imp 1005 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1591 1066
imp 278 1592
all 1593
all 1594
imp 1595 89
imp 340 1596
imp 1597 89
imp 1091 136
all 1599
imp 1600 89
imp 1598 1601
imp 1602 89
imp 1096 119
imp 1603 1604
all 1605
all 1606
all 1607
= 17 0
imp 1609 1549
imp 589 1603
imp 1611 89
imp 1610 1612
imp 1613 89
imp 1609 206
imp 589 1096
imp 1616 89
imp 1615 1617
imp 1618 89
imp 1619 119
imp 1614 1620
all 1621
all 1622
all 1623
+ 69 1
= 1625 127
imp 1626 89
imp 519 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 344 1635
all 1636
all 1637
* 5 464
s 1639
+ 1640 1
= 1641 283
imp 1642 89
all 1643
imp 1644 89
+ 288 1639
= 142 1646
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 1645 1651
imp 1652 89
imp 265 1653
imp 250 1654
all 1655
all 1656
imp 1005 89
imp 1657 1658
imp 1659 89
imp 1660 89
imp 1005 1661
imp 1662 89
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
all 1669
imp 888 1527
all 1671
all 1672
* 127 464
s 1674
+ 1675 1
= 1676 894
imp 1677 89
all 1678
imp 1679 89
+ 899 1674
= 17 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 1680 1686
imp 1687 89
imp 1688 89
imp 1673 1689
imp 1690 89
imp 1691 89
imp 1005 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1541 1700
all 1701
all 1702
all 1703
imp 1541 89
all 1705
imp 1706 89
all 1707
all 1708
imp 250 1025
all 1710
all 1711
imp 1712 1145
imp 1713 89
imp 1714 89
imp 1005 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1723 275
all 1724
all 1725
imp 1673 908
imp 1727 89
imp 1728 89
imp 1005 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
* 5 785
s 1738
+ 1739 1
= 1740 283
imp 1741 89
all 1742
imp 1743 89
+ 288 1738
= 142 1745
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1744 1750
imp 1751 89
imp 265 1752
imp 1009 1753
all 1754
all 1755
imp 1756 1044
imp 1757 89
imp 1758 89
imp 1005 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
* 1 127
= 5 1768
imp 1769 89
imp 1767 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1737 1775
all 1776
all 1777
all 1778
imp 1756 1218
imp 1780 89
imp 1781 89
imp 1005 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 1767 119
imp 1790 1791
all 1792
all 1793
all 1794
all 1795
+ 17 163
+ 17 353
= 1797 1798
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
all 1805
all 1806
+ 142 1109
+ 127 1111
= 1808 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
+ 127 1109
+ 17 1111
= 1817 1818
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
= 1808 1818
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1825 1832
imp 1816 1833
all 1834
all 1835
all 1836
all 1837
* 5 818
s 1839
+ 1840 1
= 1841 283
imp 1842 89
all 1843
imp 1844 89
+ 288 1839
= 142 1846
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
imp 1845 1851
imp 1852 89
imp 265 1853
imp 778 1854
all 1855
all 1856
imp 1857 869
imp 1858 89
imp 1859 89
imp 1005 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1289 1854
all 1869
all 1870
* 464 127
s 1872
+ 1873 1
= 1874 1310
imp 1875 89
all 1876
imp 1877 89
+ 1315 1872
= 17 1879
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
imp 1878 1884
imp 1885 89
imp 1886 89
imp 1871 1887
imp 1888 89
imp 1889 89
imp 1005 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1868 1898
all 1899
all 1900
imp 1541 1901
all 1902
all 1903
all 1904
* 17 142
+ 1906 1109
* 17 127
+ 1908 1111
= 1907 1909
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1816 1916
all 1917
all 1918
all 1919
all 1920
* 785 5
+ 142 1922
* 785 1
+ 51 1924
= 1923 1925
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
= 184 818
imp 1933 89
all 1934
imp 1935 89
* 5 1290
s 1937
+ 1938 1
= 1939 283
imp 1940 89
all 1941
imp 1942 89
+ 288 1937
= 142 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1943 1949
imp 1950 89
imp 265 1951
imp 1936 1952
all 1953
all 1954
+ 658 1
* 1236 5
s 1957
= 1956 1958
imp 1959 89
all 1960
imp 1961 89
* 1 1958
+ 1963 464
= 17 1964
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 1962 1969
imp 1970 89
imp 1971 89
imp 1955 1972
imp 1973 89
imp 1974 89
imp 1005 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1354 1952
all 1984
all 1985
imp 1986 1373
imp 1987 89
imp 1988 89
imp 1005 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
+ 785 818
= 184 1998
imp 1999 89
all 2000
imp 2001 89
imp 2002 1952
all 2003
all 2004
+ 266 614
s 2006
* 2007 5
s 2008
= 760 2009
imp 2010 89
all 2011
imp 2012 89
* 1 2009
+ 2014 127
= 17 2015
imp 2016 89
all 2017
imp 2018 89
imp 2019 89
imp 2013 2020
imp 2021 89
imp 2022 89
imp 2005 2023
imp 2024 89
imp 2025 89
imp 1005 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
+ 17 1922
+ 127 1924
= 2035 2036
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2034 2043
imp 1997 2044
imp 1983 2045
imp 1932 2046
all 2047
all 2048
all 2049
all 2050
all 2051
all 2052
all 2053
+ 127 1074
= 2055 1077
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 1354 1854
all 2063
all 2064
imp 2065 1373
imp 2066 89
imp 2067 89
imp 1005 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 1009 1854
all 2077
all 2078
imp 2079 1044
imp 2080 89
imp 2081 89
imp 1005 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
* 266 1290
+ 818 2091
= 184 2092
imp 2093 89
all 2094
imp 2095 89
v n11
* 5 2097
s 2098
+ 2099 1
= 2100 283
imp 2101 89
all 2102
imp 2103 89
+ 288 2098
= 142 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2104 2110
imp 2111 89
imp 265 2112
imp 2096 2113
all 2114
all 2115
* 142 785
+ 614 2117
s 2118
* 2119 5
s 2120
= 760 2121
imp 2122 89
all 2123
imp 2124 89
* 1 2121
+ 2126 127
= 17 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2125 2132
imp 2133 89
imp 2134 89
imp 2116 2135
imp 2136 89
imp 2137 89
imp 1005 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
* 818 5
+ 17 2147
* 818 1
+ 142 2149
= 2148 2150
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2146 2157
all 2158
all 2159
imp 2090 2160
imp 2076 2161
imp 2062 2162
all 2163
all 2164
all 2165
all 2166
all 2167
all 2168
* 142 5
+ 127 2170
* 142 1
+ 17 2172
= 2171 2173
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
+ 17 2170
+ 127 2172
= 2181 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2180 2189
all 2190
all 2191
all 2192
= 184 1290
imp 2194 89
all 2195
imp 2196 89
imp 2197 1025
all 2198
all 2199
s 785
* 2201 5
s 2202
= 760 2203
imp 2204 89
all 2205
imp 2206 89
* 1 2203
+ 2208 127
= 17 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 2207 2214
imp 2215 89
imp 2216 89
imp 2200 2217
imp 2218 89
imp 2219 89
imp 1005 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
= 2035 1925
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2228 2235
imp 858 2236
all 2237
all 2238
imp 1936 1025
all 2240
all 2241
= 760 1958
imp 2243 89
all 2244
imp 2245 89
+ 1963 127
= 17 2247
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
imp 2246 2252
imp 2253 89
imp 2254 89
imp 2242 2255
imp 2256 89
imp 2257 89
imp 1005 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 2235
imp 858 2267
all 2268
all 2269
= 7 142
imp 2271 89
all 2272
imp 2273 89
+ 163 1
= 2275 17
imp 2276 89
imp 2274 2277
imp 2278 89
imp 1055 2235
imp 858 2280
all 2281
all 2282
imp 2279 2283
imp 2270 2284
imp 2239 2285
all 2286
all 2287
all 2288
all 2289
all 2290
imp 1070 1410
imp 1603 2292
all 2293
all 2294
all 2295
imp 1009 865
all 2297
all 2298
imp 2299 1044
imp 2300 89
imp 2301 89
imp 246 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 1410
imp 1614 2311
imp 1548 2312
all 2313
all 2314
all 2315
all 2312
all 2317
all 2318
imp 2296 89
imp 2319 2320
imp 2321 89
imp 2322 89
imp 1624 2323
imp 2324 89
all 1562
hyp
spec 1563 1 2327
mp 1548 2328 2327
gen 2329
mp 2326 2327 2330
mp 1624 2327 2327
= 127 0
imp 2333 1609
imp 2266 1084
imp 966 2335
all 2336
all 2337
imp 2338 89
imp 589 2339
imp 2340 89
imp 2283 89
imp 344 2342
imp 2343 89
imp 2344 730
all 2345
imp 2346 89
imp 2341 2347
imp 2348 89
imp 459 2349
imp 2350 89
imp 2334 2351
imp 2352 89
imp 1500 1580
imp 2354 89
imp 2355 89
imp 246 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
= 353 5
imp 2365 89
all 2366
imp 2367 89
imp 2364 2368
imp 2353 2369
imp 1548 2370
= 142 0
imp 2372 1549
= 231 464
imp 2374 89
all 2375
imp 2376 89
imp 1591 2235
imp 858 2378
all 2379
all 2380
imp 2381 89
imp 340 2382
imp 2383 89
+ 51 2149
= 2148 2385
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 1055 2392
imp 1165 2393
all 2394
all 2395
imp 2396 89
imp 344 2397
imp 2398 89
imp 2399 136
all 2400
imp 2401 89
imp 2384 2402
imp 2403 89
imp 2377 2404
imp 2405 89
imp 2373 2406
imp 2407 89
imp 1936 1303
all 2409
all 2410
imp 2411 2255
imp 2412 89
imp 2413 89
imp 246 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 1410
imp 2408 2423
imp 1548 2424
all 2425
spec 2315 17 2327
spec 2426 5 2427
spec 2371 1 2428
mp 1548 2429 2327
mp 1614 2430 2327
mp 2310 2431 2327
intro 2432
intro 2433
gen 2434
gen 2435
gen 2436
mp 2319 2327 2437
mp 2296 2438 2327
intro 2439
mp 2322 2332 2440
intro 2441
mp 2325 2331 2442
intro 2443
intro 2444
intro 2445
imp 1609 89
imp 1088 2368
imp 2349 2448
imp 2283 1410
imp 2404 2450
all 2451
spec 2295 17 2327
spec 2452 5 2453
spec 2449 1 2454
mp 1611 2327 2327
intro 2456
intro 2457
mp 1613 2327 2458
intro 2459
dne 2460
= 0 17
imp 2462 89
= 2 127
imp 2464 89
all 2465
imp 2466 89
= 0 1
imp 2468 89
imp 2469 344
imp 112 2470
spec 225 0 2327
spec 2471 17 2472
spec 112 17 2327
mp 2467 2473 2474
refl 0
law 2476
subst 206 0 17 2327 2477
mp 1609 2327 2478
intro 2479
mp 2463 2475 2480
mp 589 2461 2481
mp 1603 2455 2482
imp 2411 1972
imp 2484 89
imp 2485 89
imp 246 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 964 1187
all 2495
= 59 2097
imp 2497 89
all 2498
imp 2499 89
imp 2500 276
all 2501
imp 2502 296
imp 2502 89
imp 2504 310
imp 2505 89
imp 2503 2506
imp 2507 89
imp 265 2508
imp 2197 2509
all 2510
all 2511
+ 884 1
= 2513 2203
imp 2514 89
all 2515
imp 2516 89
+ 2208 266
= 17 2518
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 2517 2523
imp 2524 89
imp 2525 89
imp 2512 2526
imp 2527 89
imp 2528 89
imp 246 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 1354 1527
all 2538
all 2539
imp 2540 1580
imp 2541 89
imp 2542 89
imp 1005 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 1084
imp 2537 2552
imp 2496 2553
imp 468 275
imp 856 2555
all 2556
= 184 2097
imp 2558 89
all 2559
imp 2560 89
v n12
= 59 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 276
all 2567
imp 2568 296
imp 2568 89
imp 2570 310
imp 2571 89
imp 2569 2572
imp 2573 89
imp 265 2574
imp 2561 2575
all 2576
all 2577
s 818
* 2579 5
s 2580
= 657 2581
imp 2582 89
all 2583
imp 2584 89
* 1 2581
+ 2586 142
= 17 2587
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 2585 2592
imp 2593 89
imp 2594 89
imp 2578 2595
imp 2596 89
imp 2597 89
imp 246 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 778 1753
all 2607
all 2608
imp 2609 869
imp 2610 89
imp 2611 89
imp 1005 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 2235
imp 2606 2621
imp 2557 2622
all 2623
imp 1163 1187
all 2625
= 184 2562
imp 2627 89
all 2628
imp 2629 89
v n13
= 59 2631
imp 2632 89
all 2633
imp 2634 89
imp 2635 276
all 2636
imp 2637 296
imp 2637 89
imp 2639 310
imp 2640 89
imp 2638 2641
imp 2642 89
imp 265 2643
imp 2630 2644
all 2645
all 2646
s 1290
* 2648 5
s 2649
= 657 2650
imp 2651 89
all 2652
imp 2653 89
* 1 2650
+ 2655 142
= 17 2656
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
imp 2654 2661
imp 2662 89
imp 2663 89
imp 2647 2664
imp 2665 89
imp 2666 89
imp 246 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 1541 2392
imp 2675 2676
imp 2626 2677
all 2678
all 2679
spec 1547 142 2327
spec 2680 5 2681
spec 2624 17 2682
spec 2554 1 2683
mp 278 2684 2327
mp 2494 2685 2327
mp 1055 2686 2327
intro 2687
intro 2688
gen 2689
gen 2690
mp 1070 2483 2691
mp 1410 2327 2692
intro 2693
= 1 17
mp 1610 2327 2327
intro 2696
intro 2697
mp 1613 2327 2698
intro 2699
dne 2700
mp 1609 2701 2327
refl 5
law 2703
subst 2695 5 0 2702 2704
* 0 0
= 2706 1
spec 1416 0 2327
imp 102 276
all 2709
imp 2710 296
imp 2710 89
imp 2712 310
imp 2713 89
imp 2711 2714
imp 2715 89
imp 265 2716
imp 250 2717
all 2718
all 2719
imp 2720 1145
imp 2721 89
imp 2722 89
imp 246 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 206
spec 1158 0 2327
spec 2732 1 2733
imp 607 315
all 2735
all 2736
* 398 5
s 2738
= 657 2739
imp 2740 89
all 2741
imp 2742 89
* 1 2739
+ 2744 142
= 17 2745
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
imp 2743 2750
imp 2751 89
imp 2752 89
imp 2737 2753
imp 2754 89
imp 2755 89
imp 246 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
subst 2764 17 0 2327 2327
mp 2731 2734 2765
refl 1
law 2767
subst 1274 1 0 2766 2768
mul0 0
law 2770
subst 2707 0 1 2769 2771
mp 2707 2708 2772
intro 2773
subst 383 0 5 2705 2774
mp 1410 2327 2775
intro 2776
mp 2447 2694 2777
intro 2778
dne 2779
intro 2780
intro 2781
intro 2782
gen 2783
gen 2784
gen 2785
mp 2316 2446 2786
intro 2787
imp 2279 89
all 2789
imp 2790 89
imp 2791 89
all 2792
spec 1637 1 2327
spec 1636 5 2794
mp 1598 2327 2327
intro 2796
intro 2797
mp 1602 2327 2798
intro 2799
dne 2800
mp 340 2327 2327
intro 2802
intro 2803
mp 1597 2801 2804
intro 2805
dne 2806
mp 340 2795 2807
= 2172 127
imp 2809 89
all 2810
imp 2811 89
spec 196 1 2327
+ 464 1
= 2814 5
imp 2815 89
all 2816
imp 2817 89
imp 2818 201
imp 607 2819
= 760 17
imp 2821 89
all 2822
imp 2823 89
= 760 5
imp 2825 89
all 2826
imp 2827 89
imp 123 2828
imp 2824 2829
all 2830
spec 140 208 2327
spec 2831 127 2832
spec 2820 1 2833
mp 2274 2327 2327
intro 2835
intro 2836
mp 2278 2327 2837
intro 2838
dne 2839
mp 2274 2834 2840
imp 2399 2818
imp 2239 89
imp 459 2843
imp 2844 89
all 2842
imp 2846 89
imp 2845 2847
mp 2846 2327 2327
intro 2849
intro 2850
mp 2848 2327 2851
intro 2852
dne 2853
spec 2842 1 2854
mp 2344 2855 2327
mp 730 2841 2856
mp 195 2813 2857
intro 2858
dne 2859
intro 2860
spec 2471 1 2472
spec 112 1 2327
mp 112 2862 2863
subst 206 0 1 2327 2477
mp 206 2327 2865
intro 2866
mp 2469 2864 2867
mp 344 2327 2868
imp 2561 1025
all 2870
all 2871
= 760 2581
imp 2873 89
all 2874
imp 2875 89
+ 2586 127
= 17 2877
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
imp 2876 2882
imp 2883 89
imp 2884 89
imp 2872 2885
imp 2886 89
imp 2887 89
imp 1005 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 2392
imp 1165 2897
all 2898
all 2899
imp 2228 2392
imp 1165 2901
all 2902
all 2903
= 7 464
imp 2905 89
all 2906
imp 2907 89
= 162 127
imp 2909 89
imp 2908 2910
imp 2911 89
imp 2912 2396
imp 2904 2913
imp 2900 2914
imp 2630 1025
all 2916
all 2917
= 760 2650
imp 2919 89
all 2920
imp 2921 89
+ 2655 127
= 17 2923
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
imp 2922 2928
imp 2929 89
imp 2930 89
imp 2918 2931
imp 2932 89
imp 2933 89
imp 1005 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
* 1290 5
+ 17 2943
* 1290 1
+ 51 2945
= 2944 2946
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2942 2953
imp 1296 2954
all 2955
all 2956
imp 2896 2953
imp 1296 2958
all 2959
all 2960
= 7 266
imp 2962 89
all 2963
imp 2964 89
+ 1109 1
= 2966 142
imp 2967 89
imp 2965 2968
imp 2969 89
imp 1055 2953
imp 1296 2971
all 2972
all 2973
imp 2970 2974
imp 2961 2975
imp 2957 2976
all 2977
= 184 2631
imp 2979 89
all 2980
imp 2981 89
imp 2982 1025
all 2983
all 2984
s 2097
* 2986 5
s 2987
= 760 2988
imp 2989 89
all 2990
imp 2991 89
* 1 2988
+ 2993 127
= 17 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2992 2999
imp 3000 89
imp 3001 89
imp 2985 3002
imp 3003 89
imp 3004 89
imp 1005 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
* 2097 5
+ 17 3014
* 2097 1
+ 51 3016
= 3015 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3013 3024
imp 2502 3025
all 3026
all 3027
imp 2266 3024
imp 2502 3029
all 3030
all 3031
= 7 614
imp 3033 89
all 3034
imp 3035 89
+ 1056 1
= 3037 17
imp 3038 89
imp 3036 3039
imp 3040 89
imp 1055 3024
imp 2502 3042
all 3043
all 3044
imp 3041 3045
imp 3032 3046
imp 3028 3047
all 3048
all 3049
* 2562 5
+ 17 3051
* 2562 1
+ 51 3053
= 3052 3054
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 2228 3061
imp 2568 3062
all 3063
all 3064
imp 2266 3061
imp 2568 3066
all 3067
all 3068
imp 1055 3061
imp 2568 3070
all 3071
all 3072
imp 2279 3073
imp 3069 3074
imp 3065 3075
all 3076
all 3077
all 3078
spec 2290 142 2327
spec 3079 127 3080
spec 3050 17 3081
spec 2978 5 3082
spec 2915 1 3083
mp 2845 2327 2327
intro 3085
intro 3086
mp 2848 2327 3087
intro 3088
dne 3089
mp 2239 2327 2327
intro 3091
intro 3092
mp 2844 3090 3093
intro 3094
dne 3095
mp 2239 3084 3096
mp 2270 3097 2327
mp 2279 3098 2327
mp 2283 2869 3099
intro 3100
mp 2344 2861 3101
mp 2812 2327 3102
intro 3103
= 163 17
spec 2810 5 2327
= 161 1
mp 2276 2327 2327
intro 3108
intro 3109
mp 2278 2327 3110
intro 3111
dne 3112
= 161 162
subst 1274 1 0 2327 2768
* 5 127
+ 163 0
+ 161 0
= 1 3118
= 3118 1
+ 3116 0
add0 3116
law 3122
+ 1 0
= 3118 3124
* 1 142
= 2172 3126
spec 66 127 2327
spec 3127 5 3128
refl 3117
law 3130
subst 3125 163 3116 3129 3131
subst 3120 3121 3116 3123 3132
subst 3119 3117 3116 3133 3131
subst 3107 3116 3117 3134 3129
subst 3114 0 1 3115 3135
subst 3107 2275 17 3113 3136
mp 3105 3106 3137
intro 3138
mp 2812 2327 3139
intro 3140
mp 207 3104 3141
intro 3142
dne 3143
mp 2812 2327 3144
intro 3145
gen 3146
mp 2790 2327 3147
intro 3148
dne 3149
mp 357 2327 3150
intro 3151
gen 3152
mp 2793 2808 3153
intro 3154
dne 3155
intro 3156
intro 3157
gen 3158
gen 3159
gen 3160
mp 2296 2788 3161
intro 3162
imp 2561 1527
all 3164
all 3165
imp 3166 2885
imp 3167 89
imp 3168 89
imp 1005 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
all 3178
imp 2620 89
all 3180
imp 3181 89
spec 1708 5 2327
spec 3182 464 3183
+ 127 2147
= 3185 2385
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 2561 1753
all 3193
all 3194
imp 3195 2885
imp 3196 89
imp 3197 89
imp 1005 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 1868 89
all 3209
imp 3210 89
spec 1708 17 2327
spec 3211 464 3212
+ 142 2943
= 3214 2946
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
+ 127 2943
= 3222 2946
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
+ 142 2945
= 2944 3230
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
+ 17 2945
= 3214 3238
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
+ 464 3014
+ 127 3016
= 3246 3247
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
+ 127 3014
+ 17 3016
= 3255 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
= 3246 3256
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3263 3270
imp 3254 3271
+ 266 3051
+ 127 3053
= 3273 3274
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
+ 127 3051
+ 17 3053
= 3282 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
= 3273 3283
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3290 3297
imp 3281 3298
all 3299
* 2631 5
+ 142 3301
* 2631 1
+ 127 3303
= 3302 3304
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
+ 127 3301
+ 17 3303
= 3312 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
= 3302 3313
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3320 3327
imp 3311 3328
all 3329
all 3330
spec 1837 785 2327
spec 3331 17 3332
spec 3300 1 3333
spec 3272 51 3334
= 3015 3247
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
imp 3263 3342
= 3052 3274
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3290 3350
all 3351
spec 2192 785 2327
spec 3352 1 3353
spec 3343 17 3354
mp 3237 3355 2327
mp 3245 3335 3356
mp 2953 3357 2327
intro 3358
* 1290 2562
+ 818 3360
= 184 3361
imp 3362 89
all 3363
imp 3364 89
imp 3365 1753
all 3366
all 3367
* 785 1290
+ 614 3369
s 3370
* 3371 5
s 3372
= 760 3373
imp 3374 89
all 3375
imp 3376 89
* 1 3373
+ 3378 127
= 17 3379
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
imp 3377 3384
imp 3385 89
imp 3386 89
imp 3368 3387
imp 3388 89
imp 3389 89
imp 1005 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
* 2097 2631
+ 1290 3399
= 184 3400
imp 3401 89
all 3402
imp 3403 89
imp 3404 1854
all 3405
all 3406
* 818 2097
+ 785 3408
s 3409
* 3410 5
s 3411
= 760 3412
imp 3413 89
all 3414
imp 3415 89
* 1 3412
+ 3417 127
= 17 3418
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
imp 3416 3423
imp 3424 89
imp 3425 89
imp 3407 3426
imp 3427 89
imp 3428 89
imp 1005 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
+ 464 3016
= 3015 3438
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3437 3445
v n14
* 266 3447
+ 2097 3448
= 184 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 1952
all 3454
all 3455
* 142 2562
+ 818 3457
s 3458
* 3459 5
s 3460
= 760 3461
imp 3462 89
all 3463
imp 3464 89
* 1 3461
+ 3466 127
= 17 3467
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 3465 3472
imp 3473 89
imp 3474 89
imp 3456 3475
imp 3476 89
imp 3477 89
imp 1005 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
+ 266 3053
= 3052 3487
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3486 3494
all 3495
imp 1936 1753
all 3497
all 3498
imp 3499 1972
imp 3500 89
imp 3501 89
imp 1005 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 2630 1753
all 3511
all 3512
imp 3513 2664
imp 3514 89
imp 3515 89
imp 1005 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
+ 142 3014
= 3525 3017
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 2982 1854
all 3533
all 3534
= 1956 2988
imp 3536 89
all 3537
imp 3538 89
+ 2993 464
= 17 3540
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
imp 3539 3545
imp 3546 89
imp 3547 89
imp 3535 3548
imp 3549 89
imp 3550 89
imp 1005 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 2197 1854
all 3560
all 3561
imp 3562 2217
imp 3563 89
imp 3564 89
imp 1005 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
v n15
* 266 3574
+ 2562 3575
= 184 3576
imp 3577 89
all 3578
imp 3579 89
imp 3580 2113
all 3581
all 3582
* 142 2631
+ 1290 3584
s 3585
* 3586 5
s 3587
= 760 3588
imp 3589 89
all 3590
imp 3591 89
* 1 3588
+ 3593 127
= 17 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3592 3599
imp 3600 89
imp 3601 89
imp 3583 3602
imp 3603 89
imp 3604 89
imp 1005 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
+ 17 3301
+ 142 3303
= 3614 3615
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3613 3622
all 3623
all 3624
imp 3573 3625
imp 3559 3626
imp 3532 3627
= 3282 3054
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
= 184 3447
imp 3636 89
all 3637
imp 3638 89
imp 3639 1952
all 3640
all 3641
s 2562
* 3643 5
s 3644
= 657 3645
imp 3646 89
all 3647
imp 3648 89
* 1 3645
+ 3650 142
= 17 3651
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
imp 3649 3656
imp 3657 89
imp 3658 89
imp 3642 3659
imp 3660 89
imp 3661 89
imp 1005 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 2561 1952
all 3671
all 3672
imp 3673 2885
imp 3674 89
imp 3675 89
imp 1005 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
v n16
* 266 3685
+ 2631 3686
= 184 3687
imp 3688 89
all 3689
imp 3690 89
* 5 2562
s 3692
+ 3693 1
= 3694 283
imp 3695 89
all 3696
imp 3697 89
+ 288 3692
= 142 3699
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
imp 3698 3704
imp 3705 89
imp 265 3706
imp 3691 3707
all 3708
all 3709
* 142 3447
+ 2097 3711
s 3712
* 3713 5
s 3714
= 760 3715
imp 3716 89
all 3717
imp 3718 89
* 1 3715
+ 3720 127
= 17 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3719 3726
imp 3727 89
imp 3728 89
imp 3710 3729
imp 3730 89
imp 3731 89
imp 1005 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
* 3447 5
+ 17 3741
* 3447 1
+ 142 3743
= 3742 3744
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3740 3751
all 3752
all 3753
imp 3684 3754
imp 3670 3755
imp 3635 3756
all 3757
+ 51 3303
= 3312 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
= 184 3574
imp 3767 89
all 3768
imp 3769 89
imp 3770 2113
all 3771
all 3772
s 2631
* 3774 5
s 3775
= 657 3776
imp 3777 89
all 3778
imp 3779 89
* 1 3776
+ 3781 142
= 17 3782
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
imp 3780 3787
imp 3788 89
imp 3789 89
imp 3773 3790
imp 3791 89
imp 3792 89
imp 1005 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 1009 2113
all 3802
all 3803
imp 3804 1044
imp 3805 89
imp 3806 89
imp 1005 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
v n17
* 266 3816
+ 818 3817
= 184 3818
imp 3819 89
all 3820
imp 3821 89
* 5 2631
s 3823
+ 3824 1
= 3825 283
imp 3826 89
all 3827
imp 3828 89
+ 288 3823
= 142 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3829 3835
imp 3836 89
imp 265 3837
imp 3822 3838
all 3839
all 3840
* 142 3574
+ 614 3842
s 3843
* 3844 5
s 3845
= 760 3846
imp 3847 89
all 3848
imp 3849 89
* 1 3846
+ 3851 127
= 17 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
imp 3850 3857
imp 3858 89
imp 3859 89
imp 3841 3860
imp 3861 89
imp 3862 89
imp 1005 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
* 3574 5
+ 17 3872
* 3574 1
+ 142 3874
= 3873 3875
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3871 3882
all 3883
all 3884
imp 3815 3885
imp 3801 3886
imp 3766 3887
all 3888
all 3889
+ 127 3741
+ 51 3743
= 3891 3892
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 1354 3707
all 3900
all 3901
imp 3902 1373
imp 3903 89
imp 3904 89
imp 1005 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 1009 3707
all 3914
all 3915
imp 3916 1044
imp 3917 89
imp 3918 89
imp 1005 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
* 5 3447
s 3928
+ 3929 1
= 3930 283
imp 3931 89
all 3932
imp 3933 89
+ 288 3928
= 142 3935
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 3934 3940
imp 3941 89
imp 265 3942
imp 2096 3943
all 3944
all 3945
imp 3946 2135
imp 3947 89
imp 3948 89
imp 1005 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
* 3685 5
+ 17 3958
* 3685 1
+ 142 3960
= 3959 3961
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3957 3968
all 3969
all 3970
imp 3927 3971
imp 3913 3972
imp 3899 3973
all 3974
all 3975
all 3976
+ 127 3872
+ 51 3874
= 3978 3979
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
* 3816 5
+ 17 3987
* 3816 1
+ 142 3989
= 3988 3990
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 2146 3997
all 3998
all 3999
imp 2090 4000
imp 2076 4001
imp 3986 4002
all 4003
all 4004
all 4005
all 4006
spec 2168 785 2327
spec 4007 127 4008
spec 3977 614 4009
spec 3890 142 4010
spec 3758 5 4011
spec 3628 17 4012
mp 3229 4013 2327
mp 3524 4014 2327
mp 3510 4015 2327
spec 3496 464 4016
spec 3446 1 4017
imp 607 1854
all 4019
all 4020
imp 4021 2753
imp 4022 89
imp 4023 89
imp 1005 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
* 464 614
+ 142 4033
= 614 1
* 614 464
+ 4036 142
* 785 266
+ 4038 464
= 4039 1
+ 4033 142
* 266 785
+ 4042 1
+ 1 4042
= 4043 4044
spec 15 4033 2327
spec 4045 142 4046
+ 1 464
= 4039 4048
* 1 785
= 1924 4050
spec 66 614 2327
spec 4051 464 4052
refl 4037
law 4054
subst 4049 4036 4033 4053 4055
subst 4040 4041 4034 4047 4056
= 1 4039
= 1956 785
imp 4059 89
all 4060
imp 4061 89
= 4037 266
imp 4063 89
imp 4062 4064
mp 4063 2327 2327
intro 4066
intro 4067
mp 4065 2327 4068
intro 4069
dne 4070
subst 4058 4037 266 4071 4055
subst 4035 4037 4034 4057 4072
subst 4032 266 4034 4073 2327
mp 3398 4018 4074
mp 3237 3359 4075
intro 4076
imp 1294 2555
all 4078
imp 270 275
imp 2500 4080
all 4081
imp 2630 1854
all 4083
all 4084
imp 4085 2931
imp 4086 89
imp 4087 89
imp 1005 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 3024
imp 4082 4097
imp 3013 3061
imp 2568 4099
all 4100
spec 4101 127 2327
spec 4098 1 4102
mp 4079 4103 2327
mp 3206 4104 2327
mp 2953 4077 4105
intro 4106
imp 3535 3002
imp 4108 89
imp 4109 89
imp 1005 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 3024
imp 4082 4119
imp 3639 1025
all 4121
all 4122
= 760 3645
imp 4124 89
all 4125
imp 4126 89
+ 3650 127
= 17 4128
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
imp 4127 4133
imp 4134 89
imp 4135 89
imp 4123 4136
imp 4137 89
imp 4138 89
imp 1005 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 3061
imp 2568 4148
all 4149
spec 4150 127 2327
spec 4120 5 4151
mp 4079 4152 2327
mp 3524 4153 2327
mp 3229 4107 4154
mp 3221 2327 4155
intro 4156
gen 4157
mp 3208 3213 4158
intro 4159
dne 4160
mp 3192 2327 4161
intro 4162
gen 4163
mp 3179 3184 4164
intro 4165
dne 4166
intro 4167
intro 4168
gen 4169
gen 4170
intro 4171
intro 4172
intro 4173
gen 4174
gen 4175
gen 4176
gen 4177
gen 4178
mp 2291 3163 4179
intro 4180
+ 142 1111
= 1817 4182
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
+ 142 1056
+ 464 1058
= 4190 4191
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
spec 4196 1 2327
= 2173 2171
spec 4184 5 2327
* 464 17
+ 142 4202
= 1 4203
refl 2171
law 4205
subst 4204 2171 2173 2327 4206
mp 4200 4201 4207
intro 4208
mp 4186 4199 4209
intro 4210
mp 4198 2327 4211
intro 4212
gen 4213
mp 2176 2327 4214
intro 4215
dne 4216
mp 4189 2327 4217
intro 4218
gen 4219
mp 2179 2327 4220
intro 4221
dne 4222
intro 4223
gen 4224
gen 4225
gen 4226
mp 2193 4181 4227
intro 4228
* 884 1290
+ 818 4230
= 184 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 2113
all 4236
all 4237
* 656 785
+ 614 4239
s 4240
* 4241 5
s 4242
= 760 4243
imp 4244 89
all 4245
imp 4246 89
* 1 4243
+ 4248 127
= 17 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
imp 4247 4254
imp 4255 89
imp 4256 89
imp 4238 4257
imp 4258 89
imp 4259 89
imp 1005 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 2157
all 4269
imp 2159 4270
all 4271
* 0 818
+ 785 4273
= 184 4274
imp 4275 89
all 4276
imp 4277 89
imp 4278 1952
all 4279
all 4280
* 0 614
+ 266 4282
s 4283
* 4284 5
s 4285
= 760 4286
imp 4287 89
all 4288
imp 4289 89
* 1 4286
+ 4291 127
= 17 4292
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
imp 4290 4297
imp 4298 89
imp 4299 89
imp 4281 4300
imp 4301 89
imp 4302 89
imp 1005 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 2043
all 4312
ind 2159
+ 17 2149
= 3185 4315
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 1986 1580
imp 4323 89
imp 4324 89
imp 1005 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 1936 2113
all 4334
all 4335
imp 4336 1972
imp 4337 89
imp 4338 89
imp 1005 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4336 2255
imp 4348 89
imp 4349 89
imp 1005 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
= 17 1
imp 4358 4359
imp 4347 4360
imp 2197 3707
all 4362
all 4363
= 657 2203
imp 4365 89
all 4366
imp 4367 89
+ 2208 142
= 17 4369
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
imp 4368 4374
imp 4375 89
imp 4376 89
imp 4364 4377
imp 4378 89
imp 4379 89
imp 1005 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4364 2217
imp 4389 89
imp 4390 89
imp 1005 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 119
imp 4388 4400
all 4401
imp 1009 3838
all 4403
all 4404
imp 4405 1218
imp 4406 89
imp 4407 89
imp 1005 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4405 1044
imp 4417 89
imp 4418 89
imp 1005 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4427 119
imp 4416 4428
all 4429
all 4430
spec 1795 464 2327
spec 4431 127 4432
spec 4402 5 4433
spec 4361 1 4434
mp 1997 4435 2327
imp 607 2113
all 4437
all 4438
imp 4439 2753
imp 4440 89
imp 4441 89
imp 1005 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
* 0 142
+ 127 4451
* 0 464
+ 142 4453
= 4454 1
+ 127 0
add0 127
law 4457
= 4454 143
spec 49 142 2327
refl 4452
law 4461
subst 4459 4451 0 4460 4462
subst 4455 4456 127 4458 4463
subst 4450 4452 127 4464 2327
mp 4333 4436 4465
= 2148 4315
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
spec 1806 266 2327
spec 4473 5 4474
subst 2157 5 1 4466 4475
subst 4322 5 5 2704 4476
intro 4477
gen 4478
mp 4313 4314 4479
* 614 2097
+ 1290 4481
= 184 4482
imp 4483 89
all 4484
imp 4485 89
imp 4486 3707
all 4487
all 4488
* 464 818
+ 785 4490
s 4491
* 4492 5
s 4493
= 760 4494
imp 4495 89
all 4496
imp 4497 89
* 1 4494
+ 4499 127
= 17 4500
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
imp 4498 4505
imp 4506 89
imp 4507 89
imp 4489 4508
imp 4509 89
imp 4510 89
imp 1005 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
all 4520
imp 778 3838
all 4522
all 4523
imp 4524 869
imp 4525 89
imp 4526 89
imp 1005 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
+ 142 1639
spec 1708 266 2327
spec 4538 4539 4540
+ 464 2945
= 3222 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
= 2944 4542
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
= 3222 3238
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
= 3525 3247
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
= 3525 3256
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 3263 4577
imp 4570 4578
+ 464 3051
= 4580 3274
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
= 4580 3283
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 3290 4594
imp 4587 4595
all 4596
spec 3331 5 3332
spec 4597 1 4598
spec 4579 127 4599
+ 4482 2097
= 184 4601
imp 4602 89
all 4603
imp 4604 89
imp 4605 3707
all 4606
all 4607
+ 4491 818
s 4609
* 4610 5
s 4611
= 657 4612
imp 4613 89
all 4614
imp 4615 89
* 1 4612
+ 4617 142
= 17 4618
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
imp 4616 4623
imp 4624 89
imp 4625 89
imp 4608 4626
imp 4627 89
imp 4628 89
imp 1005 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 2561 3707
all 4638
all 4639
+ 1236 1
= 4641 2581
imp 4642 89
all 4643
imp 4644 89
+ 2586 614
= 17 4646
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
imp 4645 4651
imp 4652 89
imp 4653 89
imp 4640 4654
imp 4655 89
imp 4656 89
imp 1005 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
+ 266 2943
= 4666 2946
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
+ 614 3014
= 4674 3017
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 2630 3838
all 4682
all 4683
+ 2201 1
= 4685 2650
imp 4686 89
all 4687
imp 4688 89
+ 2655 785
= 17 4690
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 4689 4695
imp 4696 89
imp 4697 89
imp 4684 4698
imp 4699 89
imp 4700 89
imp 1005 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
* 785 2562
+ 2097 4710
= 184 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 3838
all 4716
all 4717
s 2092
* 4719 5
s 4720
= 657 4721
imp 4722 89
all 4723
imp 4724 89
* 1 4721
+ 4726 142
= 17 4727
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
imp 4725 4732
imp 4733 89
imp 4734 89
imp 4718 4735
imp 4736 89
imp 4737 89
imp 1005 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
+ 4711 2562
= 184 4747
imp 4748 89
all 4749
imp 4750 89
imp 4751 3838
all 4752
all 4753
+ 2092 1290
s 4755
* 4756 5
s 4757
= 760 4758
imp 4759 89
all 4760
imp 4761 89
* 1 4758
+ 4763 127
= 17 4764
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
imp 4762 4769
imp 4770 89
imp 4771 89
imp 4754 4772
imp 4773 89
imp 4774 89
imp 1005 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4783 3342
imp 4746 4784
imp 4709 4785
imp 4681 4786
+ 785 3051
= 4788 3054
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 2982 3943
all 4796
all 4797
+ 2579 1
= 4799 2988
imp 4800 89
all 4801
imp 4802 89
+ 2993 818
= 17 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4803 4809
imp 4810 89
imp 4811 89
imp 4798 4812
imp 4813 89
imp 4814 89
imp 1005 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
* 818 2631
+ 2562 4824
= 184 4825
imp 4826 89
all 4827
imp 4828 89
imp 4829 3943
all 4830
all 4831
s 4482
* 4833 5
s 4834
= 657 4835
imp 4836 89
all 4837
imp 4838 89
* 1 4835
+ 4840 142
= 17 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
imp 4839 4846
imp 4847 89
imp 4848 89
imp 4832 4849
imp 4850 89
imp 4851 89
imp 1005 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
+ 4825 2631
= 184 4861
imp 4862 89
all 4863
imp 4864 89
imp 4865 3943
all 4866
all 4867
s 4601
* 4869 5
s 4870
= 760 4871
imp 4872 89
all 4873
imp 4874 89
* 1 4871
+ 4876 127
= 17 4877
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
imp 4875 4882
imp 4883 89
imp 4884 89
imp 4868 4885
imp 4886 89
imp 4887 89
imp 1005 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 3350
imp 4860 4897
imp 4823 4898
imp 4795 4899
all 4900
= 3302 3759
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
* 5 3574
s 4909
+ 4910 1
= 4911 283
imp 4912 89
all 4913
imp 4914 89
+ 288 4909
= 142 4916
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
imp 4915 4921
imp 4922 89
imp 265 4923
imp 3639 4924
all 4925
all 4926
= 1956 3645
imp 4928 89
all 4929
imp 4930 89
+ 3650 464
= 17 4932
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
imp 4931 4937
imp 4938 89
imp 4939 89
imp 4927 4940
imp 4941 89
imp 4942 89
imp 1005 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
* 1290 3447
+ 2631 4952
= 184 4953
imp 4954 89
all 4955
imp 4956 89
imp 4957 4924
all 4958
all 4959
s 4711
* 4961 5
s 4962
= 657 4963
imp 4964 89
all 4965
imp 4966 89
* 1 4963
+ 4968 142
= 17 4969
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
imp 4967 4974
imp 4975 89
imp 4976 89
imp 4960 4977
imp 4978 89
imp 4979 89
imp 1005 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
+ 4953 3447
= 184 4989
imp 4990 89
all 4991
imp 4992 89
imp 4993 4924
all 4994
all 4995
s 4747
* 4997 5
s 4998
= 760 4999
imp 5000 89
all 5001
imp 5002 89
* 1 4999
+ 5004 127
= 17 5005
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
imp 5003 5010
imp 5011 89
imp 5012 89
imp 4996 5013
imp 5014 89
imp 5015 89
imp 1005 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
= 3614 3304
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5024 5031
imp 4988 5032
imp 4951 5033
imp 4908 5034
all 5035
all 5036
+ 142 3741
= 5038 3892
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
* 5 3685
s 5046
+ 5047 1
= 5048 283
imp 5049 89
all 5050
imp 5051 89
+ 288 5046
= 142 5053
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
imp 5052 5058
imp 5059 89
imp 265 5060
imp 3770 5061
all 5062
all 5063
= 1956 3776
imp 5065 89
all 5066
imp 5067 89
+ 3781 464
= 17 5069
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
imp 5068 5074
imp 5075 89
imp 5076 89
imp 5064 5077
imp 5078 89
imp 5079 89
imp 1005 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 1354 5061
all 5089
all 5090
imp 5091 1373
imp 5092 89
imp 5093 89
imp 1005 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
+ 785 3574
= 184 5103
imp 5104 89
all 5105
imp 5106 89
imp 5107 5061
all 5108
all 5109
+ 266 2631
s 5111
* 5112 5
s 5113
= 760 5114
imp 5115 89
all 5116
imp 5117 89
* 1 5114
+ 5119 127
= 17 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 5118 5125
imp 5126 89
imp 5127 89
imp 5110 5128
imp 5129 89
imp 5130 89
imp 1005 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
+ 127 3743
= 3742 5140
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5139 5147
imp 5102 5148
imp 5088 5149
imp 5045 5150
all 5151
all 5152
all 5153
* 17 266
+ 464 5155
+ 142 3872
= 5157 3979
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
* 5 3816
s 5165
+ 5166 1
= 5167 283
imp 5168 89
all 5169
imp 5170 89
+ 288 5165
= 142 5172
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
imp 5171 5177
imp 5178 89
imp 265 5179
imp 1936 5180
all 5181
all 5182
imp 5183 1972
imp 5184 89
imp 5185 89
imp 1005 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 1354 5180
all 5195
all 5196
imp 5197 1373
imp 5198 89
imp 5199 89
imp 1005 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 2002 5180
all 5209
all 5210
imp 5211 2023
imp 5212 89
imp 5213 89
imp 1005 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
+ 127 3874
= 3873 5223
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5222 5230
imp 5208 5231
imp 5194 5232
imp 5164 5233
all 5234
all 5235
all 5236
all 5237
+ 142 3958
+ 51 3960
= 5239 5240
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
+ 127 3960
= 3959 5248
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 2034 5255
imp 1997 5256
imp 1983 5257
imp 5247 5258
all 5259
all 5260
all 5261
all 5262
all 5263
spec 2053 785 2327
spec 5264 614 5265
spec 5238 266 5266
spec 5154 5156 5267
spec 5037 142 5268
spec 4901 1 5269
spec 4787 5 5270
mp 4673 5271 2327
mp 4665 5272 2327
mp 4519 5273 2327
imp 607 3838
all 5275
all 5276
= 1956 2739
imp 5278 89
all 5279
imp 5280 89
+ 2744 464
= 17 5282
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
imp 5281 5287
imp 5288 89
imp 5289 89
imp 5277 5290
imp 5291 89
imp 5292 89
imp 1005 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
+ 464 608
+ 5156 266
* 398 614
+ 266 5304
= 5305 1
+ 464 266
+ 5155 5307
* 127 614
+ 266 5309
+ 5310 614
= 1 5311
= 5311 1
+ 5155 464
+ 5314 266
+ 5309 266
+ 5316 1
+ 266 1
+ 5309 5318
= 5317 5319
+ 2117 5
+ 5321 1
+ 2117 8
= 5322 5323
all 5324
spec 23 5155 2327
spec 5325 464 5326
spec 5320 266 5327
+ 1 614
= 5311 5329
+ 1 266
= 5318 5331
spec 15 464 2327
spec 5332 5155 5333
refl 5303
law 5335
subst 5330 5156 5314 5334 5336
subst 5313 5315 5308 5328 5337
subst 5312 5303 5308 5338 5336
+ 5155 266
+ 464 5340
+ 5309 1
+ 266 5342
= 5343 5319
+ 614 8
+ 614 1
+ 5 5346
= 5345 5347
all 5348
spec 34 464 2327
spec 5349 5155 5350
spec 5344 266 5351
= 5305 5318
= 5304 1
+ 51 17
* 5355 266
+ 51 127
* 5357 614
= 5358 1
+ 266 5155
= 5346 5329
spec 15 266 2327
spec 5361 5155 5362
* 51 266
+ 5364 5155
* 51 614
+ 5366 5309
+ 1 5309
= 5367 5368
spec 56 266 2327
refl 5365
law 5371
subst 5369 5364 266 5370 5372
* 5357 1
+ 55 353
= 5374 5375
+ 51 5
* 5377 1
+ 55 59
= 5378 5379
all 5380
spec 80 51 2327
spec 5381 17 5382
spec 5376 266 5383
subst 5359 5365 5360 5373 5384
subst 5359 5360 5340 5363 5385
* 1 614
= 5304 5387
= 398 1
+ 17 51
+ 1 127
= 128 5391
spec 15 17 2327
spec 5392 51 5393
+ 127 51
= 1 5395
= 5395 1
+ 17 0
s 5398
s 4456
= 5400 208
add0 17
law 5402
refl 5399
law 5404
subst 5401 5398 17 5403 5405
addS 17 0
law 5407
subst 5397 5399 183 5406 5408
refl 5390
law 5410
subst 5396 5390 183 5409 5411
subst 5389 5390 5355 5394 5412
refl 608
law 5414
subst 5388 183 5355 5413 5415
subst 5354 5356 5340 5386 5416
refl 5302
law 5418
subst 5353 608 5340 5417 5419
subst 5306 5341 5308 5352 5420
subst 5306 5308 5303 5339 5421
subst 5301 5302 5303 5422 2327
mp 4637 5274 5423
mp 4563 4600 5424
= 760 4721
imp 5426 89
all 5427
imp 5428 89
+ 4726 127
= 17 5430
imp 5431 89
all 5432
imp 5433 89
imp 5434 89
imp 5429 5435
imp 5436 89
imp 5437 89
imp 4718 5438
imp 5439 89
imp 5440 89
imp 1005 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
+ 266 3016
= 3015 5450
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 5449 5457
spec 5458 1 2327
mp 4519 5459 2327
mp 4556 5425 5460
mp 4549 2327 5461
intro 5462
gen 5463
mp 4521 4541 5464
intro 5465
dne 5466
intro 5467
gen 5468
intro 5469
gen 5470
mp 4272 4480 5471
intro 5472
intro 5473
intro 5474
gen 5475
gen 5476
gen 5477
gen 5478
gen 5479
gen 5480
mp 2169 4229 5481
intro 5482
* 5 51
spec 53 5 2327
* 142 51
+ 5486 2149
= 2148 5487
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
* 5 17
* 142 464
s 5496
+ 5497 1
= 5498 2009
imp 5499 89
all 5500
imp 5501 89
+ 2014 5496
= 17 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
imp 5502 5508
imp 5509 89
imp 5510 89
imp 2005 5511
imp 5512 89
imp 5513 89
imp 1005 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
+ 818 1290
= 184 5523
imp 5524 89
all 5525
imp 5526 89
imp 5527 2113
all 5528
all 5529
+ 614 785
s 5531
* 5532 5
s 5533
= 657 5534
imp 5535 89
all 5536
imp 5537 89
* 1 5534
+ 5539 142
= 17 5540
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
imp 5538 5545
imp 5546 89
imp 5547 89
imp 5530 5548
imp 5549 89
imp 5550 89
imp 1005 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
= 760 5534
imp 5560 89
all 5561
imp 5562 89
+ 5539 127
= 17 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 5563 5569
imp 5570 89
imp 5571 89
imp 5530 5572
imp 5573 89
imp 5574 89
imp 1005 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5583 119
imp 5559 5584
+ 1290 2097
= 184 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 3707
all 5591
all 5592
s 1998
* 5594 5
s 5595
= 657 5596
imp 5597 89
all 5598
imp 5599 89
* 1 5596
+ 5601 142
= 17 5602
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 5600 5607
imp 5608 89
imp 5609 89
imp 5593 5610
imp 5611 89
imp 5612 89
imp 1005 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
= 760 5596
imp 5622 89
all 5623
imp 5624 89
+ 5601 127
= 17 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 5625 5631
imp 5632 89
imp 5633 89
imp 5593 5634
imp 5635 89
imp 5636 89
imp 1005 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 119
imp 5621 5646
all 5647
+ 127 142
spec 4431 5649 4432
spec 5648 1 5650
spec 5585 5495 5651
mp 2034 5652 2327
imp 2197 2113
all 5654
all 5655
imp 5656 2217
imp 5657 89
imp 5658 89
imp 1005 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
= 1874 5534
imp 5668 89
all 5669
imp 5670 89
+ 5539 1872
= 17 5672
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 5671 5677
imp 5678 89
imp 5679 89
imp 5530 5680
imp 5681 89
imp 5682 89
imp 1005 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
all 5689
imp 5690 89
imp 5667 5691
imp 778 3707
all 5693
all 5694
imp 5695 869
imp 5696 89
imp 5697 89
imp 1005 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
+ 1290 266
= 184 5707
imp 5708 89
all 5709
imp 5710 89
imp 5711 3707
all 5712
all 5713
* 266 127
s 5715
+ 5716 1
+ 785 142
s 5718
* 5719 5
s 5720
= 5717 5721
imp 5722 89
all 5723
imp 5724 89
* 1 5721
+ 5726 5715
= 17 5727
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
imp 5725 5732
imp 5733 89
imp 5734 89
imp 5714 5735
imp 5736 89
imp 5737 89
imp 1005 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
imp 5706 5746
all 5747
+ 2097 266
= 184 5749
imp 5750 89
all 5751
imp 5752 89
imp 5753 3838
all 5754
all 5755
+ 818 142
s 5757
* 5758 5
s 5759
= 1874 5760
imp 5761 89
all 5762
imp 5763 89
* 1 5760
+ 5765 1872
= 17 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5764 5771
imp 5772 89
imp 5773 89
imp 5756 5774
imp 5775 89
imp 5776 89
imp 1005 5777
imp 5778 89
imp 5779 89
all 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 4535 5785
all 5786
all 5787
imp 4358 5788
imp 778 3943
all 5790
all 5791
imp 5792 869
imp 5793 89
imp 5794 89
imp 1005 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 1289 3943
all 5804
all 5805
imp 5806 1887
imp 5807 89
imp 5808 89
imp 1005 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 5803 5817
all 5818
all 5819
imp 5706 5820
all 5821
spec 1904 464 2327
spec 5822 127 5823
spec 5789 5 5824
mp 1997 5825 2327
spec 5748 142 5826
spec 5692 17 5827
mp 1983 5828 2327
mp 5522 5653 5829
subst 1274 1 5495 5830 2768
+ 464 2147
= 5832 2385
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
* 17 464
+ 5840 2147
* 17 51
+ 5842 2149
= 5841 5843
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5839 5850
+ 127 2945
= 4666 5852
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
+ 5155 2943
+ 1908 2945
= 5860 5861
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5859 5868
all 5869
+ 1906 3014
+ 1908 3016
= 5871 5872
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 4570 5879
all 5880
all 5881
spec 1920 266 2327
spec 5882 17 5883
spec 5870 51 5884
spec 5851 5 5885
mp 1932 5886 2327
subst 5494 5495 1 5831 5887
subst 4322 5484 5 5485 5888
intro 5889
intro 5890
intro 5891
intro 5892
gen 5893
gen 5894
gen 5895
gen 5896
gen 5897
gen 5898
gen 5899
mp 2054 5483 5900
intro 5901
+ 1674 1056
* 127 142
+ 5904 1058
= 5903 5905
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
* 142 266
+ 5913 1074
+ 5496 1076
= 5914 5915
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
* 266 448
+ 1674 5923
= 5924 5905
imp 5925 89
all 5926
imp 5927 89
spec 5920 69 2327
* 464 69
+ 1906 5930
* 464 70
+ 1908 5932
= 5931 5933
spec 5926 70 2327
= 5924 1
* 17 1808
* 266 17
+ 464 5938
* 127 5939
= 5940 1
* 17 1809
* 127 4190
= 5943 1
* 1 5840
+ 5945 1908
* 266 163
+ 5904 5947
= 1 5948
= 5948 1
+ 1908 5945
+ 5904 1
+ 1 5904
= 5952 5953
spec 15 1908 2327
spec 5954 5945 5955
= 5948 5952
= 5947 1
* 1 17
* 464 5959
* 266 3116
= 5961 1
* 1 4202
* 5 5715
= 5964 59
* 1 266
= 1058 5966
spec 66 464 2327
spec 5967 17 5968
refl 5963
law 5970
subst 5965 4202 5840 5969 5971
* 1 464
* 5973 17
* 1010 1
* 5 1058
= 5975 5976
spec 86 1 2327
spec 85 464 5978
spec 5977 17 5979
* 1111 17
* 1056 127
= 5982 1768
spec 5967 1 5968
refl 5981
law 5985
subst 5983 1111 5973 5984 5986
= 1 5982
* 1056 1
* 266 59
= 5989 5990
* 1074 1
* 614 59
= 5992 5993
all 5994
spec 86 464 2327
spec 5995 1 5996
spec 5991 17 5997
subst 5988 5981 5960 5998 5986
subst 5962 5981 5974 5987 5999
subst 5962 5974 5963 5980 6000
subst 5962 5963 5945 5972 6001
= 5947 1058
= 353 1768
spec 66 17 2327
spec 6004 1 6005
refl 5932
law 6007
subst 6003 70 5959 6006 6008
subst 5958 5960 5945 6002 6009
refl 5933
law 6011
subst 5957 5932 5945 6010 6012
subst 5950 5951 5946 5956 6013
subst 5949 5933 5946 6014 6012
+ 5973 127
* 17 6016
+ 1010 142
* 127 6018
= 6019 1
* 17 5973
+ 6021 1908
* 127 1010
+ 6023 5904
= 6024 5953
= 6023 1
* 5959 464
* 3116 1
* 5 353
= 6028 6029
spec 85 17 5978
spec 6030 464 6031
* 70 464
* 163 266
= 6034 5966
refl 6033
law 6036
subst 6035 70 5959 6006 6037
= 1 6034
* 163 1
* 127 59
= 6040 6041
* 2170 1
* 142 59
= 6043 6044
all 6045
spec 86 17 2327
spec 6046 1 6047
spec 6042 464 6048
subst 6039 6033 6021 6049 6037
subst 6026 6033 6027 6038 6050
subst 6026 6027 5945 6032 6051
refl 6022
law 6053
subst 6025 6021 5945 6052 6054
+ 1010 1
* 127 6056
+ 6023 353
= 6057 6058
* 142 8
+ 2170 2172
= 6060 6061
all 6062
spec 74 17 2327
spec 6063 5973 6064
spec 6059 127 6065
subst 6020 6022 5946 6055 6066
= 5943 353
= 4190 1
+ 127 5973
+ 1 142
= 143 6071
spec 15 127 2327
spec 6072 5973 6073
= 4190 143
refl 1809
law 6076
subst 6075 1111 5973 5984 6077
subst 6069 6070 6016 6074 6078
refl 5942
law 6080
subst 6068 1809 6016 6079 6081
subst 5944 6017 5946 6067 6082
subst 5944 5946 5933 6015 6083
= 5940 353
refl 5937
law 6086
subst 6085 1808 1809 2327 6087
subst 5941 5942 5933 6084 6088
* 5 5840
+ 6090 1906
= 1 5940
+ 1639 142
* 17 6093
* 127 5314
= 6095 1
* 17 1639
+ 6097 1906
* 127 5155
+ 6099 1674
+ 1 1674
= 6100 6101
= 6099 1
* 5495 464
* 1908 1
* 17 353
= 6105 6106
all 6042
spec 86 5 2327
spec 6108 17 6109
spec 6107 464 6110
* 69 464
* 448 266
= 6113 5966
spec 6004 5 6005
refl 6112
law 6116
subst 6114 69 5495 6115 6117
= 1 6113
* 448 1
* 127 70
= 6120 6121
spec 6046 5 6047
spec 6122 464 6123
subst 6119 6112 6097 6124 6117
subst 6103 6112 6104 6118 6125
subst 6103 6104 6090 6111 6126
refl 6098
law 6128
subst 6102 6097 6090 6127 6129
+ 5155 1
* 127 6131
+ 6099 353
= 6132 6133
spec 6063 1639 6064
spec 6134 142 6135
subst 6096 6098 6091 6130 6136
= 5939 1
= 2814 4048
spec 15 142 2327
spec 6139 1639 6140
= 5939 2814
spec 5967 5 5968
refl 1808
law 6144
subst 6142 1109 1639 6143 6145
subst 6138 4539 6093 6141 6146
subst 6085 1808 6093 6147 6087
subst 5941 6094 6091 6137 6148
subst 6092 5937 6091 6149 6087
+ 1906 6090
+ 1674 1
= 6152 6101
spec 15 1906 2327
spec 6153 6090 6154
= 5924 6152
= 5923 1
* 464 5495
* 266 1908
= 6159 1
* 5 4202
* 17 5715
= 6162 70
refl 6161
law 6164
subst 6163 4202 5840 5969 6165
* 1639 17
* 5155 1
* 17 1058
= 6168 6169
spec 6108 464 6109
spec 6170 17 6171
* 1109 17
* 5938 127
= 6174 1768
refl 6173
law 6176
subst 6175 1109 1639 6143 6177
= 1 6174
* 5938 1
* 266 70
= 6180 6181
spec 5995 5 5996
spec 6182 17 6183
subst 6179 6173 6158 6184 6177
subst 6160 6173 6167 6178 6185
subst 6160 6167 6161 6172 6186
subst 6160 6161 6090 6166 6187
= 5923 1058
refl 5930
law 6190
subst 6189 69 5495 6115 6191
subst 6157 6158 6090 6188 6192
refl 5931
law 6194
subst 6156 5930 6090 6193 6195
subst 5936 6151 6091 6155 6196
subst 5936 6091 5937 6150 6197
subst 5936 5937 5933 6089 6198
mp 5934 5935 6199
intro 6200
mp 5928 5929 6201
intro 6202
mp 5922 2327 6203
intro 6204
gen 6205
mp 1812 2327 6206
intro 6207
dne 6208
mp 5912 2327 6209
intro 6210
gen 6211
mp 1815 2327 6212
intro 6213
dne 6214
intro 6215
gen 6216
gen 6217
gen 6218
gen 6219
mp 1921 5902 6220
intro 6221
imp 888 1854
all 6223
all 6224
imp 6225 908
imp 6226 89
imp 6227 89
imp 1005 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
+ 785 884
= 184 6237
imp 6238 89
all 6239
imp 6240 89
imp 6241 1854
all 6242
all 6243
+ 266 656
s 6245
* 6246 5
s 6247
= 1874 6248
imp 6249 89
all 6250
imp 6251 89
* 1 6248
+ 6253 1872
= 17 6254
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
imp 6252 6259
imp 6260 89
imp 6261 89
imp 6244 6262
imp 6263 89
imp 6264 89
imp 1005 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6236 6273
all 6274
imp 1900 6275
all 6276
imp 250 1753
all 6278
all 6279
imp 6280 1145
imp 6281 89
imp 6282 89
imp 1005 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
+ 614 0
= 184 6292
imp 6293 89
all 6294
imp 6295 89
imp 6296 1753
all 6297
all 6298
* 142 127
s 6300
+ 6301 1
+ 464 0
s 6303
* 6304 5
s 6305
= 6302 6306
imp 6307 89
all 6308
imp 6309 89
* 1 6306
+ 6311 6300
= 17 6312
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
imp 6310 6317
imp 6318 89
imp 6319 89
imp 6299 6320
imp 6321 89
imp 6322 89
imp 1005 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6291 6331
all 6332
ind 1900
+ 785 0
= 184 6335
imp 6336 89
all 6337
imp 6338 89
imp 6339 1854
all 6340
all 6341
+ 266 0
s 6343
* 6344 5
s 6345
= 760 6346
imp 6347 89
all 6348
imp 6349 89
* 1 6346
+ 6351 127
= 17 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 6350 6357
imp 6358 89
imp 6359 89
imp 6342 6360
imp 6361 89
imp 6362 89
imp 1005 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
= 1 69
= 70 17
imp 250 1854
all 6374
all 6375
imp 6376 1145
imp 6377 89
imp 6378 89
imp 1005 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 275
spec 1725 127 2327
spec 6388 1 6389
mp 6291 6390 2327
subst 1274 1 51 6391 2768
subst 6373 51 1 6392 5485
refl 59
law 6394
subst 6372 59 5 6393 6395
imp 4021 5290
imp 6397 89
imp 6398 89
imp 1005 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
= 1 4456
refl 5398
law 6409
subst 6408 5398 17 5403 6410
subst 6407 17 5398 6411 2327
subst 6371 5 59 6396 6412
intro 6413
gen 6414
mp 6333 6334 6415
imp 1009 1952
all 6417
all 6418
imp 6419 1044
imp 6420 89
imp 6421 89
imp 1005 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
= 5 5973
imp 6431 89
imp 6430 6432
imp 6433 89
imp 6434 89
all 6435
imp 1240 1952
all 6437
all 6438
imp 6439 1260
imp 6440 89
imp 6441 89
imp 1005 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 1354 2113
all 6451
all 6452
imp 6453 1580
imp 6454 89
imp 6455 89
imp 1005 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
all 6462
imp 6463 89
= 5 5966
imp 6465 89
imp 6464 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6450 6471
imp 888 2113
all 6473
all 6474
imp 6475 908
imp 6476 89
imp 6477 89
imp 1005 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
= 5 5387
imp 6487 89
imp 3927 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6486 6493
all 6494
spec 1778 142 2327
spec 6495 5 6496
spec 6472 1 6497
mp 6236 6498 2327
+ 818 1236
= 184 6500
imp 6501 89
all 6502
imp 6503 89
imp 6504 1952
all 6505
all 6506
* 266 142
s 6508
+ 6509 1
+ 614 658
s 6511
* 6512 5
s 6513
= 6510 6514
imp 6515 89
all 6516
imp 6517 89
* 1 6514
+ 6519 6508
= 17 6520
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
imp 6518 6525
imp 6526 89
imp 6527 89
imp 6507 6528
imp 6529 89
imp 6530 89
imp 1005 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
+ 1290 2201
= 184 6540
imp 6541 89
all 6542
imp 6543 89
imp 6544 2113
all 6545
all 6546
s 6237
* 6548 5
s 6549
= 760 6550
imp 6551 89
all 6552
imp 6553 89
* 1 6550
+ 6555 127
= 17 6556
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
imp 6554 6561
imp 6562 89
imp 6563 89
imp 6547 6564
imp 6565 89
imp 6566 89
imp 1005 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
* 353 464
* 2170 266
= 6577 1
* 127 5973
* 142 1010
= 6580 2172
subst 2695 5 5973 2327 2704
refl 6579
law 6583
subst 6581 5973 5 6582 6584
* 1 1674
= 1 6580
= 6580 1
* 1768 464
* 5 142
* 6590 1
* 5 2172
= 6591 6592
spec 85 127 5978
spec 6593 464 6594
= 6577 5966
spec 3127 1 3128
refl 6576
law 6598
subst 6596 353 1768 6597 6599
= 1 6577
* 1109 1
* 464 59
= 6602 6603
all 6604
spec 86 127 2327
spec 6605 1 6606
spec 6045 464 6607
subst 6601 6576 6579 6608 6599
subst 6588 6576 6589 6600 6609
subst 6588 6589 6586 6595 6610
subst 6587 6579 6586 6611 6584
subst 6578 6589 6586 6595 6600
subst 6578 6586 6579 6612 6613
subst 6578 6579 163 6585 6614
* 614 142
* 6616 818
s 6617
+ 6618 1
= 6619 2739
imp 6620 89
all 6621
imp 6622 89
+ 2744 6617
= 17 6624
imp 6625 89
all 6626
imp 6627 89
imp 6628 89
imp 6623 6629
imp 6630 89
imp 6631 89
imp 4439 6632
imp 6633 89
imp 6634 89
imp 1005 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
s 148
+ 142 183
+ 464 127
s 6646
= 6647 1
+ 17 142
+ 51 6649
+ 464 398
= 1 6651
= 6651 1
+ 142 5355
+ 464 5357
= 6655 1
+ 51 148
+ 51 6646
= 6658 231
spec 6139 17 6140
refl 6657
law 6661
subst 6659 148 6649 6660 6662
+ 464 231
+ 51 2814
= 6664 6665
+ 266 8
+ 5 5318
= 6667 6668
all 6669
spec 34 142 2327
spec 6670 51 6671
spec 6666 17 6672
subst 6656 6657 6650 6663 6673
= 6651 2814
refl 6645
law 6676
subst 6675 183 5355 5413 6677
subst 6653 6654 6650 6674 6678
subst 6652 6645 6650 6679 6677
+ 6649 51
+ 127 464
+ 6682 51
= 6683 1
+ 51 142
+ 17 6685
+ 127 231
+ 51 128
= 6687 6688
+ 142 8
+ 5 143
= 6690 6691
all 6692
spec 34 17 2327
spec 6693 51 6694
spec 6689 142 6695
+ 142 51
+ 17 6697
+ 464 51
+ 127 6699
= 6700 128
spec 6139 51 6140
refl 6698
law 6703
subst 6701 6697 6685 6702 6704
+ 6682 1
+ 127 2814
= 6706 6707
+ 142 5
+ 6709 1
= 6710 6690
all 6711
spec 23 17 2327
spec 6712 142 6713
spec 6708 51 6714
subst 6684 6698 6686 6705 6715
subst 6684 6686 6650 6696 6716
s 6649
= 1 6683
+ 6649 0
s 6720
+ 6682 0
s 6722
= 6723 208
add0 6649
law 6725
refl 6721
law 6727
subst 6724 6720 6649 6726 6728
addS 6649 0
law 6730
subst 6684 6721 6718 6729 6731
refl 6681
law 6733
subst 6719 6681 6718 6732 6734
= 6647 208
refl 6644
law 6737
subst 6736 148 6649 6660 6738
subst 6648 6718 6681 6735 6739
subst 6648 6681 6650 6717 6740
subst 6648 6650 6645 6680 6741
+ 818 614
= 184 6743
imp 6744 89
all 6745
imp 6746 89
imp 6747 1952
all 6748
all 6749
+ 614 464
s 6751
* 6752 5
s 6753
= 5717 6754
imp 6755 89
all 6756
imp 6757 89
* 1 6754
+ 6759 5715
= 17 6760
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
imp 6758 6765
imp 6766 89
imp 6767 89
imp 6750 6768
imp 6769 89
imp 6770 89
imp 1005 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
+ 1290 785
= 184 6780
imp 6781 89
all 6782
imp 6783 89
imp 6784 2113
all 6785
all 6786
s 1285
* 6788 5
s 6789
= 760 6790
imp 6791 89
all 6792
imp 6793 89
* 1 6790
+ 6795 127
= 17 6796
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
imp 6794 6801
imp 6802 89
imp 6803 89
imp 6787 6804
imp 6805 89
imp 6806 89
imp 1005 6807
imp 6808 89
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
s 6780
= 184 6816
imp 6817 89
all 6818
imp 6819 89
imp 6820 2113
all 6821
all 6822
* 127 818
s 6824
+ 6825 1
s 6788
* 6827 5
s 6828
= 6826 6829
imp 6830 89
all 6831
imp 6832 89
* 1 6829
+ 6834 6824
= 17 6835
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 6833 6840
imp 6841 89
imp 6842 89
imp 6823 6843
imp 6844 89
imp 6845 89
imp 1005 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 6815 6854
imp 888 3707
all 6856
all 6857
* 127 1290
s 6859
+ 6860 1
= 6861 894
imp 6862 89
all 6863
imp 6864 89
+ 899 6859
= 17 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 6865 6871
imp 6872 89
imp 6873 89
imp 6858 6874
imp 6875 89
imp 6876 89
imp 1005 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
imp 5706 6885
all 6886
spec 1703 464 2327
spec 6887 148 6888
spec 6855 353 6889
* 614 127
s 6891
+ 6892 1
= 6893 6790
imp 6894 89
all 6895
imp 6896 89
+ 6795 6891
= 17 6898
imp 6899 89
all 6900
imp 6901 89
imp 6902 89
imp 6897 6903
imp 6904 89
imp 6905 89
imp 6787 6906
imp 6907 89
imp 6908 89
imp 1005 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6464 6917
spec 6918 1 2327
mp 6430 6919 2327
mp 6779 6890 6920
subst 6643 6644 6645 6742 6921
subst 6575 6576 163 6615 6922
intro 6923
mp 6431 2327 2327
intro 6925
intro 6926
mp 6433 2327 6927
intro 6928
dne 6929
mp 6431 6924 6930
intro 6931
mp 6430 2327 2327
intro 6933
intro 6934
mp 6433 2327 6935
intro 6936
dne 6937
mp 6430 6932 6938
intro 6939
mp 6434 6940 2327
mp 6539 2327 6941
intro 6942
gen 6943
mp 6436 6499 6944
intro 6945
dne 6946
intro 6947
gen 6948
intro 6949
gen 6950
mp 6277 6416 6951
intro 6952
gen 6953
gen 6954
gen 6955
mp 1905 6222 6956
intro 6957
+ 464 1056
+ 127 1058
= 6959 6960
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
+ 266 1074
+ 142 1076
= 6968 6969
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
+ 464 1074
= 6977 6969
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
all 6982
+ 614 1922
+ 464 1924
= 6984 6985
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
all 6990
imp 6991 89
+ 785 2147
+ 266 2149
= 6993 6994
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
* 785 148
+ 614 7002
= 7003 6985
imp 7004 89
all 7005
imp 7006 89
spec 6999 150 2327
* 614 150
+ 266 7009
* 614 25
+ 142 7011
= 7010 7012
spec 7005 25 2327
= 7003 1
+ 266 6891
+ 7016 1074
* 785 142
+ 614 7018
* 785 17
+ 7019 7020
= 7021 1
* 614 17
+ 464 7023
+ 7024 1074
* 785 127
+ 266 7026
+ 7027 7020
= 7028 1
+ 6977 7023
+ 266 7020
+ 7031 7026
= 7032 1
+ 6969 7023
+ 464 1922
+ 7035 7026
= 7036 1
* 17 614
+ 7038 142
+ 5387 7039
* 785 150
+ 464 7041
= 1 7042
= 7042 1
+ 5387 7038
+ 142 7045
* 127 785
+ 1738 7047
+ 464 7048
= 7049 1
+ 142 7038
+ 5387 7051
+ 464 7047
+ 1738 7053
+ 1738 1
= 7054 7055
spec 6139 7038 6140
refl 7052
law 7058
subst 7056 7051 7039 7057 7059
+ 464 7055
+ 1738 2814
= 7061 7062
spec 6670 5387 6671
spec 7063 7038 7064
subst 7050 7052 7040 7060 7065
= 7042 2814
= 7041 1
* 614 42
+ 5 127
* 785 7070
= 7071 1
+ 1076 7023
+ 1922 7026
= 7074 1
+ 5387 7023
+ 1738 7026
= 7077 7055
spec 4051 17 4052
refl 7076
law 7080
subst 7078 7023 7038 7079 7081
+ 1 7026
= 7074 7083
spec 4051 1 4052
refl 7073
law 7086
subst 7084 1076 5387 7085 7087
subst 7075 7076 7045 7082 7088
* 785 8
+ 1922 1924
= 7090 7091
* 818 8
+ 2147 2149
= 7093 7094
all 7095
spec 74 614 2327
spec 7096 1 7097
spec 7092 17 7098
subst 7072 7073 7045 7089 7099
= 7041 1924
spec 5392 1 5393
refl 7011
law 7103
subst 7101 25 42 7102 7104
subst 7068 7069 7045 7100 7105
refl 7012
law 7107
subst 7067 7011 7045 7106 7108
subst 7044 7046 7040 7066 7109
subst 7043 7012 7040 7110 7108
+ 5387 142
+ 7112 7038
+ 1738 464
+ 7114 7047
= 7115 1
+ 7114 1
= 7117 7062
* 17 818
+ 7119 5
+ 7120 1
+ 7119 8
= 7121 7122
all 7123
spec 23 5387 2327
spec 7124 142 7125
spec 7118 7038 7126
subst 7116 7052 7040 7060 7127
+ 7112 7023
+ 7114 7026
= 7130 7117
refl 7129
law 7132
subst 7131 7023 7038 7079 7133
= 7036 7083
= 7035 1
+ 142 5387
spec 6139 5387 6140
= 7035 2814
refl 6969
law 7140
subst 7139 1076 5387 7085 7141
subst 7136 7137 7112 7138 7142
refl 7034
law 7144
subst 7135 6969 7112 7143 7145
subst 7037 7129 7113 7134 7146
subst 7037 7113 7040 7128 7147
subst 7037 7040 7012 7111 7148
= 7032 7083
refl 7030
law 7151
subst 7150 6977 6969 2327 7152
subst 7033 7034 7012 7149 7153
+ 7038 464
+ 1512 7155
= 1 7032
+ 1512 464
+ 7158 7038
* 17 785
+ 7160 266
+ 7161 7047
= 7162 1
+ 464 7038
+ 1512 7164
+ 266 7047
+ 7160 7166
+ 7160 1
= 7167 7168
spec 5332 7038 5333
refl 7165
law 7171
subst 7169 7164 7155 7170 7172
+ 7161 1
+ 7160 5318
= 7174 7175
+ 6824 5
+ 7177 1
+ 6824 8
= 7178 7179
all 7180
spec 23 1512 2327
spec 7181 464 7182
spec 7176 7038 7183
subst 7163 7165 7156 7173 7184
+ 7158 7023
+ 7161 7026
= 7187 7174
refl 7186
law 7189
subst 7188 7023 7038 7079 7190
= 7031 1
+ 464 1512
spec 5332 1512 5333
= 7031 5318
spec 4051 5 4052
refl 6977
law 7197
subst 7195 1074 1512 7196 7198
subst 7192 7193 7158 7194 7199
subst 7150 6977 7158 7200 7152
subst 7033 7186 7159 7191 7201
subst 7033 7159 7156 7185 7202
subst 7157 7030 7156 7203 7152
+ 7155 1512
+ 7047 266
+ 7206 7160
= 7207 1
+ 7038 7158
+ 7047 7168
+ 7047 1
+ 7160 7211
= 7210 7212
* 142 818
+ 7214 8
+ 7214 1
+ 5 7216
= 7215 7217
all 7218
spec 34 7038 2327
spec 7219 1512 7220
spec 7213 464 7221
+ 7038 7193
+ 266 7160
+ 7047 7224
= 7225 7211
refl 7223
law 7227
subst 7226 7193 7158 7194 7228
+ 7206 1
+ 7047 5318
= 7230 7231
+ 7214 5
+ 7233 1
= 7234 7215
all 7235
spec 23 7038 2327
spec 7236 464 7237
spec 7232 1512 7238
subst 7208 7223 7209 7229 7239
subst 7208 7209 7156 7222 7240
+ 7155 1074
+ 7206 7020
= 7243 7230
refl 7242
law 7245
subst 7244 1074 1512 7196 7246
+ 1 7020
= 7028 7248
= 7027 1
= 7027 5318
refl 7024
law 7252
subst 7251 7023 7038 7079 7253
subst 7250 7164 7155 7170 7254
refl 7025
law 7256
subst 7249 7024 7155 7255 7257
subst 7029 7242 7205 7247 7258
subst 7029 7205 7156 7241 7259
subst 7029 7156 7030 7204 7260
subst 7029 7030 7012 7154 7261
= 7021 7248
refl 7017
law 7264
subst 7263 7016 7024 2327 7265
subst 7022 7025 7012 7262 7266
+ 1512 5316
= 1 7021
+ 5316 1512
+ 2117 614
+ 7271 7160
= 7272 1
+ 1512 266
+ 5309 7274
+ 2117 7168
+ 2117 1
+ 7160 7277
= 7276 7278
+ 4490 8
+ 4490 1
+ 5 7281
= 7280 7282
all 7283
spec 34 5309 2327
spec 7284 1512 7285
spec 7279 266 7286
+ 266 1512
+ 5309 7288
+ 614 7160
+ 2117 7290
= 7291 7277
spec 5361 1512 5362
refl 7289
law 7294
subst 7292 7288 7274 7293 7295
+ 7271 1
+ 2117 5346
= 7297 7298
+ 4490 5
+ 7300 1
= 7301 7280
all 7302
spec 23 5309 2327
spec 7303 266 7304
spec 7299 1512 7305
subst 7273 7289 7275 7296 7306
subst 7273 7275 7268 7287 7307
+ 5316 1074
+ 7271 7020
= 7310 7297
refl 7309
law 7312
subst 7311 1074 1512 7196 7313
= 7019 1
spec 5361 5309 5362
= 7019 5346
spec 4051 127 4052
refl 7016
law 7319
subst 7317 6891 5309 7318 7320
subst 7315 5310 5316 7316 7321
subst 7263 7016 5316 7322 7265
subst 7022 7309 7270 7314 7323
subst 7022 7270 7268 7308 7324
subst 7269 7017 7268 7325 7265
+ 1512 5309
+ 266 7327
+ 7160 2117
+ 614 7329
= 7330 1
+ 1512 5310
+ 7160 2118
= 7333 7168
refl 7332
law 7335
subst 7334 5310 5316 7316 7336
+ 614 7168
+ 7160 5346
= 7338 7339
+ 785 8
+ 785 1
+ 5 7342
= 7341 7343
all 7344
spec 34 266 2327
spec 7345 1512 7346
spec 7340 5309 7347
subst 7331 7332 7268 7337 7348
= 7003 5346
= 7002 1
* 614 7070
* 785 6649
= 7353 1
+ 1074 6891
+ 7020 7018
= 7356 1
+ 1512 6891
+ 7160 7018
= 7359 7168
refl 7358
law 7361
subst 7360 6891 5309 7318 7362
+ 1 7018
= 7356 7364
refl 7355
law 7366
subst 7365 1074 1512 7196 7367
subst 7357 7358 7327 7363 7368
* 785 25
+ 7020 1924
= 7370 7371
spec 7096 5 7097
spec 7372 127 7373
subst 7354 7355 7327 7369 7374
= 7002 1924
spec 6072 5 6073
refl 7009
law 7378
subst 7376 150 7070 7377 7379
subst 7351 7352 7327 7375 7380
refl 7010
law 7382
subst 7350 7009 7327 7381 7383
subst 7015 7328 7268 7349 7384
subst 7015 7268 7017 7326 7385
subst 7015 7017 7012 7267 7386
mp 7013 7014 7387
intro 7388
mp 7007 7008 7389
intro 7390
mp 7001 2327 7391
intro 7392
gen 7393
mp 6980 2327 7394
intro 7395
dne 7396
mp 6992 2327 7397
intro 7398
gen 7399
mp 6983 2327 7400
intro 7401
dne 7402
mp 6976 2327 7403
intro 7404
gen 7405
mp 1812 2327 7406
intro 7407
dne 7408
mp 6967 2327 7409
intro 7410
gen 7411
mp 1815 2327 7412
intro 7413
dne 7414
intro 7415
intro 7416
gen 7417
gen 7418
gen 7419
gen 7420
mp 1838 6958 7421
intro 7422
* 17 0
+ 5 7424
+ 5 70
= 7425 7426
imp 7427 89
all 7428
imp 7429 89
spec 1803 0 2327
* 5 0
+ 1 7432
= 7433 7433
spec 7428 0 2327
refl 7433
law 7436
mp 7434 7435 7437
intro 7438
mp 7430 7431 7439
intro 7440
gen 7441
gen 7442
mp 1807 7423 7443
intro 7444
imp 1240 1753
all 7446
all 7447
= 657 1246
imp 7449 89
all 7450
imp 7451 89
+ 1251 142
= 17 7453
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
imp 7452 7458
imp 7459 89
imp 7460 89
imp 7448 7461
imp 7462 89
imp 7463 89
imp 1005 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 7448 1260
imp 7473 89
imp 7474 89
imp 1005 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7483 119
imp 7472 7484
all 7485
all 7486
imp 1794 7487
all 7488
imp 250 1527
all 7490
all 7491
= 657 233
imp 7493 89
all 7494
imp 7495 89
+ 238 142
= 17 7497
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
imp 7496 7502
imp 7503 89
imp 7504 89
imp 7492 7505
imp 7506 89
imp 7507 89
imp 1005 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 7492 1145
imp 7517 89
imp 7518 89
imp 1005 7519
imp 7520 89
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
imp 7527 119
imp 7516 7528
all 7529
all 7530
ind 1794
imp 6291 275
spec 1725 17 2327
spec 7533 1 7534
mp 7527 7535 2327
subst 1274 1 51 7536 2768
spec 7533 5 7534
mp 7516 7538 2327
subst 4359 51 1 7537 7539
intro 7540
intro 7541
gen 7542
gen 7543
mp 7531 7532 7544
imp 2065 1580
imp 7546 89
imp 7547 89
imp 1005 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
all 7554
imp 7555 89
= 17 3126
imp 7557 89
imp 7556 7558
imp 7559 89
imp 7560 89
all 7561
= 184 2201
imp 7563 89
all 7564
imp 7565 89
imp 7566 1854
all 7567
all 7568
s 884
* 7570 5
s 7571
= 760 7572
imp 7573 89
all 7574
imp 7575 89
* 1 7572
+ 7577 127
= 17 7578
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
imp 7576 7583
imp 7584 89
imp 7585 89
imp 7569 7586
imp 7587 89
imp 7588 89
imp 1005 7589
imp 7590 89
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 1955 2255
imp 7598 89
imp 7599 89
imp 1005 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 6432
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 7597 7613
imp 888 1952
all 7615
all 7616
imp 7617 908
imp 7618 89
imp 7619 89
imp 1005 7620
imp 7621 89
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
all 7626
imp 7627 89
imp 3815 6466
imp 7629 89
imp 7630 89
all 7631
imp 7632 89
imp 7628 7633
all 7634
spec 1778 127 2327
spec 7635 17 7636
spec 7614 5 7637
mp 7472 7638 2327
= 17 5973
imp 7640 89
imp 7608 7641
imp 7642 89
imp 7643 89
all 7644
= 657 7572
imp 7646 89
all 7647
imp 7648 89
+ 7577 142
= 17 7650
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
imp 7649 7655
imp 7656 89
imp 7657 89
imp 7569 7658
imp 7659 89
imp 7660 89
imp 1005 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
= 184 2579
imp 7670 89
all 7671
imp 7672 89
imp 7673 1952
all 7674
all 7675
s 1236
* 7677 5
s 7678
= 760 7679
imp 7680 89
all 7681
imp 7682 89
* 1 7679
+ 7684 127
= 17 7685
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
imp 7683 7690
imp 7691 89
imp 7692 89
imp 7676 7693
imp 7694 89
imp 7695 89
imp 1005 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
imp 5667 6466
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
imp 7704 7709
spec 6495 127 6496
spec 7710 5 7711
mp 7669 7712 2327
= 127 17
= 142 1
= 5155 1
= 1 127
mp 7640 2327 2327
intro 7718
intro 7719
mp 7642 2327 7720
intro 7721
dne 7722
refl 17
law 7724
subst 7717 17 5973 7723 7725
= 5155 5966
= 657 1958
imp 7728 89
all 7729
imp 7730 89
+ 1963 142
= 17 7732
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
imp 7731 7737
imp 7738 89
imp 7739 89
imp 1955 7740
imp 7741 89
imp 7742 89
imp 1005 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
all 7749
imp 7750 89
= 1956 2203
imp 7752 89
all 7753
imp 7754 89
+ 2208 464
= 17 7756
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
imp 7755 7761
imp 7762 89
imp 7763 89
imp 5656 7764
imp 7765 89
imp 7766 89
imp 1005 7767
imp 7768 89
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 5667 4359
imp 7775 7776
imp 4640 2595
imp 7778 89
imp 7779 89
imp 1005 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 4640 2885
imp 7789 89
imp 7790 89
imp 1005 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 7799 119
imp 7788 7800
all 7801
spec 7802 5 2327
spec 7777 1 7803
= 127 1639
imp 7805 89
imp 7751 7806
mp 7751 2327 2327
intro 7808
intro 7809
mp 7807 2327 7810
intro 7811
dne 7812
mp 7751 7804 7813
mp 7608 2327 2327
intro 7815
intro 7816
mp 7642 2327 7817
intro 7818
dne 7819
mp 7608 7814 7820
refl 1639
law 7822
subst 7727 5 1 7821 7823
subst 7716 5973 17 7726 7824
mp 7805 2327 2327
intro 7826
intro 7827
mp 7807 2327 7828
intro 7829
dne 7830
subst 7715 1639 17 7825 7831
mp 7714 2327 7832
intro 7833
gen 7834
mp 7645 7713 7835
intro 7836
dne 7837
mp 37 2327 7838
intro 7839
gen 7840
mp 7562 7639 7841
intro 7842
dne 7843
intro 7844
intro 7845
gen 7846
gen 7847
intro 7848
gen 7849
mp 7489 7545 7850
gen 7851
mp 1796 7445 7852
intro 7853
imp 7562 89
= 127 5973
imp 7856 89
imp 7608 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
* 658 17
s 7863
= 7 7864
imp 7865 89
all 7866
imp 7867 89
* 1 7864
+ 7869 5
= 127 7870
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
imp 7868 7875
imp 7876 89
imp 7877 89
all 7878
= 464 258
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
imp 256 7884
imp 7885 89
imp 7886 89
all 7887
imp 7888 89
all 7889
spec 435 5 2327
spec 7890 1 7891
spec 433 127 7892
= 142 5966
imp 7894 89
imp 5667 7895
imp 7896 89
imp 7897 89
all 7898
imp 7899 89
spec 7898 1 2327
= 142 998
imp 7902 89
all 7903
imp 7904 89
imp 7905 89
imp 997 7906
imp 7907 89
= 266 258
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
imp 256 7913
imp 7914 89
= 266 1846
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 1845 7920
imp 7921 89
imp 7915 7922
imp 1354 7923
all 7924
all 7925
= 184 1359
imp 7927 89
all 7928
imp 7929 89
+ 1364 17
= 142 7931
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
imp 7930 7936
imp 7937 89
imp 7938 89
imp 7926 7939
imp 7940 89
imp 7941 89
imp 7908 7942
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
spec 7606 17 2327
* 51 17
s 7949
= 993 7950
imp 7951 89
all 7952
imp 7953 89
* 1 7950
+ 7955 51
= 127 7956
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
imp 7954 7961
imp 7962 89
* 281 142
s 7964
= 1740 7965
imp 7966 89
all 7967
imp 7968 89
* 1 7965
+ 7970 1738
= 464 7971
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
imp 7969 7976
imp 7977 89
imp 842 7978
imp 1009 7979
all 7980
all 7981
imp 7982 7878
imp 7983 89
imp 7984 89
imp 7963 7985
imp 7986 89
spec 7945 5 2327
mp 7963 2327 2327
= 760 2201
imp 7990 89
all 7991
imp 7992 89
= 7 484
imp 7994 89
all 7995
imp 7996 89
* 1 484
+ 7998 5
= 266 7999
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
imp 7997 8004
imp 8005 89
* 925 464
s 8007
= 1841 8008
imp 8009 89
all 8010
imp 8011 89
* 1 8008
+ 8013 1839
= 266 8014
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 8012 8019
imp 8020 89
imp 8006 8021
imp 7993 8022
* 281 266
s 8024
= 1939 8025
imp 8026 89
all 8027
imp 8028 89
* 1 8025
+ 8030 1937
= 614 8031
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
imp 8029 8036
imp 8037 89
imp 623 8038
imp 7673 8039
all 8040
spec 8041 5 2327
spec 8023 1 8042
= 5346 1236
imp 8044 89
all 8045
imp 8046 89
= 760 785
imp 8048 89
all 8049
imp 8050 89
= 7342 5
imp 8052 89
all 8053
imp 8054 89
imp 8055 2828
imp 8051 8056
= 657 17
imp 8058 89
all 8059
imp 8060 89
= 657 5
imp 8062 89
all 8063
imp 8064 89
imp 123 8065
imp 8061 8066
all 8067
spec 140 6 2327
spec 8068 266 8069
spec 8057 884 8070
mp 1009 8071 2327
spec 117 266 2327
mp 8047 8072 8073
mp 1240 8043 8074
mp 842 8075 2327
intro 8076
intro 8077
gen 8078
gen 8079
mp 7982 2327 8080
mp 7877 8081 2327
intro 8082
mp 7984 7989 8083
intro 8084
mp 7987 7988 8085
intro 8086
mp 7947 7948 8087
intro 8088
mp 7608 2327 8089
* 1244 17
s 8091
= 1012 8092
imp 8093 89
all 8094
imp 8095 89
* 1 8092
+ 8097 1010
= 127 8098
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
imp 8096 8103
imp 8104 89
= 657 8092
imp 8106 89
all 8107
imp 8108 89
+ 8097 142
= 127 8110
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
imp 8109 8115
imp 8116 89
* 7570 127
s 8118
= 1956 8119
imp 8120 89
all 8121
imp 8122 89
* 1 8119
+ 8124 464
= 142 8125
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 8123 8130
imp 8131 89
= 7 8119
imp 8133 89
all 8134
imp 8135 89
+ 8124 5
= 142 8137
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
imp 8136 8142
imp 8143 89
imp 8144 7715
imp 8132 8145
* 7677 142
s 8147
= 184 8148
imp 8149 89
all 8150
imp 8151 89
* 1 8148
+ 8153 17
= 464 8154
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
imp 8152 8159
imp 8160 89
= 7 8148
imp 8162 89
all 8163
imp 8164 89
+ 8153 5
= 464 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 8165 8171
imp 8172 89
imp 8173 119
imp 8161 8174
all 8175
= 184 484
imp 8177 89
all 8178
imp 8179 89
+ 7998 17
= 266 8181
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
imp 8180 8186
imp 8187 89
imp 8006 119
imp 8188 8189
all 8190
all 8191
= 614 558
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
imp 556 8197
imp 8198 89
= 614 712
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
imp 711 8204
imp 8205 89
imp 8206 119
imp 8199 8207
all 8208
all 8209
all 8210
spec 725 17 2327
spec 8211 5 8212
spec 8192 656 8213
spec 8176 127 8214
spec 8146 5973 8215
mp 8117 8216 2327
= 1956 658
imp 8218 89
all 8219
imp 8220 89
= 2513 884
imp 8222 89
all 8223
imp 8224 89
* 884 127
s 8226
= 7 8227
imp 8228 89
all 8229
imp 8230 89
* 1 8227
+ 8232 5
= 142 8233
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
imp 8231 8238
imp 8239 89
= 1514 8119
imp 8241 89
all 8242
imp 8243 89
+ 8124 1512
= 142 8245
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
imp 8244 8250
imp 8251 89
imp 8240 8252
imp 8225 8253
imp 1240 7979
all 8255
spec 8256 142 2327
spec 8254 1 8257
spec 107 656 2327
mp 8221 8258 8259
mp 7877 8260 2327
mp 8105 8217 8261
mp 7856 8090 8262
intro 8263
mp 7859 7901 8264
intro 8265
mp 7900 2327 8266
intro 8267
gen 8268
mp 7879 7893 8269
intro 8270
dne 8271
intro 8272
mp 907 2327 2327
intro 8274
intro 8275
mp 1727 2327 8276
intro 8277
dne 8278
mp 907 8273 8279
intro 8280
mp 1673 2327 2327
intro 8282
intro 8283
mp 1727 2327 8284
intro 8285
dne 8286
mp 1673 8281 8287
intro 8288
mp 1728 2327 2327
intro 8290
intro 8291
mp 1730 2327 8292
intro 8293
dne 8294
mp 1728 8289 8295
intro 8296
mp 1005 2327 2327
intro 8298
intro 8299
mp 1730 2327 8300
intro 8301
dne 8302
mp 1005 8297 8303
intro 8304
mp 1731 8305 2327
mp 7862 2327 8306
intro 8307
gen 8308
mp 1733 2327 8309
intro 8310
dne 8311
mp 7855 2327 8312
intro 8313
gen 8314
mp 1736 2327 8315
intro 8316
dne 8317
intro 8318
gen 8319
gen 8320
gen 8321
mp 1779 7854 8322
intro 8323
= 5 51
= 17 51
= 657 7950
imp 8327 89
all 8328
imp 8329 89
+ 7955 142
= 127 8331
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 8330 8336
imp 8337 89
= 7 7950
imp 8339 89
all 8340
imp 8341 89
+ 7955 5
= 127 8343
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
imp 8342 8348
imp 8349 89
= 127 1
imp 8350 8351
imp 8338 8352
* 51 127
s 8354
= 184 8355
imp 8356 89
all 8357
imp 8358 89
* 1 8355
+ 8360 17
= 142 8361
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
imp 8359 8366
imp 8367 89
= 7 8355
imp 8369 89
all 8370
imp 8371 89
+ 8360 5
= 142 8373
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
imp 8372 8378
imp 8379 89
imp 8380 119
imp 8368 8381
all 8382
= 266 558
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
imp 556 8388
imp 8389 89
= 266 712
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
imp 711 8395
imp 8396 89
imp 8397 119
imp 8390 8398
all 8399
all 8400
all 8401
spec 725 5 2327
spec 8402 1 8403
spec 723 0 8404
spec 8383 17 8405
spec 8353 51 8406
mp 1144 8407 2327
mp 1005 8408 2327
intro 8409
mp 1144 2327 2327
intro 8411
intro 8412
mp 1713 2327 8413
intro 8414
dne 8415
mp 1144 8410 8416
intro 8417
mp 1712 2327 2327
intro 8419
intro 8420
mp 1713 2327 8421
intro 8422
dne 8423
mp 1712 8418 8424
intro 8425
mp 1714 2327 2327
intro 8427
intro 8428
mp 1716 2327 8429
intro 8430
dne 8431
mp 1714 8426 8432
intro 8433
mp 1716 2327 8300
intro 8435
dne 8436
mp 1005 8434 8437
intro 8438
mp 1717 8439 2327
mp 8326 2327 8440
intro 8441
gen 8442
mp 1719 2327 8443
intro 8444
dne 8445
mp 8325 2327 8446
intro 8447
gen 8448
mp 1722 2327 8449
intro 8450
dne 8451
intro 8452
gen 8453
gen 8454
mp 1726 8324 8455
intro 8456
imp 1737 89
all 8458
imp 8459 89
imp 1707 8460
all 8461
imp 1723 89
all 8463
imp 8464 89
ind 1707
spec 8463 51 2327
spec 1669 1 2327
mp 1669 8467 8468
intro 8469
mp 8465 8466 8470
imp 7483 89
all 8472
imp 8473 89
spec 8472 5959 2327
* 127 266
s 8476
+ 8477 1
= 8478 1246
imp 8479 89
all 8480
imp 8481 89
+ 1251 8476
= 17 8483
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
imp 8482 8488
imp 8489 89
imp 8490 89
imp 7448 8491
imp 8492 89
imp 8493 89
imp 1005 8494
imp 8495 89
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
all 8500
imp 8501 89
imp 1767 8502
s 5309
+ 8504 1
= 8505 894
imp 8506 89
all 8507
imp 8508 89
+ 899 5309
= 17 8510
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
imp 8509 8515
imp 8516 89
imp 8517 89
imp 6225 8518
imp 8519 89
imp 8520 89
imp 1005 8521
imp 8522 89
imp 8523 89
all 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 1868 8529
all 8530
spec 1703 17 2327
spec 8531 5 8532
spec 8503 1 8533
mp 1541 8534 2327
mp 1700 8475 8535
intro 8536
mp 8474 2327 8537
intro 8538
gen 8539
mp 1706 2327 8540
intro 8541
dne 8542
intro 8543
gen 8544
mp 8462 8471 8545
gen 8546
mp 1709 8457 8547
intro 8548
s 5913
+ 8550 1
= 8551 1246
imp 8552 89
all 8553
imp 8554 89
+ 1251 5913
= 17 8556
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
imp 8555 8561
imp 8562 89
imp 8563 89
imp 7448 8564
imp 8565 89
imp 8566 89
imp 1005 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
s 4033
+ 8576 1
= 8577 7572
imp 8578 89
all 8579
imp 8580 89
+ 7577 4033
= 17 8582
imp 8583 89
all 8584
imp 8585 89
imp 8586 89
imp 8581 8587
imp 8588 89
imp 8589 89
imp 7569 8590
imp 8591 89
imp 8592 89
imp 1005 8593
imp 8594 89
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
all 8599
imp 8600 89
= 7 481
imp 8602 89
all 8603
imp 8604 89
* 1 481
+ 8606 5
= 266 8607
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
imp 8605 8612
imp 8613 89
imp 8614 265
imp 7566 8615
all 8616
all 8617
imp 8618 89
imp 8589 8619
imp 8620 89
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
all 8625
imp 623 265
imp 7673 8627
all 8628
all 8629
imp 8630 89
imp 7692 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
= 818 787
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
imp 784 8644
imp 8645 89
imp 8646 265
imp 778 8647
all 8648
all 8649
imp 8650 89
imp 774 8651
imp 8652 89
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
all 8657
imp 8658 89
all 8659
all 8660
spec 810 5 2327
spec 8661 1 8662
spec 808 398 8663
spec 8639 1906 8664
s 4042
+ 8666 1
= 8667 7679
imp 8668 89
all 8669
imp 8670 89
+ 7684 4042
= 17 8672
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
imp 8671 8677
imp 8678 89
imp 8679 89
imp 7676 8680
imp 8681 89
imp 8682 89
imp 1005 8683
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
all 8689
imp 8690 89
= 184 2648
imp 8692 89
all 8693
imp 8694 89
imp 8695 2113
all 8696
all 8697
* 614 818
s 8699
+ 8700 1
s 2201
* 8702 5
s 8703
= 8701 8704
imp 8705 89
all 8706
imp 8707 89
* 1 8704
+ 8709 8699
= 17 8710
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
imp 8708 8715
imp 8716 89
imp 8717 89
imp 8698 8718
imp 8719 89
imp 8720 89
imp 1005 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
= 127 998
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
imp 997 8734
imp 8735 89
= 464 1944
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
imp 1943 8741
imp 8742 89
imp 7886 8743
imp 7673 8744
all 8745
all 8746
= 127 8672
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
imp 8671 8752
imp 8753 89
imp 8754 89
imp 8747 8755
imp 8756 89
imp 8757 89
imp 8736 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
spec 8727 5 2327
spec 8761 1 2327
= 993 8355
imp 8766 89
all 8767
imp 8768 89
+ 8360 51
= 142 8770
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
imp 8769 8775
imp 8776 89
= 231 884
imp 8778 89
all 8779
imp 8780 89
= 231 1236
imp 8782 89
all 8783
imp 8784 89
* 51 142
s 8786
= 7 8787
imp 8788 89
all 8789
imp 8790 89
* 1 8787
+ 8792 5
= 464 8793
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
imp 8791 8798
imp 8799 89
imp 8800 8350
imp 8785 8801
spec 8617 0 2327
spec 8802 51 8803
spec 335 464 2327
mp 8781 8804 8805
mp 8777 8806 2327
mp 1005 2327 8807
= 5 614
imp 8809 89
* 281 464
s 8811
= 1841 8812
imp 8813 89
all 8814
imp 8815 89
* 1 8812
+ 8817 1839
= 266 8818
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
imp 8816 8823
imp 8824 89
+ 281 1
= 8826 2201
imp 8827 89
all 8828
imp 8829 89
= 926 2579
imp 8831 89
all 8832
imp 8833 89
* 925 266
s 8835
= 7 8836
imp 8837 89
all 8838
imp 8839 89
* 1 8836
+ 8841 5
= 614 8842
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
imp 8840 8847
imp 8848 89
* 925 142
s 8850
= 7 8851
imp 8852 89
all 8853
imp 8854 89
* 1 8851
+ 8856 5
= 464 8857
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
imp 8855 8862
imp 8863 89
imp 8849 8864
imp 8834 8865
imp 794 8614
imp 8695 8867
all 8868
spec 8869 6 2327
spec 8866 4050 8870
= 926 6
imp 8872 89
all 8873
imp 8874 89
imp 2828 8875
spec 190 6 2327
spec 8876 614 8877
mp 1354 8878 2327
mp 8830 8871 8879
= 760 818
imp 8881 89
all 8882
imp 8883 89
* 398 266
s 8885
= 7 8886
imp 8887 89
all 8888
imp 8889 89
* 1 8886
+ 8891 5
= 614 8892
imp 8893 89
all 8894
imp 8895 89
imp 8896 89
imp 8890 8897
imp 8898 89
= 1939 8836
imp 8900 89
all 8901
imp 8902 89
+ 8841 1937
= 614 8904
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
imp 8903 8909
imp 8910 89
imp 8899 8911
imp 8884 8912
* 281 614
s 8914
= 2100 8915
imp 8916 89
all 8917
imp 8918 89
* 1 8915
+ 8920 2098
= 785 8921
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
imp 8919 8926
imp 8927 89
imp 794 8928
imp 2197 8929
all 8930
spec 8931 5 2327
spec 8913 1 8932
mp 1354 8933 2327
all 8869
= 184 2986
imp 8936 89
all 8937
imp 8938 89
imp 8939 828
all 8940
all 8941
= 760 2579
imp 8943 89
all 8944
imp 8945 89
imp 719 8899
imp 8946 8947
imp 8942 8948
= 184 3643
imp 8950 89
all 8951
imp 8952 89
* 183 818
s 8954
= 7 8955
imp 8956 89
all 8957
imp 8958 89
* 1 8955
+ 8960 5
= 1290 8961
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
imp 8959 8966
imp 8967 89
imp 8968 794
imp 8953 8969
all 8970
all 8971
imp 8614 794
imp 8695 8973
imp 8972 8974
all 8975
* 183 1290
s 8977
= 7 8978
imp 8979 89
all 8980
imp 8981 89
* 1 8978
+ 8983 5
= 2097 8984
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
imp 8982 8989
imp 8990 89
imp 8991 827
imp 607 8992
all 8993
all 8994
imp 623 827
imp 835 8996
imp 8995 8997
all 8998
all 8999
* 183 2097
s 9001
= 7 9002
imp 9003 89
all 9004
imp 9005 89
* 1 9002
+ 9007 5
= 2562 9008
imp 9009 89
all 9010
imp 9011 89
imp 9012 89
imp 9006 9013
imp 9014 89
= 1290 616
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
imp 613 9020
imp 9021 89
imp 9015 9022
imp 607 9023
all 9024
all 9025
= 785 738
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
imp 736 9031
imp 9032 89
imp 9033 8968
imp 835 9034
imp 9026 9035
all 9036
all 9037
all 9038
* 183 2562
s 9040
= 7 9041
imp 9042 89
all 9043
imp 9044 89
* 1 9041
+ 9046 5
= 2631 9047
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
imp 9045 9052
imp 9053 89
imp 9054 623
imp 607 9055
all 9056
all 9057
imp 842 8991
imp 835 9059
imp 9058 9060
all 9061
all 9062
all 9063
all 9064
= 3447 820
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
imp 817 9070
imp 9071 89
imp 9072 623
imp 607 9073
all 9074
all 9075
= 2562 616
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
imp 613 9081
imp 9082 89
imp 842 9083
imp 835 9084
imp 9076 9085
all 9086
all 9087
all 9088
all 9089
all 9090
spec 851 464 2327
spec 9091 142 9092
spec 9065 127 9093
spec 9039 17 9094
spec 9000 1236 9095
spec 8976 5 9096
spec 8949 1 9097
mp 8935 9098 2327
mp 7566 9099 2327
mp 265 9100 2327
mp 8614 8934 9101
mp 8825 8880 9102
intro 9103
= 25 785
imp 9105 89
all 9106
imp 9107 89
imp 4359 89
imp 9109 2828
imp 136 9110
spec 225 5 2327
spec 9111 614 9112
= 760 6
imp 9114 89
all 9115
imp 9116 89
imp 9117 136
spec 367 5 2327
spec 9118 614 9119
mp 7566 9120 2327
mp 9108 9113 9121
mp 8810 9122 2327
mp 1354 9104 9123
mp 1853 2327 9124
intro 9125
* 17 1290
s 9127
+ 9128 1
* 279 142
s 9130
= 9129 9131
imp 9132 89
all 9133
imp 9134 89
* 1 9131
+ 9136 9127
= 464 9137
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
imp 9135 9142
imp 9143 89
subst 2695 5 614 2327 2704
s 2579
* 9146 142
s 9147
= 1939 9148
imp 9149 89
all 9150
imp 9151 89
* 1 9148
+ 9153 1937
= 464 9154
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
imp 9152 9159
imp 9160 89
* 2201 127
s 9162
= 7 9163
imp 9164 89
all 9165
imp 9166 89
* 1 9163
+ 9168 5
= 142 9169
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
imp 9167 9174
imp 9175 89
= 4641 9163
imp 9177 89
all 9178
imp 9179 89
+ 9168 614
= 142 9181
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
imp 9180 9186
imp 9187 89
* 2579 142
s 9189
= 4685 9190
imp 9191 89
all 9192
imp 9193 89
* 1 9190
+ 9195 785
= 464 9196
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
imp 9194 9201
imp 9202 89
= 7 9190
imp 9204 89
all 9205
imp 9206 89
+ 9195 5
= 464 9208
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
imp 9207 9213
imp 9214 89
imp 9215 4035
imp 9203 9216
* 2648 464
s 9218
= 184 9219
imp 9220 89
all 9221
imp 9222 89
* 1 9219
+ 9224 17
= 266 9225
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
imp 9223 9230
imp 9231 89
= 7 9219
imp 9233 89
all 9234
imp 9235 89
+ 9224 5
= 266 9237
imp 9238 89
all 9239
imp 9240 89
imp 9241 89
imp 9236 9242
imp 9243 89
imp 9244 119
imp 9232 9245
all 9246
= 184 8886
imp 9248 89
all 9249
imp 9250 89
+ 8891 17
= 614 9252
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
imp 9251 9257
imp 9258 89
imp 8899 119
imp 9259 9260
all 9261
all 9262
= 785 558
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
imp 556 9268
imp 9269 89
= 785 712
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
imp 711 9275
imp 9276 89
imp 9277 119
imp 9270 9278
all 9279
all 9280
all 9281
spec 725 127 2327
spec 9282 17 9283
spec 9263 614 9284
spec 9247 266 9285
spec 9217 1 9286
* 2201 464
s 9288
= 4641 9289
imp 9290 89
all 9291
imp 9292 89
* 1 9289
+ 9294 614
= 266 9295
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
imp 9293 9300
imp 9301 89
= 4685 2201
imp 9303 89
all 9304
imp 9305 89
= 4799 2579
imp 9307 89
all 9308
imp 9309 89
* 2579 266
s 9311
= 7 9312
imp 9313 89
all 9314
imp 9315 89
* 1 9312
+ 9317 5
= 614 9318
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
imp 9316 9323
imp 9324 89
imp 9325 9215
imp 9310 9326
spec 8869 614 2327
spec 9327 266 9328
spec 107 1236 2327
mp 9306 9329 9330
mp 9302 9331 2327
mp 9188 9287 9332
= 184 521
imp 9334 89
all 9335
imp 9336 89
* 1 521
+ 9338 17
= 464 9339
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
imp 9337 9344
imp 9345 89
subst 9346 5 614 2327 2327
mp 9176 9333 9347
subst 9161 266 1 9348 2327
subst 9144 614 5 9145 9349
mp 1853 2327 9350
intro 9351
mp 8810 9126 9352
intro 9353
dne 9354
intro 9355
intro 9356
gen 9357
gen 9358
mp 7569 2327 9359
mp 8589 9360 2327
intro 9361
mp 8592 8808 9362
intro 9363
mp 8595 8765 9364
intro 9365
mp 8763 8764 9366
intro 9367
intro 9368
mp 8618 2327 2327
intro 9370
intro 9371
mp 8620 2327 9372
intro 9373
dne 9374
mp 8618 9369 9375
intro 9376
mp 8589 2327 2327
intro 9378
intro 9379
mp 8620 2327 9380
intro 9381
dne 9382
mp 8589 9377 9383
intro 9384
mp 8621 9385 2327
mp 8729 2327 9386
intro 9387
gen 9388
mp 8623 2327 9389
intro 9390
dne 9391
mp 8691 2327 9392
intro 9393
gen 9394
mp 8626 8665 9395
intro 9396
dne 9397
intro 9398
mp 774 2327 2327
intro 9400
intro 9401
mp 1531 2327 9402
intro 9403
dne 9404
mp 774 9399 9405
intro 9406
mp 1530 2327 2327
intro 9408
intro 9409
mp 1531 2327 9410
intro 9411
dne 9412
mp 1530 9407 9413
intro 9414
mp 1532 2327 2327
intro 9416
intro 9417
mp 1534 2327 9418
intro 9419
dne 9420
mp 1532 9415 9421
intro 9422
mp 1534 2327 8300
intro 9424
dne 9425
mp 1005 9423 9426
intro 9427
mp 1535 9428 2327
mp 8601 2327 9429
intro 9430
gen 9431
mp 1537 2327 9432
intro 9433
dne 9434
mp 8575 2327 9435
intro 9436
gen 9437
mp 1540 2327 9438
intro 9439
dne 9440
intro 9441
gen 9442
gen 9443
gen 9444
mp 1704 8549 9445
intro 9446
= 51 998
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
imp 997 9452
imp 9453 89
= 51 258
imp 9455 89
all 9456
imp 9457 89
imp 9458 89
imp 256 9459
imp 9460 89
s 6590
+ 9462 1
= 9463 283
imp 9464 89
all 9465
imp 9466 89
+ 288 6590
= 51 9468
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
imp 9467 9473
imp 9474 89
imp 9461 9475
imp 250 9476
all 9477
all 9478
imp 9454 89
imp 9479 9480
imp 9481 89
imp 9482 89
imp 9454 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
spec 1667 51 2327
* 51 51
s 9490
= 993 9491
imp 9492 89
all 9493
imp 9494 89
* 1 9491
+ 9496 51
= 51 9497
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
imp 9495 9502
imp 9503 89
* 183 51
s 9505
= 7 9506
imp 9507 89
all 9508
imp 9509 89
* 1 9506
+ 9511 5
= 51 9512
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
imp 9510 9517
imp 9518 89
s 3116
+ 9520 1
* 281 51
s 9522
= 9521 9523
imp 9524 89
all 9525
imp 9526 89
* 1 9523
+ 9528 3116
= 51 9529
imp 9530 89
all 9531
imp 9532 89
imp 9533 89
imp 9527 9534
imp 9535 89
imp 9519 9536
imp 250 9537
all 9538
all 9539
imp 9504 89
imp 9540 9541
imp 9542 89
imp 9543 89
imp 9504 9544
imp 9545 89
spec 9486 51 2327
+ 992 0
= 9548 9491
spec 9493 0 2327
= 9548 1
+ 51 51
= 1 9491
= 9491 1
= 1 9552
= 9552 1
+ 51 0
s 9557
= 9558 208
add0 51
law 9560
refl 9558
law 9562
subst 9559 9557 51 9561 9563
addS 51 0
law 9565
subst 9556 9558 992 9564 9566
refl 9552
law 9568
subst 9555 9552 992 9567 9569
= 9491 208
spec 56 51 2327
refl 9491
law 9573
subst 9571 9490 51 9572 9574
subst 9554 992 9552 9570 9575
subst 9553 9491 9552 9576 9574
+ 9552 0
add0 9552
law 9579
= 9548 3124
refl 9548
law 9582
subst 9581 992 9552 9570 9583
subst 9551 9578 9552 9580 9584
subst 9551 9552 9491 9577 9585
mp 9549 9550 9586
intro 9587
mp 9495 2327 9588
* 0 9491
+ 9590 51
= 51 9591
spec 9499 0 2327
= 1 9591
= 9591 1
+ 0 51
spec 3 51 2327
+ 1 51
= 9591 9598
= 9590 1
* 0 9552
spec 49 9552 2327
= 9590 48
refl 9590
law 9604
subst 9603 9491 9552 9576 9605
subst 9600 9601 0 9602 9606
refl 9591
law 9608
subst 9599 9590 0 9607 9609
subst 9595 9596 51 9597 9610
subst 9594 9591 51 9611 9609
mp 9592 9593 9612
intro 9613
mp 9501 9589 9614
intro 9615
mp 9504 2327 9616
= 184 17
imp 9618 89
all 9619
imp 9620 89
spec 196 5 2327
= 2 17
imp 9623 89
all 9624
imp 9625 89
= 760 0
imp 9627 89
all 9628
imp 9629 89
imp 112 2828
imp 9630 9631
spec 8068 0 8069
spec 9632 5 9633
mp 250 9634 2327
spec 112 5 2327
mp 9626 9635 9636
mp 9621 9622 9637
intro 9638
dne 9639
intro 9640
intro 9641
gen 9642
gen 9643
mp 9540 2327 9644
mp 9504 9645 9616
intro 9646
mp 9543 9617 9647
intro 9648
mp 9546 9547 9649
intro 9650
mp 9488 9489 9651
intro 9652
gen 9653
mp 1670 9447 9654
intro 9655
spec 437 1 2327
mp 344 9657 2327
= 2275 142
imp 9659 89
imp 2274 9660
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
all 9666
imp 9667 89
= 1625 464
imp 9669 89
imp 519 9670
imp 9671 89
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
subst 2695 5 208 2327 2704
= 7 183
imp 9680 89
all 9681
imp 9682 89
* 183 1
+ 9684 5
= 9685 142
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
imp 9683 9690
imp 9691 89
imp 9692 89
all 9693
spec 415 1 2327
spec 414 17 9695
= 7 656
imp 9697 89
all 9698
imp 9699 89
+ 2738 1
= 9701 464
imp 9702 89
imp 9700 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
= 7 658
imp 9712 89
all 9713
imp 9714 89
+ 663 1
= 9716 266
imp 9717 89
imp 9715 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
all 9724
imp 9725 89
spec 9724 1 2327
imp 681 9687
imp 9728 89
spec 9706 5 2327
mp 681 2327 2327
mp 9686 9731 2327
intro 9732
mp 9729 9730 9733
intro 9734
mp 9708 9727 9735
intro 9736
mp 9726 2327 9737
intro 9738
gen 9739
mp 9688 2327 9740
intro 9741
dne 9742
intro 9743
mp 9689 2327 2327
intro 9745
intro 9746
mp 9691 2327 9747
intro 9748
dne 9749
mp 9689 9744 9750
intro 9751
mp 9683 2327 2327
intro 9753
intro 9754
mp 9691 2327 9755
intro 9756
dne 9757
mp 9683 9752 9758
intro 9759
mp 9692 9760 2327
mp 9711 2327 9761
intro 9762
gen 9763
mp 9694 9696 9764
intro 9765
dne 9766
subst 9678 208 5 9679 9767
mp 9668 2327 9768
intro 9769
gen 9770
mp 211 9658 9771
intro 9772
dne 9773
intro 9774
gen 9775
gen 9776
mp 1638 9656 9777
intro 9778
imp 2344 123
all 9780
imp 9781 89
imp 1091 9782
imp 9783 89
imp 9784 4359
imp 2349 9785
imp 2399 123
all 9787
imp 9788 89
imp 2344 9789
imp 9790 89
imp 9791 119
imp 2404 9792
all 9793
spec 1607 17 2327
spec 9794 5 9795
spec 9786 1 9796
mp 1603 9797 2482
mp 1616 2327 2327
intro 9799
intro 9800
mp 1618 2327 9801
intro 9802
dne 9803
mp 589 9804 2481
mp 1096 9798 9805
mp 119 2327 9806
intro 9807
mp 1615 2327 2327
intro 9809
intro 9810
mp 1618 2327 9811
intro 9812
dne 9813
mp 1609 9814 2327
subst 1274 1 0 9815 2768
subst 4359 0 1 9816 2702
mp 119 2327 9817
intro 9818
mp 2447 9808 9819
intro 9820
dne 9821
intro 9822
intro 9823
gen 9824
gen 9825
gen 9826
mp 1624 9779 9827
intro 9828
imp 379 4359
imp 136 9830
spec 229 5 2327
spec 9831 1 9832
mp 1600 2327 2327
intro 9834
intro 9835
mp 1602 2327 9836
intro 9837
dne 9838
spec 1599 1 9839
mp 1073 2327 2327
intro 9841
intro 9842
mp 1095 2327 9843
intro 9844
dne 9845
mp 1073 9840 9846
mp 123 9833 9847
mp 1093 2327 2327
intro 9849
intro 9850
mp 1095 2327 9851
intro 9852
dne 9853
spec 1092 5 9854
mp 1598 9855 2801
mp 219 9848 9856
intro 9857
intro 9858
gen 9859
gen 9860
gen 9861
mp 1608 9829 9862
intro 9863
spec 990 1 2327
imp 1619 89
all 9866
imp 9867 89
imp 9784 89
all 9869
imp 9870 89
imp 1073 9871
spec 1128 5 2327
spec 9872 1 9873
imp 2310 344
imp 589 9875
spec 1496 5 2327
spec 9876 1 9877
mp 340 9878 2327
mp 987 9879 2327
mp 344 2327 9880
= 1956 1359
imp 9882 89
all 9883
imp 9884 89
+ 1364 464
= 17 9886
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
imp 9885 9891
imp 9892 89
imp 9893 89
imp 1500 9894
imp 9895 89
imp 9896 89
imp 246 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
imp 270 1187
all 9906
= 2513 1958
imp 9908 89
all 9909
imp 9910 89
+ 1963 266
= 17 9912
imp 9913 89
all 9914
imp 9915 89
imp 9916 89
imp 9911 9917
imp 9918 89
imp 9919 89
imp 2411 9920
imp 9921 89
imp 9922 89
imp 246 9923
imp 9924 89
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
all 9929
imp 9930 89
imp 2551 1066
imp 9931 9932
imp 9907 9933
imp 964 2555
all 9935
imp 2512 4377
imp 9937 89
imp 9938 89
imp 246 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 2620 1084
imp 9947 9948
imp 9936 9949
all 9950
imp 856 1187
all 9952
imp 1541 2235
imp 2606 9954
imp 9953 9955
all 9956
all 9957
spec 1547 127 2327
spec 9958 5 9959
spec 9951 17 9960
spec 9934 1 9961
mp 1108 9962 2327
mp 9905 9963 2327
mp 1055 9964 2327
intro 9965
intro 9966
gen 9967
gen 9968
mp 1123 9881 9969
intro 9970
mp 1126 9874 9971
imp 2333 206
imp 459 9784
imp 9974 89
imp 9973 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
spec 9978 1 2327
mp 1609 2327 2327
intro 9982
dne 9983
intro 9984
mp 1615 2327 9985
intro 2327
mp 1616 9986 9987
intro 9988
mp 1619 9981 9989
intro 9990
mp 9980 2327 9991
intro 9992
gen 9993
mp 1098 9972 9994
intro 9995
dne 9996
intro 9997
= 0 5
imp 9999 89
spec 2471 5 2472
mp 9626 10001 9636
subst 206 0 5 2327 2477
mp 1549 2327 10003
intro 10004
mp 10000 10002 10005
mp 340 9998 10006
mp 9868 2327 10007
intro 10008
gen 10009
mp 989 9865 10010
intro 10011
dne 10012
mp 1562 2327 10013
intro 10014
= 0 0
imp 206 10016
= 231 0
imp 10018 89
all 10019
imp 10020 89
+ 51 2172
= 2181 10022
imp 10023 89
all 10024
imp 10025 89
imp 10026 89
all 10027
imp 10028 89
imp 1723 10029
imp 882 10030
all 10031
all 10032
imp 10033 89
imp 10021 10034
imp 10035 89
imp 1126 112
all 10037
imp 10038 89
imp 10036 10039
imp 10040 89
imp 344 10041
imp 10042 89
imp 10017 10043
imp 10044 89
spec 1560 0 2327
intro 2477
mp 10017 2327 10047
spec 196 0 2327
= 8 0
imp 10050 89
all 10051
imp 10052 89
imp 123 344
imp 340 10054
all 10055
spec 140 51 2327
spec 10056 1 10057
spec 10055 0 10058
mp 344 10059 2327
spec 125 1 2327
spec 124 0 10061
mp 206 10062 2327
mp 10053 10060 10063
mp 10021 10049 10064
intro 10065
dne 10066
intro 10067
mp 10042 10048 10068
intro 10069
mp 10045 10046 10070
intro 10071
mp 1562 2327 10072
intro 10073
mp 207 10015 10074
intro 10075
dne 10076
intro 10077
gen 10078
mp 1564 9864 10079
intro 10080
imp 8325 89
= 993 17
imp 10083 89
all 10084
imp 10085 89
= 184 992
imp 10087 89
all 10088
imp 10089 89
imp 10090 973
all 10091
all 10092
s 992
* 10094 5
s 10095
= 993 10096
imp 10097 89
all 10098
imp 10099 89
* 1 10096
+ 10101 51
= 17 10102
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
imp 10100 10107
imp 10108 89
imp 10109 89
imp 10093 10110
imp 10111 89
imp 10112 89
imp 246 10113
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
imp 10118 89
all 10119
imp 10120 89
= 993 127
imp 10122 89
all 10123
imp 10124 89
imp 10090 865
all 10126
all 10127
imp 10128 10110
imp 10129 89
imp 10130 89
imp 246 10131
imp 10132 89
imp 10133 89
all 10134
imp 10135 89
imp 10136 89
all 10137
imp 10138 89
imp 10139 9875
imp 10125 10140
= 993 142
imp 10142 89
all 10143
imp 10144 89
imp 10090 1172
all 10146
all 10147
= 657 10096
imp 10149 89
all 10150
imp 10151 89
+ 10101 142
= 17 10153
imp 10154 89
all 10155
imp 10156 89
imp 10157 89
imp 10152 10158
imp 10159 89
imp 10160 89
imp 10148 10161
imp 10162 89
imp 10163 89
imp 246 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 2364 123
imp 10172 10173
imp 10145 10174
all 10175
imp 10090 1303
all 10177
all 10178
imp 10179 10161
imp 10180 89
imp 10181 89
imp 246 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
imp 10190 1399
imp 10125 10191
all 10192
all 10193
imp 1354 2509
all 10195
all 10196
imp 10197 1373
imp 10198 89
imp 10199 89
imp 246 10200
imp 10201 89
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
all 10206
imp 10207 89
imp 1009 2509
all 10209
all 10210
imp 10211 1044
imp 10212 89
imp 10213 89
imp 246 10214
imp 10215 89
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 10222 123
imp 10208 10223
imp 147 10224
all 10225
all 10226
all 10227
spec 1405 5 2327
spec 10228 992 10229
spec 10194 5 10230
spec 10176 51 10231
spec 10141 1 10232
mp 10086 10233 2327
imp 274 1429
all 10235
imp 1452 973
all 10237
all 10238
= 231 1466
imp 10240 89
all 10241
imp 10242 89
+ 1471 0
= 17 10244
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
imp 10243 10249
imp 10250 89
imp 10251 89
imp 10239 10252
imp 10253 89
imp 10254 89
imp 246 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
imp 1452 865
all 10264
all 10265
imp 10266 1480
imp 10267 89
imp 10268 89
imp 246 10269
imp 10270 89
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
imp 593 1429
all 10278
= 926 10096
imp 10280 89
all 10281
imp 10282 89
+ 10101 398
= 17 10284
imp 10285 89
all 10286
imp 10287 89
imp 10288 89
imp 10283 10289
imp 10290 89
imp 10291 89
imp 10128 10292
imp 10293 89
imp 10294 89
imp 246 10295
imp 10296 89
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
all 10301
imp 10302 89
imp 10279 10303
imp 10277 10304
imp 778 1172
all 10306
all 10307
imp 10308 869
imp 10309 89
imp 10310 89
imp 246 10311
imp 10312 89
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
all 10317
imp 10318 89
imp 888 1172
all 10320
all 10321
imp 10322 939
imp 10323 89
imp 10324 89
imp 246 10325
imp 10326 89
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
all 10331
imp 10332 89
imp 1108 10333
imp 10319 10334
all 10335
spec 954 5 2327
spec 10336 51 10337
spec 10305 0 10338
imp 102 275
imp 274 10340
all 10341
imp 10342 89
imp 1132 319
imp 10344 89
imp 10345 89
imp 246 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
imp 250 865
all 10355
all 10356
imp 10357 1145
imp 10358 89
imp 10359 89
imp 246 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
imp 593 10340
all 10369
imp 10370 89
imp 10371 10277
imp 10368 10372
imp 1108 89
imp 10322 908
imp 10375 89
imp 10376 89
imp 246 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 10374 10385
imp 10319 10386
all 10387
spec 923 5 2327
spec 10388 0 10389
spec 10373 0 10390
spec 330 5 2327
mp 10354 10391 10392
= 51 5
= 993 5
imp 10395 89
all 10396
imp 10397 89
= 51 1
imp 10399 89
imp 10398 10400
spec 204 51 2327
spec 10401 5 10402
mp 10086 10403 2327
subst 2695 5 51 2327 2704
mp 10394 10404 10405
intro 10406
= 70 0
imp 10408 89
all 10409
imp 10410 89
imp 6373 89
all 10412
imp 10413 89
spec 10341 5 2327
spec 92 5 2327
mp 10414 10415 10416
spec 102 5 2327
mp 10411 10417 10418
mp 8325 10407 10419
intro 10420
mp 10343 10393 10421
mp 10263 10339 10422
imp 10236 1433
imp 1433 10236
imp 10425 89
imp 10424 10426
spec 1438 5 2327
mp 10425 2327 2327
intro 10429
intro 10430
mp 10427 10428 10431
intro 10432
dne 10433
mp 1433 10434 9987
mp 10236 10423 10435
mp 10121 10234 10436
mp 987 10437 2327
intro 10438
imp 10394 89
imp 10400 10398
imp 344 10441
spec 225 51 2327
spec 10442 5 10443
mp 340 10444 2327
refl 51
law 10446
subst 275 51 5 2327 10447
mp 8325 2327 10448
intro 10449
mp 10440 10445 10450
mp 10086 10439 10451
mp 344 2327 10452
intro 10453
imp 10399 344
spec 125 51 2327
spec 10455 1 10456
spec 1492 1 2327
subst 2764 5 51 2327 2327
mp 1491 10458 10459
subst 1274 1 51 10460 2768
mp 10399 10457 10461
mp 344 2327 10462
intro 10463
mp 10082 10454 10464
intro 10465
dne 10466
intro 10467
intro 10468
gen 10469
gen 10470
mp 1497 10081 10471
intro 10472
= 993 1466
imp 10474 89
all 10475
imp 10476 89
+ 1471 51
= 17 10478
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
imp 10477 10483
imp 10484 89
imp 10485 89
imp 1464 10486
imp 10487 89
imp 10488 89
imp 246 10489
imp 10490 89
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
= 657 1466
imp 10498 89
all 10499
imp 10500 89
+ 1471 142
= 17 10502
imp 10503 89
all 10504
imp 10505 89
imp 10506 89
imp 10501 10507
imp 10508 89
imp 10509 89
imp 1464 10510
imp 10511 89
imp 10512 89
imp 246 10513
imp 10514 89
imp 10515 89
all 10516
imp 10517 89
imp 10518 89
all 10519
imp 10520 89
imp 1491 119
imp 10521 10522
all 10523
imp 1009 1461
all 10525
all 10526
imp 10527 1218
imp 10528 89
imp 10529 89
imp 246 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
imp 10527 1044
imp 10539 89
imp 10540 89
imp 246 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
imp 10546 89
all 10547
imp 10548 89
imp 10549 119
imp 10538 10550
all 10551
all 10552
spec 1234 51 2327
spec 10553 51 10554
spec 10524 1 10555
spec 10523 51 10556
mp 1491 10557 2327
imp 1428 10340
all 10559
imp 250 1461
all 10561
all 10562
imp 10563 319
imp 10564 89
imp 10565 89
imp 246 10566
imp 10567 89
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
imp 10563 1145
imp 10575 89
imp 10576 89
imp 246 10577
imp 10578 89
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
all 10583
imp 10584 89
= 926 1466
imp 10586 89
all 10587
imp 10588 89
+ 1471 398
= 17 10590
imp 10591 89
all 10592
imp 10593 89
imp 10594 89
imp 10589 10595
imp 10596 89
imp 10597 89
imp 1464 10598
imp 10599 89
imp 10600 89
imp 246 10601
imp 10602 89
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
all 10607
imp 10608 89
imp 10560 10609
imp 10585 10610
imp 778 1461
all 10612
all 10613
imp 10614 869
imp 10615 89
imp 10616 89
imp 246 10617
imp 10618 89
imp 10619 89
all 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
imp 888 1461
all 10626
all 10627
imp 10628 939
imp 10629 89
imp 10630 89
imp 246 10631
imp 10632 89
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
all 10637
imp 10638 89
imp 1454 10639
imp 10625 10640
all 10641
spec 954 51 2327
spec 10642 0 10643
spec 10611 0 10644
spec 330 51 2327
mp 10574 10645 10646
imp 10560 1433
imp 1433 10560
imp 10649 89
imp 10648 10650
spec 1447 0 2327
mp 10649 2327 2327
intro 10653
intro 10654
mp 10651 10652 10655
intro 10656
dne 10657
mp 1433 10658 9987
mp 10560 10647 10659
mp 10497 10558 10660
intro 10661
gen 10662
mp 1493 10473 10663
intro 10664
intro 9987
mp 1443 2327 10666
spec 1429 1 2327
mp 1428 10668 2327
intro 10669
intro 10670
gen 10671
intro 10672
mp 1444 10667 10673
intro 10674
gen 10675
mp 1448 10665 10676
intro 10677
mp 1434 2327 10666
mp 1435 10679 10673
intro 10680
gen 10681
mp 1439 10678 10682
intro 10683
spec 1423 1 2327
spec 1422 51 10685
mp 1428 10686 2327
spec 97 1 2327
mp 97 10687 10688
intro 10689
gen 10690
mp 1430 10684 10691
intro 10692
imp 1549 89
imp 207 136
imp 2368 10695
spec 1413 5 2327
spec 10696 1 10697
mp 1410 10698 2327
mp 207 10699 2327
mp 123 9833 10700
spec 1413 1 2327
spec 1412 5 10702
mp 383 10703 2327
mp 10694 10704 2327
mp 219 10701 10705
mp 119 2327 10706
intro 10707
subst 2695 5 0 2327 2704
subst 119 0 5 10709 2327
intro 10710
= 48 17
imp 10712 89
all 10713
imp 10714 89
spec 1419 5 2327
subst 274 1 0 2327 2327
mp 10715 10716 10717
mp 1549 10711 10718
subst 1274 1 5 10719 2768
mp 119 2327 10720
intro 10721
mp 207 10708 10722
intro 10723
dne 10724
mp 119 2327 10725
intro 10726
subst 4359 0 1 3115 2327
intro 10728
spec 1419 1 2327
subst 383 5 0 2327 2327
mp 1418 10730 10731
mp 206 10729 10732
mp 119 2327 10733
intro 10734
mp 10694 10727 10735
intro 10736
dne 10737
intro 10738
intro 10739
gen 10740
gen 10741
mp 1424 10693 10742
intro 10743
spec 49 1 2327
* 0 5
= 1 10746
refl 48
law 10748
subst 10747 48 5 2327 10749
subst 4359 48 0 10745 10750
mp 1549 2327 10751
intro 10752
gen 10753
mp 1417 2327 10754
intro 10755
dne 10756
intro 10757
gen 10758
mp 1420 10744 10759
intro 10760
all 2277
imp 10762 89
= 128 163
imp 10764 89
all 10765
imp 10766 89
= 143 161
imp 10768 89
all 10769
imp 10770 89
= 162 5
imp 10772 89
all 10773
imp 10774 89
imp 10775 730
imp 10771 10776
= 2814 17
imp 10778 89
all 10779
imp 10780 89
imp 123 2818
imp 10781 10782
all 10783
spec 140 17 2327
spec 10784 70 10785
spec 10777 5 10786
= 143 2170
imp 10788 89
all 10789
imp 10790 89
imp 344 10791
spec 374 17 2327
spec 10792 1 10793
mp 344 10794 2868
mp 10767 10787 10795
= 163 1
imp 10797 10775
spec 125 70 2327
spec 10798 5 10799
mp 1407 10800 2327
mp 10763 10796 10801
intro 10802
mul0 17
law 10804
= 163 353
refl 70
law 10807
subst 10806 1 0 2327 10808
subst 10797 7424 0 10805 10809
= 1 163
subst 10811 70 5 2327 10808
subst 4359 70 0 10810 10812
mp 1549 2327 10813
intro 10814
mp 207 10803 10815
mp 132 2327 10816
intro 10817
gen 10818
mp 1409 2327 10819
intro 10820
dne 10821
intro 10822
intro 10823
gen 10824
gen 10825
mp 1414 10761 10826
intro 10827
= 25 150
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
imp 132 10833
+ 818 464
= 184 10835
imp 10836 89
all 10837
imp 10838 89
imp 10839 2509
all 10840
all 10841
+ 614 127
s 10843
* 10844 5
s 10845
= 657 10846
imp 10847 89
all 10848
imp 10849 89
* 1 10846
+ 10851 142
= 17 10852
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
imp 10850 10857
imp 10858 89
imp 10859 89
imp 10842 10860
imp 10861 89
imp 10862 89
imp 246 10863
imp 10864 89
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
all 10869
imp 10870 89
imp 5711 2575
all 10872
all 10873
= 760 5721
imp 10875 89
all 10876
imp 10877 89
+ 5726 127
= 17 10879
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
imp 10878 10884
imp 10885 89
imp 10886 89
imp 10874 10887
imp 10888 89
imp 10889 89
imp 246 10890
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
all 10896
imp 10897 89
= 8 148
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
imp 730 10903
imp 10904 89
imp 10898 10905
imp 5753 2644
all 10907
all 10908
= 760 5760
imp 10910 89
all 10911
imp 10912 89
+ 5765 127
= 17 10914
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
imp 10913 10919
imp 10920 89
imp 10921 89
imp 10909 10922
imp 10923 89
imp 10924 89
imp 246 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
+ 464 17
= 8 10934
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
imp 2818 10939
imp 10940 89
imp 10933 10941
all 10942
imp 1936 2509
all 10944
all 10945
imp 10946 1972
imp 10947 89
imp 10948 89
imp 246 10949
imp 10950 89
imp 10951 89
all 10952
imp 10953 89
imp 10954 89
all 10955
imp 10956 89
imp 2197 2575
all 10958
all 10959
imp 10960 2217
imp 10961 89
imp 10962 89
imp 246 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
+ 2562 266
= 184 10972
imp 10973 89
all 10974
imp 10975 89
= 59 3447
imp 10977 89
all 10978
imp 10979 89
imp 10980 276
all 10981
imp 10982 296
imp 10982 89
imp 10984 310
imp 10985 89
imp 10983 10986
imp 10987 89
imp 265 10988
imp 10976 10989
all 10990
all 10991
+ 1290 142
s 10993
* 10994 5
s 10995
= 760 10996
imp 10997 89
all 10998
imp 10999 89
* 1 10996
+ 11001 127
= 17 11002
imp 11003 89
all 11004
imp 11005 89
imp 11006 89
imp 11000 11007
imp 11008 89
imp 11009 89
imp 10992 11010
imp 11011 89
imp 11012 89
imp 246 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
imp 11021 1343
all 11022
all 11023
imp 10971 11024
imp 778 2644
all 11026
all 11027
imp 11028 869
imp 11029 89
imp 11030 89
imp 246 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
all 11037
imp 11038 89
= 59 3574
imp 11040 89
all 11041
imp 11042 89
imp 11043 276
all 11044
imp 11045 296
imp 11045 89
imp 11047 310
imp 11048 89
imp 11046 11049
imp 11050 89
imp 265 11051
imp 1289 11052
all 11053
all 11054
imp 11055 1324
imp 11056 89
imp 11057 89
imp 246 11058
imp 11059 89
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
all 11064
imp 11065 89
imp 11066 1343
all 11067
all 11068
imp 11039 11069
all 11070
spec 1349 464 2327
spec 11071 142 11072
spec 11025 17 11073
mp 10957 11074 2327
spec 10943 1 11075
spec 10906 5 11076
imp 607 2575
all 11078
all 11079
imp 11080 5290
imp 11081 89
imp 11082 89
imp 246 11083
imp 11084 89
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
all 11089
imp 11090 89
= 1 571
refl 143
law 11093
subst 11092 143 127 2327 11094
subst 11091 127 143 11095 2327
mp 10871 11077 11096
mp 132 2327 2327
intro 11098
intro 11099
mp 10834 11097 11100
intro 11101
dne 11102
mp 132 2327 11103
intro 11104
gen 11105
mp 146 2327 11106
intro 11107
dne 11108
intro 11109
intro 11110
intro 11111
gen 11112
gen 11113
gen 11114
gen 11115
gen 11116
mp 1406 10828 11117
intro 11118
imp 6241 1303
all 11120
all 11121
= 760 6248
imp 11123 89
all 11124
imp 11125 89
+ 6253 127
= 17 11127
imp 11128 89
all 11129
imp 11130 89
imp 11131 89
imp 11126 11132
imp 11133 89
imp 11134 89
imp 11122 11135
imp 11136 89
imp 11137 89
imp 246 11138
imp 11139 89
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
all 11144
imp 11145 89
+ 127 183
= 8 11147
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
imp 136 11152
imp 11153 89
imp 11146 11154
all 11155
imp 1345 11156
all 11157
imp 6296 1172
all 11159
all 11160
= 760 6306
imp 11162 89
all 11163
imp 11164 89
+ 6311 127
= 17 11166
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
imp 11165 11171
imp 11172 89
imp 11173 89
imp 11161 11174
imp 11175 89
imp 11176 89
imp 246 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
all 11183
imp 11184 89
= 8 5398
imp 11186 89
all 11187
imp 11188 89
imp 11189 89
imp 123 11190
imp 11191 89
imp 11185 11192
all 11193
ind 1345
imp 4359 136
spec 125 5 2327
spec 11196 1 11197
imp 1357 9894
imp 11199 89
imp 11200 89
imp 246 11201
imp 11202 89
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 1357 1580
imp 11210 89
imp 11211 89
imp 246 11212
imp 11213 89
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
all 11218
imp 11219 89
imp 11220 4359
imp 11209 11221
imp 10946 7740
imp 11223 89
imp 11224 89
imp 246 11225
imp 11226 89
imp 11227 89
all 11228
imp 11229 89
imp 11230 89
all 11231
imp 11232 89
imp 10946 2255
imp 11234 89
imp 11235 89
imp 246 11236
imp 11237 89
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
all 11242
imp 11243 89
imp 11244 119
imp 11233 11245
all 11246
imp 1009 2575
all 11248
all 11249
imp 11250 1218
imp 11251 89
imp 11252 89
imp 246 11253
imp 11254 89
imp 11255 89
all 11256
imp 11257 89
imp 11258 89
all 11259
imp 11260 89
imp 11250 1044
imp 11262 89
imp 11263 89
imp 246 11264
imp 11265 89
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
all 11270
imp 11271 89
imp 11272 119
imp 11261 11273
all 11274
all 11275
spec 1234 127 2327
spec 11276 17 11277
spec 11247 5 11278
spec 11222 1 11279
mp 1229 11280 2327
imp 607 1303
all 11282
all 11283
imp 11284 2753
imp 11285 89
imp 11286 89
imp 246 11287
imp 11288 89
imp 11289 89
all 11290
imp 11291 89
imp 11292 89
all 11293
imp 11294 89
subst 11295 5398 17 5403 2327
mp 1186 11281 11296
mp 119 11198 11297
mp 123 2327 11298
+ 5 0
= 1 11300
spec 124 11300 10061
= 1 5398
add0 5
law 11304
refl 11300
law 11306
subst 11303 11300 5 11305 11307
subst 2695 5 1 11297 2704
subst 119 5 11300 11308 11309
mp 11301 11302 11310
mp 11189 11299 11311
intro 11312
intro 11313
gen 11314
mp 11194 11195 11315
imp 6747 2509
all 11317
all 11318
= 760 6754
imp 11320 89
all 11321
imp 11322 89
+ 6759 127
= 17 11324
imp 11325 89
all 11326
imp 11327 89
imp 11328 89
imp 11323 11329
imp 11330 89
imp 11331 89
imp 11319 11332
imp 11333 89
imp 11334 89
imp 246 11335
imp 11336 89
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
all 11344
imp 778 2575
all 11346
all 11347
imp 11348 869
imp 11349 89
imp 11350 89
imp 246 11351
imp 11352 89
imp 11353 89
all 11354
imp 11355 89
imp 11356 89
all 11357
imp 11358 89
imp 11359 89
all 11360
imp 11361 89
spec 959 142 2327
spec 11362 150 11363
= 143 17
imp 11365 89
all 11366
imp 11367 89
+ 142 398
= 25 11369
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
imp 11368 11374
imp 11375 89
+ 142 127
= 8 11377
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
imp 730 11382
imp 11383 89
= 59 1307
imp 11385 89
all 11386
imp 11387 89
imp 11388 275
imp 964 11389
all 11390
imp 11391 89
+ 464 656
= 8 11393
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
imp 2818 11398
imp 11399 89
imp 11391 209
imp 11392 119
imp 11402 89
imp 11401 11403
s 6743
= 184 11405
imp 11406 89
all 11407
imp 11408 89
imp 11409 2509
all 11410
all 11411
s 6752
* 11413 5
s 11414
= 657 11415
imp 11416 89
all 11417
imp 11418 89
* 1 11415
+ 11420 142
= 17 11421
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
imp 11419 11426
imp 11427 89
imp 11428 89
imp 11412 11429
imp 11430 89
imp 11431 89
imp 246 11432
imp 11433 89
imp 11434 89
all 11435
imp 11436 89
imp 11437 89
all 11438
imp 11439 89
imp 6784 2575
all 11441
all 11442
= 657 6790
imp 11444 89
all 11445
imp 11446 89
+ 6795 142
= 17 11448
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
imp 11447 11453
imp 11454 89
imp 11455 89
imp 11443 11456
imp 11457 89
imp 11458 89
imp 246 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
imp 11464 89
all 11465
imp 11466 89
imp 6820 2575
all 11468
all 11469
= 760 6829
imp 11471 89
all 11472
imp 11473 89
+ 6834 127
= 17 11475
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
imp 11474 11480
imp 11481 89
imp 11482 89
imp 11470 11483
imp 11484 89
imp 11485 89
imp 246 11486
imp 11487 89
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
all 11492
imp 11493 89
= 59 6751
imp 11495 89
all 11496
imp 11497 89
imp 11498 275
imp 856 11499
all 11500
imp 11501 1272
imp 11501 89
imp 11503 1274
imp 11504 89
imp 11502 11505
imp 11506 89
imp 11494 11507
imp 11467 11508
+ 2097 818
= 184 11510
imp 11511 89
all 11512
imp 11513 89
imp 11514 2644
all 11515
all 11516
* 11405 5
s 11518
= 657 11519
imp 11520 89
all 11521
imp 11522 89
* 1 11519
+ 11524 142
= 17 11525
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
imp 11523 11530
imp 11531 89
imp 11532 89
imp 11517 11533
imp 11534 89
imp 11535 89
imp 246 11536
imp 11537 89
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
s 11510
= 184 11545
imp 11546 89
all 11547
imp 11548 89
imp 11549 2644
all 11550
all 11551
s 11405
* 11553 5
s 11554
= 760 11555
imp 11556 89
all 11557
imp 11558 89
* 1 11555
+ 11560 127
= 17 11561
imp 11562 89
all 11563
imp 11564 89
imp 11565 89
imp 11559 11566
imp 11567 89
imp 11568 89
imp 11552 11569
imp 11570 89
imp 11571 89
imp 246 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
all 11578
imp 11579 89
= 59 1285
imp 11581 89
all 11582
imp 11583 89
imp 11584 275
imp 1163 11585
all 11586
imp 11587 1272
imp 11587 89
imp 11589 1274
imp 11590 89
imp 11588 11591
imp 11592 89
imp 11580 11593
imp 11544 11594
all 11595
imp 1009 10989
all 11597
all 11598
imp 11599 1218
imp 11600 89
imp 11601 89
imp 246 11602
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
imp 11607 89
all 11608
imp 11609 89
imp 1240 10989
all 11611
all 11612
imp 11613 1260
imp 11614 89
imp 11615 89
imp 246 11616
imp 11617 89
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
all 11622
imp 11623 89
imp 1294 1187
all 11625
imp 11626 1272
imp 11626 89
imp 11628 1274
imp 11629 89
imp 11627 11630
imp 11631 89
imp 11624 11632
imp 11610 11633
all 11634
all 11635
spec 1283 464 2327
spec 11636 148 11637
spec 11596 1 11638
spec 11509 5 11639
mp 11343 11640 2327
= 1 6647
subst 11642 6644 6650 6741 6738
subst 6653 6650 6644 11643 6679
subst 11091 6645 6644 11644 2327
mp 11440 11641 11645
mp 11402 2327 2327
intro 11647
intro 11648
mp 11404 11646 11649
intro 11650
dne 11651
mp 11392 11652 2327
subst 2695 5 1 11653 2704
= 8 11369
imp 11655 89
all 11656
imp 11657 89
mp 730 2327 2327
+ 11377 1
= 11660 11369
imp 11661 89
all 11662
imp 11663 89
+ 464 142
= 25 11665
imp 11666 89
all 11667
imp 11668 89
+ 11665 1
= 11670 5
imp 11671 89
all 11672
imp 11673 89
imp 11674 123
imp 11669 11675
spec 140 1 2327
spec 139 1336 11677
spec 11676 11147 11678
mp 11381 11679 2327
= 128 398
imp 11681 89
all 11682
imp 11683 89
= 143 142
imp 11685 89
all 11686
imp 11687 89
= 2814 464
imp 11689 89
all 11690
imp 11691 89
= 11670 571
imp 11693 89
all 11694
imp 11695 89
imp 730 11696
imp 11692 11697
= 5318 266
imp 11699 89
all 11700
imp 11701 89
+ 266 17
+ 11703 1
+ 266 5
= 11704 11705
imp 11706 89
all 11707
imp 11708 89
imp 123 11709
imp 11702 11710
all 11711
= 5346 127
imp 11713 89
all 11714
imp 11715 89
+ 614 17
+ 11717 1
= 11718 150
imp 11719 89
all 11720
imp 11721 89
imp 123 11722
imp 11716 11723
all 11724
all 11725
spec 159 127 2327
spec 11726 127 11727
spec 11712 17 11728
spec 11698 183 11729
spec 107 127 2327
mp 11688 11730 11731
spec 117 17 2327
mp 11684 11732 11733
mp 11664 11680 11734
mp 11658 11659 11735
intro 11736
subst 11400 1 5 11654 11737
mp 11376 2327 11738
intro 11739
mp 11401 2327 2327
intro 11741
intro 11742
mp 11404 11646 11743
intro 11744
dne 11745
mp 11391 11746 2327
subst 2695 5 208 11747 2704
= 7 11369
imp 11749 89
all 11750
imp 11751 89
= 143 6
imp 11753 89
all 11754
imp 11755 89
= 5318 17
imp 11757 89
all 11758
imp 11759 89
= 5318 5
imp 11761 89
all 11762
imp 11763 89
imp 123 11764
imp 11760 11765
all 11766
spec 140 127 2327
spec 11767 1 11768
spec 10783 208 11769
mp 730 11770 2327
spec 117 1 2327
mp 117 11771 11772
mp 11756 2327 11773
= 7 6
imp 11775 89
all 11776
imp 11777 89
= 184 183
imp 11779 89
all 11780
imp 11781 89
imp 201 201
imp 11782 11783
spec 2831 208 2832
spec 11784 11147 11785
= 208 208
= 6 1
imp 11788 201
spec 125 208 2327
spec 11789 208 11790
refl 208
law 11792
mp 11787 11791 11793
mp 11778 11786 11794
s 11377
+ 11796 1
= 11797 11369
imp 11798 89
all 11799
imp 11800 89
= 7 11796
imp 11802 89
all 11803
imp 11804 89
s 11665
= 184 11806
imp 11807 89
all 11808
imp 11809 89
+ 11806 1
= 11811 5
imp 11812 89
all 11813
imp 11814 89
imp 11815 201
imp 11810 11816
s 1336
spec 2831 11818 2832
spec 11817 11147 11819
spec 190 1 2327
spec 189 1336 11821
mp 11381 11822 2327
mp 11805 11820 11823
= 11818 11147
= 11796 1
imp 11826 11815
spec 125 11818 2327
spec 11827 11147 11828
+ 17 127
+ 51 11830
= 1 11369
= 11369 1
+ 127 5355
+ 142 5357
= 11835 1
+ 51 1336
+ 51 11377
= 11838 231
spec 6072 17 6073
refl 11837
law 11841
subst 11839 1336 11830 11840 11842
+ 142 231
+ 51 143
= 11844 11845
+ 464 8
+ 5 2814
= 11847 11848
all 11849
spec 34 127 2327
spec 11850 51 11851
spec 11846 17 11852
subst 11836 11837 11831 11843 11853
= 11369 143
refl 11147
law 11856
subst 11855 183 5355 5413 11857
subst 11833 11834 11831 11854 11858
subst 11832 11147 11831 11859 11857
+ 11830 51
+ 5649 51
= 11862 1
+ 17 5357
spec 6689 127 6695
+ 17 5395
+ 127 6697
= 11867 128
spec 6072 51 6073
refl 11866
law 11870
subst 11868 5395 5357 11869 11871
+ 5649 1
+ 127 143
= 11873 11874
spec 6712 127 6713
spec 11875 51 11876
subst 11863 11866 11864 11872 11877
subst 11863 11864 11831 11865 11878
s 11830
= 1 11862
+ 11830 0
s 11882
+ 5649 0
s 11884
= 11885 208
add0 11830
law 11887
refl 11883
law 11889
subst 11886 11882 11830 11888 11890
addS 11830 0
law 11892
subst 11863 11883 11880 11891 11893
refl 11861
law 11895
subst 11881 11861 11880 11894 11896
= 11796 208
refl 11818
law 11899
subst 11898 1336 11830 11840 11900
subst 11826 11880 11861 11897 11901
subst 11826 11861 11831 11879 11902
subst 11826 11831 11147 11860 11903
mp 11825 11829 11904
mp 11801 11824 11905
mp 11752 11795 11906
mp 11752 11774 11907
intro 11908
subst 11400 208 5 11748 11909
mp 11376 2327 11910
intro 11911
mp 11392 11740 11912
intro 11913
dne 11914
intro 11915
mp 11381 2327 2327
intro 11917
intro 11918
mp 11383 2327 11919
intro 11920
dne 11921
mp 11381 11916 11922
intro 11923
intro 11659
intro 11925
mp 11383 2327 11926
intro 11927
dne 11928
mp 730 11924 11929
intro 11930
imp 11443 6804
imp 11932 89
imp 11933 89
imp 246 11934
imp 11935 89
imp 11936 89
all 11937
imp 11938 89
imp 11939 89
all 11940
imp 11941 89
= 8 11665
imp 11943 89
all 11944
imp 11945 89
imp 11946 89
imp 2818 11947
imp 11948 89
imp 11942 11949
spec 11950 1 2327
mp 11343 11951 2327
mp 11384 11931 11952
mp 11376 2327 11953
intro 11954
gen 11955
mp 11345 11364 11956
intro 11957
dne 11958
intro 11959
gen 11960
intro 11961
gen 11962
mp 11158 11316 11963
intro 11964
gen 11965
gen 11966
gen 11967
mp 1350 11119 11968
intro 11969
+ 892 1
= 11971 1246
imp 11972 89
all 11973
imp 11974 89
+ 1251 656
= 17 11976
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
imp 11975 11981
imp 11982 89
imp 11983 89
imp 1243 11984
imp 11985 89
imp 11986 89
imp 246 11987
imp 11988 89
imp 11989 89
all 11990
imp 11991 89
imp 11992 89
all 11993
imp 11994 89
imp 7566 1303
all 11996
all 11997
imp 11998 7658
imp 11999 89
imp 12000 89
imp 246 12001
imp 12002 89
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
all 12007
imp 12008 89
imp 11998 7586
imp 12010 89
imp 12011 89
imp 246 12012
imp 12013 89
imp 12014 89
all 12015
imp 12016 89
imp 12017 89
all 12018
imp 12019 89
imp 12020 119
imp 12009 12021
imp 7673 2509
all 12023
all 12024
= 657 7679
imp 12026 89
all 12027
imp 12028 89
+ 7684 142
= 17 12030
imp 12031 89
all 12032
imp 12033 89
imp 12034 89
imp 12029 12035
imp 12036 89
imp 12037 89
imp 12025 12038
imp 12039 89
imp 12040 89
imp 246 12041
imp 12042 89
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
all 12047
imp 12048 89
imp 12025 7693
imp 12050 89
imp 12051 89
imp 246 12052
imp 12053 89
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
all 12058
imp 12059 89
imp 12060 119
imp 12049 12061
all 12062
spec 11276 183 11277
spec 12063 1 12064
spec 12022 6 12065
mp 1271 12066 2327
imp 270 2555
all 12068
= 926 7572
imp 12070 89
all 12071
imp 12072 89
+ 7577 398
= 17 12074
imp 12075 89
all 12076
imp 12077 89
imp 12078 89
imp 12073 12079
imp 12080 89
imp 12081 89
imp 11998 12082
imp 12083 89
imp 12084 89
imp 246 12085
imp 12086 89
imp 12087 89
all 12088
imp 12089 89
imp 12090 89
all 12091
imp 12092 89
imp 12069 12093
imp 11220 12094
imp 778 2509
all 12096
all 12097
imp 12098 869
imp 12099 89
imp 12100 89
imp 246 12101
imp 12102 89
imp 12103 89
all 12104
imp 12105 89
imp 12106 89
all 12107
imp 12108 89
imp 888 2509
all 12110
all 12111
imp 12112 939
imp 12113 89
imp 12114 89
imp 246 12115
imp 12116 89
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
all 12121
imp 12122 89
imp 966 12123
imp 12109 12124
all 12125
spec 954 127 2327
spec 12126 17 12127
spec 12095 5 12128
mp 1229 12129 2327
mp 1189 12130 2327
mp 11995 12067 12131
intro 12132
mp 1273 2327 12133
imp 1243 7461
imp 12135 89
imp 12136 89
imp 246 12137
imp 12138 89
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
all 12143
imp 12144 89
spec 12022 5 12065
mp 1271 12146 2327
imp 12069 89
imp 12148 12020
imp 11220 12149
imp 12112 908
imp 12151 89
imp 12152 89
imp 246 12153
imp 12154 89
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
imp 968 12161
imp 12109 12162
all 12163
spec 923 127 2327
spec 12164 17 12165
spec 12150 5 12166
mp 1229 12167 2327
mp 1191 12168 2327
mp 12145 12147 12169
intro 12170
mp 1275 12134 12171
intro 12172
intro 12173
intro 12174
gen 12175
gen 12176
gen 12177
gen 12178
mp 1284 11970 12179
intro 12180
imp 1271 119
imp 12145 12182
all 12183
all 12184
imp 1233 12185
all 12186
imp 10357 7505
imp 12188 89
imp 12189 89
imp 246 12190
imp 12191 89
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
all 12196
imp 12197 89
imp 10368 119
imp 12198 12199
all 12200
all 12201
ind 1233
imp 250 1172
all 12204
all 12205
imp 12206 1145
imp 12207 89
imp 12208 89
imp 246 12209
imp 12210 89
imp 12211 89
all 12212
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
imp 12217 206
spec 1158 17 2327
spec 12218 1 12219
mp 10368 12220 2327
subst 1274 1 0 12221 2768
spec 12218 5 12219
mp 12198 12223 2327
subst 4359 0 1 12222 12224
intro 12225
intro 12226
gen 12227
gen 12228
mp 12202 12203 12229
= 17 208
imp 12069 12231
imp 12148 4359
imp 12233 89
imp 12232 12234
imp 12235 89
imp 12236 89
imp 11220 12237
imp 12238 89
imp 12239 89
all 12240
imp 964 4080
all 12242
imp 12243 209
imp 12243 89
imp 12245 119
imp 12246 89
imp 12244 12247
imp 12248 89
imp 12249 89
imp 11244 12250
imp 12251 89
imp 12252 89
all 12253
imp 12254 89
imp 12020 12255
imp 9953 209
imp 9953 89
imp 12258 119
imp 12259 89
imp 12257 12260
imp 12261 89
imp 12262 89
imp 11272 12263
imp 12264 89
imp 12265 89
all 12266
imp 12267 89
imp 12161 12268
all 12269
spec 1204 127 2327
spec 12270 17 12271
spec 12256 5 12272
mp 12145 12273 2327
imp 12243 12231
imp 12245 4359
imp 12276 89
imp 12275 12277
imp 12278 89
imp 12279 89
imp 11244 12280
imp 12281 89
imp 12282 89
all 12283
imp 964 275
imp 856 12285
all 12286
imp 12287 209
imp 12287 89
imp 12289 119
imp 12290 89
imp 12288 12291
imp 12292 89
imp 12293 89
imp 10971 12294
imp 12295 89
imp 12296 89
all 12297
imp 12298 89
imp 12060 12299
imp 888 2575
all 12301
all 12302
imp 12303 908
imp 12304 89
imp 12305 89
imp 246 12306
imp 12307 89
imp 12308 89
all 12309
imp 12310 89
imp 12311 89
all 12312
imp 12313 89
imp 1009 2644
all 12315
all 12316
imp 12317 1044
imp 12318 89
imp 12319 89
imp 246 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
all 12326
imp 12327 89
imp 2626 209
imp 2626 89
imp 12330 119
imp 12331 89
imp 12329 12332
imp 12333 89
imp 12334 89
imp 12328 12335
imp 12336 89
imp 12337 89
all 12338
imp 12339 89
imp 12314 12340
all 12341
spec 1204 142 2327
spec 12342 127 12343
spec 12300 5 12344
mp 12009 12345 2327
mp 12276 2327 2327
intro 12347
intro 12348
mp 12278 2327 12349
intro 12350
dne 12351
mp 12245 12352 2327
subst 7717 17 1 12353 7725
imp 10960 7764
imp 12355 89
imp 12356 89
imp 246 12357
imp 12358 89
imp 12359 89
all 12360
imp 12361 89
imp 12362 89
all 12363
imp 12364 89
imp 10971 4359
imp 12365 12366
imp 2561 2644
all 12368
all 12369
imp 12370 2595
imp 12371 89
imp 12372 89
imp 246 12373
imp 12374 89
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
all 12379
imp 12380 89
imp 12370 2885
imp 12382 89
imp 12383 89
imp 246 12384
imp 12385 89
imp 12386 89
all 12387
imp 12388 89
imp 12389 89
all 12390
imp 12391 89
imp 12392 119
imp 12381 12393
all 12394
spec 12395 5 2327
spec 12367 1 12396
mp 11233 12397 2327
mp 11244 12398 2327
subst 4359 1 17 12354 12399
= 127 6
imp 12243 12401
= 127 5
imp 12245 12403
imp 12404 89
imp 12402 12405
mp 12404 2327 2327
intro 12407
intro 12408
mp 12406 2327 12409
intro 12410
dne 12411
mp 12245 12412 2327
subst 7715 5 17 12400 12413
mp 7714 2327 12414
intro 12415
= 183 1
mp 12275 2327 2327
intro 12418
intro 12419
mp 12278 2327 12420
intro 12421
dne 12422
mp 12243 12423 2327
subst 7717 17 208 12424 7725
= 183 208
refl 6
law 12427
subst 12426 5 1 12399 12428
subst 12417 208 17 12425 12429
mp 12402 2327 2327
intro 12431
intro 12432
mp 12406 2327 12433
intro 12434
dne 12435
mp 12243 12436 2327
subst 7715 6 17 12430 12437
mp 7714 2327 12438
intro 12439
mp 12245 12416 12440
intro 12441
dne 12442
intro 12443
mp 12279 2327 2327
intro 12445
intro 12446
mp 12281 2327 12447
intro 12448
dne 12449
mp 12279 12444 12450
intro 12451
mp 11244 2327 2327
intro 12453
intro 12454
mp 12281 2327 12455
intro 12456
dne 12457
mp 11244 12452 12458
intro 12459
mp 12282 12460 2327
mp 7714 2327 12461
intro 12462
gen 12463
mp 12284 12346 12464
intro 12465
dne 12466
intro 12467
mp 12236 2327 2327
intro 12469
intro 12470
mp 12238 2327 12471
intro 12472
dne 12473
mp 12236 12468 12474
intro 12475
mp 11220 2327 2327
intro 12477
intro 12478
mp 12238 2327 12479
intro 12480
dne 12481
mp 11220 12476 12482
intro 12483
mp 12239 12484 2327
mp 37 2327 12485
intro 12486
gen 12487
mp 12241 12274 12488
intro 12489
dne 12490
intro 12491
intro 12492
gen 12493
gen 12494
intro 12495
gen 12496
mp 12187 12230 12497
gen 12498
mp 1235 12181 12499
intro 12500
imp 12241 89
= 127 208
imp 12243 12503
imp 12245 8351
imp 12505 89
imp 12504 12506
imp 12507 89
imp 12508 89
imp 11244 12509
imp 12510 89
imp 12511 89
all 12512
imp 12513 89
= 142 208
imp 12287 12515
imp 12289 7715
imp 12517 89
imp 12516 12518
imp 12519 89
imp 12520 89
imp 10971 12521
imp 12522 89
imp 12523 89
all 12524
imp 12525 89
spec 12524 1 2327
= 142 239
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
imp 237 12532
imp 12533 89
= 266 289
imp 12535 89
all 12536
imp 12537 89
imp 12538 89
imp 287 12539
imp 12540 89
imp 1296 12541
= 266 303
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
imp 302 12547
imp 12548 89
imp 1298 12549
imp 12550 89
imp 12542 12551
imp 12552 89
imp 7915 12553
imp 1354 12554
all 12555
all 12556
imp 12557 7939
imp 12558 89
imp 12559 89
imp 12534 12560
imp 12561 89
imp 12562 89
all 12563
imp 12564 89
spec 11242 17 2327
= 231 7950
imp 12567 89
all 12568
imp 12569 89
+ 7955 0
= 127 12571
imp 12572 89
all 12573
imp 12574 89
imp 12575 89
imp 12570 12576
imp 12577 89
= 280 7965
imp 12579 89
all 12580
imp 12581 89
+ 7970 6
= 464 12583
imp 12584 89
all 12585
imp 12586 89
imp 12587 89
imp 12582 12588
imp 12589 89
imp 1165 12590
= 7 7965
imp 12592 89
all 12593
imp 12594 89
+ 7970 5
= 464 12596
imp 12597 89
all 12598
imp 12599 89
imp 12600 89
imp 12595 12601
imp 12602 89
imp 1167 12603
imp 12604 89
imp 12591 12605
imp 12606 89
imp 842 12607
imp 1009 12608
all 12609
all 12610
imp 12611 7878
imp 12612 89
imp 12613 89
imp 12578 12614
imp 12615 89
spec 12563 5 2327
mp 12578 2327 2327
= 280 8008
imp 12619 89
all 12620
imp 12621 89
+ 8013 6
= 266 12623
imp 12624 89
all 12625
imp 12626 89
imp 12627 89
imp 12622 12628
imp 12629 89
imp 11626 12630
= 7 8008
imp 12632 89
all 12633
imp 12634 89
+ 8013 5
= 266 12636
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
imp 12635 12641
imp 12642 89
imp 11628 12643
imp 12644 89
imp 12631 12645
imp 12646 89
imp 8006 12647
imp 7993 12648
= 280 8025
imp 12650 89
all 12651
imp 12652 89
+ 8030 6
= 614 12654
imp 12655 89
all 12656
imp 12657 89
imp 12658 89
imp 12653 12659
imp 12660 89
imp 2502 12661
= 7 8025
imp 12663 89
all 12664
imp 12665 89
+ 8030 5
= 614 12667
imp 12668 89
all 12669
imp 12670 89
imp 12671 89
imp 12666 12672
imp 12673 89
imp 2504 12674
imp 12675 89
imp 12662 12676
imp 12677 89
imp 623 12678
imp 7673 12679
all 12680
spec 12681 5 2327
spec 12649 1 12682
mp 1240 12683 8074
mp 842 12684 2327
intro 12685
intro 12686
gen 12687
gen 12688
mp 12611 2327 12689
mp 7877 12690 2327
intro 12691
mp 12613 12618 12692
intro 12693
mp 12616 12617 12694
intro 12695
mp 12565 12566 12696
intro 12697
mp 11244 2327 12698
= 280 8092
imp 12700 89
all 12701
imp 12702 89
+ 8097 6
= 127 12704
imp 12705 89
all 12706
imp 12707 89
imp 12708 89
imp 12703 12709
imp 12710 89
spec 8146 208 8215
mp 8117 12712 2327
imp 12243 12711
= 7 8092
imp 12715 89
all 12716
imp 12717 89
+ 8097 5
= 127 12719
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
imp 12718 12724
imp 12725 89
imp 12245 12726
imp 12727 89
imp 12714 12728
= 280 8119
imp 12730 89
all 12731
imp 12732 89
+ 8124 6
= 142 12734
imp 12735 89
all 12736
imp 12737 89
imp 12738 89
imp 12733 12739
imp 12740 89
imp 12287 12741
imp 12289 8144
imp 12743 89
imp 12742 12744
imp 12745 89
imp 8240 12746
imp 8225 12747
imp 1240 12608
all 12749
spec 12750 142 2327
spec 12748 1 12751
mp 8221 12752 8259
mp 7877 12753 2327
mp 12714 2327 2327
intro 12755
intro 12756
mp 12729 12754 12757
intro 12758
dne 12759
mp 12243 12760 2327
mp 12711 12713 12761
intro 12762
mp 12504 2327 12763
spec 8146 1 8215
mp 8117 12765 2327
mp 12727 2327 2327
intro 12767
intro 12768
mp 12729 12754 12769
intro 12770
dne 12771
mp 12245 12772 2327
mp 12726 12766 12773
intro 12774
mp 12505 12764 12775
intro 12776
mp 12508 12699 12777
intro 12778
mp 12511 12527 12779
intro 12780
mp 12526 2327 12781
intro 12782
gen 12783
mp 7879 7893 12784
intro 12785
dne 12786
intro 12787
mp 909 2327 8276
intro 12789
dne 12790
mp 907 12788 12791
intro 12792
mp 891 2327 2327
intro 12794
intro 12795
mp 909 2327 12796
intro 12797
dne 12798
mp 891 12793 12799
intro 12800
mp 910 2327 2327
intro 12802
intro 12803
mp 912 2327 12804
intro 12805
dne 12806
mp 910 12801 12807
intro 12808
mp 246 2327 2327
intro 12810
intro 12811
mp 912 2327 12812
intro 12813
dne 12814
mp 246 12809 12815
intro 12816
mp 913 12817 2327
mp 12514 2327 12818
intro 12819
gen 12820
mp 915 2327 12821
intro 12822
dne 12823
mp 12502 2327 12824
intro 12825
gen 12826
mp 918 2327 12827
intro 12828
dne 12829
intro 12830
gen 12831
gen 12832
gen 12833
mp 1205 12501 12834
intro 12835
spec 8353 0 8406
mp 1144 12837 2327
mp 246 12838 2327
intro 12839
mp 1146 2327 8413
intro 12841
dne 12842
mp 1144 12840 12843
intro 12844
mp 1132 2327 2327
intro 12846
intro 12847
mp 1146 2327 12848
intro 12849
dne 12850
mp 1132 12845 12851
intro 12852
mp 1147 2327 2327
intro 12854
intro 12855
mp 1149 2327 12856
intro 12857
dne 12858
mp 1147 12853 12859
intro 12860
mp 1149 2327 12812
intro 12862
dne 12863
mp 246 12861 12864
intro 12865
mp 1150 12866 2327
mp 1609 2327 12867
intro 12868
gen 12869
mp 1152 2327 12870
intro 12871
dne 12872
mp 1549 2327 12873
intro 12874
gen 12875
mp 1155 2327 12876
intro 12877
dne 12878
intro 12879
gen 12880
gen 12881
mp 1159 12836 12882
intro 12883
imp 9871 89
imp 1091 89
imp 219 12886
all 12887
imp 12885 12888
spec 1105 5 2327
spec 12889 1 12890
mp 1100 12891 2327
spec 1102 1 12892
spec 107 1 2327
mp 107 12893 12894
mp 1126 12895 2327
intro 12896
dne 12897
intro 12898
gen 12899
gen 12900
mp 1129 12884 12901
intro 12902
= 8 183
imp 12904 89
all 12905
imp 12906 89
imp 12907 1101
all 12908
imp 1100 12909
imp 1104 12910
all 12911
imp 1555 89
all 12913
imp 12914 89
imp 12915 89
imp 1126 89
imp 10053 12917
all 12918
imp 12916 12919
ind 1104
mp 344 2327 2327
intro 12922
intro 12923
mp 1125 2327 12924
intro 12925
dne 12926
mp 344 10059 12927
mp 10053 12928 2327
mp 10021 10049 12929
intro 12930
intro 12931
gen 12932
intro 12933
mp 12920 12921 12934
imp 219 89
spec 9869 1 2327
imp 379 89
= 25 398
imp 12939 89
all 12940
imp 12941 89
= 128 656
imp 12943 89
all 12944
imp 12945 89
imp 8065 136
imp 12946 12947
imp 123 730
imp 11368 12949
all 12950
spec 140 5 2327
spec 12951 183 12952
spec 12948 1 12953
mp 12942 12954 2327
spec 654 1 2327
spec 653 17 12956
mp 12938 12957 2327
mp 2828 12955 12958
mp 123 2327 12959
intro 12960
imp 2344 89
imp 463 12962
imp 9791 89
all 12964
imp 12965 89
imp 12966 89
mp 12967 2327 2327
spec 12963 1 12968
mp 379 12969 2327
mp 1091 12970 2327
intro 12971
dne 12972
mp 123 2327 12973
intro 12974
mp 12938 12961 12975
intro 12976
dne 12977
intro 12978
gen 12979
mp 1093 9841 12980
intro 12981
mp 1096 12937 12982
intro 12983
mp 9871 2327 12984
intro 12985
spec 653 5 12956
mp 12936 12987 2327
mp 201 12986 12988
mp 89 2327 12989
intro 12990
imp 379 12886
mp 12885 2327 2327
spec 12992 1 12993
mp 219 12994 2327
mp 1073 12995 2327
mp 89 2327 12996
intro 12997
mp 12936 12991 12998
intro 12999
dne 13000
intro 13001
intro 13002
gen 13003
intro 13004
intro 13005
gen 13006
mp 12912 12935 13007
gen 13008
mp 1106 12903 13009
intro 13010
spec 959 1 2327
spec 958 1 13012
gen 13013
mp 991 13011 13014
intro 13015
imp 919 89
all 13017
imp 13018 89
imp 958 13019
all 13020
imp 1156 89
all 13022
imp 13023 89
ind 958
spec 13022 0 2327
spec 330 1 2327
mp 330 13026 13027
intro 13028
mp 13024 13025 13029
imp 1271 89
all 13031
imp 13032 89
spec 13031 1 2327
imp 1191 1271
imp 1186 13035
imp 778 1303
all 13037
all 13038
imp 13039 869
imp 13040 89
imp 13041 89
imp 246 13042
imp 13043 89
imp 13044 89
all 13045
imp 13046 89
imp 13047 89
all 13048
imp 13049 89
imp 888 1303
all 13051
all 13052
imp 13053 908
imp 13054 89
imp 13055 89
imp 246 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
all 13062
imp 13063 89
imp 298 13064
imp 13050 13065
all 13066
spec 923 17 2327
spec 13067 5 13068
spec 13036 1 13069
mp 880 13070 2327
mp 883 13071 2327
mp 919 13034 13072
intro 13073
mp 13033 2327 13074
intro 13075
spec 13031 208 2327
= 926 1246
imp 13078 89
all 13079
imp 13080 89
+ 1251 398
= 17 13082
imp 13083 89
all 13084
imp 13085 89
imp 13086 89
imp 13081 13087
imp 13088 89
imp 13089 89
imp 1243 13090
imp 13091 89
imp 13092 89
imp 246 13093
imp 13094 89
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
all 13099
imp 13100 89
imp 1189 13101
imp 1186 13102
imp 13053 939
imp 13104 89
imp 13105 89
imp 246 13106
imp 13107 89
imp 13108 89
all 13109
imp 13110 89
imp 13111 89
all 13112
imp 13113 89
imp 278 13114
imp 13050 13115
all 13116
spec 954 17 2327
spec 13117 5 13118
spec 13103 1 13119
mp 880 13120 2327
mp 882 13121 2327
mp 950 13077 13122
intro 13123
mp 13033 2327 13124
intro 13125
mp 883 13076 13126
intro 13127
dne 13128
mp 13033 2327 13129
intro 13130
gen 13131
mp 957 2327 13132
intro 13133
dne 13134
intro 13135
gen 13136
mp 13021 13030 13137
gen 13138
mp 960 13016 13139
intro 13140
+ 1244 1
= 13142 7572
imp 13143 89
all 13144
imp 13145 89
+ 7577 658
= 17 13147
imp 13148 89
all 13149
imp 13150 89
imp 13151 89
imp 13146 13152
imp 13153 89
imp 13154 89
imp 11998 13155
imp 13156 89
imp 13157 89
imp 246 13158
imp 13159 89
imp 13160 89
all 13161
imp 13162 89
imp 13163 89
all 13164
imp 13165 89
imp 13154 8619
imp 13167 89
imp 13168 89
all 13169
imp 13170 89
imp 13171 89
all 13172
spec 8639 183 8664
+ 7570 1
= 13175 7679
imp 13176 89
all 13177
imp 13178 89
+ 7684 884
= 17 13180
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
imp 13179 13185
imp 13186 89
imp 13187 89
imp 12025 13188
imp 13189 89
imp 13190 89
imp 246 13191
imp 13192 89
imp 13193 89
all 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
imp 8695 2575
all 13200
all 13201
+ 7677 1
= 13203 8704
imp 13204 89
all 13205
imp 13206 89
+ 8709 1236
= 17 13208
imp 13209 89
all 13210
imp 13211 89
imp 13212 89
imp 13207 13213
imp 13214 89
imp 13215 89
imp 13202 13216
imp 13217 89
imp 13218 89
imp 246 13219
imp 13220 89
imp 13221 89
all 13222
imp 13223 89
imp 13224 89
all 13225
imp 13226 89
imp 12287 13154
= 1956 7572
imp 13229 89
all 13230
imp 13231 89
+ 7577 464
= 17 13233
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
imp 13232 13238
imp 13239 89
imp 12289 13240
imp 13241 89
imp 13228 13242
imp 13243 89
= 127 239
imp 13245 89
all 13246
imp 13247 89
imp 13248 89
imp 237 13249
imp 13250 89
= 464 289
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
imp 287 13256
imp 13257 89
imp 2502 13258
= 464 303
imp 13260 89
all 13261
imp 13262 89
imp 13263 89
imp 302 13264
imp 13265 89
imp 2504 13266
imp 13267 89
imp 13259 13268
imp 13269 89
imp 7886 13270
imp 7673 13271
all 13272
all 13273
= 127 13180
imp 13275 89
all 13276
imp 13277 89
imp 13278 89
imp 13179 13279
imp 13280 89
imp 13281 89
imp 13274 13282
imp 13283 89
imp 13284 89
imp 13251 13285
imp 13286 89
imp 13287 89
all 13288
imp 13289 89
spec 13225 5 2327
spec 13288 1 2327
= 231 8355
imp 13293 89
all 13294
imp 13295 89
+ 8360 0
= 142 13297
imp 13298 89
all 13299
imp 13300 89
imp 13301 89
imp 13296 13302
imp 13303 89
spec 8802 0 8803
mp 8781 13305 8805
mp 13304 13306 2327
mp 246 2327 13307
= 280 8812
imp 13309 89
all 13310
imp 13311 89
+ 8817 6
= 266 13313
imp 13314 89
all 13315
imp 13316 89
imp 13317 89
imp 13312 13318
imp 13319 89
spec 8866 208 8870
mp 8830 13321 8879
imp 1296 13320
= 7 8812
imp 13324 89
all 13325
imp 13326 89
+ 8817 5
= 266 13328
imp 13329 89
all 13330
imp 13331 89
imp 13332 89
imp 13327 13333
imp 13334 89
imp 1298 13335
imp 13336 89
imp 13323 13337
imp 2500 1187
all 13339
= 280 8836
imp 13341 89
all 13342
imp 13343 89
+ 8841 6
= 614 13345
imp 13346 89
all 13347
imp 13348 89
imp 13349 89
imp 13344 13350
imp 13351 89
imp 13340 13352
imp 13340 89
imp 13354 8849
imp 13355 89
imp 13353 13356
imp 13357 89
imp 8899 13358
imp 8884 13359
= 280 8915
imp 13361 89
all 13362
imp 13363 89
+ 8920 6
= 785 13365
imp 13366 89
all 13367
imp 13368 89
imp 13369 89
imp 13364 13370
imp 13371 89
imp 2568 13372
= 7 8915
imp 13374 89
all 13375
imp 13376 89
+ 8920 5
= 785 13378
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
imp 13377 13383
imp 13384 89
imp 2570 13385
imp 13386 89
imp 13373 13387
imp 13388 89
imp 794 13389
imp 2197 13390
all 13391
spec 13392 5 2327
spec 13360 1 13393
mp 1354 13394 2327
mp 8614 13395 9101
mp 13323 2327 2327
intro 13397
intro 13398
mp 13338 13396 13399
intro 13400
dne 13401
mp 1296 13402 2327
mp 13320 13322 13403
intro 13404
mp 1297 2327 13405
spec 8866 1 8870
mp 8830 13407 8879
mp 13336 2327 2327
intro 13409
intro 13410
mp 13338 13396 13411
intro 13412
dne 13413
mp 1298 13414 2327
mp 13335 13408 13415
intro 13416
mp 1299 13406 13417
intro 13418
intro 13419
mp 1354 13420 9123
mp 1302 2327 13421
intro 13422
imp 2500 1440
all 13424
= 8826 9131
imp 13426 89
all 13427
imp 13428 89
+ 9136 183
= 464 13430
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
imp 13429 13435
imp 13436 89
imp 13425 13437
imp 13425 89
= 184 9131
imp 13440 89
all 13441
imp 13442 89
+ 9136 17
= 464 13444
imp 13445 89
all 13446
imp 13447 89
imp 13448 89
imp 13443 13449
imp 13450 89
imp 13439 13451
imp 13452 89
imp 13438 13453
imp 13454 89
imp 1294 275
imp 2500 13456
all 13457
= 280 9148
imp 13459 89
all 13460
imp 13461 89
+ 9153 6
= 464 13463
imp 13464 89
all 13465
imp 13466 89
imp 13467 89
imp 13462 13468
imp 13469 89
imp 13458 13470
imp 13458 89
= 7 9148
imp 13473 89
all 13474
imp 13475 89
+ 9153 5
= 464 13477
imp 13478 89
all 13479
imp 13480 89
imp 13481 89
imp 13476 13482
imp 13483 89
imp 13472 13484
imp 13485 89
imp 13471 13486
imp 13487 89
subst 13488 266 1 9348 2327
subst 13455 614 5 9145 13489
mp 1302 2327 13490
intro 13491
mp 8810 13423 13492
intro 13493
dne 13494
intro 13495
intro 13496
gen 13497
gen 13498
mp 11998 2327 13499
mp 13154 13500 2327
intro 13501
mp 13157 13308 13502
intro 13503
mp 13160 13292 13504
intro 13505
mp 13290 13291 13506
intro 13507
intro 13508
mp 13228 2327 9987
mp 12287 2327 2327
intro 13511
dne 13512
intro 13513
mp 13241 13510 13514
intro 13515
mp 13244 13509 13516
intro 13517
mp 13167 2327 9372
intro 13519
dne 13520
mp 8618 13518 13521
intro 13522
mp 13154 2327 2327
intro 13524
intro 13525
mp 13167 2327 13526
intro 13527
dne 13528
mp 13154 13523 13529
intro 13530
mp 13168 13531 2327
mp 13227 2327 13532
intro 13533
gen 13534
mp 13170 2327 13535
intro 13536
dne 13537
mp 13199 2327 13538
intro 13539
gen 13540
mp 13173 13174 13541
intro 13542
dne 13543
intro 13544
mp 870 2327 9402
intro 13546
dne 13547
mp 774 13545 13548
intro 13549
mp 868 2327 2327
intro 13551
intro 13552
mp 870 2327 13553
intro 13554
dne 13555
mp 868 13550 13556
intro 13557
mp 871 2327 2327
intro 13559
intro 13560
mp 873 2327 13561
intro 13562
dne 13563
mp 871 13558 13564
intro 13565
mp 873 2327 12812
intro 13567
dne 13568
mp 246 13566 13569
intro 13570
mp 874 13571 2327
mp 13166 2327 13572
intro 13573
gen 13574
mp 876 2327 13575
intro 13576
dne 13577
mp 11995 2327 13578
intro 13579
gen 13580
mp 879 2327 13581
intro 13582
dne 13583
intro 13584
intro 13585
gen 13586
gen 13587
gen 13588
mp 955 13141 13589
intro 13590
imp 13240 89
imp 11998 13592
imp 13593 89
imp 13594 89
imp 246 13595
imp 13596 89
imp 13597 89
all 13598
imp 13599 89
imp 13600 89
all 13601
imp 13602 89
imp 13240 8619
imp 13604 89
imp 13605 89
all 13606
imp 13607 89
imp 13608 89
all 13609
spec 8639 17 8664
= 2513 7679
imp 13612 89
all 13613
imp 13614 89
+ 7684 266
= 17 13616
imp 13617 89
all 13618
imp 13619 89
imp 13620 89
imp 13615 13621
imp 13622 89
imp 13623 89
imp 12025 13624
imp 13625 89
imp 13626 89
imp 246 13627
imp 13628 89
imp 13629 89
all 13630
imp 13631 89
imp 13632 89
all 13633
imp 13634 89
= 4641 8704
imp 13636 89
all 13637
imp 13638 89
+ 8709 614
= 17 13640
imp 13641 89
all 13642
imp 13643 89
imp 13644 89
imp 13639 13645
imp 13646 89
imp 13647 89
imp 13202 13648
imp 13649 89
imp 13650 89
imp 246 13651
imp 13652 89
imp 13653 89
all 13654
imp 13655 89
imp 13656 89
all 13657
imp 13658 89
= 127 13616
imp 13660 89
all 13661
imp 13662 89
imp 13663 89
imp 13615 13664
imp 13665 89
imp 13666 89
imp 13274 13667
imp 13668 89
imp 13669 89
imp 13251 13670
imp 13671 89
imp 13672 89
all 13673
imp 13674 89
spec 13657 5 2327
spec 13673 1 2327
mp 13240 13500 2327
intro 13678
mp 13594 13308 13679
intro 13680
mp 13597 13677 13681
intro 13682
mp 13675 13676 13683
intro 13684
intro 13685
mp 13228 2327 13514
mp 13241 13687 9987
intro 13688
mp 13244 13686 13689
intro 13690
mp 13604 2327 9372
intro 13692
dne 13693
mp 8618 13691 13694
intro 13695
mp 13240 2327 2327
intro 13697
intro 13698
mp 13604 2327 13699
intro 13700
dne 13701
mp 13240 13696 13702
intro 13703
mp 13605 13704 2327
mp 13659 2327 13705
intro 13706
gen 13707
mp 13607 2327 13708
intro 13709
dne 13710
mp 13635 2327 13711
intro 13712
gen 13713
mp 13610 13611 13714
intro 13715
dne 13716
intro 13717
mp 774 13718 13548
intro 13719
mp 868 13720 13556
intro 13721
mp 871 13722 13564
intro 13723
mp 246 13724 13569
intro 13725
mp 874 13726 2327
mp 13603 2327 13727
intro 13728
gen 13729
mp 876 2327 13730
intro 13731
dne 13732
mp 12145 2327 13733
intro 13734
gen 13735
mp 879 2327 13736
intro 13737
dne 13738
intro 13739
intro 13740
gen 13741
gen 13742
gen 13743
mp 924 13591 13744
intro 13745
s 5304
= 7 13747
imp 13748 89
all 13749
imp 13750 89
* 1 13747
+ 13752 5
= 785 13753
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
imp 13751 13758
imp 13759 89
imp 13760 89
all 13761
imp 827 89
all 13763
imp 13764 89
= 1290 258
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
imp 256 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
all 13775
spec 435 266 2327
spec 13776 464 13777
spec 13765 5 13778
= 184 13747
imp 13780 89
all 13781
imp 13782 89
+ 13752 17
= 785 13784
imp 13785 89
all 13786
imp 13787 89
imp 13788 89
imp 13783 13789
imp 13790 89
s 4239
= 7 13792
imp 13793 89
all 13794
imp 13795 89
* 1 13792
+ 13797 5
= 818 13798
imp 13799 89
all 13800
imp 13801 89
imp 13802 89
imp 13796 13803
imp 13804 89
* 656 266
s 13806
= 184 13807
imp 13808 89
all 13809
imp 13810 89
* 1 13807
+ 13812 17
= 614 13813
imp 13814 89
all 13815
imp 13816 89
imp 13817 89
imp 13811 13818
imp 13819 89
= 7 13807
imp 13821 89
all 13822
imp 13823 89
+ 13812 5
= 614 13825
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
imp 13824 13830
imp 13831 89
imp 13832 119
imp 13820 13833
* 658 614
s 13835
= 184 13836
imp 13837 89
all 13838
imp 13839 89
* 1 13836
+ 13841 17
= 785 13842
imp 13843 89
all 13844
imp 13845 89
imp 13846 89
imp 13840 13847
imp 13848 89
= 7 13836
imp 13850 89
all 13851
imp 13852 89
+ 13841 5
= 785 13854
imp 13855 89
all 13856
imp 13857 89
imp 13858 89
imp 13853 13859
imp 13860 89
imp 13861 119
imp 13849 13862
all 13863
* 398 785
s 13865
= 184 13866
imp 13867 89
all 13868
imp 13869 89
* 1 13866
+ 13871 17
= 818 13872
imp 13873 89
all 13874
imp 13875 89
imp 13876 89
imp 13870 13877
imp 13878 89
= 7 13866
imp 13880 89
all 13881
imp 13882 89
+ 13871 5
= 818 13884
imp 13885 89
all 13886
imp 13887 89
imp 13888 89
imp 13883 13889
imp 13890 89
imp 13891 119
imp 13879 13892
all 13893
all 13894
= 1290 558
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
imp 556 13900
imp 13901 89
= 1290 712
imp 13903 89
all 13904
imp 13905 89
imp 13906 89
imp 711 13907
imp 13908 89
imp 13909 119
imp 13902 13910
all 13911
all 13912
all 13913
spec 725 464 2327
spec 13914 142 13915
spec 13895 17 13916
spec 13864 1 13917
spec 13834 5 13918
= 760 142
imp 13920 89
all 13921
imp 13922 89
= 657 464
imp 13924 89
all 13925
imp 13926 89
imp 13805 13832
imp 13927 13928
imp 778 8969
all 13930
spec 13931 17 2327
spec 13929 1 13932
mp 13923 13933 2327
mp 13760 13934 2327
mp 8006 13919 13935
mp 8188 13936 2327
subst 13805 1 5 13937 2327
mp 13791 2327 13938
intro 13939
gen 13940
mp 13762 13779 13941
intro 13942
dne 13943
intro 13944
intro 13945
intro 13946
gen 13947
gen 13948
gen 13949
gen 13950
gen 13951
gen 13952
gen 13953
mp 852 13746 13954
intro 13955
imp 463 383
imp 344 13957
all 13958
+ 10934 1
= 13960 5
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
imp 13959 13965
imp 13966 89
imp 13967 89
imp 344 13968
imp 13969 89
imp 13970 89
all 13971
+ 266 127
+ 13973 1
= 13974 5
imp 13975 89
all 13976
imp 13977 89
imp 13978 89
imp 386 13979
imp 13980 89
imp 13981 89
imp 344 13982
imp 13983 89
imp 13984 89
all 13985
imp 13986 89
spec 396 128 2327
spec 13987 5 13988
imp 827 265
imp 1009 13990
all 13991
all 13992
imp 13993 89
imp 1217 13994
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
imp 13999 89
all 14000
imp 14001 89
imp 794 745
imp 778 14003
all 14004
all 14005
imp 14006 89
all 14007
= 8 464
imp 14009 89
all 14010
imp 14011 89
imp 14012 383
imp 344 14013
all 14014
imp 827 745
imp 1009 14016
all 14017
all 14018
imp 14019 89
all 14020
imp 14021 89
imp 11764 14022
imp 14015 14023
imp 344 14024
= 5346 5
imp 14026 89
all 14027
imp 14028 89
imp 8968 745
imp 607 14030
all 14031
all 14032
imp 14033 89
all 14034
imp 14035 89
imp 14029 14036
imp 386 14037
imp 344 14038
all 14039
= 2097 616
imp 14041 89
all 14042
imp 14043 89
imp 14044 89
imp 613 14045
imp 14046 89
imp 14047 745
imp 607 14048
all 14049
all 14050
imp 14051 89
all 14052
imp 14053 89
imp 8055 14054
imp 386 14055
imp 344 14056
all 14057
all 14058
spec 758 142 2327
spec 14059 127 14060
spec 14040 17 14061
spec 14025 1 14062
mp 344 14063 2327
mp 13959 14064 2327
= 2814 10934
imp 14066 89
all 14067
imp 14068 89
= 5318 13973
imp 14070 89
all 14071
imp 14072 89
imp 13978 11764
imp 14073 14074
= 5346 17
imp 14076 89
all 14077
imp 14078 89
imp 123 14029
imp 14079 14080
all 14081
spec 140 142 2327
spec 14082 6709 14083
spec 14075 1 14084
= 6709 6709
spec 14067 5 2327
refl 6709
law 14088
mp 14086 14087 14089
intro 14090
mp 14069 14085 14091
mp 13964 14092 2327
mp 2818 14065 14093
imp 8968 265
imp 1354 14095
all 14096
all 14097
imp 14098 89
imp 9893 14099
imp 14100 89
imp 14101 89
all 14102
imp 14103 89
imp 14104 89
all 14105
imp 14106 89
* 658 127
s 14108
= 657 14109
imp 14110 89
all 14111
imp 14112 89
* 1 14109
+ 14114 142
= 5 14115
imp 14116 89
all 14117
imp 14118 89
imp 14119 89
imp 14113 14120
imp 14121 89
= 142 8607
imp 14123 89
all 14124
imp 14125 89
imp 14126 89
imp 8605 14127
imp 14128 89
= 127 8607
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
imp 8605 14134
imp 14135 89
imp 14129 14136
imp 1009 14137
all 14138
all 14139
imp 14140 89
imp 14122 14141
imp 14142 89
imp 14143 89
all 14144
imp 14012 274
imp 344 14146
all 14147
= 8 266
imp 14149 89
all 14150
imp 14151 89
imp 14152 593
imp 344 14153
all 14154
* 884 142
s 14156
= 184 14157
imp 14158 89
all 14159
imp 14160 89
* 1 14157
+ 14162 17
= 5 14163
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
imp 14161 14168
imp 14169 89
= 464 616
imp 14171 89
all 14172
imp 14173 89
imp 14174 89
imp 613 14175
imp 14176 89
imp 14177 630
imp 1354 14178
all 14179
all 14180
imp 14181 89
imp 14170 14182
imp 14183 89
imp 14184 89
all 14185
imp 14186 89
imp 379 14187
imp 14155 14188
imp 589 14189
imp 379 468
imp 344 14191
all 14192
= 5 8181
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
imp 8180 14198
imp 14199 89
= 266 787
imp 14201 89
all 14202
imp 14203 89
imp 14204 89
imp 784 14205
imp 14206 89
= 127 787
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
imp 784 14212
imp 14213 89
imp 14207 14214
imp 607 14215
all 14216
all 14217
imp 14218 89
imp 14200 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
imp 463 14224
imp 14193 14225
imp 459 14226
all 14227
spec 646 1 2327
spec 645 5 14229
spec 14228 127 14230
spec 14190 17 14231
mp 340 14232 2327
mp 14148 14233 2327
= 13974 17
imp 14235 89
all 14236
imp 14237 89
= 128 13973
imp 14239 89
all 14240
imp 14241 89
+ 614 142
= 143 14243
imp 14244 89
all 14245
imp 14246 89
+ 14243 1
= 14248 5
imp 14249 89
all 14250
imp 14251 89
imp 14252 730
imp 14247 14253
spec 10784 10934 10785
spec 14254 5 14255
+ 17 464
= 14257 10934
spec 14240 464 2327
spec 5392 464 5393
mp 14258 14259 14260
intro 14261
mp 14242 14256 14262
mp 14238 14263 2327
mp 132 14234 14264
imp 8991 265
imp 1936 14266
all 14267
all 14268
imp 14269 89
imp 9919 14270
imp 14271 89
imp 14272 89
all 14273
imp 14274 89
imp 14275 89
all 14276
imp 14277 89
spec 14276 1 2327
imp 827 14136
imp 1009 14280
all 14281
all 14282
imp 14283 89
imp 14122 14284
imp 14285 89
spec 14102 17 2327
mp 14122 2327 2327
= 464 8892
imp 14289 89
all 14290
imp 14291 89
imp 14292 89
imp 8890 14293
imp 14294 89
= 142 8892
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
imp 8890 14300
imp 14301 89
imp 14295 14302
imp 8051 14303
= 464 787
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
imp 784 14309
imp 14310 89
imp 14207 14311
imp 1936 14312
all 14313
spec 14314 5 2327
spec 14304 1 14315
mp 1009 14316 2327
* 398 818
s 14318
= 7 14319
imp 14320 89
all 14321
imp 14322 89
* 1 14319
+ 14324 5
= 1290 14325
imp 14326 89
all 14327
imp 14328 89
imp 14329 89
imp 14323 14330
imp 14331 89
imp 14332 14295
imp 8051 14333
imp 8991 14207
imp 1936 14335
all 14336
spec 14337 5 2327
spec 14334 1 14338
mp 1009 14339 2327
mp 827 14340 2327
mp 14129 14317 14341
intro 14342
intro 14343
gen 14344
gen 14345
mp 14283 14288 14346
intro 14347
mp 14286 14287 14348
intro 14349
mp 14104 14279 14350
intro 14351
intro 14352
mp 14140 2327 2327
intro 14354
intro 14355
mp 14142 2327 14356
intro 14357
dne 14358
mp 14140 14353 14359
intro 14360
intro 14288
intro 14362
mp 14142 2327 14363
intro 14364
dne 14365
mp 14122 14361 14366
intro 14367
mp 14143 14368 2327
mp 14278 2327 14369
intro 14370
gen 14371
mp 14145 14265 14372
intro 14373
dne 14374
mp 14107 2327 14375
intro 14376
gen 14377
mp 14008 14094 14378
intro 14379
dne 14380
intro 14381
mp 13964 2327 2327
intro 14383
intro 14384
mp 13966 2327 14385
intro 14386
dne 14387
mp 13964 14382 14388
intro 14389
mp 13959 2327 2327
intro 14391
intro 14392
mp 13966 2327 14393
intro 14394
dne 14395
mp 13959 14390 14396
intro 14397
mp 13967 2327 2327
intro 14399
intro 14400
mp 13969 2327 14401
intro 14402
dne 14403
mp 13967 14398 14404
intro 14405
mp 13969 2327 12924
intro 14407
dne 14408
mp 344 14406 14409
intro 14410
mp 13970 14411 2327
mp 14002 2327 14412
intro 14413
gen 14414
mp 13972 13989 14415
intro 14416
dne 14417
gen 14418
gen 14419
gen 14420
gen 14421
mp 811 13956 14422
intro 14423
= 184 142
imp 14425 89
all 14426
imp 14427 89
imp 794 14136
imp 14428 14429
all 14430
all 14431
imp 14432 89
all 14433
imp 14434 89
imp 379 14435
all 14436
= 25 17
imp 14438 89
all 14439
imp 14440 89
spec 14436 5 2327
spec 107 5 2327
mp 14441 14442 14443
intro 14444
= 184 656
imp 14446 89
all 14447
imp 14448 89
imp 14449 14429
all 14450
all 14451
imp 14452 89
all 14453
imp 14454 89
imp 519 14455
imp 14436 14456
all 14457
imp 250 746
all 14459
all 14460
imp 14461 89
all 14462
imp 14463 89
imp 9626 14464
ind 14436
= 0 258
imp 14467 89
all 14468
imp 14469 89
imp 14470 89
imp 256 14471
imp 14472 89
imp 8614 14473
imp 250 14474
all 14475
all 14476
spec 14462 0 2327
mp 14477 14478 9644
intro 14479
intro 14480
mp 14465 14466 14481
mp 379 2327 2327
= 184 658
imp 14484 89
all 14485
imp 14486 89
imp 827 630
imp 14487 14488
all 14489
all 14490
imp 14491 89
all 14492
imp 14493 89
imp 8899 89
all 14495
imp 794 89
all 14497
imp 14498 89
= 818 258
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
imp 256 14504
imp 14505 89
imp 14506 89
all 14507
imp 14508 89
all 14509
spec 435 464 2327
spec 14510 142 14511
spec 14499 5 14512
imp 8968 14214
imp 888 14514
all 14515
all 14516
imp 14517 89
all 14518
imp 14519 89
* 656 464
s 14521
= 184 14522
imp 14523 89
all 14524
imp 14525 89
* 1 14522
+ 14527 17
= 5 14528
imp 14529 89
all 14530
imp 14531 89
imp 14532 89
imp 14526 14533
imp 14534 89
imp 14311 14214
imp 778 14536
all 14537
all 14538
imp 14539 89
imp 14535 14540
imp 14541 89
imp 14542 89
all 14543
imp 14012 270
imp 344 14545
all 14546
* 658 266
s 14548
= 184 14549
imp 14550 89
all 14551
imp 14552 89
* 1 14549
+ 14554 17
= 5 14555
imp 14556 89
all 14557
imp 14558 89
imp 14559 89
imp 14553 14560
imp 14561 89
= 266 820
imp 14563 89
all 14564
imp 14565 89
imp 14566 89
imp 817 14567
imp 14568 89
= 127 820
imp 14570 89
all 14571
imp 14572 89
imp 14573 89
imp 817 14574
imp 14575 89
imp 14569 14576
imp 1009 14577
all 14578
all 14579
imp 14580 89
imp 14562 14581
imp 14582 89
imp 14583 89
all 14584
imp 14585 89
imp 14012 14586
imp 14547 14587
imp 2377 14588
= 231 266
imp 14590 89
all 14591
imp 14592 89
imp 379 964
imp 344 14594
all 14595
= 5 13784
imp 14597 89
all 14598
imp 14599 89
imp 14600 89
imp 13783 14601
imp 14602 89
= 614 8961
imp 14604 89
all 14605
imp 14606 89
imp 14607 89
imp 8959 14608
imp 14609 89
= 127 8961
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
imp 8959 14615
imp 14616 89
imp 14610 14617
imp 607 14618
all 14619
all 14620
imp 14621 89
imp 14603 14622
imp 14623 89
imp 14624 89
all 14625
imp 14626 89
imp 14152 14627
imp 14596 14628
imp 14593 14629
all 14630
= 785 616
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
imp 613 14636
imp 14637 89
imp 14638 630
imp 607 14639
all 14640
all 14641
imp 14642 89
imp 603 14643
imp 14644 89
imp 14645 89
all 14646
imp 14647 89
imp 379 14648
imp 596 14649
imp 589 14650
all 14651
all 14652
spec 646 5 2327
spec 14653 127 14654
spec 14631 17 14655
spec 14589 1 14656
mp 459 14657 2327
= 8 614
imp 14659 89
all 14660
imp 14661 89
imp 14662 270
imp 344 14663
spec 14664 1 2327
mp 344 14665 2327
= 143 266
imp 14667 89
all 14668
imp 14669 89
= 25 464
imp 14671 89
all 14672
imp 14673 89
imp 2818 123
imp 14674 14675
spec 139 127 11677
spec 14676 464 14677
mp 463 14678 2327
mp 14670 14679 2327
mp 14152 14666 14680
intro 14681
intro 14682
gen 14683
mp 471 14658 14684
= 5346 142
imp 14686 89
all 14687
imp 14688 89
imp 8055 123
imp 9108 14690
spec 139 266 11677
spec 14691 127 14692
* 656 614
s 14694
= 7 14695
imp 14696 89
all 14697
imp 14698 89
* 1 14695
+ 14700 5
= 785 14701
imp 14702 89
all 14703
imp 14704 89
imp 14705 89
imp 14699 14706
imp 14707 89
= 8 785
imp 14709 89
all 14710
imp 14711 89
imp 14708 14712
= 8 818
imp 14714 89
all 14715
imp 14716 89
imp 827 14717
all 14718
= 8 1290
imp 14720 89
all 14721
imp 14722 89
imp 13772 14723
all 14724
all 14725
spec 651 266 2327
spec 14726 464 14727
spec 14719 17 14728
spec 14713 1 14729
mp 8899 14730 2327
mp 14662 14693 14731
mp 14689 14732 2327
mp 463 14685 14733
imp 8991 14576
imp 1240 14735
all 14736
all 14737
imp 14738 89
all 14739
imp 14740 89
spec 14739 1 2327
= 5 464
imp 14743 89
= 760 614
imp 14745 89
all 14746
imp 14747 89
= 266 13884
imp 14749 89
all 14750
imp 14751 89
imp 14752 89
imp 13883 14753
imp 14754 89
= 142 13884
imp 14756 89
all 14757
imp 14758 89
imp 14759 89
imp 13883 14760
imp 14761 89
imp 14755 14762
imp 14748 14763
= 464 8961
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
imp 8959 14769
imp 14770 89
imp 14610 14771
imp 1354 14772
all 14773
spec 14774 5 2327
spec 14764 1 14775
mp 778 14776 2327
* 398 1290
s 14778
= 7 14779
imp 14780 89
all 14781
imp 14782 89
* 1 14779
+ 14784 5
= 2097 14785
imp 14786 89
all 14787
imp 14788 89
imp 14789 89
imp 14783 14790
imp 14791 89
imp 14792 14755
imp 14748 14793
imp 9015 14610
imp 1354 14795
all 14796
spec 14797 5 2327
spec 14794 1 14798
mp 778 14799 2327
mp 8968 14800 2327
mp 14311 14777 14801
intro 14802
= 25 266
imp 14804 89
all 14805
imp 14806 89
spec 9111 464 9112
spec 9118 464 9119
mp 888 14809 2327
mp 14807 14808 14810
mp 14744 14811 2327
mp 778 14803 14812
mp 14214 2327 14813
intro 14814
* 6 785
s 14816
= 184 14817
imp 14818 89
all 14819
imp 14820 89
* 1 14817
+ 14822 17
= 142 14823
imp 14824 89
all 14825
imp 14826 89
imp 14827 89
imp 14821 14828
imp 14829 89
subst 2695 5 464 2327 2704
* 884 818
s 14832
= 7 14833
imp 14834 89
all 14835
imp 14836 89
* 1 14833
+ 14838 5
= 1290 14839
imp 14840 89
all 14841
imp 14842 89
imp 14843 89
imp 14837 14844
imp 14845 89
* 1236 785
s 14847
= 7 14848
imp 14849 89
all 14850
imp 14851 89
* 1 14848
+ 14853 5
= 142 14854
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
imp 14852 14859
imp 14860 89
= 657 14833
imp 14862 89
all 14863
imp 14864 89
+ 14838 142
= 1290 14866
imp 14867 89
all 14868
imp 14869 89
imp 14870 89
imp 14865 14871
imp 14872 89
* 1236 1290
s 14874
= 1956 14875
imp 14876 89
all 14877
imp 14878 89
* 1 14875
+ 14880 464
= 2097 14881
imp 14882 89
all 14883
imp 14884 89
imp 14885 89
imp 14879 14886
imp 14887 89
= 7 14875
imp 14889 89
all 14890
imp 14891 89
+ 14880 5
= 2097 14893
imp 14894 89
all 14895
imp 14896 89
imp 14897 89
imp 14892 14898
imp 14899 89
imp 14900 7715
imp 14888 14901
* 2201 2097
s 14903
= 184 14904
imp 14905 89
all 14906
imp 14907 89
* 1 14904
+ 14909 17
= 2562 14910
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
imp 14908 14915
imp 14916 89
= 7 14904
imp 14918 89
all 14919
imp 14920 89
+ 14909 5
= 2562 14922
imp 14923 89
all 14924
imp 14925 89
imp 14926 89
imp 14921 14927
imp 14928 89
imp 14929 119
imp 14917 14930
all 14931
* 398 2562
s 14933
= 184 14934
imp 14935 89
all 14936
imp 14937 89
* 1 14934
+ 14939 17
= 2631 14940
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
imp 14938 14945
imp 14946 89
= 7 14934
imp 14948 89
all 14949
imp 14950 89
+ 14939 5
= 2631 14952
imp 14953 89
all 14954
imp 14955 89
imp 14956 89
imp 14951 14957
imp 14958 89
imp 14959 119
imp 14947 14960
all 14961
all 14962
= 3447 558
imp 14964 89
all 14965
imp 14966 89
imp 14967 89
imp 556 14968
imp 14969 89
= 3447 712
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
imp 711 14975
imp 14976 89
imp 14977 119
imp 14970 14978
all 14979
all 14980
all 14981
spec 725 818 2327
spec 14982 785 14983
spec 14963 464 14984
spec 14932 127 14985
spec 14902 1 14986
mp 14873 14987 2327
mp 14846 14988 2327
subst 14861 127 1 14989 2327
intro 14990
* 6 1290
s 14992
= 184 14993
imp 14994 89
all 14995
imp 14996 89
* 1 14993
+ 14998 17
= 2097 14999
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
imp 14997 15004
imp 15005 89
= 1 266
refl 464
law 15008
subst 15007 464 5 14831 15009
subst 15006 5 464 15010 2327
mp 14846 14991 15011
subst 14830 464 5 14831 15012
mp 14214 2327 15013
intro 15014
mp 14744 14815 15015
intro 15016
dne 15017
intro 15018
intro 15019
gen 15020
gen 15021
mp 14517 14742 15022
intro 15023
intro 15024
mp 14539 2327 2327
intro 15026
intro 15027
mp 14541 2327 15028
intro 15029
dne 15030
mp 14539 15025 15031
intro 15032
mp 14535 2327 2327
intro 15034
intro 15035
mp 14541 2327 15036
intro 15037
dne 15038
mp 14535 15033 15039
intro 15040
mp 14542 15041 2327
mp 14741 2327 15042
intro 15043
gen 15044
mp 14544 14734 15045
intro 15046
dne 15047
mp 14520 2327 15048
intro 15049
gen 15050
mp 14496 14513 15051
intro 15052
dne 15053
mp 14494 2327 15054
intro 15055
gen 15056
mp 14434 14483 15057
intro 15058
dne 15059
intro 15060
= 25 183
imp 15062 89
all 15063
imp 15064 89
imp 201 123
imp 15065 15066
spec 139 208 11677
spec 15067 17 15068
mp 117 15069 11772
mp 519 15070 2327
mp 379 15061 15071
intro 15072
intro 15073
gen 15074
mp 14458 14482 15075
mp 14437 14445 15076
intro 15077
intro 15078
intro 15079
gen 15080
gen 15081
gen 15082
gen 15083
mp 759 14424 15084
intro 15085
+ 566 5
= 15087 464
imp 15088 89
all 15089
imp 15090 89
imp 15091 89
imp 711 15092
imp 15093 89
+ 566 17
= 15095 464
imp 15096 89
all 15097
imp 15098 89
imp 15099 89
imp 556 15100
imp 15101 89
= 760 14522
imp 15103 89
all 15104
imp 15105 89
* 14522 1
+ 15107 127
= 15108 266
imp 15109 89
all 15110
imp 15111 89
imp 15112 89
imp 15106 15113
imp 15114 89
= 7 14522
imp 15116 89
all 15117
imp 15118 89
+ 15107 5
= 15120 266
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
imp 15119 15125
imp 15126 89
imp 15127 4359
imp 15115 15128
* 14549 1
+ 15130 17
= 15131 614
imp 15132 89
all 15133
imp 15134 89
imp 15135 89
imp 14553 15136
imp 15137 89
= 7 14549
imp 15139 89
all 15140
imp 15141 89
+ 15130 5
= 15143 614
imp 15144 89
all 15145
imp 15146 89
imp 15147 89
imp 15142 15148
imp 15149 89
imp 15150 119
imp 15138 15151
all 15152
= 682 785
imp 15154 89
all 15155
imp 15156 89
imp 15157 89
imp 681 15158
imp 15159 89
= 404 785
imp 15161 89
all 15162
imp 15163 89
imp 15164 89
imp 402 15165
imp 15166 89
imp 15167 119
imp 15160 15168
all 15169
all 15170
spec 701 142 2327
spec 15171 251 15172
spec 15153 5 15173
spec 15129 1 15174
+ 14527 5
= 266 15176
imp 15177 89
all 15178
imp 15179 89
imp 15180 89
imp 15119 15181
imp 15182 89
imp 15183 15127
* 609 1
+ 15185 5
= 15186 614
imp 15187 89
all 15188
imp 15189 89
imp 15190 89
imp 613 15191
imp 15192 89
imp 623 15193
all 15194
= 785 258
imp 15196 89
all 15197
imp 15198 89
imp 15199 89
imp 256 15200
imp 15201 89
= 418 785
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
imp 256 15207
imp 15208 89
imp 15202 15209
all 15210
all 15211
spec 706 142 2327
spec 15212 127 15213
spec 15195 17 15214
spec 15184 5 15215
mp 565 15216 2327
mp 15102 15175 15217
spec 15184 1 15215
mp 719 15219 2327
mp 15094 15218 15220
intro 15221
intro 15222
gen 15223
gen 15224
gen 15225
gen 15226
gen 15227
mp 726 15086 15228
intro 15229
mp 256 2327 2327
intro 15231
intro 15232
mp 264 2327 15233
intro 15234
dne 15235
mp 256 2327 15236
mp 262 2327 2327
intro 15238
intro 15239
mp 264 2327 15240
intro 15241
dne 15242
spec 15097 1 2327
* 524 5
+ 15245 17
= 15246 1
= 1 464
refl 142
law 15249
subst 15248 142 258 2327 15250
= 15246 42
= 566 557
spec 66 252 2327
spec 15253 1 15254
refl 418
law 15256
subst 15252 417 257 15255 15257
subst 15247 258 142 15251 15258
mp 419 15244 15259
intro 15260
mp 15099 2327 15261
intro 15262
gen 15263
mp 261 15243 15264
intro 15265
dne 15266
mp 422 15237 15267
intro 15268
intro 15269
gen 15270
gen 15271
gen 15272
gen 15273
mp 707 15230 15274
intro 15275
imp 668 89
all 15277
+ 663 17
= 664 15279
= 6071 5391
= 142 127
imp 15281 15282
= 4048 13
= 464 5
imp 15284 15285
all 15286
spec 46 127 2327
spec 15287 17 15288
spec 15283 663 15289
+ 7863 142
= 15291 1
= 266 1
* 658 1
+ 15294 127
+ 7863 127
= 15295 15296
= 760 658
imp 15298 89
all 15299
imp 15300 89
= 657 884
imp 15302 89
all 15303
imp 15304 89
+ 1029 127
= 15306 266
+ 15294 142
= 15308 266
imp 15309 219
imp 15307 15310
imp 15305 15311
= 1956 1236
imp 15313 89
all 15314
imp 15315 89
+ 1358 142
= 15317 614
* 884 1
+ 15319 464
= 15320 614
imp 15321 219
imp 15318 15322
imp 15316 15323
all 15324
= 2513 2201
imp 15326 89
all 15327
imp 15328 89
+ 1957 464
= 15330 785
* 1236 1
+ 15332 17
= 15333 785
imp 15334 219
imp 15331 15335
imp 15329 15336
all 15337
all 15338
= 657 2579
imp 15340 89
all 15341
imp 15342 89
+ 2202 127
= 15344 818
* 2201 1
+ 15346 17
= 15347 818
imp 15348 219
imp 15345 15349
imp 15343 15350
all 15351
all 15352
all 15353
= 664 1290
= 667 1290
imp 15356 219
imp 15355 15357
imp 662 15358
all 15359
all 15360
all 15361
all 15362
spec 676 464 2327
spec 15363 142 15364
spec 15354 17 15365
spec 15339 127 15366
spec 15325 1 15367
spec 15312 5 15368
mp 15301 15369 2327
mp 668 15370 2327
mp 665 15371 2327
mp 123 9833 15372
= 1956 884
imp 15374 89
all 15375
imp 15376 89
= 15291 266
= 15295 266
imp 15379 379
imp 15378 15380
imp 15377 15381
= 2513 1236
imp 15383 89
all 15384
imp 15385 89
+ 1358 464
= 15387 614
+ 15319 142
= 15389 614
imp 15390 219
imp 15388 15391
imp 15386 15392
all 15393
= 4641 2201
imp 15395 89
all 15396
imp 15397 89
+ 1957 266
= 15399 785
imp 15400 15335
imp 15398 15401
all 15402
all 15403
spec 15354 127 15365
spec 15404 17 15405
spec 15394 5 15406
spec 15382 1 15407
mp 662 15408 2327
mp 665 15409 2327
mp 668 15410 2327
mp 219 15373 15411
subst 2695 5 1 15412 2704
subst 1274 1 5 15413 2768
refl 15279
law 15415
subst 15297 5 1 15414 15416
= 1 15306
refl 667
law 15419
subst 15418 667 464 2327 15420
subst 15293 667 15279 15417 15421
subst 15292 464 15279 15422 2327
mp 15280 15290 15423
mp 7714 2327 15424
intro 15425
gen 15426
mp 15278 2327 15427
intro 15428
dne 15429
mp 37 2327 15430
intro 15431
gen 15432
mp 685 2327 15433
intro 15434
dne 15435
intro 15436
mp 693 2327 2327
intro 15438
intro 15439
mp 695 2327 15440
intro 15441
dne 15442
mp 693 15437 15443
intro 15444
mp 402 2327 2327
intro 15446
intro 15447
mp 695 2327 15448
intro 15449
dne 15450
mp 402 15445 15451
intro 15452
mp 696 15453 2327
intro 15454
mp 686 2327 2327
intro 15456
intro 15457
mp 688 2327 15458
intro 15459
dne 15460
mp 686 15455 15461
intro 15462
intro 9731
intro 15464
mp 688 2327 15465
intro 15466
dne 15467
mp 681 15463 15468
intro 15469
mp 689 15470 2327
intro 15471
intro 15472
gen 15473
gen 15474
gen 15475
gen 15476
mp 702 15276 15477
intro 15478
s 15291
+ 15480 1
= 15481 15291
imp 15482 89
all 15483
imp 15484 89
spec 196 664 2327
+ 15306 1
= 15487 15291
imp 15488 89
all 15489
imp 15490 89
= 15481 15306
imp 15492 89
all 15493
imp 15494 89
+ 8226 464
s 15496
+ 15497 1
* 884 17
+ 15499 142
= 15498 15500
imp 15501 89
all 15502
imp 15503 89
+ 15500 1
= 15505 5
imp 15506 89
all 15507
imp 15508 89
= 15498 5
imp 15510 89
all 15511
imp 15512 89
imp 15509 15513
imp 15504 15514
* 1236 142
+ 15516 266
s 15517
+ 15518 1
= 15519 17
imp 15520 89
all 15521
imp 15522 89
= 15519 5
imp 15524 89
all 15525
imp 15526 89
imp 123 15527
imp 15523 15528
all 15529
s 664
spec 140 15531 2327
spec 15530 667 15532
spec 15515 664 15533
+ 7863 658
+ 15535 1
= 15536 15306
imp 15537 89
all 15538
imp 15539 89
= 15481 15535
imp 15541 89
all 15542
imp 15543 89
+ 8226 884
= 15498 15545
imp 15546 89
all 15547
imp 15548 89
+ 15545 1
= 15550 5
imp 15551 89
all 15552
imp 15553 89
imp 15554 15513
imp 15549 15555
+ 663 656
spec 15530 15557 15532
spec 15556 667 15558
+ 7863 656
+ 15560 1
= 15561 15535
imp 15562 89
all 15563
imp 15564 89
= 15481 15560
imp 15566 89
all 15567
imp 15568 89
+ 8226 658
= 15498 15570
imp 15571 89
all 15572
imp 15573 89
+ 15570 1
= 15575 5
imp 15576 89
all 15577
imp 15578 89
imp 15579 15513
imp 15574 15580
+ 663 398
spec 15530 15582 15532
spec 15581 15557 15583
= 15531 15582
= 15480 1
imp 15586 15513
spec 125 15531 2327
spec 15587 15582 15588
= 1 15560
addS 663 127
law 15591
refl 15582
law 15593
subst 15590 15582 15531 15592 15594
mp 15585 15589 15595
mp 15569 15584 15596
+ 7863 1
= 15598 7863
imp 15599 89
all 15600
imp 15601 89
+ 8226 1
= 15603 8226
imp 15604 89
all 15605
imp 15606 89
= 1956 5
imp 15608 89
all 15609
imp 15610 89
+ 8226 5
= 15575 15612
imp 15613 89
all 15614
imp 15615 89
imp 15611 15616
imp 15607 15617
+ 15516 1
= 15619 15516
imp 15620 89
all 15621
imp 15622 89
+ 15516 17
+ 15624 1
+ 15516 5
= 15625 15626
imp 15627 89
all 15628
imp 15629 89
imp 123 15630
imp 15623 15631
all 15632
+ 9288 1
= 15634 127
imp 15635 89
all 15636
imp 15637 89
+ 9288 17
+ 15639 1
= 15640 150
imp 15641 89
all 15642
imp 15643 89
imp 123 15644
imp 15638 15645
all 15646
all 15647
spec 159 663 2327
spec 15648 663 15649
spec 15633 398 15650
spec 15618 656 15651
spec 107 663 2327
mp 15602 15652 15653
mp 662 15654 2327
mp 15565 15597 15655
mp 15544 15559 15656
+ 1029 1
= 15658 15306
imp 15659 89
all 15660
imp 15661 89
= 15536 1029
imp 15663 89
all 15664
imp 15665 89
= 15550 15499
imp 15667 89
all 15668
imp 15669 89
+ 15499 1
= 15671 5
imp 15672 89
all 15673
imp 15674 89
imp 15675 15554
imp 15670 15676
+ 15516 1236
+ 15678 1
= 15679 17
imp 15680 89
all 15681
imp 15682 89
= 15679 5
imp 15684 89
all 15685
imp 15686 89
imp 123 15687
imp 15683 15688
all 15689
spec 140 15557 2327
spec 15690 666 15691
spec 15677 667 15692
* 658 183
+ 15694 1
= 15695 1029
imp 15696 89
all 15697
imp 15698 89
= 15536 15694
imp 15700 89
all 15701
imp 15702 89
* 884 398
= 15550 15704
imp 15705 89
all 15706
imp 15707 89
+ 15704 1
= 15709 5
imp 15710 89
all 15711
imp 15712 89
imp 15713 15554
imp 15708 15714
* 656 6
spec 15690 15716 15691
spec 15715 666 15717
= 15557 15716
= 15535 1
imp 15720 15554
spec 125 15557 2327
spec 15721 15716 15722
= 1 15694
mulS 656 5
law 15725
refl 15716
law 15727
subst 15724 15716 15557 15726 15728
mp 15719 15723 15729
mp 15703 15718 15730
= 15709 1358
imp 15732 89
all 15733
imp 15734 89
imp 2828 15735
imp 8225 15736
= 4641 1236
imp 15738 89
all 15739
imp 15740 89
* 1236 17
+ 15742 1
= 15743 1957
imp 15744 89
all 15745
imp 15746 89
imp 123 15747
imp 15741 15748
all 15749
= 4685 127
imp 15751 89
all 15752
imp 15753 89
* 2201 17
+ 15755 1
= 15756 163
imp 15757 89
all 15758
imp 15759 89
imp 123 15760
imp 15754 15761
all 15762
all 15763
spec 172 656 2327
spec 15764 656 15765
spec 15750 6 15766
spec 15737 1 15767
mp 8221 15768 8259
mp 201 15769 2327
mp 15699 15731 15770
mp 15666 15693 15771
= 667 667
spec 15660 17 2327
mp 15773 15774 15420
intro 15775
mp 15662 15772 15776
mp 15540 15657 15777
mp 15495 15534 15778
= 667 664
= 15306 1
imp 15781 15509
spec 125 667 2327
spec 15782 664 15783
= 1 15291
refl 664
law 15786
subst 15785 664 464 2327 15787
subst 15781 464 664 15788 2327
mp 15780 15784 15789
mp 15491 15779 15790
mp 15485 15486 15791
intro 15792
mp 201 15793 12988
intro 15794
dne 15795
intro 15796
intro 15797
intro 15798
gen 15799
gen 15800
gen 15801
gen 15802
gen 15803
gen 15804
mp 677 15479 15805
intro 15806
imp 1274 89
spec 225 1 2327
spec 224 5 15809
imp 387 379
spec 221 5 2327
spec 15811 1 15812
mp 215 15813 2327
mp 219 15810 15814
subst 1274 1 5 2327 2768
mp 119 11198 15816
mp 123 2327 15817
intro 15818
mp 15808 15815 15819
intro 15820
gen 15821
gen 15822
mp 655 15807 15823
intro 15824
+ 5 257
= 15826 142
spec 14672 257 2327
* 5 524
+ 17 15829
= 15830 1
= 25 42
spec 15 5 2327
spec 15832 257 15833
subst 15831 258 142 15251 15834
mp 15827 15828 15835
intro 15836
mp 14674 2327 15837
intro 15838
gen 15839
mp 261 15243 15840
intro 15841
dne 15842
intro 15843
gen 15844
gen 15845
gen 15846
gen 15847
mp 652 15825 15848
intro 15849
* 6 464
s 15851
* 15852 1
* 14522 17
s 15854
= 15853 15855
imp 15856 89
all 15857
imp 15858 89
imp 2274 15859
all 15860
imp 15861 89
all 15862
imp 219 468
imp 344 15864
all 15865
* 6 266
s 15867
* 15868 1
* 8886 17
s 15870
= 15869 15871
imp 15872 89
all 15873
imp 15874 89
imp 519 15875
all 15876
imp 15877 89
all 15878
imp 15879 89
imp 15866 15880
imp 459 15881
spec 538 17 2327
spec 15882 5 15883
mp 589 15884 2327
mp 596 15885 2327
+ 14527 127
= 5 15887
imp 15888 89
all 15889
imp 15890 89
imp 15891 89
imp 15106 15892
imp 15893 89
imp 794 14214
imp 778 15895
all 15896
all 15897
imp 15898 89
imp 15894 15899
imp 15900 89
imp 15901 89
all 15902
imp 15903 89
s 15245
* 523 464
+ 15906 17
* 15905 15907
+ 464 15908
= 15909 558
imp 15910 89
all 15911
imp 15912 89
imp 15913 89
imp 556 15914
imp 15915 89
* 14549 127
s 15917
* 14548 614
+ 15919 142
* 15918 15920
+ 614 15921
= 15922 616
imp 15923 89
all 15924
imp 15925 89
imp 15926 89
imp 613 15927
imp 15928 89
imp 623 15929
imp 607 15930
all 15931
all 15932
imp 15933 89
imp 15916 15934
imp 15935 89
s 417
* 251 142
+ 15938 5
* 15937 15939
+ 142 15940
spec 15902 15941 2327
= 25 523
imp 15943 89
all 15944
imp 15945 89
imp 136 9117
spec 190 5 2327
spec 15947 251 15948
= 143 523
imp 15950 89
all 15951
imp 15952 89
= 25 142
imp 15954 89
all 15955
imp 15956 89
= 128 464
imp 15958 89
all 15959
imp 15960 89
imp 2818 136
imp 15961 15962
spec 12951 127 12952
spec 15963 251 15964
mp 15957 15965 2327
+ 8786 1
= 15967 523
imp 15968 89
all 15969
imp 15970 89
= 143 8786
imp 15972 89
all 15973
imp 15974 89
* 51 464
= 2814 15976
imp 15977 89
all 15978
imp 15979 89
+ 15976 1
= 15981 5
imp 15982 89
all 15983
imp 15984 89
imp 15985 2818
imp 15980 15986
spec 11767 8354 11768
spec 15987 251 15988
= 127 8354
imp 7715 2818
spec 125 127 2327
spec 15991 8354 15992
= 1 8786
spec 56 127 2327
refl 8354
law 15996
subst 15994 8354 127 15995 15997
mp 15990 15993 15998
mp 15975 15989 15999
= 231 398
imp 16001 89
all 16002
imp 16003 89
= 231 656
imp 16005 89
all 16006
imp 16007 89
= 15981 663
imp 16009 89
all 16010
imp 16011 89
imp 2818 16012
imp 16008 16013
= 231 658
imp 16015 89
all 16016
imp 16017 89
+ 7949 1
= 16019 1029
imp 16020 89
all 16021
imp 16022 89
imp 123 16023
imp 16018 16024
all 16025
= 16019 163
imp 16027 89
all 16028
imp 16029 89
imp 123 16030
imp 589 16031
all 16032
all 16033
spec 172 51 2327
spec 16034 183 16035
spec 16026 127 16036
spec 16014 127 16037
spec 335 17 2327
mp 16004 16038 16039
mp 11688 16040 11731
mp 15971 16000 16041
mp 15953 15966 16042
mp 15946 15949 16043
mp 556 2327 16044
* 1 15939
+ 16046 142
* 16047 252
+ 16048 5
= 15941 16049
spec 15911 16047 2327
s 566
* 16052 15907
+ 464 16053
* 1 15907
+ 16055 464
* 16056 524
+ 16057 17
= 16054 16058
s 15107
* 14521 266
+ 16061 5
* 16060 16062
+ 266 16063
* 1 16062
+ 16065 266
* 16066 14522
+ 16067 5
= 16064 16068
all 16069
s 15130
* 14548 17
+ 16072 5
* 16071 16073
+ 17 16074
* 1 16073
+ 16076 17
* 16077 14549
+ 16078 5
= 16075 16079
all 16080
all 16081
spec 551 251 2327
spec 16082 142 16083
spec 16070 5 16084
spec 16059 1 16085
mp 16050 16051 16086
intro 16087
mp 15913 16045 16088
intro 16089
mp 15916 2327 16090
= 15185 15921
imp 16092 89
all 16093
imp 16094 89
* 13747 1
= 16096 5
imp 16097 89
all 16098
imp 16099 89
+ 785 5
= 16101 13784
imp 16102 89
all 16103
imp 16104 89
imp 16105 89
imp 13783 16106
imp 16107 89
imp 16100 16108
imp 13791 16109
+ 16061 127
* 15855 16111
= 184 13792
imp 16113 89
all 16114
imp 16115 89
+ 13797 17
= 818 16117
imp 16118 89
all 16119
imp 16120 89
imp 16121 89
imp 16116 16122
imp 16123 89
* 13792 1
= 16125 5
imp 16126 89
all 16127
imp 16128 89
+ 818 5
= 16130 16117
imp 16131 89
all 16132
imp 16133 89
imp 16134 89
imp 16116 16135
imp 16136 89
imp 16129 16137
imp 16124 16138
all 16139
= 184 14319
imp 16141 89
all 16142
imp 16143 89
+ 14324 17
= 1290 16145
imp 16146 89
all 16147
imp 16148 89
imp 16149 89
imp 16144 16150
imp 16151 89
* 14319 1
= 16153 5
imp 16154 89
all 16155
imp 16156 89
+ 1290 5
= 16158 16145
imp 16159 89
all 16160
imp 16161 89
imp 16162 89
imp 16144 16163
imp 16164 89
imp 16157 16165
imp 16152 16166
all 16167
all 16168
= 2097 558
imp 16170 89
all 16171
imp 16172 89
imp 16173 89
imp 556 16174
imp 16175 89
+ 2097 5
= 16177 558
imp 16178 89
all 16179
imp 16180 89
imp 16181 89
imp 556 16182
imp 16183 89
imp 570 16184
imp 16176 16185
all 16186
all 16187
all 16188
spec 584 266 2327
spec 16189 464 16190
spec 16169 5 16191
spec 16140 1 16192
spec 16110 16112 16193
mp 623 16194 2327
= 15185 15918
imp 16196 89
all 16197
imp 16198 89
* 884 614
s 16200
* 16201 142
s 16202
= 16096 16203
imp 16204 89
all 16205
imp 16206 89
* 16203 5
= 16096 16208
imp 16209 89
all 16210
imp 16211 89
imp 16207 16212
= 16125 17
imp 16214 89
all 16215
imp 16216 89
= 16125 69
imp 16218 89
all 16219
imp 16220 89
imp 16217 16221
all 16222
spec 364 15852 2327
spec 16223 15855 16224
spec 16213 16111 16225
* 6 614
s 16227
* 16228 1
= 16229 16203
imp 16230 89
all 16231
imp 16232 89
imp 2965 16233
spec 16234 5 2327
mp 607 16235 2327
mp 16199 16226 16236
mp 16095 16195 16237
intro 16238
intro 16239
gen 16240
gen 16241
mp 15933 16091 16242
intro 16243
mp 15936 15942 16244
intro 16245
mp 15904 2327 16246
intro 16247
gen 16248
mp 15863 15886 16249
intro 16250
dne 16251
intro 16252
intro 16253
intro 16254
gen 16255
gen 16256
gen 16257
gen 16258
mp 647 15850 16259
intro 16260
mp 556 2327 2327
intro 16262
intro 16263
mp 564 2327 16264
intro 16265
dne 16266
mp 556 2327 16267
mp 562 2327 2327
intro 16269
intro 16270
mp 564 2327 16271
intro 16272
dne 16273
= 11703 15887
imp 16275 89
all 16276
imp 16277 89
= 15107 17
imp 16279 89
all 16280
+ 14554 142
= 10843 16282
imp 16283 89
all 16284
imp 16285 89
* 8 14522
+ 16287 127
= 11703 16288
spec 16284 8 2327
* 18 14549
+ 16291 142
= 5391 16292
* 5 14522
+ 16294 127
= 1 614
refl 266
law 16297
subst 16296 266 16295 2327 16298
* 17 14549
+ 16300 142
+ 16301 1
= 16302 16292
* 14549 5
= 1 16304
refl 15107
law 16306
subst 16305 15107 17 2327 16307
subst 7717 17 15107 16308 7725
+ 16301 16304
= 16310 1
* 1 5496
* 5 5496
+ 1639 127
+ 16313 16314
+ 5 16315
+ 5973 16316
+ 16312 16317
+ 1 16318
= 1 16292
= 16292 1
+ 16313 1639
+ 5 16322
+ 5973 16323
+ 16312 16324
+ 1 16325
+ 16326 127
* 464 266
* 5 16328
* 17 16328
+ 16330 5155
+ 17 16331
+ 1010 16332
+ 16329 16333
+ 5 16334
+ 16335 142
= 16336 1
+ 16325 127
+ 1 16338
+ 16334 142
+ 5 16340
= 16341 8
= 16340 1
+ 16324 127
+ 16312 16344
+ 16333 142
+ 16329 16346
+ 16329 1
= 16347 16348
= 16346 1
+ 16323 127
+ 5973 16351
+ 16332 142
+ 1010 16353
= 16354 6056
= 16353 1
+ 16322 127
+ 5 16357
+ 16331 142
+ 17 16359
= 16360 25
+ 16331 1
+ 16330 6131
= 16362 16363
* 266 614
* 127 16365
+ 16366 5
+ 16367 1
+ 16366 8
= 16368 16369
all 16370
spec 23 16313 2327
spec 16371 1639 16372
spec 16364 127 16373
refl 16358
law 16375
subst 16361 16357 16315 16374 16376
+ 16332 1
+ 17 16362
= 16378 16379
+ 127 8
= 174 16381
all 16382
spec 23 5 2327
spec 16383 16322 16384
spec 16380 127 16385
subst 16356 16358 16316 16377 16386
refl 16352
law 16388
subst 16355 16351 16316 16387 16389
+ 16333 1
+ 1010 16378
= 16391 16392
+ 7038 5
+ 16394 1
+ 7038 8
= 16395 16396
all 16397
spec 23 5973 2327
spec 16398 16323 16399
spec 16393 127 16400
subst 16350 16352 16317 16390 16401
refl 16345
law 16403
subst 16349 16344 16317 16402 16404
+ 16334 1
+ 16329 16391
= 16406 16407
* 17 16365
+ 16409 5
+ 16410 1
+ 16409 8
= 16411 16412
all 16413
spec 23 16312 2327
spec 16414 16324 16415
spec 16408 127 16416
subst 16343 16345 16318 16405 16417
refl 16339
law 16419
subst 16342 16338 16318 16418 16420
+ 16335 1
+ 5 16406
= 16422 16423
spec 23 1 2327
spec 22 16325 16425
spec 16424 127 16426
subst 16337 16339 16319 16421 16427
= 16292 6071
= 16291 1
+ 5496 464
+ 51 16431
* 13 16432
+ 5 17
+ 16328 266
+ 51 16435
* 16434 16436
= 16437 1
+ 16312 5973
+ 1 16439
+ 16440 16323
+ 16329 1010
+ 5 16442
+ 16443 16332
= 16444 1
+ 16439 16323
+ 1 16446
+ 16442 16332
+ 5 16448
= 16449 8
+ 16442 1
+ 16329 6056
= 16451 16452
spec 16414 5973 16415
spec 16453 16323 16454
refl 16447
law 16456
subst 16450 16446 16325 16455 16457
+ 16443 1
+ 5 16451
= 16459 16460
spec 22 16439 16425
spec 16461 16323 16462
subst 16445 16447 16326 16458 16463
* 1 16432
* 5 16432
+ 16465 16466
* 5 16436
* 17 16436
+ 16468 16469
= 16470 1
+ 16440 16466
+ 16443 16469
= 16473 16459
= 16469 1
* 5 16431
+ 5484 16476
* 17 16435
+ 5842 16478
= 16479 1
+ 5 16476
+ 17 16478
= 16482 25
+ 16328 1
* 17 16484
+ 16330 70
= 16485 16486
* 127 8
+ 163 353
= 16488 16489
all 16490
spec 74 5 2327
spec 16491 5496 16492
spec 16487 464 16493
refl 16481
law 16495
subst 16483 16476 16322 16494 16496
+ 1 16478
= 16479 16498
refl 16477
law 16500
subst 16499 5484 5 5485 16501
subst 16480 16481 16323 16497 16502
* 17 231
+ 5842 70
= 16504 16505
spec 16491 51 16492
spec 16506 16431 16507
subst 16475 16477 16323 16503 16508
refl 16472
law 16510
subst 16474 16466 16323 16509 16511
+ 1 16469
= 16470 16513
= 16468 1
* 1 16431
+ 52 16516
* 5 16435
+ 5484 16518
= 16519 1
+ 1 16516
+ 5 16518
= 16522 8
* 5 16484
+ 16329 59
= 16524 16525
spec 74 1 2327
spec 73 5496 16527
spec 16526 464 16528
refl 16521
law 16530
subst 16523 16516 16439 16529 16531
+ 1 16518
= 16519 16533
spec 53 1 2327
refl 16517
law 16536
subst 16534 52 1 16535 16537
subst 16520 16521 16440 16532 16538
* 5 231
+ 5484 59
= 16540 16541
spec 73 51 16527
spec 16542 16431 16543
subst 16515 16517 16440 16539 16544
refl 16467
law 16546
subst 16514 16465 16440 16545 16547
subst 16471 16472 16441 16512 16548
* 16434 1
+ 59 70
= 16550 16551
spec 80 1 2327
spec 79 5 16553
spec 16552 16432 16554
subst 16438 16467 16441 16549 16555
subst 16438 16441 16326 16464 16556
* 13 14522
* 16434 14549
= 16559 16550
= 14549 1
+ 16431 51
+ 16435 51
= 16563 1
+ 51 464
+ 5496 16565
+ 16328 231
+ 51 16484
= 16567 16568
+ 16365 8
+ 16365 1
+ 5 16571
= 16570 16572
all 16573
spec 34 5496 2327
spec 16574 51 16575
spec 16569 464 16576
+ 5496 6699
+ 266 51
+ 16328 16579
= 16580 16484
spec 5332 51 5333
refl 16578
law 16583
subst 16581 6699 16565 16582 16584
+ 16435 1
+ 16328 5318
= 16586 16587
+ 16365 5
+ 16589 1
= 16590 16570
all 16591
spec 23 5496 2327
spec 16592 464 16593
spec 16588 51 16594
subst 16564 16578 16566 16585 16595
subst 16564 16566 16432 16577 16596
s 16431
= 1 16563
+ 16431 0
s 16600
+ 16435 0
s 16602
= 16603 208
add0 16431
law 16605
refl 16601
law 16607
subst 16604 16600 16431 16606 16608
addS 16431 0
law 16610
subst 16564 16601 16598 16609 16611
refl 16562
law 16613
subst 16599 16562 16598 16612 16614
= 14549 208
= 14548 1
* 6685 464
* 16565 266
= 16619 1
+ 464 5496
spec 5332 5496 5333
+ 15976 5496
+ 5364 16328
+ 1 16328
= 16624 16625
spec 56 464 2327
refl 16623
law 16628
subst 16626 15976 464 16627 16629
* 16565 1
+ 55 1111
= 16631 16632
spec 5381 142 5382
spec 16633 464 16634
subst 16620 16623 16621 16630 16635
subst 16620 16621 16431 16622 16636
= 14548 5966
= 658 1
= 1 6699
= 6699 1
+ 142 0
s 16642
= 6304 208
add0 142
law 16645
refl 16643
law 16647
subst 16644 16642 142 16646 16648
addS 142 0
law 16650
subst 16641 16643 656 16649 16651
refl 6697
law 16653
subst 16640 6697 656 16652 16654
subst 16639 6697 6685 6702 16655
refl 14521
law 16657
subst 16638 656 6685 16656 16658
subst 16617 16618 16431 16637 16659
refl 14522
law 16661
subst 16616 14521 16431 16660 16662
subst 16561 16598 16562 16615 16663
subst 16561 16562 16432 16597 16664
refl 16558
law 16666
subst 16560 14522 16432 16665 16667
= 16291 14554
spec 15832 1 15833
refl 16287
law 16671
subst 16669 8 13 16670 16672
subst 16430 16558 16433 16668 16673
subst 16430 16433 16326 16557 16674
refl 16288
law 16676
subst 16429 16287 16326 16675 16677
subst 16321 16327 16319 16428 16678
subst 16320 16288 16319 16679 16677
+ 16316 16440
+ 5155 142
+ 16330 16682
+ 17 16683
+ 16684 16443
= 16685 1
+ 5973 16315
+ 16312 16687
+ 1 16688
+ 5 16689
+ 1010 16683
+ 16329 16691
+ 5 16692
+ 17 16693
= 16694 1
+ 5 16688
+ 1 16696
+ 17 16692
+ 5 16698
= 16699 8
= 16698 1
+ 5 16687
+ 16312 16702
+ 17 16691
+ 16329 16704
= 16705 16348
+ 17 6056
+ 1010 25
= 16707 16708
+ 5 128
= 16381 16710
all 16711
spec 34 5 2327
spec 16712 5973 16713
spec 16709 16315 16714
refl 16703
law 16716
subst 16706 16702 16317 16715 16717
+ 17 16348
+ 16329 25
= 16719 16720
spec 16712 16312 16713
spec 16721 16687 16722
subst 16701 16703 16318 16718 16723
refl 16697
law 16725
subst 16700 16696 16318 16724 16726
spec 16712 1 16713
spec 32 16688 16728
subst 16695 16697 16319 16727 16729
+ 16315 16440
+ 5 16731
+ 16683 16443
+ 17 16733
= 16734 25
= 16733 1
+ 5973 16314
+ 16312 16737
+ 1 16738
+ 16313 16739
+ 1010 16682
+ 16329 16741
+ 5 16742
+ 16330 16743
= 16744 1
+ 16313 16738
+ 1 16746
+ 16330 16742
+ 5 16748
= 16749 8
= 16748 1
+ 16313 16737
+ 16312 16752
+ 16330 16741
+ 16329 16754
= 16755 16348
+ 16330 6056
+ 16330 1
+ 1010 16758
= 16757 16759
+ 16366 1
+ 5 16761
= 16369 16762
all 16763
spec 34 16313 2327
spec 16764 5973 16765
spec 16760 16314 16766
refl 16753
law 16768
subst 16756 16752 16687 16767 16769
+ 16330 16348
+ 16329 16758
= 16771 16772
spec 16764 16312 16765
spec 16773 16737 16774
subst 16751 16753 16688 16770 16775
refl 16747
law 16777
subst 16750 16746 16688 16776 16778
+ 16330 8
+ 5 16758
= 16780 16781
spec 16764 1 16765
spec 16782 16738 16783
subst 16745 16747 16689 16779 16784
+ 16314 16440
+ 16313 16786
+ 16682 16443
+ 16330 16788
= 16789 16758
= 16788 1
+ 16312 6016
+ 1 16792
+ 1639 16793
+ 16329 6018
+ 5 16795
+ 5155 16796
= 16797 1
+ 1639 16792
+ 1 16799
+ 5155 16795
+ 5 16801
= 16802 8
= 16801 1
+ 1639 6016
+ 16312 16805
+ 5155 6018
+ 16329 16807
= 16808 16348
+ 5155 6056
+ 1010 6131
= 16810 16811
+ 5309 8
+ 5 5342
= 16813 16814
all 16815
spec 34 1639 2327
spec 16816 5973 16817
spec 16812 127 16818
refl 16806
law 16820
subst 16809 16805 16737 16819 16821
+ 5155 16348
+ 16329 6131
= 16823 16824
spec 16816 16312 16817
spec 16825 6016 16826
subst 16804 16806 16738 16822 16827
refl 16800
law 16829
subst 16803 16799 16738 16828 16830
+ 5155 8
+ 5 6131
= 16832 16833
spec 16816 1 16817
spec 16834 16792 16835
subst 16798 16800 16739 16831 16836
+ 127 16440
+ 1639 16838
+ 142 16443
+ 5155 16840
= 16841 6131
= 16840 1
+ 127 16439
+ 1 16844
+ 142 16442
+ 5 16846
= 16847 8
= 16846 1
+ 16312 6070
+ 142 1010
+ 16329 16851
= 16852 16348
refl 16850
law 16854
subst 16853 6070 6016 6074 16855
+ 142 16348
+ 16329 143
= 16857 16858
spec 11850 16312 11851
spec 16859 5973 16860
subst 16849 16850 16792 16856 16861
refl 16845
law 16863
subst 16848 16844 16792 16862 16864
spec 11850 1 11851
spec 6692 16439 16866
subst 16843 16845 16793 16865 16867
refl 16839
law 16869
subst 16842 16838 16793 16868 16870
+ 16682 1
+ 5155 143
= 16872 16873
+ 5309 5
+ 16875 1
= 16876 16813
all 16877
spec 23 1639 2327
spec 16878 127 16879
spec 16874 16440 16880
subst 16791 16839 16794 16871 16881
subst 16791 16794 16739 16837 16882
refl 16787
law 16884
subst 16790 16786 16739 16883 16885
+ 16683 1
+ 16330 16872
= 16887 16888
spec 16371 16314 16372
spec 16889 16440 16890
subst 16736 16787 16740 16886 16891
subst 16736 16740 16689 16785 16892
refl 16732
law 16894
subst 16735 16731 16689 16893 16895
+ 16684 1
+ 17 16887
= 16897 16898
spec 16383 16315 16384
spec 16899 16440 16900
subst 16686 16732 16690 16896 16901
subst 16686 16690 16319 16730 16902
+ 16316 15107
+ 16684 16304
= 16905 16897
= 16304 1
* 16432 1
* 16436 5
= 16909 1
* 16431 1
+ 55 16911
* 16435 5
+ 232 16913
= 16914 1
+ 1 16911
+ 5 16913
= 16917 8
= 16913 1
* 5496 1
+ 16920 1111
* 16328 5
+ 16922 1056
= 16923 1
+ 16312 1111
+ 16329 1056
= 16926 16348
refl 16925
law 16928
subst 16927 1111 5973 5984 16929
+ 1 1056
= 16923 16931
= 16922 1
* 142 5973
* 464 1010
= 16935 1
* 3126 464
* 1639 1
* 5 1111
= 16938 16939
spec 85 142 5978
spec 16940 464 16941
* 2172 464
* 1109 266
= 16944 5966
= 1111 5973
spec 66 142 2327
spec 16946 1 16947
refl 16943
law 16949
subst 16945 2172 3126 16948 16950
= 1 16944
all 5991
spec 86 142 2327
spec 16953 1 16954
spec 6604 464 16955
subst 16952 16943 16934 16956 16950
subst 16936 16943 16937 16951 16957
subst 16936 16937 16312 16942 16958
* 142 1111
* 464 1056
= 16961 1111
refl 16960
law 16963
subst 16962 1111 5973 5984 16964
* 16328 1
* 464 1058
= 16966 16967
spec 16953 464 16954
spec 16968 1 16969
subst 16933 16960 16934 16965 16970
subst 16933 16934 16312 16959 16971
refl 16921
law 16973
subst 16932 16920 16312 16972 16974
subst 16924 16925 16439 16930 16975
* 16435 1
+ 16966 1058
= 16977 16978
* 16589 1
* 16365 1
+ 16981 59
= 16980 16982
all 16983
spec 80 5496 2327
spec 16984 464 16985
spec 16979 1 16986
subst 16919 16921 16439 16976 16987
refl 16916
law 16989
subst 16918 16911 16439 16988 16990
+ 1 16913
= 16914 16992
spec 56 1 2327
refl 16912
law 16995
subst 16993 55 1 16994 16996
subst 16915 16916 16440 16991 16997
* 16436 1
+ 55 16977
= 16999 17000
spec 5381 16431 5382
spec 17001 1 17002
subst 16910 16912 16440 16998 17003
= 16304 64
subst 17005 14522 16432 16665 16307
subst 16907 16908 16440 17004 17006
refl 16904
law 17008
subst 16906 15107 16440 17007 17009
+ 1 16304
= 16310 17011
= 16301 1
= 16301 6071
= 16300 1
= 16300 70
refl 16294
law 17017
subst 17016 14522 16432 16665 17018
subst 17015 16466 16323 16509 17019
refl 16295
law 17021
subst 17014 16294 16323 17020 17022
subst 17013 16351 16316 16387 17023
+ 16295 15107
refl 17025
law 17026
subst 17012 16295 16316 17024 17027
subst 16311 16904 16681 17010 17028
subst 16311 16681 16319 16903 17029
subst 16311 16319 16288 16680 17030
subst 16303 15107 17 16309 17031
subst 16293 16295 266 16299 17032
mp 16289 16290 17033
intro 17034
mp 16286 2327 17035
intro 17036
gen 17037
mp 16281 2327 17038
intro 17039
dne 17040
mp 16278 2327 17041
intro 17042
gen 17043
mp 561 16274 17044
intro 17045
dne 17046
mp 575 16268 17047
intro 17048
intro 17049
intro 17050
gen 17051
gen 17052
gen 17053
gen 17054
gen 17055
mp 585 16261 17056
intro 17057
+ 6300 17
* 761 17059
+ 127 17060
= 17061 1
* 1 3116
* 1 1908
* 127 127
* 17 17065
* 1 17066
+ 17 1908
+ 5 17068
+ 17067 17069
+ 17064 17070
+ 17063 17071
+ 64 17072
* 5 17059
+ 17074 127
* 17075 656
+ 17076 17
= 1 17077
= 17077 1
+ 17067 17068
+ 17064 17080
+ 17063 17081
+ 64 17082
+ 17083 5
* 5 1906
* 5 5904
* 142 142
* 127 17087
* 5 17088
+ 127 5904
+ 17089 17090
+ 17086 17091
+ 17085 17092
+ 5495 17093
+ 17094 17
= 17095 1
+ 17082 5
+ 64 17097
+ 17093 17
+ 5495 17099
+ 5495 1
= 17100 17101
= 17099 1
+ 17081 5
+ 17063 17104
+ 17092 17
+ 17085 17106
+ 17085 1
= 17107 17108
= 17106 1
+ 17080 5
+ 17064 17111
+ 17091 17
+ 17086 17113
+ 17086 1
= 17114 17115
= 17113 1
+ 17068 5
+ 17067 17118
+ 17090 17
+ 17089 17120
+ 17089 1
= 17121 17122
= 17120 1
+ 5 1908
+ 17 17125
+ 127 25
+ 17 128
= 17127 17128
spec 6693 5 6694
spec 17129 1908 17130
+ 1908 5
+ 17 17132
+ 5904 17
+ 127 17134
= 17135 128
spec 5954 5 5955
refl 17133
law 17138
subst 17136 17132 17125 17137 17139
+ 17090 1
+ 127 5952
= 17141 17142
spec 6712 1908 6713
spec 17143 5 17144
subst 17124 17133 17126 17140 17145
subst 17124 17126 17069 17131 17146
refl 17119
law 17148
subst 17123 17118 17069 17147 17149
+ 17091 1
+ 17089 17141
= 17151 17152
* 464 464
* 142 17154
* 17 17155
+ 17156 5
+ 17157 1
+ 17156 8
= 17158 17159
all 17160
spec 23 17067 2327
spec 17161 17068 17162
spec 17153 5 17163
subst 17117 17119 17070 17150 17164
refl 17112
law 17166
subst 17116 17111 17070 17165 17167
+ 17092 1
+ 17086 17151
= 17169 17170
* 17 5496
+ 17172 5
+ 17173 1
+ 17172 8
= 17174 17175
all 17176
spec 23 17064 2327
spec 17177 17080 17178
spec 17171 5 17179
subst 17110 17112 17071 17168 17180
refl 17105
law 17182
subst 17109 17104 17071 17181 17183
+ 17093 1
+ 17085 17169
= 17185 17186
* 17 1674
+ 17188 5
+ 17189 1
+ 17188 8
= 17190 17191
all 17192
spec 23 17063 2327
spec 17193 17081 17194
spec 17187 5 17195
subst 17103 17105 17072 17184 17196
refl 17098
law 17198
subst 17102 17097 17072 17197 17199
+ 17094 1
+ 5495 17185
= 17201 17202
+ 17132 1
+ 1908 8
= 17204 17205
all 17206
spec 23 64 2327
spec 17207 17082 17208
spec 17203 5 17209
subst 17096 17098 17073 17200 17210
= 17077 42
= 17076 1
+ 17064 17
+ 64 17214
* 17215 5357
+ 17086 127
+ 5495 17217
* 17218 6685
= 17219 1
+ 64 17063
+ 17221 17081
+ 5495 17085
+ 17223 1
+ 5495 17108
= 17224 17225
spec 17207 17063 17208
spec 17226 17081 17227
* 64 5357
* 17214 5357
+ 17229 17230
* 5495 6685
* 17217 6685
+ 17232 17233
= 17234 1
+ 17221 17230
+ 17223 17233
= 17237 17224
= 17233 1
+ 17064 17067
+ 17240 17068
+ 17086 17089
+ 17242 1
+ 17086 17122
= 17243 17244
spec 17177 17067 17178
spec 17245 17068 17246
* 17064 5357
* 17 5357
+ 17248 17249
* 17086 6685
* 127 6685
+ 17251 17252
= 17253 1
+ 17240 17249
+ 17242 17252
= 17256 17243
= 17252 1
+ 5842 1908
* 127 51
+ 17260 5904
= 17261 5953
spec 53 17 2327
refl 17259
law 17264
subst 17262 5842 17 17263 17265
* 127 231
+ 17260 353
= 17267 17268
spec 6063 51 6064
spec 17269 127 17270
subst 17258 17259 17068 17266 17271
refl 17255
law 17273
subst 17257 17249 17068 17272 17274
+ 1 17252
= 17253 17276
= 17251 1
* 17064 51
* 17064 127
+ 17279 17280
* 17086 51
* 17086 142
+ 17282 17283
= 17284 1
+ 17064 17280
+ 17086 17283
= 17287 17115
= 17283 1
* 1908 127
* 1 17290
* 5904 142
* 5 17292
= 17293 59
* 5904 1
* 127 2172
= 17295 17296
spec 6046 127 6047
spec 17297 127 17298
refl 17291
law 17300
subst 17294 17290 17066 17299 17301
* 17086 1
* 5 17295
= 17303 17304
spec 85 1908 5978
spec 17305 127 17306
subst 17289 17291 17067 17302 17307
refl 17286
law 17309
subst 17288 17280 17067 17308 17310
+ 1 17283
= 17284 17312
spec 53 17064 2327
refl 17281
law 17315
subst 17313 17279 17064 17314 17316
subst 17285 17286 17240 17311 17317
* 17086 231
+ 17282 17303
= 17319 17320
* 17172 8
* 17172 5
* 17172 1
+ 17323 17324
= 17322 17325
all 17326
spec 74 17064 2327
spec 17327 51 17328
spec 17321 127 17329
subst 17278 17281 17240 17318 17330
refl 17250
law 17332
subst 17277 17248 17240 17331 17333
subst 17254 17255 17241 17275 17334
* 17217 1
+ 17303 353
= 17336 17337
* 17173 1
+ 17324 59
= 17339 17340
all 17341
spec 80 17064 2327
spec 17342 17 17343
spec 17338 5357 17344
subst 17239 17250 17241 17335 17345
subst 17239 17241 17081 17247 17346
refl 17236
law 17348
subst 17238 17230 17081 17347 17349
+ 1 17233
= 17234 17351
= 17232 1
* 64 51
* 64 127
+ 17354 17355
* 5495 51
* 5495 142
+ 17357 17358
= 17359 1
+ 64 17355
+ 5495 17358
= 17362 17101
* 5495 1
* 5 70
= 17364 17365
spec 85 5 5978
spec 17366 127 17367
refl 17361
law 17369
subst 17363 17355 17063 17368 17370
+ 1 17358
= 17359 17372
spec 53 64 2327
refl 17356
law 17375
subst 17373 17354 64 17374 17376
subst 17360 17361 17221 17371 17377
* 5495 231
+ 17357 17364
= 17379 17380
* 1908 8
* 1908 5
+ 17383 6105
= 17382 17384
all 17385
spec 74 64 2327
spec 17386 51 17387
spec 17381 127 17388
subst 17353 17356 17221 17378 17389
refl 17231
law 17391
subst 17352 17229 17221 17390 17392
subst 17235 17236 17222 17350 17393
* 17218 1
+ 17364 17336
= 17395 17396
* 17132 1
+ 6105 59
= 17398 17399
all 17400
spec 80 64 2327
spec 17401 17214 17402
spec 17397 5357 17403
subst 17220 17231 17222 17394 17404
subst 17220 17222 17083 17228 17405
* 17215 398
* 17218 656
= 17408 17395
= 656 1
= 1 6697
= 6697 1
= 16643 208
refl 5400
law 17414
subst 17413 4456 127 4458 17415
addS 127 0
law 17417
subst 17412 5400 398 17416 17418
refl 5395
law 17420
subst 17411 5395 398 17419 17421
subst 17410 5395 5357 11869 17422
refl 17407
law 17424
subst 17409 398 5357 17423 17425
* 1 656
= 17076 17427
= 17075 1
+ 64 17064
+ 17430 17
+ 5495 17086
+ 17432 1
+ 5495 17115
= 17433 17434
spec 17207 17064 17208
spec 17435 17 17436
= 17075 5391
= 17074 1
* 1 17125
* 5 25
+ 5495 59
= 17441 17442
spec 73 5 16527
spec 17443 1908 17444
= 17074 59
= 17059 1
= 17059 42
spec 3127 17 3128
refl 541
law 17450
subst 17448 448 1908 17449 17451
subst 17447 17132 17125 17137 17452
refl 544
law 17454
subst 17446 541 17125 17453 17455
subst 17439 17440 17430 17445 17456
refl 545
law 17458
subst 17438 544 17430 17457 17459
subst 17429 17431 17215 17437 17460
refl 546
law 17462
subst 17428 545 17215 17461 17463
subst 17213 17407 17216 17426 17464
subst 17213 17216 17083 17406 17465
refl 547
law 17467
subst 17212 546 17083 17466 17468
subst 17079 17084 17073 17211 17469
subst 17078 547 17073 17470 17468
+ 17067 17125
+ 17064 17472
+ 17063 17473
+ 64 17474
+ 17 17475
+ 17 5904
+ 17089 17477
+ 17086 17478
+ 17085 17479
+ 5495 17480
+ 127 17481
= 17482 1
+ 17 17474
+ 64 17484
+ 127 17480
+ 5495 17486
= 17487 17101
= 17486 1
+ 17 17473
+ 17063 17490
+ 127 17479
+ 17085 17492
= 17493 17108
= 17492 1
+ 17 17472
+ 17064 17496
+ 127 17478
+ 17086 17498
= 17499 17115
= 17498 1
+ 17067 17126
+ 127 17477
+ 17089 17503
= 17504 17122
refl 17502
law 17506
subst 17505 17126 17069 17131 17507
+ 127 17122
+ 17089 128
= 17509 17510
spec 6693 17067 6694
spec 17511 17125 17512
subst 17501 17502 17070 17508 17513
refl 17497
law 17515
subst 17500 17496 17070 17514 17516
+ 127 17115
+ 17086 128
= 17518 17519
spec 6693 17064 6694
spec 17520 17472 17521
subst 17495 17497 17071 17517 17522
refl 17491
law 17524
subst 17494 17490 17071 17523 17525
+ 127 17108
+ 17085 128
= 17527 17528
spec 6693 17063 6694
spec 17529 17473 17530
subst 17489 17491 17072 17526 17531
refl 17485
law 17533
subst 17488 17484 17072 17532 17534
+ 127 17101
+ 5495 128
= 17536 17537
spec 6693 64 6694
spec 17538 17474 17539
subst 17483 17485 17073 17535 17540
= 17061 128
= 17060 1
+ 1 1768
+ 51 17544
* 17545 17125
+ 5 6590
+ 51 17547
* 17548 17477
= 17549 1
+ 17063 17240
+ 64 17551
+ 17125 17552
+ 17085 17242
+ 5495 17554
+ 17477 17555
= 17556 1
+ 17067 1908
+ 17064 17558
+ 17063 17559
+ 64 17560
+ 5 17561
+ 17089 5904
+ 17086 17563
+ 17085 17564
+ 5495 17565
+ 17 17566
= 17567 1
+ 5 17560
+ 64 17569
+ 17 17565
+ 5495 17571
= 17572 17101
= 17571 1
+ 5 17559
+ 17063 17575
+ 17 17564
+ 17085 17577
= 17578 17108
= 17577 1
+ 5 17558
+ 17064 17581
+ 17 17563
+ 17086 17583
= 17584 17115
+ 17 17122
+ 17089 25
= 17586 17587
spec 16712 17067 16713
spec 17588 1908 17589
refl 17582
law 17591
subst 17585 17581 17472 17590 17592
+ 17 17115
+ 17086 25
= 17594 17595
spec 16712 17064 16713
spec 17596 17558 17597
subst 17580 17582 17473 17593 17598
refl 17576
law 17600
subst 17579 17575 17473 17599 17601
+ 17 17108
+ 17085 25
= 17603 17604
spec 16712 17063 16713
spec 17605 17559 17606
subst 17574 17576 17474 17602 17607
refl 17570
law 17609
subst 17573 17569 17474 17608 17610
+ 17 17101
+ 5495 25
= 17612 17613
spec 16712 64 16713
spec 17614 17560 17615
subst 17568 17570 17475 17611 17616
+ 1908 17552
+ 5 17618
+ 5904 17555
+ 17 17620
= 17621 25
= 17620 1
+ 1908 17551
+ 64 17624
+ 5904 17554
+ 5495 17626
= 17627 17101
= 17626 1
+ 1908 17240
+ 17063 17630
+ 5904 17242
+ 17085 17632
= 17633 17108
= 17632 1
+ 1908 17067
+ 17064 17636
+ 5904 17089
+ 17086 17638
= 17639 17115
spec 5954 17067 5955
refl 17637
law 17642
subst 17640 17636 17558 17641 17643
+ 5904 17115
+ 17086 5952
= 17645 17646
+ 5496 8
+ 5496 1
+ 5 17649
= 17648 17650
all 17651
spec 34 1908 2327
spec 17652 17064 17653
spec 17647 17067 17654
subst 17635 17637 17559 17644 17655
refl 17631
law 17657
subst 17634 17630 17559 17656 17658
+ 5904 17108
+ 17085 5952
= 17660 17661
spec 17652 17063 17653
spec 17662 17240 17663
subst 17629 17631 17560 17659 17664
refl 17625
law 17666
subst 17628 17624 17560 17665 17667
+ 5904 17101
+ 5495 5952
= 17669 17670
spec 17652 64 17653
spec 17671 17551 17672
subst 17623 17625 17561 17668 17673
refl 17619
law 17675
subst 17622 17618 17561 17674 17676
+ 17477 1
+ 17 5952
= 17678 17679
spec 16383 1908 16384
spec 17680 17552 17681
subst 17557 17619 17562 17677 17682
subst 17557 17562 17475 17617 17683
* 51 17125
* 17544 17125
+ 17685 17686
* 51 17477
* 17547 17477
+ 17688 17689
= 17690 1
+ 17125 17686
+ 17477 17689
= 17693 17678
= 17689 1
+ 17063 17067
+ 17430 17696
+ 17085 17089
+ 17432 17698
= 17699 1
+ 17064 17696
+ 64 17701
+ 17086 17698
+ 5495 17703
= 17704 17101
+ 17086 17108
+ 17085 17115
= 17706 17707
+ 17172 1
+ 5 17709
= 17175 17710
all 17711
spec 34 17064 2327
spec 17712 17063 17713
spec 17708 17067 17714
refl 17702
law 17716
subst 17705 17701 17551 17715 17717
spec 17435 17696 17436
subst 17700 17702 17552 17718 17719
* 1768 17125
+ 17440 17721
* 5 17477
* 6590 17477
+ 17723 17724
= 17725 1
+ 17430 17721
+ 17432 17724
= 17728 17433
= 17724 1
* 1768 5
* 1768 1908
+ 17731 17732
* 6590 17
* 6590 5904
+ 17734 17735
= 17736 1
+ 17063 17732
+ 17085 17735
= 17739 17108
= 17735 1
* 127 1908
* 1 17742
* 142 5904
* 5 17744
= 17745 59
= 17744 1
* 448 127
* 6300 142
= 17749 3126
refl 17748
law 17751
subst 17750 448 1908 17449 17752
= 1 17749
* 6300 1
* 142 353
= 17755 17756
spec 6605 17 6606
spec 17757 127 17758
subst 17754 17748 17742 17759 17752
subst 17747 17748 17290 17753 17760
subst 17747 17290 17066 17299 17761
refl 17743
law 17763
subst 17746 17742 17066 17762 17764
spec 6593 1908 6594
subst 17741 17743 17067 17765 17766
refl 17738
law 17768
subst 17740 17732 17067 17767 17769
+ 1 17735
= 17736 17771
= 17734 1
* 1 163
* 5 161
= 17775 59
refl 17774
law 17777
subst 17776 163 3116 3129 17778
spec 6593 5 6594
subst 17773 17774 17063 17779 17780
refl 17733
law 17782
subst 17772 17731 17063 17781 17783
subst 17737 17738 17696 17770 17784
* 6590 25
+ 17734 6591
= 17786 17787
* 5840 8
* 5840 5
* 5840 1
+ 17790 17791
= 17789 17792
all 17793
spec 74 1768 2327
spec 17794 5 17795
spec 17788 1908 17796
subst 17730 17733 17696 17785 17797
refl 17727
law 17799
subst 17729 17721 17696 17798 17800
+ 1 17724
= 17725 17802
refl 17722
law 17804
subst 17803 17440 17430 17445 17805
subst 17726 17727 17697 17801 17806
* 17547 1
+ 59 6591
= 17808 17809
spec 79 1768 16553
spec 17810 17125 17811
subst 17695 17722 17697 17807 17812
subst 17695 17697 17552 17720 17813
refl 17692
law 17815
subst 17694 17686 17552 17814 17816
+ 1 17689
= 17690 17818
= 17688 1
* 51 1908
+ 232 17821
* 51 5904
+ 7949 17823
= 17824 1
+ 5 17821
+ 17 17823
= 17827 25
spec 56 1908 2327
refl 17826
law 17830
subst 17828 17821 1908 17829 17831
+ 1 17823
= 17824 17833
spec 56 5 2327
refl 17822
law 17836
subst 17834 232 5 17835 17837
subst 17825 17826 17125 17832 17838
* 51 25
+ 7949 55
= 17840 17841
* 51 8
+ 232 55
= 17843 17844
all 17845
spec 74 51 2327
spec 17846 5 17847
spec 17842 1908 17848
subst 17820 17822 17125 17839 17849
refl 17687
law 17851
subst 17819 17685 17125 17850 17852
subst 17691 17692 17553 17817 17853
* 17548 1
+ 55 17808
= 17855 17856
spec 5381 17544 5382
spec 17857 17125 17858
subst 17550 17687 17553 17854 17859
subst 17550 17553 17475 17684 17860
* 17545 541
* 17548 17059
= 17863 17855
refl 17862
law 17865
subst 17864 541 17125 17453 17866
* 1 17059
= 17060 17868
= 761 1
+ 17544 51
+ 17547 51
= 17872 1
+ 51 1768
+ 1 17874
+ 5 231
+ 51 8
= 17876 17877
spec 34 1 2327
spec 33 51 17879
spec 17878 1768 17880
+ 1768 51
+ 1 17882
+ 6590 51
+ 5 17884
= 17885 8
+ 6590 1
+ 1 6590
= 17887 17888
spec 15 1768 2327
spec 17889 51 17890
refl 17883
law 17892
subst 17886 17882 17874 17891 17893
+ 17547 1
+ 5 17887
= 17895 17896
spec 22 1768 16425
spec 17897 51 17898
subst 17873 17883 17875 17894 17899
subst 17873 17875 17545 17881 17900
s 17544
= 1 17872
+ 17544 0
s 17904
+ 17547 0
s 17906
= 17907 208
add0 17544
law 17909
refl 17905
law 17911
subst 17908 17904 17544 17910 17912
addS 17544 0
law 17914
subst 17873 17905 17902 17913 17915
refl 17871
law 17917
subst 17903 17871 17902 17916 17918
= 761 208
= 663 1
* 6685 5
= 17922 1
+ 232 2170
= 17924 1
+ 1 353
+ 5 2170
= 17927 8
refl 17926
law 17929
subst 17928 353 1768 6597 17930
+ 1 2170
= 17924 17932
refl 5375
law 17934
subst 17933 55 1 16994 17935
subst 17925 17926 17544 17931 17936
* 6685 1
+ 55 2172
= 17938 17939
spec 5381 127 5382
spec 17940 1 17941
subst 17923 5375 17544 17937 17942
= 663 64
refl 403
law 17945
subst 17944 398 5357 17423 17946
subst 17921 5374 17544 17943 17947
refl 540
law 17949
subst 17920 403 17544 17948 17950
subst 17870 17902 17871 17919 17951
subst 17870 17871 17545 17901 17952
refl 542
law 17954
subst 17869 540 17545 17953 17955
subst 17543 17862 17546 17867 17956
subst 17543 17546 17475 17861 17957
refl 543
law 17959
subst 17542 542 17475 17958 17960
subst 17062 17476 17073 17541 17961
subst 17062 17073 547 17471 17962
gen 17963
gen 17964
gen 17965
gen 17966
mp 552 17058 17967
intro 17968
imp 519 15859
all 17970
imp 17971 89
all 17972
imp 17973 89
imp 219 17974
all 17975
spec 17975 1 2327
mp 107 17977 12894
intro 17978
imp 402 15859
all 17980
imp 17981 89
all 17982
imp 17983 89
imp 479 17984
imp 17975 17985
all 17986
= 7 0
imp 17988 89
all 17989
imp 17990 89
imp 17991 530
all 17992
imp 17993 89
all 17994
imp 17995 89
imp 112 17996
ind 17975
* 6 127
s 17999
* 18000 1
* 252 0
s 18002
= 18001 18003
imp 18004 89
all 18005
imp 18006 89
imp 17991 18007
all 18008
spec 17994 0 2327
imp 112 201
imp 250 18011
spec 2831 0 2832
spec 18012 1 18013
mp 17991 18014 2327
mp 112 18015 2863
mp 195 2813 18016
intro 18017
dne 18018
intro 18019
gen 18020
mp 18009 18010 18021
intro 18022
intro 18023
mp 17997 17998 18024
spec 15067 5 15068
mp 117 18026 11772
mp 479 18027 2327
mp 219 2327 18028
* 14549 17
s 18030
= 15869 18031
imp 18032 89
all 18033
imp 18034 89
imp 9700 18035
all 18036
imp 18037 89
all 18038
imp 18039 89
* 484 5
= 18041 16060
imp 18042 89
all 18043
imp 18044 89
imp 18045 89
all 18046
= 128 127
imp 18048 89
all 18049
imp 18050 89
* 609 5
= 18052 16071
imp 18053 89
all 18054
imp 18055 89
imp 18056 89
all 18057
imp 18058 89
imp 2274 18059
imp 11688 18060
imp 14547 18061
imp 2377 18062
imp 14152 964
imp 344 18064
all 18065
* 780 5
s 16096
= 18067 18068
imp 18069 89
all 18070
imp 18071 89
imp 18072 89
all 18073
imp 18074 89
imp 479 18075
imp 14674 18076
imp 18066 18077
imp 14593 18078
all 18079
= 231 614
imp 18081 89
all 18082
imp 18083 89
imp 463 856
imp 344 18085
all 18086
* 813 5
* 13866 1
s 18089
= 18088 18090
imp 18091 89
all 18092
imp 18093 89
imp 18094 89
all 18095
imp 18096 89
imp 479 18097
imp 475 18098
imp 18087 18099
imp 18084 18100
all 18101
all 18102
spec 500 127 2327
spec 18103 17 18104
spec 18080 17 18105
spec 18063 5 18106
mp 459 18107 2327
mp 471 18108 2327
spec 107 17 2327
mp 18051 18109 18110
mp 835 18111 2327
* 16201 17
s 18113
= 16229 18114
imp 18115 89
all 18116
imp 18117 89
imp 9715 18118
all 18119
imp 18120 89
all 18121
imp 18122 89
= 7 884
imp 18124 89
all 18125
imp 18126 89
* 14817 1
* 14848 17
s 18129
= 18128 18130
imp 18131 89
all 18132
imp 18133 89
imp 18127 18134
all 18135
imp 18136 89
all 18137
imp 18138 89
* 142 18114
+ 18140 17
* 16201 18141
s 18142
= 16229 18143
imp 18144 89
all 18145
imp 18146 89
imp 9715 18147
all 18148
* 17 16060
+ 18150 1
spec 18137 18151 2327
* 813 1
= 18153 5
imp 18154 89
all 18155
imp 18156 89
s 16304
* 15918 18158
* 127 18158
+ 18160 5
* 14549 18161
s 18162
= 1 18143
* 16201 1
s 18165
* 142 18166
+ 18167 1
* 16201 18168
s 18169
* 16203 18166
= 18170 18171
* 14848 1
s 18173
* 5 18174
+ 18175 1
* 14848 18176
s 18177
* 14848 5
s 18179
* 18180 18174
= 18178 18181
all 18182
spec 511 14549 2327
spec 18183 127 18184
spec 18172 5 18185
refl 18163
law 18187
subst 18164 18163 18159 18186 18188
= 1 142
imp 18190 89
* 16203 18114
= 16229 18192
imp 18193 89
all 18194
imp 18195 89
* 14848 464
s 18197
= 18153 18198
imp 18199 89
all 18200
imp 18201 89
* 18198 5
= 18153 18203
imp 18204 89
all 18205
imp 18206 89
imp 18202 18207
= 16153 17
imp 18209 89
all 18210
imp 18211 89
= 16153 69
imp 18213 89
all 18214
imp 18215 89
imp 18212 18216
all 18217
* 208 266
s 18219
spec 364 18220 2327
spec 18218 15918 18221
spec 18208 18158 18222
= 18128 18198
imp 18224 89
all 18225
imp 18226 89
imp 2965 18227
spec 18228 1 2327
spec 224 142 15809
spec 367 1 2327
spec 366 142 18231
mp 9715 18232 2327
mp 14012 18230 18233
mp 18191 18234 2327
mp 2908 18229 18235
mp 16233 18223 18236
mp 18196 2327 18237
intro 18238
* 14848 127
s 18240
* 18198 18241
= 18128 18242
imp 18243 89
all 18244
imp 18245 89
subst 1274 1 142 2327 2768
* 884 785
s 18248
* 18249 1
= 18250 5
imp 18251 89
all 18252
imp 18253 89
* 18158 15918
= 1 18192
* 16203 1
* 1 16203
= 18257 18258
spec 66 15918 2327
spec 18259 18158 18260
refl 18159
law 18262
subst 18256 18159 18255 18261 18263
* 13836 1
= 18265 18114
imp 18266 89
all 18267
imp 18268 89
= 18250 18241
imp 18270 89
all 18271
imp 18272 89
* 18241 5
= 18250 18274
imp 18275 89
all 18276
imp 18277 89
imp 18273 18278
* 1236 818
s 18280
* 18281 1
= 18282 17
imp 18283 89
all 18284
imp 18285 89
= 18282 69
imp 18287 89
all 18288
imp 18289 89
imp 18286 18290
all 18291
spec 364 13807 2327
spec 18292 18158 18293
spec 18279 15918 18294
* 13807 17
= 18296 18158
spec 18267 17 2327
mp 18297 18298 2327
intro 18299
mp 18269 18295 18300
subst 18254 18255 18159 18264 18301
subst 18246 142 1 18247 18302
mp 18196 2327 18303
intro 18304
mp 18191 18239 18305
intro 18306
dne 18307
subst 18157 18159 18163 18189 18308
intro 18309
gen 18310
mp 18149 18152 18311
intro 18312
mp 18139 2327 18313
intro 18314
gen 18315
mp 18044 2327 18316
intro 18317
dne 18318
mp 18123 2327 18319
intro 18320
gen 18321
mp 18047 18112 18322
intro 18323
dne 18324
mp 18040 2327 18325
intro 18326
gen 18327
mp 17973 18029 18328
intro 18329
dne 18330
intro 18331
intro 18332
gen 18333
mp 17987 18025 18334
mp 17976 17979 18335
intro 18336
intro 18337
gen 18338
gen 18339
mp 539 17969 18340
intro 18341
s 163
* 17 18343
+ 18344 5
* 127 18345
s 18346
= 18347 1
* 17 17
* 5 18349
* 1 18350
+ 5959 5495
+ 18351 18352
+ 51 18353
s 448
* 18355 18343
= 1 18356
= 18356 1
+ 51 5495
+ 51 5959
* 18359 18360
+ 51 1908
+ 51 3116
* 18362 18363
= 18364 1
+ 18351 5495
+ 18360 18366
* 5 17066
+ 18368 1908
+ 18363 18369
= 18370 1
+ 5959 18366
+ 51 18372
+ 3116 18369
+ 51 18374
= 18375 231
+ 18368 1
+ 3116 18377
+ 3116 1
+ 18368 18379
= 18378 18380
+ 1906 8
+ 1906 1
+ 5 18383
= 18382 18384
all 18385
spec 34 5959 2327
spec 18386 18351 18387
spec 18381 5495 18388
refl 18373
law 18390
subst 18376 18372 18353 18389 18391
+ 18363 1
+ 51 18379
= 18393 18394
+ 5377 1
= 18396 17877
all 18397
spec 23 51 2327
spec 18398 5959 18399
spec 18395 18366 18400
subst 18371 18373 18354 18392 18401
* 51 18360
* 5495 18360
+ 18403 18404
* 51 18363
* 1908 18363
+ 18406 18407
= 18408 1
+ 18360 18404
+ 18363 18407
= 18411 18393
= 18407 1
+ 5495 18351
+ 1908 1
+ 1 1908
= 18415 18416
spec 15 5495 2327
spec 18417 18351 18418
* 5495 5959
+ 17357 18420
* 1908 51
* 1908 3116
+ 18422 18423
= 18424 1
+ 5495 18420
+ 1908 18423
= 18427 18415
= 18423 1
* 1 18349
* 5 18430
* 5 17065
* 17 18432
= 18433 1
* 64 18349
spec 17366 18349 17367
* 59 18349
* 69 17065
* 1 17065
= 18438 18439
= 70 5959
spec 66 5 2327
spec 18441 1 18442
refl 18437
law 18444
subst 18440 59 64 18443 18445
= 1 18438
spec 6108 1 6109
spec 84 18349 18448
subst 18447 18437 18431 18449 18445
subst 18434 18437 18435 18446 18450
subst 18434 18435 18351 18436 18451
* 17 5959
* 5 18453
* 127 3116
* 17 18455
= 18456 70
= 18455 1
* 5959 17
spec 6030 17 6031
* 70 17
* 163 127
= 18462 1768
refl 18461
law 18464
subst 18463 70 5959 6006 18465
= 1 18462
spec 6042 17 6048
subst 18467 18461 18453 18468 18465
subst 18458 18461 18459 18466 18469
subst 18458 18459 18430 18460 18470
refl 18454
law 18472
subst 18457 18453 18430 18471 18473
spec 6107 5959 6110
subst 18429 18454 18431 18474 18475
subst 18429 18431 18351 18452 18476
refl 18426
law 18478
subst 18428 18420 18351 18477 18479
+ 1 18423
= 18424 18481
spec 53 5495 2327
refl 18421
law 18484
subst 18482 17357 5495 18483 18485
subst 18425 18426 18414 18480 18486
* 1908 231
+ 18422 6105
= 18488 18489
* 5904 8
* 5904 5
+ 18492 17295
= 18491 18493
all 18494
spec 74 5495 2327
spec 18495 51 18496
spec 18490 5959 18497
subst 18413 18421 18414 18487 18498
subst 18413 18414 18366 18419 18499
refl 18410
law 18501
subst 18412 18404 18366 18500 18502
+ 1 18407
= 18408 18504
= 18406 1
* 51 5959
+ 9490 18507
* 51 3116
+ 9490 18509
= 18510 1
+ 51 18507
+ 51 18509
= 18513 231
spec 56 5959 2327
refl 18512
law 18516
subst 18514 18507 5959 18515 18517
+ 1 18509
= 18510 18519
refl 18508
law 18521
subst 18520 9490 51 9572 18522
subst 18511 18512 18360 18518 18523
* 51 231
+ 9490 55
= 18525 18526
spec 17846 51 17847
spec 18527 5959 18528
subst 18506 18508 18360 18524 18529
refl 18405
law 18531
subst 18505 18403 18360 18530 18532
subst 18409 18410 18367 18503 18533
* 18362 1
+ 55 6105
= 18535 18536
spec 5381 5495 5382
spec 18537 18360 18538
subst 18365 18405 18367 18534 18539
subst 18365 18367 18354 18402 18540
* 18359 502
* 18362 18343
= 18543 18535
= 18343 1
+ 5959 51
+ 1 3116
= 18379 18547
spec 15 5959 2327
spec 18548 51 18549
s 5959
+ 3116 51
= 1 18552
= 18552 1
+ 5959 0
s 18555
s 3121
= 18557 208
add0 5959
law 18559
refl 18556
law 18561
subst 18558 18555 5959 18560 18562
addS 5959 0
law 18564
subst 18554 18556 18551 18563 18565
refl 18546
law 18567
subst 18553 18546 18551 18566 18568
= 18343 208
refl 502
law 18571
subst 18570 70 5959 6006 18572
subst 18545 18551 18546 18569 18573
subst 18545 18546 18360 18550 18574
refl 18542
law 18576
subst 18544 502 18360 18575 18577
* 1 18343
= 18356 18579
= 18355 1
+ 5495 51
spec 18417 51 18418
s 5495
+ 1908 51
= 1 18585
= 18585 1
+ 5495 0
s 18588
+ 1908 0
s 18590
= 18591 208
add0 5495
law 18593
refl 18589
law 18595
subst 18592 18588 5495 18594 18596
addS 5495 0
law 18598
subst 18587 18589 18584 18597 18599
refl 18582
law 18601
subst 18586 18582 18584 18600 18602
= 18355 208
refl 507
law 18605
subst 18604 69 5495 6115 18606
subst 18581 18584 18582 18603 18607
subst 18581 18582 18359 18583 18608
refl 508
law 18610
subst 18580 507 18359 18609 18611
subst 18358 18542 18361 18578 18612
subst 18358 18361 18354 18541 18613
subst 18357 508 18354 18614 18611
+ 18353 51
+ 3116 1908
+ 18368 18617
+ 18618 51
= 18619 1
+ 51 18352
+ 18351 18621
+ 18368 231
+ 51 18377
= 18623 18624
* 17 17088
+ 18626 8
+ 18626 1
+ 5 18628
= 18627 18629
all 18630
spec 34 18351 2327
spec 18631 51 18632
spec 18625 18352 18633
+ 18352 51
+ 18351 18635
+ 18617 51
+ 18368 18637
= 18638 18377
= 18637 1
+ 5959 18359
+ 3116 231
= 18642 18394
spec 18386 51 18387
spec 18643 5495 18644
+ 5959 18582
+ 3116 18585
= 18647 18379
refl 18646
law 18649
subst 18648 18582 18359 18583 18650
+ 18617 1
+ 3116 18415
= 18652 18653
+ 1906 5
+ 18655 1
= 18656 18382
all 18657
spec 23 5959 2327
spec 18658 5495 18659
spec 18654 51 18660
subst 18640 18646 18641 18651 18661
subst 18640 18641 18621 18645 18662
refl 18636
law 18664
subst 18639 18635 18621 18663 18665
+ 18618 1
+ 18368 18652
= 18667 18668
+ 18626 5
+ 18670 1
= 18671 18627
all 18672
spec 23 18351 2327
spec 18673 18352 18674
spec 18669 51 18675
subst 18620 18636 18622 18666 18676
subst 18620 18622 18354 18634 18677
s 18353
= 1 18619
+ 18353 0
s 18681
+ 18618 0
s 18683
= 18684 208
add0 18353
law 18686
refl 18682
law 18688
subst 18685 18681 18353 18687 18689
addS 18353 0
law 18691
subst 18620 18682 18679 18690 18692
refl 18616
law 18694
subst 18680 18616 18679 18693 18695
= 18347 208
= 18346 1
* 1 5495
+ 18699 5
+ 1 18700
* 17 18701
* 5 1908
+ 18703 17
+ 5 18704
* 127 18705
= 18706 1
* 17 18700
+ 70 18708
* 127 18704
+ 163 18710
= 18711 1
+ 5959 18708
+ 3116 18710
= 18714 18379
= 18710 1
* 17 18699
+ 18717 69
* 127 18703
+ 18719 448
= 18720 1
+ 18351 69
+ 18368 448
= 18723 18377
refl 18722
law 18725
subst 18724 69 5495 6115 18726
+ 1 448
= 18720 18728
= 18719 1
* 17 5495
* 1 18731
* 5 17742
= 18733 59
= 17742 1
* 5495 17
spec 6107 17 6110
* 69 17
= 17748 1768
refl 18738
law 18740
subst 18739 69 5495 6115 18741
= 1 17748
spec 6122 17 6123
subst 18743 18738 18731 18744 18741
subst 18735 18738 18736 18742 18745
subst 18735 18736 18350 18737 18746
refl 18732
law 18748
subst 18734 18731 18350 18747 18749
* 5959 5495
spec 6030 5495 6031
* 70 5495
* 163 1908
= 18754 17064
refl 18753
law 18756
subst 18755 70 5959 6006 18757
= 1 18754
spec 6042 5495 6048
subst 18759 18753 18717 18760 18757
subst 18730 18753 18751 18758 18761
subst 18730 18751 18732 18752 18762
subst 18730 18732 18351 18750 18763
refl 18718
law 18765
subst 18729 18717 18351 18764 18766
subst 18721 18722 18366 18727 18767
+ 18703 1
* 127 18769
+ 18719 353
= 18770 18771
spec 6063 18699 6064
spec 18772 5 18773
subst 18716 18718 18366 18768 18774
refl 18713
law 18776
subst 18715 18708 18366 18775 18777
+ 1 18710
= 18711 18779
refl 18709
law 18781
subst 18780 70 5959 6006 18782
subst 18712 18713 18372 18778 18783
spec 6063 1 6064
spec 16490 18700 18785
subst 18707 18709 18372 18784 18786
subst 18707 18372 18353 18389 18787
= 18346 353
= 18345 1
+ 18700 1
+ 18704 5
= 18792 1
+ 18699 13
+ 18703 8
+ 5 18769
= 18795 18796
* 17 5904
+ 18798 8
+ 18798 1
+ 5 18800
= 18799 18801
all 18802
spec 34 18699 2327
spec 18803 1 18804
spec 18797 5 18805
+ 18699 8
+ 18703 18
= 18808 18769
refl 18807
law 18810
subst 18809 8 13 16670 18811
+ 18704 1
+ 18703 25
= 18813 18814
+ 18798 5
+ 18816 1
= 18817 18799
all 18818
spec 23 18699 2327
spec 18819 5 18820
spec 18815 1 18821
subst 18793 18807 18794 18812 18822
subst 18793 18794 18701 18806 18823
= 18345 13
= 18344 1
* 5 18360
* 17 18363
= 18828 1
+ 5 18699
spec 15832 18699 15833
* 5 5959
+ 5484 18832
* 17 3116
+ 5842 18834
= 18835 1
+ 5 18832
+ 17 18834
= 18838 25
= 18834 1
* 64 17
spec 17366 17 17367
* 59 17
* 69 127
= 18844 1768
refl 18843
law 18846
subst 18845 59 64 18443 18847
= 1 18844
spec 84 17 18448
subst 18849 18843 18832 18850 18847
subst 18840 18843 18841 18848 18851
subst 18840 18841 18699 18842 18852
refl 18837
law 18854
subst 18839 18832 18699 18853 18855
+ 1 18834
= 18835 18857
refl 18833
law 18859
subst 18858 5484 5 5485 18860
subst 18836 18837 18830 18856 18861
spec 16506 5959 16507
subst 18829 18833 18830 18862 18863
subst 18829 18830 18700 18831 18864
= 18344 70
refl 503
law 18867
subst 18866 502 18360 18575 18868
subst 18826 18827 18700 18865 18869
refl 504
law 18871
subst 18825 503 18700 18870 18872
subst 18790 18791 18701 18824 18873
refl 505
law 18875
subst 18789 504 18701 18874 18876
subst 18698 18702 18353 18788 18877
refl 506
law 18879
subst 18697 505 18353 18878 18880
subst 18348 18679 18616 18696 18881
subst 18348 18616 18354 18678 18882
subst 18348 18354 508 18615 18883
gen 18884
gen 18885
gen 18886
mp 512 18342 18887
intro 18888
* 8886 5
* 13807 1
s 18891
= 18890 18892
imp 18893 89
all 18894
imp 18895 89
imp 18896 89
all 18897
imp 18898 89
= 58 464
imp 18900 89
all 18901
spec 14546 208 2327
spec 335 1 2327
mp 335 18903 18904
= 128 142
imp 18906 89
all 18907
imp 18908 89
imp 730 201
imp 14428 18910
spec 2831 17 2832
spec 18911 127 18912
+ 208 5
= 18914 17
spec 517 5 2327
+ 6 17
= 18917 1
+ 51 13
+ 183 5
= 1 18920
= 18920 1
+ 5355 5
= 18923 1
+ 51 18
= 18925 231
refl 17877
law 18927
subst 18926 8 13 16670 18928
+ 5355 1
+ 51 25
= 18930 18931
spec 18398 5 18399
spec 18932 1 18933
subst 18924 17877 18919 18929 18934
= 18920 13
+ 5 51
spec 15832 51 15833
= 1 5390
= 5390 1
s 11300
= 5399 208
refl 18941
law 18943
subst 18942 11300 5 11305 18944
addS 5 0
law 18946
subst 18940 18941 6 18945 18947
refl 18937
law 18949
subst 18939 18937 6 18948 18950
subst 12417 18937 5377 18938 18951
refl 7
law 18953
subst 18936 6 5377 18952 18954
subst 18922 18396 18919 18935 18955
subst 18921 7 18919 18956 18954
+ 231 5
spec 18398 1 18399
spec 18397 5 18959
= 18917 42
spec 15 1 2327
spec 14 51 18962
= 1 18937
= 18937 1
s 3124
= 18941 208
add0 1
law 18968
refl 18966
law 18970
subst 18967 3124 1 18969 18971
addS 1 0
law 18973
subst 18965 18966 208 18972 18974
refl 9598
law 18976
subst 18964 9598 208 18975 18977
subst 11788 9598 231 18963 18978
refl 18914
law 18980
subst 18961 208 231 18979 18981
subst 18918 18958 18919 18960 18982
subst 18918 18919 7 18957 18983
subst 18918 7 17 2327 18984
mp 18915 18916 18985
intro 18986
mp 519 18913 18987
mp 18909 18988 2327
mp 2274 18905 18989
* 14695 5
s 18265
= 18991 18992
imp 18993 89
all 18994
imp 18995 89
imp 18996 89
all 18997
imp 18998 89
* 8886 1
* 8885 8885
* 8885 19001
s 19002
= 19000 19003
imp 19004 89
all 19005
= 231 8885
imp 19007 89
all 19008
imp 19009 89
spec 446 480 2327
= 231 663
imp 19012 89
all 19013
imp 19014 89
imp 344 19015
imp 16008 19016
spec 351 183 2327
spec 19017 464 19018
mp 16004 19019 16039
mp 14593 19020 2327
mp 19010 19011 19021
* 658 785
s 19023
* 19024 5
s 18250
= 19025 19026
imp 19027 89
all 19028
imp 19029 89
imp 19030 89
all 19031
imp 19032 89
* 656 17
* 656 14694
* 19034 19035
+ 19036 5
* 14695 19037
= 19038 18992
imp 19039 89
all 19040
imp 19041 89
* 398 8885
* 2738 19043
+ 19044 1
spec 19031 19045 2327
* 8886 19045
* 13807 19044
s 19048
= 19047 19049
spec 19040 19044 2327
= 19038 1
* 8886 19044
+ 19053 19000
* 14695 19036
+ 19055 18991
= 19056 1
+ 19053 19003
* 14694 14694
* 14694 19059
s 19060
+ 19055 19061
= 19062 1
* 608 19044
s 19064
+ 19053 19065
* 5304 19036
s 19067
+ 19055 19068
= 19069 1
+ 8886 608
* 19071 19044
s 19072
+ 14695 5304
* 19074 19036
s 19075
* 1 19036
s 19077
= 19076 19078
= 1 13836
= 13836 1
+ 398 183
* 19082 266
s 19083
+ 656 398
* 19085 614
s 19086
= 19087 1
+ 8885 608
s 19089
= 1 19074
+ 14695 1
+ 14694 1
s 19093
= 19092 19094
spec 11 8885 2327
spec 19095 608 19096
refl 19071
law 19098
subst 19091 19071 19090 19097 19099
= 19087 208
* 19085 1
+ 666 403
= 19102 19103
+ 658 5
* 19105 1
+ 15294 59
= 19106 19107
all 19108
spec 80 398 2327
spec 19109 183 19110
spec 19104 266 19111
refl 19084
law 19113
subst 19101 19083 19089 19112 19114
subst 19088 19090 19071 19100 19115
s 5387
= 13836 19117
+ 398 17
s 19119
= 1 19085
addS 398 17
law 19122
refl 19082
law 19124
subst 19121 19082 19120 19123 19125
= 658 208
+ 656 127
= 1 19128
refl 19119
law 19130
subst 19129 19119 142 2327 19131
refl 656
law 19133
subst 19127 142 19119 19132 19134
subst 16639 19120 19082 19126 19135
refl 13807
law 19137
subst 19118 656 19082 19136 19138
subst 19081 19084 19071 19116 19139
subst 19080 13807 19071 19140 19138
refl 19073
law 19142
subst 19079 19071 13807 19141 19143
+ 19053 19064
s 19145
+ 19055 19067
s 19147
= 19148 208
= 1 19075
* 19074 1
* 14695 1
* 5304 1
+ 19152 19153
= 19151 19154
+ 19024 5
* 19156 1
* 19024 1
+ 19158 59
= 19157 19159
all 19160
spec 80 8886 2327
spec 19161 608 19162
spec 19155 19044 19163
refl 19072
law 19165
subst 19150 19072 19145 19164 19166
refl 19146
law 19168
subst 19149 19145 19072 19167 19169
addS 19053 19064
law 19171
subst 19070 19146 19073 19170 19172
subst 19070 19073 19049 19144 19173
+ 19055 208
= 19062 19175
= 1 19067
= 19067 1
* 183 2738
* 266 19043
* 19179 19180
* 614 19035
* 1 19182
= 19183 19060
* 398 19034
= 1 19185
= 19185 1
* 183 5
* 398 19188
* 398 17
* 656 19190
= 19191 666
refl 19189
law 19193
subst 19192 19188 266 2327 19194
+ 18703 3116
+ 5495 19196
+ 5 19197
= 1 19191
= 19191 1
+ 5 5495
* 5357 19201
* 6685 17068
= 19203 1
+ 19201 19196
+ 17068 1
+ 17 18415
= 19206 19207
spec 16383 5495 16384
spec 19208 19196 19209
* 51 19201
* 127 19201
+ 19211 19212
* 51 17068
* 142 17068
+ 19214 19215
= 19216 1
+ 19201 19212
+ 17068 19215
= 19219 19206
= 19215 1
+ 3116 18703
+ 1 1906
= 18383 19223
spec 15 3116 2327
spec 19224 18703 19225
* 127 5495
+ 163 19227
* 142 1908
+ 161 19229
= 19230 1
+ 3116 19227
+ 1906 19229
= 19233 18383
= 19229 1
* 5 448
* 17 6300
= 19237 70
refl 19236
law 19239
subst 19238 448 1908 17449 19240
* 3116 17
* 1906 1
* 17 2172
= 19243 19244
spec 6108 127 6109
spec 19245 17 19246
* 163 17
* 161 127
= 19249 1768
refl 19248
law 19251
subst 19250 163 3116 3129 19252
= 1 19249
* 161 1
* 142 70
= 19255 19256
spec 6605 5 6606
spec 19257 17 19258
subst 19254 19248 19227 19259 19252
subst 19235 19248 19242 19253 19260
subst 19235 19242 19236 19247 19261
subst 19235 19236 18703 19241 19262
refl 19232
law 19264
subst 19234 19227 18703 19263 19265
+ 1 19229
= 19230 19267
refl 19228
law 19269
subst 19268 163 3116 3129 19270
subst 19231 19232 19222 19266 19271
* 142 25
+ 161 2172
= 19273 19274
* 464 8
+ 1109 1111
= 19276 19277
all 19278
spec 74 127 2327
spec 19279 5 19280
spec 19275 5495 19281
subst 19221 19228 19222 19272 19282
subst 19221 19222 19196 19226 19283
refl 19218
law 19285
subst 19220 19212 19196 19284 19286
+ 1 19215
= 19216 19288
= 19214 1
* 51 5495
+ 232 19291
+ 7949 17821
= 19293 1
+ 5 19291
+ 17 17821
= 19296 25
spec 56 5495 2327
refl 19295
law 19299
subst 19297 19291 5495 19298 19300
+ 1 17821
= 19293 19302
refl 19292
law 19304
subst 19303 232 5 17835 19305
subst 19294 19295 19201 19301 19306
spec 17842 5495 17848
subst 19290 19292 19201 19307 19308
refl 19213
law 19310
subst 19289 19211 19201 19309 19311
subst 19217 19218 19205 19287 19312
spec 17940 19201 17941
subst 19204 19213 19205 19313 19314
subst 19204 19205 19198 19210 19315
* 5357 19188
* 6685 19190
= 19318 17938
= 19190 1
* 5355 5
* 5357 17
= 19322 1
+ 232 69
+ 7949 448
= 19325 1
+ 5 69
+ 17 448
= 19328 25
refl 19327
law 19330
subst 19329 69 5495 6115 19331
= 19325 18728
refl 19324
law 19334
subst 19333 232 5 17835 19335
subst 19326 19327 19201 19332 19336
spec 5376 5 5383
subst 19323 19324 19201 19337 19338
= 19190 5959
refl 19188
law 19341
subst 19340 183 5355 5413 19342
subst 19320 19321 19201 19339 19343
refl 19317
law 19345
subst 19319 19188 19201 19344 19346
* 1 19190
= 19191 19348
subst 19349 398 5357 17423 19194
subst 19200 19317 19202 19347 19350
subst 19200 19202 19198 19316 19351
subst 19199 19189 19198 19352 19194
+ 5 3116
* 5355 19354
+ 17 1906
* 5357 19356
= 19357 1
+ 5495 18703
+ 19354 19359
+ 1908 18798
+ 19356 19361
= 19362 1
+ 3116 19359
+ 5 19364
+ 1906 19361
+ 17 19366
= 19367 25
= 19366 1
+ 5495 19222
+ 1906 18798
+ 1908 19371
= 19372 18415
refl 19370
law 19374
subst 19373 19222 19196 19226 19375
+ 1906 18415
+ 1908 18383
= 19377 19378
+ 1674 8
+ 5 6152
= 19380 19381
all 19382
spec 34 3116 2327
spec 19383 5495 19384
spec 19379 18703 19385
subst 19369 19370 19197 19376 19386
refl 19365
law 19388
subst 19368 19364 19197 19387 19389
+ 19356 1
+ 17 18383
= 19391 19392
spec 16383 3116 16384
spec 19393 19359 19394
subst 19363 19365 19198 19390 19395
* 51 19354
* 17 19354
+ 19397 19398
* 51 19356
* 127 19356
+ 19400 19401
= 19402 1
+ 19354 19398
+ 19356 19401
= 19405 19391
= 19401 1
+ 69 18834
* 127 1906
+ 448 19409
= 19410 1
+ 5495 18834
+ 1908 19409
= 19413 18415
= 19409 1
* 5495 127
spec 6107 127 6110
* 448 142
= 19418 3126
refl 18844
law 19420
subst 19419 69 5495 6115 19421
= 1 19418
spec 6122 127 6123
subst 19423 18844 18834 19424 19421
subst 19415 18844 19416 19422 19425
subst 19415 19416 18703 19417 19426
refl 19412
law 19428
subst 19414 18834 18703 19427 19429
+ 1 19409
= 19410 19431
refl 19408
law 19433
subst 19432 69 5495 6115 19434
subst 19411 19412 19359 19430 19435
* 127 25
+ 448 353
= 19437 19438
spec 6063 5 6064
spec 19439 3116 19440
subst 19407 19408 19359 19436 19441
refl 19404
law 19443
subst 19406 19398 19359 19442 19444
+ 1 19401
= 19402 19446
= 19400 1
+ 232 18509
* 51 1906
+ 7949 19450
= 19451 1
+ 5 18509
+ 17 19450
= 19454 25
spec 56 3116 2327
refl 19453
law 19457
subst 19455 18509 3116 19456 19458
+ 1 19450
= 19451 19460
refl 19449
law 19462
subst 19461 232 5 17835 19463
subst 19452 19453 19354 19459 19464
spec 17842 3116 17848
subst 19448 19449 19354 19465 19466
refl 19399
law 19468
subst 19447 19397 19354 19467 19469
subst 19403 19404 19360 19445 19470
spec 5376 19354 5383
subst 19358 19399 19360 19471 19472
subst 19358 19360 19198 19396 19473
* 5355 2738
* 5357 19034
= 19476 5374
= 19034 1
* 5357 5
* 6685 17
= 19480 1
+ 232 163
+ 7949 161
= 19483 1
+ 5 163
+ 17 161
= 19486 25
refl 19485
law 19488
subst 19487 163 3116 3129 19489
+ 1 161
= 19483 19491
refl 19482
law 19493
subst 19492 232 5 17835 19494
subst 19484 19485 19354 19490 19495
spec 17940 5 17941
subst 19481 19482 19354 19496 19497
= 19034 5959
refl 2738
law 19500
subst 19499 398 5357 17423 19501
subst 19478 19479 19354 19498 19502
refl 19475
law 19504
subst 19477 2738 19354 19503 19505
* 1 19034
= 19185 19507
refl 19179
law 19509
subst 19508 183 5355 5413 19510
subst 19187 19475 19355 19506 19511
subst 19187 19355 19198 19474 19512
subst 19187 19198 19189 19353 19513
subst 19187 19189 8885 19195 19514
subst 19186 19179 8885 19515 19510
* 14694 1
= 19517 19060
= 1 19182
= 19182 1
* 266 398
* 19521 8885
* 614 656
* 19523 14694
* 1 14694
= 19524 19525
= 1076 5387
spec 66 266 2327
spec 19527 398 19528
refl 19522
law 19530
subst 19526 19521 8885 19529 19531
= 1 19524
* 19523 1
* 614 666
= 19534 19535
* 1922 1
* 785 59
= 19537 19538
all 19539
spec 86 266 2327
spec 19540 398 19541
spec 19536 8885 19542
subst 19533 19522 19180 19543 19531
subst 19520 19522 19001 19532 19544
refl 19180
law 19546
subst 19519 19180 19001 19545 19547
refl 19002
law 19549
subst 19518 19001 19180 19548 19550
subst 19184 8885 19179 19516 19551
* 19034 1
* 5304 19553
* 19185 1076
= 19554 19555
* 4239 59
* 663 1924
= 19557 19558
all 19559
* 7863 59
* 1029 70
= 19561 19562
all 19563
all 19564
spec 454 183 2327
spec 19565 266 19566
spec 19560 2738 19567
spec 19556 19043 19568
subst 19178 19181 19002 19552 19569
refl 19064
law 19571
subst 19177 19064 19002 19570 19572
refl 19058
law 19574
subst 19176 19002 19064 19573 19575
subst 19063 19066 19049 19174 19576
+ 19055 1
= 19056 19578
refl 19054
law 19580
subst 19579 19000 19003 2327 19581
subst 19057 19058 19049 19577 19582
+ 19036 1
* 14695 19584
+ 19055 19152
= 19585 19586
* 19024 8
+ 19025 19158
= 19588 19589
all 19590
spec 74 8886 2327
spec 19591 19044 19592
spec 19587 1 19593
subst 19052 19054 19049 19583 19594
mp 19050 19051 19595
intro 19596
mp 19042 19046 19597
intro 19598
mp 19033 2327 19599
intro 19600
gen 19601
mp 19006 19022 19602
intro 19603
dne 19604
mp 18999 2327 19605
intro 19606
gen 19607
mp 18902 18990 19608
intro 19609
dne 19610
mp 18899 2327 19611
intro 19612
gen 19613
mp 478 2327 19614
intro 19615
dne 19616
intro 19617
intro 19618
intro 19619
intro 19620
gen 19621
gen 19622
gen 19623
gen 19624
mp 501 18889 19625
intro 19626
* 6300 69
= 19628 1
* 127 83
* 127 69
* 142 19631
= 19632 1
* 127 17365
* 161 163
= 1 19635
spec 19257 70 19258
refl 450
law 19638
subst 19636 450 19634 19637 19639
= 19632 2172
= 19631 1
* 17 163
= 1 19643
= 19643 1
= 19643 70
refl 17365
law 19647
subst 19646 70 5959 6006 19648
subst 19645 18832 18699 18853 19649
subst 19644 17365 18699 19650 19648
* 17 64
= 19227 1
* 1 69
= 19236 59
refl 19654
law 19656
subst 19655 69 5495 6115 19657
* 5959 5
spec 6030 5 6031
* 70 5
= 19248 5959
refl 19661
law 19663
subst 19662 70 5959 6006 19664
= 1 19248
spec 6042 5 6048
subst 19666 19661 19652 19667 19664
subst 19653 19661 19659 19665 19668
subst 19653 19659 19654 19660 19669
subst 19653 19654 18699 19658 19670
= 19631 353
refl 83
law 19673
subst 19672 59 64 18443 19674
subst 19642 19652 18699 19671 19675
subst 19642 18699 17365 19651 19676
refl 19630
law 19678
subst 19641 83 17365 19677 19679
subst 19633 19634 450 19640 19680
spec 17757 59 17758
subst 19629 19630 450 19681 19682
gen 19683
gen 19684
gen 19685
gen 19686
mp 455 19627 19687
intro 19688
* 17 18349
s 19690
= 9684 19691
imp 19692 89
all 19693
imp 19694 89
s 59
* 6 19696
= 19697 441
spec 19693 19696 2327
s 64
* 208 19700
* 1 1
* 1 19702
s 19703
= 19701 19704
* 6 5
s 19706
* 279 19707
= 19708 1
+ 19702 19703
+ 19702 19710
+ 19702 19711
+ 1 19712
+ 1 19713
+ 1 19714
+ 51 19715
+ 51 19716
* 208 208
* 208 19718
s 19719
* 6 6
* 6 19721
s 19722
= 1 19723
= 19723 1
+ 19716 51
+ 439 440
+ 439 19727
+ 439 19728
+ 5 19729
+ 5 19730
+ 5 19731
+ 51 19732
+ 19733 51
= 19734 1
+ 19715 51
+ 51 19736
+ 19732 51
+ 51 19738
= 19739 231
= 19738 1
+ 51 19714
+ 1 19742
spec 17878 19714 17880
+ 19714 51
+ 1 19745
+ 19731 51
+ 5 19747
= 19748 8
= 19747 1
+ 51 19713
+ 1 19751
spec 17878 19713 17880
+ 19713 51
+ 1 19754
+ 19730 51
+ 5 19756
= 19757 8
= 19756 1
+ 51 19712
+ 1 19760
spec 17878 19712 17880
+ 19712 51
+ 1 19763
+ 19729 51
+ 5 19765
= 19766 8
= 19765 1
+ 51 19711
+ 19702 19769
+ 439 231
+ 439 1
+ 51 19772
= 19771 19773
+ 18349 8
+ 18349 1
+ 5 19776
= 19775 19777
all 19778
spec 34 19702 2327
spec 19779 51 19780
spec 19774 19711 19781
+ 19711 51
+ 19702 19783
+ 19728 51
+ 439 19785
= 19786 19772
= 19785 1
+ 51 19710
+ 19702 19789
spec 19774 19710 19781
+ 19710 51
+ 19702 19792
+ 19727 51
+ 439 19794
= 19795 19772
= 19794 1
+ 51 19703
+ 19702 19798
spec 19774 19703 19781
+ 19703 51
+ 19702 19801
+ 440 51
+ 439 19803
= 19804 19772
+ 440 1
+ 1 440
= 19806 19807
spec 15 19703 2327
spec 19808 51 19809
refl 19802
law 19811
subst 19805 19801 19798 19810 19812
+ 19727 1
+ 439 19806
= 19814 19815
+ 18349 5
+ 19817 1
= 19818 19775
all 19819
spec 23 19702 2327
spec 19820 19703 19821
spec 19816 51 19822
subst 19797 19802 19799 19813 19823
subst 19797 19799 19789 19800 19824
refl 19793
law 19826
subst 19796 19792 19789 19825 19827
+ 19728 1
+ 439 19814
= 19829 19830
spec 19820 19710 19821
spec 19831 51 19832
subst 19788 19793 19790 19828 19833
subst 19788 19790 19769 19791 19834
refl 19784
law 19836
subst 19787 19783 19769 19835 19837
+ 19729 1
+ 439 19829
= 19839 19840
spec 19820 19711 19821
spec 19841 51 19842
subst 19768 19784 19770 19838 19843
subst 19768 19770 19760 19782 19844
refl 19764
law 19846
subst 19767 19763 19760 19845 19847
+ 19730 1
+ 5 19839
= 19849 19850
spec 22 19712 16425
spec 19851 51 19852
subst 19759 19764 19761 19848 19853
subst 19759 19761 19751 19762 19854
refl 19755
law 19856
subst 19758 19754 19751 19855 19857
+ 19731 1
+ 5 19849
= 19859 19860
spec 22 19713 16425
spec 19861 51 19862
subst 19750 19755 19752 19858 19863
subst 19750 19752 19742 19753 19864
refl 19746
law 19866
subst 19749 19745 19742 19865 19867
+ 19732 1
+ 5 19859
= 19869 19870
spec 22 19714 16425
spec 19871 51 19872
subst 19741 19746 19743 19868 19873
subst 19741 19743 19716 19744 19874
refl 19737
law 19876
subst 19740 19736 19716 19875 19877
+ 19733 1
+ 51 19869
= 19879 19880
spec 18398 19715 18399
spec 19881 51 19882
subst 19735 19737 19717 19878 19883
s 19716
= 1 19734
+ 19716 0
s 19887
+ 19733 0
s 19889
= 19890 208
add0 19716
law 19892
refl 19888
law 19894
subst 19891 19887 19716 19893 19895
addS 19716 0
law 19897
subst 19735 19888 19885 19896 19898
refl 19726
law 19900
subst 19886 19726 19885 19899 19901
= 19723 208
= 19722 1
+ 1 19702
+ 1 19905
+ 51 19906
* 231 19907
+ 5 439
+ 5 19909
+ 51 19910
* 5377 19911
= 19912 1
+ 1 19711
+ 19907 19914
+ 5 19728
+ 19911 19916
= 19917 1
+ 19906 19914
+ 51 19919
+ 19910 19916
+ 51 19921
= 19922 231
= 19921 1
+ 19905 19914
+ 1 19925
+ 19909 19916
+ 5 19927
= 19928 8
= 19927 1
+ 19702 19914
+ 1 19931
+ 439 19916
+ 5 19933
= 19934 8
+ 439 8
+ 5 19772
= 19936 19937
spec 19779 1 19780
spec 19938 19711 19939
refl 19932
law 19941
subst 19935 19931 19713 19940 19942
+ 19909 1
= 19944 19937
spec 22 19702 16425
spec 19945 19914 19946
subst 19930 19932 19714 19943 19947
refl 19926
law 19949
subst 19929 19925 19714 19948 19950
+ 19910 1
+ 5 19944
= 19952 19953
spec 22 19905 16425
spec 19954 19914 19955
subst 19924 19926 19715 19951 19956
refl 19920
law 19958
subst 19923 19919 19715 19957 19959
+ 19911 1
+ 51 19952
= 19961 19962
spec 18398 19906 18399
spec 19963 19914 19964
subst 19918 19920 19716 19960 19965
* 51 19907
* 1 19907
+ 19967 19968
* 51 19911
* 5 19911
+ 19970 19971
= 19972 1
+ 19907 19968
+ 19911 19971
= 19975 19961
= 19971 1
* 1 19906
+ 52 19978
* 5 19910
+ 5484 19980
= 19981 1
+ 1 19978
+ 5 19980
= 19984 8
= 19980 1
* 1 19905
+ 19702 19987
* 5 19909
+ 439 19989
= 19990 19772
* 5 8
+ 439 59
= 19992 19993
spec 73 1 16527
spec 19994 19702 19995
refl 19988
law 19997
subst 19991 19987 19710 19996 19998
spec 19994 19905 19995
subst 19986 19988 19711 19999 20000
refl 19983
law 20002
subst 19985 19978 19711 20001 20003
+ 1 19980
= 19981 20005
refl 19979
law 20007
subst 20006 52 1 16535 20008
subst 19982 19983 19914 20004 20009
spec 16542 19906 16543
subst 19977 19979 19914 20010 20011
refl 19974
law 20013
subst 19976 19968 19914 20012 20014
+ 1 19971
= 19972 20016
= 19970 1
* 51 19906
+ 9490 20019
* 51 19910
+ 9490 20021
= 20022 1
+ 51 20019
+ 51 20021
= 20025 231
= 20021 1
* 51 19905
+ 55 20028
* 51 19909
+ 232 20030
= 20031 1
+ 1 20028
+ 5 20030
= 20034 8
= 20030 1
* 51 19702
+ 55 20037
* 51 439
+ 232 20039
= 20040 1
+ 1 20037
+ 5 20039
= 20043 8
spec 56 19702 2327
refl 20042
law 20046
subst 20044 20037 19702 20045 20047
+ 1 20039
= 20040 20049
refl 20038
law 20051
subst 20050 55 1 16994 20052
subst 20041 20042 19905 20048 20053
spec 17846 1 17847
spec 17845 19702 20055
subst 20036 20038 19905 20054 20056
refl 20033
law 20058
subst 20035 20028 19905 20057 20059
+ 1 20030
= 20031 20061
refl 20029
law 20063
subst 20062 55 1 16994 20064
subst 20032 20033 19906 20060 20065
spec 17845 19905 20055
subst 20027 20029 19906 20066 20067
refl 20024
law 20069
subst 20026 20019 19906 20068 20070
+ 1 20021
= 20022 20072
refl 20020
law 20074
subst 20073 9490 51 9572 20075
subst 20023 20024 19907 20071 20076
spec 18527 19906 18528
subst 20018 20020 19907 20077 20078
refl 19969
law 20080
subst 20017 19967 19907 20079 20081
subst 19973 19974 19915 20015 20082
spec 5381 1 5382
spec 5380 19907 20084
subst 19913 19969 19915 20083 20085
subst 19913 19915 19716 19966 20086
* 231 19718
* 5377 19721
= 20089 5378
= 19721 1
* 231 231
* 5377 5377
= 20093 1
+ 231 19905
spec 18397 19905 18959
* 1 231
+ 18525 20097
* 51 5377
* 5 5377
+ 20099 20100
= 20101 1
+ 231 20097
+ 5377 20100
= 20104 18396
= 20100 1
+ 52 19702
+ 5484 439
+ 1 439
= 20108 20109
refl 20107
law 20111
subst 20110 52 1 16535 20112
spec 16542 1 16543
subst 20106 20107 19905 20113 20114
refl 20103
law 20116
subst 20105 20097 19905 20115 20117
+ 1 20100
= 20101 20119
= 20099 1
+ 9490 232
= 20122 1
+ 51 55
+ 51 232
= 20125 231
refl 20124
law 20127
subst 20126 55 1 16994 20128
+ 1 232
= 20122 20130
refl 18526
law 20132
subst 20131 9490 51 9572 20133
subst 20123 20124 231 20129 20134
spec 18527 1 18528
subst 20121 18526 231 20135 20136
refl 20098
law 20138
subst 20120 18525 231 20137 20139
subst 20102 20103 20095 20118 20140
spec 5380 231 20084
subst 20094 20098 20095 20141 20142
subst 20094 20095 19907 20096 20143
* 231 208
* 5377 6
= 20146 5378
refl 20145
law 20148
subst 20147 208 231 18979 20149
* 1 6
= 19721 20151
refl 19718
law 20153
subst 20152 208 231 18979 20154
subst 20091 20145 20092 20150 20155
subst 20091 20092 19907 20144 20156
refl 20088
law 20158
subst 20090 19718 19907 20157 20159
* 1 19721
= 19722 20161
refl 19719
law 20163
subst 20162 208 231 18979 20164
subst 19904 20088 19908 20160 20165
subst 19904 19908 19716 20087 20166
refl 19720
law 20168
subst 19903 19719 19716 20167 20169
subst 19725 19885 19726 19902 20170
subst 19725 19726 19717 19884 20171
subst 19724 19720 19717 20172 20169
+ 51 231
+ 51 19905
* 20174 20175
+ 51 5377
+ 51 19909
* 20177 20178
= 20179 1
+ 1 19914
+ 51 20181
+ 20175 20182
+ 5 19916
+ 51 20184
+ 20178 20185
= 20186 1
+ 19905 20182
+ 51 20188
+ 19909 20185
+ 51 20190
= 20191 231
= 20190 1
+ 19702 20182
+ 1 20194
+ 439 20185
+ 5 20196
= 20197 8
= 20196 1
+ 19702 20181
+ 51 20200
+ 439 20184
+ 51 20202
= 20203 231
= 20202 1
spec 19938 19914 19939
subst 20205 19932 19714 19943 20206
refl 20201
law 20208
subst 20204 20200 19714 20207 20209
spec 19774 20181 19781
subst 20199 20201 19742 20210 20211
refl 20195
law 20213
subst 20198 20194 19742 20212 20214
spec 19945 20182 19946
subst 20193 20195 19743 20215 20216
subst 20193 19743 19716 19744 20217
refl 20189
law 20219
subst 20192 20188 19716 20218 20220
+ 20178 1
+ 51 19944
= 20222 20223
spec 18398 19905 18399
spec 20224 20182 20225
subst 20187 20189 19717 20221 20226
* 51 20175
* 231 20175
+ 20228 20229
* 51 20178
* 5377 20178
+ 20231 20232
= 20233 1
+ 20175 20229
+ 20178 20232
= 20236 20222
= 20232 1
+ 1 19710
+ 20175 20239
+ 5 19727
+ 20178 20241
= 20242 1
+ 19905 20239
+ 51 20244
+ 19909 20241
+ 51 20246
= 20247 231
= 20246 1
+ 19702 20239
+ 1 20250
+ 439 20241
+ 5 20252
= 20253 8
spec 19938 19710 19939
refl 20251
law 20256
subst 20254 20250 19914 20255 20257
spec 19945 20239 19946
subst 20249 20251 20181 20258 20259
refl 20245
law 20261
subst 20248 20244 20181 20260 20262
spec 20224 20239 20225
subst 20243 20245 20182 20263 20264
* 1 20175
+ 20228 20266
* 5 20178
+ 20231 20268
= 20269 1
+ 20175 20266
+ 20178 20268
= 20272 20222
= 20268 1
+ 52 19987
+ 5484 19989
= 20276 1
+ 1 19987
+ 5 19989
= 20279 8
refl 20278
law 20281
subst 20280 19987 19710 19996 20282
+ 1 19989
= 20276 20284
refl 20275
law 20286
subst 20285 52 1 16535 20287
subst 20277 20278 20239 20283 20288
spec 16542 19905 16543
subst 20274 20275 20239 20289 20290
refl 20271
law 20292
subst 20273 20266 20239 20291 20293
+ 1 20268
= 20269 20295
= 20231 1
+ 9490 20028
+ 9490 20030
= 20299 1
+ 51 20028
+ 51 20030
= 20302 231
refl 20301
law 20304
subst 20303 20028 19905 20057 20305
= 20299 20061
refl 20298
law 20308
subst 20307 9490 51 9572 20309
subst 20300 20301 20175 20306 20310
spec 18527 19905 18528
subst 20297 20298 20175 20311 20312
refl 20267
law 20314
subst 20296 20228 20175 20313 20315
subst 20270 20271 20240 20294 20316
spec 5380 20175 20084
subst 20238 20267 20240 20317 20318
subst 20238 20240 20182 20265 20319
refl 20235
law 20321
subst 20237 20229 20182 20320 20322
+ 1 20232
= 20233 20324
refl 20230
law 20326
subst 20325 20228 20175 20313 20327
subst 20234 20235 20183 20323 20328
* 20177 1
+ 55 5378
= 20330 20331
spec 5381 231 5382
spec 20332 20175 20333
subst 20180 20230 20183 20329 20334
subst 20180 20183 19717 20227 20335
* 208 1
s 20337
* 20174 20338
* 20177 19707
= 20340 20330
= 19707 1
+ 19905 51
+ 19909 51
= 20344 1
+ 51 19702
+ 1 20346
spec 17878 19702 17880
+ 19702 51
+ 1 20349
+ 439 51
+ 5 20351
= 20352 8
= 19772 20109
spec 15 19702 2327
spec 20354 51 20355
refl 20350
law 20357
subst 20353 20349 20346 20356 20358
spec 19945 51 19946
subst 20345 20350 20347 20359 20360
subst 20345 20347 20175 20348 20361
s 19905
= 1 20344
+ 19905 0
s 20365
+ 19909 0
s 20367
= 20368 208
add0 19905
law 20370
refl 20366
law 20372
subst 20369 20365 19905 20371 20373
addS 19905 0
law 20375
subst 20345 20366 20363 20374 20376
refl 20343
law 20378
subst 20364 20343 20363 20377 20379
= 19707 208
= 19706 1
* 231 1
* 5377 5
= 20384 1
+ 55 19702
+ 232 439
= 20387 20109
refl 20386
law 20389
subst 20388 55 1 16994 20390
spec 5380 1 20084
subst 20385 20386 19905 20391 20392
= 19706 64
refl 20337
law 20395
subst 20394 208 231 18979 20396
subst 20382 20383 19905 20393 20397
refl 20338
law 20399
subst 20381 20337 19905 20398 20400
subst 20342 20363 20343 20380 20401
subst 20342 20343 20175 20362 20402
refl 20339
law 20404
subst 20341 20338 20175 20403 20405
* 1 19707
= 19708 20407
s 208
= 279 1
+ 231 51
+ 5377 51
= 20412 1
+ 51 9598
+ 51 18937
= 20415 231
refl 20414
law 20417
subst 20416 9598 231 18963 20418
spec 18397 51 18959
subst 20413 20414 20174 20419 20420
s 231
= 1 20412
+ 231 0
s 20424
+ 5377 0
s 20426
= 20427 208
add0 231
law 20429
refl 20425
law 20431
subst 20428 20424 231 20430 20432
addS 231 0
law 20434
subst 20413 20425 20422 20433 20435
refl 20411
law 20437
subst 20423 20411 20422 20436 20438
= 279 208
refl 20409
law 20441
subst 20440 208 231 18979 20442
subst 20410 20422 20411 20439 20443
subst 20410 20411 20174 20421 20444
* 20409 20338
refl 20446
law 20447
subst 20408 20409 20174 20445 20448
subst 19709 20339 20176 20406 20449
subst 19709 20176 19717 20336 20450
subst 19709 19717 19720 20173 20451
subst 19705 208 5 9679 20452
mp 19698 19699 20453
intro 20454
mp 19695 2327 20455
intro 20456
gen 20457
mp 211 9658 20458
intro 20459
dne 20460
intro 20461
gen 20462
mp 447 19689 20463
intro 20464
spec 213 1 2327
imp 344 2469
spec 204 0 2327
spec 20467 1 20468
mp 344 20469 2327
mp 2468 20470 3115
intro 20471
mp 207 20466 20472
intro 20473
gen 20474
mp 438 20465 20475
intro 20476
imp 425 89
all 20478
= 15087 17
imp 20480 89
all 20481
imp 20482 89
imp 20483 89
imp 711 20484
imp 20485 89
imp 20486 89
all 20487
imp 20488 89
* 208 5
spec 415 20490 2327
spec 20489 17 20491
imp 719 89
all 20493
imp 20494 89
spec 20493 1 2327
imp 15094 719
* 481 1
+ 20498 5
= 20499 266
imp 20500 89
all 20501
imp 20502 89
imp 20503 89
imp 8605 20504
imp 20505 89
imp 20506 8614
all 20507
= 418 614
imp 20509 89
all 20510
imp 20511 89
imp 20512 89
imp 256 20513
imp 20514 89
= 614 258
imp 20516 89
all 20517
imp 20518 89
imp 20519 89
imp 256 20520
imp 20521 89
imp 20515 20522
all 20523
all 20524
spec 429 127 2327
spec 20525 17 20526
spec 20508 5 20527
spec 20497 1 20528
mp 425 20529 2327
mp 265 20496 20530
intro 20531
mp 20495 2327 20532
intro 20533
gen 20534
mp 20479 20492 20535
intro 20536
dne 20537
gen 20538
gen 20539
gen 20540
mp 436 20477 20541
intro 20542
mp 424 2327 15233
intro 20544
dne 20545
mp 256 2327 20546
mp 422 2327 2327
intro 20548
intro 20549
mp 424 2327 20550
intro 20551
dne 20552
spec 560 1 2327
= 464 1
= 1 15246
subst 20556 418 142 2327 15257
subst 20555 418 258 15258 20557
mp 259 20554 20558
intro 20559
mp 562 2327 20560
intro 20561
gen 20562
mp 421 20553 20563
intro 20564
dne 20565
mp 262 20547 20566
intro 20567
intro 20568
gen 20569
gen 20570
gen 20571
gen 20572
mp 430 20543 20573
intro 20574
= 404 183
imp 20576 89
all 20577
imp 20578 89
imp 20579 89
imp 402 20580
imp 20581 89
imp 20582 89
all 20583
imp 20584 89
imp 414 20585
all 20586
= 9685 0
imp 20588 89
all 20589
imp 20590 89
imp 20591 89
imp 9683 20592
imp 20593 89
imp 20594 89
all 20595
imp 20596 89
ind 414
+ 58 0
= 20599 0
imp 20600 89
all 20601
imp 20602 89
imp 20603 89
imp 335 20604
imp 20605 89
spec 20595 0 2327
mp 335 2327 18904
* 208 0
+ 20609 0
= 20610 0
spec 20601 0 2327
* 6 0
+ 20613 0
= 20614 1
mul0 208
law 20616
add0 20609
law 20618
subst 20615 20609 0 20617 20619
mp 20611 20612 20620
intro 20621
mp 20603 20608 20622
intro 20623
mp 20606 20607 20624
intro 20625
mp 20597 20598 20626
+ 666 5
= 20628 398
imp 20629 89
all 20630
imp 20631 89
imp 20632 89
imp 9700 20633
imp 20634 89
imp 20635 89
all 20636
imp 20637 89
mp 408 2327 2327
intro 20639
intro 20640
mp 410 2327 20641
intro 20642
dne 20643
+ 15294 5
= 20645 656
imp 20646 89
all 20647
imp 20648 89
imp 20649 89
imp 9715 20650
imp 20651 89
imp 20652 89
all 20653
imp 20654 89
= 6 398
imp 20656 89
= 8826 656
imp 20658 89
all 20659
imp 20660 89
+ 666 183
= 20662 398
imp 20663 89
all 20664
imp 20665 89
imp 20666 89
imp 20661 20667
imp 20668 89
spec 20653 6 2327
imp 12417 89
= 926 5
imp 20672 89
all 20673
imp 20674 89
imp 20671 20675
imp 2828 20676
spec 225 6 2327
spec 20677 398 20678
mp 14449 20679 2327
mp 20657 20680 2327
mp 20661 2327 20681
+ 403 6
= 20683 183
spec 20664 1 2327
+ 663 183
= 20686 1
s 404
s 15279
= 20689 208
refl 20688
law 20691
subst 20690 404 17 2327 20692
addS 403 5
law 20694
subst 20687 20688 183 20693 20695
mp 20684 20685 20696
intro 20697
mp 20666 20682 20698
intro 20699
mp 20669 20670 20700
intro 20701
mp 20655 2327 20702
intro 20703
+ 666 0
= 20705 398
imp 20706 89
all 20707
imp 20708 89
imp 20709 89
imp 16008 20710
imp 20711 89
spec 20653 0 2327
spec 335 127 2327
mp 16008 2327 20714
* 398 208
+ 20716 0
= 20717 183
spec 20707 208 2327
+ 15716 0
= 20720 1
+ 403 398
= 15557 1
+ 64 1
+ 64 183
= 20724 20725
= 1 656
= 1 183
subst 20728 6 398 2327 12428
refl 398
law 20730
subst 20727 398 6 20729 20731
+ 58 6
refl 20733
law 20734
subst 20726 6 398 20732 20735
subst 20723 20683 183 20696 20736
mulS 398 1
law 20738
add0 20716
law 20740
subst 20721 20716 20722 20739 20741
subst 20721 20722 183 20737 20742
mp 20718 20719 20743
intro 20744
mp 20709 20715 20745
intro 20746
mp 20712 20713 20747
intro 20748
mp 20655 2327 20749
intro 20750
mp 20657 20704 20751
intro 20752
dne 20753
mp 20655 2327 20754
intro 20755
gen 20756
mp 407 20644 20757
intro 20758
dne 20759
intro 20760
mp 410 2327 15448
intro 20762
dne 20763
mp 402 20761 20764
mp 20638 2327 20765
intro 20766
gen 20767
mp 413 2327 20768
intro 20769
dne 20770
intro 20771
gen 20772
mp 20587 20627 20773
gen 20774
mp 416 20575 20775
intro 20776
= 8 398
imp 20778 89
all 20779
imp 20780 89
imp 20781 383
imp 344 20782
all 20783
imp 20784 387
imp 20785 89
imp 20786 89
imp 344 20787
imp 20788 89
imp 20789 89
all 20790
imp 20791 89
imp 395 20792
all 20793
imp 10053 383
imp 344 20795
all 20796
imp 20797 215
imp 20798 89
imp 20799 89
imp 344 20800
imp 20801 89
imp 20802 89
all 20803
imp 20804 89
ind 395
= 59 183
imp 20807 89
all 20808
imp 20809 89
imp 10053 20810
imp 344 20811
all 20812
imp 117 89
imp 20813 20814
imp 20815 89
imp 20816 89
imp 335 20817
imp 20818 89
spec 20803 208 2327
mp 10053 10060 2327
mp 10021 10049 20821
intro 20822
dne 20823
intro 20824
intro 20825
gen 20826
mp 20813 2327 20827
mp 117 20828 11772
intro 20829
mp 20816 20608 20830
intro 20831
mp 20819 20820 20832
intro 20833
mp 20805 20806 20834
= 8 656
imp 20836 89
all 20837
imp 20838 89
imp 20839 383
imp 344 20840
all 20841
imp 730 89
imp 20842 20843
imp 20844 89
imp 20845 89
imp 344 20846
imp 20847 89
imp 20848 89
all 20849
imp 20850 89
* 5 183
= 231 20852
imp 20853 89
all 20854
imp 20855 89
* 17 398
= 59 20857
imp 20858 89
all 20859
imp 20860 89
imp 20781 20861
imp 344 20862
all 20863
= 128 20852
imp 20865 89
all 20866
imp 20867 89
imp 20868 89
imp 20864 20869
imp 20870 89
imp 20871 89
imp 20856 20872
imp 20873 89
spec 20849 20151 2327
= 231 183
imp 20876 89
all 20877
imp 20878 89
spec 351 1 2327
spec 350 6 20880
mp 344 20881 2327
spec 335 5 2327
mp 20879 20882 20883
mp 20856 2327 20884
imp 20728 89
= 70 127
imp 20887 89
all 20888
imp 20889 89
= 70 163
imp 20891 89
all 20892
imp 20893 89
imp 20890 20894
spec 364 1 2327
spec 363 5 20896
spec 20895 183 20897
imp 463 274
imp 344 20899
spec 20900 1 2327
mp 344 20901 2327
spec 366 17 18231
spec 224 183 15809
mp 20781 20904 2327
mp 20886 20905 2327
mp 402 20903 20906
mp 379 20902 20907
mp 383 20898 20908
mp 20861 2327 20909
intro 20910
= 64 20852
spec 20859 5 2327
= 5959 20857
subst 1274 1 183 2327 2768
* 1 398
= 403 20916
spec 66 183 2327
spec 20917 5 20918
subst 20914 183 1 20915 20919
mp 20912 20913 20920
intro 20921
mp 20861 2327 20922
intro 20923
mp 20886 20911 20924
intro 20925
dne 20926
intro 20927
intro 20928
gen 20929
mp 20864 2327 20930
= 8 20852
imp 20932 89
all 20933
imp 20934 89
spec 10784 1 10785
spec 12950 20151 20936
mp 136 20937 2327
spec 374 1 2327
spec 373 6 20939
mp 20879 20940 20883
mp 20935 20938 20941
mp 20868 20931 20942
intro 20943
mp 20871 20885 20944
intro 20945
mp 20874 20875 20946
intro 20947
intro 20948
mp 136 2327 2327
intro 20950
intro 20951
mp 388 2327 20952
intro 20953
dne 20954
mp 136 20949 20955
intro 20956
mp 386 2327 2327
intro 20958
intro 20959
mp 388 2327 20960
intro 20961
dne 20962
mp 386 20957 20963
intro 20964
mp 389 2327 2327
intro 20966
intro 20967
mp 391 2327 20968
intro 20969
dne 20970
mp 389 20965 20971
intro 20972
mp 391 2327 12924
intro 20974
dne 20975
mp 344 20973 20976
intro 20977
mp 392 20978 2327
mp 20851 2327 20979
intro 20980
gen 20981
mp 394 2327 20982
intro 20983
dne 20984
intro 20985
gen 20986
mp 20794 20835 20987
gen 20988
mp 397 20777 20989
intro 20990
+ 5842 1
= 20992 69
imp 20993 89
all 20994
imp 20995 89
= 25 5842
imp 20997 89
all 20998
imp 20999 89
= 128 17260
imp 21001 89
all 21002
imp 21003 89
+ 17260 1
= 21005 5
imp 21006 89
all 21007
imp 21008 89
imp 21009 136
imp 21004 21010
spec 12951 5484 12952
spec 21011 59 21012
= 5 5484
spec 11196 5484 11197
= 1 5842
refl 5484
law 21017
subst 21016 5484 5 5485 21018
mp 21014 21015 21019
mp 21000 21013 21020
= 21005 163
imp 21022 89
all 21023
imp 21024 89
imp 344 21025
imp 18051 21026
= 162 2170
imp 21028 89
all 21029
imp 21030 89
imp 123 21031
imp 11688 21032
all 21033
= 2814 127
imp 21035 89
all 21036
imp 21037 89
+ 4202 1
= 21039 163
imp 21040 89
all 21041
imp 21042 89
imp 123 21043
imp 21038 21044
all 21045
all 21046
spec 172 5 2327
spec 21047 5 21048
spec 21034 51 21049
spec 21027 1 21050
mp 14441 21051 14443
mp 344 21052 2327
mp 20996 21021 21053
intro 21054
gen 21055
gen 21056
mp 375 20991 21057
intro 21058
+ 5390 1
= 21060 18937
imp 21061 89
all 21062
imp 21063 89
= 6710 18
imp 21065 89
all 21066
imp 21067 89
imp 21068 11368
all 21069
spec 181 5 2327
spec 21070 1 21071
spec 179 51 21072
= 184 18937
imp 21074 89
all 21075
imp 21076 89
= 21060 183
imp 21078 89
all 21079
imp 21080 89
+ 5395 1
= 21082 398
imp 21083 89
all 21084
imp 21085 89
= 21082 5
imp 21087 89
all 21088
imp 21089 89
imp 2828 21090
imp 21086 21091
+ 6697 1
= 21093 17
imp 21094 89
all 21095
imp 21096 89
= 21093 5
imp 21098 89
all 21099
imp 21100 89
imp 123 21101
imp 21097 21102
all 21103
spec 140 18937 2327
spec 21104 6 21105
spec 21092 9598 21106
= 18937 6
imp 18940 21090
spec 125 18937 2327
spec 21109 6 21110
subst 20728 6 5377 18952 12428
subst 18940 5377 6 21112 18938
mp 21108 21111 21113
mp 21081 21107 21114
= 7 18937
imp 21116 89
all 21117
imp 21118 89
= 760 183
imp 21120 89
all 21121
imp 21122 89
imp 201 2828
imp 21123 21124
spec 8068 208 8069
spec 21125 9598 21126
mp 188 21127 2327
= 208 9598
spec 11789 9598 11790
subst 18964 9598 231 18963 18977
subst 11788 231 9598 21131 18979
mp 21129 21130 21132
mp 21119 21128 21133
mp 21077 21115 21134
mp 21064 21073 21135
intro 21136
gen 21137
gen 21138
mp 368 21059 21139
intro 21140
= 2172 448
imp 21142 89
all 21143
imp 21144 89
* 127 64
= 21146 69
spec 21143 64 2327
* 142 5495
= 21149 1
* 353 5
* 2170 17
= 21152 5959
refl 21151
law 21154
subst 21153 353 17 2327 21155
= 1 21152
spec 6045 5 6607
subst 21157 21151 21146 21158 21155
subst 21150 21151 69 21156 21159
mp 21147 21148 21160
intro 21161
mp 21145 2327 21162
intro 21163
gen 21164
mp 356 2327 21165
intro 21166
dne 21167
intro 21168
gen 21169
gen 21170
gen 21171
mp 365 21141 21172
intro 21173
+ 9490 1
= 21175 69
imp 21176 89
all 21177
imp 21178 89
= 231 9490
imp 21180 89
all 21181
imp 21182 89
= 21175 5
imp 21184 89
all 21185
imp 21186 89
imp 21187 344
imp 21183 21188
spec 10056 9490 10057
spec 21189 59 21190
= 51 9490
spec 10455 9490 10456
= 1 9490
refl 9490
law 21195
subst 21194 9490 51 9572 21196
mp 21192 21193 21197
mp 21183 21191 21198
= 21175 163
imp 21200 89
all 21201
imp 21202 89
imp 344 21203
imp 589 21204
= 16019 2170
imp 21206 89
all 21207
imp 21208 89
imp 123 21209
imp 459 21210
all 21211
spec 16034 5 16035
spec 21212 51 21213
spec 21205 1 21214
mp 340 21215 2327
mp 344 21216 2327
mp 21179 21199 21217
intro 21218
intro 21219
gen 21220
gen 21221
mp 352 21174 21222
intro 21223
imp 112 335
spec 190 0 2327
spec 21225 1 21226
mp 112 21227 2863
gen 21228
mp 336 21224 21229
intro 21230
= 0 239
imp 21232 89
all 21233
imp 21234 89
imp 21235 89
imp 237 21236
imp 21237 89
= 0 289
imp 21239 89
all 21240
imp 21241 89
imp 21242 89
imp 287 21243
imp 21244 89
imp 1108 21245
= 0 303
imp 21247 89
all 21248
imp 21249 89
imp 21250 89
imp 302 21251
imp 21252 89
imp 10374 21253
imp 21254 89
imp 21246 21255
imp 21256 89
imp 14473 21257
imp 250 21258
all 21259
all 21260
imp 21238 89
imp 21261 21262
imp 21263 89
imp 21264 89
imp 21238 21265
imp 21266 89
imp 21267 89
all 21268
imp 21269 89
spec 328 0 2327
* 51 0
s 21272
= 231 21273
imp 21274 89
all 21275
imp 21276 89
* 1 21273
+ 21278 0
= 0 21279
imp 21280 89
all 21281
imp 21282 89
imp 21283 89
imp 21277 21284
imp 21285 89
* 183 0
s 21287
= 7 21288
imp 21289 89
all 21290
imp 21291 89
* 1 21288
+ 21293 5
= 0 21294
imp 21295 89
all 21296
imp 21297 89
imp 21298 89
imp 21292 21299
imp 21300 89
* 281 0
s 21302
= 280 21303
imp 21304 89
all 21305
imp 21306 89
* 1 21303
+ 21308 6
= 0 21309
imp 21310 89
all 21311
imp 21312 89
imp 21313 89
imp 21307 21314
imp 21315 89
imp 882 21316
= 7 21303
imp 21318 89
all 21319
imp 21320 89
+ 21308 5
= 0 21322
imp 21323 89
all 21324
imp 21325 89
imp 21326 89
imp 21321 21327
imp 21328 89
imp 883 21329
imp 21330 89
imp 21317 21331
imp 21332 89
imp 21301 21333
imp 250 21334
all 21335
all 21336
imp 21286 89
imp 21337 21338
imp 21339 89
imp 21340 89
imp 21286 21341
imp 21342 89
spec 21268 0 2327
= 9557 21273
spec 21275 0 2327
= 9557 1
= 1 21273
= 21273 208
mul0 51
law 21350
refl 21273
law 21352
subst 21349 21272 0 21351 21353
subst 21348 21273 51 21354 21353
subst 21347 51 21273 21355 9561
mp 21345 21346 21356
intro 21357
mp 21277 2327 21358
* 0 21273
+ 21360 0
= 0 21361
spec 21281 0 2327
= 1 21361
= 21361 1
+ 0 0
add0 0
law 21367
= 21361 3124
= 21360 1
* 0 51
spec 49 51 2327
= 21360 48
refl 21360
law 21374
subst 21373 21273 51 21354 21375
subst 21370 21371 0 21372 21376
refl 21361
law 21378
subst 21369 21360 0 21377 21379
subst 21365 21366 0 21368 21380
subst 21364 21361 0 21381 21379
mp 21362 21363 21382
intro 21383
mp 21283 21359 21384
intro 21385
mp 21286 2327 21386
mp 21337 2327 9644
mp 21286 21388 21386
intro 21389
mp 21340 21387 21390
intro 21391
mp 21343 21344 21392
intro 21393
mp 21270 21271 21394
intro 21395
gen 21396
mp 331 21231 21397
intro 21398
spec 8068 1 8069
spec 2830 5 21400
spec 9111 1 9112
mp 123 21402 2327
mp 202 21403 2327
mp 201 21401 21404
mp 219 21405 2327
mp 9621 9622 21406
intro 21407
dne 21408
intro 21409
intro 21410
gen 21411
gen 21412
mp 230 21399 21413
intro 21414
mp 207 20466 2327
= 657 127
imp 21417 89
all 21418
imp 21419 89
spec 21418 1 2327
+ 656 5
= 21422 1
= 1 148
refl 150
law 21425
subst 21424 150 17 2327 21426
subst 7717 17 150 21427 7725
= 21422 143
+ 51 5391
+ 127 208
+ 142 6
= 1 21432
= 21432 1
+ 142 5377
= 21435 1
+ 51 6709
= 21437 231
spec 6072 1 6073
refl 6688
law 21440
subst 21438 128 5391 21439 21441
spec 11846 1 11852
subst 21436 6688 21430 21442 21443
= 21432 143
refl 21431
law 21446
subst 21445 208 231 18979 21447
subst 21434 6687 21430 21444 21448
subst 21433 21431 21430 21449 21447
+ 5357 1
+ 6685 5
= 21452 1
+ 6685 1
= 21454 11845
spec 18398 127 18399
spec 21455 1 21456
subst 21453 6688 21430 21442 21457
= 21422 13
refl 760
law 21460
subst 21459 398 5357 17423 21461
subst 21423 21451 21430 21458 21462
subst 21423 21430 21431 21450 21463
subst 21429 208 5 9679 21464
subst 21423 150 17 21428 21465
mp 2821 21421 21466
intro 21467
mp 21420 2327 21468
intro 21469
gen 21470
mp 211 21416 21471
intro 21472
dne 21473
mp 2824 2327 21474
intro 21475
= 127 128
subst 21477 0 1 3115 6411
subst 8351 25 5 2327 21478
mp 37 2327 21479
intro 21480
dne 21481
mp 2824 2327 21482
intro 21483
mp 207 21476 21484
intro 21485
dne 21486
mp 2824 2327 21487
intro 21488
gen 21489
mp 122 2327 21490
intro 21491
dne 21492
intro 21493
intro 21494
gen 21495
gen 21496
mp 226 21415 21497
intro 21498
imp 201 89
imp 21500 12907
all 21501
imp 221 21502
all 21503
imp 112 89
imp 21505 10053
all 21506
ind 221
mp 112 2327 2863
intro 21509
dne 21510
intro 21511
gen 21512
mp 21507 21508 21513
spec 189 17 11821
imp 20843 463
spec 21516 1 2327
= 657 6
imp 21518 89
all 21519
imp 21520 89
imp 730 21521
spec 190 17 2327
spec 21522 1 21523
mp 136 21524 2327
subst 8065 208 5 9679 21525
mp 2824 2327 21526
intro 21527
mp 387 21517 21528
mp 379 21515 21529
subst 20839 208 5 9679 21530
mp 12942 2327 21531
intro 21532
gen 21533
mp 211 21416 21534
intro 21535
dne 21536
mp 12907 2327 21537
intro 21538
spec 112 6 2327
subst 20781 0 1 3115 21540
mp 12907 2327 21541
intro 21542
mp 207 21539 21543
intro 21544
dne 21545
intro 21546
gen 21547
intro 21548
gen 21549
mp 21504 21514 21550
mp 222 21499 21551
intro 21552
= 208 0
imp 21554 89
= 6 208
imp 21556 89
all 21557
imp 21558 89
imp 21555 21559
imp 213 21560
all 21561
imp 10016 89
= 0 208
imp 21564 89
all 21565
imp 21566 89
imp 21563 21567
ind 213
mp 10016 2327 2477
intro 21570
dne 21571
intro 21572
mp 21568 21569 21573
spec 21557 1 2327
mp 11787 21575 11793
intro 21576
intro 21577
intro 21578
gen 21579
mp 21562 21574 21580
mp 214 21553 21581
intro 21582
mp 201 21401 2327
spec 124 5 10061
subst 2695 5 1 2327 2704
mp 1274 21585 21586
mp 219 21584 21587
mp 9621 9622 21588
intro 21589
intro 21590
gen 21591
gen 21592
mp 205 21583 21593
intro 21594
nz 1
law 21596
+ 5 208
= 21598 11300
+ 1 6
= 21600 3124
= 6 0
imp 21601 21602
+ 1 183
= 21604 13
= 183 5
imp 21605 21606
all 21607
spec 46 208 2327
spec 21608 0 21609
spec 21603 5 21610
+ 17 6
= 21612 1
subst 18922 5 11300 11308 2327
+ 17 5377
= 21615 1
+ 17 231
= 21617 18931
spec 16712 51 16713
spec 21618 1 21619
subst 21616 17877 18919 18929 21620
= 21612 25
refl 21598
law 21623
subst 21622 208 231 18979 21624
subst 21613 17876 18919 21621 21625
subst 21613 18919 7 18957 21626
subst 21613 7 11300 21614 21627
mp 21599 21611 21628
mp 21554 21597 21629
mp 89 2327 21630
intro 21631
gen 21632
mp 194 2327 21633
intro 21634
dne 21635
intro 21636
gen 21637
mp 197 21595 21638
intro 21639
spec 21121 1 2327
+ 398 5
= 21642 208
= 1 150
refl 25
law 21645
subst 21644 25 5 2327 21646
subst 2695 5 25 21647 2704
= 21642 1
+ 51 42
s 25
s 150
= 1 21652
= 21652 1
+ 42 51
+ 7070 51
= 21656 1
+ 1 5355
spec 17878 17 17880
+ 1 5390
+ 5 5395
= 21661 8
refl 21660
law 21663
subst 21662 5390 5355 5394 21664
+ 7070 1
= 21666 16710
spec 22 17 16425
spec 21667 51 21668
subst 21657 21660 21658 21665 21669
subst 21657 21658 21650 21659 21670
s 42
= 1 21656
+ 42 0
s 21674
+ 7070 0
s 21676
= 21677 208
add0 42
law 21679
refl 21675
law 21681
subst 21678 21674 42 21680 21682
addS 42 0
law 21684
subst 21657 21675 21672 21683 21685
refl 21655
law 21687
subst 21673 21655 21672 21686 21688
= 21652 208
refl 21651
law 21691
subst 21690 25 42 7102 21692
subst 21654 21672 21655 21689 21693
subst 21654 21655 21650 21671 21694
subst 21653 21651 21650 21695 21692
+ 5357 5
= 21697 1
+ 51 150
= 21699 231
refl 18931
law 21701
subst 21700 25 42 7102 21702
= 21451 6688
spec 18398 17 18399
spec 21704 1 21705
subst 21698 18931 21650 21703 21706
= 21642 13
refl 184
law 21709
subst 21708 183 5355 5413 21710
subst 21649 18930 21650 21707 21711
subst 21649 21650 21651 21696 21712
subst 21643 25 5 21648 21713
mp 185 21641 21714
intro 21715
mp 21123 2327 21716
intro 21717
gen 21718
mp 122 2327 21719
intro 21720
dne 21721
intro 21722
gen 21723
gen 21724
mp 191 21640 21725
intro 21726
spec 145 1 2327
+ 128 5
= 21729 18
= 6710 128
= 6709 127
imp 21731 21732
= 13960 8
= 10934 5
imp 21734 21735
all 21736
spec 40 128 2327
spec 21737 17 21738
spec 21733 5 21739
+ 6709 17
= 21741 1
+ 1 7070
+ 148 5
= 1 21744
= 21744 1
+ 6649 5
= 21747 1
+ 5 5391
spec 32 127 16728
+ 17 6709
= 21751 25
refl 16710
law 21753
subst 21752 128 5391 21439 21754
+ 6649 1
+ 17 143
= 21756 21757
spec 16383 127 16384
spec 21758 1 21759
subst 21748 16710 21749 21755 21760
subst 21748 21749 21743 21750 21761
= 21744 13
refl 174
law 21764
subst 21763 150 7070 7377 21765
subst 21746 21666 21743 21762 21766
subst 21745 174 21743 21767 21765
+ 5391 5
+ 5 142
+ 21770 17
= 21771 1
+ 1 150
+ 5 148
= 21774 8
refl 21773
law 21776
subst 21775 150 7070 7377 21777
+ 21770 1
= 21779 6691
spec 22 127 16425
spec 21780 5 21781
subst 21772 21773 21743 21778 21782
= 21741 42
refl 21729
law 21785
subst 21784 128 5391 21439 21786
subst 21742 21769 21743 21783 21787
subst 21742 21743 174 21768 21788
subst 21742 174 18 2327 21789
mp 21730 21740 21790
mp 129 21728 21791
intro 21792
mp 147 2327 21793
intro 21794
gen 21795
mp 177 2327 21796
intro 21797
dne 21798
intro 21799
gen 21800
gen 21801
gen 21802
mp 182 21727 21803
intro 21804
+ 1872 1
= 21806 161
imp 21807 89
all 21808
imp 21809 89
+ 6508 1
= 21811 1872
imp 21812 89
all 21813
imp 21814 89
+ 3116 2172
+ 1872 21816
= 21817 161
spec 21813 21816 2327
+ 1906 64
+ 6508 21820
= 21821 1768
= 1 11703
refl 571
law 21824
subst 21823 571 142 2327 21825
subst 15248 142 571 21826 15250
* 11703 5
+ 1906 21828
+ 6508 21829
* 11703 1
= 21830 21831
= 1 6709
refl 128
law 21834
subst 21833 128 17 2327 21835
subst 7717 17 128 21836 7725
= 21830 1
+ 3116 1674
+ 5973 21839
+ 64 21840
* 571 128
* 11703 6709
= 1 21843
= 21843 1
+ 5 464
* 21846 5391
+ 17 266
* 21848 21770
= 21849 1
+ 64 3116
+ 5973 1674
+ 21851 21852
+ 5495 1906
+ 1010 5913
+ 21854 21855
= 21856 1
+ 3116 21852
+ 64 21858
+ 1906 21855
+ 5495 21860
= 21861 17101
+ 1906 6056
+ 1010 18383
= 21863 21864
spec 19383 5973 19384
spec 21865 1674 21866
refl 21859
law 21868
subst 21862 21858 21840 21867 21869
+ 21854 1
+ 5495 18383
= 21871 21872
spec 17207 3116 17208
spec 21873 21852 21874
subst 21857 21859 21841 21870 21875
* 5 5391
* 464 5391
+ 21877 21878
* 17 21770
* 266 21770
+ 21880 21881
= 21882 1
+ 21851 21878
+ 21854 21881
= 21885 21871
= 21881 1
+ 1111 1872
+ 1056 6508
= 21889 1
+ 5973 1872
+ 1010 6508
= 21892 6056
spec 5967 127 5968
refl 21891
law 21895
subst 21893 1872 1674 21894 21896
+ 1 6508
= 21889 21898
refl 21888
law 21900
subst 21899 1111 5973 5984 21901
subst 21890 21891 21852 21897 21902
* 266 8
+ 1056 1058
= 21904 21905
* 614 8
+ 1074 1076
= 21907 21908
all 21909
spec 74 464 2327
spec 21910 1 21911
spec 21906 127 21912
subst 21887 21888 21852 21903 21913
refl 21884
law 21915
subst 21886 21878 21852 21914 21916
+ 1 21881
= 21882 21918
= 21880 1
+ 59 3116
+ 69 1906
= 21922 19223
refl 21921
law 21924
subst 21923 59 64 18443 21925
spec 16491 1 16492
spec 72 127 21927
subst 21920 21921 21851 21926 21928
refl 21879
law 21930
subst 21919 21877 21851 21929 21931
subst 21883 21884 21853 21917 21932
* 21848 1
+ 70 1058
= 21934 21935
* 150 1
+ 353 59
= 21937 21938
all 21939
spec 80 5 2327
spec 21940 464 21941
spec 21936 5391 21942
subst 21850 21879 21853 21933 21943
subst 21850 21853 21841 21876 21944
* 21846 128
* 21848 6709
= 21947 21934
refl 21946
law 21949
subst 21948 128 5391 21439 21950
* 1 6709
= 21843 21952
spec 5332 5 5333
refl 21842
law 21955
subst 21953 571 21846 21954 21956
subst 21845 21946 21847 21951 21957
subst 21845 21847 21841 21945 21958
subst 21844 21842 21841 21959 21956
+ 5973 3116
+ 64 21961
+ 1674 21962
+ 1010 1906
+ 5495 21964
+ 5913 21965
= 21966 1
+ 1674 21961
+ 64 21968
+ 5913 21964
+ 5495 21970
= 21971 17101
= 21970 1
+ 1674 3116
+ 5973 21974
+ 5913 1906
+ 1010 21976
= 21977 6056
+ 5913 1
+ 1 5913
= 21979 21980
spec 15 1674 2327
spec 21981 3116 21982
refl 21975
law 21984
subst 21978 21974 21839 21983 21985
+ 5913 6056
+ 1010 21979
= 21987 21988
+ 4033 8
+ 4033 1
+ 5 21991
= 21990 21992
all 21993
spec 34 1674 2327
spec 21994 5973 21995
spec 21989 3116 21996
subst 21973 21975 21840 21986 21997
refl 21969
law 21999
subst 21972 21968 21840 21998 22000
+ 5913 17101
+ 5495 21979
= 22002 22003
spec 21994 64 21995
spec 22004 21961 22005
subst 21967 21969 21841 22001 22006
* 571 1
+ 3116 22008
+ 1674 22009
+ 5913 21829
= 22011 21979
= 21829 1
+ 64 5973
+ 3116 22014
+ 5495 1010
+ 1906 22016
= 22017 1
+ 3116 5973
+ 64 22019
+ 1906 1010
+ 5495 22021
= 22022 17101
spec 19224 5973 19225
refl 22020
law 22025
subst 22023 22019 21961 22024 22026
+ 1906 17101
= 22028 21872
spec 19383 64 19384
spec 22029 5973 22030
subst 22018 22020 21962 22027 22031
= 21829 18383
= 21828 1
* 21846 1
* 21848 5
= 22036 1
+ 59 1111
+ 69 1056
= 22039 1
+ 64 1111
+ 5495 1056
= 22042 17101
refl 22041
law 22044
subst 22043 1111 5973 5984 22045
= 22039 16931
refl 22038
law 22048
subst 22047 59 64 18443 22049
subst 22040 22041 22014 22046 22050
spec 21936 1 21942
subst 22037 22038 22014 22051 22052
= 21828 64
refl 22008
law 22055
subst 22054 571 21846 21954 22056
subst 22034 22035 22014 22053 22057
refl 22009
law 22059
subst 22033 22008 22014 22058 22060
subst 22013 22015 21962 22032 22061
refl 22010
law 22063
subst 22012 22009 21962 22062 22064
+ 1 21829
= 21830 22066
+ 1872 22009
refl 22068
law 22069
subst 22067 1872 1674 21894 22070
subst 21838 22010 21963 22065 22071
subst 21838 21963 21841 22007 22072
subst 21838 21841 21842 21960 22073
subst 21832 128 17 21837 22074
subst 21822 571 142 21827 22075
mp 21818 21819 22076
intro 22077
mp 21815 2327 22078
intro 22079
gen 22080
mp 131 2327 22081
intro 22082
dne 22083
mp 21810 2327 22084
intro 22085
gen 22086
mp 146 2327 22087
intro 22088
dne 22089
intro 22090
intro 22091
gen 22092
gen 22093
gen 22094
gen 22095
mp 173 21805 22096
intro 22097
+ 6646 1
= 22099 148
imp 22100 89
all 22101
imp 22102 89
+ 1307 1
= 22104 6646
imp 22105 89
all 22106
imp 22107 89
+ 6646 8
= 22109 148
spec 22106 8 2327
+ 1307 18
= 22112 5391
= 22112 11704
= 22112 1
+ 5 6682
+ 1 22116
+ 571 128
+ 11703 6709
= 1 22119
= 22119 1
+ 21846 5391
+ 21848 21770
= 22123 1
+ 1 6682
+ 5 22125
spec 32 6682 16728
+ 464 5391
+ 5 22128
+ 266 21770
+ 17 22130
= 22131 25
= 22130 1
+ 1 6646
+ 5 1307
= 22135 8
spec 5332 127 5333
refl 22134
law 22138
subst 22136 6646 6682 22137 22139
spec 5349 1 5350
spec 6669 127 22141
subst 22133 22134 22125 22140 22142
refl 22129
law 22144
subst 22132 22128 22125 22143 22145
+ 21848 1
+ 17 5318
= 22147 22148
spec 16383 464 16384
spec 22149 5391 22150
subst 22124 22129 22126 22146 22151
subst 22124 22126 22117 22127 22152
+ 21846 128
+ 21848 6709
= 22155 22147
refl 22154
law 22157
subst 22156 128 5391 21439 22158
+ 1 6709
= 22119 22160
refl 22118
law 22162
subst 22161 571 21846 21954 22163
subst 22121 22154 22122 22159 22164
subst 22121 22122 22117 22153 22165
subst 22120 22118 22117 22166 22163
+ 6682 13
+ 142 266
+ 22169 16434
= 22170 1
+ 1 21846
+ 127 22172
+ 5 21848
+ 142 22174
= 22175 1
+ 127 21846
+ 1 22177
+ 142 21848
+ 5 22179
= 22180 8
+ 142 25
= 22182 21757
spec 11850 5 11851
spec 22183 464 22184
refl 22178
law 22186
subst 22181 22177 22116 22185 22187
spec 6692 21846 16866
subst 22176 22178 22117 22188 22189
+ 464 13
+ 127 22191
+ 266 16434
+ 142 22193
= 22194 143
= 22193 1
+ 1 571
+ 5 11703
= 22198 8
refl 22197
law 22200
subst 22199 571 21846 21954 22201
spec 6669 5 22141
subst 22196 22197 22172 22202 22203
refl 22192
law 22205
subst 22195 22191 22172 22204 22206
+ 22169 1
+ 142 5318
= 22208 22209
+ 571 1
= 22211 11847
all 22212
spec 23 127 2327
spec 22213 464 22214
spec 22210 13 22215
subst 22171 22192 22173 22207 22216
subst 22171 22173 22117 22190 22217
+ 6682 8
+ 22169 18
= 22220 22208
refl 22219
law 22222
subst 22221 8 13 16670 22223
+ 1 18
= 22112 22225
refl 22109
law 22227
subst 22226 6646 6682 22137 22228
subst 22115 22219 22168 22224 22229
subst 22115 22168 22117 22218 22230
subst 22115 22117 22118 22167 22231
subst 22114 128 17 21837 22232
subst 22113 571 142 21827 22233
mp 22110 22111 22234
intro 22235
mp 22108 2327 22236
intro 22237
gen 22238
mp 131 2327 22239
intro 22240
dne 22241
mp 22103 2327 22242
intro 22243
gen 22244
mp 146 2327 22245
intro 22246
dne 22247
intro 22248
intro 22249
gen 22250
gen 22251
gen 22252
gen 22253
mp 160 22098 22254
intro 22255
= 6690 17
spec 21036 8 2327
+ 464 18
= 22259 1
= 22259 13
= 1 10934
subst 22262 6709 127 2327 14089
refl 127
law 22264
subst 18190 127 6709 22263 22265
+ 1 21770
+ 10934 5
= 1 22268
= 22268 1
+ 14257 5
= 22271 1
+ 5 6071
spec 32 142 16728
+ 17 571
= 22275 25
spec 6139 1 6140
refl 6691
law 22278
subst 22276 143 6071 22277 22279
+ 14257 1
+ 17 2814
= 22281 22282
spec 16383 142 16384
spec 22283 1 22284
subst 22272 6691 22273 22280 22285
subst 22272 22273 22267 22274 22286
= 22268 13
spec 6139 5 6140
refl 6710
law 22290
subst 22288 6709 21770 22289 22291
subst 22270 21779 22267 22287 22292
subst 22269 6710 22267 22293 22291
+ 142 13
+ 464 16434
= 22296 1
+ 5 10934
= 22298 8
refl 22160
law 22300
subst 22299 6709 21770 22289 22301
spec 6670 1 6671
spec 11849 5 22303
subst 22297 22160 22267 22302 22304
= 22259 2814
refl 6690
law 22307
subst 22306 8 13 16670 22308
subst 22260 22295 22267 22305 22309
subst 22260 22267 6710 22294 22310
subst 22261 6709 127 22266 22311
subst 22260 128 17 21837 22312
mp 22257 22258 22313
intro 22314
mp 21038 2327 22315
intro 22316
gen 22317
mp 131 2327 22318
intro 22319
dne 22320
mp 11368 2327 22321
intro 22322
gen 22323
mp 131 2327 22324
intro 22325
dne 22326
intro 22327
intro 22328
gen 22329
gen 22330
gen 22331
mp 141 22256 22332
intro 22333
= 11300 1
spec 121 0 2327
= 5398 1
subst 22337 5 1 2327 11305
mp 22335 22336 22338
intro 22339
intro 22340
gen 22341
gen 22342
mp 126 22334 22343
intro 22344
= 9598 208
spec 115 51 2327
subst 1272 208 231 18979 11793
subst 18965 231 208 22348 18963
mp 22346 22347 22349
intro 22350
gen 22351
mp 118 22345 22352
intro 22353
spec 110 1 2327
spec 3 1 2327
mp 3 22355 22356
intro 22357
gen 22358
mp 113 22354 22359
intro 22360
= 3124 1
spec 105 0 2327
mp 22362 22363 18969
intro 22364
gen 22365
mp 108 22361 22366
intro 22367
* 1 0
= 22369 0
spec 100 0 2327
mul0 1
law 22372
mp 22370 22371 22373
intro 22374
gen 22375
mp 103 22368 22376
intro 22377
spec 95 1 2327
mp 56 22379 16994
intro 22380
gen 22381
mp 98 22378 22382
intro 22383
spec 90 51 2327
mp 53 22385 16535
intro 22386
gen 22387
mp 93 22384 22388
intro 22389
* 69 208
* 5 208
* 17 22392
= 22391 22393
imp 84 22394
all 22395
* 59 0
* 5 22369
= 22397 22398
ind 84
* 69 0
= 22401 1
= 7424 70
= 1 7432
refl 22369
law 22405
subst 22404 22369 0 22373 22406
refl 7432
law 22408
subst 22403 0 22369 22407 22409
= 1 7424
mul0 5
law 22412
subst 22411 7432 0 22413 22409
subst 2468 7432 22398 22410 22414
mul0 59
law 22416
subst 22402 0 22398 22415 22417
mp 22399 22400 22418
* 448 6
= 22420 1
+ 82 69
* 448 5
+ 22423 448
= 22424 1
+ 83 69
+ 19631 448
= 22427 1
+ 59 5
* 17 22429
+ 69 17
* 127 22431
= 22432 353
* 17 6
= 1 22434
mulS 5 1
law 22436
refl 22392
law 22438
subst 22435 22392 22429 22437 22439
refl 22430
law 22441
subst 22433 22429 22392 22440 22442
= 1 22432
* 127 1625
+ 19631 353
= 22445 22446
spec 6063 59 6064
spec 22447 5 22448
subst 22444 22430 22426 22449 22442
subst 22428 22430 22393 22443 22450
= 22424 18728
refl 22422
law 22453
subst 22452 82 83 2327 22454
subst 22425 22426 22393 22451 22455
mulS 69 1
law 22457
subst 22421 22422 22393 22456 22458
intro 22459
gen 22460
mp 22396 22419 22461
gen 22462
gen 22463
mp 87 22390 22464
intro 22465
* 1336 5
= 22467 1
* 1 18
* 5 1336
= 22470 1
+ 5959 64
+ 3116 5495
= 22473 1
+ 70 64
+ 163 5495
= 22476 2275
spec 66 1 2327
spec 65 5 22478
refl 22475
law 22480
subst 22477 64 59 22479 22481
+ 1 5495
= 22473 22483
spec 65 17 22478
refl 22472
law 22486
subst 22484 5959 70 22485 22487
subst 22474 22475 77 22482 22488
* 5 128
+ 3116 59
= 22490 22491
spec 73 17 16527
spec 22492 5 22493
subst 22471 22472 77 22489 22494
* 1336 1
* 1 1336
= 22496 22497
spec 66 18 2327
spec 22498 1 22499
subst 22468 22469 77 22495 22500
gen 22501
gen 22502
gen 22503
mp 81 22466 22504
intro 22505
* 17 21598
* 17 208
+ 69 22508
= 22507 22509
imp 72 22510
all 22511
* 5 3124
+ 59 7432
= 22513 22514
ind 72
* 17 11300
= 22517 1
= 69 1
+ 59 0
+ 69 0
= 22521 1625
refl 22520
law 22523
subst 22522 0 7432 22414 22524
= 1 22521
add0 59
law 22527
subst 22526 22520 59 22528 22524
subst 22519 22520 22514 22525 22529
= 22517 70
refl 22513
law 22532
subst 22531 3124 1 18969 22533
subst 22518 59 22514 22530 22534
mp 22515 22516 22535
* 127 21612
= 22537 1
* 17 9
s 18
* 127 22540
= 22541 1
+ 68 17
* 127 18
+ 22544 127
= 22545 1
+ 71 17
+ 448 163
+ 22548 127
= 22549 1
+ 70 17
+ 69 22551
+ 163 127
+ 448 22553
+ 448 1
= 22554 22555
* 127 6
= 1 22557
mulS 17 1
law 22559
refl 22508
law 22561
subst 22558 22508 22551 22560 22562
refl 22552
law 22564
subst 22556 22551 22508 22563 22565
+ 22548 1
+ 448 2275
= 22567 22568
+ 6300 5
+ 22570 1
+ 6300 8
= 22571 22572
all 22573
spec 23 69 2327
spec 22574 70 22575
spec 22569 17 22576
subst 22550 22552 22509 22566 22577
= 22545 5391
refl 22543
law 22580
subst 22579 68 71 2327 22581
subst 22546 22547 22509 22578 22582
mulS 17 8
law 22584
subst 22542 22543 22509 22583 22585
= 22537 353
addS 5 1
law 22588
refl 22507
law 22590
subst 22587 21598 9 22589 22591
subst 22538 22539 22509 22586 22592
intro 22593
gen 22594
mp 22512 22536 22595
gen 22596
gen 22597
mp 75 22506 22598
intro 22599
= 22392 20490
imp 65 22601
all 22602
= 22369 48
ind 65
= 7432 1
subst 10747 48 0 10745 10749
subst 22606 0 48 22607 22373
mp 22604 22605 22608
= 22434 1
= 22431 1
+ 64 5
* 6 17
= 1 22613
spec 62 1 2327
spec 61 5 22615
refl 20490
law 22617
subst 22614 20490 22612 22616 22618
= 22431 42
refl 22429
law 22621
subst 22620 59 64 2327 22622
subst 22611 22612 20490 22619 22623
subst 22610 22429 20490 22624 22437
intro 22625
gen 22626
mp 22603 22609 22627
gen 22628
mp 67 22600 22629
intro 22630
* 6 208
+ 22392 208
= 22632 22633
imp 61 22634
all 22635
+ 22369 0
= 20609 22637
ind 61
= 20613 1
+ 7432 0
= 1 22641
add0 22369
law 22643
refl 22637
law 22645
subst 22642 22637 22369 22644 22646
subst 2468 22369 22637 22647 22407
subst 22640 0 22637 22648 20617
mp 22638 22639 22649
* 183 6
= 22651 1
+ 19188 183
= 22653 1
+ 60 6
+ 69 5
+ 22656 183
= 22657 1
+ 60 5
s 22659
+ 22656 17
s 22661
= 22662 1
+ 22429 1
s 22664
+ 22431 5
s 22666
= 22667 1
+ 22429 208
+ 22431 6
= 22670 21600
refl 22669
law 22672
subst 22671 22429 22392 22440 22673
= 1 22670
addS 22429 1
law 22676
subst 22675 22669 22665 22677 22673
subst 22668 22669 22633 22674 22678
= 22662 208
+ 22656 1
+ 1625 5
= 22681 22682
+ 541 1
+ 22555 5
= 22684 22685
all 22686
spec 29 59 2327
spec 22687 1 22688
spec 22683 5 22689
refl 22660
law 22691
subst 22680 22659 22664 22690 22692
subst 22663 22665 22633 22679 22693
addS 60 5
law 22695
subst 22658 22660 22633 22694 22696
= 22653 21604
subst 22698 58 60 2327 20735
subst 22654 22655 22633 22697 22699
mulS 6 1
law 22701
subst 22652 20733 22633 22700 22702
intro 22703
gen 22704
mp 22636 22650 22705
gen 22706
mp 63 22631 22707
intro 22708
* 51 208
= 22710 208
imp 56 22711
all 22712
= 21272 0
ind 56
mp 22714 22715 21351
* 51 6
= 22717 1
+ 55 51
+ 232 51
= 22720 1
+ 55 0
s 22722
+ 232 0
s 22724
= 22725 1
s 55
= 233 208
refl 22727
law 22729
subst 22728 55 1 2327 22730
= 22725 208
add0 55
law 22733
refl 22723
law 22735
subst 22732 22722 55 22734 22736
subst 22726 22727 208 22731 22737
addS 55 0
law 22739
subst 22721 22723 208 22738 22740
mulS 51 1
law 22742
subst 22718 22719 208 22741 22743
intro 22744
gen 22745
mp 22713 22716 22746
mp 57 22709 22747
intro 22748
= 5484 1
+ 22369 1
+ 7432 5
= 22752 1
= 22752 13
refl 22751
law 22755
subst 22754 22369 0 22373 22756
subst 22753 2 1 22356 22757
mulS 1 0
law 22759
subst 22750 22751 1 22758 22760
gen 22761
mp 54 22749 22762
intro 22763
* 0 208
= 22765 0
imp 49 22766
all 22767
= 2706 0
ind 49
mp 22769 22770 2771
* 0 6
= 22772 1
+ 48 0
+ 10746 0
= 22775 1
add0 48
law 22777
subst 22776 48 0 2327 22778
mulS 0 1
law 22780
subst 22773 22774 0 22779 22781
intro 22782
gen 22783
mp 22768 22771 22784
mp 50 22764 22785
intro 22786
= 128 25
imp 22788 7714
= 143 8
= 142 5
imp 22790 22791
all 22792
spec 40 17 2327
spec 22793 5 22794
spec 22789 1 22795
= 150 1
= 7070 1
spec 14 5 18962
subst 22798 13 8 22799 2327
subst 22797 42 8 22800 7102
mp 36 22796 22801
intro 22802
gen 22803
gen 22804
gen 22805
mp 47 22787 22806
intro 22807
+ 17 208
= 22809 21598
imp 22810 37
imp 38 22811
all 22812
= 11300 3124
imp 22814 119
ind 38
subst 22337 3124 1 18969 2327
subst 4359 11300 1 22817 11308
intro 22818
mp 22815 22816 22819
= 21651 9
inj 25 8
law 22822
+ 127 6
= 22824 1
subst 22825 21598 9 22589 2327
= 1 22824
addS 17 1
law 22828
refl 22809
law 22830
subst 22827 22809 21651 22829 22831
subst 21654 22809 9 22826 22832
mp 22821 22823 22833
mp 36 2327 22834
intro 22835
intro 22836
gen 22837
mp 22813 22820 22838
gen 22839
gen 22840
mp 41 22808 22841
intro 22842
+ 127 18
= 22844 1
+ 1336 5
= 22846 1
+ 16434 1
+ 11830 1
= 22849 17128
spec 16383 17 16384
spec 22850 1 22851
= 22846 13
spec 5392 5 5393
refl 19
law 22855
subst 22853 18 16434 22854 22856
subst 22847 22848 31 22852 22857
= 1 22846
+ 1336 1
= 22860 17127
spec 6712 5 6713
spec 22861 1 22862
subst 22859 19 20 22863 22856
subst 22845 19 31 22858 22864
gen 22865
gen 22866
gen 22867
mp 35 22843 22868
intro 22869
+ 17 13
+ 150 17
= 1 22872
spec 6712 1 6713
spec 16382 5 22874
refl 26
law 22876
subst 22873 26 22871 22875 22877
= 22844 128
refl 20
law 22880
subst 22879 8 13 16670 22881
subst 22845 22871 26 22878 22882
subst 22847 20 26 22883 22863
gen 22884
gen 22885
gen 22886
mp 30 22870 22887
intro 22888
+ 18 208
+ 17 21598
= 22890 22891
imp 21 22892
all 22893
+ 8 0
+ 5 3124
= 22895 22896
ind 21
+ 18 0
= 22899 1
= 18 25
refl 3124
law 22902
subst 11301 3124 1 18969 22903
refl 8
law 22905
subst 22901 1 3124 22904 22906
add0 8
law 22908
subst 22900 8 22896 22907 22909
mp 22897 22898 22910
+ 1336 6
= 22912 1
s 19
s 22846
= 22915 1
s 20
s 22844
= 22918 1
+ 17 9
+ 127 22540
= 22921 128
= 1 21612
subst 22923 21598 9 22589 21624
refl 22920
law 22925
subst 22922 9 21598 22924 22926
= 1 22921
addS 17 8
law 22929
subst 22928 22920 22917 22930 22926
subst 22919 22920 22891 22927 22931
= 22915 208
refl 22914
law 22934
subst 22933 19 20 2327 22935
subst 22916 22917 22891 22932 22936
addS 18 1
law 22938
subst 22913 22914 22891 22937 22939
intro 22940
gen 22941
mp 22894 22911 22942
gen 22943
gen 22944
mp 24 22889 22945
intro 22946
= 21598 18914
imp 14 22948
all 22949
= 3124 2
ind 14
+ 0 5
= 1 22953
refl 2
law 22955
subst 22954 2 1 22356 22956
subst 22335 1 2 22957 18969
mp 22951 22952 22958
= 22540 1
s 13
= 1 18917
spec 11 1 2327
spec 10 5 22963
subst 22962 18914 22961 22964 18981
= 22540 208
refl 9
law 22967
subst 22966 8 13 2327 22968
subst 22960 22961 18914 22965 22969
subst 21613 9 18914 22970 22589
intro 22971
gen 22972
mp 22950 22959 22973
gen 22974
mp 16 22947 22975
intro 22976
+ 6 208
s 21598
= 22978 22979
imp 10 22980
all 22981
+ 208 0
= 22983 18966
ind 10
+ 6 0
= 22986 1
subst 21556 1 3124 22904 11793
add0 208
law 22989
subst 22987 208 18966 22988 22990
mp 22984 22985 22991
+ 183 6
= 22993 1
s 7
s 18920
= 22996 1
s 9
s 22540
= 22999 208
refl 22998
law 23001
subst 23000 9 21598 22924 23002
= 22996 208
refl 22995
law 23005
subst 23004 7 9 2327 23006
subst 22997 22998 22979 23003 23007
addS 6 1
law 23009
subst 22994 22995 22979 23008 23010
intro 23011
gen 23012
mp 22982 22992 23013
gen 23014
mp 12 22977 23015
intro 23016
+ 0 208
= 23018 208
imp 3 23019
all 23020
= 21366 0
ind 3
mp 23022 23023 21368
+ 0 6
= 23025 1
s 2
s 22953
= 23028 208
refl 23027
law 23030
subst 23029 2 1 2327 23031
addS 0 1
law 23033
subst 23026 23027 208 23032 23034
intro 23035
gen 23036
mp 23021 23024 23037
mp 4 23017 23038"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))) → False)) → False) → False)) → False)))))))) → (((∀ n0 : Nat, ((∀ n1 : Nat, (((((n0 = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False))) → False)) → False)) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False))) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))) → False)) → False)) → False)) → False) → (n1 = n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False))) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False))) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False))))) → ((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False)))))) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5)))))))))))) → ((∀ n0 : Nat, (∃ n1 : Nat, (((n0 = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5)))))))))) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6)))))))))) → (∃ n3 : Nat, ((n1 + n3) = n2))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6)))))))))) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7)))))))))) → (∃ n4 : Nat, ((n1 + n4) = n3))))))) → ((((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6)))))))))) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7)))))))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))) → (n1 = n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6)))))))))) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7)))))))))) → (∃ n4 : Nat, ((n1 + n4) = n3))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∃ n3 : Nat, ((n1 * n3) = n2))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6)))))))))) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7)))))))))) → (∃ n4 : Nat, ((n1 + n4) = n3))))) → ((∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))))) → (∃ n3 : Nat, ((n1 * n3) = n2))))))))))) :=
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
