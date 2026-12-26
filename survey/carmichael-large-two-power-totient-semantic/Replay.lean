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
z
s 1
s 2
= 0 3
bot
imp 4 5
v n0
+ 3 7
v n1
* 2 9
s 10
= 8 11
imp 12 5
all 13
imp 14 5
v n2
* 7 11
+ 17 2
= 16 18
imp 19 5
all 20
imp 21 5
imp 22 5
imp 15 23
imp 24 5
s 16
+ 26 7
v n9
= 27 28
imp 29 5
all 30
imp 31 5
s 9
+ 33 7
v n3
* 26 35
s 36
= 34 37
imp 38 5
all 39
imp 40 5
* 7 37
+ 42 9
= 0 43
imp 44 5
all 45
imp 46 5
imp 47 5
imp 41 48
imp 49 5
* 9 3
s 51
+ 52 7
s 26
* 54 35
s 55
= 53 56
imp 57 5
all 58
imp 59 5
* 7 56
+ 61 51
= 0 62
imp 63 5
all 64
imp 65 5
imp 66 5
imp 60 67
imp 68 5
imp 50 69
imp 32 70
all 71
all 72
v n6
s 74
+ 75 7
v n7
s 77
* 78 9
s 79
= 76 80
imp 81 5
all 82
imp 83 5
* 7 80
+ 85 74
= 16 86
imp 87 5
all 88
imp 89 5
imp 90 5
imp 84 91
imp 92 5
imp 93 5
imp 73 94
imp 95 5
imp 96 5
imp 25 97
imp 98 5
imp 99 5
all 100
imp 101 5
imp 102 5
all 103
imp 104 5
= 35 1
= 16 1
imp 106 107
+ 2 7
= 109 0
imp 110 5
all 111
imp 112 5
= 109 35
imp 114 5
all 115
imp 116 5
* 9 7
= 118 77
imp 119 5
all 120
imp 121 5
= 118 35
imp 123 5
all 124
imp 125 5
= 7 2
imp 126 127
imp 122 128
all 129
* 9 74
s 131
+ 132 7
= 133 56
imp 134 5
all 135
imp 136 5
+ 61 131
= 0 138
imp 139 5
all 140
imp 141 5
imp 142 5
imp 137 143
imp 144 5
imp 50 145
imp 32 146
all 147
all 148
s 35
+ 150 7
= 151 80
imp 152 5
all 153
imp 154 5
+ 85 35
= 16 156
imp 157 5
all 158
imp 159 5
imp 160 5
imp 155 161
imp 162 5
imp 163 5
imp 149 164
imp 165 5
imp 166 5
imp 25 167
imp 168 5
imp 169 5
all 170
imp 171 5
imp 172 5
all 173
imp 174 5
* 77 9
+ 16 176
* 77 7
+ 2 178
= 177 179
imp 180 5
all 181
imp 182 5
imp 183 5
all 184
imp 185 5
imp 175 186
imp 130 187
all 188
all 189
imp 190 5
imp 117 191
imp 192 5
= 109 9
imp 194 5
all 195
imp 196 5
v n8
= 118 198
imp 199 5
all 200
imp 201 5
imp 202 128
all 203
= 27 77
imp 205 5
all 206
imp 207 5
imp 208 146
all 209
all 210
v n5
s 212
* 213 9
s 214
= 151 215
imp 216 5
all 217
imp 218 5
* 7 215
+ 220 35
= 16 221
imp 222 5
all 223
imp 224 5
imp 225 5
imp 219 226
imp 227 5
imp 228 5
imp 211 229
imp 230 5
imp 231 5
imp 25 232
imp 233 5
imp 234 5
all 235
imp 236 5
imp 237 5
all 238
imp 239 5
* 198 9
+ 16 241
* 198 7
+ 2 243
= 242 244
imp 245 5
all 246
imp 247 5
imp 248 5
all 249
imp 250 5
imp 240 251
imp 204 252
all 253
all 254
imp 255 5
imp 197 256
imp 257 5
+ 0 7
= 259 9
imp 260 5
all 261
imp 262 5
imp 258 263
all 264
imp 265 5
imp 193 266
imp 267 5
imp 113 268
imp 269 5
imp 108 270
imp 271 5
= 8 212
imp 273 5
all 274
imp 275 5
+ 3 9
= 277 0
imp 276 278
+ 212 7
= 280 3
imp 281 5
all 282
imp 283 5
= 9 1
imp 284 285
imp 286 5
imp 279 287
imp 288 5
= 27 74
imp 290 5
all 291
imp 292 5
imp 293 70
all 294
all 295
s 0
* 297 9
s 298
= 151 299
imp 300 5
all 301
imp 302 5
* 7 299
+ 304 35
= 16 305
imp 306 5
all 307
imp 308 5
imp 309 5
imp 303 310
imp 311 5
imp 312 5
imp 296 313
imp 314 5
imp 315 5
imp 25 316
imp 317 5
imp 318 5
all 319
imp 320 5
imp 321 5
all 322
imp 323 5
= 16 7
imp 324 325
imp 289 326
imp 272 327
imp 105 328
imp 6 329
all 330
all 331
all 332
all 333
all 334
= 2 1
= 7 1
imp 336 337
= 109 2
imp 339 5
all 340
imp 341 5
= 118 2
imp 343 5
all 344
imp 345 5
imp 346 128
all 347
+ 16 10
* 2 7
+ 2 350
= 349 351
imp 352 5
all 353
imp 354 5
imp 355 5
all 356
imp 357 5
imp 240 358
imp 348 359
all 360
all 361
imp 362 5
imp 197 363
imp 364 5
+ 16 7
= 366 9
imp 367 5
all 368
imp 369 5
imp 365 370
all 371
imp 372 5
imp 365 373
imp 374 5
imp 342 375
imp 376 5
imp 338 377
imp 378 5
imp 379 127
all 380
= 3 1
imp 382 337
= 109 3
imp 384 5
all 385
imp 386 5
= 118 3
imp 388 5
all 389
imp 390 5
imp 391 128
all 392
* 3 9
+ 16 394
* 3 7
+ 2 396
= 395 397
imp 398 5
all 399
imp 400 5
imp 401 5
all 402
imp 403 5
imp 240 404
imp 393 405
all 406
all 407
imp 408 5
imp 197 409
imp 410 5
imp 411 370
all 412
imp 413 5
imp 411 414
imp 415 5
imp 387 416
imp 417 5
imp 383 418
imp 419 5
imp 420 127
all 421
imp 422 5
imp 381 423
imp 424 5
imp 425 5
imp 335 426
imp 427 5
* 26 77
s 429
= 34 430
imp 431 5
all 432
imp 433 5
* 7 430
+ 435 9
= 198 436
imp 437 5
all 438
imp 439 5
imp 440 5
imp 434 441
imp 442 5
imp 443 50
imp 293 444
all 445
all 446
imp 447 5
imp 312 448
imp 449 5
imp 450 5
all 451
imp 452 5
imp 453 5
all 454
imp 455 5
all 456
all 457
all 458
all 459
s 3
+ 461 7
= 462 0
imp 463 5
all 464
imp 465 5
= 27 198
imp 467 5
all 468
imp 469 5
imp 470 70
all 471
all 472
+ 213 7
* 75 9
s 475
= 474 476
imp 477 5
all 478
imp 479 5
* 7 476
+ 481 212
= 16 482
imp 483 5
all 484
imp 485 5
imp 486 5
imp 480 487
imp 488 5
imp 489 5
imp 473 490
imp 491 5
imp 492 5
imp 25 493
imp 494 5
imp 495 5
all 496
imp 497 5
imp 498 5
all 499
imp 500 5
imp 107 285
= 109 16
imp 503 5
all 504
imp 505 5
= 118 74
imp 507 5
all 508
imp 509 5
imp 510 128
all 511
imp 470 146
all 513
all 514
= 151 476
imp 516 5
all 517
imp 518 5
+ 481 35
= 16 520
imp 521 5
all 522
imp 523 5
imp 524 5
imp 519 525
imp 526 5
imp 527 5
imp 515 528
imp 529 5
imp 530 5
imp 25 531
imp 532 5
imp 533 5
all 534
imp 535 5
imp 536 5
all 537
imp 538 5
* 74 9
+ 16 540
* 74 7
+ 2 542
= 541 543
imp 544 5
all 545
imp 546 5
imp 547 5
all 548
imp 549 5
imp 539 550
imp 512 551
all 552
all 553
imp 554 5
imp 506 555
imp 556 5
imp 240 186
imp 130 558
all 559
all 560
imp 561 5
imp 197 562
imp 563 5
+ 35 7
= 565 9
imp 566 5
all 567
imp 568 5
imp 564 569
all 570
imp 571 5
imp 557 572
imp 573 5
imp 117 574
imp 575 5
imp 502 576
imp 577 5
= 109 11
imp 579 5
all 580
imp 581 5
+ 17 1
= 16 583
imp 584 5
all 585
imp 586 5
imp 587 5
imp 582 588
imp 589 5
s 33
+ 591 7
= 592 56
imp 593 5
all 594
imp 595 5
+ 61 33
= 0 597
imp 598 5
all 599
imp 600 5
imp 601 5
imp 596 602
imp 603 5
imp 204 604
imp 204 5
= 34 56
imp 607 5
all 608
imp 609 5
+ 61 9
= 0 611
imp 612 5
all 613
imp 614 5
imp 615 5
imp 610 616
imp 617 5
imp 606 618
imp 619 5
imp 605 620
imp 621 5
imp 50 622
imp 208 623
all 624
all 625
imp 626 229
imp 627 5
imp 628 5
imp 590 629
imp 630 5
imp 631 5
all 632
imp 633 5
imp 634 5
all 635
imp 636 5
= 394 7
imp 637 638
imp 578 639
imp 501 640
imp 466 641
all 642
all 643
all 644
all 645
imp 646 5
imp 460 647
imp 648 5
imp 428 649"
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
= 246 17
imp 252 89
all 253
imp 254 89
= 246 5
imp 256 89
all 257
imp 258 89
= 246 69
imp 260 89
all 261
imp 262 89
imp 259 263
imp 255 264
all 265
all 266
* 127 1
= 268 17
imp 269 89
all 270
imp 271 89
= 268 69
imp 273 89
all 274
imp 275 89
imp 272 276
all 277
all 278
all 279
imp 188 123
all 281
all 282
= 25 69
imp 284 89
all 285
imp 286 89
imp 259 287
all 288
all 289
= 8 127
imp 291 89
all 292
imp 293 89
= 59 17
imp 295 89
all 296
imp 297 89
imp 294 298
imp 259 299
all 300
imp 136 89
imp 301 302
imp 303 89
imp 304 89
imp 259 305
imp 306 89
imp 307 89
all 308
imp 309 89
all 310
all 311
s 127
= 7 313
imp 314 89
all 315
imp 316 89
* 313 1
+ 318 5
= 319 17
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 326 89
all 327
imp 328 89
all 329
all 330
* 183 127
s 332
= 7 333
imp 334 89
all 335
imp 336 89
* 333 1
+ 338 5
= 339 142
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
* 1 333
+ 347 5
= 142 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 337 353
imp 354 89
imp 346 355
all 356
all 357
all 358
all 359
imp 355 89
all 361
imp 362 89
all 363
all 364
all 365
imp 259 212
all 367
* 5 5
* 5 369
s 370
= 58 371
imp 372 89
all 373
imp 374 89
imp 259 375
all 376
* 127 17
* 378 59
* 163 70
= 379 380
all 381
all 382
all 383
all 384
= 246 142
imp 386 89
all 387
imp 388 89
= 8 142
imp 390 89
all 391
imp 392 89
v n5
= 59 394
imp 395 89
all 396
imp 397 89
imp 393 398
imp 259 399
all 400
= 25 127
imp 402 89
all 403
imp 404 89
= 7 17
imp 406 89
all 407
imp 408 89
* 183 394
s 410
* 411 5
* 313 394
s 413
* 414 1
s 415
= 412 416
imp 417 89
all 418
imp 419 89
imp 420 89
all 421
imp 422 89
imp 409 423
imp 405 424
imp 401 425
imp 389 426
all 427
all 428
all 429
all 430
s 70
* 5 432
+ 433 1
* 17 434
s 435
s 69
* 437 432
= 436 438
all 439
all 440
all 441
= 59 127
imp 443 89
all 444
imp 445 89
imp 219 446
imp 259 447
all 448
= 7 127
imp 450 89
all 451
imp 452 89
* 6 142
s 454
* 455 1
* 313 142
s 457
* 458 17
s 459
= 456 460
imp 461 89
all 462
imp 463 89
imp 453 464
all 465
imp 466 89
all 467
imp 468 89
imp 449 469
imp 255 470
all 471
all 472
s 318
+ 378 5
* 474 475
+ 17 476
* 1 475
+ 478 17
* 479 313
+ 480 5
= 477 481
all 482
all 483
all 484
all 485
= 184 458
imp 487 89
all 488
imp 489 89
* 1 458
+ 491 17
= 394 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
* 458 1
= 500 5
imp 501 89
all 502
imp 503 89
+ 394 5
= 505 492
imp 506 89
all 507
imp 508 89
imp 509 89
imp 490 510
imp 511 89
imp 504 512
imp 499 513
all 514
all 515
all 516
all 517
all 518
= 246 127
imp 520 89
all 521
imp 522 89
= 59 142
imp 524 89
all 525
imp 526 89
imp 294 527
imp 259 528
all 529
= 5 492
imp 531 89
all 532
imp 533 89
imp 534 89
imp 490 535
imp 536 89
= 184 394
imp 538 89
all 539
imp 540 89
v n6
* 183 542
s 543
= 7 544
imp 545 89
all 546
imp 547 89
v n7
* 1 544
+ 550 5
= 549 551
imp 552 89
all 553
imp 554 89
imp 555 89
imp 548 556
imp 557 89
= 127 551
imp 559 89
all 560
imp 561 89
imp 562 89
imp 548 563
imp 564 89
imp 558 565
imp 541 566
all 567
all 568
imp 569 89
imp 537 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 294 575
imp 530 576
imp 523 577
all 578
all 579
all 580
all 581
imp 355 393
all 583
all 584
all 585
all 586
imp 215 409
all 588
all 589
s 142
+ 591 1
s 394
= 592 593
imp 594 89
all 595
imp 596 89
* 591 5
+ 598 127
= 599 394
* 591 1
+ 601 17
= 602 394
imp 603 219
imp 600 604
imp 597 605
all 606
all 607
all 608
all 609
all 610
all 611
= 184 313
imp 613 89
all 614
imp 615 89
+ 318 17
= 617 142
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
= 319 142
imp 625 89
all 626
imp 627 89
imp 628 89
imp 317 629
imp 630 89
imp 631 119
imp 624 632
all 633
all 634
all 635
all 636
imp 355 346
all 638
all 639
all 640
all 641
= 7 458
imp 643 89
all 644
imp 645 89
+ 491 5
= 394 647
imp 648 89
all 649
imp 650 89
imp 651 89
imp 646 652
imp 653 89
imp 654 119
imp 499 655
all 656
all 657
all 658
all 659
all 660
= 143 5
imp 662 89
all 663
imp 664 89
* 183 142
s 666
= 7 667
imp 668 89
all 669
imp 670 89
* 1 667
+ 672 5
= 127 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 671 678
imp 679 89
imp 558 680
imp 541 681
all 682
all 683
imp 684 89
all 685
imp 686 89
imp 665 687
imp 301 688
imp 259 689
all 690
all 691
all 692
all 693
+ 313 1
s 598
= 695 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 127
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 542
imp 710 89
all 711
imp 712 89
* 183 549
s 714
= 7 715
imp 716 89
all 717
imp 718 89
v n8
* 1 715
+ 721 5
= 720 722
imp 723 89
all 724
imp 725 89
imp 726 89
imp 719 727
imp 728 89
imp 729 355
imp 713 730
all 731
all 732
imp 733 89
imp 709 734
imp 735 89
imp 736 89
all 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
all 744
all 745
imp 405 216
imp 132 206
imp 748 89
imp 747 749
imp 750 89
imp 751 89
all 752
imp 753 89
all 754
all 755
s 51
+ 757 1
* 51 5
s 759
= 758 760
imp 761 89
all 762
imp 763 89
* 1 760
+ 765 51
= 17 766
imp 767 89
all 768
imp 769 89
imp 770 89
imp 764 771
imp 772 89
= 184 0
imp 774 89
all 775
imp 776 89
* 5 394
s 778
+ 779 1
s 183
* 781 127
s 782
= 780 783
imp 784 89
all 785
imp 786 89
* 1 783
+ 788 778
= 142 789
imp 790 89
all 791
imp 792 89
imp 793 89
imp 787 794
imp 795 89
imp 355 796
imp 777 797
all 798
all 799
imp 773 89
imp 800 801
imp 802 89
imp 803 89
imp 773 804
imp 805 89
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
imp 811 89
all 812
* 183 720
s 814
= 7 815
imp 816 89
all 817
imp 818 89
v n9
* 1 815
+ 821 5
= 820 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 819 827
imp 828 89
imp 829 558
imp 541 830
all 831
all 832
= 184 127
imp 834 89
all 835
imp 836 89
= 394 673
imp 838 89
all 839
imp 840 89
imp 841 89
imp 671 842
imp 843 89
imp 844 558
imp 837 845
imp 833 846
all 847
all 848
all 849
all 850
all 851
all 852
all 853
* 5 549
s 855
+ 856 1
= 857 783
imp 858 89
all 859
imp 860 89
+ 788 855
= 142 862
imp 863 89
all 864
imp 865 89
imp 866 89
imp 861 867
imp 868 89
imp 355 869
imp 713 870
all 871
all 872
imp 709 89
imp 873 874
imp 875 89
imp 876 89
imp 773 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 882 89
all 883
imp 884 89
s 542
= 184 886
imp 887 89
all 888
imp 889 89
imp 890 870
all 891
all 892
* 127 394
s 894
+ 895 1
s 591
* 897 5
s 898
= 896 899
imp 900 89
all 901
imp 902 89
* 1 899
+ 904 894
= 17 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 903 910
imp 911 89
imp 912 89
imp 893 913
imp 914 89
imp 915 89
imp 773 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 885 924
all 925
all 926
all 927
imp 885 89
all 929
imp 930 89
all 931
all 932
* 5 542
s 934
+ 935 1
= 936 783
imp 937 89
all 938
imp 939 89
+ 788 934
= 142 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 940 946
imp 947 89
imp 355 948
imp 777 949
all 950
all 951
= 695 760
imp 953 89
all 954
imp 955 89
+ 765 127
= 17 957
imp 958 89
all 959
imp 960 89
imp 961 89
imp 956 962
imp 963 89
imp 964 89
imp 952 965
imp 966 89
imp 967 89
imp 773 968
imp 969 89
imp 970 89
all 971
imp 972 89
imp 973 89
all 974
imp 975 89
= 1 51
imp 976 977
all 978
all 979
= 695 899
imp 981 89
all 982
imp 983 89
+ 904 127
= 17 985
imp 986 89
all 987
imp 988 89
imp 989 89
imp 984 990
imp 991 89
imp 992 89
imp 893 993
imp 994 89
imp 995 89
imp 773 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
= 184 549
imp 1005 89
all 1006
imp 1007 89
* 5 720
s 1009
+ 1010 1
= 1011 783
imp 1012 89
all 1013
imp 1014 89
+ 788 1009
= 142 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
imp 1015 1021
imp 1022 89
imp 355 1023
imp 1008 1024
all 1025
all 1026
* 593 5
s 1028
= 695 1029
imp 1030 89
all 1031
imp 1032 89
* 1 1029
+ 1034 127
= 17 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
imp 1033 1040
imp 1041 89
imp 1042 89
imp 1027 1043
imp 1044 89
imp 1045 89
imp 773 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
* 1 127
= 5 1055
imp 1056 89
imp 1054 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1004 1062
all 1063
all 1064
all 1065
= 592 1029
imp 1067 89
all 1068
imp 1069 89
+ 1034 142
= 17 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 1070 1076
imp 1077 89
imp 1078 89
imp 1027 1079
imp 1080 89
imp 1081 89
imp 773 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1054 119
imp 1090 1091
all 1092
all 1093
all 1094
all 1095
= 184 51
imp 1097 89
all 1098
imp 1099 89
imp 1100 797
all 1101
all 1102
* 757 5
s 1104
= 695 1105
imp 1106 89
all 1107
imp 1108 89
* 1 1105
+ 1110 127
= 17 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
imp 1109 1116
imp 1117 89
imp 1118 89
imp 1103 1119
imp 1120 89
imp 1121 89
imp 773 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
all 1130
= 246 760
imp 1132 89
all 1133
imp 1134 89
+ 765 0
= 17 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
imp 1135 1141
imp 1142 89
= 59 549
imp 1144 89
all 1145
imp 1146 89
imp 446 977
imp 1147 1148
all 1149
s 6
+ 1151 1
= 1152 783
imp 1153 89
all 1154
imp 1155 89
+ 788 6
= 142 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
imp 1156 1162
imp 1163 89
imp 1150 1164
imp 1150 89
= 7 783
imp 1167 89
all 1168
imp 1169 89
+ 788 5
= 142 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1170 1176
imp 1177 89
imp 1166 1178
imp 1179 89
imp 1165 1180
imp 1181 89
imp 355 1182
imp 777 1183
all 1184
all 1185
imp 1186 965
imp 1187 89
imp 1188 89
imp 1143 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 206
all 1198
all 1199
= 59 720
imp 1201 89
all 1202
imp 1203 89
imp 1204 1148
all 1205
imp 1206 1164
imp 1206 89
imp 1208 1178
imp 1209 89
imp 1207 1210
imp 1211 89
imp 355 1212
imp 890 1213
all 1214
all 1215
imp 1216 993
imp 1217 89
imp 1218 89
imp 1143 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
= 59 820
imp 1228 89
all 1229
imp 1230 89
imp 1231 1148
all 1232
imp 1233 1164
imp 1233 89
imp 1235 1178
imp 1236 89
imp 1234 1237
imp 1238 89
imp 355 1239
imp 1008 1240
all 1241
all 1242
imp 1243 1043
imp 1244 89
imp 1245 89
imp 1143 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 527 977
imp 398 1255
all 1256
imp 1257 209
imp 1257 89
imp 1259 119
imp 1260 89
imp 1258 1261
imp 1262 89
imp 1263 89
imp 1254 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1227 1269
all 1270
all 1271
all 1272
imp 1243 1079
imp 1274 89
imp 1275 89
imp 1143 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1254 119
imp 1284 1285
all 1286
all 1287
all 1288
all 1289
imp 713 1213
all 1291
all 1292
imp 1293 874
imp 1294 89
imp 1295 89
imp 1143 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 527 1148
all 1305
s 313
+ 1307 1
= 1308 899
imp 1309 89
all 1310
imp 1311 89
+ 904 313
= 17 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
imp 1312 1318
imp 1319 89
imp 1320 89
imp 1216 1321
imp 1322 89
imp 1323 89
imp 1143 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1306 1332
imp 1304 1333
all 1334
all 1335
all 1336
imp 1306 89
imp 1338 1227
imp 1304 1339
all 1340
all 1341
all 1342
= 59 542
imp 1344 89
all 1345
imp 1346 89
imp 1347 1148
all 1348
imp 1349 1164
imp 1349 89
imp 1351 1178
imp 1352 89
imp 1350 1353
imp 1354 89
imp 355 1355
imp 777 1356
all 1357
all 1358
imp 1143 89
imp 1359 1360
imp 1361 89
imp 1362 89
imp 1143 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
all 1371
= 70 5
imp 1373 89
all 1374
imp 1375 89
imp 207 123
imp 1376 1377
all 1378
all 1379
= 48 5
imp 1381 89
all 1382
imp 1383 89
imp 1384 206
all 1385
imp 298 119
imp 1376 1387
all 1388
all 1389
= 59 51
imp 1391 89
all 1392
imp 1393 89
imp 1394 977
all 1395
imp 298 1395
all 1397
imp 89 89
imp 1398 1399
imp 1399 1398
imp 1401 89
imp 1400 1402
imp 1403 89
all 1404
= 184 757
imp 1406 89
all 1407
imp 1408 89
= 59 757
imp 1410 89
all 1411
imp 1412 89
imp 1413 1148
all 1414
imp 1415 1164
imp 1415 89
imp 1417 1178
imp 1418 89
imp 1416 1419
imp 1420 89
imp 355 1421
imp 1409 1422
all 1423
all 1424
s 757
* 1426 5
s 1427
= 695 1428
imp 1429 89
all 1430
imp 1431 89
* 1 1428
+ 1433 127
= 17 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 1432 1439
imp 1440 89
imp 1441 89
imp 1425 1442
imp 1443 89
imp 1444 89
imp 1143 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 977
all 1454
imp 1304 89
all 1456
imp 1457 89
all 1458
all 1459
imp 713 1183
all 1461
all 1462
imp 1463 874
imp 1464 89
imp 1465 89
imp 1143 1466
imp 1467 89
imp 1468 89
all 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
all 1477
imp 1008 1213
all 1479
all 1480
imp 1481 1079
imp 1482 89
imp 1483 89
imp 1143 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1481 1043
imp 1493 89
imp 1494 89
imp 1143 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1503 119
imp 1492 1504
all 1505
all 1506
all 1507
s 549
= 184 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 1240
all 1514
all 1515
s 593
* 1517 5
s 1518
= 695 1519
imp 1520 89
all 1521
imp 1522 89
* 1 1519
+ 1524 127
= 17 1525
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
imp 1523 1530
imp 1531 89
imp 1532 89
imp 1516 1533
imp 1534 89
imp 1535 89
imp 1143 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
= 1 6
imp 1257 1545
= 1 5
imp 1259 1547
imp 1548 89
imp 1546 1549
imp 1550 89
imp 1544 1551
imp 1284 1552
all 1553
all 1554
all 1555
all 1556
= 268 5
imp 1558 89
all 1559
imp 1560 89
imp 1376 1561
imp 272 1562
all 1563
all 1564
all 1565
imp 298 977
imp 446 1567
all 1568
imp 527 1567
all 1570
imp 1569 1571
imp 272 1572
all 1573
all 1574
all 1575
imp 231 89
all 1577
imp 1578 89
imp 1579 206
all 1580
imp 298 298
imp 102 1582
all 1583
imp 1584 89
imp 92 1585
imp 1586 89
imp 1587 89
imp 102 1588
imp 1589 89
all 1590
+ 69 1
= 1592 127
imp 1593 89
imp 453 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 259 1602
all 1603
all 1604
= 17 0
= 1 127
imp 1606 1607
+ 268 5
= 1609 142
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
imp 453 1614
imp 1615 89
imp 523 1616
imp 1617 89
imp 1608 1618
imp 1619 89
imp 1596 1620
all 1621
all 1622
all 1623
all 1624
= 5 0
= 1 17
imp 1626 1627
+ 70 5
= 1629 127
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 409 1634
imp 1635 89
imp 255 1636
imp 1637 89
imp 1628 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
all 1643
all 1644
imp 446 298
imp 527 1646
all 1647
imp 1648 89
imp 298 1649
imp 1650 89
imp 1651 89
imp 446 1652
imp 1653 89
imp 527 298
imp 446 1655
all 1656
imp 1657 89
imp 446 1658
imp 1659 89
imp 1660 89
imp 298 1661
imp 1662 89
imp 1654 1663
all 1664
all 1665
all 1666
= 268 18
imp 1668 89
all 1669
imp 1670 89
imp 1671 1561
imp 272 1672
all 1673
all 1674
all 1675
imp 1671 272
imp 1561 1677
all 1678
all 1679
all 1680
+ 17 163
+ 0 268
= 1682 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
imp 1690 1376
all 1691
all 1692
* 394 5
+ 142 1694
* 394 1
+ 127 1696
= 1695 1697
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
+ 127 1694
+ 17 1696
= 1705 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
= 1695 1706
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1713 1720
imp 1704 1721
all 1722
all 1723
all 1724
all 1725
* 142 5
+ 127 1727
* 142 1
+ 17 1729
= 1728 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
+ 17 1727
+ 127 1729
= 1738 1739
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1737 1746
all 1747
all 1748
all 1749
= 1729 127
imp 1751 89
all 1752
imp 1753 89
imp 1737 1713
imp 1754 1755
all 1756
all 1757
all 1758
all 1759
imp 1376 1690
all 1761
all 1762
imp 398 298
imp 527 1764
all 1765
imp 1766 89
imp 527 1767
imp 1768 89
imp 1769 89
imp 446 1770
imp 1771 89
imp 446 1764
all 1773
imp 1774 89
imp 527 1775
imp 1776 89
imp 1777 89
imp 298 1778
imp 1779 89
imp 1772 1780
imp 1704 1781
all 1782
all 1783
all 1784
all 1785
imp 1606 1626
= 7 142
imp 1788 89
all 1789
imp 1790 89
+ 378 1
= 1792 142
imp 1793 89
imp 1791 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 523 1799
imp 1800 89
imp 1787 1801
imp 1802 89
imp 1596 1803
all 1804
all 1805
all 1806
all 1807
imp 1626 206
imp 255 1599
imp 1810 89
imp 1809 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
all 1816
all 1817
= 695 394
imp 1819 89
all 1820
imp 1821 89
* 142 127
+ 1823 17
= 1824 394
imp 1825 89
imp 1822 1826
imp 1827 89
= 7 394
imp 1829 89
all 1830
imp 1831 89
+ 1727 1
= 1833 394
imp 1834 89
imp 1832 1835
imp 1836 89
= 127 5
= 17 1
imp 1839 89
imp 1838 1840
imp 1841 89
imp 1837 1842
imp 1828 1843
all 1844
all 1845
all 1846
all 1847
all 1848
all 1849
imp 1620 1596
imp 1803 1851
imp 523 1852
all 1853
all 1854
all 1855
all 1856
imp 1620 1593
imp 1803 1858
all 1859
all 1860
all 1861
all 1862
+ 142 268
= 1682 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1640 1871
all 1872
all 1873
all 1874
= 127 0
= 5 17
imp 1876 1877
= 184 142
imp 1879 89
all 1880
imp 1881 89
+ 1729 17
= 1883 127
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
imp 1882 1888
imp 1889 89
imp 389 1890
imp 1891 89
imp 1878 1892
imp 1893 89
imp 398 1655
all 1895
imp 1896 89
imp 446 1897
imp 1898 89
imp 1899 89
imp 527 1900
imp 1901 89
imp 1780 1902
imp 1894 1903
all 1904
all 1905
all 1906
all 1907
imp 1654 89
all 1909
imp 1910 89
imp 405 1911
all 1912
all 1913
all 1914
all 1911
all 1916
* 378 1
= 1918 163
imp 1919 89
all 1920
imp 1921 89
imp 1376 1922
all 1923
all 1924
all 1925
imp 1606 89
imp 1922 1376
imp 1927 1928
all 1929
all 1930
all 1931
= 268 394
imp 1933 89
all 1934
imp 1935 89
= 268 142
imp 1937 89
all 1938
imp 1939 89
imp 398 527
imp 1347 1941
all 1942
imp 1943 89
imp 1940 1944
imp 1945 89
imp 1946 89
imp 1936 1947
imp 1948 89
* 17 394
= 59 1950
imp 1951 89
all 1952
imp 1953 89
* 17 142
= 59 1955
imp 1956 89
all 1957
imp 1958 89
* 17 127
= 59 1960
imp 1961 89
all 1962
imp 1963 89
imp 1959 1964
imp 1954 1965
imp 1949 1966
all 1967
all 1968
all 1969
all 1970
all 1971
imp 119 1376
all 1973
all 1974
= 55 17
imp 1976 89
all 1977
imp 1978 89
imp 298 1394
imp 446 1980
all 1981
imp 1982 89
imp 97 1983
imp 1984 89
imp 1985 89
imp 1979 1986
imp 1987 89
imp 1569 1988
all 1989
all 1990
imp 298 1148
all 1992
= 59 378
imp 1994 89
all 1995
imp 1996 89
imp 1997 446
imp 446 1997
imp 1999 89
imp 1998 2000
imp 2001 89
imp 1993 2002
all 2003
all 2004
all 2005
imp 298 1255
all 2007
imp 1997 298
imp 298 1997
imp 2010 89
imp 2009 2011
imp 2012 89
imp 2008 2013
all 2014
all 2015
all 2016
imp 1569 1993
all 2018
all 2019
= 59 1823
imp 2021 89
all 2022
imp 2023 89
imp 2024 1567
all 2025
imp 1569 89
imp 1571 2027
imp 2028 89
imp 2026 2029
imp 2029 2026
imp 2031 89
imp 2030 2032
imp 2033 89
all 2034
all 2035
all 2036
* 820 720
= 59 2038
imp 2039 89
all 2040
imp 2041 89
imp 2042 1148
all 2043
imp 2044 1164
imp 2044 89
imp 2046 1178
imp 2047 89
imp 2045 2048
imp 2049 89
imp 355 2050
imp 713 2051
all 2052
all 2053
imp 2054 874
imp 2055 89
imp 2056 89
imp 1143 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 1304 2065
all 2066
all 2067
imp 1376 2068
all 2069
all 2070
* 5 820
s 2072
+ 2073 1
= 2074 783
imp 2075 89
all 2076
imp 2077 89
+ 788 2072
= 142 2079
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
imp 2078 2084
imp 2085 89
imp 355 2086
imp 713 2087
all 2088
all 2089
imp 2090 874
imp 2091 89
imp 2092 89
imp 773 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
+ 720 542
= 184 2102
imp 2103 89
all 2104
imp 2105 89
imp 2106 2087
all 2107
all 2108
* 394 127
s 2110
+ 2111 1
+ 542 142
s 2113
* 2114 5
s 2115
= 2112 2116
imp 2117 89
all 2118
imp 2119 89
* 1 2116
+ 2121 2110
= 17 2122
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
imp 2120 2127
imp 2128 89
imp 2129 89
imp 2109 2130
imp 2131 89
imp 2132 89
imp 773 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2101 2141
all 2142
all 2143
imp 885 2144
all 2145
all 2146
all 2147
= 184 720
imp 2149 89
all 2150
imp 2151 89
imp 2152 2087
all 2153
all 2154
* 886 5
s 2156
= 592 2157
imp 2158 89
all 2159
imp 2160 89
* 1 2157
+ 2162 142
= 17 2163
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
imp 2161 2168
imp 2169 89
imp 2170 89
imp 2155 2171
imp 2172 89
imp 2173 89
imp 773 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 1008 2087
all 2183
all 2184
imp 2185 1043
imp 2186 89
imp 2187 89
imp 773 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 1376
imp 2182 2197
imp 147 2198
all 2199
all 2200
all 2201
all 2202
all 2203
imp 1561 1671
imp 272 2205
all 2206
all 2207
all 2208
+ 127 17
= 59 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 977
imp 446 2215
all 2216
imp 2217 1569
imp 1569 2217
imp 2219 89
imp 2218 2220
imp 2221 89
all 2222
all 2223
imp 713 1240
all 2225
all 2226
imp 2227 874
imp 2228 89
imp 2229 89
imp 1143 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2106 1240
all 2239
all 2240
+ 394 127
s 2242
+ 2243 1
= 2244 2116
imp 2245 89
all 2246
imp 2247 89
+ 2121 2242
= 17 2249
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
imp 2248 2254
imp 2255 89
imp 2256 89
imp 2241 2257
imp 2258 89
imp 2259 89
imp 1143 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2238 2268
all 2269
all 2270
imp 1474 2271
all 2272
all 2273
* 394 549
= 184 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 1213
all 2280
all 2281
* 127 142
s 2283
+ 2284 1
* 895 5
s 2286
= 2285 2287
imp 2288 89
all 2289
imp 2290 89
* 1 2287
+ 2292 2283
= 17 2293
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
imp 2291 2298
imp 2299 89
imp 2300 89
imp 2282 2301
imp 2302 89
imp 2303 89
imp 1143 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
all 2312
imp 1474 2313
all 2314
all 2315
* 5 757
s 2317
+ 2318 1
= 2319 783
imp 2320 89
all 2321
imp 2322 89
+ 788 2317
= 142 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2323 2329
imp 2330 89
imp 355 2331
imp 1513 2332
all 2333
all 2334
= 592 1519
imp 2336 89
all 2337
imp 2338 89
+ 1524 142
= 17 2340
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
imp 2339 2345
imp 2346 89
imp 2347 89
imp 2335 2348
imp 2349 89
imp 2350 89
imp 773 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 1008 2332
all 2360
all 2361
imp 2362 1043
imp 2363 89
imp 2364 89
imp 773 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 1474 2373
imp 2359 2374
all 2375
all 2376
all 2377
imp 751 747
all 2379
all 2380
all 2381
+ 1426 1
= 2383 142
imp 2384 89
all 2385
imp 2386 89
imp 2152 2332
all 2388
all 2389
+ 593 1
= 2391 2157
imp 2392 89
all 2393
imp 2394 89
+ 2162 394
= 17 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 2395 2401
imp 2402 89
imp 2403 89
imp 2390 2404
imp 2405 89
imp 2406 89
imp 773 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2152 949
all 2416
all 2417
= 695 2157
imp 2419 89
all 2420
imp 2421 89
+ 2162 127
= 17 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2422 2428
imp 2429 89
imp 2430 89
imp 2418 2431
imp 2432 89
imp 2433 89
imp 773 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
* 542 5
+ 17 2443
* 542 1
+ 51 2445
= 2444 2446
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2442 2453
imp 1349 2454
all 2455
all 2456
imp 2457 89
imp 255 2458
imp 2459 89
imp 1008 949
all 2461
all 2462
imp 2463 1043
imp 2464 89
imp 2465 89
imp 773 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
* 549 5
+ 17 2475
* 549 1
+ 51 2477
= 2476 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2474 2485
imp 1150 2486
all 2487
all 2488
imp 2489 89
imp 259 2490
imp 2491 89
imp 2492 136
all 2493
imp 2494 89
imp 2460 2495
imp 2496 89
imp 523 2497
imp 2498 89
imp 1787 2499
imp 2500 89
= 1104 1
imp 1503 2502
imp 2501 2503
imp 2415 2504
imp 2387 2505
all 2506
all 2507
all 2508
all 2509
hyp
mp 746 2511 2511
= 758 394
imp 2513 89
all 2514
imp 2515 89
= 758 142
imp 2516 2517
+ 394 1
= 2519 757
imp 2520 89
all 2521
imp 2522 89
imp 2523 206
imp 2524 89
imp 2518 2525
imp 2526 89
imp 2527 89
all 2528
= 25 542
imp 2530 89
all 2531
imp 2532 89
= 8 394
imp 2533 2534
+ 542 1
= 2536 17
imp 2537 89
all 2538
imp 2539 89
imp 2540 206
imp 2541 89
imp 2535 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
spec 755 127 2511
spec 2547 757 2548
* 757 17
= 2550 5
imp 713 2332
all 2552
all 2553
imp 2554 874
imp 2555 89
imp 2556 89
imp 773 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
spec 932 757 2511
spec 2568 1 2569
* 757 127
= 2571 17
= 127 1
* 757 142
= 2574 1
* 127 757
imp 890 2332
all 2577
all 2578
* 542 757
s 2580
+ 2581 1
= 2582 899
imp 2583 89
all 2584
imp 2585 89
+ 904 2580
= 17 2587
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
imp 2586 2592
imp 2593 89
imp 2594 89
imp 2579 2595
imp 2596 89
imp 2597 89
imp 773 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
= 2391 899
imp 2607 89
all 2608
imp 2609 89
+ 904 394
= 17 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2610 2616
imp 2617 89
imp 2618 89
imp 2579 2619
imp 2620 89
imp 2621 89
imp 773 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
+ 886 1
= 2631 1519
imp 2632 89
all 2633
imp 2634 89
+ 1524 542
= 17 2636
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
imp 2635 2641
imp 2642 89
imp 2643 89
imp 2335 2644
imp 2645 89
imp 2646 89
imp 773 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2335 1533
imp 2656 89
imp 2657 89
imp 773 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2666 2573
imp 2655 2667
s 720
= 184 2669
imp 2670 89
all 2671
imp 2672 89
imp 2673 2332
all 2674
all 2675
s 886
* 2677 5
s 2678
= 592 2679
imp 2680 89
all 2681
imp 2682 89
* 1 2679
+ 2684 142
= 17 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 2683 2690
imp 2691 89
imp 2692 89
imp 2676 2693
imp 2694 89
imp 2695 89
imp 773 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
= 695 2679
imp 2705 89
all 2706
imp 2707 89
+ 2684 127
= 17 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 2708 2714
imp 2715 89
imp 2716 89
imp 2676 2717
imp 2718 89
imp 2719 89
imp 773 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 119
imp 2704 2729
all 2730
imp 2362 1079
imp 2732 89
imp 2733 89
imp 773 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2373 119
imp 2742 2743
all 2744
all 2745
spec 1095 757 2511
spec 2746 6 2747
spec 2731 17 2748
spec 2668 2576 2749
= 184 820
imp 2751 89
all 2752
imp 2753 89
v n10
= 59 2755
imp 2756 89
all 2757
imp 2758 89
imp 2759 1148
all 2760
imp 2761 1164
imp 2761 89
imp 2763 1178
imp 2764 89
imp 2762 2765
imp 2766 89
imp 355 2767
imp 2754 2768
all 2769
all 2770
* 1509 5
s 2772
= 2391 2773
imp 2774 89
all 2775
imp 2776 89
* 1 2773
+ 2778 394
= 17 2779
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
imp 2777 2784
imp 2785 89
imp 2786 89
imp 2771 2787
imp 2788 89
imp 2789 89
imp 1143 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
= 184 2677
imp 2799 89
all 2800
imp 2801 89
imp 2802 2332
all 2803
all 2804
+ 1509 1
s 897
* 2807 5
s 2808
= 2806 2809
imp 2810 89
all 2811
imp 2812 89
* 1 2809
+ 2814 549
= 17 2815
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 2813 2820
imp 2821 89
imp 2822 89
imp 2805 2823
imp 2824 89
imp 2825 89
imp 773 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
s 1509
= 184 2835
imp 2836 89
all 2837
imp 2838 89
imp 2839 2332
all 2840
all 2841
+ 2669 1
s 1517
* 2844 5
s 2845
= 2843 2846
imp 2847 89
all 2848
imp 2849 89
* 1 2846
+ 2851 720
= 17 2852
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
imp 2850 2857
imp 2858 89
imp 2859 89
imp 2842 2860
imp 2861 89
imp 2862 89
imp 773 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
= 184 2755
imp 2872 89
all 2873
imp 2874 89
v n11
= 59 2876
imp 2877 89
all 2878
imp 2879 89
imp 2880 1148
all 2881
imp 2882 1164
imp 2882 89
imp 2884 1178
imp 2885 89
imp 2883 2886
imp 2887 89
imp 355 2888
imp 2875 2889
all 2890
all 2891
* 2669 5
s 2893
= 695 2894
imp 2895 89
all 2896
imp 2897 89
* 1 2894
+ 2899 127
= 17 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2898 2905
imp 2906 89
imp 2907 89
imp 2892 2908
imp 2909 89
imp 2910 89
imp 1143 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 2666
imp 2871 2920
s 2669
= 184 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 2332
all 2927
all 2928
s 2677
* 2930 5
s 2931
= 592 2932
imp 2933 89
all 2934
imp 2935 89
* 1 2932
+ 2937 142
= 17 2938
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
imp 2936 2943
imp 2944 89
imp 2945 89
imp 2929 2946
imp 2947 89
imp 2948 89
imp 773 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 1474 2728
imp 2957 2958
all 2959
spec 2377 6 2511
spec 2960 142 2961
spec 2921 17 2962
imp 541 2332
all 2964
all 2965
* 313 5
s 2967
= 2843 2968
imp 2969 89
all 2970
imp 2971 89
* 1 2968
+ 2973 720
= 17 2974
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
imp 2972 2979
imp 2980 89
imp 2981 89
imp 2966 2982
imp 2983 89
imp 2984 89
imp 773 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
= 542 1
+ 757 5
+ 757 17
= 2996 1
+ 51 5
+ 51 2998
= 1 781
= 781 1
+ 2998 51
+ 51 17
+ 3003 51
= 3004 1
+ 5 51
+ 51 3006
+ 17 51
+ 51 3008
= 3009 246
= 25 42
spec 15 5 2511
spec 3011 51 3012
refl 3007
law 3014
subst 3010 3006 2998 3013 3015
+ 3003 1
+ 51 25
= 3017 3018
+ 2998 1
+ 51 8
= 3020 3021
all 3022
spec 23 51 2511
spec 3023 5 3024
spec 3019 51 3025
subst 3005 3007 2999 3016 3026
s 2998
= 1 3004
+ 2998 0
s 3030
+ 3003 0
s 3032
= 3033 208
add0 2998
law 3035
refl 3031
law 3037
subst 3034 3030 2998 3036 3038
addS 2998 0
law 3040
subst 3005 3031 3028 3039 3041
refl 3002
law 3043
subst 3029 3002 3028 3042 3044
= 781 208
= 183 1
= 1 3008
= 3008 1
+ 5 0
s 3050
+ 17 0
s 3052
= 3053 208
add0 5
law 3055
refl 3051
law 3057
subst 3054 3050 5 3056 3058
addS 5 0
law 3060
subst 3049 3051 6 3059 3061
refl 3006
law 3063
subst 3048 3006 6 3062 3064
subst 3047 3006 2998 3013 3065
refl 1151
law 3067
subst 3046 6 2998 3066 3068
subst 3001 3028 3002 3045 3069
subst 3001 3002 2999 3027 3070
subst 3000 1151 2999 3071 3068
+ 51 51
+ 3073 5
+ 3073 1
+ 51 246
= 3075 3076
spec 3023 51 3024
spec 3077 5 3078
= 2996 42
= 1 3073
= 3073 1
+ 51 0
s 3083
= 3084 208
add0 51
law 3086
refl 3084
law 3088
subst 3085 3083 51 3087 3089
addS 51 0
law 3091
subst 3082 3084 757 3090 3092
refl 3073
law 3094
subst 3081 3073 757 3093 3095
refl 2995
law 3097
subst 3080 757 3073 3096 3098
subst 2997 3074 2999 3079 3099
subst 2997 2999 1151 3072 3100
= 1 2996
= 758 542
imp 3103 89
all 3104
imp 3105 89
= 2995 394
imp 3106 3107
= 2536 757
imp 3109 89
all 3110
imp 3111 89
imp 3112 1626
imp 3113 89
imp 3108 3114
imp 3115 89
= 758 549
imp 3117 89
all 3118
imp 3119 89
imp 3120 3103
+ 549 1
= 3122 757
imp 3123 89
all 3124
imp 3125 89
imp 3126 206
imp 3127 89
imp 3121 3128
imp 3129 89
imp 3130 3121
= 25 720
imp 3132 89
all 3133
imp 3134 89
= 8 549
imp 3135 3136
+ 720 1
= 3138 17
imp 3139 89
all 3140
imp 3141 89
imp 3142 206
imp 3143 89
imp 3137 3144
imp 3145 89
imp 3146 3137
all 3147
spec 2381 394 2511
spec 3148 757 3149
spec 3131 5 3150
mp 3116 3151 2511
= 2383 542
imp 3153 89
all 3154
imp 3155 89
= 758 1426
imp 3157 89
all 3158
imp 3159 89
= 2383 5
imp 3161 89
all 3162
imp 3163 89
= 758 5
imp 3165 89
all 3166
imp 3167 89
imp 3164 3168
imp 3160 3169
= 758 17
imp 3171 89
all 3172
imp 3173 89
imp 123 3168
imp 3174 3175
all 3176
spec 140 757 2511
spec 3177 1426 3178
spec 3170 394 3179
+ 757 51
= 3181 1426
spec 3158 51 2511
= 3181 1
+ 51 3073
= 1 1426
= 1426 1
+ 3073 51
spec 3077 51 3078
s 3073
= 1 3188
= 3188 1
+ 3073 0
s 3193
= 3194 208
add0 3073
law 3196
refl 3194
law 3198
subst 3195 3193 3073 3197 3199
addS 3073 0
law 3201
subst 3192 3194 3190 3200 3202
refl 3188
law 3204
subst 3191 3188 3190 3203 3205
= 1426 208
refl 1426
law 3208
subst 3207 757 3073 3096 3209
subst 3187 3190 3188 3206 3210
subst 3187 3188 3185 3189 3211
subst 3186 1426 3185 3212 3209
+ 1 51
= 3181 3214
refl 3181
law 3216
subst 3215 757 3073 3096 3217
subst 3184 3188 3185 3189 3218
subst 3184 3185 1426 3213 3219
mp 3182 3183 3220
intro 3221
mp 3160 3180 3222
mp 3156 3223 2511
mp 3106 3152 3224
subst 3102 2995 394 3225 3098
subst 2994 2995 1151 3101 3226
subst 2993 394 1151 3227 2511
mp 2834 2963 3228
mp 2798 3229 2511
mp 2630 2750 3230
= 2631 696
imp 3232 89
all 3233
imp 3234 89
+ 701 542
= 17 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 3235 3241
imp 3242 89
imp 3243 89
imp 2554 3244
imp 3245 89
imp 3246 89
imp 773 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
s 2576
+ 3256 1
= 3257 1519
imp 3258 89
all 3259
imp 3260 89
+ 1524 2576
= 17 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 3261 3267
imp 3268 89
imp 3269 89
imp 2335 3270
imp 3271 89
imp 3272 89
imp 773 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 2373 3281
= 3257 899
imp 3283 89
all 3284
imp 3285 89
+ 904 2576
= 17 3287
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
imp 3286 3292
imp 3293 89
imp 3294 89
imp 2579 3295
imp 3296 89
imp 3297 89
imp 773 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 2565 3306
all 3307
spec 927 757 2511
spec 3308 5 3309
spec 3282 127 3310
= 1 142
refl 127
law 3313
subst 3312 127 1 2511 3314
subst 2373 1 127 3315 2511
mp 3255 3311 3316
mp 2606 3231 3317
refl 17
law 3319
subst 1607 17 2576 3318 3320
+ 127 127
* 142 757
= 1 3323
= 3323 1
* 127 3073
* 142 3073
= 3327 1
* 127 51
+ 3329 3329
* 142 51
+ 3331 3331
= 3332 1
+ 127 3329
+ 142 3331
= 3335 143
spec 53 127 2511
refl 3334
law 3338
subst 3336 3329 127 3337 3339
+ 1 3331
= 3332 3341
refl 3330
law 3343
subst 3342 3329 127 3337 3344
subst 3333 3334 3322 3340 3345
* 142 246
+ 3331 1729
= 3347 3348
* 394 8
+ 1694 1696
= 3350 3351
all 3352
spec 74 127 2511
spec 3353 51 3354
spec 3349 51 3355
subst 3328 3330 3322 3346 3356
= 3323 1729
refl 2576
law 3359
subst 3358 757 3073 3096 3360
subst 3325 3326 3322 3357 3361
subst 3324 2576 3322 3362 3360
* 3073 127
* 3073 142
= 3365 1
* 51 127
+ 3367 3367
* 51 142
+ 3369 3369
= 3370 1
+ 127 3367
+ 142 3369
= 3373 143
spec 56 127 2511
refl 3372
law 3376
subst 3374 3367 127 3375 3377
+ 1 3369
= 3370 3379
refl 3368
law 3381
subst 3380 3367 127 3375 3382
subst 3371 3372 3322 3378 3383
* 3073 1
+ 55 55
= 3385 3386
* 2998 1
+ 55 59
= 3388 3389
all 3390
spec 80 51 2511
spec 3391 51 3392
spec 3387 127 3393
subst 3366 3368 3322 3384 3394
* 1 142
= 2574 3396
refl 2571
law 3398
subst 3397 757 3073 3096 3399
subst 2575 3364 3322 3395 3400
subst 2575 3322 2576 3363 3401
subst 2575 2576 17 3321 3402
intro 3403
= 142 0
imp 3405 1876
= 246 394
imp 3407 89
all 3408
imp 3409 89
imp 2875 949
all 3411
all 3412
imp 3413 2908
imp 3414 89
imp 3415 89
imp 773 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
* 720 5
+ 17 3425
* 720 1
+ 51 3427
= 3426 3428
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3424 3435
imp 1206 3436
all 3437
all 3438
imp 3439 89
imp 389 3440
imp 3441 89
* 820 5
+ 17 3443
* 820 1
+ 51 3445
= 3444 3446
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 2474 3453
imp 1233 3454
all 3455
all 3456
imp 3457 89
imp 259 3458
imp 3459 89
= 2519 5
imp 3461 89
all 3462
imp 3463 89
imp 3460 3464
all 3465
imp 3466 89
imp 3442 3467
imp 3468 89
imp 3410 3469
imp 3470 89
imp 3406 3471
imp 3472 89
imp 2875 2332
all 3474
all 3475
= 2806 2894
imp 3477 89
all 3478
imp 3479 89
+ 2899 549
= 17 3481
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
imp 3480 3486
imp 3487 89
imp 3488 89
imp 3476 3489
imp 3490 89
imp 3491 89
imp 773 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
= 394 757
imp 3501 89
= 542 757
imp 3503 89
= 184 2876
imp 3505 89
all 3506
imp 3507 89
imp 3508 2332
all 3509
all 3510
s 820
* 3512 5
s 3513
= 2843 3514
imp 3515 89
all 3516
imp 3517 89
* 1 3514
+ 3519 720
= 17 3520
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
imp 3518 3525
imp 3526 89
imp 3527 89
imp 3511 3528
imp 3529 89
imp 3530 89
imp 773 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
= 394 0
imp 3540 3405
= 246 542
imp 3542 89
all 3543
imp 3544 89
imp 3508 949
all 3546
all 3547
= 695 3514
imp 3549 89
all 3550
imp 3551 89
+ 3519 127
= 17 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 3552 3558
imp 3559 89
imp 3560 89
imp 3548 3561
imp 3562 89
imp 3563 89
imp 773 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 3453
imp 1233 3573
all 3574
all 3575
imp 3576 89
imp 3410 3577
imp 3578 89
* 2755 5
+ 17 3580
* 2755 1
+ 51 3582
= 3581 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 2474 3590
imp 2761 3591
all 3592
all 3593
imp 3594 89
imp 259 3595
imp 3596 89
= 2536 5
imp 3598 89
all 3599
imp 3600 89
imp 3597 3601
all 3602
imp 3603 89
imp 3579 3604
imp 3605 89
imp 3545 3606
imp 3607 89
imp 3541 3608
imp 3609 89
= 2996 542
imp 3120 3611
imp 3126 1606
imp 3613 89
imp 3612 3614
imp 3615 89
= 142 1
imp 2373 3617
imp 3616 3618
imp 3610 3619
imp 3539 3620
imp 3504 3621
= 549 757
imp 3623 89
v n12
= 184 3625
imp 3626 89
all 3627
imp 3628 89
imp 3629 2332
all 3630
all 3631
+ 3512 1
s 2755
* 3634 5
s 3635
= 3633 3636
imp 3637 89
all 3638
imp 3639 89
* 1 3636
+ 3641 820
= 17 3642
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
imp 3640 3647
imp 3648 89
imp 3649 89
imp 3632 3650
imp 3651 89
imp 3652 89
imp 773 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
= 542 0
imp 3662 3540
= 246 549
imp 3664 89
all 3665
imp 3666 89
imp 3629 949
all 3668
all 3669
= 695 3636
imp 3671 89
all 3672
imp 3673 89
+ 3641 127
= 17 3675
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
imp 3674 3680
imp 3681 89
imp 3682 89
imp 3670 3683
imp 3684 89
imp 3685 89
imp 773 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 3590
imp 2761 3695
all 3696
all 3697
imp 3698 89
imp 3545 3699
imp 3700 89
* 2876 5
+ 17 3702
* 2876 1
+ 51 3704
= 3703 3705
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 2474 3712
imp 2882 3713
all 3714
all 3715
imp 3716 89
imp 259 3717
imp 3718 89
= 3122 5
imp 3720 89
all 3721
imp 3722 89
imp 3719 3723
all 3724
imp 3725 89
imp 3701 3726
imp 3727 89
imp 3667 3728
imp 3729 89
imp 3663 3730
imp 3731 89
= 758 720
imp 3733 89
all 3734
imp 3735 89
= 2995 549
imp 3736 3737
= 3138 757
imp 3739 89
all 3740
imp 3741 89
imp 3742 1626
imp 3743 89
imp 3738 3744
imp 3745 89
= 394 1
imp 2565 3747
imp 3746 3748
imp 3732 3749
imp 3661 3750
imp 3624 3751
all 3752
= 720 757
imp 3754 89
v n13
= 184 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 2332
all 3761
all 3762
+ 3634 1
s 2876
* 3765 5
s 3766
= 3764 3767
imp 3768 89
all 3769
imp 3770 89
* 1 3767
+ 3772 2755
= 17 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 3771 3778
imp 3779 89
imp 3780 89
imp 3763 3781
imp 3782 89
imp 3783 89
imp 773 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
= 549 0
imp 3793 1606
= 246 720
imp 3795 89
all 3796
imp 3797 89
imp 2754 949
all 3799
all 3800
= 695 2773
imp 3802 89
all 3803
imp 3804 89
+ 2778 127
= 17 3806
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
imp 3805 3811
imp 3812 89
imp 3813 89
imp 3801 3814
imp 3815 89
imp 3816 89
imp 773 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 3712
imp 2882 3826
all 3827
all 3828
imp 3829 89
imp 523 3830
imp 3831 89
= 59 3625
imp 3833 89
all 3834
imp 3835 89
imp 3836 1148
all 3837
* 3625 5
+ 17 3839
* 3625 1
+ 51 3841
= 3840 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 2474 3849
imp 3838 3850
all 3851
all 3852
imp 3853 89
imp 259 3854
imp 3855 89
imp 3856 665
all 3857
imp 3858 89
imp 3832 3859
imp 3860 89
imp 3798 3861
imp 3862 89
imp 3794 3863
imp 3864 89
= 758 820
imp 3866 89
all 3867
imp 3868 89
= 2995 720
imp 3869 3870
+ 820 1
= 3872 757
imp 3873 89
all 3874
imp 3875 89
imp 3876 1626
imp 3877 89
imp 3871 3878
imp 3879 89
imp 2565 1839
imp 3880 3881
imp 3865 3882
imp 3792 3883
imp 3755 3884
all 3885
all 3886
= 820 757
imp 3888 89
v n14
= 184 3890
imp 3891 89
all 3892
imp 3893 89
imp 3894 2332
all 3895
all 3896
s 3625
* 3898 5
s 3899
= 2631 3900
imp 3901 89
all 3902
imp 3903 89
* 1 3900
+ 3905 542
= 17 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3904 3911
imp 3912 89
imp 3913 89
imp 3897 3914
imp 3915 89
imp 3916 89
imp 773 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 1876 1606
imp 3825 2485
imp 1150 3927
all 3928
all 3929
imp 3930 89
imp 523 3931
imp 3932 89
imp 2474 3435
imp 1206 3934
all 3935
all 3936
imp 3937 89
imp 259 3938
imp 3939 89
imp 3940 665
all 3941
imp 3942 89
imp 3933 3943
imp 3944 89
imp 389 3945
imp 3946 89
imp 3926 3947
imp 3948 89
= 758 2755
imp 3950 89
all 3951
imp 3952 89
= 2995 820
imp 3953 3954
+ 2755 1
= 3956 757
imp 3957 89
all 3958
imp 3959 89
imp 3960 1626
imp 3961 89
imp 3955 3962
imp 3963 89
imp 3964 3881
imp 3949 3965
imp 3925 3966
imp 3889 3967
all 3968
all 3969
all 3970
= 142 757
imp 3972 89
imp 2754 2332
all 3974
all 3975
= 2631 2773
imp 3977 89
all 3978
imp 3979 89
+ 2778 542
= 17 3981
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 3980 3986
imp 3987 89
imp 3988 89
imp 3976 3989
imp 3990 89
imp 3991 89
imp 773 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
= 2995 142
imp 2516 4001
imp 2523 1626
imp 4003 89
imp 4002 4004
imp 4005 89
imp 4006 3881
imp 3949 4007
imp 4000 4008
imp 3973 4009
all 4010
all 4011
all 4012
all 4013
all 4014
= 51 0
imp 4016 206
= 246 51
imp 4018 89
all 4019
imp 4020 89
imp 1394 1148
all 4022
+ 17 759
+ 51 55
= 4024 4025
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 2474 4032
imp 4023 4033
all 4034
all 4035
imp 4036 89
imp 259 4037
imp 4038 89
imp 4039 123
all 4040
imp 4041 89
imp 4039 4042
imp 4043 89
imp 4021 4044
imp 4045 89
imp 4017 4046
imp 4047 89
imp 4048 977
all 4049
= 757 0
imp 4051 206
= 246 757
imp 4053 89
all 4054
imp 4055 89
+ 17 1104
* 757 1
+ 51 4058
= 4057 4059
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 2474 4066
imp 1415 4067
all 4068
all 4069
imp 4070 89
imp 259 4071
imp 4072 89
imp 4073 123
all 4074
imp 4075 89
imp 4073 4076
imp 4077 89
imp 4056 4078
imp 4079 89
imp 4052 4080
imp 4081 89
imp 4082 977
all 4083
imp 4084 89
imp 4050 4085
imp 4086 89
imp 4087 89
imp 4015 4088
mp 4015 2511 2511
intro 4090
intro 4091
mp 4089 2511 4092
intro 4093
dne 4094
spec 4014 394 4095
spec 3971 142 4096
spec 3887 127 4097
spec 3753 5 4098
spec 3622 1 4099
= 2383 757
imp 4101 89
all 4102
imp 4103 89
spec 196 757 2511
= 2383 549
imp 4106 89
all 4107
imp 4108 89
imp 3723 3164
imp 4109 4110
= 2383 17
imp 4112 89
all 4113
imp 4114 89
imp 123 3164
imp 4115 4116
all 4117
spec 140 1426 2511
spec 4118 394 4119
spec 4111 757 4120
mp 3156 4121 2511
imp 2994 3723
spec 125 394 2511
spec 4123 757 4124
mp 3501 4125 2511
mp 3112 4122 4126
mp 4104 4105 4127
intro 4128
mp 3502 4100 4129
mp 3500 4130 2511
mp 3473 4131 2511
mp 3116 4132 2511
mp 2565 4133 2511
mp 2573 3404 4134
mp 2572 2511 4135
intro 4136
gen 4137
mp 2567 2570 4138
intro 4139
dne 4140
mp 2551 2511 4141
intro 4142
gen 4143
mp 2529 2549 4144
intro 4145
dne 4146
intro 4147
intro 4148
intro 4149
intro 4150
gen 4151
gen 4152
gen 4153
gen 4154
mp 2510 2512 4155
intro 4156
intro 4157
intro 4158
mp 747 2511 2511
intro 4160
intro 4161
mp 750 2511 4162
intro 4163
dne 4164
mp 405 4165 2511
intro 4166
intro 4167
gen 4168
gen 4169
gen 4170
mp 2382 4159 4171
intro 4172
= 592 2846
imp 4174 89
all 4175
imp 4176 89
+ 2851 142
= 17 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
imp 4177 4183
imp 4184 89
imp 4185 89
imp 2842 4186
imp 4187 89
imp 4188 89
imp 773 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 1474 2666
imp 4197 4198
all 4199
all 4200
imp 2377 4201
all 4202
imp 1100 2332
all 4204
all 4205
= 592 1105
imp 4207 89
all 4208
imp 4209 89
+ 1110 142
= 17 4211
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
imp 4210 4216
imp 4217 89
imp 4218 89
imp 4206 4219
imp 4220 89
imp 4221 89
imp 773 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 777 2332
all 4231
all 4232
imp 4233 965
imp 4234 89
imp 4235 89
imp 773 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 1474 4244
imp 4230 4245
all 4246
all 4247
ind 2377
= 5 757
refl 1
law 4251
subst 1547 1 51 2511 4252
spec 812 757 2511
subst 4244 51 1 4253 4254
intro 4255
spec 1454 1 2511
imp 541 1356
all 4258
all 4259
= 592 2968
imp 4261 89
all 4262
imp 4263 89
+ 2973 142
= 17 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
imp 4264 4270
imp 4271 89
imp 4272 89
imp 4260 4273
imp 4274 89
imp 4275 89
imp 1143 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
subst 4284 5 757 2511 2511
mp 1453 4257 4285
mp 977 4256 4286
intro 4287
= 2383 1105
imp 4289 89
all 4290
imp 4291 89
+ 1110 757
= 17 4293
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
imp 4292 4298
imp 4299 89
imp 4300 89
imp 4206 4301
imp 4302 89
imp 4303 89
imp 773 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
= 2391 1105
imp 4313 89
all 4314
imp 4315 89
+ 1110 394
= 17 4317
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
imp 4316 4322
imp 4323 89
imp 4324 89
imp 4206 4325
imp 4326 89
imp 4327 89
imp 773 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4206 1119
imp 4337 89
imp 4338 89
imp 773 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 1839
imp 4336 4348
imp 4347 119
imp 4230 4350
all 4351
spec 2746 51 2747
spec 4352 5 4353
spec 4349 757 4354
mp 4230 4355 2511
spec 1130 757 2511
mp 4312 4356 4357
mp 4250 4288 4358
intro 4359
intro 4360
gen 4361
gen 4362
mp 4248 4249 4363
* 1 757
= 17 4365
imp 4366 89
imp 2728 4367
imp 4368 89
imp 4369 89
all 4370
= 695 2932
imp 4372 89
all 4373
imp 4374 89
+ 2937 127
= 17 4376
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
imp 4375 4381
imp 4382 89
imp 4383 89
imp 2929 4384
imp 4385 89
imp 4386 89
imp 773 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
= 184 3512
imp 4396 89
all 4397
imp 4398 89
imp 4399 2332
all 4400
all 4401
* 2835 5
s 4403
= 695 4404
imp 4405 89
all 4406
imp 4407 89
* 1 4404
+ 4409 127
= 17 4410
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 4408 4415
imp 4416 89
imp 4417 89
imp 4402 4418
imp 4419 89
imp 4420 89
imp 773 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
= 5 4365
imp 4430 89
imp 4429 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4395 4436
imp 2579 993
imp 4438 89
imp 4439 89
imp 773 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 2373 4431
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 4448 4453
all 4454
spec 1065 757 2511
spec 4455 183 4456
spec 4437 5 4457
mp 4197 4458 2511
spec 1477 1 2511
= 2391 4404
imp 4461 89
all 4462
imp 4463 89
+ 4409 394
= 17 4465
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 4464 4470
imp 4471 89
imp 4472 89
imp 4402 4473
imp 4474 89
imp 4475 89
imp 773 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
= 17 4058
= 184 3634
imp 4486 89
all 4487
imp 4488 89
imp 4489 2332
all 4490
all 4491
* 2922 5
s 4493
= 695 4494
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
imp 4492 4508
imp 4509 89
imp 4510 89
imp 773 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
= 2317 1
subst 1607 17 4058 2511 3320
+ 1 1
= 1 1104
* 3073 5
= 4524 1
+ 759 759
= 4526 1
+ 1 55
+ 5 759
= 4529 8
spec 56 1 2511
refl 4528
law 4532
subst 4530 55 1 4531 4533
+ 1 759
= 4526 4535
refl 3386
law 4537
subst 4536 55 1 4531 4538
subst 4527 4528 4522 4534 4539
spec 3387 1 3393
subst 4525 3386 4522 4540 4541
= 1104 64
refl 4058
law 4544
subst 4543 757 3073 3096 4545
subst 2502 3385 4522 4542 4546
subst 4523 4058 4522 4547 4545
* 1 3073
* 5 3073
= 4550 1
+ 52 52
* 5 51
+ 4553 4553
= 4554 1
+ 1 52
+ 5 4553
= 4557 8
spec 53 1 2511
refl 4556
law 4560
subst 4558 52 1 4559 4561
+ 1 4553
= 4554 4563
refl 4552
law 4565
subst 4564 52 1 4559 4566
subst 4555 4556 4522 4562 4567
* 5 246
+ 4553 59
= 4569 4570
spec 74 1 2511
spec 73 51 4572
spec 4571 51 4573
subst 4551 4552 4522 4568 4574
= 2317 59
refl 4365
law 4577
subst 4576 757 3073 3096 4578
subst 4520 4549 4522 4575 4579
subst 4520 4522 4058 4548 4580
subst 4520 4058 17 4521 4581
imp 3976 3814
imp 4583 89
imp 4584 89
imp 773 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 3476 2908
imp 4594 89
imp 4595 89
imp 773 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
= 3257 4494
imp 4605 89
all 4606
imp 4607 89
+ 4499 2576
= 17 4609
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
imp 4608 4614
imp 4615 89
imp 4616 89
imp 4492 4617
imp 4618 89
imp 4619 89
imp 773 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4604 4628
spec 3308 142 3309
spec 4629 1 4630
= 592 4404
imp 4632 89
all 4633
imp 4634 89
+ 4409 142
= 17 4636
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
imp 4635 4641
imp 4642 89
imp 4643 89
imp 4402 4644
imp 4645 89
imp 4646 89
imp 773 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
= 2391 4494
imp 4656 89
all 4657
imp 4658 89
+ 4499 394
= 17 4660
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
imp 4659 4665
imp 4666 89
imp 4667 89
imp 4492 4668
imp 4669 89
imp 4670 89
imp 773 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 1503 4604
imp 4679 4680
= 184 3765
imp 4682 89
all 4683
imp 4684 89
imp 4685 2332
all 4686
all 4687
s 3512
* 4689 5
s 4690
= 592 4691
imp 4692 89
all 4693
imp 4694 89
* 1 4691
+ 4696 142
= 17 4697
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 4695 4702
imp 4703 89
imp 4704 89
imp 4688 4705
imp 4706 89
imp 4707 89
imp 773 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 3511 3561
imp 4717 89
imp 4718 89
imp 773 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 1474 4727
imp 4716 4728
all 4729
spec 4730 5 2511
spec 4681 1 4731
mp 4655 4732 2511
mp 1474 4733 2511
mp 4593 4631 4734
subst 4519 4365 17 4582 4735
intro 4736
imp 2152 1240
all 4738
all 4739
s 2571
+ 4741 1
= 4742 2157
imp 4743 89
all 4744
imp 4745 89
+ 2162 2571
= 17 4747
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
imp 4746 4752
imp 4753 89
imp 4754 89
imp 4740 4755
imp 4756 89
imp 4757 89
imp 1143 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4740 2404
imp 4767 89
imp 4768 89
imp 1143 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 2771 3989
imp 4778 89
imp 4779 89
imp 1143 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 2771 3814
imp 4789 89
imp 4790 89
imp 1143 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 2573
imp 4788 4800
= 592 2894
imp 4802 89
all 4803
imp 4804 89
+ 2899 142
= 17 4806
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
imp 4805 4811
imp 4812 89
imp 4813 89
imp 2892 4814
imp 4815 89
imp 4816 89
imp 1143 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 2919 119
imp 4825 4826
all 4827
spec 1507 127 2511
spec 4828 17 4829
spec 4801 4058 4830
mp 4777 4831 2511
s 2574
+ 4833 1
= 4834 2968
imp 4835 89
all 4836
imp 4837 89
+ 2973 2574
= 17 4839
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
imp 4838 4844
imp 4845 89
imp 4846 89
imp 4260 4847
imp 4848 89
imp 4849 89
imp 1143 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
= 2550 1
subst 3312 127 2317 2511 3314
+ 5 5
* 17 757
= 1 4862
= 4862 1
* 17 3073
= 4865 1
* 17 51
+ 4867 4867
= 4868 1
+ 17 4867
= 4870 25
spec 53 5 2511
refl 4557
law 4873
subst 4871 4553 5 4872 4874
+ 1 4867
= 4868 4876
refl 4554
law 4878
subst 4877 4553 5 4872 4879
subst 4869 4557 4861 4875 4880
* 17 246
+ 4867 70
= 4882 4883
* 127 8
+ 163 268
= 4885 4886
all 4887
spec 74 5 2511
spec 4888 51 4889
spec 4884 51 4890
subst 4866 4554 4861 4881 4891
= 4862 70
refl 2317
law 4894
subst 4893 757 3073 3096 4895
subst 4864 4550 4861 4892 4896
subst 4863 2317 4861 4897 4895
* 3073 17
= 4899 1
* 51 17
+ 4901 4901
= 4902 1
+ 17 4901
= 4904 25
spec 56 5 2511
refl 4529
law 4907
subst 4905 759 5 4906 4908
+ 1 4901
= 4902 4910
refl 4526
law 4912
subst 4911 759 5 4906 4913
subst 4903 4529 4861 4909 4914
spec 3387 5 3393
subst 4900 4526 4861 4915 4916
* 1 17
= 2550 4918
refl 1104
law 4920
subst 4919 757 3073 3096 4921
subst 4859 4524 4861 4917 4922
subst 4859 4861 2317 4898 4923
subst 4859 2317 127 4860 4924
* 757 542
= 184 4926
imp 4927 89
all 4928
imp 4929 89
imp 4930 1183
all 4931
all 4932
* 4833 5
s 4934
= 4742 4935
imp 4936 89
all 4937
imp 4938 89
* 1 4935
+ 4940 2571
= 17 4941
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
imp 4939 4946
imp 4947 89
imp 4948 89
imp 4933 4949
imp 4950 89
imp 4951 89
imp 1143 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
* 757 549
= 184 4961
imp 4962 89
all 4963
imp 4964 89
imp 4965 1213
all 4966
all 4967
* 757 394
s 4969
* 4970 5
s 4971
= 695 4972
imp 4973 89
all 4974
imp 4975 89
* 1 4972
+ 4977 127
= 17 4978
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
imp 4976 4983
imp 4984 89
imp 4985 89
imp 4968 4986
imp 4987 89
imp 4988 89
imp 1143 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
* 757 720
= 59 4998
imp 4999 89
all 5000
imp 5001 89
imp 5002 1148
all 5003
imp 5004 1164
imp 5004 89
imp 5006 1178
imp 5007 89
imp 5005 5008
imp 5009 89
imp 355 5010
imp 4965 5011
all 5012
all 5013
imp 5014 4986
imp 5015 89
imp 5016 89
imp 1143 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 4997 5025
* 757 820
= 59 5027
imp 5028 89
all 5029
imp 5030 89
imp 5031 1148
all 5032
imp 5033 1164
imp 5033 89
imp 5035 1178
imp 5036 89
imp 5034 5037
imp 5038 89
imp 355 5039
imp 713 5040
all 5041
all 5042
imp 5043 874
imp 5044 89
imp 5045 89
imp 1143 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 2238 5054
all 5055
= 4058 17
imp 5057 89
all 5058
imp 5059 89
= 4058 5
imp 5061 89
all 5062
imp 5063 89
imp 713 5011
all 5065
all 5066
imp 5067 874
imp 5068 89
imp 5069 89
imp 1143 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 1304 5078
all 5079
all 5080
imp 5064 5081
spec 2070 757 2511
spec 5082 5 5083
= 246 593
imp 5085 89
all 5086
imp 5087 89
= 246 886
imp 5089 89
all 5090
imp 5091 89
imp 4519 5064
imp 4312 5093
imp 5092 5094
= 246 1509
imp 5096 89
all 5097
imp 5098 89
= 695 4691
imp 5100 89
all 5101
imp 5102 89
+ 4696 127
= 17 5104
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 5103 5109
imp 5110 89
imp 5111 89
imp 4688 5112
imp 5113 89
imp 5114 89
imp 773 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 5123 1376
imp 4230 5124
imp 5099 5125
all 5126
imp 2373 1376
imp 4230 5128
imp 523 5129
all 5130
all 5131
imp 2390 2171
imp 5133 89
imp 5134 89
imp 773 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 5128
imp 147 5144
all 5145
all 5146
all 5147
spec 2203 757 2511
spec 5148 51 5149
spec 5132 591 5150
spec 5127 757 5151
spec 5095 5 5152
= 2 394
imp 5154 89
all 5155
imp 5156 89
imp 112 250
spec 190 0 2511
spec 5158 142 5159
spec 112 142 2511
mp 5157 5160 5161
mp 5088 5153 5162
mp 4312 5163 4357
mp 4655 5164 2511
mp 5060 5084 5165
spec 5056 1104 5166
spec 5026 4058 5167
* 394 720
= 184 5169
imp 5170 89
all 5171
imp 5172 89
imp 5173 1240
all 5174
all 5175
* 127 542
s 5177
* 5178 5
s 5179
= 2285 5180
imp 5181 89
all 5182
imp 5183 89
* 1 5180
+ 5185 2283
= 17 5186
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 5184 5191
imp 5192 89
imp 5193 89
imp 5176 5194
imp 5195 89
imp 5196 89
imp 1143 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
all 5205
imp 1503 5206
spec 2315 5 2511
spec 5207 1 5208
mp 1474 5209 2511
spec 2312 757 5210
mp 4960 5168 5211
subst 4858 1104 127 4925 5212
mp 4766 4832 5213
mp 4485 4737 5214
mp 4484 2511 5215
intro 5216
gen 5217
mp 1476 4460 5218
intro 5219
dne 5220
intro 5221
mp 4366 2511 2511
intro 5223
intro 5224
mp 4368 2511 5225
intro 5226
dne 5227
mp 4366 5222 5228
intro 5229
mp 2728 2511 2511
intro 5231
intro 5232
mp 4368 2511 5233
intro 5234
dne 5235
mp 2728 5230 5236
intro 5237
mp 4369 5238 2511
mp 2704 2511 5239
intro 5240
gen 5241
mp 4371 4459 5242
intro 5243
dne 5244
intro 5245
intro 5246
gen 5247
gen 5248
intro 5249
gen 5250
mp 4203 4364 5251
mp 2378 4173 5252
intro 5253
* 593 549
= 184 5255
imp 5256 89
all 5257
imp 5258 89
imp 5259 1213
all 5260
all 5261
+ 458 1
* 414 5
s 5264
= 5263 5265
imp 5266 89
all 5267
imp 5268 89
* 1 5265
+ 5270 457
= 17 5271
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 5269 5276
imp 5277 89
imp 5278 89
imp 5262 5279
imp 5280 89
imp 5281 89
imp 1143 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 2312 5290
all 5291
* 0 542
= 184 5293
imp 5294 89
all 5295
imp 5296 89
imp 5297 1183
all 5298
all 5299
* 0 127
s 5301
+ 5302 1
* 0 142
s 5304
* 5305 5
s 5306
= 5303 5307
imp 5308 89
all 5309
imp 5310 89
* 1 5307
+ 5312 5301
= 17 5313
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
imp 5311 5318
imp 5319 89
imp 5320 89
imp 5300 5321
imp 5322 89
imp 5323 89
imp 1143 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
ind 2312
imp 541 1213
all 5334
all 5335
+ 5305 1
= 5337 2968
imp 5338 89
all 5339
imp 5340 89
+ 2973 5304
= 17 5342
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
imp 5341 5347
imp 5348 89
imp 5349 89
imp 5336 5350
imp 5351 89
imp 5352 89
imp 1143 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
* 0 5
* 0 17
= 1 5363
spec 49 5 2511
refl 5362
law 5366
subst 5364 5362 0 5365 5367
imp 777 1213
all 5369
all 5370
imp 5371 965
imp 5372 89
imp 5373 89
imp 1143 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
= 1 5362
spec 49 1 2511
refl 48
law 5385
subst 5383 48 0 5384 5386
spec 1371 5 2511
subst 5382 0 48 5387 5388
subst 5361 0 5362 5368 5389
mp 5332 5333 5390
imp 541 1240
all 5392
all 5393
* 591 394
s 5395
+ 5396 1
= 5397 2968
imp 5398 89
all 5399
imp 5400 89
+ 2973 5395
= 17 5402
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
imp 5401 5407
imp 5408 89
imp 5409 89
imp 5394 5410
imp 5411 89
imp 5412 89
imp 1143 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
+ 17 4918
* 208 17
* 5 127
+ 127 5424
= 5425 1
+ 4918 17
* 6 127
= 1 5428
= 5428 1
* 246 17
* 2998 127
= 5432 1
+ 1 127
= 128 5434
spec 15 17 2511
spec 5435 4918 5436
+ 4901 4918
+ 3367 5424
+ 1 5424
= 5439 5440
spec 56 17 2511
refl 5438
law 5443
subst 5441 4901 17 5442 5444
spec 3391 1 3392
spec 3390 17 5446
subst 5433 5438 5422 5445 5447
subst 5433 5422 5427 5437 5448
= 5428 1055
= 6 1
spec 15 1 2511
spec 14 51 5452
= 1 3006
= 3006 1
+ 1 0
s 5456
= 3051 208
add0 1
law 5459
refl 5457
law 5461
subst 5458 5456 1 5460 5462
addS 1 0
law 5464
subst 5455 5457 208 5463 5465
refl 3214
law 5467
subst 5454 3214 208 5466 5468
subst 5451 3214 246 5453 5469
refl 5423
law 5471
subst 5450 208 246 5470 5472
subst 5430 5431 5427 5449 5473
subst 5429 5423 5427 5474 5472
subst 5426 5427 5423 5475 5437
* 542 720
+ 720 5477
= 184 5478
imp 5479 89
all 5480
imp 5481 89
imp 5482 1240
all 5483
all 5484
* 142 542
+ 542 5486
s 5487
* 5488 5
s 5489
= 695 5490
imp 5491 89
all 5492
imp 5493 89
* 1 5490
+ 5495 127
= 17 5496
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
imp 5494 5501
imp 5502 89
imp 5503 89
imp 5485 5504
imp 5505 89
imp 5506 89
imp 1143 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
+ 5 64
* 208 5
* 5 17
+ 17 5518
= 5519 1
+ 64 5
* 6 17
= 1 5522
= 5522 1
* 246 5
* 2998 17
= 5526 1
spec 3011 64 3012
+ 759 64
+ 4901 5518
+ 1 5518
= 5530 5531
refl 5529
law 5533
subst 5532 759 5 4906 5534
spec 3390 5 5446
subst 5527 5529 5516 5535 5536
subst 5527 5516 5521 5528 5537
= 5522 4918
refl 5517
law 5540
subst 5539 208 246 5470 5541
subst 5524 5525 5521 5538 5542
subst 5523 5517 5521 5543 5541
subst 5520 5521 5517 5544 5528
= 184 5477
imp 5546 89
all 5547
imp 5548 89
imp 5549 1240
all 5550
all 5551
s 5486
* 5553 5
s 5554
= 695 5555
imp 5556 89
all 5557
imp 5558 89
* 1 5555
+ 5560 127
= 17 5561
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
imp 5559 5566
imp 5567 89
imp 5568 89
imp 5552 5569
imp 5570 89
imp 5571 89
imp 1143 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
= 2244 5490
imp 5581 89
all 5582
imp 5583 89
+ 5495 2242
= 17 5585
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
imp 5584 5590
imp 5591 89
imp 5592 89
imp 5485 5593
imp 5594 89
imp 5595 89
imp 1143 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5580 5604
imp 713 2768
all 5606
all 5607
imp 5608 874
imp 5609 89
imp 5610 89
imp 1143 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
+ 820 542
= 184 5620
imp 5621 89
all 5622
imp 5623 89
imp 5624 2768
all 5625
all 5626
+ 542 127
s 5628
+ 5629 1
+ 549 142
s 5631
* 5632 5
s 5633
= 5630 5634
imp 5635 89
all 5636
imp 5637 89
* 1 5634
+ 5639 5628
= 17 5640
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
imp 5638 5645
imp 5646 89
imp 5647 89
imp 5627 5648
imp 5649 89
imp 5650 89
imp 1143 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 5619 5659
all 5660
imp 4740 2431
imp 5662 89
imp 5663 89
imp 1143 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 713 2889
all 5673
all 5674
imp 5675 874
imp 5676 89
imp 5677 89
imp 1143 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
+ 2755 542
= 184 5687
imp 5688 89
all 5689
imp 5690 89
imp 5691 2889
all 5692
all 5693
+ 720 142
s 5695
* 5696 5
s 5697
= 2244 5698
imp 5699 89
all 5700
imp 5701 89
* 1 5698
+ 5703 2242
= 17 5704
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
imp 5702 5709
imp 5710 89
imp 5711 89
imp 5694 5712
imp 5713 89
imp 5714 89
imp 1143 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5686 5723
all 5724
all 5725
imp 5672 5726
spec 2273 17 2511
spec 5727 5 5728
mp 1492 5729 2511
spec 5661 4918 5730
spec 5605 64 5731
mp 2312 5732 2511
subst 5515 5516 5517 5545 5733
subst 5421 5422 5423 5476 5734
intro 5735
gen 5736
mp 5292 5391 5737
intro 5738
gen 5739
gen 5740
mp 2316 5254 5741
intro 5742
imp 890 1240
all 5744
all 5745
imp 5746 993
imp 5747 89
imp 5748 89
imp 1143 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
+ 720 886
= 184 5758
imp 5759 89
all 5760
imp 5761 89
imp 5762 1240
all 5763
all 5764
+ 542 591
s 5766
* 5767 5
s 5768
= 2244 5769
imp 5770 89
all 5771
imp 5772 89
* 1 5769
+ 5774 2242
= 17 5775
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
imp 5773 5780
imp 5781 89
imp 5782 89
imp 5765 5783
imp 5784 89
imp 5785 89
imp 1143 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5757 5794
all 5795
imp 2270 5796
all 5797
+ 549 0
= 184 5799
imp 5800 89
all 5801
imp 5802 89
imp 5803 1213
all 5804
all 5805
+ 142 127
s 5807
+ 5808 1
+ 394 0
s 5810
* 5811 5
s 5812
= 5809 5813
imp 5814 89
all 5815
imp 5816 89
* 1 5813
+ 5818 5807
= 17 5819
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 5817 5824
imp 5825 89
imp 5826 89
imp 5806 5827
imp 5828 89
imp 5829 89
imp 1143 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5382 5838
all 5839
ind 2270
+ 720 0
= 184 5842
imp 5843 89
all 5844
imp 5845 89
imp 5846 1240
all 5847
all 5848
+ 542 0
s 5850
* 5851 5
s 5852
= 2244 5853
imp 5854 89
all 5855
imp 5856 89
* 1 5853
+ 5858 2242
= 17 5859
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
imp 5857 5864
imp 5865 89
imp 5866 89
imp 5849 5867
imp 5868 89
imp 5869 89
imp 1143 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5371 1360
imp 5879 89
imp 5880 89
imp 1143 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 777 1240
all 5890
all 5891
imp 5892 1360
imp 5893 89
imp 5894 89
imp 1143 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5892 965
imp 5904 89
imp 5905 89
imp 1143 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
all 5912
imp 5913 89
= 0 1
imp 5914 5915
imp 5903 5916
imp 777 2768
all 5918
all 5919
= 592 760
imp 5921 89
all 5922
imp 5923 89
+ 765 142
= 17 5925
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 5924 5930
imp 5931 89
imp 5932 89
imp 5920 5933
imp 5934 89
imp 5935 89
imp 1143 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5920 965
imp 5945 89
imp 5946 89
imp 1143 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5955 119
imp 5944 5956
all 5957
imp 1008 2889
all 5959
all 5960
imp 5961 1079
imp 5962 89
imp 5963 89
imp 1143 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
imp 5961 1043
imp 5973 89
imp 5974 89
imp 1143 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 89
all 5981
imp 5982 89
imp 5983 119
imp 5972 5984
all 5985
all 5986
spec 1289 17 2511
spec 5987 0 5988
spec 5958 0 5989
spec 5917 1 5990
spec 1371 17 2511
mp 5889 5991 5992
mp 5382 5993 2511
+ 5811 1
= 5995 2968
imp 5996 89
all 5997
imp 5998 89
+ 2973 5810
= 17 6000
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
imp 5999 6005
imp 6006 89
imp 6007 89
imp 5394 6008
imp 6009 89
imp 6010 89
imp 1143 6011
imp 6012 89
imp 6013 89
all 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
+ 127 0
= 1 6020
add0 17
law 6022
refl 3052
law 6024
subst 6021 3052 17 6023 6025
= 1 3052
refl 3050
law 6028
subst 6027 3050 5 3056 6029
subst 5672 5 3050 6030 2511
subst 6019 17 3052 6026 6031
subst 5878 0 1 5994 6032
intro 6033
gen 6034
mp 5840 5841 6035
imp 1008 2768
all 6037
all 6038
imp 6039 1043
imp 6040 89
imp 6041 89
imp 1143 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
all 6051
imp 5686 89
all 6053
imp 6054 89
spec 1459 127 2511
spec 6055 5 6056
+ 820 1509
= 184 6058
imp 6059 89
all 6060
imp 6061 89
imp 6062 2768
all 6063
all 6064
+ 2114 1
+ 549 593
s 6067
* 6068 5
s 6069
= 6066 6070
imp 6071 89
all 6072
imp 6073 89
* 1 6070
+ 6075 2113
= 17 6076
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 6074 6081
imp 6082 89
imp 6083 89
imp 6065 6084
imp 6085 89
imp 6086 89
imp 1143 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
+ 820 549
= 184 6096
imp 6097 89
all 6098
imp 6099 89
imp 6100 2768
all 6101
all 6102
+ 549 394
s 6104
* 6105 5
s 6106
= 5630 6107
imp 6108 89
all 6109
imp 6110 89
* 1 6107
+ 6112 5628
= 17 6113
imp 6114 89
all 6115
imp 6116 89
imp 6117 89
imp 6111 6118
imp 6119 89
imp 6120 89
imp 6103 6121
imp 6122 89
imp 6123 89
imp 1143 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 1347 1255
all 6133
imp 6134 89
+ 2755 2669
= 184 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 2889
all 6141
all 6142
+ 549 127
s 6144
+ 6145 1
s 5758
* 6147 5
s 6148
= 6146 6149
imp 6150 89
all 6151
imp 6152 89
* 1 6149
+ 6154 6144
= 17 6155
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
imp 6153 6160
imp 6161 89
imp 6162 89
imp 6143 6163
imp 6164 89
imp 6165 89
imp 1143 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 6134 209
imp 6135 119
imp 6176 89
imp 6175 6177
imp 1513 2768
all 6179
all 6180
imp 6181 2348
imp 6182 89
imp 6183 89
imp 1143 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 2152 2889
all 6193
all 6194
imp 6195 2171
imp 6196 89
imp 6197 89
imp 1143 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 2673 2889
all 6207
all 6208
imp 6209 2717
imp 6210 89
imp 6211 89
imp 1143 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 398 977
imp 1147 6221
all 6222
imp 6223 1545
imp 6223 89
imp 6225 1547
imp 6226 89
imp 6224 6227
imp 6228 89
imp 6220 6229
imp 6206 6230
imp 3838 1164
imp 3838 89
imp 6233 1178
imp 6234 89
imp 6232 6235
imp 6236 89
imp 355 6237
imp 2754 6238
all 6239
all 6240
= 592 2773
imp 6242 89
all 6243
imp 6244 89
+ 2778 142
= 17 6246
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
imp 6245 6251
imp 6252 89
imp 6253 89
imp 6241 6254
imp 6255 89
imp 6256 89
imp 1143 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 4399 6238
all 6266
all 6267
imp 6268 4418
imp 6269 89
imp 6270 89
imp 1143 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 1347 977
imp 1204 6280
all 6281
imp 6282 1545
imp 6282 89
imp 6284 1547
imp 6285 89
imp 6283 6286
imp 6287 89
imp 6279 6288
imp 6265 6289
all 6290
= 59 3756
imp 6292 89
all 6293
imp 6294 89
imp 6295 1148
all 6296
imp 6297 1164
imp 6297 89
imp 6299 1178
imp 6300 89
imp 6298 6301
imp 6302 89
imp 355 6303
imp 1008 6304
all 6305
all 6306
imp 6307 1079
imp 6308 89
imp 6309 89
imp 1143 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 1513 6304
all 6319
all 6320
imp 6321 1533
imp 6322 89
imp 6323 89
imp 1143 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 1231 1255
all 6333
imp 6334 1545
imp 6334 89
imp 6336 1547
imp 6337 89
imp 6335 6338
imp 6339 89
imp 6332 6340
imp 6318 6341
all 6342
all 6343
spec 1556 142 2511
spec 6344 17 6345
spec 6291 1 6346
spec 6231 5 6347
mp 6050 6348 2511
mp 6192 6349 2511
mp 6176 2511 2511
intro 6351
intro 6352
mp 6178 6350 6353
intro 6354
dne 6355
mp 6135 6356 2511
refl 5
law 6358
subst 1627 5 1 6357 6359
imp 541 2889
all 6361
all 6362
+ 5632 1
= 6364 2968
imp 6365 89
all 6366
imp 6367 89
+ 2973 5631
= 17 6369
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
imp 6368 6374
imp 6375 89
imp 6376 89
imp 6363 6377
imp 6378 89
imp 6379 89
imp 1143 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
s 148
+ 142 183
= 2243 1
+ 17 142
+ 51 6392
+ 394 313
= 1 6394
= 6394 1
+ 142 3003
+ 51 127
+ 394 6398
= 6399 1
+ 51 148
+ 51 2242
= 6402 246
+ 1 394
= 2519 6404
spec 15 142 2511
spec 6405 17 6406
refl 6401
law 6408
subst 6403 148 6392 6407 6409
+ 394 246
+ 51 2519
= 6411 6412
+ 542 8
+ 5 2536
= 6414 6415
all 6416
spec 34 142 2511
spec 6417 51 6418
spec 6413 17 6419
subst 6400 6401 6393 6410 6420
= 6394 2519
= 313 1
spec 5435 51 5436
+ 127 51
= 1 6425
= 6425 1
s 6020
= 6428 208
refl 3053
law 6430
subst 6429 3052 17 6023 6431
addS 17 0
law 6433
subst 6427 3053 183 6432 6434
refl 3008
law 6436
subst 6426 3008 183 6435 6437
subst 6423 3008 3003 6424 6438
refl 6390
law 6440
subst 6422 183 3003 6439 6441
subst 6396 6397 6393 6421 6442
subst 6395 6390 6393 6443 6441
+ 6392 51
+ 127 394
+ 6446 51
= 6447 1
+ 51 142
+ 17 6449
+ 127 246
+ 51 128
= 6451 6452
+ 142 8
+ 5 143
= 6454 6455
all 6456
spec 34 17 2511
spec 6457 51 6458
spec 6453 142 6459
+ 142 51
+ 17 6461
+ 394 51
+ 127 6463
= 6464 128
spec 6405 51 6406
refl 6462
law 6467
subst 6465 6461 6449 6466 6468
+ 6446 1
+ 127 2519
= 6470 6471
+ 142 5
+ 6473 1
= 6474 6454
all 6475
spec 23 17 2511
spec 6476 142 6477
spec 6472 51 6478
subst 6448 6462 6450 6469 6479
subst 6448 6450 6393 6460 6480
s 6392
= 1 6447
+ 6392 0
s 6484
+ 6446 0
s 6486
= 6487 208
add0 6392
law 6489
refl 6485
law 6491
subst 6488 6484 6392 6490 6492
addS 6392 0
law 6494
subst 6448 6485 6482 6493 6495
refl 6445
law 6497
subst 6483 6445 6482 6496 6498
= 2243 208
refl 6389
law 6501
subst 6500 148 6392 6407 6502
subst 6391 6482 6445 6499 6503
subst 6391 6445 6393 6481 6504
subst 6391 6393 6390 6444 6505
+ 2755 720
s 6507
= 184 6508
imp 6509 89
all 6510
imp 6511 89
imp 6512 2889
all 6513
all 6514
s 2102
s 6516
* 6517 5
s 6518
= 695 6519
imp 6520 89
all 6521
imp 6522 89
* 1 6519
+ 6524 127
= 17 6525
imp 6526 89
all 6527
imp 6528 89
imp 6529 89
imp 6523 6530
imp 6531 89
imp 6532 89
imp 6515 6533
imp 6534 89
imp 6535 89
imp 1143 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
refl 128
law 6545
= 59 2113
imp 6547 89
all 6548
imp 6549 89
imp 6550 977
imp 1347 6551
all 6552
imp 6553 89
= 184 6507
imp 6555 89
all 6556
imp 6557 89
imp 6558 2889
all 6559
all 6560
* 6516 5
s 6562
= 695 6563
imp 6564 89
all 6565
imp 6566 89
* 1 6563
+ 6568 127
= 17 6569
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
imp 6567 6574
imp 6575 89
imp 6576 89
imp 6561 6577
imp 6578 89
imp 6579 89
imp 1143 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
= 59 6104
imp 6589 89
all 6590
imp 6591 89
imp 6592 977
imp 1147 6593
all 6594
imp 6595 89
imp 6596 6544
imp 6588 6597
imp 713 6238
all 6599
all 6600
imp 6601 874
imp 6602 89
imp 6603 89
imp 1143 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
imp 890 6238
all 6613
all 6614
imp 6615 993
imp 6616 89
imp 6617 89
imp 1143 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 1208 6626
imp 6612 6627
all 6628
spec 1342 142 2511
spec 6629 148 6630
spec 6598 128 6631
mp 6132 6632 2511
imp 6553 6134
imp 6134 6553
imp 6635 89
imp 6634 6636
+ 549 17
= 59 6638
imp 6639 89
all 6640
imp 6641 89
imp 6642 977
imp 1147 6643
all 6644
imp 1147 1567
all 6646
imp 6645 6647
imp 6647 6645
imp 6649 89
imp 6648 6650
imp 6651 89
spec 2223 142 2511
spec 6652 17 6653
mp 6634 2511 2511
intro 6655
intro 6656
mp 6637 6654 6657
intro 6658
dne 6659
mp 6553 6660 2511
mp 6134 2511 6661
intro 6662
mp 6554 6633 6663
subst 6544 128 128 6546 6664
subst 6388 6389 6390 6506 6665
subst 6174 1 5 6360 6666
mp 6095 2511 6667
intro 6668
mp 6175 2511 2511
intro 6670
intro 6671
mp 6178 6350 6672
intro 6673
dne 6674
mp 6134 6675 2511
subst 1627 5 208 6676 6359
+ 549 591
s 6678
+ 6679 1
= 6680 2968
imp 6681 89
all 6682
imp 6683 89
+ 2973 6678
= 17 6685
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
imp 6684 6690
imp 6691 89
imp 6692 89
imp 6363 6693
imp 6694 89
imp 6695 89
imp 1143 6696
imp 6697 89
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
s 128
+ 127 208
s 6473
= 6707 1
+ 51 5434
+ 142 6
= 1 6710
= 6710 1
+ 142 2998
= 6713 1
+ 51 6473
= 6715 246
+ 1 142
= 143 6717
spec 15 127 2511
spec 6718 1 6719
refl 6452
law 6721
subst 6716 128 5434 6720 6722
+ 142 246
+ 51 143
= 6724 6725
+ 394 8
+ 5 2519
= 6727 6728
all 6729
spec 34 127 2511
spec 6730 51 6731
spec 6726 1 6732
subst 6714 6452 6709 6723 6733
= 6710 143
refl 6706
law 6736
subst 6735 208 246 5470 6737
subst 6712 6451 6709 6734 6738
subst 6711 6706 6709 6739 6737
+ 5434 51
+ 5 142
+ 6742 51
= 6743 1
+ 1 6398
+ 5 246
= 6746 3021
spec 34 1 2511
spec 33 51 6748
spec 6747 127 6749
+ 1 6425
+ 5 6461
= 6752 8
spec 6718 51 6719
refl 6751
law 6755
subst 6753 6425 6398 6754 6756
+ 6742 1
= 6758 6455
spec 23 1 2511
spec 22 127 6760
spec 6759 51 6761
subst 6744 6751 6745 6757 6762
subst 6744 6745 6709 6750 6763
s 5434
= 1 6743
+ 5434 0
s 6767
+ 6742 0
s 6769
= 6770 208
add0 5434
law 6772
refl 6768
law 6774
subst 6771 6767 5434 6773 6775
addS 5434 0
law 6777
subst 6744 6768 6765 6776 6778
refl 6741
law 6780
subst 6766 6741 6765 6779 6781
= 6707 208
refl 6705
law 6784
subst 6783 128 5434 6720 6785
subst 6708 6765 6741 6782 6786
subst 6708 6741 6709 6764 6787
subst 6708 6709 6706 6740 6788
= 1308 6519
imp 6790 89
all 6791
imp 6792 89
+ 6524 313
= 17 6794
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
imp 6793 6799
imp 6800 89
imp 6801 89
imp 6515 6802
imp 6803 89
imp 6804 89
imp 1143 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6595 6813
imp 6588 6814
imp 6615 1321
imp 6816 89
imp 6817 89
imp 1143 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6823 89
all 6824
imp 6825 89
imp 1206 6826
imp 6612 6827
all 6828
spec 1336 142 2511
spec 6829 148 6830
spec 6815 128 6831
mp 6132 6832 2511
mp 6635 2511 2511
intro 6834
intro 6835
mp 6637 6654 6836
intro 6837
dne 6838
mp 6134 6839 2511
mp 6553 6833 6840
subst 6544 6705 6706 6789 6841
subst 6704 6389 6390 6506 6842
subst 6174 208 5 6677 6843
mp 6095 2511 6844
intro 6845
mp 6135 6669 6846
intro 6847
dne 6848
intro 6849
imp 6195 2431
imp 6851 89
imp 6852 89
imp 1143 6853
imp 6854 89
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
all 6859
imp 6860 89
= 6146 6563
imp 6862 89
all 6863
imp 6864 89
+ 6568 6144
= 17 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 6865 6871
imp 6872 89
imp 6873 89
imp 6561 6874
imp 6875 89
imp 6876 89
imp 1143 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
all 6883
imp 6884 89
imp 6861 6885
spec 6886 1 2511
mp 6050 6887 2511
mp 6132 6850 6888
mp 6095 2511 6889
intro 6890
gen 6891
mp 6052 6057 6892
intro 6893
dne 6894
intro 6895
gen 6896
intro 6897
gen 6898
mp 5798 6036 6899
intro 6900
gen 6901
gen 6902
mp 2274 5743 6903
intro 6904
= 59 5807
imp 6906 89
all 6907
imp 6908 89
imp 6909 977
imp 527 6910
spec 6911 1 2511
mp 446 6912 2511
= 70 142
imp 6914 89
all 6915
imp 6916 89
= 70 6473
imp 6918 89
all 6919
imp 6920 89
imp 1376 6921
imp 6917 6922
spec 2208 1 2511
spec 2207 17 6924
spec 6923 5 6925
mp 446 6926 2511
mp 298 6927 2511
mp 2214 6913 6928
intro 6929
intro 6930
gen 6931
intro 6932
mp 2218 2511 6933
spec 1305 1 2511
mp 446 6935 2511
imp 6921 1376
imp 6917 6937
spec 1675 1 2511
spec 1674 17 6939
spec 6938 5 6940
mp 446 6941 2511
mp 2214 6942 2511
mp 298 6936 6943
intro 6944
intro 6945
gen 6946
intro 6947
mp 2219 6934 6948
intro 6949
gen 6950
gen 6951
mp 2224 6905 6952
intro 6953
= 1729 2210
imp 6955 89
all 6956
imp 6957 89
= 1729 17
imp 6959 89
all 6960
= 1696 5807
imp 6962 89
all 6963
imp 6964 89
* 142 8
= 6966 2210
spec 6963 8 2511
* 394 18
= 6969 1
+ 1727 1729
* 394 17
+ 6972 1694
= 6973 1
= 1695 143
refl 1739
law 6976
subst 6975 1729 17 2511 6977
+ 1 1694
= 6973 6979
refl 6971
law 6981
subst 6980 1727 127 2511 6982
subst 6974 1739 2210 6978 6983
* 394 25
+ 6972 1696
= 6985 6986
* 542 8
+ 2443 2445
= 6988 6989
all 6990
spec 74 142 2511
spec 6991 5 6992
spec 6987 1 6993
subst 6970 6971 2210 6984 6994
mp 6967 6968 6995
intro 6996
mp 6965 2511 6997
intro 6998
gen 6999
mp 6961 2511 7000
intro 7001
dne 7002
mp 6958 2511 7003
intro 7004
gen 7005
mp 271 2511 7006
intro 7007
dne 7008
intro 7009
intro 7010
gen 7011
gen 7012
gen 7013
mp 2209 6954 7014
intro 7015
* 5 2876
s 7017
+ 7018 1
= 7019 783
imp 7020 89
all 7021
imp 7022 89
+ 788 7017
= 142 7024
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
imp 7023 7029
imp 7030 89
imp 355 7031
imp 713 7032
all 7033
all 7034
imp 7035 874
imp 7036 89
imp 7037 89
imp 773 7038
imp 7039 89
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
all 7047
* 5 3625
s 7049
+ 7050 1
= 7051 783
imp 7052 89
all 7053
imp 7054 89
+ 788 7049
= 142 7056
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
imp 7055 7061
imp 7062 89
imp 355 7063
imp 713 7064
all 7065
all 7066
imp 7067 874
imp 7068 89
imp 7069 89
imp 773 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
spec 932 394 2511
spec 7081 1 7082
= 1696 5
imp 7084 89
all 7085
imp 7086 89
imp 2754 7032
all 7088
all 7089
imp 7090 2787
imp 7091 89
imp 7092 89
imp 773 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
* 542 127
s 7102
+ 7103 1
= 7104 2773
imp 7105 89
all 7106
imp 7107 89
+ 2778 7102
= 17 7109
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 7108 7114
imp 7115 89
imp 7116 89
imp 7090 7117
imp 7118 89
imp 7119 89
imp 773 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 2875 7064
all 7129
all 7130
* 549 142
s 7132
+ 7133 1
= 7134 2894
imp 7135 89
all 7136
imp 7137 89
+ 2899 7132
= 17 7139
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 7138 7144
imp 7145 89
imp 7146 89
imp 7131 7147
imp 7148 89
imp 7149 89
imp 773 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
imp 7131 2908
imp 7159 89
imp 7160 89
imp 773 7161
imp 7162 89
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
all 7167
imp 7168 89
= 1727 1
imp 7169 7170
imp 7158 7171
* 5 3756
s 7173
+ 7174 1
= 7175 783
imp 7176 89
all 7177
imp 7178 89
+ 788 7173
= 142 7180
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
imp 7179 7185
imp 7186 89
imp 355 7187
imp 3508 7188
all 7189
all 7190
= 592 3514
imp 7192 89
all 7193
imp 7194 89
+ 3519 142
= 17 7196
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
imp 7195 7201
imp 7202 89
imp 7203 89
imp 7191 7204
imp 7205 89
imp 7206 89
imp 773 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7191 3561
imp 7216 89
imp 7217 89
imp 773 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
imp 7226 119
imp 7215 7227
all 7228
* 5 3890
s 7230
+ 7231 1
= 7232 783
imp 7233 89
all 7234
imp 7235 89
+ 788 7230
= 142 7237
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
imp 7236 7242
imp 7243 89
imp 355 7244
imp 1008 7245
all 7246
all 7247
imp 7248 1079
imp 7249 89
imp 7250 89
imp 773 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
imp 7248 1043
imp 7260 89
imp 7261 89
imp 773 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 7270 119
imp 7259 7271
all 7272
all 7273
spec 1095 542 2511
spec 7274 142 7275
spec 7229 268 7276
spec 7172 17 7277
imp 541 7064
all 7279
all 7280
= 7134 2968
imp 7282 89
all 7283
imp 7284 89
+ 2973 7132
= 17 7286
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
imp 7285 7291
imp 7292 89
imp 7293 89
imp 7281 7294
imp 7295 89
imp 7296 89
imp 773 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 1008 7064
all 7306
all 7307
imp 7308 1043
imp 7309 89
imp 7310 89
imp 773 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
+ 2876 549
= 184 7320
imp 7321 89
all 7322
imp 7323 89
imp 7324 7064
all 7325
all 7326
* 549 127
s 7328
+ 7329 1
+ 820 394
s 7331
* 7332 5
s 7333
= 7330 7334
imp 7335 89
all 7336
imp 7337 89
* 1 7334
+ 7339 7328
= 17 7340
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
imp 7338 7345
imp 7346 89
imp 7347 89
imp 7327 7348
imp 7349 89
imp 7350 89
imp 773 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 7356 89
all 7357
imp 7358 89
imp 7319 7359
imp 713 7188
all 7361
all 7362
imp 7363 874
imp 7364 89
imp 7365 89
imp 773 7366
imp 7367 89
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
all 7372
imp 7373 89
+ 3625 542
= 184 7375
imp 7376 89
all 7377
imp 7378 89
imp 7379 7188
all 7380
all 7381
* 720 127
s 7383
+ 7384 1
+ 2755 142
s 7386
* 7387 5
s 7388
= 7385 7389
imp 7390 89
all 7391
imp 7392 89
* 1 7389
+ 7394 7383
= 17 7395
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
imp 7393 7400
imp 7401 89
imp 7402 89
imp 7382 7403
imp 7404 89
imp 7405 89
imp 773 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 7374 7414
all 7415
imp 2875 7032
all 7417
all 7418
= 2631 2894
imp 7420 89
all 7421
imp 7422 89
+ 2899 542
= 17 7424
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
imp 7423 7429
imp 7430 89
imp 7431 89
imp 7419 7432
imp 7433 89
imp 7434 89
imp 773 7435
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 3508 7064
all 7444
all 7445
imp 7446 3561
imp 7447 89
imp 7448 89
imp 773 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 713 7245
all 7458
all 7459
imp 7460 874
imp 7461 89
imp 7462 89
imp 773 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
+ 3756 542
= 184 7472
imp 7473 89
all 7474
imp 7475 89
imp 7476 7245
all 7477
all 7478
+ 2876 142
s 7480
* 7481 5
s 7482
= 2112 7483
imp 7484 89
all 7485
imp 7486 89
* 1 7483
+ 7488 2110
= 17 7489
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
imp 7487 7494
imp 7495 89
imp 7496 89
imp 7479 7497
imp 7498 89
imp 7499 89
imp 773 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 7471 7508
all 7509
all 7510
imp 7457 7511
v n15
* 5 7513
s 7514
+ 7515 1
= 7516 783
imp 7517 89
all 7518
imp 7519 89
+ 788 7514
= 142 7521
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
imp 7520 7526
imp 7527 89
imp 355 7528
imp 713 7529
all 7530
all 7531
imp 7532 874
imp 7533 89
imp 7534 89
imp 773 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 2106 7529
all 7544
all 7545
imp 7546 2130
imp 7547 89
imp 7548 89
imp 773 7549
imp 7550 89
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 7543 7557
all 7558
all 7559
imp 7374 7560
all 7561
spec 2147 542 2511
spec 7562 394 7563
spec 7512 127 7564
mp 7443 7565 2511
spec 7416 5 7566
spec 7360 1 7567
mp 7046 7568 2511
subst 7305 505 142 2511 7569
mp 7128 7278 7570
mp 7101 7571 2511
= 268 268
= 1729 1727
imp 7574 89
spec 7575 1 2511
refl 268
law 7577
mp 7573 7576 7578
intro 7579
subst 7087 268 17 7572 7580
mp 1754 2511 7581
intro 7582
gen 7583
mp 7048 7083 7584
intro 7585
dne 7586
mp 272 2511 7587
intro 7588
gen 7589
mp 146 2511 7590
intro 7591
dne 7592
intro 7593
intro 7594
intro 7595
gen 7596
gen 7597
gen 7598
gen 7599
gen 7600
mp 2204 7016 7601
intro 7602
imp 890 2087
all 7604
all 7605
imp 7606 993
imp 7607 89
imp 7608 89
imp 773 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 5762 2087
all 7618
all 7619
= 2112 5769
imp 7621 89
all 7622
imp 7623 89
+ 5774 2110
= 17 7625
imp 7626 89
all 7627
imp 7628 89
imp 7629 89
imp 7624 7630
imp 7631 89
imp 7632 89
imp 7620 7633
imp 7634 89
imp 7635 89
imp 773 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 7617 7644
all 7645
imp 2143 7646
all 7647
imp 777 1024
all 7649
all 7650
imp 7651 965
imp 7652 89
imp 7653 89
imp 773 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
imp 5803 1024
all 7663
all 7664
s 1823
+ 7666 1
= 7667 5813
imp 7668 89
all 7669
imp 7670 89
+ 5818 1823
= 17 7672
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
imp 7671 7677
imp 7678 89
imp 7679 89
imp 7665 7680
imp 7681 89
imp 7682 89
imp 773 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7662 7691
all 7692
ind 2143
imp 5846 2087
all 7695
all 7696
= 695 5853
imp 7698 89
all 7699
imp 7700 89
+ 5858 127
= 17 7702
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
imp 7701 7707
imp 7708 89
imp 7709 89
imp 7697 7710
imp 7711 89
imp 7712 89
imp 773 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
= 1 69
= 70 17
imp 777 2087
all 7724
all 7725
imp 7726 965
imp 7727 89
imp 7728 89
imp 773 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7737 977
spec 979 127 2511
spec 7738 1 7739
mp 7662 7740 2511
subst 1547 1 51 7741 4252
subst 7723 51 1 7742 4872
refl 59
law 7744
subst 7722 59 5 7743 7745
imp 541 2087
all 7747
all 7748
= 2391 2968
imp 7750 89
all 7751
imp 7752 89
+ 2973 394
= 17 7754
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 7753 7759
imp 7760 89
imp 7761 89
imp 7749 7762
imp 7763 89
imp 7764 89
imp 773 7765
imp 7766 89
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
subst 7773 17 3052 6026 2511
subst 7721 5 59 7746 7774
intro 7775
gen 7776
mp 7693 7694 7777
* 5 2755
s 7779
+ 7780 1
= 7781 783
imp 7782 89
all 7783
imp 7784 89
+ 788 7779
= 142 7786
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 7785 7791
imp 7792 89
imp 355 7793
imp 1008 7794
all 7795
all 7796
imp 7797 1043
imp 7798 89
imp 7799 89
imp 773 7800
imp 7801 89
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
* 1 394
= 5 7809
imp 7810 89
imp 7808 7811
imp 7812 89
imp 7813 89
all 7814
imp 1513 7794
all 7816
all 7817
imp 7818 1533
imp 7819 89
imp 7820 89
imp 773 7821
imp 7822 89
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
all 7827
imp 7828 89
imp 2152 7032
all 7830
all 7831
imp 7832 2431
imp 7833 89
imp 7834 89
imp 773 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
* 1 542
= 5 7844
imp 7845 89
imp 7843 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
imp 7829 7851
imp 890 7032
all 7853
all 7854
imp 7855 993
imp 7856 89
imp 7857 89
imp 773 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
* 1 549
= 5 7867
imp 7868 89
imp 7319 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 7866 7874
all 7875
spec 1065 142 2511
spec 7876 5 7877
spec 7852 1 7878
mp 7617 7879 2511
imp 6062 7794
all 7881
all 7882
* 542 142
s 7884
+ 7885 1
= 7886 6070
imp 7887 89
all 7888
imp 7889 89
+ 6075 7884
= 17 7891
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 7890 7896
imp 7897 89
imp 7898 89
imp 7883 7899
imp 7900 89
imp 7901 89
imp 773 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
all 7908
imp 7909 89
imp 6140 7032
all 7911
all 7912
= 695 6149
imp 7914 89
all 7915
imp 7916 89
+ 6154 127
= 17 7918
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
imp 7917 7923
imp 7924 89
imp 7925 89
imp 7913 7926
imp 7927 89
imp 7928 89
imp 773 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
* 268 394
* 1727 542
= 7939 1
* 127 7809
* 142 934
= 7942 1729
subst 1627 5 7809 2511 6359
refl 7941
law 7945
subst 7943 7809 5 7944 7946
* 1 894
= 1 7942
= 7942 1
* 1055 394
* 5 142
* 7952 1
* 5 1729
= 7953 7954
spec 86 1 2511
spec 85 127 7956
spec 7955 394 7957
= 7939 7844
= 1729 3396
spec 66 127 2511
spec 7960 1 7961
refl 7938
law 7963
subst 7959 268 1055 7962 7964
= 1 7939
* 1727 1
* 142 59
= 7967 7968
* 1694 1
* 394 59
= 7970 7971
all 7972
spec 86 127 2511
spec 7973 1 7974
spec 7969 394 7975
subst 7966 7938 7941 7976 7964
subst 7950 7938 7951 7965 7977
subst 7950 7951 7948 7958 7978
subst 7949 7941 7948 7979 7946
subst 7940 7951 7948 7958 7965
subst 7940 7948 7941 7980 7981
subst 7940 7941 163 7947 7982
imp 541 7032
all 7984
all 7985
* 7132 820
s 7987
+ 7988 1
= 7989 2968
imp 7990 89
all 7991
imp 7992 89
+ 2973 7987
= 17 7994
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
imp 7993 7999
imp 8000 89
imp 8001 89
imp 7986 8002
imp 8003 89
imp 8004 89
imp 773 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 6100 7794
all 8014
all 8015
= 7104 6107
imp 8017 89
all 8018
imp 8019 89
+ 6112 7102
= 17 8021
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
imp 8020 8026
imp 8027 89
imp 8028 89
imp 8016 8029
imp 8030 89
imp 8031 89
imp 773 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 6558 7032
all 8041
all 8042
imp 8043 6577
imp 8044 89
imp 8045 89
imp 773 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 6512 7032
all 8055
all 8056
* 127 820
s 8058
+ 8059 1
= 8060 6519
imp 8061 89
all 8062
imp 8063 89
+ 6524 8058
= 17 8065
imp 8066 89
all 8067
imp 8068 89
imp 8069 89
imp 8064 8070
imp 8071 89
imp 8072 89
imp 8057 8073
imp 8074 89
imp 8075 89
imp 773 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
all 8082
imp 8083 89
imp 8054 8084
imp 890 7064
all 8086
all 8087
* 127 2755
s 8089
+ 8090 1
= 8091 899
imp 8092 89
all 8093
imp 8094 89
+ 904 8089
= 17 8096
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
imp 8095 8101
imp 8102 89
imp 8103 89
imp 8088 8104
imp 8105 89
imp 8106 89
imp 773 8107
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
imp 7078 8115
all 8116
spec 927 394 2511
spec 8117 148 8118
spec 8085 268 8119
= 7330 6563
imp 8121 89
all 8122
imp 8123 89
+ 6568 7328
= 17 8125
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 8124 8130
imp 8131 89
imp 8132 89
imp 8043 8133
imp 8134 89
imp 8135 89
imp 773 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 7843 8144
spec 8145 1 2511
mp 7808 8146 2511
mp 8040 8120 8147
subst 8013 6389 6390 6506 8148
subst 7937 7938 163 7983 8149
intro 8150
mp 7810 2511 2511
intro 8152
intro 8153
mp 7812 2511 8154
intro 8155
dne 8156
mp 7810 8151 8157
intro 8158
mp 7808 2511 2511
intro 8160
intro 8161
mp 7812 2511 8162
intro 8163
dne 8164
mp 7808 8159 8165
intro 8166
mp 7813 8167 2511
mp 7910 2511 8168
intro 8169
gen 8170
mp 7815 7880 8171
intro 8172
dne 8173
intro 8174
gen 8175
intro 8176
gen 8177
mp 7648 7778 8178
intro 8179
gen 8180
gen 8181
gen 8182
mp 2148 7603 8183
intro 8184
imp 890 2051
all 8186
all 8187
imp 8188 993
imp 8189 89
imp 8190 89
imp 1143 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
all 8197
imp 8198 89
imp 1227 8199
all 8200
imp 2067 8201
all 8202
* 720 549
= 59 8204
imp 8205 89
all 8206
imp 8207 89
imp 8208 1148
all 8209
imp 8210 1164
imp 8210 89
imp 8212 1178
imp 8213 89
imp 8211 8214
imp 8215 89
imp 355 8216
imp 777 8217
all 8218
all 8219
imp 8220 965
imp 8221 89
imp 8222 89
imp 1143 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 1197 8231
all 8232
ind 2067
imp 777 2051
all 8235
all 8236
imp 8237 965
imp 8238 89
imp 8239 89
imp 1143 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 1186 1360
imp 8249 89
imp 8250 89
imp 1143 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
imp 5382 5915
imp 5889 8260
imp 5892 5933
imp 8262 89
imp 8263 89
imp 1143 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 5914 119
imp 8272 8273
all 8274
imp 6039 1079
imp 8276 89
imp 8277 89
imp 1143 8278
imp 8279 89
imp 8280 89
all 8281
imp 8282 89
imp 8283 89
all 8284
imp 8285 89
imp 6050 119
imp 8286 8287
all 8288
all 8289
spec 1289 5 2511
spec 8290 0 8291
spec 8275 0 8292
spec 8261 1 8293
mp 8259 8294 5388
mp 1197 8295 2511
spec 1371 69 2511
subst 8248 0 1 8296 8297
intro 8298
gen 8299
mp 8233 8234 8300
imp 1254 89
all 8302
imp 5619 89
all 8304
imp 8305 89
spec 1459 17 2511
spec 8306 5 8307
* 2755 820
= 59 8309
imp 8310 89
all 8311
imp 8312 89
imp 8313 1148
all 8314
imp 8315 1164
imp 8315 89
imp 8317 1178
imp 8318 89
imp 8316 8319
imp 8320 89
imp 355 8321
imp 1513 8322
all 8323
all 8324
imp 8325 2348
imp 8326 89
imp 8327 89
imp 1143 8328
imp 8329 89
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
all 8334
imp 8335 89
imp 1008 8322
all 8337
all 8338
imp 8339 1043
imp 8340 89
imp 8341 89
imp 1143 8342
imp 8343 89
imp 8344 89
all 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
* 2876 2755
= 59 8351
imp 8352 89
all 8353
imp 8354 89
imp 8355 1148
all 8356
imp 8357 1164
imp 8357 89
imp 8359 1178
imp 8360 89
imp 8358 8361
imp 8362 89
imp 355 8363
imp 2673 8364
all 8365
all 8366
imp 8367 2717
imp 8368 89
imp 8369 89
imp 1143 8370
imp 8371 89
imp 8372 89
all 8373
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
imp 1516 2348
imp 8379 89
imp 8380 89
imp 1143 8381
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
imp 2152 2768
all 8390
all 8391
imp 8392 2171
imp 8393 89
imp 8394 89
imp 1143 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 2673 2768
all 8404
all 8405
imp 8406 2717
imp 8407 89
imp 8408 89
imp 1143 8409
imp 8410 89
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
imp 1347 6221
all 8418
imp 8419 1545
imp 8419 89
imp 8421 1547
imp 8422 89
imp 8420 8423
imp 8424 89
imp 8417 8425
imp 8403 8426
imp 2754 2889
all 8428
all 8429
imp 8430 6254
imp 8431 89
imp 8432 89
imp 1143 8433
imp 8434 89
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
all 8439
imp 8440 89
imp 4399 2889
all 8442
all 8443
imp 8444 4418
imp 8445 89
imp 8446 89
imp 1143 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
all 8453
imp 8454 89
imp 1147 6280
all 8456
imp 8457 1545
imp 8457 89
imp 8459 1547
imp 8460 89
imp 8458 8461
imp 8462 89
imp 8455 8463
imp 8441 8464
all 8465
imp 1008 6238
all 8467
all 8468
imp 8469 1079
imp 8470 89
imp 8471 89
imp 1143 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
imp 1513 6238
all 8481
all 8482
imp 8483 1533
imp 8484 89
imp 8485 89
imp 1143 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 1204 1255
all 8495
imp 8496 1545
imp 8496 89
imp 8498 1547
imp 8499 89
imp 8497 8500
imp 8501 89
imp 8494 8502
imp 8480 8503
all 8504
all 8505
spec 1556 127 2511
spec 8506 17 8507
spec 8466 1 8508
spec 8427 5 8509
mp 1254 8510 2511
mp 8389 8511 2511
mp 1260 2511 2511
intro 8513
intro 8514
mp 1262 8512 8515
intro 8516
dne 8517
mp 1259 8518 2511
subst 1627 5 1 8519 6359
* 542 394
= 59 8521
imp 8522 89
all 8523
imp 8524 89
imp 8525 1255
all 8526
imp 8527 89
imp 2152 8364
all 8529
all 8530
imp 8531 2431
imp 8532 89
imp 8533 89
imp 1143 8534
imp 8535 89
imp 8536 89
all 8537
imp 8538 89
imp 8539 89
all 8540
imp 8541 89
* 549 542
= 59 8543
imp 8544 89
all 8545
imp 8546 89
imp 8547 6221
all 8548
imp 8549 89
imp 8550 8378
imp 8542 8551
* 3625 2876
= 59 8553
imp 8554 89
all 8555
imp 8556 89
imp 8557 1148
all 8558
imp 8559 1164
imp 8559 89
imp 8561 1178
imp 8562 89
imp 8560 8563
imp 8564 89
imp 355 8565
imp 713 8566
all 8567
all 8568
imp 8569 874
imp 8570 89
imp 8571 89
imp 1143 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 890 8566
all 8581
all 8582
imp 8583 993
imp 8584 89
imp 8585 89
imp 1143 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8212 8594
imp 8580 8595
all 8596
spec 1342 1823 2511
spec 8597 17 8598
spec 8552 1 8599
mp 8350 8600 2511
* 394 142
= 1729 8602
imp 8603 89
all 8604
imp 8605 89
= 1696 8521
imp 8607 89
all 8608
imp 8609 89
imp 8547 1567
all 8611
imp 1347 1567
all 8613
imp 8612 8614
imp 8610 8615
= 2445 17
imp 8617 89
all 8618
imp 8619 89
imp 1569 6647
imp 8620 8621
all 8622
spec 1575 127 2511
spec 8623 1823 8624
spec 8616 17 8625
= 2283 1823
spec 8604 142 2511
= 1 8602
= 1696 7809
spec 66 142 2511
spec 8630 127 8631
refl 1823
law 8633
subst 8629 1823 2283 8632 8634
mp 8627 8628 8635
intro 8636
mp 8606 8626 8637
mp 8527 8638 2511
mp 1257 2511 8639
intro 8640
mp 8528 8601 8641
subst 8378 1 5 8520 8642
mp 8336 2511 8643
intro 8644
mp 1258 2511 2511
intro 8646
intro 8647
mp 1262 8512 8648
intro 8649
dne 8650
mp 1257 8651 2511
subst 1627 5 208 8652 6359
= 1308 2679
imp 8654 89
all 8655
imp 8656 89
+ 2684 313
= 17 8658
imp 8659 89
all 8660
imp 8661 89
imp 8662 89
imp 8657 8663
imp 8664 89
imp 8665 89
imp 8367 8666
imp 8667 89
imp 8668 89
imp 1143 8669
imp 8670 89
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
all 8675
imp 8676 89
imp 8549 8677
imp 8542 8678
imp 8583 1321
imp 8680 89
imp 8681 89
imp 1143 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 8210 8690
imp 8580 8691
all 8692
spec 1336 1823 2511
spec 8693 17 8694
spec 8679 1 8695
mp 8350 8696 2511
imp 6134 1259
imp 8698 89
imp 8527 8699
imp 8699 8527
imp 8701 89
imp 8700 8702
imp 8614 89
imp 6647 8704
imp 8705 89
imp 8612 8706
imp 8706 8612
imp 8708 89
imp 8707 8709
imp 8710 89
= 59 7383
imp 8712 89
all 8713
imp 8714 89
imp 8715 1567
all 8716
imp 1204 1567
all 8718
imp 8719 2027
imp 8720 89
imp 8717 8721
imp 8721 8717
imp 8723 89
imp 8722 8724
imp 8725 89
all 8726
spec 2036 142 2511
spec 8727 127 8728
spec 8711 17 8729
mp 8701 2511 2511
intro 8731
intro 8732
mp 8703 8730 8733
intro 8734
dne 8735
= 1696 142
imp 8737 89
all 8738
imp 8739 89
= 2445 394
imp 8741 89
all 8742
imp 8743 89
imp 8614 6647
imp 8744 8745
= 2477 17
imp 8747 89
all 8748
imp 8749 89
imp 1569 8719
imp 8750 8751
all 8752
spec 1575 142 2511
spec 8753 127 8754
spec 8746 17 8755
mp 8740 8756 2511
mp 1257 8757 2511
mp 6134 2511 8758
mp 1257 8759 2511
intro 8760
mp 8699 8736 8761
mp 8527 8697 8762
subst 8378 208 5 8653 8763
mp 8336 2511 8764
intro 8765
mp 1259 8645 8766
intro 8767
dne 8768
intro 8769
imp 8392 2431
imp 8771 89
imp 8772 89
imp 1143 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
imp 8778 89
all 8779
imp 8780 89
imp 8781 8542
spec 8782 1 2511
mp 1254 8783 2511
mp 8350 8770 8784
mp 8336 2511 8785
intro 8786
gen 8787
mp 8303 8308 8788
intro 8789
dne 8790
intro 8791
gen 8792
intro 8793
gen 8794
mp 8203 8301 8795
intro 8796
gen 8797
gen 8798
mp 2071 8185 8799
intro 8800
= 268 378
imp 8802 89
all 8803
imp 8804 89
= 1729 1823
imp 8806 89
all 8807
imp 8808 89
= 59 8602
imp 8810 89
all 8811
imp 8812 89
imp 8813 1567
all 8814
imp 398 1567
all 8816
imp 8815 8817
imp 8809 8818
= 1696 17
imp 8820 89
all 8821
imp 8822 89
imp 1569 8614
imp 8823 8824
all 8825
spec 1575 17 2511
spec 8826 69 8827
spec 8819 1 8828
= 69 69
spec 8803 5 2511
refl 69
law 8832
mp 8830 8831 8833
intro 8834
mp 8805 8829 8835
mp 2026 8836 2511
mp 1571 2511 8837
= 70 378
imp 8839 89
all 8840
imp 8841 89
= 268 1823
imp 8843 89
all 8844
imp 8845 89
imp 8815 1571
imp 8846 8847
imp 6961 89
imp 1569 8817
imp 8849 8850
all 8851
spec 1575 5 2511
spec 8852 69 8853
spec 8848 1 8854
= 5518 69
spec 8840 17 2511
= 1 378
= 268 1055
spec 66 17 2511
spec 8859 5 8860
subst 8858 69 5518 8861 8833
mp 8856 8857 8862
intro 8863
mp 8842 8855 8864
mp 2026 8865 2511
mp 1569 8838 8866
intro 8867
intro 8868
mp 2030 2511 8869
imp 2024 446
imp 446 2024
imp 8872 89
imp 8871 8873
imp 298 6221
all 8875
imp 298 6280
all 8877
imp 8813 527
imp 527 8813
imp 8880 89
imp 8879 8881
imp 8882 89
imp 8878 8883
imp 1147 977
imp 298 8885
all 8886
* 542 17
= 59 8888
imp 8889 89
all 8890
imp 8891 89
imp 8892 298
imp 298 8892
imp 8894 89
imp 8893 8895
imp 8896 89
imp 8887 8897
all 8898
spec 2016 127 2511
spec 8899 17 8900
spec 8884 1 8901
imp 446 6221
all 8903
= 70 127
imp 8905 89
all 8906
imp 8907 89
imp 1571 1569
imp 8908 8909
spec 1575 1 2511
spec 1574 5 8911
spec 8910 127 8912
mp 298 8913 2511
imp 398 1148
all 8915
imp 8614 8878
spec 2019 127 2511
spec 8917 5 8918
mp 8916 8919 2511
mp 8904 8914 8920
mp 8876 8902 8921
mp 8871 2511 2511
intro 8923
intro 8924
mp 8874 8922 8925
intro 8926
dne 8927
mp 2024 8928 2511
mp 446 6935 8929
mp 298 8930 2511
intro 8931
intro 8932
gen 8933
intro 8934
mp 1569 2511 2511
intro 8936
intro 8937
mp 2028 2511 8938
intro 8939
dne 8940
mp 1569 8935 8941
intro 8942
mp 1571 2511 2511
intro 8944
intro 8945
mp 2028 2511 8946
intro 8947
dne 8948
mp 1571 8943 8949
intro 8950
mp 2029 8951 2511
intro 8952
mp 2031 8870 8953
intro 8954
gen 8955
gen 8956
gen 8957
mp 2037 8801 8958
intro 8959
mp 298 6936 2511
intro 8961
intro 8962
gen 8963
intro 8964
gen 8965
gen 8966
mp 2020 8960 8967
intro 8968
imp 1964 298
imp 298 1964
imp 8971 89
imp 8970 8972
= 59 2283
imp 8974 89
all 8975
imp 8976 89
imp 8977 446
imp 446 8977
imp 8979 89
imp 8978 8980
imp 8981 89
imp 8876 8982
= 59 161
imp 8984 89
all 8985
imp 8986 89
imp 8987 527
imp 527 8987
imp 8989 89
imp 8988 8990
imp 8991 89
imp 1993 8992
all 8993
spec 2005 5 2511
spec 8994 17 8995
spec 8983 1 8996
mp 2008 8997 2511
mp 8970 2511 2511
intro 8999
intro 9000
mp 8973 8998 9001
intro 9002
dne 9003
subst 1376 69 5518 8861 2511
mp 1964 9004 9005
intro 9006
mp 2009 2511 9007
= 70 163
imp 9009 89
all 9010
imp 9011 89
imp 8908 9012
spec 279 1 2511
spec 278 5 9014
spec 9013 17 9015
mp 298 9016 2511
subst 1376 5518 69 8862 9017
intro 9018
mp 2010 9008 9019
intro 9020
intro 9021
gen 9022
gen 9023
gen 9024
mp 2017 8969 9025
intro 9026
spec 53 17 2511
= 59 163
imp 9029 89
all 9030
imp 9031 89
imp 446 1394
imp 298 9033
all 9034
imp 9035 89
imp 1979 9036
imp 9037 89
imp 9038 89
imp 97 9039
imp 9040 89
= 55 127
imp 9042 89
all 9043
imp 9044 89
imp 527 1394
imp 446 9046
all 9047
imp 9048 89
imp 9045 9049
imp 9050 89
imp 9051 89
imp 1979 9052
imp 9053 89
= 59 3331
imp 9055 89
all 9056
imp 9057 89
imp 2024 9058
imp 8987 9059
imp 9054 9060
= 55 142
imp 9062 89
all 9063
imp 9064 89
imp 398 1394
imp 527 9066
all 9067
imp 9068 89
imp 9065 9069
imp 9070 89
imp 9071 89
imp 9045 9072
imp 9073 89
= 59 4867
imp 9075 89
all 9076
imp 9077 89
imp 1959 9078
imp 1964 9079
imp 9074 9080
all 9081
imp 1347 527
imp 398 9083
all 9084
imp 9085 89
imp 1936 9086
imp 9087 89
imp 9088 89
imp 1940 9089
imp 9090 89
imp 1954 1964
imp 1959 9092
imp 9091 9093
all 9094
all 9095
spec 1971 1 2511
spec 1970 5 9097
spec 9096 51 9098
spec 9082 17 9099
spec 9061 1 9100
spec 1990 1 2511
spec 1989 5 9102
mp 1993 9103 2511
mp 9041 9101 9104
= 4918 70
spec 9030 17 2511
= 1 163
spec 8859 1 8860
refl 70
law 9110
subst 9108 70 4918 9109 9111
mp 9106 9107 9112
intro 9113
mp 9032 9105 9114
mp 1997 9115 2511
subst 1376 4867 17 9028 9116
intro 9117
mp 1998 2511 9118
= 70 1727
imp 9120 89
all 9121
imp 9122 89
imp 6917 9123
spec 278 17 9014
spec 9124 5 9125
mp 446 9126 2511
intro 9127
mp 1999 9119 9128
intro 9129
intro 9130
gen 9131
gen 9132
gen 9133
mp 2006 9027 9134
intro 9135
spec 97 5 2511
mp 1979 2511 9137
spec 97 1 2511
mp 97 2511 9139
spec 1974 1 2511
spec 1973 51 9141
mp 977 9142 8961
intro 9143
intro 9144
gen 9145
mp 1982 9140 9146
intro 9147
mp 1985 9138 9148
intro 9149
intro 9150
gen 9151
gen 9152
mp 1991 9136 9153
intro 9154
spec 92 5 2511
subst 1561 5 1 2511 9156
intro 9157
gen 9158
gen 9159
mp 1975 9155 9160
intro 9161
imp 1626 89
= 59 5177
imp 9164 89
all 9165
imp 9166 89
= 59 894
imp 9168 89
all 9169
imp 9170 89
* 142 549
= 59 9172
imp 9173 89
all 9174
imp 9175 89
= 59 5486
imp 9177 89
all 9178
imp 9179 89
imp 9180 298
imp 9176 9181
all 9182
imp 9183 89
imp 9171 9184
imp 9185 89
imp 9186 89
imp 9167 9187
imp 9188 89
imp 9189 89
all 9190
= 59 5169
imp 9192 89
all 9193
imp 9194 89
imp 9195 1646
all 9196
imp 9197 89
imp 298 9198
imp 9199 89
imp 9200 89
imp 9176 9201
imp 9202 89
imp 9203 89
all 9204
imp 9205 89
spec 1916 7952 2511
spec 9206 5424 9207
= 70 2283
imp 9209 89
all 9210
imp 9211 89
= 268 894
imp 9213 89
all 9214
imp 9215 89
= 268 5177
imp 9217 89
all 9218
imp 9219 89
mp 9186 2511 2511
intro 9221
intro 9222
mp 9188 2511 9223
intro 9224
dne 9225
mp 9183 2511 2511
intro 9227
intro 9228
mp 9185 9226 9229
intro 9230
dne 9231
spec 9182 17 9232
= 1950 1950
spec 9218 394 2511
refl 1950
law 9236
mp 9234 9235 9237
intro 9238
mp 9220 9233 9239
= 1955 1955
spec 9214 142 2511
refl 1955
law 9243
mp 9241 9242 9244
intro 9245
mp 9216 9240 9246
* 142 394
= 268 9248
imp 9249 89
all 9250
imp 9251 89
= 70 9248
imp 9253 89
all 9254
imp 9255 89
= 1729 5
imp 9257 89
all 9258
imp 9259 89
imp 1561 9260
imp 1754 9261
imp 1376 7087
imp 8823 9263
all 9264
spec 1565 17 2511
spec 9265 5 9266
spec 9262 2283 9267
= 268 5486
imp 9269 89
all 9270
imp 9271 89
= 268 9172
imp 9273 89
all 9274
imp 9275 89
= 59 2275
imp 9277 89
all 9278
imp 9279 89
imp 9280 446
imp 9195 9281
= 70 5486
imp 9283 89
all 9284
imp 9285 89
all 9282
imp 9287 89
imp 9286 9288
= 70 9172
imp 9290 89
all 9291
imp 9292 89
imp 9289 89
imp 9294 89
imp 9293 9295
mp 9294 2511 2511
intro 9297
intro 9298
mp 9296 2511 9299
intro 9300
dne 9301
mp 9287 2511 2511
intro 9303
intro 9304
mp 9289 9302 9305
intro 9306
dne 9307
spec 9282 17 9308
mp 9276 9309 2511
mp 9272 9310 2511
mp 272 9268 9311
* 394 542
= 59 9313
imp 9314 89
all 9315
imp 9316 89
* 6972 1
= 9318 1694
imp 9319 89
all 9320
imp 9321 89
imp 1376 9322
* 8888 1
= 9324 2443
imp 9325 89
all 9326
imp 9327 89
imp 1376 9328
all 9329
spec 1925 127 2511
spec 9330 1 9331
spec 9323 142 9332
imp 1147 1347
imp 1204 9334
= 1696 542
imp 9336 89
all 9337
imp 9338 89
all 9335
imp 9340 89
imp 9339 9341
= 1696 549
imp 9343 89
all 9344
imp 9345 89
imp 9342 89
imp 9347 89
imp 9346 9348
mp 9347 2511 2511
intro 9350
intro 9351
mp 9349 2511 9352
intro 9353
dne 9354
mp 9340 2511 2511
intro 9356
intro 9357
mp 9342 9355 9358
intro 9359
dne 9360
spec 9335 1 9361
= 7967 9172
imp 9363 89
all 9364
imp 9365 89
imp 1876 89
imp 3405 89
imp 9322 1376
imp 9368 9369
imp 3540 89
imp 9328 1376
imp 9371 9372
all 9373
spec 1931 127 2511
spec 9374 1 9375
spec 9370 542 9376
mp 9367 9377 2511
= 1 1727
subst 9379 268 5 2511 7578
mp 9293 2511 2511
intro 9381
intro 9382
mp 9296 2511 9383
intro 9384
dne 9385
subst 9195 5 268 9380 9386
mp 9366 9378 9387
mp 1147 9362 9388
= 7967 5486
imp 9390 89
all 9391
imp 9392 89
spec 9370 394 9376
mp 9367 9394 2511
mp 9286 2511 2511
intro 9396
intro 9397
mp 9289 9302 9398
intro 9399
dne 9400
subst 9280 5 268 9380 9401
mp 9393 9395 9402
mp 1347 9389 9403
mp 398 9333 9404
subst 9317 268 5 2511 9405
mp 9256 9312 9406
mp 9252 2511 9407
intro 9408
gen 9409
mp 1560 9247 9410
intro 9411
dne 9412
mp 9212 2511 9413
intro 9414
gen 9415
mp 9191 9208 9416
intro 9417
dne 9418
mp 1964 2511 9419
intro 9420
= 1 1960
= 1055 0
subst 1627 5 0 2511 6359
spec 49 17 2511
subst 9423 0 5 9424 9425
refl 5518
law 9427
subst 9422 5518 0 9426 9428
spec 102 1 2511
subst 1376 0 5518 9429 9430
mp 1964 2511 9431
intro 9432
mp 9163 9421 9433
intro 9434
dne 9435
intro 9436
intro 9437
intro 9438
gen 9439
gen 9440
gen 9441
gen 9442
gen 9443
mp 1972 9162 9444
intro 9445
spec 270 1 2511
= 142 208
imp 9448 89
all 9449
spec 213 127 2511
mp 9367 9451 2511
= 163 17
* 163 208
= 9454 235
* 161 208
* 127 208
= 9456 9457
= 161 127
imp 9458 9459
* 2110 208
= 9461 236
= 2110 5
imp 9462 9463
all 9464
spec 244 163 2511
spec 9465 17 9466
spec 9460 1 9467
* 161 1
= 9469 268
* 161 394
= 9471 1
* 1823 5
* 8602 17
= 9474 1
spec 8630 17 8631
subst 9475 161 1955 9476 2511
* 5 2283
= 1 9474
* 2283 5
* 9248 17
= 9481 1
* 127 7952
* 142 1950
= 9484 1
* 5424 142
* 1955 1
* 17 1729
= 9487 9488
* 163 1
* 127 59
= 9490 9491
all 9492
spec 86 5 2511
spec 9493 127 9494
spec 9489 142 9495
* 163 142
= 9471 7809
spec 7960 5 7961
refl 9497
law 9500
subst 9498 163 5424 9499 9501
= 1 9471
* 142 70
= 9469 9504
spec 7973 5 7974
spec 9505 142 9506
subst 9503 9497 9483 9507 9501
subst 9485 9497 9486 9502 9508
subst 9485 9486 9478 9496 9509
* 127 1727
* 142 6972
= 9512 1729
spec 8630 5 8631
refl 9511
law 9515
subst 9513 1727 7952 9514 9516
* 9248 1
* 142 1696
= 9518 9519
spec 7973 142 7974
spec 9520 5 9521
subst 9482 9511 9483 9517 9522
subst 9482 9483 9478 9510 9523
= 9474 4918
refl 9473
law 9526
subst 9525 1823 2283 8632 9527
subst 9475 9480 9478 9524 9528
subst 9479 9473 9478 9529 9527
subst 9472 9486 9478 9496 9502
subst 9472 9478 9473 9530 9531
subst 9472 9473 1955 9477 9532
subst 9470 142 208 2511 9533
mp 9455 9468 9534
mp 9453 2511 9535
intro 9536
gen 9537
mp 9450 9452 9538
intro 9539
dne 9540
mp 1373 9447 9541
intro 9542
mp 272 2511 9543
intro 9544
gen 9545
mp 1921 2511 9546
intro 9547
dne 9548
intro 9549
intro 9550
gen 9551
gen 9552
gen 9553
mp 1932 9446 9554
intro 9555
* 1823 1
= 9557 161
imp 9558 89
all 9559
imp 9560 89
spec 9559 1 2511
= 9473 1
* 127 70
* 142 163
= 9565 1729
refl 9564
law 9567
subst 9566 70 5 2511 9568
* 1 1960
= 1 9565
= 9565 1
* 127 4918
* 142 5424
= 9574 1
* 1 378
* 5 1823
= 9577 59
spec 7960 17 7961
refl 9576
law 9580
subst 9578 378 1960 9579 9581
* 1055 17
spec 7955 17 7957
* 268 17
* 1727 127
= 9586 1055
refl 9585
law 9588
subst 9587 268 1055 7962 9589
= 1 9586
spec 7969 17 7975
subst 9591 9585 9573 9592 9589
subst 9575 9585 9583 9590 9593
subst 9575 9583 9576 9584 9594
subst 9575 9576 9570 9582 9595
subst 9566 70 4918 9109 9568
subst 9572 9573 9570 9596 9597
subst 9571 9564 9570 9598 9568
* 1960 1
= 9480 1
* 17 1055
= 9483 1
* 4918 127
* 5424 1
* 5 268
= 9605 9606
spec 85 17 7956
spec 9607 127 9608
* 70 127
= 9497 3396
refl 9610
law 9612
subst 9611 70 4918 9109 9613
= 1 9497
all 7969
spec 86 17 2511
spec 9616 1 9617
spec 9492 127 9618
subst 9615 9610 9602 9619 9613
subst 9603 9610 9604 9614 9620
subst 9603 9604 9570 9609 9621
* 17 268
= 9511 268
refl 9623
law 9625
subst 9624 268 1055 7962 9626
* 2283 1
* 127 1729
= 9628 9629
spec 9616 127 9617
spec 9630 1 9631
subst 9601 9623 9602 9627 9632
subst 9601 9602 9570 9622 9633
= 9473 64
refl 1918
law 9636
subst 9635 378 1960 9579 9637
subst 9563 9600 9570 9634 9638
subst 9563 9570 9564 9599 9639
subst 9563 9564 163 9569 9640
mp 1919 9562 9641
intro 9642
mp 9561 2511 9643
intro 9644
gen 9645
mp 1375 2511 9646
intro 9647
dne 9648
intro 9649
gen 9650
gen 9651
gen 9652
mp 1926 9556 9653
intro 9654
= 25 17
imp 9656 89
all 9657
imp 9658 89
= 128 127
imp 9660 89
all 9661
imp 9662 89
imp 398 1646
all 9664
imp 9665 89
imp 298 9666
imp 9667 89
imp 9668 89
imp 527 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
imp 9663 9674
= 25 142
imp 9676 89
all 9677
imp 9678 89
imp 9679 1911
all 9680
spec 1914 5 2511
spec 9681 5 9682
spec 9675 1 9683
spec 107 5 2511
mp 9659 9684 9685
gen 9686
gen 9687
mp 1917 9655 9688
intro 9689
= 25 313
imp 9691 89
all 9692
imp 9693 89
imp 9694 1911
all 9695
all 9696
imp 1914 9697
all 9698
= 25 0
imp 9700 89
all 9701
imp 9702 89
imp 9703 1911
all 9704
all 9705
ind 1914
imp 446 1582
all 9708
imp 9709 89
imp 92 9710
imp 9711 89
imp 9712 89
imp 298 9713
imp 9714 89
spec 1909 1 2511
imp 7723 89
all 9717
imp 9718 89
imp 446 446
imp 298 9720
all 9721
imp 9722 89
imp 9719 9723
imp 9724 89
imp 9725 89
imp 1376 9726
imp 9727 89
spec 1580 5 2511
mp 9703 9729 2511
subst 1627 5 0 9730 6359
spec 1590 1 2511
subst 9728 0 5 9731 9732
mp 9715 9716 9733
intro 9734
intro 9735
gen 9736
gen 9737
mp 9706 9707 9738
imp 1606 1547
= 1609 17
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
imp 453 9745
imp 9746 89
imp 523 9747
imp 9748 89
imp 9740 9749
imp 9750 89
imp 9751 89
all 9752
spec 1644 1 2511
spec 1643 5 9754
imp 1902 89
all 9756
imp 9757 89
imp 1780 89
all 9759
= 25 394
imp 9761 89
all 9762
imp 9763 89
imp 9764 1911
imp 2533 1911
all 9766
spec 9767 1 2511
spec 9765 17 9768
= 7 591
imp 9770 89
all 9771
imp 9772 89
spec 282 1 2511
spec 281 127 9774
= 128 591
imp 9776 89
all 9777
imp 9778 89
imp 665 201
imp 1882 9780
= 695 17
imp 9782 89
all 9783
imp 9784 89
= 695 5
imp 9786 89
all 9787
imp 9788 89
imp 123 9789
imp 9785 9790
all 9791
spec 140 208 2511
spec 9792 17 9793
spec 9781 313 9794
mp 9748 2511 2511
intro 9796
intro 9797
mp 9750 2511 9798
intro 9799
dne 9800
= 0 17
imp 9802 89
= 2 127
imp 9804 89
all 9805
imp 9806 89
imp 5915 89
imp 9808 259
imp 112 9809
spec 225 0 2511
spec 9810 17 9811
spec 112 17 2511
mp 9807 9812 9813
refl 0
law 9815
subst 206 0 17 2511 9816
mp 1606 2511 9817
intro 9818
mp 9803 9814 9819
mp 523 9801 9820
mp 453 2511 2511
intro 9822
intro 9823
mp 9746 9821 9824
intro 9825
dne 9826
mp 453 9795 9827
mp 9779 9828 2511
mp 9773 9775 9829
mp 393 9769 9830
imp 1347 1764
all 9832
imp 9833 89
imp 527 9834
imp 9835 89
imp 9836 89
imp 398 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
spec 9840 1 2511
= 17 127
imp 3405 9844
+ 1696 127
= 9846 142
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 1822 9851
imp 9852 89
imp 3410 9853
imp 9854 89
imp 9845 9855
imp 9856 89
imp 1347 298
imp 527 9858
all 9859
imp 9860 89
imp 398 9861
imp 9862 89
imp 9863 89
imp 446 9864
imp 9865 89
imp 9866 9839
imp 9857 9867
= 5 142
imp 3540 9869
+ 2445 17
= 9871 394
imp 9872 89
all 9873
imp 9874 89
imp 9875 89
imp 713 9876
imp 9877 89
imp 3545 9878
imp 9879 89
imp 9870 9880
imp 9881 89
imp 1147 298
imp 446 9883
all 9884
imp 9885 89
imp 1347 9886
imp 9887 89
imp 9888 89
imp 298 9889
imp 9890 89
imp 1147 9858
all 9892
imp 9893 89
imp 398 9894
imp 9895 89
imp 9896 89
imp 1347 9897
imp 9898 89
imp 9891 9899
imp 9882 9900
all 9901
imp 3662 1877
+ 2477 17
= 9904 127
imp 9905 89
all 9906
imp 9907 89
imp 9908 89
imp 1008 9909
imp 9910 89
imp 3667 9911
imp 9912 89
imp 9903 9913
imp 9914 89
imp 1204 298
imp 446 9916
all 9917
imp 9918 89
imp 1147 9919
imp 9920 89
imp 9921 89
imp 298 9922
imp 9923 89
imp 1204 1655
all 9925
imp 9926 89
imp 446 9927
imp 9928 89
imp 9929 89
imp 1147 9930
imp 9931 89
imp 9924 9932
imp 9915 9933
all 9934
all 9935
spec 1907 127 2511
spec 9936 17 9937
spec 9902 5 9938
spec 9868 1 9939
mp 1894 9940 2511
mp 1780 9941 2511
mp 1902 9843 9942
intro 9943
mp 9842 2511 9944
intro 9945
gen 9946
mp 9760 9831 9947
intro 9948
dne 9949
mp 9758 2511 9950
intro 9951
gen 9952
mp 9753 9755 9953
intro 9954
dne 9955
mp 1911 2511 9956
intro 9957
subst 9728 0 5 9424 9732
mp 9715 9716 9959
intro 9960
mp 1911 2511 9961
intro 9962
mp 9163 9958 9963
intro 9964
dne 9965
intro 9966
gen 9967
gen 9968
intro 9969
gen 9970
mp 9699 9739 9971
mp 1915 9690 9972
intro 9973
imp 398 9858
all 9975
imp 9976 89
imp 398 9977
imp 9978 89
imp 9979 89
imp 527 9980
imp 9981 89
imp 9982 9839
imp 1347 1646
all 9984
imp 9985 89
imp 298 9986
imp 9987 89
imp 9988 89
imp 398 9989
imp 9990 89
imp 446 9858
all 9992
imp 9993 89
imp 398 9994
imp 9995 89
imp 9996 89
imp 298 9997
imp 9998 89
imp 9991 9999
all 10000
spec 1666 17 2511
spec 10001 127 10002
spec 9983 1 10003
+ 142 1696
= 1705 10005
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
all 10010
imp 10011 89
+ 142 2443
+ 394 2445
= 10013 10014
imp 10015 89
all 10016
imp 10017 89
imp 10018 89
all 10019
imp 10020 89
imp 9866 9982
imp 10021 10022
+ 394 2475
+ 127 2477
= 10024 10025
imp 10026 89
all 10027
imp 10028 89
imp 10029 89
all 10030
imp 10031 89
imp 398 9883
all 10033
imp 10034 89
imp 1347 10035
imp 10036 89
imp 10037 89
imp 527 10038
imp 10039 89
imp 10040 9891
imp 10032 10041
all 10042
+ 142 3425
+ 127 3427
= 10044 10045
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
all 10050
imp 10051 89
imp 527 9916
all 10053
imp 10054 89
imp 1147 10055
imp 10056 89
imp 10057 89
imp 446 10058
imp 10059 89
imp 10060 9924
imp 10052 10061
all 10062
all 10063
spec 1785 127 2511
spec 10064 5 10065
spec 10043 17 10066
spec 10023 1 10067
imp 3405 1607
+ 1696 5
= 10070 142
imp 10071 89
all 10072
imp 10073 89
imp 10074 89
imp 1832 10075
imp 10076 89
imp 3410 10077
imp 10078 89
imp 10069 10079
imp 10080 89
= 2444 10014
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
all 10086
imp 10087 89
imp 10081 10088
imp 1626 3312
= 1629 394
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
imp 409 10095
imp 10096 89
imp 255 10097
imp 10098 89
imp 10090 10099
imp 10100 89
+ 542 268
= 1682 10102
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 10101 10109
all 10110
spec 1874 17 2511
spec 10111 127 10112
spec 10089 5 10113
mp 1894 10114 2511
mp 10012 10068 10115
mp 1780 10116 2511
mp 1772 10004 10117
intro 10118
intro 10119
gen 10120
gen 10121
gen 10122
gen 10123
mp 1908 9974 10124
intro 10125
imp 1606 206
+ 163 1
= 10128 142
imp 10129 89
imp 1791 10130
imp 10131 89
imp 10132 89
all 10133
imp 10134 89
imp 523 10135
imp 10136 89
imp 10127 10137
imp 10138 89
imp 10139 89
all 10140
= 1592 394
imp 10142 89
imp 453 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
imp 255 10148
imp 10149 89
imp 1809 10150
imp 10151 89
imp 10152 89
all 10153
imp 10154 89
spec 1817 17 2511
spec 10155 5 10156
+ 394 1729
= 1728 10158
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
spec 10163 1 2511
+ 5 70
* 17 0
+ 127 10168
= 10167 10169
spec 1866 0 2511
= 1682 1
+ 163 17
= 10173 1
* 127 0
+ 142 10175
= 1 10176
= 10176 1
add0 127
law 10179
= 10176 143
mul0 17
law 10182
refl 10169
law 10184
subst 10181 10168 0 10183 10185
subst 10178 6020 127 10180 10186
subst 10177 10169 127 10187 10185
= 5 127
imp 1606 10189
+ 268 17
= 10191 142
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
imp 837 10196
imp 10197 89
imp 523 10198
imp 10199 89
imp 10190 10200
imp 10201 89
imp 1876 1626
= 162 394
imp 10204 89
imp 1832 10205
imp 10206 89
imp 10207 89
all 10208
imp 10209 89
imp 389 10210
imp 10211 89
imp 10203 10212
imp 10213 89
imp 1876 3312
+ 1729 5
= 10216 394
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
imp 1791 10221
imp 10222 89
imp 389 10223
imp 10224 89
imp 10215 10225
imp 10226 89
imp 10227 10129
imp 10214 10228
imp 3405 1626
= 7 542
imp 10231 89
all 10232
imp 10233 89
+ 6972 1
= 10235 542
imp 10236 89
imp 10234 10237
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 3410 10242
imp 10243 89
imp 10230 10244
imp 10245 89
= 1 394
imp 3405 10247
= 10070 542
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
imp 1832 10253
imp 10254 89
imp 3410 10255
imp 10256 89
imp 10248 10257
imp 10258 89
imp 10259 1834
imp 10246 10260
all 10261
= 1792 549
imp 10263 89
imp 1791 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
imp 523 10269
imp 10270 89
imp 1787 10271
imp 10272 89
= 1 542
imp 1606 10274
= 1609 549
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
imp 453 10280
imp 10281 89
imp 523 10282
imp 10283 89
imp 10275 10284
imp 10285 89
= 1592 542
imp 10286 10287
imp 10273 10288
all 10289
all 10290
spec 1862 127 2511
spec 10291 17 10292
spec 10262 1 10293
spec 10229 5 10294
mp 10139 10295 2511
mp 10202 10296 2511
subst 10174 127 10169 10188 10297
+ 4918 5
= 1 10173
= 10173 42
refl 1629
law 10302
subst 10301 70 4918 9109 10303
subst 10300 1629 10299 10304 10303
+ 5 4918
spec 3011 4918 3012
= 1682 25
refl 10167
law 10309
subst 10308 70 4918 9109 10310
subst 10172 10306 10299 10307 10311
subst 10172 10299 1629 10305 10312
subst 10172 1629 10169 10298 10313
mp 10170 10171 10314
intro 10315
mp 1868 10166 10316
intro 10317
mp 10165 2511 10318
intro 10319
gen 10320
mp 10141 10157 10321
intro 10322
dne 10323
intro 10324
gen 10325
gen 10326
gen 10327
mp 1875 10126 10328
intro 10329
+ 1823 1
= 10331 394
imp 10332 89
imp 1832 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
imp 389 10338
imp 10339 89
imp 3926 10340
imp 10341 89
imp 10227 1796
imp 10342 10343
imp 389 10344
imp 10259 1837
imp 10246 10346
imp 3410 10347
all 10348
imp 10287 89
imp 453 10350
imp 10351 89
imp 10286 10352
imp 10273 10353
imp 523 10354
all 10355
all 10356
spec 1856 127 2511
spec 10357 17 10358
spec 10349 5 10359
spec 10345 1 10360
mp 523 10361 9820
mp 1803 10362 2511
mp 1620 10363 2511
mp 1593 2511 2511
intro 10365
intro 10366
mp 1595 10364 10367
intro 10368
dne 10369
mp 1593 2511 10370
intro 10371
= 475 1
mp 1608 2511 2511
intro 10374
intro 10375
mp 1619 2511 10376
intro 10377
dne 10378
mp 1606 10379 2511
spec 3 1 2511
= 475 13
= 378 1
= 378 4918
subst 10384 17 0 2511 8833
subst 10383 5362 0 5365 10385
refl 1592
law 10387
subst 10382 69 0 10386 10388
subst 10373 2 1 10381 10389
subst 10373 1 127 10380 10390
mp 1593 2511 10391
intro 10392
mp 1927 10372 10393
intro 10394
dne 10395
intro 10396
intro 10397
gen 10398
gen 10399
gen 10400
gen 10401
mp 1863 10330 10402
intro 10403
mp 1800 2511 2511
intro 10405
intro 10406
mp 1802 2511 10407
intro 10408
dne 10409
mp 523 10410 2511
= 475 142
imp 10412 89
imp 1882 10413
imp 10414 89
= 1883 394
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
imp 1882 10420
imp 10421 89
imp 1822 10417
imp 10423 89
+ 8602 1
= 10425 542
imp 10426 89
imp 10234 10427
imp 10428 89
imp 1877 89
imp 2573 10430
+ 1823 5
= 10432 394
imp 10433 89
imp 541 10434
imp 10435 89
= 695 542
imp 10437 89
all 10438
imp 10439 89
+ 8602 17
= 10441 542
imp 10442 89
imp 10440 10443
imp 10444 89
+ 1694 1
= 10446 542
imp 10447 89
imp 10234 10448
imp 10449 89
= 142 5
imp 10451 1840
imp 10452 89
imp 10450 10453
imp 10445 10454
= 592 549
imp 10456 89
all 10457
imp 10458 89
+ 8521 127
= 10460 549
imp 10461 89
imp 10459 10462
imp 10463 89
= 7 549
imp 10465 89
all 10466
imp 10467 89
+ 2443 1
= 10469 549
imp 10470 89
imp 10468 10471
imp 10472 89
= 394 5
imp 2573 89
imp 10474 10475
imp 10476 89
imp 10473 10477
imp 10464 10478
all 10479
= 695 720
imp 10481 89
all 10482
imp 10483 89
+ 8543 17
= 10485 720
imp 10486 89
imp 10484 10487
imp 10488 89
= 7 720
imp 10490 89
all 10491
imp 10492 89
+ 2475 1
= 10494 720
imp 10495 89
imp 10493 10496
imp 10497 89
= 542 5
imp 10499 1840
imp 10500 89
imp 10498 10501
imp 10489 10502
all 10503
all 10504
= 695 820
imp 10506 89
all 10507
imp 10508 89
+ 7383 17
= 10510 820
imp 10511 89
imp 10509 10512
imp 10513 89
= 7 820
imp 10515 89
all 10516
imp 10517 89
+ 3425 1
= 10519 820
imp 10520 89
imp 10518 10521
imp 10522 89
imp 10523 1842
imp 10514 10524
all 10525
all 10526
all 10527
= 1824 2755
imp 10529 89
imp 1822 10530
imp 10531 89
= 1833 2755
imp 10533 89
imp 1832 10534
imp 10535 89
imp 10536 1842
imp 10532 10537
all 10538
all 10539
all 10540
all 10541
spec 1849 394 2511
spec 10542 142 10543
spec 10528 127 10544
spec 10505 5 10545
spec 10480 1 10546
spec 10455 17 10547
mp 10436 10548 2511
mp 10424 10549 2511
mp 1877 2511 2511
intro 10551
intro 10552
mp 10431 10550 10553
intro 10554
dne 10555
subst 10429 5 17 10556 2511
intro 10557
mp 1822 2511 2511
mp 10416 10559 2511
intro 10560
mp 10424 10558 10561
mp 1828 2511 10562
intro 10563
gen 10564
mp 10418 2511 10565
intro 10566
dne 10567
intro 10568
mp 10419 2511 2511
intro 10570
intro 10571
mp 10421 2511 10572
intro 10573
dne 10574
mp 10419 10569 10575
intro 10576
mp 1882 2511 2511
intro 10578
intro 10579
mp 10421 2511 10580
intro 10581
dne 10582
mp 1882 10577 10583
intro 10584
imp 1876 9869
imp 389 10422
imp 10587 89
imp 10586 10588
mp 10587 2511 2511
intro 10590
intro 10591
mp 10589 2511 10592
intro 10593
dne 10594
mp 389 10595 2511
mp 10422 10585 10596
intro 10597
mp 1793 2511 2511
intro 10599
intro 10600
mp 1795 2511 10601
intro 10602
dne 10603
mp 1793 10598 10604
intro 10605
mp 1791 2511 2511
intro 10607
intro 10608
mp 1795 2511 10609
intro 10610
dne 10611
mp 1791 10606 10612
intro 10613
mp 1796 10614 2511
mp 10415 2511 10615
intro 10616
gen 10617
mp 1798 10411 10618
intro 10619
dne 10620
intro 10621
intro 10622
intro 10623
gen 10624
gen 10625
gen 10626
gen 10627
mp 1857 10404 10628
intro 10629
= 394 208
imp 10631 89
all 10632
spec 367 142 2511
= 246 313
imp 10635 89
all 10636
imp 10637 89
= 246 591
imp 10639 89
all 10640
imp 10641 89
= 592 5
imp 10643 89
all 10644
imp 10645 89
imp 10646 259
imp 10642 10647
imp 123 259
imp 255 10649
all 10650
spec 140 51 2511
spec 10651 183 10652
spec 10648 142 10653
spec 5158 17 5159
mp 9807 10655 9813
mp 10638 10654 10656
intro 10559
intro 10658
mp 1827 2511 10659
intro 10660
dne 10661
mp 1822 10657 10662
mp 3410 10634 10663
= 142 17
imp 1838 89
imp 10665 10666
imp 10667 89
= 592 6
imp 10669 89
all 10670
imp 10671 89
* 208 142
+ 10673 127
= 10674 542
imp 10675 89
imp 10672 10676
imp 10677 89
+ 5423 5
= 10679 542
imp 10680 89
imp 188 10681
imp 10682 89
= 128 394
imp 10684 89
all 10685
imp 10686 89
= 2519 127
imp 10688 89
all 10689
imp 10690 89
= 8 542
imp 10692 89
all 10693
imp 10694 89
imp 10695 3747
imp 3601 10696
spec 229 142 2511
spec 10697 17 10698
= 695 183
imp 10700 89
all 10701
imp 10702 89
+ 5428 17
= 10704 549
+ 58 142
= 10706 549
imp 10707 393
imp 10705 10708
imp 10703 10709
= 592 313
imp 10711 89
all 10712
imp 10713 89
* 183 5
+ 10715 127
= 10716 720
* 183 1
+ 10718 394
= 10719 720
imp 10720 219
imp 10717 10721
imp 10714 10722
all 10723
= 2391 591
imp 10725 89
all 10726
imp 10727 89
+ 2967 142
= 10729 820
= 617 820
imp 10731 219
imp 10730 10732
imp 10728 10733
all 10734
all 10735
= 599 2755
= 602 2755
imp 10738 219
imp 10737 10739
imp 597 10740
all 10741
all 10742
all 10743
= 599 2876
= 602 2876
imp 10746 219
imp 10745 10747
imp 597 10748
all 10749
all 10750
all 10751
all 10752
spec 611 542 2511
spec 10753 1 10754
spec 10744 5 10755
spec 10736 127 10756
spec 10724 17 10757
spec 10710 142 10758
mp 188 10759 2511
mp 10680 10760 2511
mp 10675 10761 2511
mp 10691 10699 10762
= 2391 183
imp 10764 89
all 10765
imp 10766 89
* 6 394
+ 10768 142
= 10769 549
+ 58 17
= 10771 549
imp 10772 10695
imp 10770 10773
imp 10767 10774
= 2631 313
imp 10776 89
all 10777
imp 10778 89
+ 10715 394
= 10780 720
+ 10718 127
= 10782 720
imp 10783 219
imp 10781 10784
imp 10779 10785
all 10786
= 2806 591
imp 10788 89
all 10789
imp 10790 89
+ 2967 542
= 10792 820
imp 10793 10732
imp 10791 10794
all 10795
all 10796
spec 10744 127 10755
spec 10797 5 10798
spec 10787 142 10799
spec 10775 17 10800
mp 10672 10801 2511
mp 10675 10802 2511
mp 10680 10803 2511
mp 10687 10763 10804
mp 10665 2511 10805
+ 10673 5
= 10674 10807
= 6717 42
imp 10809 10665
= 6404 13
imp 10811 10474
all 10812
spec 46 127 2511
spec 10813 5 10814
spec 10810 10673 10815
= 10769 1
= 549 1
= 10704 10771
refl 142
law 10820
subst 10247 142 17 10805 10821
refl 10679
law 10823
subst 10819 17 142 10822 10824
= 1 10704
subst 10826 10679 542 2511 10824
subst 10818 10679 10807 10825 10827
subst 10817 542 10807 10828 2511
mp 10808 10816 10829
mp 1838 10806 10830
intro 10831
intro 10832
mp 10680 2511 2511
intro 10834
intro 10835
mp 10682 2511 10836
intro 10837
dne 10838
mp 10680 10833 10839
intro 10840
mp 188 2511 2511
intro 10842
intro 10843
mp 10682 2511 10844
intro 10845
dne 10846
mp 188 10841 10847
intro 10848
+ 1055 17
= 10850 549
imp 10851 89
imp 9789 10852
imp 10853 89
subst 10854 394 208 2511 2511
mp 10683 10849 10855
intro 10856
mp 10675 2511 2511
intro 10858
intro 10859
mp 10677 2511 10860
intro 10861
dne 10862
mp 10675 10857 10863
intro 10864
mp 10672 2511 2511
intro 10866
intro 10867
mp 10677 2511 10868
intro 10869
dne 10870
mp 10672 10865 10871
intro 10872
= 2391 5
imp 10874 89
all 10875
imp 10876 89
+ 7809 142
= 10878 549
imp 10879 89
imp 10877 10880
imp 10881 89
subst 10882 394 208 2511 2511
mp 10678 10873 10883
mp 10668 2511 10884
intro 10885
gen 10886
mp 10633 10664 10887
intro 10888
dne 10889
intro 10890
intro 10891
gen 10892
gen 10893
gen 10894
gen 10895
gen 10896
gen 10897
mp 1850 10630 10898
intro 10899
= 1592 142
imp 10901 89
imp 453 10902
imp 10903 89
imp 10904 89
all 10905
imp 10906 89
imp 10907 89
all 10908
imp 10909 89
imp 259 10910
spec 1604 5 2511
spec 10911 1 10912
spec 9810 1 9811
spec 112 1 2511
mp 112 10914 10915
subst 206 0 1 2511 9816
mp 206 2511 10917
intro 10918
mp 9808 10916 10919
mp 259 10913 10920
imp 10141 89
imp 1876 206
imp 1837 89
all 10924
imp 10925 89
imp 389 10926
imp 10927 89
imp 10923 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
spec 10931 5 2511
imp 1796 10342
imp 1837 10246
all 10936
imp 10352 10273
all 10938
all 10939
spec 1807 127 2511
spec 10940 17 10941
spec 10937 5 10942
spec 10935 1 10943
mp 1596 10944 2511
mp 1803 10934 10945
intro 10946
mp 10933 2511 10947
intro 10948
gen 10949
mp 1598 2511 10950
intro 10951
dne 10952
mp 10922 2511 10953
intro 10954
gen 10955
mp 1601 10921 10956
intro 10957
dne 10958
mp 1816 2511 10959
intro 10960
= 0 0
imp 206 10962
* 5 0
+ 10964 1
= 10965 17
imp 10966 89
imp 409 10967
imp 10968 89
imp 10969 89
all 10970
imp 10971 89
imp 259 10972
imp 10973 89
imp 10963 10974
imp 10975 89
spec 1814 0 2511
intro 9816
mp 10963 2511 10978
imp 259 9808
spec 204 0 2511
spec 10980 1 10981
mp 259 10982 2511
subst 1547 1 0 2511 4252
mp 5915 10983 10984
intro 10985
dne 10986
intro 10987
mp 10973 10979 10988
intro 10989
mp 10976 10977 10990
intro 10991
mp 1816 2511 10992
intro 10993
mp 207 10961 10994
intro 10995
dne 10996
gen 10997
gen 10998
mp 1818 10900 10999
intro 11000
spec 10980 17 10981
= 246 183
imp 11003 89
all 11004
imp 11005 89
imp 201 259
imp 11006 11007
spec 10651 208 10652
spec 11008 17 11009
spec 5158 1 5159
mp 112 11011 10915
mp 250 11010 11012
mp 1595 2511 9824
intro 11014
dne 11015
mp 453 11013 11016
mp 523 11002 11017
subst 1607 17 0 2511 3320
mp 9802 11018 11019
intro 11020
dne 11021
intro 11022
mp 1787 2511 11023
spec 1797 1 2511
mp 1596 11025 2511
intro 11026
intro 11027
mp 1800 11024 11028
intro 11029
intro 11030
gen 11031
gen 11032
gen 11033
gen 11034
mp 1808 11001 11035
intro 11036
+ 127 69
+ 0 70
= 11038 11039
imp 11040 89
all 11041
imp 11042 89
imp 11043 89
all 11044
imp 11045 89
spec 1692 1 2511
spec 1691 5 11047
+ 142 69
= 11049 11039
imp 11050 89
all 11051
imp 11052 89
imp 11053 89
all 11054
imp 11055 89
+ 142 70
= 11038 11057
imp 11058 89
all 11059
imp 11060 89
imp 11061 89
all 11062
imp 11063 89
+ 142 163
+ 394 268
= 11065 11066
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
all 11071
imp 11072 89
+ 394 163
+ 17 268
= 11074 11075
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
all 11080
imp 11081 89
= 11065 11075
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
all 11087
imp 11088 89
imp 11082 11089
imp 11073 11090
+ 394 1727
= 11092 1739
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
= 11092 1730
imp 11100 89
all 11101
imp 11102 89
imp 11103 89
all 11104
imp 11105 89
imp 1737 11106
imp 11099 11107
all 11108
spec 1725 1 2511
spec 1724 5 11110
spec 11109 17 11111
spec 11091 0 11112
+ 127 70
= 11049 11114
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
= 1682 11066
imp 11122 89
all 11123
imp 11124 89
imp 11125 89
all 11126
imp 11127 89
imp 11082 11128
spec 1749 1 2511
spec 1748 17 11130
spec 11129 5 11131
= 70 394
imp 11133 89
all 11134
imp 11135 89
+ 394 2443
+ 17 2445
= 11137 11138
imp 11139 89
all 11140
imp 11141 89
imp 11142 89
all 11143
imp 11144 89
imp 11145 11082
imp 11136 11146
= 268 542
imp 11148 89
all 11149
imp 11150 89
+ 127 2475
+ 17 2477
= 11152 11153
imp 11154 89
all 11155
imp 11156 89
imp 11157 89
all 11158
imp 11159 89
imp 11160 1737
imp 11151 11161
all 11162
spec 1759 1 2511
spec 1758 127 11164
spec 11163 17 11165
spec 11147 5 11166
mp 1769 2511 2511
intro 11168
intro 11169
mp 1771 2511 11170
intro 11171
dne 11172
mp 527 2511 2511
intro 11174
intro 11175
mp 1768 11173 11176
intro 11177
dne 11178
mp 527 11167 11179
mp 1704 11180 2511
mp 11121 11132 11181
mp 11064 11113 11182
spec 1762 1 2511
spec 1761 17 11184
mp 446 2511 2511
intro 11186
intro 11187
mp 1771 2511 11188
intro 11189
dne 11190
mp 446 11185 11191
mp 11056 11183 11192
mp 11046 11048 11193
mp 298 2511 11194
mp 527 2511 11179
imp 1347 446
imp 398 11197
all 11198
imp 11199 89
imp 11136 11200
imp 11201 89
imp 11202 89
imp 6917 11203
mp 11202 2511 2511
intro 11205
intro 11206
mp 11204 2511 11207
intro 11208
dne 11209
mp 11199 2511 2511
intro 11211
intro 11212
mp 11201 11210 11213
intro 11214
dne 11215
spec 11198 1 11216
+ 394 69
= 11218 11039
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
spec 1691 127 11047
= 11218 11057
imp 11227 89
all 11228
imp 11229 89
imp 11230 89
all 11231
imp 11232 89
+ 542 163
= 11234 11066
imp 11235 89
all 11236
imp 11237 89
imp 11238 89
all 11239
imp 11240 89
= 11234 11075
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 11082 11248
imp 11241 11249
+ 549 1727
= 11251 1739
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
all 11256
imp 11257 89
= 11251 1730
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
imp 1737 11265
imp 11258 11266
all 11267
spec 1724 127 11110
spec 11268 17 11269
spec 11250 0 11270
+ 394 70
= 11049 11272
imp 11273 89
all 11274
imp 11275 89
imp 11276 89
all 11277
imp 11278 89
spec 11129 127 11131
= 70 542
imp 11281 89
all 11282
imp 11283 89
= 10024 11153
imp 11285 89
all 11286
imp 11287 89
imp 11288 89
all 11289
imp 11290 89
imp 11291 11082
imp 11284 11292
= 268 549
imp 11294 89
all 11295
imp 11296 89
+ 127 3425
+ 17 3427
= 11298 11299
imp 11300 89
all 11301
imp 11302 89
imp 11303 89
all 11304
imp 11305 89
imp 11306 1737
imp 11297 11307
all 11308
spec 1758 142 11164
spec 11309 17 11310
spec 11293 127 11311
mp 398 11312 2511
+ 142 2445
= 11137 11314
imp 11315 89
all 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
+ 542 2475
= 11322 11153
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
all 11327
imp 11328 89
+ 542 2477
= 2476 11330
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
all 11335
imp 11336 89
imp 11329 11337
= 3426 10045
imp 11339 89
all 11340
imp 11341 89
imp 11342 89
all 11343
imp 11344 89
imp 11306 11345
all 11346
spec 1749 142 2511
spec 11347 127 11348
spec 11338 17 11349
mp 11321 11350 2511
mp 10021 11313 11351
mp 11279 11280 11352
mp 11233 11271 11353
mp 446 11185 2511
mp 11056 11354 11355
mp 11225 11226 11356
mp 527 11217 11357
mp 398 11358 2511
intro 11359
intro 11360
gen 11361
mp 1774 11196 11362
intro 11363
mp 1777 11195 11364
intro 11365
intro 11366
intro 11367
gen 11368
gen 11369
gen 11370
gen 11371
mp 1786 11037 11372
intro 11373
+ 0 1729
= 1728 11375
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
all 11380
imp 11381 89
+ 17 10175
= 11383 1683
imp 11384 89
all 11385
imp 11386 89
spec 11380 0 2511
+ 5 10168
= 11389 11039
spec 11385 1 2511
= 11383 1
= 163 1
+ 0 163
= 1 11394
= 11394 1
+ 0 4918
spec 3 4918 2511
= 11394 2
refl 11039
law 11400
subst 11399 70 4918 9109 11401
subst 11396 11397 4918 11398 11402
subst 11395 11039 4918 11403 11401
subst 11393 4918 11039 11404 9109
subst 9108 70 5 2511 9111
subst 1839 70 11039 11405 11406
= 11383 25
refl 11389
law 11409
subst 11408 10168 0 10183 11410
subst 11392 3050 5 3056 11411
subst 11392 5 11039 11407 11412
mp 11390 11391 11413
intro 11414
mp 11387 11388 11415
intro 11416
mp 11382 2511 11417
intro 11418
gen 11419
mp 1375 2511 11420
intro 11421
dne 11422
intro 11423
gen 11424
gen 11425
mp 1763 11374 11426
intro 11427
+ 127 2445
= 10013 11429
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
all 11434
imp 11435 89
+ 142 2477
= 10024 11437
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
all 11442
imp 11443 89
+ 542 3425
+ 394 3427
= 11445 11446
imp 11447 89
all 11448
imp 11449 89
imp 11450 89
all 11451
imp 11452 89
* 549 378
+ 394 11454
= 11455 11437
imp 11456 89
all 11457
imp 11458 89
spec 11451 69 2511
* 542 69
+ 142 11461
* 542 70
+ 127 11463
= 11462 11464
spec 11457 70 2511
= 11455 1
* 8888 5
+ 142 11468
* 7328 17
+ 394 11470
= 11471 1
+ 394 8888
= 11473 1
= 10013 1
+ 127 9324
* 7328 5
+ 142 11477
= 11478 1
* 17 542
* 1 11480
+ 11481 127
* 549 163
+ 142 11483
= 1 11484
= 11484 1
+ 127 11481
spec 6718 11481 6719
= 11484 143
= 11483 1
* 542 4918
* 549 5424
= 11492 1
* 1 8888
* 5 7328
= 11495 59
= 2477 7867
spec 66 542 2511
spec 11497 17 11498
refl 11494
law 11500
subst 11496 8888 11480 11499 11501
* 7844 17
* 855 1
* 5 2477
= 11504 11505
spec 85 542 7956
spec 11506 17 11507
* 2445 17
* 2475 127
= 11510 1055
spec 11497 1 11498
refl 11509
law 11513
subst 11511 2445 7844 11512 11514
= 1 11510
* 2475 1
* 549 59
= 11517 11518
* 3425 1
* 720 59
= 11520 11521
all 11522
spec 86 542 2511
spec 11523 1 11524
spec 11519 17 11525
subst 11516 11509 11491 11526 11514
subst 11493 11509 11503 11515 11527
subst 11493 11503 11494 11508 11528
subst 11493 11494 11481 11502 11529
= 11483 2477
refl 11463
law 11532
subst 11531 70 4918 9109 11533
subst 11490 11491 11481 11530 11534
refl 11464
law 11536
subst 11489 11463 11481 11535 11537
subst 11486 11487 11482 11488 11538
subst 11485 11464 11482 11539 11537
= 11478 143
= 11477 1
* 11480 1
* 127 549
* 11544 5
= 11545 1
* 17 7844
* 127 855
= 11548 1
* 4918 542
spec 9607 542 9608
* 70 542
* 163 549
= 11553 7867
refl 11552
law 11555
subst 11554 70 4918 9109 11556
= 1 11553
spec 9492 542 9618
subst 11558 11552 11547 11559 11556
subst 11549 11552 11550 11557 11560
subst 11549 11550 11481 11551 11561
* 17 2445
* 127 2475
= 11564 268
refl 11563
law 11566
subst 11565 2445 7844 11512 11567
* 11544 1
* 127 2477
= 11569 11570
spec 9616 542 9617
spec 11571 1 11572
subst 11546 11563 11547 11568 11573
subst 11546 11547 11481 11562 11574
= 11477 64
refl 9324
law 11577
subst 11576 8888 11480 11499 11578
subst 11542 11543 11481 11575 11579
refl 11476
law 11581
subst 11541 9324 11481 11580 11582
subst 11479 11487 11482 11488 11583
subst 11479 11482 11464 11540 11584
+ 142 64
= 10013 11586
= 1 7328
refl 8888
law 11589
subst 11588 8888 394 2511 11590
refl 1697
law 11592
subst 11587 394 8888 11591 11593
subst 11475 11476 11464 11585 11594
subst 11474 1697 11464 11595 2511
+ 394 4918
= 11471 11597
refl 11469
law 11599
subst 11598 8888 394 2511 11600
subst 11472 1695 11464 11596 11601
* 5 11480
+ 11603 142
= 1 11471
+ 142 11603
spec 6405 11603 6406
= 11471 2519
= 11470 1
* 11480 5
* 11544 17
= 11611 1
* 17 934
* 17 549
* 127 11614
= 11615 1
* 5518 542
= 9600 9623
spec 9493 17 9494
spec 11618 542 11619
* 69 542
* 378 549
= 11622 7867
refl 11621
law 11624
subst 11623 69 5518 8861 11625
= 1 11622
= 1918 9564
spec 9616 5 9617
spec 11628 542 11629
subst 11627 11621 11613 11630 11625
subst 11616 11621 11617 11626 11631
subst 11616 11617 11603 11620 11632
* 17 2443
* 549 17
* 127 11635
= 11636 268
spec 11497 5 11498
refl 11634
law 11639
subst 11637 2443 934 11638 11640
spec 11571 5 11572
subst 11612 11634 11613 11641 11642
subst 11612 11613 11603 11633 11643
= 11470 4918
refl 11468
law 11646
subst 11645 8888 11480 11499 11647
subst 11609 11610 11603 11644 11648
subst 11608 11468 11603 11649 11600
subst 11472 11606 11604 11607 11650
subst 11605 11469 11604 11651 11600
= 11455 2519
= 11454 1
* 542 5518
* 549 1960
= 11656 1
* 5 8888
* 17 7328
= 11659 70
refl 11658
law 11661
subst 11660 8888 11480 11499 11662
* 934 17
* 11614 1
* 17 2477
= 11665 11666
spec 9493 542 9494
spec 11667 17 11668
* 2443 17
* 11635 127
= 11671 1055
refl 11670
law 11673
subst 11672 2443 934 11638 11674
= 1 11671
* 11635 1
* 549 70
= 11677 11678
spec 11523 5 11524
spec 11679 17 11680
subst 11676 11670 11655 11681 11674
subst 11657 11670 11664 11675 11682
subst 11657 11664 11658 11669 11683
subst 11657 11658 11603 11663 11684
= 11454 2477
refl 11461
law 11687
subst 11686 69 5518 8861 11688
subst 11654 11655 11603 11685 11689
refl 11462
law 11691
subst 11653 11461 11603 11690 11692
subst 11467 11606 11604 11607 11693
subst 11467 11604 11469 11652 11694
subst 11467 11469 11464 11602 11695
mp 11465 11466 11696
intro 11697
mp 11459 11460 11698
intro 11699
mp 11453 2511 11700
intro 11701
gen 11702
mp 1700 2511 11703
intro 11704
dne 11705
mp 11444 2511 11706
intro 11707
gen 11708
mp 1703 2511 11709
intro 11710
dne 11711
mp 11436 2511 11712
intro 11713
gen 11714
mp 1753 2511 11715
intro 11716
dne 11717
intro 11718
intro 11719
gen 11720
gen 11721
gen 11722
gen 11723
mp 1760 11428 11724
intro 11725
spec 10019 1 2511
= 1730 1728
spec 10007 5 2511
+ 142 6972
= 1 11730
refl 1728
law 11732
subst 11731 1728 1730 2511 11733
mp 11728 11729 11734
intro 11735
mp 10009 11727 11736
intro 11737
mp 10021 2511 11738
intro 11739
gen 11740
mp 1733 2511 11741
intro 11742
dne 11743
mp 10012 2511 11744
intro 11745
gen 11746
mp 1736 2511 11747
intro 11748
dne 11749
intro 11750
gen 11751
gen 11752
gen 11753
mp 1750 11726 11754
intro 11755
= 11137 11429
imp 11757 89
all 11758
imp 11759 89
imp 11760 89
all 11761
imp 11762 89
= 11322 11437
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
+ 549 3425
= 11771 11446
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
+ 720 3443
+ 542 3445
= 11779 11780
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
all 11785
imp 11786 89
* 720 148
+ 549 11788
= 11789 11446
imp 11790 89
all 11791
imp 11792 89
spec 11785 150 2511
* 549 150
+ 542 11795
* 549 25
+ 142 11797
= 11796 11798
spec 11791 25 2511
= 11789 1
+ 542 7328
+ 11802 2475
* 720 142
+ 549 11804
* 720 17
+ 11805 11806
= 11807 1
+ 394 11635
+ 11809 2475
+ 542 7383
+ 11811 11806
= 11812 1
+ 10024 11635
+ 542 11806
+ 11815 7383
= 11816 1
+ 11437 11635
+ 394 3425
+ 11819 7383
= 11820 1
+ 11614 142
+ 7867 11822
* 720 150
+ 394 11824
= 1 11825
= 11825 1
+ 7867 11614
+ 142 11828
* 127 720
+ 1009 11830
+ 394 11831
= 11832 1
+ 142 11614
+ 7867 11834
+ 394 11830
+ 1009 11836
+ 1009 1
= 11837 11838
spec 6405 11614 6406
refl 11835
law 11841
subst 11839 11834 11822 11840 11842
+ 394 11838
+ 1009 2519
= 11844 11845
spec 6417 7867 6418
spec 11846 11614 11847
subst 11833 11835 11823 11843 11848
= 11825 2519
= 11824 1
* 549 42
+ 5 127
* 720 11853
= 11854 1
+ 2477 11635
+ 3425 7383
= 11857 1
+ 7867 11635
+ 1009 7383
= 11860 11838
* 1 720
= 3427 11862
spec 66 549 2511
spec 11863 17 11864
refl 11859
law 11866
subst 11861 11635 11614 11865 11867
+ 1 7383
= 11857 11869
spec 11863 1 11864
refl 11856
law 11872
subst 11870 2477 7867 11871 11873
subst 11858 11859 11828 11868 11874
* 720 8
+ 3425 3427
= 11876 11877
* 820 8
+ 3443 3445
= 11879 11880
all 11881
spec 74 549 2511
spec 11882 1 11883
spec 11878 17 11884
subst 11855 11856 11828 11875 11885
= 11824 3427
spec 5435 1 5436
refl 11797
law 11889
subst 11887 25 42 11888 11890
subst 11851 11852 11828 11886 11891
refl 11798
law 11893
subst 11850 11797 11828 11892 11894
subst 11827 11829 11823 11849 11895
subst 11826 11798 11823 11896 11894
+ 7867 142
+ 11898 11614
+ 1009 394
+ 11900 11830
= 11901 1
+ 11900 1
= 11903 11845
* 17 820
+ 11905 5
+ 11906 1
+ 11905 8
= 11907 11908
all 11909
spec 23 7867 2511
spec 11910 142 11911
spec 11904 11614 11912
subst 11902 11835 11823 11843 11913
+ 11898 11635
+ 11900 7383
= 11916 11903
refl 11915
law 11918
subst 11917 11635 11614 11865 11919
= 11820 11869
= 11819 1
+ 142 7867
spec 6405 7867 6406
= 11819 2519
refl 11437
law 11926
subst 11925 2477 7867 11871 11927
subst 11922 11923 11898 11924 11928
refl 11818
law 11930
subst 11921 11437 11898 11929 11931
subst 11821 11915 11899 11920 11932
subst 11821 11899 11823 11914 11933
subst 11821 11823 11798 11897 11934
= 11816 11869
refl 11814
law 11937
subst 11936 10024 11437 2511 11938
subst 11817 11818 11798 11935 11939
+ 11614 394
+ 855 11941
= 1 11816
+ 855 394
+ 11944 11614
* 17 720
+ 11946 542
+ 11947 11830
= 11948 1
+ 394 11614
+ 855 11950
+ 542 11830
+ 11946 11952
+ 11946 1
= 11953 11954
+ 1 542
= 2536 11956
spec 15 394 2511
spec 11957 11614 11958
refl 11951
law 11960
subst 11955 11950 11941 11959 11961
+ 11947 1
+ 11946 2536
= 11963 11964
+ 8058 5
+ 11966 1
+ 8058 8
= 11967 11968
all 11969
spec 23 855 2511
spec 11970 394 11971
spec 11965 11614 11972
subst 11949 11951 11942 11962 11973
+ 11944 11635
+ 11947 7383
= 11976 11963
refl 11975
law 11978
subst 11977 11635 11614 11865 11979
= 11815 1
+ 394 855
spec 11957 855 11958
= 11815 2536
spec 11863 5 11864
refl 10024
law 11986
subst 11984 2475 855 11985 11987
subst 11981 11982 11944 11983 11988
subst 11936 10024 11944 11989 11938
subst 11817 11975 11945 11980 11990
subst 11817 11945 11942 11974 11991
subst 11943 11814 11942 11992 11938
+ 11941 855
+ 11830 542
+ 11995 11946
= 11996 1
+ 11614 11944
+ 11830 11954
+ 11830 1
+ 11946 12000
= 11999 12001
* 142 820
+ 12003 8
+ 12003 1
+ 5 12005
= 12004 12006
all 12007
spec 34 11614 2511
spec 12008 855 12009
spec 12002 394 12010
+ 11614 11982
+ 542 11946
+ 11830 12013
= 12014 12000
refl 12012
law 12016
subst 12015 11982 11944 11983 12017
+ 11995 1
+ 11830 2536
= 12019 12020
+ 12003 5
+ 12022 1
= 12023 12004
all 12024
spec 23 11614 2511
spec 12025 394 12026
spec 12021 855 12027
subst 11997 12012 11998 12018 12028
subst 11997 11998 11942 12011 12029
+ 11941 2475
+ 11995 11806
= 12032 12019
refl 12031
law 12034
subst 12033 2475 855 11985 12035
+ 1 11806
= 11812 12037
= 11811 1
= 11811 2536
refl 11809
law 12041
subst 12040 11635 11614 11865 12042
subst 12039 11950 11941 11959 12043
refl 11810
law 12045
subst 12038 11809 11941 12044 12046
subst 11813 12031 11994 12036 12047
subst 11813 11994 11942 12030 12048
subst 11813 11942 11814 11993 12049
subst 11813 11814 11798 11940 12050
= 11807 12037
refl 11803
law 12053
subst 12052 11802 11809 2511 12054
subst 11808 11810 11798 12051 12055
+ 11544 542
+ 855 12057
= 1 11807
+ 12057 855
* 142 720
+ 12061 549
+ 12062 11946
= 12063 1
+ 855 542
+ 11544 12065
+ 12061 11954
+ 12061 1
+ 11946 12068
= 12067 12069
* 394 820
+ 12071 8
+ 12071 1
+ 5 12073
= 12072 12074
all 12075
spec 34 11544 2511
spec 12076 855 12077
spec 12070 542 12078
+ 542 855
+ 11544 12080
+ 549 11946
+ 12061 12082
= 12083 12068
+ 1 549
= 3122 12085
spec 15 542 2511
spec 12086 855 12087
refl 12081
law 12089
subst 12084 12080 12065 12088 12090
+ 12062 1
+ 12061 3122
= 12092 12093
+ 12071 5
+ 12095 1
= 12096 12072
all 12097
spec 23 11544 2511
spec 12098 542 12099
spec 12094 855 12100
subst 12064 12081 12066 12091 12101
subst 12064 12066 12058 12079 12102
+ 12057 2475
+ 12062 11806
= 12105 12092
refl 12104
law 12107
subst 12106 2475 855 11985 12108
= 11805 1
+ 542 11544
spec 12086 11544 12087
= 11805 3122
spec 11863 127 11864
refl 11802
law 12115
subst 12113 7328 11544 12114 12116
subst 12110 12111 12057 12112 12117
subst 12052 11802 12057 12118 12054
subst 11808 12104 12060 12109 12119
subst 11808 12060 12058 12103 12120
subst 12059 11803 12058 12121 12054
+ 855 11544
+ 542 12123
+ 11946 12061
+ 549 12125
= 12126 1
+ 855 12111
+ 549 12061
+ 11946 12129
= 12130 11954
refl 12128
law 12132
subst 12131 12111 12057 12112 12133
+ 549 11954
+ 11946 3122
= 12135 12136
+ 720 8
+ 5 3138
= 12138 12139
all 12140
spec 34 542 2511
spec 12141 855 12142
spec 12137 11544 12143
subst 12127 12128 12058 12134 12144
= 11789 3122
= 11788 1
* 549 11853
* 720 6392
= 12149 1
+ 2475 7328
+ 11806 11804
= 12152 1
+ 855 7328
+ 11946 11804
= 12155 11954
refl 12154
law 12157
subst 12156 7328 11544 12114 12158
+ 1 11804
= 12152 12160
refl 12151
law 12162
subst 12161 2475 855 11985 12163
subst 12153 12154 12123 12159 12164
* 720 25
+ 11806 3427
= 12166 12167
spec 11882 5 11883
spec 12168 127 12169
subst 12150 12151 12123 12165 12170
= 11788 3427
spec 6718 5 6719
refl 11795
law 12174
subst 12172 150 11853 12173 12175
subst 12147 12148 12123 12171 12176
refl 11796
law 12178
subst 12146 11795 12123 12177 12179
subst 11801 12124 12058 12145 12180
subst 11801 12058 11803 12122 12181
subst 11801 11803 11798 12056 12182
mp 11799 11800 12183
intro 12184
mp 11793 11794 12185
intro 12186
mp 11787 2511 12187
intro 12188
gen 12189
mp 11440 2511 12190
intro 12191
dne 12192
mp 11778 2511 12193
intro 12194
gen 12195
mp 11443 2511 12196
intro 12197
dne 12198
mp 11770 2511 12199
intro 12200
gen 12201
mp 1700 2511 12202
intro 12203
dne 12204
mp 11763 2511 12205
intro 12206
gen 12207
mp 1703 2511 12208
intro 12209
dne 12210
intro 12211
intro 12212
gen 12213
gen 12214
gen 12215
gen 12216
mp 1726 11756 12217
intro 12218
+ 127 161
= 1729 12220
imp 12221 89
all 12222
imp 12223 89
= 1729 161
imp 12225 89
all 12226
imp 12227 89
= 1696 6473
imp 12229 89
all 12230
imp 12231 89
imp 12232 8740
imp 7087 12233
= 2445 5
imp 12235 89
all 12236
imp 12237 89
= 2445 18
imp 12239 89
all 12240
imp 12241 89
imp 12242 8620
imp 12238 12243
all 12244
spec 1680 127 2511
spec 12245 17 12246
spec 12234 163 12247
= 163 163
spec 12226 5 2511
refl 163
law 12251
mp 12249 12250 12252
intro 12253
mp 12228 12248 12254
= 268 1682
spec 12222 1 2511
= 1 12220
refl 1682
law 12259
subst 12258 1682 1683 2511 12260
+ 0 1727
= 1 12262
= 12262 1
+ 0 1055
spec 3 1055 2511
= 12262 2
refl 1683
law 12268
subst 12267 268 1055 7962 12269
subst 12264 12265 1055 12266 12270
subst 12263 1683 1055 12271 12269
subst 7170 1055 1683 12272 7962
subst 7170 1683 1682 12261 12273
mp 12256 12257 12274
intro 12275
mp 12224 12255 12276
mp 1754 2511 12277
intro 12278
gen 12279
mp 1686 2511 12280
intro 12281
dne 12282
mp 272 2511 12283
intro 12284
gen 12285
mp 1689 2511 12286
intro 12287
dne 12288
intro 12289
gen 12290
gen 12291
mp 1693 12219 12292
intro 12293
+ 5 17
= 268 12295
imp 12296 89
all 12297
imp 12298 89
= 1729 18
imp 12300 89
all 12301
imp 12302 89
imp 12303 9260
imp 8849 12304
= 1696 18
imp 12306 89
all 12307
imp 12308 89
imp 12309 7087
imp 8823 12310
all 12311
spec 1675 17 2511
spec 12312 1 12313
spec 12305 5 12314
mp 1561 12315 2511
spec 3011 1 3012
subst 9260 8 13 12317 2511
mp 12299 12316 12318
intro 12319
intro 12320
gen 12321
gen 12322
gen 12323
mp 1681 12294 12324
intro 12325
= 1696 127
imp 12327 89
all 12328
imp 12329 89
+ 5807 1
= 12331 142
imp 12332 89
all 12333
imp 12334 89
spec 102 142 2511
subst 12238 0 17 11019 12336
intro 12337
= 128 0
imp 12339 89
all 12340
imp 12341 89
spec 1580 17 2511
+ 127 142
+ 12344 1
+ 0 142
= 12345 12346
imp 12347 89
all 12348
imp 12349 89
+ 0 5
= 6474 12351
imp 12352 89
all 12353
imp 12354 89
= 143 0
imp 12356 89
all 12357
imp 12358 89
imp 12355 12359
+ 505 1
= 12361 18
imp 12362 89
all 12363
imp 12364 89
= 2519 17
imp 12366 89
all 12367
imp 12368 89
imp 12365 12369
all 12370
spec 181 17 2511
spec 12371 0 12372
spec 12360 127 12373
= 12331 12346
imp 12375 89
all 12376
imp 12377 89
= 12345 5807
imp 12379 89
all 12380
imp 12381 89
+ 142 394
+ 12383 1
+ 394 142
= 12384 12385
imp 12386 89
all 12387
imp 12388 89
+ 12385 1
= 12390 5
imp 12391 89
all 12392
imp 12393 89
= 12384 5
imp 12395 89
all 12396
imp 12397 89
imp 12394 12398
imp 12389 12399
+ 0 127
+ 394 542
+ 12402 1
= 12403 17
imp 12404 89
all 12405
imp 12406 89
= 12403 5
imp 12408 89
all 12409
imp 12410 89
imp 123 12411
imp 12407 12412
all 12413
+ 17 127
spec 140 12415 2511
spec 12414 2210 12416
spec 12400 12401 12417
= 12415 2210
= 12344 1
imp 12420 12398
spec 125 12415 2511
spec 12421 2210 12422
= 1 5807
spec 6718 17 6719
refl 2210
law 12426
subst 12424 2210 12415 12425 12427
mp 12419 12423 12428
mp 12382 12418 12429
= 143 12346
imp 12431 89
all 12432
imp 12433 89
= 12390 394
imp 12435 89
all 12436
imp 12437 89
imp 3464 12394
imp 12438 12439
+ 542 394
+ 12441 1
= 12442 17
imp 12443 89
all 12444
imp 12445 89
= 12442 5
imp 12447 89
all 12448
imp 12449 89
imp 123 12450
imp 12446 12451
all 12452
spec 140 2210 2511
spec 12453 127 12454
spec 12440 12401 12455
mp 12335 12456 2511
= 127 12401
imp 3617 3464
spec 125 127 2511
spec 12459 12401 12460
= 1 12346
spec 3 127 2511
refl 12401
law 12464
subst 12462 12401 127 12463 12465
mp 12458 12461 12466
mp 12434 12457 12467
mp 12378 12430 12468
mp 12350 12374 12469
mp 12342 12343 12470
mp 1606 12338 12471
intro 12472
= 10446 142
imp 12474 89
all 12475
imp 12476 89
= 12331 1694
imp 12478 89
all 12479
imp 12480 89
= 12390 8888
imp 12482 89
all 12483
imp 12484 89
+ 8888 1
= 12486 5
imp 12487 89
all 12488
imp 12489 89
imp 12490 12394
imp 12485 12491
spec 12453 1729 12454
spec 12492 127 12493
= 2210 1729
= 5807 1
imp 12496 12394
spec 125 2210 2511
spec 12497 1729 12498
= 1 1694
refl 1729
law 12501
subst 12500 1729 2210 2511 12502
mp 12495 12499 12503
mp 12481 12494 12504
= 10235 142
imp 12506 89
all 12507
imp 12508 89
= 10446 6972
imp 12510 89
all 12511
imp 12512 89
= 12486 7102
imp 12514 89
all 12515
imp 12516 89
+ 7102 1
= 12518 5
imp 12519 89
all 12520
imp 12521 89
imp 12522 12490
imp 12517 12523
+ 7328 1
= 12525 17
imp 12526 89
all 12527
imp 12528 89
= 12525 5
imp 12530 89
all 12531
imp 12532 89
imp 123 12533
imp 12529 12534
all 12535
spec 140 1729 2511
spec 12536 1727 12537
spec 12524 127 12538
= 2519 394
imp 12540 89
all 12541
imp 12542 89
= 2536 542
imp 12544 89
all 12545
imp 12546 89
= 12486 2443
imp 12548 89
all 12549
imp 12550 89
imp 123 12551
imp 12547 12552
= 3122 549
imp 12554 89
all 12555
imp 12556 89
+ 11635 1
= 12558 2475
imp 12559 89
all 12560
imp 12561 89
imp 123 12562
imp 12557 12563
all 12564
= 3138 127
imp 12566 89
all 12567
imp 12568 89
+ 11806 1
= 12570 163
imp 12571 89
all 12572
imp 12573 89
imp 123 12574
imp 12569 12575
all 12576
all 12577
spec 172 142 2511
spec 12578 142 12579
spec 12565 1 12580
spec 12553 5 12581
spec 107 142 2511
mp 12543 12582 12583
imp 302 294
spec 221 5 2511
spec 12585 1 12586
mp 215 12587 2511
mp 219 12584 12588
mp 12513 12539 12589
= 1727 127
= 6972 1
imp 12592 12522
spec 125 1727 2511
spec 12593 127 12594
mp 12591 12595 2511
mp 12509 12590 12596
mp 12477 12505 12597
mp 12335 12473 12598
mp 12330 2511 12599
intro 12600
= 2445 142
imp 12602 89
all 12603
imp 12604 89
spec 12603 1 2511
= 10005 5807
+ 1 2443
= 12608 6717
= 2443 142
imp 12609 12610
+ 1 11635
= 12612 13
= 11635 5
imp 12613 12614
all 12615
spec 46 1696 2511
spec 12616 127 12617
spec 12611 142 12618
= 11137 1
+ 7102 2443
= 12621 1
* 542 150
= 12623 1
= 12623 2445
refl 6985
law 12626
subst 12625 25 5 2511 12627
subst 12624 1694 5807 2511 12628
= 1 12623
* 542 128
+ 7102 2445
= 12631 12632
* 549 8
+ 2475 2477
= 12634 12635
all 12636
spec 74 394 2511
spec 12637 17 12638
spec 12633 1 12639
subst 12630 6985 6986 12640 12627
subst 12622 6985 5807 12629 12641
= 11137 12608
= 1 7102
refl 6972
law 12645
subst 12644 6972 142 2511 12646
refl 10005
law 12648
subst 12643 142 6972 12647 12649
subst 12620 6986 5807 12642 12650
mp 12607 12619 12651
mp 12327 12606 12652
intro 12653
mp 12605 2511 12654
intro 12655
gen 12656
mp 122 2511 12657
intro 12658
dne 12659
mp 12330 2511 12660
intro 12661
mp 215 12601 12662
intro 12663
dne 12664
mp 12330 2511 12665
intro 12666
gen 12667
mp 6957 2511 12668
intro 12669
dne 12670
mp 8849 2511 12671
intro 12672
gen 12673
mp 271 2511 12674
intro 12675
dne 12676
intro 12677
intro 12678
gen 12679
gen 12680
gen 12681
mp 1676 12326 12682
intro 12683
mp 1651 2511 2511
intro 12685
intro 12686
mp 1653 2511 12687
intro 12688
dne 12689
mp 298 2511 2511
intro 12691
intro 12692
mp 1650 12690 12693
intro 12694
dne 12695
mp 298 2511 12696
mp 1653 2511 11188
intro 12698
dne 12699
mp 446 2511 12700
imp 527 446
imp 398 12702
all 12703
imp 12704 89
imp 8908 12705
imp 12706 89
imp 12707 89
imp 6917 12708
mp 12707 2511 2511
intro 12710
intro 12711
mp 12709 2511 12712
intro 12713
dne 12714
mp 12704 2511 2511
intro 12716
intro 12717
mp 12706 12715 12718
intro 12719
dne 12720
spec 12703 1 12721
mp 527 12722 2511
mp 446 12723 2511
intro 12724
intro 12725
gen 12726
mp 1657 12701 12727
intro 12728
mp 1660 12697 12729
intro 12730
intro 12731
gen 12732
gen 12733
gen 12734
mp 1667 12684 12735
intro 12736
imp 1620 89
all 12738
imp 12739 89
imp 10227 89
all 12741
imp 12742 89
spec 12741 1 2511
imp 1796 10227
imp 1837 10259
all 12746
imp 10352 10286
all 12748
all 12749
spec 1624 127 2511
spec 12750 17 12751
spec 12747 5 12752
spec 12745 1 12753
mp 1596 12754 2511
mp 1620 12744 12755
intro 12756
mp 12743 2511 12757
intro 12758
gen 12759
mp 1598 2511 12760
intro 12761
dne 12762
mp 12740 2511 12763
intro 12764
gen 12765
mp 1601 10921 12766
intro 12767
dne 12768
mp 1643 2511 12769
intro 12770
= 5 5
imp 206 12772
+ 59 17
= 12774 17
imp 12775 89
all 12776
imp 12777 89
imp 12778 89
imp 201 12779
imp 12780 89
imp 259 12781
imp 12782 89
imp 12773 12783
imp 12784 89
spec 1641 5 2511
intro 6359
mp 12773 2511 12787
mp 12782 12788 10988
intro 12789
mp 12785 12786 12790
intro 12791
mp 1643 2511 12792
intro 12793
mp 207 12771 12794
intro 12795
dne 12796
gen 12797
gen 12798
mp 1645 12737 12799
intro 12800
mp 1608 2511 11023
mp 453 2511 11016
spec 1611 5 2511
mp 1595 2511 10367
intro 12805
dne 12806
mp 1593 12804 12807
intro 12808
mp 1613 12803 12809
intro 12810
intro 12811
mp 1617 12802 12812
intro 12813
intro 12814
gen 12815
gen 12816
gen 12817
gen 12818
mp 1625 12801 12819
intro 12820
spec 367 1 2511
mp 259 12822 2511
imp 10135 89
all 12824
imp 12825 89
imp 10148 89
all 12827
imp 12828 89
subst 1627 5 208 2511 6359
= 7 183
imp 12831 89
all 12832
imp 12833 89
+ 10718 5
= 12835 142
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
imp 12834 12840
imp 12841 89
imp 12842 89
all 12843
spec 330 1 2511
spec 329 17 12845
+ 2967 1
= 12847 394
imp 12848 89
imp 9773 12849
imp 12850 89
imp 12851 89
all 12852
imp 12853 89
imp 12854 89
all 12855
imp 12856 89
= 7 593
imp 12858 89
all 12859
imp 12860 89
+ 598 1
= 12862 542
imp 12863 89
imp 12861 12864
imp 12865 89
imp 12866 89
all 12867
imp 12868 89
imp 12869 89
all 12870
imp 12871 89
spec 12870 1 2511
imp 616 12837
imp 12874 89
spec 12852 5 2511
mp 616 2511 2511
mp 12836 12877 2511
intro 12878
mp 12875 12876 12879
intro 12880
mp 12854 12873 12881
intro 12882
mp 12872 2511 12883
intro 12884
gen 12885
mp 12838 2511 12886
intro 12887
dne 12888
intro 12889
mp 12839 2511 2511
intro 12891
intro 12892
mp 12841 2511 12893
intro 12894
dne 12895
mp 12839 12890 12896
intro 12897
mp 12834 2511 2511
intro 12899
intro 12900
mp 12841 2511 12901
intro 12902
dne 12903
mp 12834 12898 12904
intro 12905
mp 12842 12906 2511
mp 12857 2511 12907
intro 12908
gen 12909
mp 12844 12846 12910
intro 12911
dne 12912
subst 12829 208 5 12830 12913
mp 12826 2511 12914
intro 12915
gen 12916
mp 211 12823 12917
intro 12918
dne 12919
intro 12920
gen 12921
gen 12922
mp 1605 12821 12923
intro 12924
mp 102 2511 9430
spec 92 1 2511
mp 92 2511 12927
intro 2511
intro 12929
gen 12930
mp 1584 12928 12931
intro 12932
mp 1587 12926 12933
intro 12934
gen 12935
mp 1591 12925 12936
intro 12937
spec 229 1 2511
spec 228 0 12939
mp 1579 12940 2511
mp 112 12941 10915
intro 12942
gen 12943
mp 1581 12938 12944
intro 12945
imp 7087 1376
imp 11136 12947
spec 1565 1 2511
spec 1564 127 12949
spec 12948 17 12950
mp 527 12951 2511
mp 1754 12952 2511
mp 446 6935 12953
mp 298 12954 2511
intro 12955
intro 12956
gen 12957
intro 12958
intro 12959
gen 12960
gen 12961
gen 12962
mp 1576 12946 12963
intro 12964
= 7968 17
spec 12328 59 2511
* 394 69
= 12968 1
* 6972 5
= 12970 1
= 12970 64
refl 7967
law 12973
subst 12972 1727 127 2511 12974
subst 12971 268 17 2511 12975
= 1 12970
* 394 70
= 9318 12978
* 2443 1
* 542 59
= 12980 12981
all 12982
spec 86 142 2511
spec 12983 5 12984
spec 12979 1 12985
subst 12977 7967 7968 12986 12974
subst 12969 7967 17 12976 12987
mp 12966 12967 12988
intro 12989
mp 12330 2511 12990
intro 12991
gen 12992
mp 271 2511 12993
intro 12994
dne 12995
mp 8849 2511 12996
intro 12997
gen 12998
mp 271 2511 12999
intro 13000
dne 13001
intro 13002
intro 13003
gen 13004
gen 13005
gen 13006
mp 1566 12965 13007
intro 13008
+ 897 1
= 13010 1519
imp 13011 89
all 13012
imp 13013 89
+ 1524 591
= 17 13015
imp 13016 89
all 13017
imp 13018 89
imp 13019 89
imp 13014 13020
imp 13021 89
imp 13022 89
imp 1516 13023
imp 13024 89
imp 13025 89
imp 1143 13026
imp 13027 89
imp 13028 89
all 13029
imp 13030 89
imp 13031 89
all 13032
imp 13033 89
imp 8406 2693
imp 13035 89
imp 13036 89
imp 1143 13037
imp 13038 89
imp 13039 89
all 13040
imp 13041 89
imp 13042 89
all 13043
imp 13044 89
imp 8417 119
imp 13045 13046
imp 8444 4644
imp 13048 89
imp 13049 89
imp 1143 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 8455 119
imp 13058 13059
all 13060
imp 8469 1043
imp 13062 89
imp 13063 89
imp 1143 13064
imp 13065 89
imp 13066 89
all 13067
imp 13068 89
imp 13069 89
all 13070
imp 13071 89
imp 13072 119
imp 8480 13073
all 13074
all 13075
spec 1289 127 2511
spec 13076 183 13077
spec 13061 1 13078
spec 13047 6 13079
mp 1544 13080 2511
imp 8406 8666
imp 13082 89
imp 13083 89
imp 1143 13084
imp 13085 89
imp 13086 89
all 13087
imp 13088 89
imp 13089 89
all 13090
imp 13091 89
imp 8419 13092
imp 8781 13093
imp 890 2889
all 13095
all 13096
imp 13097 1321
imp 13098 89
imp 13099 89
imp 1143 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
imp 13105 89
all 13106
imp 13107 89
imp 1150 13108
imp 5686 13109
all 13110
spec 1336 127 2511
spec 13111 17 13112
spec 13094 5 13113
mp 1284 13114 2511
mp 1257 13115 2511
mp 13034 13081 13116
intro 13117
mp 1546 2511 13118
spec 13047 5 13079
mp 1544 13120 2511
imp 8421 8417
imp 8781 13122
imp 13097 993
imp 13124 89
imp 13125 89
imp 1143 13126
imp 13127 89
imp 13128 89
all 13129
imp 13130 89
imp 13131 89
all 13132
imp 13133 89
imp 1166 13134
imp 5686 13135
all 13136
spec 1342 127 2511
spec 13137 17 13138
spec 13123 5 13139
mp 1284 13140 2511
mp 1259 13141 2511
mp 8389 13121 13142
intro 13143
mp 1548 13119 13144
intro 13145
intro 13146
intro 13147
gen 13148
gen 13149
gen 13150
gen 13151
mp 1557 13009 13152
intro 13153
imp 5672 1839
imp 4777 13155
imp 2771 6254
imp 13157 89
imp 13158 89
imp 1143 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
imp 13164 89
all 13165
imp 13166 89
imp 4799 119
imp 13167 13168
all 13169
spec 5987 17 5988
spec 13170 5 13171
spec 13156 1 13172
mp 1492 13173 2511
mp 1503 13174 2511
intro 13175
intro 13176
gen 13177
gen 13178
gen 13179
mp 1508 13154 13180
intro 13181
spec 1459 1 2511
spec 1458 1 13183
gen 13184
mp 1478 13182 13185
intro 13186
imp 1227 89
all 13188
imp 13189 89
imp 1458 13190
all 13191
imp 1197 89
all 13193
imp 13194 89
ind 1458
spec 13193 0 2511
spec 1371 1 2511
mp 1371 13197 13198
intro 13199
mp 13195 13196 13200
imp 1544 89
all 13202
imp 13203 89
spec 13202 1 2511
imp 1259 1544
imp 1254 13206
imp 890 2768
all 13208
all 13209
imp 13210 993
imp 13211 89
imp 13212 89
imp 1143 13213
imp 13214 89
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
all 13219
imp 13220 89
imp 1351 13221
imp 5619 13222
all 13223
spec 1342 17 2511
spec 13224 5 13225
spec 13207 1 13226
mp 1304 13227 2511
mp 1338 13228 2511
mp 1227 13205 13229
intro 13230
mp 13204 2511 13231
intro 13232
spec 13202 208 2511
= 1308 1519
imp 13235 89
all 13236
imp 13237 89
+ 1524 313
= 17 13239
imp 13240 89
all 13241
imp 13242 89
imp 13243 89
imp 13238 13244
imp 13245 89
imp 13246 89
imp 1516 13247
imp 13248 89
imp 13249 89
imp 1143 13250
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
all 13256
imp 13257 89
imp 1257 13258
imp 1254 13259
imp 13210 1321
imp 13261 89
imp 13262 89
imp 1143 13263
imp 13264 89
imp 13265 89
all 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
imp 1349 13271
imp 5619 13272
all 13273
spec 1336 17 2511
spec 13274 5 13275
spec 13260 1 13276
mp 1304 13277 2511
mp 1306 13278 2511
mp 1332 13234 13279
intro 13280
mp 13204 2511 13281
intro 13282
mp 1338 13233 13283
intro 13284
dne 13285
mp 13204 2511 13286
intro 13287
gen 13288
mp 1457 2511 13289
intro 13290
dne 13291
intro 13292
gen 13293
mp 13192 13201 13294
gen 13295
mp 1460 13187 13296
intro 13297
= 758 1428
imp 13299 89
all 13300
imp 13301 89
+ 1433 51
= 17 13303
imp 13304 89
all 13305
imp 13306 89
imp 13307 89
imp 13302 13308
imp 13309 89
imp 13310 89
imp 1425 13311
imp 13312 89
imp 13313 89
imp 1143 13314
imp 13315 89
imp 13316 89
all 13317
imp 13318 89
imp 13319 89
all 13320
imp 13321 89
= 592 1428
imp 13323 89
all 13324
imp 13325 89
+ 1433 142
= 17 13327
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
imp 13326 13332
imp 13333 89
imp 13334 89
imp 1425 13335
imp 13336 89
imp 13337 89
imp 1143 13338
imp 13339 89
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
all 13344
imp 13345 89
imp 1453 119
imp 13346 13347
all 13348
imp 1008 1422
all 13350
all 13351
imp 13352 1079
imp 13353 89
imp 13354 89
imp 1143 13355
imp 13356 89
imp 13357 89
all 13358
imp 13359 89
imp 13360 89
all 13361
imp 13362 89
imp 13352 1043
imp 13364 89
imp 13365 89
imp 1143 13366
imp 13367 89
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
all 13372
imp 13373 89
imp 13374 119
imp 13363 13375
all 13376
all 13377
spec 1289 757 2511
spec 13378 757 13379
spec 13349 1 13380
spec 13348 51 13381
mp 1453 13382 2511
imp 1413 1395
all 13384
imp 1100 1422
all 13386
all 13387
= 246 1105
imp 13389 89
all 13390
imp 13391 89
+ 1110 0
= 17 13393
imp 13394 89
all 13395
imp 13396 89
imp 13397 89
imp 13392 13398
imp 13399 89
imp 13400 89
imp 13388 13401
imp 13402 89
imp 13403 89
imp 1143 13404
imp 13405 89
imp 13406 89
all 13407
imp 13408 89
imp 13409 89
all 13410
imp 13411 89
imp 13388 1119
imp 13413 89
imp 13414 89
imp 1143 13415
imp 13416 89
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
all 13421
imp 13422 89
= 1308 1428
imp 13424 89
all 13425
imp 13426 89
+ 1433 313
= 17 13428
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
imp 13427 13433
imp 13434 89
imp 13435 89
imp 1425 13436
imp 13437 89
imp 13438 89
imp 1143 13439
imp 13440 89
imp 13441 89
all 13442
imp 13443 89
imp 13444 89
all 13445
imp 13446 89
imp 13385 13447
imp 13423 13448
imp 713 1422
all 13450
all 13451
imp 13452 874
imp 13453 89
imp 13454 89
imp 1143 13455
imp 13456 89
imp 13457 89
all 13458
imp 13459 89
imp 13460 89
all 13461
imp 13462 89
imp 890 1422
all 13464
all 13465
imp 13466 1321
imp 13467 89
imp 13468 89
imp 1143 13469
imp 13470 89
imp 13471 89
all 13472
imp 13473 89
imp 13474 89
all 13475
imp 13476 89
imp 1415 13477
imp 13463 13478
all 13479
spec 1336 757 2511
spec 13480 51 13481
spec 13449 0 13482
imp 102 977
imp 1413 13484
all 13485
imp 13486 89
imp 777 1422
all 13488
all 13489
imp 13490 1360
imp 13491 89
imp 13492 89
imp 1143 13493
imp 13494 89
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
all 13499
imp 13500 89
imp 13490 965
imp 13502 89
imp 13503 89
imp 1143 13504
imp 13505 89
imp 13506 89
all 13507
imp 13508 89
imp 13509 89
all 13510
imp 13511 89
imp 13487 13423
imp 13512 13513
imp 13466 993
imp 13515 89
imp 13516 89
imp 1143 13517
imp 13518 89
imp 13519 89
all 13520
imp 13521 89
imp 13522 89
all 13523
imp 13524 89
imp 1417 13525
imp 13463 13526
all 13527
spec 1342 757 2511
spec 13528 0 13529
spec 13514 0 13530
spec 1371 757 2511
mp 13501 13531 13532
= 757 51
= 51 757
= 758 757
imp 13536 89
all 13537
imp 13538 89
= 51 1
imp 13540 89
imp 3168 13541
spec 204 51 2511
spec 13542 757 13543
spec 107 757 2511
mp 13539 13544 13545
= 1 757
refl 757
law 13548
subst 13547 757 51 2511 13549
mp 13535 13546 13550
intro 13551
= 4058 0
imp 13553 89
all 13554
imp 13555 89
= 4058 757
imp 13557 89
all 13558
imp 13559 89
spec 13485 757 2511
spec 92 757 2511
mp 13560 13561 13562
spec 102 757 2511
mp 13556 13563 13564
mp 13534 13552 13565
intro 13566
mp 13487 13533 13567
mp 13412 13483 13568
imp 13385 1399
imp 1399 13385
imp 13571 89
imp 13570 13572
spec 1404 757 2511
mp 13571 2511 2511
intro 13575
intro 13576
mp 13573 13574 13577
intro 13578
dne 13579
mp 1399 13580 12929
mp 13385 13569 13581
mp 13322 13383 13582
intro 13583
gen 13584
mp 1455 13298 13585
intro 13586
mp 1400 2511 12930
spec 1395 1 2511
mp 1394 13589 2511
intro 13590
intro 13591
gen 13592
intro 13593
mp 1401 13588 13594
intro 13595
gen 13596
mp 1405 13587 13597
intro 13598
spec 1389 1 2511
spec 1388 51 13600
mp 1394 13601 2511
mp 97 13602 9139
intro 13603
gen 13604
mp 1396 13599 13605
intro 13606
imp 294 1839
imp 136 13608
spec 229 5 2511
spec 13609 1 13610
imp 207 136
imp 1561 13612
spec 1379 5 2511
spec 13613 1 13614
mp 1376 13615 2511
mp 207 13616 2511
mp 123 13611 13617
spec 1379 1 2511
spec 1378 5 13619
mp 298 13620 2511
mp 9163 13621 2511
mp 219 13618 13622
mp 119 2511 13623
intro 13624
subst 119 0 5 9424 2511
intro 13626
= 48 17
imp 13628 89
all 13629
imp 13630 89
spec 1385 5 2511
subst 446 1 0 2511 2511
mp 13631 13632 13633
mp 1626 13627 13634
subst 1547 1 5 13635 4252
mp 119 2511 13636
intro 13637
mp 207 13625 13638
intro 13639
dne 13640
mp 119 2511 13641
intro 13642
subst 1839 0 1 10984 2511
intro 13644
spec 1385 1 2511
subst 298 5 0 2511 2511
mp 1384 13646 13647
mp 206 13645 13648
mp 119 2511 13649
intro 13650
mp 9163 13643 13651
intro 13652
dne 13653
intro 13654
intro 13655
gen 13656
gen 13657
mp 1390 13607 13658
intro 13659
subst 5383 48 5 2511 5386
subst 1839 48 0 5384 13661
mp 1626 2511 13662
intro 13663
gen 13664
mp 1383 2511 13665
intro 13666
dne 13667
intro 13668
gen 13669
mp 1386 13660 13670
intro 13671
= 10128 17
imp 13673 89
all 13674
imp 13675 89
= 128 163
imp 13677 89
all 13678
imp 13679 89
= 143 161
imp 13681 89
all 13682
imp 13683 89
= 162 5
imp 13685 89
all 13686
imp 13687 89
imp 13688 665
imp 13684 13689
imp 123 3464
imp 12369 13691
all 13692
spec 140 17 2511
spec 13693 70 13694
spec 13690 5 13695
= 143 1727
imp 13697 89
all 13698
imp 13699 89
imp 259 13700
spec 289 17 2511
spec 13701 1 13702
mp 259 13703 10920
mp 13680 13696 13704
imp 11393 13688
spec 125 70 2511
spec 13706 5 13707
mp 1373 13708 2511
mp 13676 13705 13709
intro 13710
= 163 268
subst 13712 1 0 2511 9111
subst 11393 10168 0 10183 13713
subst 1839 70 0 13714 11406
mp 1626 2511 13715
intro 13716
mp 207 13711 13717
mp 132 2511 13718
intro 13719
gen 13720
mp 1375 2511 13721
intro 13722
dne 13723
intro 13724
intro 13725
gen 13726
gen 13727
mp 1380 13672 13728
intro 13729
= 0 1136
imp 13731 89
all 13732
imp 13733 89
imp 13734 89
imp 1135 13735
imp 13736 89
= 0 348
imp 13738 89
all 13739
imp 13740 89
imp 13741 89
imp 337 13742
imp 13743 89
= 0 1157
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
imp 1156 13749
imp 13750 89
imp 8916 13751
imp 8916 89
= 0 1171
imp 13754 89
all 13755
imp 13756 89
imp 13757 89
imp 1170 13758
imp 13759 89
imp 13753 13760
imp 13761 89
imp 13752 13762
imp 13763 89
imp 13744 13764
imp 777 13765
all 13766
all 13767
imp 13737 89
imp 13768 13769
imp 13770 89
imp 13771 89
imp 13737 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
spec 1369 0 2511
* 51 0
s 13779
= 246 13780
imp 13781 89
all 13782
imp 13783 89
* 1 13780
+ 13785 0
= 0 13786
imp 13787 89
all 13788
imp 13789 89
imp 13790 89
imp 13784 13791
imp 13792 89
* 183 0
s 13794
= 7 13795
imp 13796 89
all 13797
imp 13798 89
* 1 13795
+ 13800 5
= 0 13801
imp 13802 89
all 13803
imp 13804 89
imp 13805 89
imp 13799 13806
imp 13807 89
* 781 0
s 13809
= 1152 13810
imp 13811 89
all 13812
imp 13813 89
* 1 13810
+ 13815 6
= 0 13816
imp 13817 89
all 13818
imp 13819 89
imp 13820 89
imp 13814 13821
imp 13822 89
imp 1306 13823
= 7 13810
imp 13825 89
all 13826
imp 13827 89
+ 13815 5
= 0 13829
imp 13830 89
all 13831
imp 13832 89
imp 13833 89
imp 13828 13834
imp 13835 89
imp 1338 13836
imp 13837 89
imp 13824 13838
imp 13839 89
imp 13808 13840
imp 777 13841
all 13842
all 13843
imp 13793 89
imp 13844 13845
imp 13846 89
imp 13847 89
imp 13793 13848
imp 13849 89
spec 13775 0 2511
= 3083 13780
spec 13782 0 2511
= 3083 1
= 1 13780
= 13780 208
mul0 51
law 13857
refl 13780
law 13859
subst 13856 13779 0 13858 13860
subst 13855 13780 51 13861 13860
subst 13854 51 13780 13862 3087
mp 13852 13853 13863
intro 13864
mp 13784 2511 13865
* 0 13780
+ 13867 0
= 0 13868
spec 13788 0 2511
= 1 13868
= 13868 1
+ 0 0
add0 0
law 13874
= 13868 5456
= 13867 1
* 0 51
spec 49 51 2511
= 13867 48
refl 13867
law 13881
subst 13880 13780 51 13861 13882
subst 13877 13878 0 13879 13883
refl 13868
law 13885
subst 13876 13867 0 13884 13886
subst 13872 13873 0 13875 13887
subst 13871 13868 0 13888 13886
mp 13869 13870 13889
intro 13890
mp 13790 13866 13891
intro 13892
mp 13793 2511 13893
= 184 17
imp 13895 89
all 13896
imp 13897 89
spec 196 5 2511
= 2 17
imp 13900 89
all 13901
imp 13902 89
= 695 0
imp 13904 89
all 13905
imp 13906 89
imp 112 9789
imp 13907 13908
= 592 17
imp 13910 89
all 13911
imp 13912 89
imp 123 10646
imp 13913 13914
all 13915
spec 140 6 2511
spec 13916 0 13917
spec 13909 5 13918
mp 777 13919 2511
spec 112 5 2511
mp 13903 13920 13921
mp 13898 13899 13922
intro 13923
dne 13924
intro 13925
intro 13926
gen 13927
gen 13928
mp 13844 2511 13929
mp 13793 13930 13893
intro 13931
mp 13847 13894 13932
intro 13933
mp 13850 13851 13934
intro 13935
mp 13777 13778 13936
intro 13937
gen 13938
mp 1372 13730 13939
intro 13940
= 2391 2679
imp 13942 89
all 13943
imp 13944 89
+ 2684 394
= 17 13946
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
imp 13945 13951
imp 13952 89
imp 13953 89
imp 8406 13954
imp 13955 89
imp 13956 89
imp 1143 13957
imp 13958 89
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
all 13963
imp 13964 89
= 7 411
imp 13966 89
all 13967
imp 13968 89
* 1 411
+ 13970 5
= 542 13971
imp 13972 89
all 13973
imp 13974 89
imp 13975 89
imp 13969 13976
imp 13977 89
imp 13978 355
imp 2673 13979
all 13980
all 13981
imp 13982 89
imp 13953 13983
imp 13984 89
imp 13985 89
all 13986
imp 13987 89
imp 13988 89
all 13989
imp 558 355
imp 4399 13991
all 13992
all 13993
imp 13994 89
imp 4417 13995
imp 13996 89
imp 13997 89
all 13998
imp 13999 89
imp 14000 89
all 14001
imp 14002 89
= 820 722
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
imp 719 14008
imp 14009 89
imp 14010 355
imp 713 14011
all 14012
all 14013
imp 14014 89
imp 709 14015
imp 14016 89
imp 14017 89
all 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
all 14023
all 14024
spec 745 5 2511
spec 14025 1 14026
spec 743 313 14027
spec 14003 17 14028
= 2631 4404
imp 14030 89
all 14031
imp 14032 89
+ 4409 542
= 17 14034
imp 14035 89
all 14036
imp 14037 89
imp 14038 89
imp 14033 14039
imp 14040 89
imp 14041 89
imp 8444 14042
imp 14043 89
imp 14044 89
imp 1143 14045
imp 14046 89
imp 14047 89
all 14048
imp 14049 89
imp 14050 89
all 14051
imp 14052 89
imp 4489 6238
all 14054
all 14055
= 2806 4494
imp 14057 89
all 14058
imp 14059 89
+ 4499 549
= 17 14061
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
imp 14060 14066
imp 14067 89
imp 14068 89
imp 14056 14069
imp 14070 89
imp 14071 89
imp 1143 14072
imp 14073 89
imp 14074 89
all 14075
imp 14076 89
imp 14077 89
all 14078
imp 14079 89
imp 1204 8885
all 14081
+ 1517 1
= 14083 2679
imp 14084 89
all 14085
imp 14086 89
+ 2684 593
= 17 14088
imp 14089 89
all 14090
imp 14091 89
imp 14092 89
imp 14087 14093
imp 14094 89
imp 14082 14095
imp 14082 89
imp 14097 13953
imp 14098 89
imp 14096 14099
imp 14100 89
= 127 1136
imp 14102 89
all 14103
imp 14104 89
imp 14105 89
imp 1135 14106
imp 14107 89
= 394 348
imp 14109 89
all 14110
imp 14111 89
imp 14112 89
imp 337 14113
imp 14114 89
= 394 1157
imp 14116 89
all 14117
imp 14118 89
imp 14119 89
imp 1156 14120
imp 14121 89
imp 2882 14122
= 394 1171
imp 14124 89
all 14125
imp 14126 89
imp 14127 89
imp 1170 14128
imp 14129 89
imp 2884 14130
imp 14131 89
imp 14123 14132
imp 14133 89
imp 14115 14134
imp 4399 14135
all 14136
all 14137
= 127 14034
imp 14139 89
all 14140
imp 14141 89
imp 14142 89
imp 14033 14143
imp 14144 89
imp 14145 89
imp 14138 14146
imp 14147 89
imp 14148 89
imp 14108 14149
imp 14150 89
imp 14151 89
all 14152
imp 14153 89
spec 14078 5 2511
spec 14152 1 2511
s 3367
= 246 14157
imp 14158 89
all 14159
imp 14160 89
* 1 14157
+ 14162 0
= 142 14163
imp 14164 89
all 14165
imp 14166 89
imp 14167 89
imp 14161 14168
imp 14169 89
s 3369
= 7 14171
imp 14172 89
all 14173
imp 14174 89
* 1 14171
+ 14176 5
= 394 14177
imp 14178 89
all 14179
imp 14180 89
imp 14181 89
imp 14175 14182
imp 14183 89
s 4901
= 7 14185
imp 14186 89
all 14187
imp 14188 89
* 1 14185
+ 14190 5
= 127 14191
imp 14192 89
all 14193
imp 14194 89
imp 14195 89
imp 14189 14196
imp 14197 89
imp 14184 14198
imp 5099 14199
spec 13981 0 2511
spec 14200 0 14201
spec 250 394 2511
mp 5092 14202 14203
mp 14170 14204 2511
mp 1143 2511 14205
= 5 549
imp 14207 89
* 781 394
s 14209
= 1152 14210
imp 14211 89
all 14212
imp 14213 89
* 1 14210
+ 14215 6
= 542 14216
imp 14217 89
all 14218
imp 14219 89
imp 14220 89
imp 14214 14221
imp 14222 89
+ 781 1
= 14224 2669
imp 14225 89
all 14226
imp 14227 89
= 1308 3512
imp 14229 89
all 14230
imp 14231 89
* 1307 542
s 14233
= 7 14234
imp 14235 89
all 14236
imp 14237 89
* 1 14234
+ 14239 5
= 549 14240
imp 14241 89
all 14242
imp 14243 89
imp 14244 89
imp 14238 14245
imp 14246 89
* 1307 142
s 14248
= 7 14249
imp 14250 89
all 14251
imp 14252 89
* 1 14249
+ 14254 5
= 394 14255
imp 14256 89
all 14257
imp 14258 89
imp 14259 89
imp 14253 14260
imp 14261 89
imp 14247 14262
imp 14232 14263
imp 729 13978
imp 4489 14265
all 14266
spec 14267 6 2511
spec 14264 208 14268
= 1308 6
imp 14270 89
all 14271
imp 14272 89
imp 9789 14273
spec 190 6 2511
spec 14274 549 14275
mp 2152 14276 2511
mp 14228 14269 14277
imp 2761 14223
= 7 14210
imp 14280 89
all 14281
imp 14282 89
+ 14215 5
= 542 14284
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
imp 14283 14289
imp 14290 89
imp 2763 14291
imp 14292 89
imp 14279 14293
* 313 542
s 14295
= 7 14296
imp 14297 89
all 14298
imp 14299 89
* 1 14296
+ 14301 5
= 549 14302
imp 14303 89
all 14304
imp 14305 89
imp 14306 89
imp 14300 14307
imp 14308 89
imp 2880 1255
all 14310
= 1152 14234
imp 14312 89
all 14313
imp 14314 89
+ 14239 6
= 549 14316
imp 14317 89
all 14318
imp 14319 89
imp 14320 89
imp 14315 14321
imp 14322 89
imp 14311 14323
imp 14311 89
imp 14325 14247
imp 14326 89
imp 14324 14327
imp 14328 89
imp 14309 14329
imp 10509 14330
* 781 549
s 14332
= 1152 14333
imp 14334 89
all 14335
imp 14336 89
* 1 14333
+ 14338 6
= 720 14339
imp 14340 89
all 14341
imp 14342 89
imp 14343 89
imp 14337 14344
imp 14345 89
imp 3838 14346
= 7 14333
imp 14348 89
all 14349
imp 14350 89
+ 14338 5
= 720 14352
imp 14353 89
all 14354
imp 14355 89
imp 14356 89
imp 14351 14357
imp 14358 89
imp 6233 14359
imp 14360 89
imp 14347 14361
imp 14362 89
imp 729 14363
imp 2875 14364
all 14365
spec 14366 5 2511
spec 14331 1 14367
mp 2152 14368 2511
all 14267
imp 4685 830
all 14371
all 14372
= 695 3512
imp 14374 89
all 14375
imp 14376 89
imp 654 14309
imp 14377 14378
imp 14373 14379
= 184 3898
imp 14381 89
all 14382
imp 14383 89
* 183 820
s 14385
= 7 14386
imp 14387 89
all 14388
imp 14389 89
* 1 14386
+ 14391 5
= 2755 14392
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
imp 14390 14397
imp 14398 89
imp 14399 729
imp 14384 14400
all 14401
all 14402
imp 13978 729
imp 4489 14404
imp 14403 14405
all 14406
* 183 2755
s 14408
= 7 14409
imp 14410 89
all 14411
imp 14412 89
* 1 14409
+ 14414 5
= 2876 14415
imp 14416 89
all 14417
imp 14418 89
imp 14419 89
imp 14413 14420
imp 14421 89
imp 14422 829
imp 541 14423
all 14424
all 14425
imp 558 829
imp 837 14427
imp 14426 14428
all 14429
all 14430
* 183 2876
s 14432
= 7 14433
imp 14434 89
all 14435
imp 14436 89
* 1 14433
+ 14438 5
= 3625 14439
imp 14440 89
all 14441
imp 14442 89
imp 14443 89
imp 14437 14444
imp 14445 89
= 2755 551
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
imp 548 14451
imp 14452 89
imp 14446 14453
imp 541 14454
all 14455
all 14456
= 720 673
imp 14458 89
all 14459
imp 14460 89
imp 14461 89
imp 671 14462
imp 14463 89
imp 14464 14399
imp 837 14465
imp 14457 14466
all 14467
all 14468
all 14469
* 183 3625
s 14471
= 7 14472
imp 14473 89
all 14474
imp 14475 89
* 1 14472
+ 14477 5
= 3756 14478
imp 14479 89
all 14480
imp 14481 89
imp 14482 89
imp 14476 14483
imp 14484 89
imp 14485 558
imp 541 14486
all 14487
all 14488
imp 844 14422
imp 837 14490
imp 14489 14491
all 14492
all 14493
all 14494
all 14495
= 3890 822
imp 14497 89
all 14498
imp 14499 89
imp 14500 89
imp 819 14501
imp 14502 89
imp 14503 558
imp 541 14504
all 14505
all 14506
= 3625 551
imp 14508 89
all 14509
imp 14510 89
imp 14511 89
imp 548 14512
imp 14513 89
imp 844 14514
imp 837 14515
imp 14507 14516
all 14517
all 14518
all 14519
all 14520
all 14521
spec 853 394 2511
spec 14522 142 14523
spec 14496 127 14524
spec 14470 17 14525
spec 14431 1509 14526
spec 14407 5 14527
spec 14380 1 14528
mp 14370 14529 2511
mp 2673 14530 2511
mp 355 14531 2511
mp 13978 14369 14532
mp 14279 2511 2511
intro 14534
intro 14535
mp 14294 14533 14536
intro 14537
dne 14538
mp 2761 14539 2511
mp 14223 14278 14540
intro 14541
mp 2762 2511 14542
spec 14264 1 14268
mp 14228 14544 14277
mp 14292 2511 2511
intro 14546
intro 14547
mp 14294 14533 14548
intro 14549
dne 14550
mp 2763 14551 2511
mp 14291 14545 14552
intro 14553
mp 2764 14543 14554
intro 14555
intro 14556
imp 1840 9789
imp 136 14558
spec 225 5 2511
spec 14559 549 14560
= 695 6
imp 14562 89
all 14563
imp 14564 89
imp 14565 136
spec 282 5 2511
spec 14566 549 14567
mp 2673 14568 2511
mp 3135 14561 14569
mp 14208 14570 2511
mp 2152 14557 14571
mp 2767 2511 14572
intro 14573
imp 2880 1567
all 14575
* 1151 142
s 14577
= 14224 14578
imp 14579 89
all 14580
imp 14581 89
* 1 14578
+ 14583 183
= 394 14584
imp 14585 89
all 14586
imp 14587 89
imp 14588 89
imp 14582 14589
imp 14590 89
imp 14576 14591
imp 14576 89
= 184 14578
imp 14594 89
all 14595
imp 14596 89
+ 14583 17
= 394 14598
imp 14599 89
all 14600
imp 14601 89
imp 14602 89
imp 14597 14603
imp 14604 89
imp 14593 14605
imp 14606 89
imp 14592 14607
imp 14608 89
subst 1627 5 549 2511 6359
imp 2759 977
imp 2880 14611
all 14612
* 4689 142
s 14614
= 1152 14615
imp 14616 89
all 14617
imp 14618 89
* 1 14615
+ 14620 6
= 394 14621
imp 14622 89
all 14623
imp 14624 89
imp 14625 89
imp 14619 14626
imp 14627 89
imp 14613 14628
imp 14613 89
= 7 14615
imp 14631 89
all 14632
imp 14633 89
+ 14620 5
= 394 14635
imp 14636 89
all 14637
imp 14638 89
imp 14639 89
imp 14634 14640
imp 14641 89
imp 14630 14642
imp 14643 89
imp 14629 14644
imp 14645 89
* 2669 127
s 14647
= 7 14648
imp 14649 89
all 14650
imp 14651 89
* 1 14648
+ 14653 5
= 142 14654
imp 14655 89
all 14656
imp 14657 89
imp 14658 89
imp 14652 14659
imp 14660 89
= 2806 14648
imp 14662 89
all 14663
imp 14664 89
+ 14653 549
= 142 14666
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
imp 14665 14671
imp 14672 89
* 3512 142
s 14674
= 2843 14675
imp 14676 89
all 14677
imp 14678 89
* 1 14675
+ 14680 720
= 394 14681
imp 14682 89
all 14683
imp 14684 89
imp 14685 89
imp 14679 14686
imp 14687 89
= 7 14675
imp 14689 89
all 14690
imp 14691 89
+ 14680 5
= 394 14693
imp 14694 89
all 14695
imp 14696 89
imp 14697 89
imp 14692 14698
imp 14699 89
imp 14700 10818
imp 14688 14701
* 3634 394
s 14703
= 184 14704
imp 14705 89
all 14706
imp 14707 89
* 1 14704
+ 14709 17
= 542 14710
imp 14711 89
all 14712
imp 14713 89
imp 14714 89
imp 14708 14715
imp 14716 89
= 7 14704
imp 14718 89
all 14719
imp 14720 89
+ 14709 5
= 542 14722
imp 14723 89
all 14724
imp 14725 89
imp 14726 89
imp 14721 14727
imp 14728 89
imp 14729 119
imp 14717 14730
all 14731
= 184 14296
imp 14733 89
all 14734
imp 14735 89
+ 14301 17
= 549 14737
imp 14738 89
all 14739
imp 14740 89
imp 14741 89
imp 14736 14742
imp 14743 89
imp 14309 119
imp 14744 14745
all 14746
all 14747
= 720 492
imp 14749 89
all 14750
imp 14751 89
imp 14752 89
imp 490 14753
imp 14754 89
= 720 647
imp 14756 89
all 14757
imp 14758 89
imp 14759 89
imp 646 14760
imp 14761 89
imp 14762 119
imp 14755 14763
all 14764
all 14765
all 14766
spec 660 127 2511
spec 14767 17 14768
spec 14748 549 14769
spec 14732 542 14770
spec 14702 1 14771
* 2669 394
s 14773
= 2806 14774
imp 14775 89
all 14776
imp 14777 89
* 1 14774
+ 14779 549
= 542 14780
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
imp 14778 14785
imp 14786 89
= 2843 2669
imp 14788 89
all 14789
imp 14790 89
= 3633 3512
imp 14792 89
all 14793
imp 14794 89
* 3512 542
s 14796
= 7 14797
imp 14798 89
all 14799
imp 14800 89
* 1 14797
+ 14802 5
= 549 14803
imp 14804 89
all 14805
imp 14806 89
imp 14807 89
imp 14801 14808
imp 14809 89
imp 14810 14700
imp 14795 14811
spec 14267 549 2511
spec 14812 542 14813
spec 107 1509 2511
mp 14791 14814 14815
mp 14787 14816 2511
mp 14673 14772 14817
= 184 455
imp 14819 89
all 14820
imp 14821 89
* 1 455
+ 14823 17
= 394 14824
imp 14825 89
all 14826
imp 14827 89
imp 14828 89
imp 14822 14829
imp 14830 89
subst 14831 5 549 2511 2511
mp 14661 14818 14832
subst 14646 542 1 14833 2511
subst 14609 549 5 14610 14834
mp 2767 2511 14835
intro 14836
mp 14208 14574 14837
intro 14838
dne 14839
intro 14840
intro 14841
gen 14842
gen 14843
mp 8406 2511 14844
mp 13953 14845 2511
intro 14846
mp 13956 14206 14847
intro 14848
mp 13959 14156 14849
intro 14850
mp 14154 14155 14851
intro 14852
intro 14853
mp 14082 2511 2511
intro 14855
dne 14856
intro 14857
mp 14096 2511 14858
mp 14098 14859 12929
intro 14860
mp 14101 14854 14861
intro 14862
mp 13982 2511 2511
intro 14864
intro 14865
mp 13984 2511 14866
intro 14867
dne 14868
mp 13982 14863 14869
intro 14870
mp 13953 2511 2511
intro 14872
intro 14873
mp 13984 2511 14874
intro 14875
dne 14876
mp 13953 14871 14877
intro 14878
mp 13985 14879 2511
mp 14080 2511 14880
intro 14881
gen 14882
mp 13987 2511 14883
intro 14884
dne 14885
mp 14053 2511 14886
intro 14887
gen 14888
mp 13990 14029 14889
intro 14890
dne 14891
intro 14892
mp 709 2511 2511
intro 14894
intro 14895
mp 1294 2511 14896
intro 14897
dne 14898
mp 709 14893 14899
intro 14900
mp 1293 2511 2511
intro 14902
intro 14903
mp 1294 2511 14904
intro 14905
dne 14906
mp 1293 14901 14907
intro 14908
mp 1295 2511 2511
intro 14910
intro 14911
mp 1297 2511 14912
intro 14913
dne 14914
mp 1295 14909 14915
intro 14916
mp 1143 2511 2511
intro 14918
intro 14919
mp 1297 2511 14920
intro 14921
dne 14922
mp 1143 14917 14923
intro 14924
mp 1298 14925 2511
mp 13965 2511 14926
intro 14927
gen 14928
mp 1300 2511 14929
intro 14930
dne 14931
mp 8389 2511 14932
intro 14933
gen 14934
mp 1303 2511 14935
intro 14936
dne 14937
intro 14938
intro 14939
gen 14940
gen 14941
gen 14942
mp 1343 13941 14943
intro 14944
imp 14095 89
imp 8406 14946
imp 14947 89
imp 14948 89
imp 1143 14949
imp 14950 89
imp 14951 89
all 14952
imp 14953 89
imp 14954 89
all 14955
imp 14956 89
imp 14095 13983
imp 14958 89
imp 14959 89
all 14960
imp 14961 89
imp 14962 89
all 14963
spec 14003 183 14028
+ 2677 1
= 14966 4404
imp 14967 89
all 14968
imp 14969 89
+ 4409 886
= 17 14971
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
imp 14970 14976
imp 14977 89
imp 14978 89
imp 8444 14979
imp 14980 89
imp 14981 89
imp 1143 14982
imp 14983 89
imp 14984 89
all 14985
imp 14986 89
imp 14987 89
all 14988
imp 14989 89
+ 2835 1
= 14991 4494
imp 14992 89
all 14993
imp 14994 89
+ 4499 1509
= 17 14996
imp 14997 89
all 14998
imp 14999 89
imp 15000 89
imp 14995 15001
imp 15002 89
imp 15003 89
imp 14056 15004
imp 15005 89
imp 15006 89
imp 1143 15007
imp 15008 89
imp 15009 89
all 15010
imp 15011 89
imp 15012 89
all 15013
imp 15014 89
= 127 14971
imp 15016 89
all 15017
imp 15018 89
imp 15019 89
imp 14970 15020
imp 15021 89
imp 15022 89
imp 14138 15023
imp 15024 89
imp 15025 89
imp 14108 15026
imp 15027 89
imp 15028 89
all 15029
imp 15030 89
spec 15013 5 2511
spec 15029 1 2511
mp 14095 14845 2511
intro 15034
mp 14948 14206 15035
intro 15036
mp 14951 15033 15037
intro 15038
mp 15031 15032 15039
intro 15040
intro 15041
mp 14096 2511 12929
mp 14098 15043 14858
intro 15044
mp 14101 15042 15045
intro 15046
mp 14958 2511 14866
intro 15048
dne 15049
mp 13982 15047 15050
intro 15051
mp 14095 2511 2511
intro 15053
intro 15054
mp 14958 2511 15055
intro 15056
dne 15057
mp 14095 15052 15058
intro 15059
mp 14959 15060 2511
mp 15015 2511 15061
intro 15062
gen 15063
mp 14961 2511 15064
intro 15065
dne 15066
mp 14990 2511 15067
intro 15068
gen 15069
mp 14964 14965 15070
intro 15071
dne 15072
intro 15073
mp 709 15074 14899
intro 15075
mp 1293 15076 14907
intro 15077
mp 1295 15078 14915
intro 15079
mp 1143 15080 14923
intro 15081
mp 1298 15082 2511
mp 14957 2511 15083
intro 15084
gen 15085
mp 1300 2511 15086
intro 15087
dne 15088
mp 13034 2511 15089
intro 15090
gen 15091
mp 1303 2511 15092
intro 15093
dne 15094
intro 15095
intro 15096
gen 15097
gen 15098
gen 15099
mp 1337 14945 15100
intro 15101
imp 1544 119
imp 8389 15103
all 15104
all 15105
imp 1288 15106
all 15107
imp 5371 5933
imp 15109 89
imp 15110 89
imp 1143 15111
imp 15112 89
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
all 15117
imp 15118 89
imp 5382 119
imp 15119 15120
all 15121
all 15122
ind 1288
imp 5914 206
spec 1199 17 2511
spec 15125 1 15126
mp 5382 15127 2511
subst 1547 1 0 15128 4252
spec 15125 5 15126
mp 15119 15130 2511
subst 1839 0 1 15129 15131
intro 15132
intro 15133
gen 15134
gen 15135
mp 15123 15124 15136
= 17 208
imp 8419 15138
imp 8421 1839
imp 15140 89
imp 15139 15141
imp 15142 89
imp 15143 89
imp 8781 15144
imp 15145 89
imp 15146 89
all 15147
imp 8430 3814
imp 15149 89
imp 15150 89
imp 1143 15151
imp 15152 89
imp 15153 89
all 15154
imp 15155 89
imp 15156 89
all 15157
imp 15158 89
imp 8457 209
imp 8459 119
imp 15161 89
imp 15160 15162
imp 15163 89
imp 15164 89
imp 15159 15165
imp 15166 89
imp 15167 89
all 15168
imp 15169 89
imp 8417 15170
imp 8496 209
imp 8498 119
imp 15173 89
imp 15172 15174
imp 15175 89
imp 15176 89
imp 13072 15177
imp 15178 89
imp 15179 89
all 15180
imp 15181 89
imp 13134 15182
all 15183
spec 1272 127 2511
spec 15184 17 15185
spec 15171 5 15186
mp 8389 15187 2511
imp 8457 15138
imp 8459 1839
imp 15190 89
imp 15189 15191
imp 15192 89
imp 15193 89
imp 15159 15194
imp 15195 89
imp 15196 89
all 15197
imp 2875 6238
all 15199
all 15200
imp 15201 2908
imp 15202 89
imp 15203 89
imp 1143 15204
imp 15205 89
imp 15206 89
all 15207
imp 15208 89
imp 15209 89
all 15210
imp 15211 89
imp 14082 209
imp 14097 119
imp 15214 89
imp 15213 15215
imp 15216 89
imp 15217 89
imp 15212 15218
imp 15219 89
imp 15220 89
all 15221
imp 15222 89
imp 8455 15223
imp 6307 1043
imp 15225 89
imp 15226 89
imp 1143 15227
imp 15228 89
imp 15229 89
all 15230
imp 15231 89
imp 15232 89
all 15233
imp 15234 89
imp 6334 209
imp 6336 119
imp 15237 89
imp 15236 15238
imp 15239 89
imp 15240 89
imp 15235 15241
imp 15242 89
imp 15243 89
all 15244
imp 15245 89
imp 6626 15246
all 15247
spec 1272 142 2511
spec 15248 127 15249
spec 15224 5 15250
mp 13045 15251 2511
= 127 17
mp 15190 2511 2511
intro 15254
intro 15255
mp 15192 2511 15256
intro 15257
dne 15258
mp 8459 15259 2511
subst 1607 17 1 15260 3320
= 2391 2894
imp 15262 89
all 15263
imp 15264 89
+ 2899 394
= 17 15266
imp 15267 89
all 15268
imp 15269 89
imp 15270 89
imp 15265 15271
imp 15272 89
imp 15273 89
imp 15201 15274
imp 15275 89
imp 15276 89
imp 1143 15277
imp 15278 89
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
all 15283
imp 15284 89
imp 15212 1839
imp 15285 15286
imp 3508 6304
all 15288
all 15289
imp 15290 7204
imp 15291 89
imp 15292 89
imp 1143 15293
imp 15294 89
imp 15295 89
all 15296
imp 15297 89
imp 15298 89
all 15299
imp 15300 89
imp 15290 3561
imp 15302 89
imp 15303 89
imp 1143 15304
imp 15305 89
imp 15306 89
all 15307
imp 15308 89
imp 15309 89
all 15310
imp 15311 89
imp 15312 119
imp 15301 15313
all 15314
spec 15315 5 2511
spec 15287 1 15316
mp 8441 15317 2511
mp 15159 15318 2511
subst 1839 1 17 15261 15319
= 127 6
imp 8457 15321
imp 8459 1838
imp 15323 89
imp 15322 15324
mp 15323 2511 2511
intro 15326
intro 15327
mp 15325 2511 15328
intro 15329
dne 15330
mp 8459 15331 2511
subst 3617 5 17 15320 15332
mp 15253 2511 15333
intro 15334
mp 15189 2511 2511
intro 15336
intro 15337
mp 15192 2511 15338
intro 15339
dne 15340
mp 8457 15341 2511
subst 1607 17 208 15342 3320
= 183 208
refl 6
law 15345
subst 15344 5 1 15319 15346
subst 3047 208 17 15343 15347
mp 15322 2511 2511
intro 15349
intro 15350
mp 15325 2511 15351
intro 15352
dne 15353
mp 8457 15354 2511
subst 3617 6 17 15348 15355
mp 15253 2511 15356
intro 15357
mp 8459 15335 15358
intro 15359
dne 15360
intro 15361
mp 15193 2511 2511
intro 15363
intro 15364
mp 15195 2511 15365
intro 15366
dne 15367
mp 15193 15362 15368
intro 15369
mp 15159 2511 2511
intro 15371
intro 15372
mp 15195 2511 15373
intro 15374
dne 15375
mp 15159 15370 15376
intro 15377
mp 15196 15378 2511
mp 15253 2511 15379
intro 15380
gen 15381
mp 15198 15252 15382
intro 15383
dne 15384
intro 15385
mp 15143 2511 2511
intro 15387
intro 15388
mp 15145 2511 15389
intro 15390
dne 15391
mp 15143 15386 15392
intro 15393
mp 8781 2511 2511
intro 15395
intro 15396
mp 15145 2511 15397
intro 15398
dne 15399
mp 8781 15394 15400
intro 15401
mp 15146 15402 2511
mp 37 2511 15403
intro 15404
gen 15405
mp 15148 15188 15406
intro 15407
dne 15408
intro 15409
intro 15410
gen 15411
gen 15412
intro 15413
gen 15414
mp 15108 15137 15415
gen 15416
mp 1290 15102 15417
intro 15418
imp 15148 89
= 127 208
imp 8457 15421
imp 8459 2573
imp 15423 89
imp 15422 15424
imp 15425 89
imp 15426 89
imp 15159 15427
imp 15428 89
imp 15429 89
all 15430
imp 15431 89
* 593 17
s 15433
= 7 15434
imp 15435 89
all 15436
imp 15437 89
* 1 15434
+ 15439 5
= 127 15440
imp 15441 89
all 15442
imp 15443 89
imp 15444 89
imp 15438 15445
imp 15446 89
imp 15447 89
all 15448
imp 14115 89
all 15450
imp 15451 89
all 15452
spec 365 5 2511
spec 15453 1 15454
spec 363 127 15455
imp 14082 9448
imp 14097 3617
imp 15458 89
imp 15457 15459
imp 15460 89
imp 15461 89
imp 15212 15462
imp 15463 89
imp 15464 89
all 15465
imp 15466 89
spec 15465 1 2511
= 142 1136
imp 15469 89
all 15470
imp 15471 89
imp 15472 89
imp 1135 15473
imp 15474 89
= 542 348
imp 15476 89
all 15477
imp 15478 89
imp 15479 89
imp 337 15480
imp 15481 89
= 542 1157
imp 15483 89
all 15484
imp 15485 89
imp 15486 89
imp 1156 15487
imp 15488 89
imp 2761 15489
= 542 1171
imp 15491 89
all 15492
imp 15493 89
imp 15494 89
imp 1170 15495
imp 15496 89
imp 2763 15497
imp 15498 89
imp 15490 15499
imp 15500 89
imp 15482 15501
imp 2152 15502
all 15503
all 15504
= 184 2157
imp 15506 89
all 15507
imp 15508 89
+ 2162 17
= 142 15510
imp 15511 89
all 15512
imp 15513 89
imp 15514 89
imp 15509 15515
imp 15516 89
imp 15517 89
imp 15505 15518
imp 15519 89
imp 15520 89
imp 15475 15521
imp 15522 89
imp 15523 89
all 15524
imp 15525 89
spec 15157 17 2511
= 246 14185
imp 15528 89
all 15529
imp 15530 89
+ 14190 0
= 127 15532
imp 15533 89
all 15534
imp 15535 89
imp 15536 89
imp 15531 15537
imp 15538 89
* 781 142
s 15540
= 1152 15541
imp 15542 89
all 15543
imp 15544 89
* 1 15541
+ 15546 6
= 394 15547
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
imp 15545 15552
imp 15553 89
imp 1233 15554
= 7 15541
imp 15556 89
all 15557
imp 15558 89
+ 15546 5
= 394 15560
imp 15561 89
all 15562
imp 15563 89
imp 15564 89
imp 15559 15565
imp 15566 89
imp 1235 15567
imp 15568 89
imp 15555 15569
imp 15570 89
imp 844 15571
imp 1008 15572
all 15573
all 15574
imp 15575 15448
imp 15576 89
imp 15577 89
imp 15539 15578
imp 15579 89
spec 15524 5 2511
mp 15539 2511 2511
= 695 2669
imp 15583 89
all 15584
imp 15585 89
= 7 414
imp 15587 89
all 15588
imp 15589 89
* 1 414
+ 15591 5
= 542 15592
imp 15593 89
all 15594
imp 15595 89
imp 15596 89
imp 15590 15597
imp 15598 89
imp 2759 1255
all 15600
* 1307 394
s 15602
= 1152 15603
imp 15604 89
all 15605
imp 15606 89
* 1 15603
+ 15608 6
= 542 15609
imp 15610 89
all 15611
imp 15612 89
imp 15613 89
imp 15607 15614
imp 15615 89
imp 15601 15616
imp 15601 89
= 7 15603
imp 15619 89
all 15620
imp 15621 89
+ 15608 5
= 542 15623
imp 15624 89
all 15625
imp 15626 89
imp 15627 89
imp 15622 15628
imp 15629 89
imp 15618 15630
imp 15631 89
imp 15617 15632
imp 15633 89
imp 15599 15634
imp 15586 15635
* 781 542
s 15637
= 1152 15638
imp 15639 89
all 15640
imp 15641 89
* 1 15638
+ 15643 6
= 549 15644
imp 15645 89
all 15646
imp 15647 89
imp 15648 89
imp 15642 15649
imp 15650 89
imp 2882 15651
= 7 15638
imp 15653 89
all 15654
imp 15655 89
+ 15643 5
= 549 15657
imp 15658 89
all 15659
imp 15660 89
imp 15661 89
imp 15656 15662
imp 15663 89
imp 2884 15664
imp 15665 89
imp 15652 15666
imp 15667 89
imp 558 15668
imp 4399 15669
all 15670
spec 15671 5 2511
spec 15636 1 15672
= 3122 1509
imp 15674 89
all 15675
imp 15676 89
= 3138 5
imp 15678 89
all 15679
imp 15680 89
imp 15681 9789
imp 10484 15682
spec 13916 542 13917
spec 15683 886 15684
mp 1008 15685 2511
spec 117 542 2511
mp 15677 15686 15687
mp 1513 15673 15688
mp 844 15689 2511
intro 15690
intro 15691
gen 15692
gen 15693
mp 15575 2511 15694
mp 15447 15695 2511
intro 15696
mp 15577 15582 15697
intro 15698
mp 15580 15581 15699
intro 15700
mp 15526 15527 15701
intro 15702
mp 15159 2511 15703
* 1517 17
s 15705
= 1152 15706
imp 15707 89
all 15708
imp 15709 89
* 1 15706
+ 15711 6
= 127 15712
imp 15713 89
all 15714
imp 15715 89
imp 15716 89
imp 15710 15717
imp 15718 89
= 592 15706
imp 15720 89
all 15721
imp 15722 89
+ 15711 142
= 127 15724
imp 15725 89
all 15726
imp 15727 89
imp 15728 89
imp 15723 15729
imp 15730 89
* 2677 127
s 15732
= 2391 15733
imp 15734 89
all 15735
imp 15736 89
* 1 15733
+ 15738 394
= 142 15739
imp 15740 89
all 15741
imp 15742 89
imp 15743 89
imp 15737 15744
imp 15745 89
= 7 15733
imp 15747 89
all 15748
imp 15749 89
+ 15738 5
= 142 15751
imp 15752 89
all 15753
imp 15754 89
imp 15755 89
imp 15750 15756
imp 15757 89
imp 15758 3617
imp 15746 15759
* 2835 142
s 15761
= 184 15762
imp 15763 89
all 15764
imp 15765 89
* 1 15762
+ 15767 17
= 394 15768
imp 15769 89
all 15770
imp 15771 89
imp 15772 89
imp 15766 15773
imp 15774 89
= 7 15762
imp 15776 89
all 15777
imp 15778 89
+ 15767 5
= 394 15780
imp 15781 89
all 15782
imp 15783 89
imp 15784 89
imp 15779 15785
imp 15786 89
imp 15787 119
imp 15775 15788
all 15789
= 184 414
imp 15791 89
all 15792
imp 15793 89
+ 15591 17
= 542 15795
imp 15796 89
all 15797
imp 15798 89
imp 15799 89
imp 15794 15800
imp 15801 89
imp 15599 119
imp 15802 15803
all 15804
all 15805
= 549 492
imp 15807 89
all 15808
imp 15809 89
imp 15810 89
imp 490 15811
imp 15812 89
= 549 647
imp 15814 89
all 15815
imp 15816 89
imp 15817 89
imp 646 15818
imp 15819 89
imp 15820 119
imp 15813 15821
all 15822
all 15823
all 15824
spec 660 17 2511
spec 15825 5 15826
spec 15806 591 15827
spec 15790 127 15828
spec 15760 208 15829
mp 15731 15830 2511
imp 8457 15719
= 7 15706
imp 15833 89
all 15834
imp 15835 89
+ 15711 5
= 127 15837
imp 15838 89
all 15839
imp 15840 89
imp 15841 89
imp 15836 15842
imp 15843 89
imp 8459 15844
imp 15845 89
imp 15832 15846
= 2391 593
imp 15848 89
all 15849
imp 15850 89
= 2631 886
imp 15852 89
all 15853
imp 15854 89
* 886 127
s 15856
= 7 15857
imp 15858 89
all 15859
imp 15860 89
* 1 15857
+ 15862 5
= 142 15863
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
imp 15861 15868
imp 15869 89
= 1152 15733
imp 15871 89
all 15872
imp 15873 89
+ 15738 6
= 142 15875
imp 15876 89
all 15877
imp 15878 89
imp 15879 89
imp 15874 15880
imp 15881 89
imp 14082 15882
imp 14097 15758
imp 15884 89
imp 15883 15885
imp 15886 89
imp 15870 15887
imp 15855 15888
imp 1513 15572
all 15890
spec 15891 142 2511
spec 15889 1 15892
spec 107 591 2511
mp 15851 15893 15894
mp 15447 15895 2511
mp 15832 2511 2511
intro 15897
intro 15898
mp 15847 15896 15899
intro 15900
dne 15901
mp 8457 15902 2511
mp 15719 15831 15903
intro 15904
mp 15422 2511 15905
spec 15760 1 15829
mp 15731 15907 2511
mp 15845 2511 2511
intro 15909
intro 15910
mp 15847 15896 15911
intro 15912
dne 15913
mp 8459 15914 2511
mp 15844 15908 15915
intro 15916
mp 15423 15906 15917
intro 15918
mp 15426 15704 15919
intro 15920
mp 15429 15468 15921
intro 15922
mp 15467 2511 15923
intro 15924
gen 15925
mp 15449 15456 15926
intro 15927
dne 15928
intro 15929
mp 992 2511 2511
intro 15931
intro 15932
mp 1217 2511 15933
intro 15934
dne 15935
mp 992 15930 15936
intro 15937
mp 1216 2511 2511
intro 15939
intro 15940
mp 1217 2511 15941
intro 15942
dne 15943
mp 1216 15938 15944
intro 15945
mp 1218 2511 2511
intro 15947
intro 15948
mp 1220 2511 15949
intro 15950
dne 15951
mp 1218 15946 15952
intro 15953
mp 1220 2511 14920
intro 15955
dne 15956
mp 1143 15954 15957
intro 15958
mp 1221 15959 2511
mp 15432 2511 15960
intro 15961
gen 15962
mp 1223 2511 15963
intro 15964
dne 15965
mp 15420 2511 15966
intro 15967
gen 15968
mp 1226 2511 15969
intro 15970
dne 15971
intro 15972
gen 15973
gen 15974
gen 15975
mp 1273 15419 15976
intro 15977
= 592 14185
imp 15979 89
all 15980
imp 15981 89
+ 14190 142
= 127 15983
imp 15984 89
all 15985
imp 15986 89
imp 15987 89
imp 15982 15988
imp 15989 89
imp 14198 2573
imp 15990 15991
= 184 14157
imp 15993 89
all 15994
imp 15995 89
+ 14162 17
= 142 15997
imp 15998 89
all 15999
imp 16000 89
imp 16001 89
imp 15996 16002
imp 16003 89
= 7 14157
imp 16005 89
all 16006
imp 16007 89
+ 14162 5
= 142 16009
imp 16010 89
all 16011
imp 16012 89
imp 16013 89
imp 16008 16014
imp 16015 89
imp 16016 119
imp 16004 16017
all 16018
= 542 492
imp 16020 89
all 16021
imp 16022 89
imp 16023 89
imp 490 16024
imp 16025 89
= 542 647
imp 16027 89
all 16028
imp 16029 89
imp 16030 89
imp 646 16031
imp 16032 89
imp 16033 119
imp 16026 16034
all 16035
all 16036
all 16037
spec 660 5 2511
spec 16038 1 16039
spec 658 0 16040
spec 16019 17 16041
spec 15992 0 16042
mp 964 16043 2511
mp 1143 16044 2511
intro 16045
mp 964 2511 2511
intro 16047
intro 16048
mp 1187 2511 16049
intro 16050
dne 16051
mp 964 16046 16052
intro 16053
mp 1186 2511 2511
intro 16055
intro 16056
mp 1187 2511 16057
intro 16058
dne 16059
mp 1186 16054 16060
intro 16061
mp 1188 2511 2511
intro 16063
intro 16064
mp 1190 2511 16065
intro 16066
dne 16067
mp 1188 16062 16068
intro 16069
mp 1190 2511 14920
intro 16071
dne 16072
mp 1143 16070 16073
intro 16074
mp 1191 16075 2511
mp 1606 2511 16076
intro 16077
gen 16078
mp 1193 2511 16079
intro 16080
dne 16081
mp 1626 2511 16082
intro 16083
gen 16084
mp 1196 2511 16085
intro 16086
dne 16087
intro 16088
gen 16089
gen 16090
mp 1200 15978 16091
intro 16092
imp 1100 949
all 16094
all 16095
imp 16096 1119
imp 16097 89
imp 16098 89
imp 773 16099
imp 16100 89
imp 16101 89
all 16102
imp 16103 89
imp 16104 89
all 16105
imp 16106 89
= 2285 1105
imp 16108 89
all 16109
imp 16110 89
+ 1110 2283
= 17 16112
imp 16113 89
all 16114
imp 16115 89
imp 16116 89
imp 16111 16117
imp 16118 89
imp 16119 89
imp 16096 16120
imp 16121 89
imp 16122 89
imp 773 16123
imp 16124 89
imp 16125 89
all 16126
imp 16127 89
imp 16128 89
all 16129
imp 16130 89
imp 976 16131
spec 927 1 2511
spec 926 0 16133
spec 16132 51 16134
spec 812 1 2511
mp 812 16135 16136
subst 16107 55 1 4531 16137
gen 16138
mp 1131 16093 16139
intro 16140
imp 1513 1024
all 16142
all 16143
imp 16144 2348
imp 16145 89
imp 16146 89
imp 773 16147
imp 16148 89
imp 16149 89
all 16150
imp 16151 89
imp 16152 89
all 16153
imp 16154 89
imp 16144 1533
imp 16156 89
imp 16157 89
imp 773 16158
imp 16159 89
imp 16160 89
all 16161
imp 16162 89
imp 16163 89
all 16164
imp 16165 89
imp 16166 119
imp 16155 16167
all 16168
all 16169
imp 1094 16170
all 16171
imp 777 870
all 16173
all 16174
imp 16175 5933
imp 16176 89
imp 16177 89
imp 773 16178
imp 16179 89
imp 16180 89
all 16181
imp 16182 89
imp 16183 89
all 16184
imp 16185 89
imp 16175 965
imp 16187 89
imp 16188 89
imp 773 16189
imp 16190 89
imp 16191 89
all 16192
imp 16193 89
imp 16194 89
all 16195
imp 16196 89
imp 16197 119
imp 16186 16198
all 16199
all 16200
ind 1094
imp 7662 977
spec 979 17 2511
spec 16203 1 16204
mp 16197 16205 2511
subst 1547 1 51 16206 4252
spec 16203 5 16204
mp 16186 16208 2511
subst 1839 51 1 16207 16209
intro 16210
intro 16211
gen 16212
gen 16213
mp 16201 16202 16214
imp 2155 2431
imp 16216 89
imp 16217 89
imp 773 16218
imp 16219 89
imp 16220 89
all 16221
imp 16222 89
imp 16223 89
all 16224
imp 16225 89
= 17 3396
imp 16227 89
imp 16226 16228
imp 16229 89
imp 16230 89
all 16231
imp 2673 2087
all 16233
all 16234
imp 16235 2717
imp 16236 89
imp 16237 89
imp 773 16238
imp 16239 89
imp 16240 89
all 16241
imp 16242 89
imp 16243 89
all 16244
imp 16245 89
imp 2754 7794
all 16247
all 16248
imp 16249 3814
imp 16250 89
imp 16251 89
imp 773 16252
imp 16253 89
imp 16254 89
all 16255
imp 16256 89
imp 16257 89
all 16258
imp 16259 89
imp 16260 7811
imp 16261 89
imp 16262 89
all 16263
imp 16264 89
imp 16246 16265
imp 890 7794
all 16267
all 16268
imp 16269 993
imp 16270 89
imp 16271 89
imp 773 16272
imp 16273 89
imp 16274 89
all 16275
imp 16276 89
imp 16277 89
all 16278
imp 16279 89
imp 1008 7032
all 16281
all 16282
imp 16283 1043
imp 16284 89
imp 16285 89
imp 773 16286
imp 16287 89
imp 16288 89
all 16289
imp 16290 89
imp 16291 89
all 16292
imp 16293 89
imp 16294 7846
imp 16295 89
imp 16296 89
all 16297
imp 16298 89
imp 16280 16299
all 16300
spec 1065 127 2511
spec 16301 17 16302
spec 16266 5 16303
mp 16155 16304 2511
= 17 7809
imp 16306 89
imp 16260 16307
imp 16308 89
imp 16309 89
all 16310
imp 16235 2693
imp 16312 89
imp 16313 89
imp 773 16314
imp 16315 89
imp 16316 89
all 16317
imp 16318 89
imp 16319 89
all 16320
imp 16321 89
imp 4399 7794
all 16323
all 16324
imp 16325 4418
imp 16326 89
imp 16327 89
imp 773 16328
imp 16329 89
imp 16330 89
all 16331
imp 16332 89
imp 16333 89
all 16334
imp 16335 89
imp 7419 2908
imp 16337 89
imp 16338 89
imp 773 16339
imp 16340 89
imp 16341 89
all 16342
imp 16343 89
imp 16344 89
all 16345
imp 16346 89
imp 16347 7846
imp 16348 89
imp 16349 89
all 16350
imp 16351 89
imp 16336 16352
spec 7876 127 7877
spec 16353 5 16354
mp 16322 16355 2511
= 11480 1
mp 16306 2511 2511
intro 16358
intro 16359
mp 16308 2511 16360
intro 16361
dne 16362
subst 1607 17 7809 16363 3320
= 11480 7844
imp 16249 6254
imp 16366 89
imp 16367 89
imp 773 16368
imp 16369 89
imp 16370 89
all 16371
imp 16372 89
imp 16373 89
all 16374
imp 16375 89
imp 7419 15274
imp 16377 89
imp 16378 89
imp 773 16379
imp 16380 89
imp 16381 89
all 16382
imp 16383 89
imp 16384 89
all 16385
imp 16386 89
imp 16347 1839
imp 16387 16388
imp 7446 7204
imp 16390 89
imp 16391 89
imp 773 16392
imp 16393 89
imp 16394 89
all 16395
imp 16396 89
imp 16397 89
all 16398
imp 16399 89
imp 7457 119
imp 16400 16401
all 16402
spec 16403 5 2511
spec 16389 1 16404
= 127 778
imp 16406 89
imp 16376 16407
mp 16376 2511 2511
intro 16409
intro 16410
mp 16408 2511 16411
intro 16412
dne 16413
mp 16376 16405 16414
mp 16260 2511 2511
intro 16416
intro 16417
mp 16308 2511 16418
intro 16419
dne 16420
mp 16260 16415 16421
refl 778
law 16423
subst 16365 5 1 16422 16424
subst 16357 7809 17 16364 16425
mp 16406 2511 2511
intro 16427
intro 16428
mp 16408 2511 16429
intro 16430
dne 16431
subst 3617 778 17 16426 16432
mp 15253 2511 16433
intro 16434
gen 16435
mp 16311 16356 16436
intro 16437
dne 16438
mp 37 2511 16439
intro 16440
gen 16441
mp 16232 16305 16442
intro 16443
dne 16444
intro 16445
intro 16446
gen 16447
gen 16448
intro 16449
gen 16450
mp 16172 16215 16451
gen 16452
mp 1096 16141 16453
intro 16454
imp 16232 89
= 127 7809
imp 16457 89
imp 16260 16458
imp 16459 89
imp 16460 89
all 16461
imp 16462 89
= 142 7844
imp 16464 89
imp 16347 16465
imp 16466 89
imp 16467 89
all 16468
imp 16469 89
spec 16468 1 2511
= 142 766
imp 16472 89
all 16473
imp 16474 89
imp 16475 89
imp 764 16476
imp 16477 89
= 542 2079
imp 16479 89
all 16480
imp 16481 89
imp 16482 89
imp 2078 16483
imp 16484 89
imp 15482 16485
imp 2152 16486
all 16487
all 16488
imp 16489 15518
imp 16490 89
imp 16491 89
imp 16478 16492
imp 16493 89
imp 16494 89
all 16495
imp 16496 89
spec 16258 17 2511
= 758 14185
imp 16499 89
all 16500
imp 16501 89
+ 14190 51
= 127 16503
imp 16504 89
all 16505
imp 16506 89
imp 16507 89
imp 16502 16508
imp 16509 89
= 1011 15541
imp 16511 89
all 16512
imp 16513 89
+ 15546 1009
= 394 16515
imp 16516 89
all 16517
imp 16518 89
imp 16519 89
imp 16514 16520
imp 16521 89
imp 844 16522
imp 1008 16523
all 16524
all 16525
imp 16526 15448
imp 16527 89
imp 16528 89
imp 16510 16529
imp 16530 89
spec 16495 5 2511
mp 16510 2511 2511
= 2074 15603
imp 16534 89
all 16535
imp 16536 89
+ 15608 2072
= 542 16538
imp 16539 89
all 16540
imp 16541 89
imp 16542 89
imp 16537 16543
imp 16544 89
imp 15599 16545
imp 15586 16546
= 7781 15638
imp 16548 89
all 16549
imp 16550 89
+ 15643 7779
= 549 16552
imp 16553 89
all 16554
imp 16555 89
imp 16556 89
imp 16551 16557
imp 16558 89
imp 558 16559
imp 4399 16560
all 16561
spec 16562 5 2511
spec 16547 1 16563
mp 1513 16564 15688
mp 844 16565 2511
intro 16566
intro 16567
gen 16568
gen 16569
mp 16526 2511 16570
mp 15447 16571 2511
intro 16572
mp 16528 16533 16573
intro 16574
mp 16531 16532 16575
intro 16576
mp 16497 16498 16577
intro 16578
mp 16260 2511 16579
= 936 15706
imp 16581 89
all 16582
imp 16583 89
+ 15711 934
= 127 16585
imp 16586 89
all 16587
imp 16588 89
imp 16589 89
imp 16584 16590
imp 16591 89
spec 15760 7809 15829
mp 15731 16593 2511
= 857 15733
imp 16595 89
all 16596
imp 16597 89
+ 15738 855
= 142 16599
imp 16600 89
all 16601
imp 16602 89
imp 16603 89
imp 16598 16604
imp 16605 89
imp 15870 16606
imp 15855 16607
imp 1513 16523
all 16609
spec 16610 142 2511
spec 16608 1 16611
mp 15851 16612 15894
mp 15447 16613 2511
mp 16592 16594 16614
mp 16457 16580 16615
intro 16616
mp 16460 16471 16617
intro 16618
mp 16470 2511 16619
intro 16620
gen 16621
mp 15449 15456 16622
intro 16623
dne 16624
intro 16625
mp 994 2511 15933
intro 16627
dne 16628
mp 992 16626 16629
intro 16630
mp 893 2511 2511
intro 16632
intro 16633
mp 994 2511 16634
intro 16635
dne 16636
mp 893 16631 16637
intro 16638
mp 995 2511 2511
intro 16640
intro 16641
mp 997 2511 16642
intro 16643
dne 16644
mp 995 16639 16645
intro 16646
mp 773 2511 2511
intro 16648
intro 16649
mp 997 2511 16650
intro 16651
dne 16652
mp 773 16647 16653
intro 16654
mp 998 16655 2511
mp 16463 2511 16656
intro 16657
gen 16658
mp 1000 2511 16659
intro 16660
dne 16661
mp 16456 2511 16662
intro 16663
gen 16664
mp 1003 2511 16665
intro 16666
dne 16667
intro 16668
gen 16669
gen 16670
gen 16671
mp 1066 16455 16672
intro 16673
= 5 51
= 17 51
spec 15992 51 16042
mp 964 16677 2511
mp 773 16678 2511
intro 16679
mp 966 2511 16049
intro 16681
dne 16682
mp 964 16680 16683
intro 16684
mp 952 2511 2511
intro 16686
intro 16687
mp 966 2511 16688
intro 16689
dne 16690
mp 952 16685 16691
intro 16692
mp 967 2511 2511
intro 16694
intro 16695
mp 969 2511 16696
intro 16697
dne 16698
mp 967 16693 16699
intro 16700
mp 969 2511 16650
intro 16702
dne 16703
mp 773 16701 16704
intro 16705
mp 970 16706 2511
mp 16676 2511 16707
intro 16708
gen 16709
mp 972 2511 16710
intro 16711
dne 16712
mp 16675 2511 16713
intro 16714
gen 16715
mp 975 2511 16716
intro 16717
dne 16718
intro 16719
gen 16720
gen 16721
mp 980 16674 16722
intro 16723
imp 1004 89
all 16725
imp 16726 89
imp 931 16727
all 16728
imp 976 89
all 16730
imp 16731 89
ind 931
spec 16730 51 2511
mp 812 16734 16136
intro 16735
mp 16732 16733 16736
imp 16166 89
all 16738
imp 16739 89
spec 16738 4918 2511
+ 5178 1
= 16742 1519
imp 16743 89
all 16744
imp 16745 89
+ 1524 5177
= 17 16747
imp 16748 89
all 16749
imp 16750 89
imp 16751 89
imp 16746 16752
imp 16753 89
imp 16754 89
imp 16144 16755
imp 16756 89
imp 16757 89
imp 773 16758
imp 16759 89
imp 16760 89
all 16761
imp 16762 89
imp 16763 89
all 16764
imp 16765 89
imp 1054 16766
s 11544
+ 16768 1
= 16769 899
imp 16770 89
all 16771
imp 16772 89
+ 904 11544
= 17 16774
imp 16775 89
all 16776
imp 16777 89
imp 16778 89
imp 16773 16779
imp 16780 89
imp 16781 89
imp 7606 16782
imp 16783 89
imp 16784 89
imp 773 16785
imp 16786 89
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
all 16791
imp 16792 89
imp 2101 16793
all 16794
spec 927 17 2511
spec 16795 5 16796
spec 16767 1 16797
mp 885 16798 2511
mp 924 16741 16799
intro 16800
mp 16740 2511 16801
intro 16802
gen 16803
mp 930 2511 16804
intro 16805
dne 16806
intro 16807
gen 16808
mp 16729 16737 16809
gen 16810
mp 933 16724 16811
intro 16812
+ 5553 1
= 16814 1519
imp 16815 89
all 16816
imp 16817 89
+ 1524 5486
= 17 16819
imp 16820 89
all 16821
imp 16822 89
imp 16823 89
imp 16818 16824
imp 16825 89
imp 16826 89
imp 16144 16827
imp 16828 89
imp 16829 89
imp 773 16830
imp 16831 89
imp 16832 89
all 16833
imp 16834 89
imp 16835 89
all 16836
imp 16837 89
s 2275
+ 16839 1
= 16840 2679
imp 16841 89
all 16842
imp 16843 89
+ 2684 2275
= 17 16845
imp 16846 89
all 16847
imp 16848 89
imp 16849 89
imp 16844 16850
imp 16851 89
imp 16852 89
imp 16235 16853
imp 16854 89
imp 16855 89
imp 773 16856
imp 16857 89
imp 16858 89
all 16859
imp 16860 89
imp 16861 89
all 16862
imp 16863 89
imp 16852 13983
imp 16865 89
imp 16866 89
all 16867
imp 16868 89
imp 16869 89
all 16870
spec 14003 1955 14028
s 5477
+ 16873 1
= 16874 4404
imp 16875 89
all 16876
imp 16877 89
+ 4409 5477
= 17 16879
imp 16880 89
all 16881
imp 16882 89
imp 16883 89
imp 16878 16884
imp 16885 89
imp 16886 89
imp 16325 16887
imp 16888 89
imp 16889 89
imp 773 16890
imp 16891 89
imp 16892 89
all 16893
imp 16894 89
imp 16895 89
all 16896
imp 16897 89
imp 4489 7032
all 16899
all 16900
* 549 820
s 16902
+ 16903 1
= 16904 4494
imp 16905 89
all 16906
imp 16907 89
+ 4499 16902
= 17 16909
imp 16910 89
all 16911
imp 16912 89
imp 16913 89
imp 16908 16914
imp 16915 89
imp 16916 89
imp 16901 16917
imp 16918 89
imp 16919 89
imp 773 16920
imp 16921 89
imp 16922 89
all 16923
imp 16924 89
imp 16925 89
all 16926
imp 16927 89
= 127 766
imp 16929 89
all 16930
imp 16931 89
imp 16932 89
imp 764 16933
imp 16934 89
= 394 7786
imp 16936 89
all 16937
imp 16938 89
imp 16939 89
imp 7785 16940
imp 16941 89
imp 14115 16942
imp 4399 16943
all 16944
all 16945
= 127 16879
imp 16947 89
all 16948
imp 16949 89
imp 16950 89
imp 16878 16951
imp 16952 89
imp 16953 89
imp 16946 16954
imp 16955 89
imp 16956 89
imp 16935 16957
imp 16958 89
imp 16959 89
all 16960
imp 16961 89
spec 16926 5 2511
spec 16960 1 2511
= 758 14157
imp 16965 89
all 16966
imp 16967 89
+ 14162 51
= 142 16969
imp 16970 89
all 16971
imp 16972 89
imp 16973 89
imp 16968 16974
imp 16975 89
spec 14200 51 14201
mp 5092 16977 14203
mp 16976 16978 2511
mp 773 2511 16979
= 2074 14210
imp 16981 89
all 16982
imp 16983 89
+ 14215 2072
= 542 16985
imp 16986 89
all 16987
imp 16988 89
imp 16989 89
imp 16984 16990
imp 16991 89
spec 14264 11862 14268
mp 14228 16993 14277
= 7781 14234
imp 16995 89
all 16996
imp 16997 89
+ 14239 7779
= 549 16999
imp 17000 89
all 17001
imp 17002 89
imp 17003 89
imp 16998 17004
imp 17005 89
imp 14309 17006
imp 10509 17007
= 7019 14333
imp 17009 89
all 17010
imp 17011 89
+ 14338 7017
= 720 17013
imp 17014 89
all 17015
imp 17016 89
imp 17017 89
imp 17012 17018
imp 17019 89
imp 729 17020
imp 2875 17021
all 17022
spec 17023 5 2511
spec 17008 1 17024
mp 2152 17025 2511
mp 13978 17026 14532
mp 16992 16994 17027
intro 17028
mp 2152 17029 14571
mp 2086 2511 17030
intro 17031
* 17 2755
s 17033
+ 17034 1
= 17035 14578
imp 17036 89
all 17037
imp 17038 89
+ 14583 17033
= 394 17040
imp 17041 89
all 17042
imp 17043 89
imp 17044 89
imp 17039 17045
imp 17046 89
= 7781 14615
imp 17048 89
all 17049
imp 17050 89
+ 14620 7779
= 394 17052
imp 17053 89
all 17054
imp 17055 89
imp 17056 89
imp 17051 17057
imp 17058 89
subst 17059 542 1 14833 2511
subst 17047 549 5 14610 17060
mp 2086 2511 17061
intro 17062
mp 14208 17032 17063
intro 17064
dne 17065
intro 17066
intro 17067
gen 17068
gen 17069
mp 16235 2511 17070
mp 16852 17071 2511
intro 17072
mp 16855 16980 17073
intro 17074
mp 16858 16964 17075
intro 17076
mp 16962 16963 17077
intro 17078
intro 17079
mp 16865 2511 14866
intro 17081
dne 17082
mp 13982 17080 17083
intro 17084
mp 16852 2511 2511
intro 17086
intro 17087
mp 16865 2511 17088
intro 17089
dne 17090
mp 16852 17085 17091
intro 17092
mp 16866 17093 2511
mp 16928 2511 17094
intro 17095
gen 17096
mp 16868 2511 17097
intro 17098
dne 17099
mp 16898 2511 17100
intro 17101
gen 17102
mp 16871 16872 17103
intro 17104
dne 17105
intro 17106
mp 875 2511 14896
intro 17108
dne 17109
mp 709 17107 17110
intro 17111
mp 873 2511 2511
intro 17113
intro 17114
mp 875 2511 17115
intro 17116
dne 17117
mp 873 17112 17118
intro 17119
mp 876 2511 2511
intro 17121
intro 17122
mp 878 2511 17123
intro 17124
dne 17125
mp 876 17120 17126
intro 17127
mp 878 2511 16650
intro 17129
dne 17130
mp 773 17128 17131
intro 17132
mp 879 17133 2511
mp 16864 2511 17134
intro 17135
gen 17136
mp 881 2511 17137
intro 17138
dne 17139
mp 16838 2511 17140
intro 17141
gen 17142
mp 884 2511 17143
intro 17144
dne 17145
intro 17146
gen 17147
gen 17148
gen 17149
mp 928 16813 17150
intro 17151
* 313 549
s 17153
= 7 17154
imp 17155 89
all 17156
imp 17157 89
* 1 17154
+ 17159 5
= 720 17160
imp 17161 89
all 17162
imp 17163 89
imp 17164 89
imp 17158 17165
imp 17166 89
imp 17167 89
all 17168
imp 829 89
all 17170
imp 17171 89
= 2755 348
imp 17173 89
all 17174
imp 17175 89
imp 17176 89
imp 337 17177
imp 17178 89
imp 17179 89
all 17180
imp 17181 89
all 17182
spec 365 542 2511
spec 17183 394 17184
spec 17172 5 17185
= 184 17154
imp 17187 89
all 17188
imp 17189 89
+ 17159 17
= 720 17191
imp 17192 89
all 17193
imp 17194 89
imp 17195 89
imp 17190 17196
imp 17197 89
* 591 720
s 17199
= 7 17200
imp 17201 89
all 17202
imp 17203 89
* 1 17200
+ 17205 5
= 820 17206
imp 17207 89
all 17208
imp 17209 89
imp 17210 89
imp 17204 17211
imp 17212 89
* 591 542
s 17214
= 184 17215
imp 17216 89
all 17217
imp 17218 89
* 1 17215
+ 17220 17
= 549 17221
imp 17222 89
all 17223
imp 17224 89
imp 17225 89
imp 17219 17226
imp 17227 89
= 7 17215
imp 17229 89
all 17230
imp 17231 89
+ 17220 5
= 549 17233
imp 17234 89
all 17235
imp 17236 89
imp 17237 89
imp 17232 17238
imp 17239 89
imp 17240 119
imp 17228 17241
s 5255
= 184 17243
imp 17244 89
all 17245
imp 17246 89
* 1 17243
+ 17248 17
= 720 17249
imp 17250 89
all 17251
imp 17252 89
imp 17253 89
imp 17247 17254
imp 17255 89
= 7 17243
imp 17257 89
all 17258
imp 17259 89
+ 17248 5
= 720 17261
imp 17262 89
all 17263
imp 17264 89
imp 17265 89
imp 17260 17266
imp 17267 89
imp 17268 119
imp 17256 17269
all 17270
* 313 720
s 17272
= 184 17273
imp 17274 89
all 17275
imp 17276 89
* 1 17273
+ 17278 17
= 820 17279
imp 17280 89
all 17281
imp 17282 89
imp 17283 89
imp 17277 17284
imp 17285 89
= 7 17273
imp 17287 89
all 17288
imp 17289 89
+ 17278 5
= 820 17291
imp 17292 89
all 17293
imp 17294 89
imp 17295 89
imp 17290 17296
imp 17297 89
imp 17298 119
imp 17286 17299
all 17300
all 17301
= 2755 492
imp 17303 89
all 17304
imp 17305 89
imp 17306 89
imp 490 17307
imp 17308 89
= 2755 647
imp 17310 89
all 17311
imp 17312 89
imp 17313 89
imp 646 17314
imp 17315 89
imp 17316 119
imp 17309 17317
all 17318
all 17319
all 17320
spec 660 394 2511
spec 17321 142 17322
spec 17302 17 17323
spec 17271 1 17324
spec 17242 5 17325
= 695 142
imp 17327 89
all 17328
imp 17329 89
= 592 394
imp 17331 89
all 17332
imp 17333 89
imp 17213 17240
imp 17334 17335
imp 713 14400
all 17337
spec 17338 17 2511
spec 17336 1 17339
mp 17330 17340 2511
mp 17167 17341 2511
mp 15599 17326 17342
mp 15802 17343 2511
subst 17213 1 5 17344 2511
mp 17198 2511 17345
intro 17346
gen 17347
mp 17169 17186 17348
intro 17349
dne 17350
intro 17351
intro 17352
intro 17353
gen 17354
gen 17355
gen 17356
gen 17357
gen 17358
gen 17359
gen 17360
mp 854 17152 17361
intro 17362
= 51 766
imp 17364 89
all 17365
imp 17366 89
imp 17367 89
imp 764 17368
imp 17369 89
= 51 348
imp 17371 89
all 17372
imp 17373 89
imp 17374 89
imp 337 17375
imp 17376 89
s 7952
+ 17378 1
= 17379 783
imp 17380 89
all 17381
imp 17382 89
+ 788 7952
= 51 17384
imp 17385 89
all 17386
imp 17387 89
imp 17388 89
imp 17383 17389
imp 17390 89
imp 17377 17391
imp 777 17392
all 17393
all 17394
imp 17370 89
imp 17395 17396
imp 17397 89
imp 17398 89
imp 17370 17399
imp 17400 89
imp 17401 89
all 17402
imp 17403 89
spec 810 51 2511
* 51 51
s 17406
= 758 17407
imp 17408 89
all 17409
imp 17410 89
* 1 17407
+ 17412 51
= 51 17413
imp 17414 89
all 17415
imp 17416 89
imp 17417 89
imp 17411 17418
imp 17419 89
* 183 51
s 17421
= 7 17422
imp 17423 89
all 17424
imp 17425 89
* 1 17422
+ 17427 5
= 51 17428
imp 17429 89
all 17430
imp 17431 89
imp 17432 89
imp 17426 17433
imp 17434 89
s 5424
+ 17436 1
* 781 51
s 17438
= 17437 17439
imp 17440 89
all 17441
imp 17442 89
* 1 17439
+ 17444 5424
= 51 17445
imp 17446 89
all 17447
imp 17448 89
imp 17449 89
imp 17443 17450
imp 17451 89
imp 17435 17452
imp 777 17453
all 17454
all 17455
imp 17420 89
imp 17456 17457
imp 17458 89
imp 17459 89
imp 17420 17460
imp 17461 89
spec 17402 51 2511
+ 757 0
= 17464 17407
spec 17409 0 2511
= 17464 1
= 1 17407
= 17407 1
= 17407 208
spec 56 51 2511
refl 17407
law 17472
subst 17470 17406 51 17471 17473
subst 17469 757 3073 3096 17474
subst 17468 17407 3073 17475 17473
= 17464 5456
refl 17464
law 17478
subst 17477 757 3073 3096 17479
subst 17467 3193 3073 3197 17480
subst 17467 3073 17407 17476 17481
mp 17465 17466 17482
intro 17483
mp 17411 2511 17484
* 0 17407
+ 17486 51
= 51 17487
spec 17415 0 2511
= 1 17487
= 17487 1
+ 0 51
spec 3 51 2511
= 17487 3214
= 17486 1
* 0 3073
spec 49 3073 2511
= 17486 48
refl 17486
law 17499
subst 17498 17407 3073 17475 17500
subst 17495 17496 0 17497 17501
refl 17487
law 17503
subst 17494 17486 0 17502 17504
subst 17491 17492 51 17493 17505
subst 17490 17487 51 17506 17504
mp 17488 17489 17507
intro 17508
mp 17417 17485 17509
intro 17510
mp 17420 2511 17511
mp 17456 2511 13929
mp 17420 17513 17511
intro 17514
mp 17459 17512 17515
intro 17516
mp 17462 17463 17517
intro 17518
mp 17404 17405 17519
intro 17520
gen 17521
mp 813 17363 17522
intro 17523
= 128 142
imp 17525 89
all 17526
imp 17527 89
imp 17528 402
imp 147 206
imp 17530 89
imp 17529 17531
imp 17532 89
imp 17533 89
all 17534
imp 17535 89
spec 17534 1 2511
mp 747 2511 12929
mp 132 2511 2511
intro 17539
dne 17540
intro 17541
mp 748 17538 17542
intro 17543
mp 751 17537 17544
intro 17545
mp 17536 2511 17546
intro 17547
gen 17548
mp 218 12588 17549
intro 17550
dne 17551
mp 754 2511 17552
intro 17553
= 5456 5
imp 219 17555
imp 123 10962
imp 17557 89
imp 17556 17558
imp 17559 89
spec 752 0 2511
= 3050 1
spec 228 5 12939
mp 219 17563 2511
mp 123 17564 2511
subst 17562 1 5 17565 5460
intro 17566
mp 17556 2511 17567
mp 17557 17568 10978
intro 17569
mp 17560 17561 17570
intro 17571
mp 754 2511 17572
intro 17573
mp 215 17554 17574
intro 17575
dne 17576
gen 17577
gen 17578
mp 756 17524 17579
intro 17580
imp 393 298
imp 259 17582
all 17583
+ 394 17
+ 17585 1
= 17586 5
imp 17587 89
all 17588
imp 17589 89
imp 17590 89
imp 17584 17591
imp 17592 89
imp 17593 89
imp 259 17594
imp 17595 89
imp 17596 89
all 17597
+ 5628 1
= 17599 5
imp 17600 89
all 17601
imp 17602 89
imp 17603 89
imp 301 17604
imp 17605 89
imp 17606 89
imp 259 17607
imp 17608 89
imp 17609 89
all 17610
imp 17611 89
spec 311 128 2511
spec 17612 5 17613
imp 829 355
imp 1008 17615
all 17616
all 17617
imp 17618 89
imp 1078 17619
imp 17620 89
imp 17621 89
all 17622
imp 17623 89
imp 17624 89
all 17625
imp 17626 89
imp 729 680
imp 713 17628
all 17629
all 17630
imp 17631 89
all 17632
imp 2534 89
all 17634
imp 17635 89
imp 17636 298
imp 259 17637
all 17638
imp 829 680
imp 1008 17640
all 17641
all 17642
imp 17643 89
all 17644
imp 17645 89
imp 3601 17646
imp 17639 17647
imp 259 17648
imp 14399 680
imp 541 17650
all 17651
all 17652
imp 17653 89
all 17654
imp 17655 89
imp 3723 17656
imp 301 17657
imp 259 17658
all 17659
= 2876 551
imp 17661 89
all 17662
imp 17663 89
imp 17664 89
imp 548 17665
imp 17666 89
imp 17667 680
imp 541 17668
all 17669
all 17670
imp 17671 89
all 17672
imp 17673 89
imp 15681 17674
imp 301 17675
imp 259 17676
all 17677
all 17678
spec 693 142 2511
spec 17679 127 17680
spec 17660 17 17681
spec 17649 1 17682
mp 259 17683 2511
mp 17584 17684 2511
= 2519 17585
imp 17686 89
all 17687
imp 17688 89
= 2536 5628
imp 17690 89
all 17691
imp 17692 89
imp 17603 3601
imp 17693 17694
= 3122 17
imp 17696 89
all 17697
imp 17698 89
imp 123 3723
imp 17699 17700
all 17701
spec 140 142 2511
spec 17702 6473 17703
spec 17695 1 17704
= 6473 6473
spec 17687 5 2511
refl 6473
law 17708
mp 17706 17707 17709
intro 17710
mp 17689 17705 17711
mp 17590 17712 2511
mp 3464 17685 17713
imp 14399 355
imp 2152 17715
all 17716
all 17717
imp 17718 89
imp 2403 17719
imp 17720 89
imp 17721 89
all 17722
imp 17723 89
imp 17724 89
all 17725
imp 17726 89
* 593 127
s 17728
= 592 17729
imp 17730 89
all 17731
imp 17732 89
* 1 17729
+ 17734 142
= 5 17735
imp 17736 89
all 17737
imp 17738 89
imp 17739 89
imp 17733 17740
imp 17741 89
= 142 13971
imp 17743 89
all 17744
imp 17745 89
imp 17746 89
imp 13969 17747
imp 17748 89
= 127 13971
imp 17750 89
all 17751
imp 17752 89
imp 17753 89
imp 13969 17754
imp 17755 89
imp 17749 17756
imp 1008 17757
all 17758
all 17759
imp 17760 89
imp 17742 17761
imp 17762 89
imp 17763 89
all 17764
imp 17636 446
imp 259 17766
all 17767
imp 10695 527
imp 259 17769
all 17770
* 886 142
s 17772
= 184 17773
imp 17774 89
all 17775
imp 17776 89
* 1 17773
+ 17778 17
= 5 17779
imp 17780 89
all 17781
imp 17782 89
imp 17783 89
imp 17777 17784
imp 17785 89
= 394 551
imp 17787 89
all 17788
imp 17789 89
imp 17790 89
imp 548 17791
imp 17792 89
imp 17793 565
imp 2152 17794
all 17795
all 17796
imp 17797 89
imp 17786 17798
imp 17799 89
imp 17800 89
all 17801
imp 17802 89
imp 294 17803
imp 17771 17804
imp 523 17805
imp 294 398
imp 259 17807
all 17808
= 5 15795
imp 17810 89
all 17811
imp 17812 89
imp 17813 89
imp 15794 17814
imp 17815 89
= 542 722
imp 17817 89
all 17818
imp 17819 89
imp 17820 89
imp 719 17821
imp 17822 89
= 127 722
imp 17824 89
all 17825
imp 17826 89
imp 17827 89
imp 719 17828
imp 17829 89
imp 17823 17830
imp 541 17831
all 17832
all 17833
imp 17834 89
imp 17816 17835
imp 17836 89
imp 17837 89
all 17838
imp 17839 89
imp 393 17840
imp 17809 17841
imp 389 17842
all 17843
spec 581 1 2511
spec 580 5 17845
spec 17844 127 17846
spec 17806 17 17847
mp 255 17848 2511
mp 17768 17849 2511
= 17599 17
imp 17851 89
all 17852
imp 17853 89
= 128 5628
imp 17855 89
all 17856
imp 17857 89
= 143 5631
imp 17859 89
all 17860
imp 17861 89
+ 5631 1
= 17863 5
imp 17864 89
all 17865
imp 17866 89
imp 17867 665
imp 17862 17868
spec 13693 17585 13694
spec 17869 5 17870
+ 17 394
= 17872 17585
spec 17856 394 2511
spec 5435 394 5436
mp 17873 17874 17875
intro 17876
mp 17858 17871 17877
mp 17854 17878 2511
mp 132 17850 17879
imp 14422 355
imp 2754 17881
all 17882
all 17883
imp 17884 89
imp 3988 17885
imp 17886 89
imp 17887 89
all 17888
imp 17889 89
imp 17890 89
all 17891
imp 17892 89
spec 17891 1 2511
imp 829 17756
imp 1008 17895
all 17896
all 17897
imp 17898 89
imp 17742 17899
imp 17900 89
spec 17722 17 2511
mp 17742 2511 2511
= 394 14302
imp 17904 89
all 17905
imp 17906 89
imp 17907 89
imp 14300 17908
imp 17909 89
= 142 14302
imp 17911 89
all 17912
imp 17913 89
imp 17914 89
imp 14300 17915
imp 17916 89
imp 17910 17917
imp 10484 17918
= 394 722
imp 17920 89
all 17921
imp 17922 89
imp 17923 89
imp 719 17924
imp 17925 89
imp 17823 17926
imp 2754 17927
all 17928
spec 17929 5 2511
spec 17919 1 17930
mp 1008 17931 2511
* 313 820
s 17933
= 7 17934
imp 17935 89
all 17936
imp 17937 89
* 1 17934
+ 17939 5
= 2755 17940
imp 17941 89
all 17942
imp 17943 89
imp 17944 89
imp 17938 17945
imp 17946 89
imp 17947 17910
imp 10484 17948
imp 14422 17823
imp 2754 17950
all 17951
spec 17952 5 2511
spec 17949 1 17953
mp 1008 17954 2511
mp 829 17955 2511
mp 17749 17932 17956
intro 17957
intro 17958
gen 17959
gen 17960
mp 17898 17903 17961
intro 17962
mp 17901 17902 17963
intro 17964
mp 17724 17894 17965
intro 17966
intro 17967
mp 17760 2511 2511
intro 17969
intro 17970
mp 17762 2511 17971
intro 17972
dne 17973
mp 17760 17968 17974
intro 17975
intro 17903
intro 17977
mp 17762 2511 17978
intro 17979
dne 17980
mp 17742 17976 17981
intro 17982
mp 17763 17983 2511
mp 17893 2511 17984
intro 17985
gen 17986
mp 17765 17880 17987
intro 17988
dne 17989
mp 17727 2511 17990
intro 17991
gen 17992
mp 17633 17714 17993
intro 17994
dne 17995
intro 17996
mp 17590 2511 2511
intro 17998
intro 17999
mp 17592 2511 18000
intro 18001
dne 18002
mp 17590 17997 18003
intro 18004
mp 17584 2511 2511
intro 18006
intro 18007
mp 17592 2511 18008
intro 18009
dne 18010
mp 17584 18005 18011
intro 18012
mp 17593 2511 2511
intro 18014
intro 18015
mp 17595 2511 18016
intro 18017
dne 18018
mp 17593 18013 18019
intro 18020
mp 259 2511 2511
intro 18022
intro 18023
mp 17595 2511 18024
intro 18025
dne 18026
mp 259 18021 18027
intro 18028
mp 17596 18029 2511
mp 17627 2511 18030
intro 18031
gen 18032
mp 17598 17614 18033
intro 18034
dne 18035
gen 18036
gen 18037
gen 18038
gen 18039
mp 746 17581 18040
intro 18041
imp 729 17756
imp 1882 18043
all 18044
all 18045
imp 18046 89
all 18047
imp 18048 89
imp 294 18049
all 18050
spec 18050 5 2511
mp 9659 18052 9685
intro 18053
= 184 591
imp 18055 89
all 18056
imp 18057 89
imp 18058 18043
all 18059
all 18060
imp 18061 89
all 18062
imp 18063 89
imp 453 18064
imp 18050 18065
all 18066
imp 777 681
all 18068
all 18069
imp 18070 89
all 18071
imp 18072 89
imp 13903 18073
ind 18050
imp 13978 13744
imp 777 18076
all 18077
all 18078
spec 18071 0 2511
mp 18079 18080 13929
intro 18081
intro 18082
mp 18074 18075 18083
mp 294 2511 2511
= 184 593
imp 18086 89
all 18087
imp 18088 89
imp 829 565
imp 18089 18090
all 18091
all 18092
imp 18093 89
all 18094
imp 18095 89
imp 14309 89
all 18097
imp 729 89
all 18099
imp 18100 89
= 820 348
imp 18102 89
all 18103
imp 18104 89
imp 18105 89
imp 337 18106
imp 18107 89
imp 18108 89
all 18109
imp 18110 89
all 18111
spec 365 394 2511
spec 18112 142 18113
spec 18101 5 18114
imp 14399 17830
imp 890 18116
all 18117
all 18118
imp 18119 89
all 18120
imp 18121 89
= 184 5396
imp 18123 89
all 18124
imp 18125 89
* 1 5396
+ 18127 17
= 5 18128
imp 18129 89
all 18130
imp 18131 89
imp 18132 89
imp 18126 18133
imp 18134 89
imp 17926 17830
imp 713 18136
all 18137
all 18138
imp 18139 89
imp 18135 18140
imp 18141 89
imp 18142 89
all 18143
imp 17636 1347
imp 259 18145
all 18146
* 593 542
s 18148
= 184 18149
imp 18150 89
all 18151
imp 18152 89
* 1 18149
+ 18154 17
= 5 18155
imp 18156 89
all 18157
imp 18158 89
imp 18159 89
imp 18153 18160
imp 18161 89
= 542 822
imp 18163 89
all 18164
imp 18165 89
imp 18166 89
imp 819 18167
imp 18168 89
= 127 822
imp 18170 89
all 18171
imp 18172 89
imp 18173 89
imp 819 18174
imp 18175 89
imp 18169 18176
imp 1008 18177
all 18178
all 18179
imp 18180 89
imp 18162 18181
imp 18182 89
imp 18183 89
all 18184
imp 18185 89
imp 17636 18186
imp 18147 18187
imp 3410 18188
imp 294 1147
imp 259 18190
all 18191
= 5 17191
imp 18193 89
all 18194
imp 18195 89
imp 18196 89
imp 17190 18197
imp 18198 89
= 549 14392
imp 18200 89
all 18201
imp 18202 89
imp 18203 89
imp 14390 18204
imp 18205 89
= 127 14392
imp 18207 89
all 18208
imp 18209 89
imp 18210 89
imp 14390 18211
imp 18212 89
imp 18206 18213
imp 541 18214
all 18215
all 18216
imp 18217 89
imp 18199 18218
imp 18219 89
imp 18220 89
all 18221
imp 18222 89
imp 10695 18223
imp 18192 18224
imp 3545 18225
all 18226
= 720 551
imp 18228 89
all 18229
imp 18230 89
imp 18231 89
imp 548 18232
imp 18233 89
imp 18234 565
imp 541 18235
all 18236
all 18237
imp 18238 89
imp 537 18239
imp 18240 89
imp 18241 89
all 18242
imp 18243 89
imp 294 18244
imp 530 18245
imp 523 18246
all 18247
all 18248
spec 581 5 2511
spec 18249 127 18250
spec 18227 17 18251
spec 18189 1 18252
mp 389 18253 2511
imp 3136 89
all 18255
imp 18256 89
imp 18257 1347
imp 259 18258
spec 18259 1 2511
mp 259 18260 2511
= 143 542
imp 18262 89
all 18263
imp 18264 89
imp 3464 123
imp 9764 18266
spec 140 1 2511
spec 139 127 18268
spec 18267 394 18269
mp 393 18270 2511
mp 18265 18271 2511
mp 10695 18261 18272
intro 18273
intro 18274
gen 18275
mp 401 18254 18276
= 3122 142
imp 18278 89
all 18279
imp 18280 89
imp 15681 123
imp 3135 18282
spec 139 542 18268
spec 18283 127 18284
* 591 549
s 18286
= 7 18287
imp 18288 89
all 18289
imp 18290 89
* 1 18287
+ 18292 5
= 720 18293
imp 18294 89
all 18295
imp 18296 89
imp 18297 89
imp 18291 18298
imp 18299 89
= 8 720
imp 18301 89
all 18302
imp 18303 89
imp 18300 18304
= 8 820
imp 18306 89
all 18307
imp 18308 89
imp 829 18309
all 18310
= 8 2755
imp 18312 89
all 18313
imp 18314 89
imp 17179 18315
all 18316
all 18317
spec 586 542 2511
spec 18318 394 18319
spec 18311 17 18320
spec 18305 1 18321
mp 14309 18322 2511
mp 18257 18285 18323
mp 18281 18324 2511
mp 393 18277 18325
imp 14422 18176
imp 1513 18327
all 18328
all 18329
imp 18330 89
all 18331
imp 18332 89
spec 18331 1 2511
= 5 394
imp 18335 89
= 695 549
imp 18337 89
all 18338
imp 18339 89
= 542 17291
imp 18341 89
all 18342
imp 18343 89
imp 18344 89
imp 17290 18345
imp 18346 89
= 142 17291
imp 18348 89
all 18349
imp 18350 89
imp 18351 89
imp 17290 18352
imp 18353 89
imp 18347 18354
imp 18340 18355
= 394 14392
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
imp 14390 18361
imp 18362 89
imp 18206 18363
imp 2152 18364
all 18365
spec 18366 5 2511
spec 18356 1 18367
mp 713 18368 2511
* 313 2755
s 18370
= 7 18371
imp 18372 89
all 18373
imp 18374 89
* 1 18371
+ 18376 5
= 2876 18377
imp 18378 89
all 18379
imp 18380 89
imp 18381 89
imp 18375 18382
imp 18383 89
imp 18384 18347
imp 18340 18385
imp 14446 18206
imp 2152 18387
all 18388
spec 18389 5 2511
spec 18386 1 18390
mp 713 18391 2511
mp 14399 18392 2511
mp 17926 18369 18393
intro 18394
spec 14559 394 14560
spec 14566 394 14567
mp 890 18397 2511
mp 2533 18396 18398
mp 18336 18399 2511
mp 713 18395 18400
mp 17830 2511 18401
intro 18402
* 6 720
s 18404
= 184 18405
imp 18406 89
all 18407
imp 18408 89
* 1 18405
+ 18410 17
= 142 18411
imp 18412 89
all 18413
imp 18414 89
imp 18415 89
imp 18409 18416
imp 18417 89
subst 1627 5 394 2511 6359
* 886 820
s 18420
= 7 18421
imp 18422 89
all 18423
imp 18424 89
* 1 18421
+ 18426 5
= 2755 18427
imp 18428 89
all 18429
imp 18430 89
imp 18431 89
imp 18425 18432
imp 18433 89
* 1509 720
s 18435
= 7 18436
imp 18437 89
all 18438
imp 18439 89
* 1 18436
+ 18441 5
= 142 18442
imp 18443 89
all 18444
imp 18445 89
imp 18446 89
imp 18440 18447
imp 18448 89
= 592 18421
imp 18450 89
all 18451
imp 18452 89
+ 18426 142
= 2755 18454
imp 18455 89
all 18456
imp 18457 89
imp 18458 89
imp 18453 18459
imp 18460 89
* 1509 2755
s 18462
= 2391 18463
imp 18464 89
all 18465
imp 18466 89
* 1 18463
+ 18468 394
= 2876 18469
imp 18470 89
all 18471
imp 18472 89
imp 18473 89
imp 18467 18474
imp 18475 89
= 7 18463
imp 18477 89
all 18478
imp 18479 89
+ 18468 5
= 2876 18481
imp 18482 89
all 18483
imp 18484 89
imp 18485 89
imp 18480 18486
imp 18487 89
imp 18488 3617
imp 18476 18489
* 2669 2876
s 18491
= 184 18492
imp 18493 89
all 18494
imp 18495 89
* 1 18492
+ 18497 17
= 3625 18498
imp 18499 89
all 18500
imp 18501 89
imp 18502 89
imp 18496 18503
imp 18504 89
= 7 18492
imp 18506 89
all 18507
imp 18508 89
+ 18497 5
= 3625 18510
imp 18511 89
all 18512
imp 18513 89
imp 18514 89
imp 18509 18515
imp 18516 89
imp 18517 119
imp 18505 18518
all 18519
* 313 3625
s 18521
= 184 18522
imp 18523 89
all 18524
imp 18525 89
* 1 18522
+ 18527 17
= 3756 18528
imp 18529 89
all 18530
imp 18531 89
imp 18532 89
imp 18526 18533
imp 18534 89
= 7 18522
imp 18536 89
all 18537
imp 18538 89
+ 18527 5
= 3756 18540
imp 18541 89
all 18542
imp 18543 89
imp 18544 89
imp 18539 18545
imp 18546 89
imp 18547 119
imp 18535 18548
all 18549
all 18550
= 3890 492
imp 18552 89
all 18553
imp 18554 89
imp 18555 89
imp 490 18556
imp 18557 89
= 3890 647
imp 18559 89
all 18560
imp 18561 89
imp 18562 89
imp 646 18563
imp 18564 89
imp 18565 119
imp 18558 18566
all 18567
all 18568
all 18569
spec 660 820 2511
spec 18570 720 18571
spec 18551 394 18572
spec 18520 127 18573
spec 18490 1 18574
mp 18461 18575 2511
mp 18434 18576 2511
subst 18449 127 1 18577 2511
intro 18578
* 6 2755
s 18580
= 184 18581
imp 18582 89
all 18583
imp 18584 89
* 1 18581
+ 18586 17
= 2876 18587
imp 18588 89
all 18589
imp 18590 89
imp 18591 89
imp 18585 18592
imp 18593 89
refl 394
law 18595
subst 10274 394 5 18419 18596
subst 18594 5 394 18597 2511
mp 18434 18579 18598
subst 18418 394 5 18419 18599
mp 17830 2511 18600
intro 18601
mp 18336 18403 18602
intro 18603
dne 18604
intro 18605
intro 18606
gen 18607
gen 18608
mp 18119 18334 18609
intro 18610
intro 18611
mp 18139 2511 2511
intro 18613
intro 18614
mp 18141 2511 18615
intro 18616
dne 18617
mp 18139 18612 18618
intro 18619
mp 18135 2511 2511
intro 18621
intro 18622
mp 18141 2511 18623
intro 18624
dne 18625
mp 18135 18620 18626
intro 18627
mp 18142 18628 2511
mp 18333 2511 18629
intro 18630
gen 18631
mp 18144 18326 18632
intro 18633
dne 18634
mp 18122 2511 18635
intro 18636
gen 18637
mp 18098 18115 18638
intro 18639
dne 18640
mp 18096 2511 18641
intro 18642
gen 18643
mp 18048 18085 18644
intro 18645
dne 18646
intro 18647
= 25 183
imp 18649 89
all 18650
imp 18651 89
imp 201 123
imp 18652 18653
spec 139 208 18268
spec 18654 17 18655
spec 117 1 2511
mp 117 18656 18657
mp 453 18658 2511
mp 294 18648 18659
intro 18660
intro 18661
gen 18662
mp 18067 18084 18663
mp 18051 18054 18664
intro 18665
intro 18666
intro 18667
gen 18668
gen 18669
gen 18670
gen 18671
mp 694 18042 18672
intro 18673
+ 500 5
= 18675 394
imp 18676 89
all 18677
imp 18678 89
imp 18679 89
imp 646 18680
imp 18681 89
+ 500 17
= 18683 394
imp 18684 89
all 18685
imp 18686 89
imp 18687 89
imp 490 18688
imp 18689 89
= 695 5396
imp 18691 89
all 18692
imp 18693 89
* 5396 1
+ 18695 127
= 18696 542
imp 18697 89
all 18698
imp 18699 89
imp 18700 89
imp 18694 18701
imp 18702 89
= 7 5396
imp 18704 89
all 18705
imp 18706 89
+ 18695 5
= 18708 542
imp 18709 89
all 18710
imp 18711 89
imp 18712 89
imp 18707 18713
imp 18714 89
imp 18715 1839
imp 18703 18716
* 18149 1
+ 18718 17
= 18719 549
imp 18720 89
all 18721
imp 18722 89
imp 18723 89
imp 18153 18724
imp 18725 89
= 7 18149
imp 18727 89
all 18728
imp 18729 89
+ 18718 5
= 18731 549
imp 18732 89
all 18733
imp 18734 89
imp 18735 89
imp 18730 18736
imp 18737 89
imp 18738 119
imp 18726 18739
all 18740
= 617 720
imp 18742 89
all 18743
imp 18744 89
imp 18745 89
imp 616 18746
imp 18747 89
= 319 720
imp 18749 89
all 18750
imp 18751 89
imp 18752 89
imp 317 18753
imp 18754 89
imp 18755 119
imp 18748 18756
all 18757
all 18758
spec 636 142 2511
spec 18759 332 18760
spec 18741 5 18761
spec 18717 1 18762
+ 18127 5
= 542 18764
imp 18765 89
all 18766
imp 18767 89
imp 18768 89
imp 18707 18769
imp 18770 89
imp 18771 18715
* 544 1
+ 18773 5
= 18774 549
imp 18775 89
all 18776
imp 18777 89
imp 18778 89
imp 548 18779
imp 18780 89
imp 558 18781
all 18782
= 720 348
imp 18784 89
all 18785
imp 18786 89
imp 18787 89
imp 337 18788
imp 18789 89
= 339 720
imp 18791 89
all 18792
imp 18793 89
imp 18794 89
imp 337 18795
imp 18796 89
imp 18790 18797
all 18798
all 18799
spec 641 142 2511
spec 18800 127 18801
spec 18783 17 18802
spec 18772 5 18803
mp 499 18804 2511
mp 18690 18763 18805
spec 18772 1 18803
mp 654 18807 2511
mp 18682 18806 18808
intro 18809
intro 18810
gen 18811
gen 18812
gen 18813
gen 18814
gen 18815
mp 661 18674 18816
intro 18817
mp 337 2511 2511
intro 18819
intro 18820
mp 354 2511 18821
intro 18822
dne 18823
mp 337 2511 18824
mp 352 2511 2511
intro 18826
intro 18827
mp 354 2511 18828
intro 18829
dne 18830
spec 18685 1 2511
* 458 5
+ 18833 17
= 18834 1
subst 10247 142 348 2511 10821
= 18834 42
= 500 491
spec 66 333 2511
spec 18838 1 18839
refl 339
law 18841
subst 18837 338 347 18840 18842
subst 18835 348 142 18836 18843
mp 340 18832 18844
intro 18845
mp 18687 2511 18846
intro 18847
gen 18848
mp 351 18831 18849
intro 18850
dne 18851
mp 343 18825 18852
intro 18853
intro 18854
gen 18855
gen 18856
gen 18857
gen 18858
mp 642 18818 18859
intro 18860
imp 603 89
all 18862
+ 598 17
= 599 18864
= 6717 5434
= 142 127
imp 18866 18867
spec 10813 17 10814
spec 18868 598 18869
+ 15433 142
= 18871 1
* 593 1
+ 18873 127
+ 15433 127
= 18874 18875
= 695 593
imp 18877 89
all 18878
imp 18879 89
= 592 886
imp 18881 89
all 18882
imp 18883 89
+ 1028 127
= 18885 542
+ 18873 142
= 18887 542
imp 18888 219
imp 18886 18889
imp 18884 18890
= 2391 1509
imp 18892 89
all 18893
imp 18894 89
+ 2156 142
= 18896 549
* 886 1
+ 18898 394
= 18899 549
imp 18900 219
imp 18897 18901
imp 18895 18902
all 18903
= 2631 2669
imp 18905 89
all 18906
imp 18907 89
+ 2772 394
= 18909 720
* 1509 1
+ 18911 17
= 18912 720
imp 18913 219
imp 18910 18914
imp 18908 18915
all 18916
all 18917
= 592 3512
imp 18919 89
all 18920
imp 18921 89
+ 2893 127
= 18923 820
* 2669 1
+ 18925 17
= 18926 820
imp 18927 219
imp 18924 18928
imp 18922 18929
all 18930
all 18931
all 18932
all 10744
spec 611 394 2511
spec 18934 142 18935
spec 18933 17 18936
spec 18918 127 18937
spec 18904 1 18938
spec 18891 5 18939
mp 18880 18940 2511
mp 603 18941 2511
mp 600 18942 2511
mp 123 13611 18943
= 2391 886
imp 18945 89
all 18946
imp 18947 89
= 18871 542
= 18874 542
imp 18950 294
imp 18949 18951
imp 18948 18952
= 2631 1509
imp 18954 89
all 18955
imp 18956 89
+ 2156 394
= 18958 549
+ 18898 142
= 18960 549
imp 18961 219
imp 18959 18962
imp 18957 18963
all 18964
= 2806 2669
imp 18966 89
all 18967
imp 18968 89
+ 2772 542
= 18970 720
imp 18971 18914
imp 18969 18972
all 18973
all 18974
spec 18933 127 18936
spec 18975 17 18976
spec 18965 5 18977
spec 18953 1 18978
mp 597 18979 2511
mp 600 18980 2511
mp 603 18981 2511
mp 219 18944 18982
subst 1627 5 1 18983 6359
subst 1547 1 5 18984 4252
refl 18864
law 18986
subst 18876 5 1 18985 18987
= 1 18885
refl 602
law 18990
subst 18989 602 394 2511 18991
subst 2994 602 18864 18988 18992
subst 18872 394 18864 18993 2511
mp 18865 18870 18994
mp 15253 2511 18995
intro 18996
gen 18997
mp 18863 2511 18998
intro 18999
dne 19000
mp 37 2511 19001
intro 19002
gen 19003
mp 620 2511 19004
intro 19005
dne 19006
intro 19007
mp 628 2511 2511
intro 19009
intro 19010
mp 630 2511 19011
intro 19012
dne 19013
mp 628 19008 19014
intro 19015
mp 317 2511 2511
intro 19017
intro 19018
mp 630 2511 19019
intro 19020
dne 19021
mp 317 19016 19022
intro 19023
mp 631 19024 2511
intro 19025
mp 621 2511 2511
intro 19027
intro 19028
mp 623 2511 19029
intro 19030
dne 19031
mp 621 19026 19032
intro 19033
intro 12877
intro 19035
mp 623 2511 19036
intro 19037
dne 19038
mp 616 19034 19039
intro 19040
mp 624 19041 2511
intro 19042
intro 19043
gen 19044
gen 19045
gen 19046
gen 19047
mp 637 18861 19048
intro 19049
s 18871
+ 19051 1
= 19052 18871
imp 19053 89
all 19054
imp 19055 89
spec 196 599 2511
+ 18885 1
= 19058 18871
imp 19059 89
all 19060
imp 19061 89
= 19052 18885
imp 19063 89
all 19064
imp 19065 89
+ 15856 394
s 19067
+ 19068 1
* 886 17
+ 19070 142
= 19069 19071
imp 19072 89
all 19073
imp 19074 89
+ 19071 1
= 19076 5
imp 19077 89
all 19078
imp 19079 89
= 19069 5
imp 19081 89
all 19082
imp 19083 89
imp 19080 19084
imp 19075 19085
* 1509 142
+ 19087 542
s 19088
+ 19089 1
= 19090 17
imp 19091 89
all 19092
imp 19093 89
= 19090 5
imp 19095 89
all 19096
imp 19097 89
imp 123 19098
imp 19094 19099
all 19100
s 599
spec 140 19102 2511
spec 19101 602 19103
spec 19086 599 19104
+ 15433 593
+ 19106 1
= 19107 18885
imp 19108 89
all 19109
imp 19110 89
= 19052 19106
imp 19112 89
all 19113
imp 19114 89
+ 15856 886
= 19069 19116
imp 19117 89
all 19118
imp 19119 89
+ 19116 1
= 19121 5
imp 19122 89
all 19123
imp 19124 89
imp 19125 19084
imp 19120 19126
+ 598 591
spec 19101 19128 19103
spec 19127 602 19129
+ 15433 591
+ 19131 1
= 19132 19106
imp 19133 89
all 19134
imp 19135 89
= 19052 19131
imp 19137 89
all 19138
imp 19139 89
+ 15856 593
= 19069 19141
imp 19142 89
all 19143
imp 19144 89
+ 19141 1
= 19146 5
imp 19147 89
all 19148
imp 19149 89
imp 19150 19084
imp 19145 19151
+ 598 313
spec 19101 19153 19103
spec 19152 19128 19154
= 19102 19153
= 19051 1
imp 19157 19084
spec 125 19102 2511
spec 19158 19153 19159
= 1 19131
addS 598 127
law 19162
refl 19153
law 19164
subst 19161 19153 19102 19163 19165
mp 19156 19160 19166
mp 19140 19155 19167
+ 15433 1
= 19169 15433
imp 19170 89
all 19171
imp 19172 89
+ 15856 1
= 19174 15856
imp 19175 89
all 19176
imp 19177 89
+ 15856 5
= 19146 19179
imp 19180 89
all 19181
imp 19182 89
imp 10877 19183
imp 19178 19184
+ 19087 1
= 19186 19087
imp 19187 89
all 19188
imp 19189 89
+ 19087 17
+ 19191 1
+ 19087 5
= 19192 19193
imp 19194 89
all 19195
imp 19196 89
imp 123 19197
imp 19190 19198
all 19199
+ 14773 1
= 19201 127
imp 19202 89
all 19203
imp 19204 89
+ 14773 17
+ 19206 1
= 19207 150
imp 19208 89
all 19209
imp 19210 89
imp 123 19211
imp 19205 19212
all 19213
all 19214
spec 159 598 2511
spec 19215 598 19216
spec 19200 313 19217
spec 19185 591 19218
spec 107 598 2511
mp 19173 19219 19220
mp 597 19221 2511
mp 19136 19168 19222
mp 19115 19130 19223
+ 1028 1
= 19225 18885
imp 19226 89
all 19227
imp 19228 89
= 19107 1028
imp 19230 89
all 19231
imp 19232 89
= 19121 19070
imp 19234 89
all 19235
imp 19236 89
+ 19070 1
= 19238 5
imp 19239 89
all 19240
imp 19241 89
imp 19242 19125
imp 19237 19243
+ 19087 1509
+ 19245 1
= 19246 17
imp 19247 89
all 19248
imp 19249 89
= 19246 5
imp 19251 89
all 19252
imp 19253 89
imp 123 19254
imp 19250 19255
all 19256
spec 140 19128 2511
spec 19257 601 19258
spec 19244 602 19259
* 593 183
+ 19261 1
= 19262 1028
imp 19263 89
all 19264
imp 19265 89
= 19107 19261
imp 19267 89
all 19268
imp 19269 89
* 886 313
= 19121 19271
imp 19272 89
all 19273
imp 19274 89
+ 19271 1
= 19276 5
imp 19277 89
all 19278
imp 19279 89
imp 19280 19125
imp 19275 19281
* 591 6
spec 19257 19283 19258
spec 19282 601 19284
= 19128 19283
= 19106 1
imp 19287 19125
spec 125 19128 2511
spec 19288 19283 19289
= 1 19261
mulS 591 5
law 19292
refl 19283
law 19294
subst 19291 19283 19128 19293 19295
mp 19286 19290 19296
mp 19270 19285 19297
= 19276 2156
imp 19299 89
all 19300
imp 19301 89
imp 9789 19302
imp 15855 19303
= 2806 1509
imp 19305 89
all 19306
imp 19307 89
* 1509 17
+ 19309 1
= 19310 2772
imp 19311 89
all 19312
imp 19313 89
imp 123 19314
imp 19308 19315
all 19316
= 2843 127
imp 19318 89
all 19319
imp 19320 89
* 2669 17
+ 19322 1
= 19323 163
imp 19324 89
all 19325
imp 19326 89
imp 123 19327
imp 19321 19328
all 19329
all 19330
spec 172 591 2511
spec 19331 591 19332
spec 19317 6 19333
spec 19304 1 19334
mp 15851 19335 15894
mp 201 19336 2511
mp 19266 19298 19337
mp 19233 19260 19338
= 602 602
spec 19227 17 2511
mp 19340 19341 18991
intro 19342
mp 19229 19339 19343
mp 19111 19224 19344
mp 19066 19105 19345
= 602 599
= 18885 1
imp 19348 19080
spec 125 602 2511
spec 19349 599 19350
= 1 18871
refl 599
law 19353
subst 19352 599 394 2511 19354
subst 19348 394 599 19355 2511
mp 19347 19351 19356
mp 19062 19346 19357
mp 19056 19057 19358
intro 19359
imp 219 89
spec 589 1 2511
spec 588 5 19362
mp 19361 19363 2511
mp 201 19360 19364
intro 19365
dne 19366
intro 19367
intro 19368
intro 19369
gen 19370
gen 19371
gen 19372
gen 19373
gen 19374
gen 19375
mp 612 19050 19376
intro 19377
imp 1547 89
spec 225 1 2511
spec 224 5 19380
mp 219 19381 12588
imp 1839 136
spec 125 5 2511
spec 19383 1 19384
subst 1547 1 5 2511 4252
mp 119 19385 19386
mp 123 2511 19387
intro 19388
mp 19379 19382 19389
intro 19390
gen 19391
gen 19392
mp 590 19378 19393
intro 19394
+ 5 347
= 19396 142
spec 9762 347 2511
* 5 458
+ 17 19399
= 19400 1
spec 3011 347 3012
subst 19401 348 142 18836 19402
mp 19397 19398 19403
intro 19404
mp 9764 2511 19405
intro 19406
gen 19407
mp 351 18831 19408
intro 19409
dne 19410
intro 19411
gen 19412
gen 19413
gen 19414
gen 19415
mp 587 19395 19416
intro 19417
s 10768
* 19419 1
* 5396 17
s 19421
= 19420 19422
imp 19423 89
all 19424
imp 19425 89
imp 1791 19426
all 19427
imp 19428 89
all 19429
imp 219 398
imp 259 19431
all 19432
* 6 542
s 19434
* 19435 1
* 14296 17
s 19437
= 19436 19438
imp 19439 89
all 19440
imp 19441 89
imp 453 19442
all 19443
imp 19444 89
all 19445
imp 19446 89
imp 19433 19447
imp 389 19448
spec 472 17 2511
spec 19449 5 19450
mp 523 19451 2511
mp 530 19452 2511
+ 18127 127
= 5 19454
imp 19455 89
all 19456
imp 19457 89
imp 19458 89
imp 18694 19459
imp 19460 89
imp 729 17830
imp 713 19462
all 19463
all 19464
imp 19465 89
imp 19461 19466
imp 19467 89
imp 19468 89
all 19469
imp 19470 89
s 18833
* 457 394
+ 19473 17
* 19472 19474
+ 394 19475
= 19476 492
imp 19477 89
all 19478
imp 19479 89
imp 19480 89
imp 490 19481
imp 19482 89
* 18149 127
s 19484
* 18148 549
+ 19486 142
* 19485 19487
+ 549 19488
= 19489 551
imp 19490 89
all 19491
imp 19492 89
imp 19493 89
imp 548 19494
imp 19495 89
imp 558 19496
imp 541 19497
all 19498
all 19499
imp 19500 89
imp 19483 19501
imp 19502 89
s 338
* 332 142
+ 19505 5
* 19504 19506
+ 142 19507
spec 19469 19508 2511
= 25 457
imp 19510 89
all 19511
imp 19512 89
imp 136 14565
spec 190 5 2511
spec 19514 332 19515
= 143 457
imp 19517 89
all 19518
imp 19519 89
imp 3464 136
imp 10687 19521
= 143 17
imp 19523 89
all 19524
imp 19525 89
imp 123 665
imp 19526 19527
all 19528
spec 140 5 2511
spec 19529 127 19530
spec 19522 332 19531
mp 9679 19532 2511
+ 3369 1
= 19534 457
imp 19535 89
all 19536
imp 19537 89
= 143 3369
imp 19539 89
all 19540
imp 19541 89
* 51 394
= 2519 19543
imp 19544 89
all 19545
imp 19546 89
+ 19543 1
= 19548 5
imp 19549 89
all 19550
imp 19551 89
imp 19552 3464
imp 19547 19553
imp 123 3601
imp 2540 19555
all 19556
spec 140 127 2511
spec 19557 3367 19558
spec 19554 332 19559
= 127 3367
spec 12459 3367 12460
= 1 3369
refl 3367
law 19564
subst 19563 3367 127 3375 19565
mp 19561 19562 19566
mp 19542 19560 19567
= 143 142
imp 19569 89
all 19570
imp 19571 89
= 19548 598
imp 19573 89
all 19574
imp 19575 89
imp 3464 19576
imp 10642 19577
+ 4901 1
= 19579 1028
imp 19580 89
all 19581
imp 19582 89
imp 123 19583
imp 5088 19584
all 19585
= 19579 163
imp 19587 89
all 19588
imp 19589 89
imp 123 19590
imp 523 19591
all 19592
all 19593
spec 172 51 2511
spec 19594 183 19595
spec 19586 127 19596
spec 19578 127 19597
spec 250 17 2511
mp 10638 19598 19599
spec 107 127 2511
mp 19572 19600 19601
mp 19538 19568 19602
mp 19520 19533 19603
mp 19513 19516 19604
mp 490 2511 19605
* 1 19506
+ 19607 142
* 19608 333
+ 19609 5
= 19508 19610
spec 19478 19608 2511
s 500
* 19613 19474
+ 394 19614
* 1 19474
+ 19616 394
* 19617 458
+ 19618 17
= 19615 19619
s 18695
* 5395 542
+ 19622 5
* 19621 19623
+ 542 19624
* 1 19623
+ 19626 542
* 19627 5396
+ 19628 5
= 19625 19629
all 19630
s 18718
* 18148 17
+ 19633 5
* 19632 19634
+ 17 19635
* 1 19634
+ 19637 17
* 19638 18149
+ 19639 5
= 19636 19640
all 19641
all 19642
spec 485 332 2511
spec 19643 142 19644
spec 19631 5 19645
spec 19620 1 19646
mp 19611 19612 19647
intro 19648
mp 19480 19606 19649
intro 19650
mp 19483 2511 19651
= 18773 19488
imp 19653 89
all 19654
imp 19655 89
* 17154 1
= 19657 5
imp 19658 89
all 19659
imp 19660 89
+ 720 5
= 19662 17191
imp 19663 89
all 19664
imp 19665 89
imp 19666 89
imp 17190 19667
imp 19668 89
imp 19661 19669
imp 17198 19670
+ 19622 127
* 19422 19672
= 184 17200
imp 19674 89
all 19675
imp 19676 89
+ 17205 17
= 820 19678
imp 19679 89
all 19680
imp 19681 89
imp 19682 89
imp 19677 19683
imp 19684 89
* 17200 1
= 19686 5
imp 19687 89
all 19688
imp 19689 89
+ 820 5
= 19691 19678
imp 19692 89
all 19693
imp 19694 89
imp 19695 89
imp 19677 19696
imp 19697 89
imp 19690 19698
imp 19685 19699
all 19700
= 184 17934
imp 19702 89
all 19703
imp 19704 89
+ 17939 17
= 2755 19706
imp 19707 89
all 19708
imp 19709 89
imp 19710 89
imp 19705 19711
imp 19712 89
* 17934 1
= 19714 5
imp 19715 89
all 19716
imp 19717 89
+ 2755 5
= 19719 19706
imp 19720 89
all 19721
imp 19722 89
imp 19723 89
imp 19705 19724
imp 19725 89
imp 19718 19726
imp 19713 19727
all 19728
all 19729
= 2876 492
imp 19731 89
all 19732
imp 19733 89
imp 19734 89
imp 490 19735
imp 19736 89
+ 2876 5
= 19738 492
imp 19739 89
all 19740
imp 19741 89
imp 19742 89
imp 490 19743
imp 19744 89
imp 504 19745
imp 19737 19746
all 19747
all 19748
all 19749
spec 518 542 2511
spec 19750 394 19751
spec 19730 5 19752
spec 19701 1 19753
spec 19671 19673 19754
mp 558 19755 2511
= 18773 19485
imp 19757 89
all 19758
imp 19759 89
* 886 549
s 19761
* 19762 142
s 19763
= 19657 19764
imp 19765 89
all 19766
imp 19767 89
* 19764 5
= 19657 19769
imp 19770 89
all 19771
imp 19772 89
imp 19768 19773
= 19686 17
imp 19775 89
all 19776
imp 19777 89
= 19686 69
imp 19779 89
all 19780
imp 19781 89
imp 19778 19782
all 19783
spec 279 19419 2511
spec 19784 19422 19785
spec 19774 19672 19786
* 6 549
s 19788
* 19789 1
= 19790 19764
imp 19791 89
all 19792
imp 19793 89
imp 10234 19794
spec 19795 5 2511
mp 541 19796 2511
mp 19760 19787 19797
mp 19656 19756 19798
intro 19799
intro 19800
gen 19801
gen 19802
mp 19500 19652 19803
intro 19804
mp 19503 19509 19805
intro 19806
mp 19471 2511 19807
intro 19808
gen 19809
mp 19430 19453 19810
intro 19811
dne 19812
intro 19813
intro 19814
intro 19815
gen 19816
gen 19817
gen 19818
gen 19819
mp 582 19418 19820
intro 19821
mp 490 2511 2511
intro 19823
intro 19824
mp 498 2511 19825
intro 19826
dne 19827
mp 490 2511 19828
mp 496 2511 2511
intro 19830
intro 19831
mp 498 2511 19832
intro 19833
dne 19834
+ 542 17
= 19836 19454
imp 19837 89
all 19838
imp 19839 89
= 18695 17
imp 19841 89
all 19842
+ 18154 142
= 6144 19844
imp 19845 89
all 19846
imp 19847 89
* 8 5396
+ 19849 127
= 19836 19850
spec 19846 8 2511
* 18 18149
+ 19853 142
= 5434 19854
* 5 5396
+ 19856 127
= 1 549
refl 542
law 19859
subst 19858 542 19857 2511 19860
* 17 18149
+ 19862 142
+ 19863 1
= 19864 19854
* 18149 5
= 1 19866
refl 18695
law 19868
subst 19867 18695 17 2511 19869
subst 1607 17 18695 19870 3320
+ 19863 19866
= 19872 1
* 1 9248
* 5 9248
+ 778 127
+ 19875 19876
+ 5 19877
+ 7809 19878
+ 19874 19879
+ 1 19880
= 1 19854
= 19854 1
+ 19875 778
+ 5 19884
+ 7809 19885
+ 19874 19886
+ 1 19887
+ 19888 127
* 5 9313
* 17 9313
+ 19891 11480
+ 17 19892
+ 934 19893
+ 19890 19894
+ 5 19895
+ 19896 142
= 19897 1
+ 19887 127
+ 1 19899
+ 19895 142
+ 5 19901
= 19902 8
= 19901 1
+ 19886 127
+ 19874 19905
+ 19894 142
+ 19890 19907
+ 19890 1
= 19908 19909
= 19907 1
+ 19885 127
+ 7809 19912
+ 19893 142
+ 934 19914
+ 934 1
= 19915 19916
= 19914 1
+ 19884 127
+ 5 19919
+ 19892 142
+ 17 19921
= 19922 25
+ 19892 1
+ 11480 1
+ 19891 19925
= 19924 19926
* 542 549
* 127 19928
+ 19929 5
+ 19930 1
+ 19929 8
= 19931 19932
all 19933
spec 23 19875 2511
spec 19934 778 19935
spec 19927 127 19936
refl 19920
law 19938
subst 19923 19919 19877 19937 19939
+ 19893 1
+ 17 19924
= 19941 19942
+ 127 8
= 174 19944
all 19945
spec 23 5 2511
spec 19946 19884 19947
spec 19943 127 19948
subst 19918 19920 19878 19940 19949
refl 19913
law 19951
subst 19917 19912 19878 19950 19952
+ 19894 1
+ 934 19941
= 19954 19955
+ 11614 5
+ 19957 1
+ 11614 8
= 19958 19959
all 19960
spec 23 7809 2511
spec 19961 19885 19962
spec 19956 127 19963
subst 19911 19913 19879 19953 19964
refl 19906
law 19966
subst 19910 19905 19879 19965 19967
+ 19895 1
+ 19890 19954
= 19969 19970
* 17 19928
+ 19972 5
+ 19973 1
+ 19972 8
= 19974 19975
all 19976
spec 23 19874 2511
spec 19977 19886 19978
spec 19971 127 19979
subst 19904 19906 19880 19968 19980
refl 19900
law 19982
subst 19903 19899 19880 19981 19983
+ 19896 1
+ 5 19969
= 19985 19986
spec 22 19887 6760
spec 19987 127 19988
subst 19898 19900 19881 19984 19989
= 19854 6717
= 19853 1
+ 9248 394
+ 51 19993
* 13 19994
+ 9313 542
+ 51 19996
* 12295 19997
= 19998 1
+ 19874 7809
+ 1 20000
+ 20001 19885
+ 19890 934
+ 5 20003
+ 20004 19893
= 20005 1
+ 20000 19885
+ 1 20007
+ 20003 19893
+ 5 20009
= 20010 8
+ 20003 1
+ 19890 19916
= 20012 20013
spec 19977 7809 19978
spec 20014 19885 20015
refl 20008
law 20017
subst 20011 20007 19887 20016 20018
+ 20004 1
+ 5 20012
= 20020 20021
spec 22 20000 6760
spec 20022 19885 20023
subst 20006 20008 19888 20019 20024
* 1 19994
* 5 19994
+ 20026 20027
* 5 19997
* 17 19997
+ 20029 20030
= 20031 1
+ 20001 20027
+ 20004 20030
= 20034 20020
= 20030 1
* 5 19993
+ 4553 20037
* 17 19996
+ 4867 20039
= 20040 1
+ 5 20037
+ 17 20039
= 20043 25
+ 9313 1
* 17 20045
+ 19891 70
= 20046 20047
spec 4888 9248 4889
spec 20048 394 20049
refl 20042
law 20051
subst 20044 20037 19884 20050 20052
+ 1 20039
= 20040 20054
refl 20038
law 20056
subst 20055 4553 5 4872 20057
subst 20041 20042 19885 20053 20058
spec 4884 19993 4890
subst 20036 20038 19885 20059 20060
refl 20033
law 20062
subst 20035 20027 19885 20061 20063
+ 1 20030
= 20031 20065
= 20029 1
* 1 19993
+ 52 20068
* 5 19996
+ 4553 20070
= 20071 1
+ 1 20068
+ 5 20070
= 20074 8
* 5 20045
+ 19890 59
= 20076 20077
spec 73 9248 4572
spec 20078 394 20079
refl 20073
law 20081
subst 20075 20068 20000 20080 20082
+ 1 20070
= 20071 20084
refl 20069
law 20086
subst 20085 52 1 4559 20087
subst 20072 20073 20001 20083 20088
spec 4571 19993 4573
subst 20067 20069 20001 20089 20090
refl 20028
law 20092
subst 20066 20026 20001 20091 20093
subst 20032 20033 20002 20064 20094
* 12295 1
+ 59 70
= 20096 20097
spec 80 1 2511
spec 79 5 20099
spec 20098 19994 20100
subst 19999 20028 20002 20095 20101
subst 19999 20002 19888 20025 20102
* 13 5396
* 12295 18149
= 20105 20096
= 18149 1
+ 19993 51
+ 19996 51
= 20109 1
+ 51 394
+ 9248 20111
+ 9313 246
+ 51 20045
= 20113 20114
+ 19928 8
+ 19928 1
+ 5 20117
= 20116 20118
all 20119
spec 34 9248 2511
spec 20120 51 20121
spec 20115 394 20122
+ 9248 6463
+ 542 51
+ 9313 20125
= 20126 20045
spec 11957 51 11958
refl 20124
law 20129
subst 20127 6463 20111 20128 20130
+ 19996 1
+ 9313 2536
= 20132 20133
+ 19928 5
+ 20135 1
= 20136 20116
all 20137
spec 23 9248 2511
spec 20138 394 20139
spec 20134 51 20140
subst 20110 20124 20112 20131 20141
subst 20110 20112 19994 20123 20142
s 19993
= 1 20109
+ 19993 0
s 20146
+ 19996 0
s 20148
= 20149 208
add0 19993
law 20151
refl 20147
law 20153
subst 20150 20146 19993 20152 20154
addS 19993 0
law 20156
subst 20110 20147 20144 20155 20157
refl 20108
law 20159
subst 20145 20108 20144 20158 20160
= 18149 208
= 18148 1
* 6449 394
* 20111 542
= 20165 1
+ 394 9248
spec 11957 9248 11958
+ 19543 9248
* 51 542
+ 20170 9313
+ 1 9313
= 20171 20172
spec 56 394 2511
refl 20169
law 20175
subst 20173 19543 394 20174 20176
* 20111 1
+ 55 1696
= 20178 20179
spec 3391 142 3392
spec 20180 394 20181
subst 20166 20169 20167 20177 20182
subst 20166 20167 19993 20168 20183
= 18148 7844
= 593 1
= 1 6463
= 6463 1
+ 142 0
s 20189
= 5811 208
add0 142
law 20192
refl 20190
law 20194
subst 20191 20189 142 20193 20195
addS 142 0
law 20197
subst 20188 20190 591 20196 20198
refl 6461
law 20200
subst 20187 6461 591 20199 20201
subst 20186 6461 6449 6466 20202
refl 5395
law 20204
subst 20185 591 6449 20203 20205
subst 20163 20164 19993 20184 20206
refl 5396
law 20208
subst 20162 5395 19993 20207 20209
subst 20107 20144 20108 20161 20210
subst 20107 20108 19994 20143 20211
refl 20104
law 20213
subst 20106 5396 19994 20212 20214
= 19853 18154
refl 19849
law 20217
subst 20216 8 13 12317 20218
subst 19992 20104 19995 20215 20219
subst 19992 19995 19888 20103 20220
refl 19850
law 20222
subst 19991 19849 19888 20221 20223
subst 19883 19889 19881 19990 20224
subst 19882 19850 19881 20225 20223
+ 19878 20001
+ 11480 142
+ 19891 20228
+ 17 20229
+ 20230 20004
= 20231 1
+ 7809 19877
+ 19874 20233
+ 1 20234
+ 5 20235
+ 934 20229
+ 19890 20237
+ 5 20238
+ 17 20239
= 20240 1
+ 5 20234
+ 1 20242
+ 17 20238
+ 5 20244
= 20245 8
= 20244 1
+ 5 20233
+ 19874 20248
+ 17 20237
+ 19890 20250
= 20251 19909
+ 17 19916
+ 934 25
= 20253 20254
+ 5 128
= 19944 20256
all 20257
spec 34 5 2511
spec 20258 7809 20259
spec 20255 19877 20260
refl 20249
law 20262
subst 20252 20248 19879 20261 20263
+ 17 19909
+ 19890 25
= 20265 20266
spec 20258 19874 20259
spec 20267 20233 20268
subst 20247 20249 19880 20264 20269
refl 20243
law 20271
subst 20246 20242 19880 20270 20272
spec 20258 1 20259
spec 32 20234 20274
subst 20241 20243 19881 20273 20275
+ 19877 20001
+ 5 20277
+ 20229 20004
+ 17 20279
= 20280 25
= 20279 1
+ 7809 19876
+ 19874 20283
+ 1 20284
+ 19875 20285
+ 934 20228
+ 19890 20287
+ 5 20288
+ 19891 20289
= 20290 1
+ 19875 20284
+ 1 20292
+ 19891 20288
+ 5 20294
= 20295 8
= 20294 1
+ 19875 20283
+ 19874 20298
+ 19891 20287
+ 19890 20300
= 20301 19909
+ 19891 19916
+ 19891 1
+ 934 20304
= 20303 20305
+ 19929 1
+ 5 20307
= 19932 20308
all 20309
spec 34 19875 2511
spec 20310 7809 20311
spec 20306 19876 20312
refl 20299
law 20314
subst 20302 20298 20233 20313 20315
+ 19891 19909
+ 19890 20304
= 20317 20318
spec 20310 19874 20311
spec 20319 20283 20320
subst 20297 20299 20234 20316 20321
refl 20293
law 20323
subst 20296 20292 20234 20322 20324
+ 19891 8
+ 5 20304
= 20326 20327
spec 20310 1 20311
spec 20328 20284 20329
subst 20291 20293 20235 20325 20330
+ 19876 20001
+ 19875 20332
+ 20228 20004
+ 19891 20334
= 20335 20304
= 20334 1
+ 7809 127
+ 19874 20338
+ 1 20339
+ 778 20340
+ 934 142
+ 19890 20342
+ 5 20343
+ 11480 20344
= 20345 1
+ 778 20339
+ 1 20347
+ 11480 20343
+ 5 20349
= 20350 8
= 20349 1
+ 778 20338
+ 19874 20353
+ 11480 20342
+ 19890 20355
= 20356 19909
+ 11480 19916
+ 934 19925
= 20358 20359
+ 11544 8
+ 11544 1
+ 5 20362
= 20361 20363
all 20364
spec 34 778 2511
spec 20365 7809 20366
spec 20360 127 20367
refl 20354
law 20369
subst 20357 20353 20283 20368 20370
+ 11480 19909
+ 19890 19925
= 20372 20373
spec 20365 19874 20366
spec 20374 20338 20375
subst 20352 20354 20284 20371 20376
refl 20348
law 20378
subst 20351 20347 20284 20377 20379
+ 11480 8
+ 5 19925
= 20381 20382
spec 20365 1 20366
spec 20383 20339 20384
subst 20346 20348 20285 20380 20385
+ 127 20001
+ 778 20387
+ 142 20004
+ 11480 20389
= 20390 19925
= 20389 1
+ 127 20000
+ 1 20393
+ 142 20003
+ 5 20395
= 20396 8
= 20395 1
+ 127 7809
+ 19874 20399
+ 142 934
+ 19890 20401
= 20402 19909
spec 6718 7809 6719
refl 20400
law 20405
subst 20403 20399 20338 20404 20406
+ 142 19909
+ 19890 143
= 20408 20409
spec 6730 19874 6731
spec 20410 7809 20411
subst 20398 20400 20339 20407 20412
refl 20394
law 20414
subst 20397 20393 20339 20413 20415
spec 6730 1 6731
spec 6456 20000 20417
subst 20392 20394 20340 20416 20418
refl 20388
law 20420
subst 20391 20387 20340 20419 20421
+ 20228 1
+ 11480 143
= 20423 20424
+ 11544 5
+ 20426 1
= 20427 20361
all 20428
spec 23 778 2511
spec 20429 127 20430
spec 20425 20001 20431
subst 20337 20388 20341 20422 20432
subst 20337 20341 20285 20386 20433
refl 20333
law 20435
subst 20336 20332 20285 20434 20436
+ 20229 1
+ 19891 20423
= 20438 20439
spec 19934 19876 19935
spec 20440 20001 20441
subst 20282 20333 20286 20437 20442
subst 20282 20286 20235 20331 20443
refl 20278
law 20445
subst 20281 20277 20235 20444 20446
+ 20230 1
+ 17 20438
= 20448 20449
spec 19946 19877 19947
spec 20450 20001 20451
subst 20232 20278 20236 20447 20452
subst 20232 20236 19881 20276 20453
+ 19878 18695
+ 20230 19866
= 20456 20448
= 19866 1
* 19994 1
* 19997 5
= 20460 1
* 19993 1
+ 55 20462
* 19996 5
+ 759 20464
= 20465 1
+ 1 20462
+ 5 20464
= 20468 8
= 20464 1
+ 9518 1696
* 9313 5
+ 20472 2443
= 20473 1
+ 19874 1696
+ 19890 2443
= 20476 19909
= 2445 7844
spec 66 394 2511
spec 20478 1 20479
refl 20475
law 20481
subst 20477 1696 7809 20480 20482
= 20473 12608
= 20472 1
* 142 7809
* 394 934
= 20487 1
* 3396 394
* 778 1
* 5 1696
= 20490 20491
spec 85 142 7956
spec 20492 394 20493
* 1729 394
* 1694 542
= 20496 7844
spec 8630 1 8631
refl 20495
law 20499
subst 20497 1729 3396 20498 20500
= 1 20496
spec 12983 1 12984
spec 7972 394 20503
subst 20502 20495 20486 20504 20500
subst 20488 20495 20489 20501 20505
subst 20488 20489 19874 20494 20506
* 394 2443
= 20508 1696
refl 9519
law 20510
subst 20509 1696 7809 20480 20511
* 9313 1
* 394 2445
= 20513 20514
spec 12983 394 12984
spec 20515 1 20516
subst 20485 9519 20486 20512 20517
subst 20485 20486 19874 20507 20518
refl 20471
law 20520
subst 20484 9518 19874 20519 20521
subst 20474 20475 20000 20483 20522
* 19996 1
+ 20513 2445
= 20524 20525
* 20135 1
* 19928 1
+ 20528 59
= 20527 20529
all 20530
spec 80 9248 2511
spec 20531 394 20532
spec 20526 1 20533
subst 20470 20471 20000 20523 20534
refl 20467
law 20536
subst 20469 20462 20000 20535 20537
+ 1 20464
= 20465 20539
refl 20463
law 20541
subst 20540 55 1 4531 20542
subst 20466 20467 20001 20538 20543
* 19997 1
+ 55 20524
= 20545 20546
spec 3391 19993 3392
spec 20547 1 20548
subst 20461 20463 20001 20544 20549
= 19866 64
subst 20551 5396 19994 20212 19869
subst 20458 20459 20001 20550 20552
refl 20455
law 20554
subst 20457 18695 20001 20553 20555
+ 1 19866
= 19872 20557
= 19863 1
= 19863 6717
= 19862 1
= 19862 70
refl 19856
law 20563
subst 20562 5396 19994 20212 20564
subst 20561 20027 19885 20061 20565
refl 19857
law 20567
subst 20560 19856 19885 20566 20568
subst 20559 19912 19878 19950 20569
+ 19857 18695
refl 20571
law 20572
subst 20558 19857 19878 20570 20573
subst 19873 20455 20227 20556 20574
subst 19873 20227 19881 20454 20575
subst 19873 19881 19850 20226 20576
subst 19865 18695 17 19871 20577
subst 19855 19857 542 19861 20578
mp 19851 19852 20579
intro 20580
mp 19848 2511 20581
intro 20582
gen 20583
mp 19843 2511 20584
intro 20585
dne 20586
mp 19840 2511 20587
intro 20588
gen 20589
mp 495 19835 20590
intro 20591
dne 20592
mp 509 19829 20593
intro 20594
intro 20595
intro 20596
gen 20597
gen 20598
gen 20599
gen 20600
gen 20601
mp 519 19822 20602
intro 20603
* 696 1824
+ 127 20605
= 20606 1
* 1 5424
* 127 127
* 17 20609
* 1 20610
+ 17 1960
+ 5 20612
+ 20611 20613
+ 9570 20614
+ 20608 20615
+ 64 20616
* 5 1824
+ 20618 127
* 20619 591
+ 20620 17
= 1 20621
= 20621 1
+ 20611 20612
+ 9570 20624
+ 20608 20625
+ 64 20626
+ 20627 5
* 5 1955
* 142 142
* 127 20630
* 5 20631
+ 127 2283
+ 20632 20633
+ 9478 20634
+ 20629 20635
+ 5518 20636
+ 20637 17
= 20638 1
+ 20626 5
+ 64 20640
+ 20636 17
+ 5518 20642
+ 5518 1
= 20643 20644
= 20642 1
+ 20625 5
+ 20608 20647
+ 20635 17
+ 20629 20649
+ 20629 1
= 20650 20651
= 20649 1
+ 20624 5
+ 9570 20654
+ 20634 17
+ 9478 20656
+ 9478 1
= 20657 20658
= 20656 1
+ 20612 5
+ 20611 20661
+ 20633 17
+ 20632 20663
+ 20632 1
= 20664 20665
= 20663 1
+ 5 1960
+ 17 20668
+ 127 25
+ 17 128
= 20670 20671
spec 6457 5 6458
spec 20672 1960 20673
+ 1960 5
+ 17 20675
+ 2283 17
+ 127 20677
= 20678 128
+ 2283 1
+ 1 2283
= 20680 20681
spec 15 1960 2511
spec 20682 5 20683
refl 20676
law 20685
subst 20679 20675 20668 20684 20686
+ 20633 1
+ 127 20680
= 20688 20689
spec 6476 1960 6477
spec 20690 5 20691
subst 20667 20676 20669 20687 20692
subst 20667 20669 20613 20674 20693
refl 20662
law 20695
subst 20666 20661 20613 20694 20696
+ 20634 1
+ 20632 20688
= 20698 20699
* 394 394
* 142 20701
* 17 20702
+ 20703 5
+ 20704 1
+ 20703 8
= 20705 20706
all 20707
spec 23 20611 2511
spec 20708 20612 20709
spec 20700 5 20710
subst 20660 20662 20614 20697 20711
refl 20655
law 20713
subst 20659 20654 20614 20712 20714
+ 20635 1
+ 9478 20698
= 20716 20717
* 17 9248
+ 20719 5
+ 20720 1
+ 20719 8
= 20721 20722
all 20723
spec 23 9570 2511
spec 20724 20624 20725
spec 20718 5 20726
subst 20653 20655 20615 20715 20727
refl 20648
law 20729
subst 20652 20647 20615 20728 20730
+ 20636 1
+ 20629 20716
= 20732 20733
* 17 894
+ 20735 5
+ 20736 1
+ 20735 8
= 20737 20738
all 20739
spec 23 20608 2511
spec 20740 20625 20741
spec 20734 5 20742
subst 20646 20648 20616 20731 20743
refl 20641
law 20745
subst 20645 20640 20616 20744 20746
+ 20637 1
+ 5518 20732
= 20748 20749
+ 20675 1
+ 1960 8
= 20751 20752
all 20753
spec 23 64 2511
spec 20754 20626 20755
spec 20750 5 20756
subst 20639 20641 20617 20747 20757
= 20621 42
= 20620 1
+ 9570 17
+ 64 20761
* 20762 6398
+ 9478 127
+ 5518 20764
* 20765 6449
= 20766 1
+ 64 20608
+ 20768 20625
+ 5518 20629
+ 20770 1
+ 5518 20651
= 20771 20772
spec 20754 20608 20755
spec 20773 20625 20774
* 64 6398
* 20761 6398
+ 20776 20777
* 5518 6449
* 20764 6449
+ 20779 20780
= 20781 1
+ 20768 20777
+ 20770 20780
= 20784 20771
= 20780 1
+ 9570 20611
+ 20787 20612
+ 9478 20632
+ 20789 1
+ 9478 20665
= 20790 20791
spec 20724 20611 20725
spec 20792 20612 20793
* 9570 6398
* 17 6398
+ 20795 20796
* 9478 6449
* 127 6449
+ 20798 20799
= 20800 1
+ 20787 20796
+ 20789 20799
= 20803 20790
= 20799 1
+ 4867 1960
+ 3329 2283
= 20807 20681
refl 20806
law 20809
subst 20808 4867 17 9028 20810
* 127 246
+ 3329 268
= 20812 20813
= 6966 6971
all 20815
spec 74 17 2511
spec 20816 51 20817
spec 20814 127 20818
subst 20805 20806 20612 20811 20819
refl 20802
law 20821
subst 20804 20796 20612 20820 20822
+ 1 20799
= 20800 20824
= 20798 1
* 9570 51
* 9570 127
+ 20827 20828
* 9478 51
* 9478 142
+ 20830 20831
= 20832 1
+ 9570 20828
+ 9478 20831
= 20835 20658
= 20831 1
* 1960 127
* 1 20838
* 2283 142
* 5 20840
= 20841 59
spec 9630 127 9631
refl 20839
law 20844
subst 20842 20838 20610 20843 20845
* 9478 1
* 5 9628
= 20847 20848
spec 85 1960 7956
spec 20849 127 20850
subst 20837 20839 20611 20846 20851
refl 20834
law 20853
subst 20836 20828 20611 20852 20854
+ 1 20831
= 20832 20856
spec 53 9570 2511
refl 20829
law 20859
subst 20857 20827 9570 20858 20860
subst 20833 20834 20787 20855 20861
* 9478 246
+ 20830 20847
= 20863 20864
* 20719 8
* 20719 5
* 20719 1
+ 20867 20868
= 20866 20869
all 20870
spec 74 9570 2511
spec 20871 51 20872
spec 20865 127 20873
subst 20826 20829 20787 20862 20874
refl 20797
law 20876
subst 20825 20795 20787 20875 20877
subst 20801 20802 20788 20823 20878
* 20764 1
+ 20847 268
= 20880 20881
* 20720 1
+ 20868 59
= 20883 20884
all 20885
spec 80 9570 2511
spec 20886 17 20887
spec 20882 6398 20888
subst 20786 20797 20788 20879 20889
subst 20786 20788 20625 20794 20890
refl 20783
law 20892
subst 20785 20777 20625 20891 20893
+ 1 20780
= 20781 20895
= 20779 1
* 64 51
* 64 127
+ 20898 20899
* 5518 51
* 5518 142
+ 20901 20902
= 20903 1
+ 64 20899
+ 5518 20902
= 20906 20644
* 5518 1
* 5 70
= 20908 20909
spec 85 5 7956
spec 20910 127 20911
refl 20905
law 20913
subst 20907 20899 20608 20912 20914
+ 1 20902
= 20903 20916
spec 53 64 2511
refl 20900
law 20919
subst 20917 20898 64 20918 20920
subst 20904 20905 20768 20915 20921
* 5518 246
+ 20901 20908
= 20923 20924
* 1960 8
* 1960 5
+ 20927 9600
= 20926 20928
all 20929
spec 74 64 2511
spec 20930 51 20931
spec 20925 127 20932
subst 20897 20900 20768 20922 20933
refl 20778
law 20935
subst 20896 20776 20768 20934 20936
subst 20782 20783 20769 20894 20937
* 20765 1
+ 20908 20880
= 20939 20940
* 20675 1
+ 9600 59
= 20942 20943
all 20944
spec 80 64 2511
spec 20945 20761 20946
spec 20941 6398 20947
subst 20767 20778 20769 20938 20948
subst 20767 20769 20627 20775 20949
* 20762 313
* 20765 591
= 20952 20939
= 591 1
= 1 6461
= 6461 1
= 20190 208
refl 6428
law 20958
subst 20957 6020 127 10180 20959
addS 127 0
law 20961
subst 20956 6428 313 20960 20962
refl 6425
law 20964
subst 20955 6425 313 20963 20965
subst 20954 6425 6398 6754 20966
refl 20951
law 20968
subst 20953 313 6398 20967 20969
* 1 591
= 20620 20971
= 20619 1
+ 64 9570
+ 20974 17
+ 5518 9478
+ 20976 1
+ 5518 20658
= 20977 20978
spec 20754 9570 20755
spec 20979 17 20980
= 20619 5434
= 20618 1
* 1 20668
* 5 25
+ 5518 59
= 20985 20986
spec 73 5 4572
spec 20987 1960 20988
= 20618 59
= 1824 1
= 1824 42
refl 475
law 20993
subst 20992 378 1960 9579 20994
subst 20991 20675 20668 20684 20995
refl 478
law 20997
subst 20990 475 20668 20996 20998
subst 20983 20984 20974 20989 20999
refl 479
law 21001
subst 20982 478 20974 21000 21002
subst 20973 20975 20762 20981 21003
refl 480
law 21005
subst 20972 479 20762 21004 21006
subst 20760 20951 20763 20970 21007
subst 20760 20763 20627 20950 21008
refl 481
law 21010
subst 20759 480 20627 21009 21011
subst 20623 20628 20617 20758 21012
subst 20622 481 20617 21013 21011
+ 20611 20668
+ 9570 21015
+ 20608 21016
+ 64 21017
+ 17 21018
+ 17 2283
+ 20632 21020
+ 9478 21021
+ 20629 21022
+ 5518 21023
+ 127 21024
= 21025 1
+ 17 21017
+ 64 21027
+ 127 21023
+ 5518 21029
= 21030 20644
= 21029 1
+ 17 21016
+ 20608 21033
+ 127 21022
+ 20629 21035
= 21036 20651
= 21035 1
+ 17 21015
+ 9570 21039
+ 127 21021
+ 9478 21041
= 21042 20658
= 21041 1
+ 20611 20669
+ 127 21020
+ 20632 21046
= 21047 20665
refl 21045
law 21049
subst 21048 20669 20613 20674 21050
+ 127 20665
+ 20632 128
= 21052 21053
spec 6457 20611 6458
spec 21054 20668 21055
subst 21044 21045 20614 21051 21056
refl 21040
law 21058
subst 21043 21039 20614 21057 21059
+ 127 20658
+ 9478 128
= 21061 21062
spec 6457 9570 6458
spec 21063 21015 21064
subst 21038 21040 20615 21060 21065
refl 21034
law 21067
subst 21037 21033 20615 21066 21068
+ 127 20651
+ 20629 128
= 21070 21071
spec 6457 20608 6458
spec 21072 21016 21073
subst 21032 21034 20616 21069 21074
refl 21028
law 21076
subst 21031 21027 20616 21075 21077
+ 127 20644
+ 5518 128
= 21079 21080
spec 6457 64 6458
spec 21081 21017 21082
subst 21026 21028 20617 21078 21083
= 20606 128
= 20605 1
+ 1 1055
+ 51 21087
* 21088 20668
+ 5 7952
+ 51 21090
* 21091 21020
= 21092 1
+ 20608 20787
+ 64 21094
+ 20668 21095
+ 20629 20789
+ 5518 21097
+ 21020 21098
= 21099 1
+ 20611 1960
+ 9570 21101
+ 20608 21102
+ 64 21103
+ 5 21104
+ 20632 2283
+ 9478 21106
+ 20629 21107
+ 5518 21108
+ 17 21109
= 21110 1
+ 5 21103
+ 64 21112
+ 17 21108
+ 5518 21114
= 21115 20644
= 21114 1
+ 5 21102
+ 20608 21118
+ 17 21107
+ 20629 21120
= 21121 20651
= 21120 1
+ 5 21101
+ 9570 21124
+ 17 21106
+ 9478 21126
= 21127 20658
+ 17 20665
+ 20632 25
= 21129 21130
spec 20258 20611 20259
spec 21131 1960 21132
refl 21125
law 21134
subst 21128 21124 21015 21133 21135
+ 17 20658
+ 9478 25
= 21137 21138
spec 20258 9570 20259
spec 21139 21101 21140
subst 21123 21125 21016 21136 21141
refl 21119
law 21143
subst 21122 21118 21016 21142 21144
+ 17 20651
+ 20629 25
= 21146 21147
spec 20258 20608 20259
spec 21148 21102 21149
subst 21117 21119 21017 21145 21150
refl 21113
law 21152
subst 21116 21112 21017 21151 21153
+ 17 20644
+ 5518 25
= 21155 21156
spec 20258 64 20259
spec 21157 21103 21158
subst 21111 21113 21018 21154 21159
+ 1960 21095
+ 5 21161
+ 2283 21098
+ 17 21163
= 21164 25
= 21163 1
+ 1960 21094
+ 64 21167
+ 2283 21097
+ 5518 21169
= 21170 20644
= 21169 1
+ 1960 20787
+ 20608 21173
+ 2283 20789
+ 20629 21175
= 21176 20651
= 21175 1
+ 1960 20611
+ 9570 21179
+ 2283 20632
+ 9478 21181
= 21182 20658
spec 20682 20611 20683
refl 21180
law 21185
subst 21183 21179 21101 21184 21186
+ 2283 20658
+ 9478 20680
= 21188 21189
+ 9248 8
+ 9248 1
+ 5 21192
= 21191 21193
all 21194
spec 34 1960 2511
spec 21195 9570 21196
spec 21190 20611 21197
subst 21178 21180 21102 21187 21198
refl 21174
law 21200
subst 21177 21173 21102 21199 21201
+ 2283 20651
+ 20629 20680
= 21203 21204
spec 21195 20608 21196
spec 21205 20787 21206
subst 21172 21174 21103 21202 21207
refl 21168
law 21209
subst 21171 21167 21103 21208 21210
+ 2283 20644
+ 5518 20680
= 21212 21213
spec 21195 64 21196
spec 21214 21094 21215
subst 21166 21168 21104 21211 21216
refl 21162
law 21218
subst 21165 21161 21104 21217 21219
+ 21020 1
+ 17 20680
= 21221 21222
spec 19946 1960 19947
spec 21223 21095 21224
subst 21100 21162 21105 21220 21225
subst 21100 21105 21018 21160 21226
* 51 20668
* 21087 20668
+ 21228 21229
* 51 21020
* 21090 21020
+ 21231 21232
= 21233 1
+ 20668 21229
+ 21020 21232
= 21236 21221
= 21232 1
+ 20608 20611
+ 20974 21239
+ 20629 20632
+ 20976 21241
= 21242 1
+ 9570 21239
+ 64 21244
+ 9478 21241
+ 5518 21246
= 21247 20644
+ 9478 20651
+ 20629 20658
= 21249 21250
+ 20719 1
+ 5 21252
= 20722 21253
all 21254
spec 34 9570 2511
spec 21255 20608 21256
spec 21251 20611 21257
refl 21245
law 21259
subst 21248 21244 21094 21258 21260
spec 20979 21239 20980
subst 21243 21245 21095 21261 21262
* 1055 20668
+ 20984 21264
* 5 21020
* 7952 21020
+ 21266 21267
= 21268 1
+ 20974 21264
+ 20976 21267
= 21271 20977
= 21267 1
* 1055 5
* 1055 1960
+ 21274 21275
* 7952 17
* 7952 2283
+ 21277 21278
= 21279 1
+ 20608 21275
+ 20629 21278
= 21282 20651
= 21278 1
* 127 1960
* 1 21285
* 142 2283
* 5 21287
= 21288 59
= 21287 1
* 378 127
* 1823 142
= 21292 3396
refl 21291
law 21294
subst 21293 378 1960 9579 21295
= 1 21292
* 142 268
= 9557 21298
spec 7973 17 7974
spec 21299 127 21300
subst 21297 21291 21285 21301 21295
subst 21290 21291 20838 21296 21302
subst 21290 20838 20610 20843 21303
refl 21286
law 21305
subst 21289 21285 20610 21304 21306
spec 7955 1960 7957
subst 21284 21286 20611 21307 21308
refl 21281
law 21310
subst 21283 21275 20611 21309 21311
+ 1 21278
= 21279 21313
= 21277 1
* 1 163
* 5 161
= 21317 59
refl 21316
law 21319
subst 21318 163 5424 9499 21320
spec 7955 5 7957
subst 21315 21316 20608 21321 21322
refl 21276
law 21324
subst 21314 21274 20608 21323 21325
subst 21280 21281 21239 21312 21326
* 7952 25
+ 21277 7953
= 21328 21329
* 1950 8
* 1950 5
* 1950 1
+ 21332 21333
= 21331 21334
all 21335
spec 74 1055 2511
spec 21336 5 21337
spec 21330 1960 21338
subst 21273 21276 21239 21327 21339
refl 21270
law 21341
subst 21272 21264 21239 21340 21342
+ 1 21267
= 21268 21344
refl 21265
law 21346
subst 21345 20984 20974 20989 21347
subst 21269 21270 21240 21343 21348
* 21090 1
+ 59 7953
= 21350 21351
spec 79 1055 20099
spec 21352 20668 21353
subst 21238 21265 21240 21349 21354
subst 21238 21240 21095 21263 21355
refl 21235
law 21357
subst 21237 21229 21095 21356 21358
+ 1 21232
= 21233 21360
= 21231 1
* 51 1960
+ 759 21363
* 51 2283
+ 4901 21365
= 21366 1
+ 5 21363
+ 17 21365
= 21369 25
spec 56 1960 2511
refl 21368
law 21372
subst 21370 21363 1960 21371 21373
+ 1 21365
= 21366 21375
refl 21364
law 21377
subst 21376 759 5 4906 21378
subst 21367 21368 20668 21374 21379
* 51 25
+ 4901 55
= 21381 21382
* 51 8
+ 759 55
= 21384 21385
all 21386
spec 74 51 2511
spec 21387 5 21388
spec 21383 1960 21389
subst 21362 21364 20668 21380 21390
refl 21230
law 21392
subst 21361 21228 20668 21391 21393
subst 21234 21235 21096 21359 21394
* 21091 1
+ 55 21350
= 21396 21397
spec 3391 21087 3392
spec 21398 20668 21399
subst 21093 21230 21096 21395 21400
subst 21093 21096 21018 21227 21401
* 21088 475
* 21091 1824
= 21404 21396
refl 21403
law 21406
subst 21405 475 20668 20996 21407
* 1 1824
= 20605 21409
= 696 1
+ 21087 51
+ 21090 51
= 21413 1
+ 51 1055
+ 1 21415
spec 6747 1055 6749
+ 1055 51
+ 1 21418
+ 7952 51
+ 5 21420
= 21421 8
+ 7952 1
+ 1 7952
= 21423 21424
spec 15 1055 2511
spec 21425 51 21426
refl 21419
law 21428
subst 21422 21418 21415 21427 21429
+ 21090 1
+ 5 21423
= 21431 21432
spec 22 1055 6760
spec 21433 51 21434
subst 21414 21419 21416 21430 21435
subst 21414 21416 21088 21417 21436
s 21087
= 1 21413
+ 21087 0
s 21440
+ 21090 0
s 21442
= 21443 208
add0 21087
law 21445
refl 21441
law 21447
subst 21444 21440 21087 21446 21448
addS 21087 0
law 21450
subst 21414 21441 21438 21449 21451
refl 21412
law 21453
subst 21439 21412 21438 21452 21454
= 696 208
= 598 1
* 6398 1
* 6449 5
= 21459 1
+ 55 268
+ 759 1727
= 21462 1
+ 1 268
+ 5 1727
= 21465 8
refl 21464
law 21467
subst 21466 268 1055 7962 21468
+ 1 1727
= 21462 21470
refl 21461
law 21472
subst 21471 55 1 4531 21473
subst 21463 21464 21087 21469 21474
* 6449 1
+ 55 1729
= 21476 21477
spec 3391 127 3392
spec 21478 1 21479
subst 21460 21461 21087 21475 21480
= 598 64
refl 318
law 21483
subst 21482 313 6398 20967 21484
subst 21457 21458 21087 21481 21485
refl 474
law 21487
subst 21456 318 21087 21486 21488
subst 21411 21438 21412 21455 21489
subst 21411 21412 21088 21437 21490
refl 476
law 21492
subst 21410 474 21088 21491 21493
subst 21086 21403 21089 21408 21494
subst 21086 21089 21018 21402 21495
refl 477
law 21497
subst 21085 476 21018 21496 21498
subst 20607 21019 20617 21084 21499
subst 20607 20617 481 21014 21500
gen 21501
gen 21502
gen 21503
gen 21504
mp 486 20604 21505
intro 21506
imp 453 19426
all 21508
imp 21509 89
all 21510
imp 21511 89
imp 219 21512
all 21513
spec 21513 1 2511
spec 107 1 2511
mp 107 21515 21516
intro 21517
imp 317 19426
all 21519
imp 21520 89
all 21521
imp 21522 89
imp 409 21523
imp 21513 21524
all 21525
= 7 0
imp 21527 89
all 21528
imp 21529 89
imp 21530 464
all 21531
imp 21532 89
all 21533
imp 21534 89
imp 112 21535
ind 21513
s 5428
* 21538 1
* 333 0
s 21540
= 21539 21541
imp 21542 89
all 21543
imp 21544 89
imp 21530 21545
all 21546
spec 21533 0 2511
spec 196 1 2511
imp 112 201
imp 777 21550
spec 9792 0 9793
spec 21551 1 21552
mp 21530 21553 2511
mp 112 21554 10915
mp 195 21549 21555
intro 21556
dne 21557
intro 21558
gen 21559
mp 21547 21548 21560
intro 21561
intro 21562
mp 21536 21537 21563
spec 18654 5 18655
mp 117 21565 18657
mp 409 21566 2511
mp 219 2511 21567
* 18149 17
s 21569
= 19436 21570
imp 21571 89
all 21572
imp 21573 89
imp 9773 21574
all 21575
imp 21576 89
all 21577
imp 21578 89
= 5264 19621
imp 21580 89
all 21581
imp 21582 89
imp 21583 89
all 21584
* 544 5
= 21586 19632
imp 21587 89
all 21588
imp 21589 89
imp 21590 89
all 21591
imp 21592 89
imp 1791 21593
imp 19572 21594
imp 18147 21595
imp 3410 21596
imp 10695 1147
imp 259 21598
all 21599
* 715 5
s 19657
= 21601 21602
imp 21603 89
all 21604
imp 21605 89
imp 21606 89
all 21607
imp 21608 89
imp 409 21609
imp 9764 21610
imp 21600 21611
imp 3545 21612
all 21613
imp 393 1204
imp 259 21615
all 21616
* 815 5
* 17273 1
s 21619
= 21618 21620
imp 21621 89
all 21622
imp 21623 89
imp 21624 89
all 21625
imp 21626 89
imp 409 21627
imp 405 21628
imp 21617 21629
imp 3667 21630
all 21631
all 21632
spec 430 127 2511
spec 21633 17 21634
spec 21614 17 21635
spec 21597 5 21636
mp 389 21637 2511
mp 401 21638 2511
spec 107 17 2511
mp 9663 21639 21640
mp 837 21641 2511
* 19762 17
s 21643
= 19790 21644
imp 21645 89
all 21646
imp 21647 89
imp 12861 21648
all 21649
imp 21650 89
all 21651
imp 21652 89
= 7 886
imp 21654 89
all 21655
imp 21656 89
* 18405 1
* 18436 17
s 21659
= 21658 21660
imp 21661 89
all 21662
imp 21663 89
imp 21657 21664
all 21665
imp 21666 89
all 21667
imp 21668 89
* 142 21644
+ 21670 17
* 19762 21671
s 21672
= 19790 21673
imp 21674 89
all 21675
imp 21676 89
imp 12861 21677
all 21678
* 17 19621
+ 21680 1
spec 21667 21681 2511
* 815 1
= 21683 5
imp 21684 89
all 21685
imp 21686 89
s 19866
* 19485 21688
* 127 21688
+ 21690 5
* 18149 21691
s 21692
= 1 21673
* 19762 1
s 21695
* 142 21696
+ 21697 1
* 19762 21698
s 21699
* 19764 21696
= 21700 21701
* 18436 1
s 21703
* 5 21704
+ 21705 1
* 18436 21706
s 21707
* 18436 5
s 21709
* 21710 21704
= 21708 21711
all 21712
spec 441 18149 2511
spec 21713 127 21714
spec 21702 5 21715
refl 21693
law 21717
subst 21694 21693 21689 21716 21718
imp 3312 89
* 19764 21644
= 19790 21721
imp 21722 89
all 21723
imp 21724 89
* 18436 394
s 21726
= 21683 21727
imp 21728 89
all 21729
imp 21730 89
* 21727 5
= 21683 21732
imp 21733 89
all 21734
imp 21735 89
imp 21731 21736
= 19714 17
imp 21738 89
all 21739
imp 21740 89
= 19714 69
imp 21742 89
all 21743
imp 21744 89
imp 21741 21745
all 21746
* 208 542
s 21748
spec 279 21749 2511
spec 21747 19485 21750
spec 21737 21688 21751
= 21658 21727
imp 21753 89
all 21754
imp 21755 89
imp 10234 21756
spec 21757 1 2511
spec 224 142 19380
spec 281 142 9774
mp 12861 21760 2511
mp 17636 21759 21761
mp 21720 21762 2511
mp 1832 21758 21763
mp 19794 21752 21764
mp 21725 2511 21765
intro 21766
* 18436 127
s 21768
* 21727 21769
= 21658 21770
imp 21771 89
all 21772
imp 21773 89
subst 1547 1 142 2511 4252
* 886 720
s 21776
* 21777 1
= 21778 5
imp 21779 89
all 21780
imp 21781 89
* 21688 19485
= 1 21721
* 19764 1
* 1 19764
= 21785 21786
spec 66 19485 2511
spec 21787 21688 21788
refl 21689
law 21790
subst 21784 21689 21783 21789 21791
* 17243 1
= 21793 21644
imp 21794 89
all 21795
imp 21796 89
= 21778 21769
imp 21798 89
all 21799
imp 21800 89
* 21769 5
= 21778 21802
imp 21803 89
all 21804
imp 21805 89
imp 21801 21806
* 1509 820
s 21808
* 21809 1
= 21810 17
imp 21811 89
all 21812
imp 21813 89
= 21810 69
imp 21815 89
all 21816
imp 21817 89
imp 21814 21818
all 21819
spec 279 17215 2511
spec 21820 21688 21821
spec 21807 19485 21822
* 17215 17
= 21824 21688
spec 21795 17 2511
mp 21825 21826 2511
intro 21827
mp 21797 21823 21828
subst 21782 21783 21689 21792 21829
subst 21774 142 1 21775 21830
mp 21725 2511 21831
intro 21832
mp 21720 21767 21833
intro 21834
dne 21835
subst 21687 21689 21693 21719 21836
intro 21837
gen 21838
mp 21679 21682 21839
intro 21840
mp 21669 2511 21841
intro 21842
gen 21843
mp 21582 2511 21844
intro 21845
dne 21846
mp 21653 2511 21847
intro 21848
gen 21849
mp 21585 21642 21850
intro 21851
dne 21852
mp 21579 2511 21853
intro 21854
gen 21855
mp 21511 21568 21856
intro 21857
dne 21858
intro 21859
intro 21860
gen 21861
mp 21526 21564 21862
mp 21514 21518 21863
intro 21864
intro 21865
gen 21866
gen 21867
mp 473 21507 21868
intro 21869
s 163
* 17 21871
+ 21872 5
* 127 21873
s 21874
= 21875 1
* 17 17
* 5 21877
* 1 21878
+ 4918 5518
+ 21879 21880
+ 51 21881
s 378
* 21883 21871
= 1 21884
= 21884 1
+ 51 5518
+ 51 4918
* 21887 21888
+ 51 1960
+ 51 5424
* 21890 21891
= 21892 1
+ 21879 5518
+ 21888 21894
* 5 20610
+ 21896 1960
+ 21891 21897
= 21898 1
+ 4918 21894
+ 51 21900
+ 5424 21897
+ 51 21902
= 21903 246
+ 21896 1
+ 5424 21905
+ 5424 1
+ 21896 21907
= 21906 21908
+ 1955 8
+ 1955 1
+ 5 21911
= 21910 21912
all 21913
spec 34 4918 2511
spec 21914 21879 21915
spec 21909 5518 21916
refl 21901
law 21918
subst 21904 21900 21881 21917 21919
+ 21891 1
+ 51 21907
= 21921 21922
spec 3023 4918 3024
spec 21923 21894 21924
subst 21899 21901 21882 21920 21925
* 51 21888
* 5518 21888
+ 21927 21928
* 51 21891
* 1960 21891
+ 21930 21931
= 21932 1
+ 21888 21928
+ 21891 21931
= 21935 21921
= 21931 1
+ 5518 21879
+ 1960 1
+ 1 1960
= 21939 21940
spec 15 5518 2511
spec 21941 21879 21942
* 5518 4918
+ 20901 21944
* 1960 51
* 1960 5424
+ 21946 21947
= 21948 1
+ 5518 21944
+ 1960 21947
= 21951 21939
= 21947 1
* 1 21877
* 5 21954
* 5 20609
* 17 21956
= 21957 1
* 64 21877
spec 20910 21877 20911
* 59 21877
* 69 20609
* 1 20609
= 21962 21963
= 70 4918
spec 66 5 2511
spec 21965 1 21966
refl 21961
law 21968
subst 21964 59 64 21967 21969
= 1 21962
spec 9493 1 9494
spec 84 21877 21972
subst 21971 21961 21955 21973 21969
subst 21958 21961 21959 21970 21974
subst 21958 21959 21879 21960 21975
* 17 4918
* 5 21977
* 127 5424
* 17 21979
= 21980 70
= 21979 1
* 4918 17
spec 9607 17 9608
* 70 17
* 163 127
= 21986 1055
refl 21985
law 21988
subst 21987 70 4918 9109 21989
= 1 21986
spec 9492 17 9618
subst 21991 21985 21977 21992 21989
subst 21982 21985 21983 21990 21993
subst 21982 21983 21954 21984 21994
refl 21978
law 21996
subst 21981 21977 21954 21995 21997
spec 11618 4918 11619
subst 21953 21978 21955 21998 21999
subst 21953 21955 21879 21976 22000
refl 21950
law 22002
subst 21952 21944 21879 22001 22003
+ 1 21947
= 21948 22005
spec 53 5518 2511
refl 21945
law 22008
subst 22006 20901 5518 22007 22009
subst 21949 21950 21938 22004 22010
* 1960 246
+ 21946 9600
= 22012 22013
* 2283 8
+ 9480 9628
= 22015 22016
all 22017
spec 74 5518 2511
spec 22018 51 22019
spec 22014 4918 22020
subst 21937 21945 21938 22011 22021
subst 21937 21938 21894 21943 22022
refl 21934
law 22024
subst 21936 21928 21894 22023 22025
+ 1 21931
= 21932 22027
= 21930 1
* 51 4918
+ 17406 22030
* 51 5424
+ 17406 22032
= 22033 1
+ 51 22030
+ 51 22032
= 22036 246
spec 56 4918 2511
refl 22035
law 22039
subst 22037 22030 4918 22038 22040
+ 1 22032
= 22033 22042
refl 22031
law 22044
subst 22043 17406 51 17471 22045
subst 22034 22035 21888 22041 22046
* 51 246
+ 17406 55
= 22048 22049
spec 21387 51 21388
spec 22050 4918 22051
subst 22029 22031 21888 22047 22052
refl 21929
law 22054
subst 22028 21927 21888 22053 22055
subst 21933 21934 21895 22026 22056
* 21890 1
+ 55 9600
= 22058 22059
spec 3391 5518 3392
spec 22060 21888 22061
subst 21893 21929 21895 22057 22062
subst 21893 21895 21882 21926 22063
* 21887 432
* 21890 21871
= 22066 22058
= 21871 1
+ 4918 51
= 21907 5440
spec 15 4918 2511
spec 22070 51 22071
s 4918
+ 5424 51
= 1 22074
= 22074 1
+ 4918 0
s 22077
+ 5424 0
s 22079
= 22080 208
add0 4918
law 22082
refl 22078
law 22084
subst 22081 22077 4918 22083 22085
addS 4918 0
law 22087
subst 22076 22078 22073 22086 22088
refl 22069
law 22090
subst 22075 22069 22073 22089 22091
= 21871 208
refl 432
law 22094
subst 22093 70 4918 9109 22095
subst 22068 22073 22069 22092 22096
subst 22068 22069 21888 22072 22097
refl 22065
law 22099
subst 22067 432 21888 22098 22100
* 1 21871
= 21884 22102
= 21883 1
+ 5518 51
spec 21941 51 21942
s 5518
+ 1960 51
= 1 22108
= 22108 1
+ 5518 0
s 22111
+ 1960 0
s 22113
= 22114 208
add0 5518
law 22116
refl 22112
law 22118
subst 22115 22111 5518 22117 22119
addS 5518 0
law 22121
subst 22110 22112 22107 22120 22122
refl 22105
law 22124
subst 22109 22105 22107 22123 22125
= 21883 208
refl 437
law 22128
subst 22127 69 5518 8861 22129
subst 22104 22107 22105 22126 22130
subst 22104 22105 21887 22106 22131
refl 438
law 22133
subst 22103 437 21887 22132 22134
subst 21886 22065 21889 22101 22135
subst 21886 21889 21882 22064 22136
subst 21885 438 21882 22137 22134
+ 21881 51
+ 5424 1960
+ 21896 22140
+ 22141 51
= 22142 1
+ 51 21880
+ 21879 22144
+ 21896 246
+ 51 21905
= 22146 22147
* 17 20631
+ 22149 8
+ 22149 1
+ 5 22151
= 22150 22152
all 22153
spec 34 21879 2511
spec 22154 51 22155
spec 22148 21880 22156
+ 21880 51
+ 21879 22158
+ 22140 51
+ 21896 22160
= 22161 21905
= 22160 1
+ 4918 21887
+ 5424 246
= 22165 21922
spec 21914 51 21915
spec 22166 5518 22167
+ 4918 22105
+ 5424 22108
= 22170 21907
refl 22169
law 22172
subst 22171 22105 21887 22106 22173
+ 22140 1
+ 5424 21939
= 22175 22176
+ 1955 5
+ 22178 1
= 22179 21910
all 22180
spec 23 4918 2511
spec 22181 5518 22182
spec 22177 51 22183
subst 22163 22169 22164 22174 22184
subst 22163 22164 22144 22168 22185
refl 22159
law 22187
subst 22162 22158 22144 22186 22188
+ 22141 1
+ 21896 22175
= 22190 22191
+ 22149 5
+ 22193 1
= 22194 22150
all 22195
spec 23 21879 2511
spec 22196 21880 22197
spec 22192 51 22198
subst 22143 22159 22145 22189 22199
subst 22143 22145 21882 22157 22200
s 21881
= 1 22142
+ 21881 0
s 22204
+ 22141 0
s 22206
= 22207 208
add0 21881
law 22209
refl 22205
law 22211
subst 22208 22204 21881 22210 22212
addS 21881 0
law 22214
subst 22143 22205 22202 22213 22215
refl 22139
law 22217
subst 22203 22139 22202 22216 22218
= 21875 208
= 21874 1
* 1 5518
+ 22222 5
+ 1 22223
* 17 22224
* 5 1960
+ 22226 17
+ 5 22227
* 127 22228
= 22229 1
* 17 22223
+ 70 22231
* 127 22227
+ 163 22233
= 22234 1
+ 4918 22231
+ 5424 22233
= 22237 21907
= 22233 1
* 17 22222
+ 22240 69
* 127 22226
+ 22242 378
= 22243 1
+ 21879 69
+ 21896 378
= 22246 21905
refl 22245
law 22248
subst 22247 69 5518 8861 22249
+ 1 378
= 22243 22251
= 22242 1
* 17 5518
* 1 22254
* 5 21285
= 22256 59
= 21285 1
* 5518 17
spec 11618 17 11619
* 69 17
= 21291 1055
refl 22261
law 22263
subst 22262 69 5518 8861 22264
= 1 21291
spec 11628 17 11629
subst 22266 22261 22254 22267 22264
subst 22258 22261 22259 22265 22268
subst 22258 22259 21878 22260 22269
refl 22255
law 22271
subst 22257 22254 21878 22270 22272
* 4918 5518
spec 9607 5518 9608
* 70 5518
* 163 1960
= 22277 9570
refl 22276
law 22279
subst 22278 70 4918 9109 22280
= 1 22277
spec 9492 5518 9618
subst 22282 22276 22240 22283 22280
subst 22253 22276 22274 22281 22284
subst 22253 22274 22255 22275 22285
subst 22253 22255 21879 22273 22286
refl 22241
law 22288
subst 22252 22240 21879 22287 22289
subst 22244 22245 21894 22250 22290
+ 22226 1
* 127 22292
+ 22242 268
= 22293 22294
spec 20816 22222 20817
spec 22295 5 22296
subst 22239 22241 21894 22291 22297
refl 22236
law 22299
subst 22238 22231 21894 22298 22300
+ 1 22233
= 22234 22302
refl 22232
law 22304
subst 22303 70 4918 9109 22305
subst 22235 22236 21900 22301 22306
spec 20816 1 20817
spec 4887 22223 22308
subst 22230 22232 21900 22307 22309
subst 22230 21900 21881 21917 22310
= 21874 268
= 21873 1
+ 22223 1
+ 22227 5
= 22315 1
+ 22222 13
+ 22226 8
+ 5 22292
= 22318 22319
* 17 2283
+ 22321 8
+ 22321 1
+ 5 22323
= 22322 22324
all 22325
spec 34 22222 2511
spec 22326 1 22327
spec 22320 5 22328
+ 22222 8
+ 22226 18
= 22331 22292
refl 22330
law 22333
subst 22332 8 13 12317 22334
+ 22227 1
+ 22226 25
= 22336 22337
+ 22321 5
+ 22339 1
= 22340 22322
all 22341
spec 23 22222 2511
spec 22342 5 22343
spec 22338 1 22344
subst 22316 22330 22317 22335 22345
subst 22316 22317 22224 22329 22346
= 21873 13
= 21872 1
* 5 21888
* 17 21891
= 22351 1
+ 5 22222
spec 3011 22222 3012
* 5 4918
+ 4553 22355
* 17 5424
+ 4867 22357
= 22358 1
+ 5 22355
+ 17 22357
= 22361 25
= 22357 1
* 64 17
spec 20910 17 20911
* 59 17
* 69 127
= 22367 1055
refl 22366
law 22369
subst 22368 59 64 21967 22370
= 1 22367
spec 84 17 21972
subst 22372 22366 22355 22373 22370
subst 22363 22366 22364 22371 22374
subst 22363 22364 22222 22365 22375
refl 22360
law 22377
subst 22362 22355 22222 22376 22378
+ 1 22357
= 22358 22380
refl 22356
law 22382
subst 22381 4553 5 4872 22383
subst 22359 22360 22353 22379 22384
spec 4884 4918 4890
subst 22352 22356 22353 22385 22386
subst 22352 22353 22223 22354 22387
= 21872 70
refl 433
law 22390
subst 22389 432 21888 22098 22391
subst 22349 22350 22223 22388 22392
refl 434
law 22394
subst 22348 433 22223 22393 22395
subst 22313 22314 22224 22347 22396
refl 435
law 22398
subst 22312 434 22224 22397 22399
subst 22221 22225 21881 22311 22400
refl 436
law 22402
subst 22220 435 21881 22401 22403
subst 21876 22202 22139 22219 22404
subst 21876 22139 21882 22201 22405
subst 21876 21882 438 22138 22406
gen 22407
gen 22408
gen 22409
mp 442 21870 22410
intro 22411
* 14296 5
* 17215 1
s 22414
= 22413 22415
imp 22416 89
all 22417
imp 22418 89
imp 22419 89
all 22420
imp 22421 89
= 58 394
imp 22423 89
all 22424
spec 18146 208 2511
spec 250 1 2511
mp 250 22426 22427
spec 9781 127 9794
+ 208 5
= 22430 17
spec 451 5 2511
+ 6 17
= 22433 1
+ 51 13
+ 183 5
= 1 22436
= 22436 1
+ 3003 5
= 22439 1
+ 51 18
= 22441 246
refl 3021
law 22443
subst 22442 8 13 12317 22444
spec 3019 1 3025
subst 22440 3021 22435 22445 22446
= 22436 13
refl 7
law 22449
subst 22448 6 2998 3066 22450
subst 22438 3020 22435 22447 22451
subst 22437 7 22435 22452 22450
+ 246 5
spec 3023 1 3024
spec 3022 5 22455
= 22433 42
refl 22430
law 22458
subst 22457 208 246 5470 22459
subst 22434 22454 22435 22456 22460
subst 22434 22435 7 22453 22461
subst 22434 7 17 2511 22462
mp 22431 22432 22463
intro 22464
mp 453 22429 22465
mp 17528 22466 2511
mp 1791 22428 22467
* 18287 5
s 21793
= 22469 22470
imp 22471 89
all 22472
imp 22473 89
imp 22474 89
all 22475
imp 22476 89
* 14296 1
* 14295 14295
* 14295 22479
s 22480
= 22478 22481
imp 22482 89
all 22483
= 246 14295
imp 22485 89
all 22486
imp 22487 89
spec 376 410 2511
= 246 598
imp 22490 89
all 22491
imp 22492 89
imp 259 22493
imp 10642 22494
spec 266 183 2511
spec 22495 394 22496
mp 10638 22497 19599
mp 3545 22498 2511
mp 22488 22489 22499
* 593 720
s 22501
* 22502 5
s 21778
= 22503 22504
imp 22505 89
all 22506
imp 22507 89
imp 22508 89
all 22509
imp 22510 89
* 591 17
* 591 18286
* 22512 22513
+ 22514 5
* 18287 22515
= 22516 22470
imp 22517 89
all 22518
imp 22519 89
* 313 14295
* 2967 22521
+ 22522 1
spec 22509 22523 2511
* 14296 22523
* 17215 22522
s 22526
= 22525 22527
spec 22518 22522 2511
= 22516 1
* 14296 22522
+ 22531 22478
* 18287 22514
+ 22533 22469
= 22534 1
+ 22531 22481
* 18286 18286
* 18286 22537
s 22538
+ 22533 22539
= 22540 1
* 543 22522
s 22542
+ 22531 22543
* 17153 22514
s 22545
+ 22533 22546
= 22547 1
+ 14296 543
* 22549 22522
s 22550
+ 18287 17153
* 22552 22514
s 22553
* 1 22514
s 22555
= 22554 22556
= 1 17243
= 17243 1
+ 313 183
* 22560 542
s 22561
+ 591 313
* 22563 549
s 22564
= 22565 1
+ 14295 543
s 22567
= 1 22552
+ 18287 1
+ 18286 1
s 22571
= 22570 22572
spec 11 14295 2511
spec 22573 543 22574
refl 22549
law 22576
subst 22569 22549 22568 22575 22577
= 22565 208
* 22563 1
+ 601 318
= 22580 22581
+ 593 5
* 22583 1
+ 18873 59
= 22584 22585
all 22586
spec 80 313 2511
spec 22587 183 22588
spec 22582 542 22589
refl 22562
law 22591
subst 22579 22561 22567 22590 22592
subst 22566 22568 22549 22578 22593
s 7867
= 17243 22595
+ 313 17
s 22597
= 1 22563
addS 313 17
law 22600
refl 22560
law 22602
subst 22599 22560 22598 22601 22603
= 593 208
+ 591 127
= 1 22606
refl 22597
law 22608
subst 22607 22597 142 2511 22609
refl 591
law 22611
subst 22605 142 22597 22610 22612
subst 20186 22598 22560 22604 22613
refl 17215
law 22615
subst 22596 591 22560 22614 22616
subst 22559 22562 22549 22594 22617
subst 22558 17215 22549 22618 22616
refl 22551
law 22620
subst 22557 22549 17215 22619 22621
+ 22531 22542
s 22623
+ 22533 22545
s 22625
= 22626 208
= 1 22553
* 22552 1
* 18287 1
* 17153 1
+ 22630 22631
= 22629 22632
+ 22502 5
* 22634 1
* 22502 1
+ 22636 59
= 22635 22637
all 22638
spec 80 14296 2511
spec 22639 543 22640
spec 22633 22522 22641
refl 22550
law 22643
subst 22628 22550 22623 22642 22644
refl 22624
law 22646
subst 22627 22623 22550 22645 22647
addS 22531 22542
law 22649
subst 22548 22624 22551 22648 22650
subst 22548 22551 22527 22622 22651
+ 22533 208
= 22540 22653
= 1 22545
= 22545 1
* 183 2967
* 542 22521
* 22657 22658
* 549 22513
* 1 22660
= 22661 22538
* 313 22512
= 1 22663
= 22663 1
* 313 10715
* 313 17
* 591 22667
= 22668 601
refl 22666
law 22670
subst 22669 10715 542 2511 22671
+ 22226 5424
+ 5518 22673
+ 5 22674
= 1 22668
= 22668 1
+ 5 5518
* 6398 22678
* 6449 20612
= 22680 1
+ 22678 22673
+ 20612 1
+ 17 21939
= 22683 22684
spec 19946 5518 19947
spec 22685 22673 22686
* 51 22678
* 127 22678
+ 22688 22689
* 51 20612
* 142 20612
+ 22691 22692
= 22693 1
+ 22678 22689
+ 20612 22692
= 22696 22683
= 22692 1
+ 5424 22226
+ 1 1955
= 21911 22700
spec 15 5424 2511
spec 22701 22226 22702
* 127 5518
+ 163 22704
* 142 1960
+ 161 22706
= 22707 1
+ 5424 22704
+ 1955 22706
= 22710 21911
= 22706 1
* 5 378
* 17 1823
= 22714 70
refl 22713
law 22716
subst 22715 378 1960 9579 22717
* 5424 17
spec 9489 17 9495
* 163 17
* 161 127
= 22722 1055
refl 22721
law 22724
subst 22723 163 5424 9499 22725
= 1 22722
spec 9505 17 9506
subst 22727 22721 22704 22728 22725
subst 22712 22721 22719 22726 22729
subst 22712 22719 22713 22720 22730
subst 22712 22713 22226 22718 22731
refl 22709
law 22733
subst 22711 22704 22226 22732 22734
+ 1 22706
= 22707 22736
refl 22705
law 22738
subst 22737 163 5424 9499 22739
subst 22708 22709 22699 22735 22740
* 142 25
+ 161 1729
= 22742 22743
spec 3353 5 3354
spec 22744 5518 22745
subst 22698 22705 22699 22741 22746
subst 22698 22699 22673 22703 22747
refl 22695
law 22749
subst 22697 22689 22673 22748 22750
+ 1 22692
= 22693 22752
= 22691 1
* 51 5518
+ 759 22755
+ 4901 21363
= 22757 1
+ 5 22755
+ 17 21363
= 22760 25
spec 56 5518 2511
refl 22759
law 22763
subst 22761 22755 5518 22762 22764
+ 1 21363
= 22757 22766
refl 22756
law 22768
subst 22767 759 5 4906 22769
subst 22758 22759 22678 22765 22770
spec 21383 5518 21389
subst 22754 22756 22678 22771 22772
refl 22690
law 22774
subst 22753 22688 22678 22773 22775
subst 22694 22695 22682 22751 22776
spec 21478 22678 21479
subst 22681 22690 22682 22777 22778
subst 22681 22682 22675 22687 22779
* 6398 10715
* 6449 22667
= 22782 21476
= 22667 1
* 3003 5
* 6398 17
= 22786 1
+ 759 69
+ 4901 378
= 22789 1
+ 5 69
+ 17 378
= 22792 25
refl 22791
law 22794
subst 22793 69 5518 8861 22795
= 22789 22251
refl 22788
law 22798
subst 22797 759 5 4906 22799
subst 22790 22791 22678 22796 22800
= 21458 21461
spec 3391 17 3392
spec 22802 5 22803
subst 22787 22788 22678 22801 22804
= 22667 4918
refl 10715
law 22807
subst 22806 183 3003 6439 22808
subst 22784 22785 22678 22805 22809
refl 22781
law 22811
subst 22783 10715 22678 22810 22812
* 1 22667
= 22668 22814
subst 22815 313 6398 20967 22671
subst 22677 22781 22679 22813 22816
subst 22677 22679 22675 22780 22817
subst 22676 22666 22675 22818 22671
+ 5 5424
* 3003 22820
+ 17 1955
* 6398 22822
= 22823 1
+ 5518 22226
+ 22820 22825
+ 1960 22321
+ 22822 22827
= 22828 1
+ 5424 22825
+ 5 22830
+ 1955 22827
+ 17 22832
= 22833 25
= 22832 1
+ 5518 22699
+ 1955 22321
+ 1960 22837
= 22838 21939
refl 22836
law 22840
subst 22839 22699 22673 22703 22841
+ 1955 21939
+ 1960 21911
= 22843 22844
+ 894 8
+ 894 1
+ 5 22847
= 22846 22848
all 22849
spec 34 5424 2511
spec 22850 5518 22851
spec 22845 22226 22852
subst 22835 22836 22674 22842 22853
refl 22831
law 22855
subst 22834 22830 22674 22854 22856
+ 22822 1
+ 17 21911
= 22858 22859
spec 19946 5424 19947
spec 22860 22825 22861
subst 22829 22831 22675 22857 22862
* 51 22820
* 17 22820
+ 22864 22865
* 51 22822
* 127 22822
+ 22867 22868
= 22869 1
+ 22820 22865
+ 22822 22868
= 22872 22858
= 22868 1
+ 69 22357
* 127 1955
+ 378 22876
= 22877 1
+ 5518 22357
+ 1960 22876
= 22880 21939
= 22876 1
* 5518 127
spec 11618 127 11619
* 378 142
= 22885 3396
refl 22367
law 22887
subst 22886 69 5518 8861 22888
= 1 22885
spec 11628 127 11629
subst 22890 22367 22357 22891 22888
subst 22882 22367 22883 22889 22892
subst 22882 22883 22226 22884 22893
refl 22879
law 22895
subst 22881 22357 22226 22894 22896
+ 1 22876
= 22877 22898
refl 22875
law 22900
subst 22899 69 5518 8861 22901
subst 22878 22879 22825 22897 22902
* 127 25
+ 378 268
= 22904 22905
spec 20816 5 20817
spec 22906 5424 22907
subst 22874 22875 22825 22903 22908
refl 22871
law 22910
subst 22873 22865 22825 22909 22911
+ 1 22868
= 22869 22913
= 22867 1
+ 759 22032
* 51 1955
+ 4901 22917
= 22918 1
+ 5 22032
+ 17 22917
= 22921 25
spec 56 5424 2511
refl 22920
law 22924
subst 22922 22032 5424 22923 22925
+ 1 22917
= 22918 22927
refl 22916
law 22929
subst 22928 759 5 4906 22930
subst 22919 22920 22820 22926 22931
spec 21383 5424 21389
subst 22915 22916 22820 22932 22933
refl 22866
law 22935
subst 22914 22864 22820 22934 22936
subst 22870 22871 22826 22912 22937
spec 22802 22820 22803
subst 22824 22866 22826 22938 22939
subst 22824 22826 22675 22863 22940
* 3003 2967
* 6398 22512
= 22943 21458
= 22512 1
* 6398 5
* 6449 17
= 22947 1
+ 759 163
+ 4901 161
= 22950 1
+ 5 163
+ 17 161
= 22953 25
refl 22952
law 22955
subst 22954 163 5424 9499 22956
+ 1 161
= 22950 22958
refl 22949
law 22960
subst 22959 759 5 4906 22961
subst 22951 22952 22820 22957 22962
spec 21478 5 21479
subst 22948 22949 22820 22963 22964
= 22512 4918
refl 2967
law 22967
subst 22966 313 6398 20967 22968
subst 22945 22946 22820 22965 22969
refl 22942
law 22971
subst 22944 2967 22820 22970 22972
* 1 22512
= 22663 22974
refl 22657
law 22976
subst 22975 183 3003 6439 22977
subst 22665 22942 22821 22973 22978
subst 22665 22821 22675 22941 22979
subst 22665 22675 22666 22819 22980
subst 22665 22666 14295 22672 22981
subst 22664 22657 14295 22982 22977
* 18286 1
= 22984 22538
= 1 22660
= 22660 1
* 542 313
* 22988 14295
* 549 591
* 22990 18286
* 1 18286
= 22991 22992
spec 11497 313 11498
refl 22989
law 22995
subst 22993 22988 14295 22994 22996
= 1 22991
* 22990 1
* 549 601
= 22999 23000
spec 11523 313 11524
spec 23001 14295 23002
subst 22998 22989 22658 23003 22996
subst 22987 22989 22479 22997 23004
refl 22658
law 23006
subst 22986 22658 22479 23005 23007
refl 22480
law 23009
subst 22985 22479 22658 23008 23010
subst 22662 14295 22657 22983 23011
* 22512 1
* 17153 23013
* 22663 2477
= 23014 23015
* 17199 59
* 598 3427
= 23017 23018
all 23019
* 15433 59
* 1028 70
= 23021 23022
all 23023
all 23024
spec 384 183 2511
spec 23025 542 23026
spec 23020 2967 23027
spec 23016 22521 23028
subst 22656 22659 22480 23012 23029
refl 22542
law 23031
subst 22655 22542 22480 23030 23032
refl 22536
law 23034
subst 22654 22480 22542 23033 23035
subst 22541 22544 22527 22652 23036
+ 22533 1
= 22534 23038
refl 22532
law 23040
subst 23039 22478 22481 2511 23041
subst 22535 22536 22527 23037 23042
+ 22514 1
* 18287 23044
+ 22533 22630
= 23045 23046
* 22502 8
+ 22503 22636
= 23048 23049
all 23050
spec 74 14296 2511
spec 23051 22522 23052
spec 23047 1 23053
subst 22530 22532 22527 23043 23054
mp 22528 22529 23055
intro 23056
mp 22520 22524 23057
intro 23058
mp 22511 2511 23059
intro 23060
gen 23061
mp 22484 22500 23062
intro 23063
dne 23064
mp 22477 2511 23065
intro 23066
gen 23067
mp 22425 22468 23068
intro 23069
dne 23070
mp 22422 2511 23071
intro 23072
gen 23073
mp 408 2511 23074
intro 23075
dne 23076
intro 23077
intro 23078
intro 23079
intro 23080
gen 23081
gen 23082
gen 23083
gen 23084
mp 431 22412 23085
intro 23086
* 1823 69
= 23088 1
* 127 83
* 127 69
* 142 23091
= 23092 1
* 127 20909
* 161 163
= 1 23095
spec 9505 70 9506
refl 380
law 23098
subst 23096 380 23094 23097 23099
= 23092 1729
= 23091 1
* 17 163
= 1 23103
= 23103 1
= 23103 70
refl 20909
law 23107
subst 23106 70 4918 9109 23108
subst 23105 22355 22222 22376 23109
subst 23104 20909 22222 23110 23108
* 17 64
= 22704 1
* 1 69
= 22713 59
refl 23114
law 23116
subst 23115 69 5518 8861 23117
* 4918 5
spec 9607 5 9608
* 70 5
= 22721 4918
refl 23121
law 23123
subst 23122 70 4918 9109 23124
= 1 22721
spec 9492 5 9618
subst 23126 23121 23112 23127 23124
subst 23113 23121 23119 23125 23128
subst 23113 23119 23114 23120 23129
subst 23113 23114 22222 23118 23130
= 23091 268
refl 83
law 23133
subst 23132 59 64 21967 23134
subst 23102 23112 22222 23131 23135
subst 23102 22222 20909 23111 23136
refl 23090
law 23138
subst 23101 83 20909 23137 23139
subst 23093 23094 380 23100 23140
spec 21299 59 21300
subst 23089 23090 380 23141 23142
gen 23143
gen 23144
gen 23145
gen 23146
mp 385 23087 23147
intro 23148
* 17 21877
s 23150
= 10718 23151
imp 23152 89
all 23153
imp 23154 89
s 59
* 6 23156
= 23157 371
spec 23153 23156 2511
s 64
* 208 23160
* 1 1
* 1 23162
s 23163
= 23161 23164
* 6 5
s 23166
* 1151 23167
= 23168 1
+ 23162 23163
+ 23162 23170
+ 23162 23171
+ 1 23172
+ 1 23173
+ 1 23174
+ 51 23175
+ 51 23176
* 208 208
* 208 23178
s 23179
* 6 6
* 6 23181
s 23182
= 1 23183
= 23183 1
+ 23176 51
+ 369 370
+ 369 23187
+ 369 23188
+ 5 23189
+ 5 23190
+ 5 23191
+ 51 23192
+ 23193 51
= 23194 1
+ 23175 51
+ 51 23196
+ 23192 51
+ 51 23198
= 23199 246
= 23198 1
+ 51 23174
+ 1 23202
spec 6747 23174 6749
+ 23174 51
+ 1 23205
+ 23191 51
+ 5 23207
= 23208 8
= 23207 1
+ 51 23173
+ 1 23211
spec 6747 23173 6749
+ 23173 51
+ 1 23214
+ 23190 51
+ 5 23216
= 23217 8
= 23216 1
+ 51 23172
+ 1 23220
spec 6747 23172 6749
+ 23172 51
+ 1 23223
+ 23189 51
+ 5 23225
= 23226 8
= 23225 1
+ 51 23171
+ 23162 23229
+ 369 246
+ 369 1
+ 51 23232
= 23231 23233
+ 21877 8
+ 21877 1
+ 5 23236
= 23235 23237
all 23238
spec 34 23162 2511
spec 23239 51 23240
spec 23234 23171 23241
+ 23171 51
+ 23162 23243
+ 23188 51
+ 369 23245
= 23246 23232
= 23245 1
+ 51 23170
+ 23162 23249
spec 23234 23170 23241
+ 23170 51
+ 23162 23252
+ 23187 51
+ 369 23254
= 23255 23232
= 23254 1
+ 51 23163
+ 23162 23258
spec 23234 23163 23241
+ 23163 51
+ 23162 23261
+ 370 51
+ 369 23263
= 23264 23232
+ 370 1
+ 1 370
= 23266 23267
spec 15 23163 2511
spec 23268 51 23269
refl 23262
law 23271
subst 23265 23261 23258 23270 23272
+ 23187 1
+ 369 23266
= 23274 23275
+ 21877 5
+ 23277 1
= 23278 23235
all 23279
spec 23 23162 2511
spec 23280 23163 23281
spec 23276 51 23282
subst 23257 23262 23259 23273 23283
subst 23257 23259 23249 23260 23284
refl 23253
law 23286
subst 23256 23252 23249 23285 23287
+ 23188 1
+ 369 23274
= 23289 23290
spec 23280 23170 23281
spec 23291 51 23292
subst 23248 23253 23250 23288 23293
subst 23248 23250 23229 23251 23294
refl 23244
law 23296
subst 23247 23243 23229 23295 23297
+ 23189 1
+ 369 23289
= 23299 23300
spec 23280 23171 23281
spec 23301 51 23302
subst 23228 23244 23230 23298 23303
subst 23228 23230 23220 23242 23304
refl 23224
law 23306
subst 23227 23223 23220 23305 23307
+ 23190 1
+ 5 23299
= 23309 23310
spec 22 23172 6760
spec 23311 51 23312
subst 23219 23224 23221 23308 23313
subst 23219 23221 23211 23222 23314
refl 23215
law 23316
subst 23218 23214 23211 23315 23317
+ 23191 1
+ 5 23309
= 23319 23320
spec 22 23173 6760
spec 23321 51 23322
subst 23210 23215 23212 23318 23323
subst 23210 23212 23202 23213 23324
refl 23206
law 23326
subst 23209 23205 23202 23325 23327
+ 23192 1
+ 5 23319
= 23329 23330
spec 22 23174 6760
spec 23331 51 23332
subst 23201 23206 23203 23328 23333
subst 23201 23203 23176 23204 23334
refl 23197
law 23336
subst 23200 23196 23176 23335 23337
+ 23193 1
+ 51 23329
= 23339 23340
spec 3023 23175 3024
spec 23341 51 23342
subst 23195 23197 23177 23338 23343
s 23176
= 1 23194
+ 23176 0
s 23347
+ 23193 0
s 23349
= 23350 208
add0 23176
law 23352
refl 23348
law 23354
subst 23351 23347 23176 23353 23355
addS 23176 0
law 23357
subst 23195 23348 23345 23356 23358
refl 23186
law 23360
subst 23346 23186 23345 23359 23361
= 23183 208
= 23182 1
+ 1 23162
+ 1 23365
+ 51 23366
* 246 23367
+ 5 369
+ 5 23369
+ 51 23370
* 2998 23371
= 23372 1
+ 1 23171
+ 23367 23374
+ 5 23188
+ 23371 23376
= 23377 1
+ 23366 23374
+ 51 23379
+ 23370 23376
+ 51 23381
= 23382 246
= 23381 1
+ 23365 23374
+ 1 23385
+ 23369 23376
+ 5 23387
= 23388 8
= 23387 1
+ 23162 23374
+ 1 23391
+ 369 23376
+ 5 23393
= 23394 8
+ 369 8
+ 5 23232
= 23396 23397
spec 23239 1 23240
spec 23398 23171 23399
refl 23392
law 23401
subst 23395 23391 23173 23400 23402
+ 23369 1
= 23404 23397
spec 22 23162 6760
spec 23405 23374 23406
subst 23390 23392 23174 23403 23407
refl 23386
law 23409
subst 23389 23385 23174 23408 23410
+ 23370 1
+ 5 23404
= 23412 23413
spec 22 23365 6760
spec 23414 23374 23415
subst 23384 23386 23175 23411 23416
refl 23380
law 23418
subst 23383 23379 23175 23417 23419
+ 23371 1
+ 51 23412
= 23421 23422
spec 3023 23366 3024
spec 23423 23374 23424
subst 23378 23380 23176 23420 23425
* 51 23367
* 1 23367
+ 23427 23428
* 51 23371
* 5 23371
+ 23430 23431
= 23432 1
+ 23367 23428
+ 23371 23431
= 23435 23421
= 23431 1
* 1 23366
+ 52 23438
* 5 23370
+ 4553 23440
= 23441 1
+ 1 23438
+ 5 23440
= 23444 8
= 23440 1
* 1 23365
+ 23162 23447
* 5 23369
+ 369 23449
= 23450 23232
* 5 8
+ 369 59
= 23452 23453
spec 73 1 4572
spec 23454 23162 23455
refl 23448
law 23457
subst 23451 23447 23170 23456 23458
spec 23454 23365 23455
subst 23446 23448 23171 23459 23460
refl 23443
law 23462
subst 23445 23438 23171 23461 23463
+ 1 23440
= 23441 23465
refl 23439
law 23467
subst 23466 52 1 4559 23468
subst 23442 23443 23374 23464 23469
spec 4571 23366 4573
subst 23437 23439 23374 23470 23471
refl 23434
law 23473
subst 23436 23428 23374 23472 23474
+ 1 23431
= 23432 23476
= 23430 1
* 51 23366
+ 17406 23479
* 51 23370
+ 17406 23481
= 23482 1
+ 51 23479
+ 51 23481
= 23485 246
= 23481 1
* 51 23365
+ 55 23488
* 51 23369
+ 759 23490
= 23491 1
+ 1 23488
+ 5 23490
= 23494 8
= 23490 1
* 51 23162
+ 55 23497
* 51 369
+ 759 23499
= 23500 1
+ 1 23497
+ 5 23499
= 23503 8
spec 56 23162 2511
refl 23502
law 23506
subst 23504 23497 23162 23505 23507
+ 1 23499
= 23500 23509
refl 23498
law 23511
subst 23510 55 1 4531 23512
subst 23501 23502 23365 23508 23513
spec 21387 1 21388
spec 21386 23162 23515
subst 23496 23498 23365 23514 23516
refl 23493
law 23518
subst 23495 23488 23365 23517 23519
+ 1 23490
= 23491 23521
refl 23489
law 23523
subst 23522 55 1 4531 23524
subst 23492 23493 23366 23520 23525
spec 21386 23365 23515
subst 23487 23489 23366 23526 23527
refl 23484
law 23529
subst 23486 23479 23366 23528 23530
+ 1 23481
= 23482 23532
refl 23480
law 23534
subst 23533 17406 51 17471 23535
subst 23483 23484 23367 23531 23536
spec 22050 23366 22051
subst 23478 23480 23367 23537 23538
refl 23429
law 23540
subst 23477 23427 23367 23539 23541
subst 23433 23434 23375 23475 23542
spec 3390 23367 5446
subst 23373 23429 23375 23543 23544
subst 23373 23375 23176 23426 23545
* 246 23178
* 2998 23181
= 23548 3388
= 23181 1
* 246 246
* 2998 2998
= 23552 1
+ 246 23365
spec 3022 23365 22455
* 1 246
+ 22048 23556
* 51 2998
* 5 2998
+ 23558 23559
= 23560 1
+ 246 23556
+ 2998 23559
= 23563 3020
= 23559 1
+ 52 23162
+ 4553 369
+ 1 369
= 23567 23568
refl 23566
law 23570
subst 23569 52 1 4559 23571
spec 4571 1 4573
subst 23565 23566 23365 23572 23573
refl 23562
law 23575
subst 23564 23556 23365 23574 23576
+ 1 23559
= 23560 23578
= 23558 1
+ 17406 759
= 23581 1
+ 51 759
= 23583 246
refl 4025
law 23585
subst 23584 55 1 4531 23586
= 23581 4535
refl 22049
law 23589
subst 23588 17406 51 17471 23590
subst 23582 4025 246 23587 23591
spec 22050 1 22051
subst 23580 22049 246 23592 23593
refl 23557
law 23595
subst 23579 22048 246 23594 23596
subst 23561 23562 23554 23577 23597
spec 3390 246 5446
subst 23553 23557 23554 23598 23599
subst 23553 23554 23367 23555 23600
* 246 208
* 2998 6
= 23603 3388
refl 23602
law 23605
subst 23604 208 246 5470 23606
* 1 6
= 23181 23608
refl 23178
law 23610
subst 23609 208 246 5470 23611
subst 23550 23602 23551 23607 23612
subst 23550 23551 23367 23601 23613
refl 23547
law 23615
subst 23549 23178 23367 23614 23616
* 1 23181
= 23182 23618
refl 23179
law 23620
subst 23619 208 246 5470 23621
subst 23364 23547 23368 23617 23622
subst 23364 23368 23176 23546 23623
refl 23180
law 23625
subst 23363 23179 23176 23624 23626
subst 23185 23345 23186 23362 23627
subst 23185 23186 23177 23344 23628
subst 23184 23180 23177 23629 23626
+ 51 23365
* 3076 23631
+ 51 23369
* 2999 23633
= 23634 1
+ 1 23374
+ 51 23636
+ 23631 23637
+ 5 23376
+ 51 23639
+ 23633 23640
= 23641 1
+ 23365 23637
+ 51 23643
+ 23369 23640
+ 51 23645
= 23646 246
= 23645 1
+ 23162 23637
+ 1 23649
+ 369 23640
+ 5 23651
= 23652 8
= 23651 1
+ 23162 23636
+ 51 23655
+ 369 23639
+ 51 23657
= 23658 246
= 23657 1
spec 23398 23374 23399
subst 23660 23392 23174 23403 23661
refl 23656
law 23663
subst 23659 23655 23174 23662 23664
spec 23234 23636 23241
subst 23654 23656 23202 23665 23666
refl 23650
law 23668
subst 23653 23649 23202 23667 23669
spec 23405 23637 23406
subst 23648 23650 23203 23670 23671
subst 23648 23203 23176 23204 23672
refl 23644
law 23674
subst 23647 23643 23176 23673 23675
+ 23633 1
+ 51 23404
= 23677 23678
spec 3023 23365 3024
spec 23679 23637 23680
subst 23642 23644 23177 23676 23681
* 51 23631
* 246 23631
+ 23683 23684
* 51 23633
* 2998 23633
+ 23686 23687
= 23688 1
+ 23631 23684
+ 23633 23687
= 23691 23677
= 23687 1
+ 1 23170
+ 23631 23694
+ 5 23187
+ 23633 23696
= 23697 1
+ 23365 23694
+ 51 23699
+ 23369 23696
+ 51 23701
= 23702 246
= 23701 1
+ 23162 23694
+ 1 23705
+ 369 23696
+ 5 23707
= 23708 8
spec 23398 23170 23399
refl 23706
law 23711
subst 23709 23705 23374 23710 23712
spec 23405 23694 23406
subst 23704 23706 23636 23713 23714
refl 23700
law 23716
subst 23703 23699 23636 23715 23717
spec 23679 23694 23680
subst 23698 23700 23637 23718 23719
* 1 23631
+ 23683 23721
* 5 23633
+ 23686 23723
= 23724 1
+ 23631 23721
+ 23633 23723
= 23727 23677
= 23723 1
+ 52 23447
+ 4553 23449
= 23731 1
+ 1 23447
+ 5 23449
= 23734 8
refl 23733
law 23736
subst 23735 23447 23170 23456 23737
+ 1 23449
= 23731 23739
refl 23730
law 23741
subst 23740 52 1 4559 23742
subst 23732 23733 23694 23738 23743
spec 4571 23365 4573
subst 23729 23730 23694 23744 23745
refl 23726
law 23747
subst 23728 23721 23694 23746 23748
+ 1 23723
= 23724 23750
= 23686 1
+ 17406 23488
+ 17406 23490
= 23754 1
+ 51 23488
+ 51 23490
= 23757 246
refl 23756
law 23759
subst 23758 23488 23365 23517 23760
= 23754 23521
refl 23753
law 23763
subst 23762 17406 51 17471 23764
subst 23755 23756 23631 23761 23765
spec 22050 23365 22051
subst 23752 23753 23631 23766 23767
refl 23722
law 23769
subst 23751 23683 23631 23768 23770
subst 23725 23726 23695 23749 23771
spec 3390 23631 5446
subst 23693 23722 23695 23772 23773
subst 23693 23695 23637 23720 23774
refl 23690
law 23776
subst 23692 23684 23637 23775 23777
+ 1 23687
= 23688 23779
refl 23685
law 23781
subst 23780 23683 23631 23768 23782
subst 23689 23690 23638 23778 23783
* 2999 1
+ 55 3388
= 23785 23786
spec 3391 246 3392
spec 23787 23631 23788
subst 23635 23685 23638 23784 23789
subst 23635 23638 23177 23682 23790
* 208 1
s 23792
* 3076 23793
* 2999 23167
= 23795 23785
= 23167 1
+ 23365 51
+ 23369 51
= 23799 1
+ 51 23162
+ 1 23801
spec 6747 23162 6749
+ 23162 51
+ 1 23804
+ 369 51
+ 5 23806
= 23807 8
= 23232 23568
spec 15 23162 2511
spec 23809 51 23810
refl 23805
law 23812
subst 23808 23804 23801 23811 23813
spec 23405 51 23406
subst 23800 23805 23802 23814 23815
subst 23800 23802 23631 23803 23816
s 23365
= 1 23799
+ 23365 0
s 23820
+ 23369 0
s 23822
= 23823 208
add0 23365
law 23825
refl 23821
law 23827
subst 23824 23820 23365 23826 23828
addS 23365 0
law 23830
subst 23800 23821 23818 23829 23831
refl 23798
law 23833
subst 23819 23798 23818 23832 23834
= 23167 208
= 23166 1
* 246 1
* 2998 5
= 23839 1
+ 55 23162
+ 759 369
= 23842 23568
refl 23841
law 23844
subst 23843 55 1 4531 23845
spec 3390 1 5446
subst 23840 23841 23365 23846 23847
= 23166 64
refl 23792
law 23850
subst 23849 208 246 5470 23851
subst 23837 23838 23365 23848 23852
refl 23793
law 23854
subst 23836 23792 23365 23853 23855
subst 23797 23818 23798 23835 23856
subst 23797 23798 23631 23817 23857
refl 23794
law 23859
subst 23796 23793 23631 23858 23860
* 1 23167
= 23168 23862
s 208
= 1151 1
+ 246 51
= 3002 1
+ 51 3214
= 3007 246
refl 23868
law 23870
subst 23869 3214 246 5453 23871
spec 3022 51 22455
subst 23867 23868 3076 23872 23873
s 246
= 1 3002
+ 246 0
s 23877
= 3031 208
add0 246
law 23880
refl 23878
law 23882
subst 23879 23877 246 23881 23883
addS 246 0
law 23885
subst 23867 23878 23875 23884 23886
refl 23866
law 23888
subst 23876 23866 23875 23887 23889
= 1151 208
refl 23864
law 23892
subst 23891 208 246 5470 23893
subst 23865 23875 23866 23890 23894
subst 23865 23866 3076 23874 23895
* 23864 23793
refl 23897
law 23898
subst 23863 23864 3076 23896 23899
subst 23169 23794 23632 23861 23900
subst 23169 23632 23177 23791 23901
subst 23169 23177 23180 23630 23902
subst 23165 208 5 12830 23903
mp 23158 23159 23904
intro 23905
mp 23155 2511 23906
intro 23907
gen 23908
mp 211 12823 23909
intro 23910
dne 23911
intro 23912
gen 23913
mp 377 23149 23914
intro 23915
spec 213 1 2511
mp 207 23917 10986
intro 23918
gen 23919
mp 368 23916 23920
intro 23921
imp 346 89
all 23923
= 18675 17
imp 23925 89
all 23926
imp 23927 89
imp 23928 89
imp 646 23929
imp 23930 89
imp 23931 89
all 23932
imp 23933 89
spec 330 5517 2511
spec 23934 17 23935
imp 654 89
all 23937
imp 23938 89
spec 23937 1 2511
imp 18682 654
* 411 1
+ 23942 5
= 23943 542
imp 23944 89
all 23945
imp 23946 89
imp 23947 89
imp 13969 23948
imp 23949 89
imp 23950 13978
all 23951
= 339 549
imp 23953 89
all 23954
imp 23955 89
imp 23956 89
imp 337 23957
imp 23958 89
= 549 348
imp 23960 89
all 23961
imp 23962 89
imp 23963 89
imp 337 23964
imp 23965 89
imp 23959 23966
all 23967
all 23968
spec 359 127 2511
spec 23969 17 23970
spec 23952 5 23971
spec 23941 1 23972
mp 346 23973 2511
mp 355 23940 23974
intro 23975
mp 23939 2511 23976
intro 23977
gen 23978
mp 23924 23936 23979
intro 23980
dne 23981
gen 23982
gen 23983
gen 23984
mp 366 23922 23985
intro 23986
mp 345 2511 18821
intro 23988
dne 23989
mp 337 2511 23990
mp 343 2511 2511
intro 23992
intro 23993
mp 345 2511 23994
intro 23995
dne 23996
spec 494 1 2511
= 1 18834
subst 23999 339 142 2511 18842
subst 3747 339 348 18843 24000
mp 349 23998 24001
intro 24002
mp 496 2511 24003
intro 24004
gen 24005
mp 342 23997 24006
intro 24007
dne 24008
mp 352 23991 24009
intro 24010
intro 24011
gen 24012
gen 24013
gen 24014
gen 24015
mp 360 23987 24016
intro 24017
= 319 183
imp 24019 89
all 24020
imp 24021 89
imp 24022 89
imp 317 24023
imp 24024 89
imp 24025 89
all 24026
imp 24027 89
imp 329 24028
all 24029
= 12835 0
imp 24031 89
all 24032
imp 24033 89
imp 24034 89
imp 12834 24035
imp 24036 89
imp 24037 89
all 24038
imp 24039 89
ind 329
+ 58 0
= 24042 0
imp 24043 89
all 24044
imp 24045 89
imp 24046 89
imp 250 24047
imp 24048 89
spec 24038 0 2511
mp 250 2511 22427
* 208 0
+ 24052 0
= 24053 0
spec 24044 0 2511
* 6 0
+ 24056 0
= 24057 1
mul0 208
law 24059
add0 24052
law 24061
subst 24058 24052 0 24060 24062
mp 24054 24055 24063
intro 24064
mp 24046 24051 24065
intro 24066
mp 24049 24050 24067
intro 24068
mp 24040 24041 24069
+ 601 5
= 24071 313
imp 24072 89
all 24073
imp 24074 89
imp 24075 89
imp 9773 24076
imp 24077 89
imp 24078 89
all 24079
imp 24080 89
mp 323 2511 2511
intro 24082
intro 24083
mp 325 2511 24084
intro 24085
dne 24086
+ 18873 5
= 24088 591
imp 24089 89
all 24090
imp 24091 89
imp 24092 89
imp 12861 24093
imp 24094 89
imp 24095 89
all 24096
imp 24097 89
= 6 313
imp 24099 89
= 14224 591
imp 24101 89
all 24102
imp 24103 89
+ 601 183
= 24105 313
imp 24106 89
all 24107
imp 24108 89
imp 24109 89
imp 24104 24110
imp 24111 89
spec 24096 6 2511
imp 3047 89
= 1308 5
imp 24115 89
all 24116
imp 24117 89
imp 24114 24118
imp 9789 24119
spec 225 6 2511
spec 24120 313 24121
mp 18058 24122 2511
mp 24100 24123 2511
mp 24104 2511 24124
+ 318 6
= 24126 183
spec 24107 1 2511
+ 598 183
= 24129 1
s 319
s 18864
= 24132 208
refl 24131
law 24134
subst 24133 319 17 2511 24135
addS 318 5
law 24137
subst 24130 24131 183 24136 24138
mp 24127 24128 24139
intro 24140
mp 24109 24125 24141
intro 24142
mp 24112 24113 24143
intro 24144
mp 24098 2511 24145
intro 24146
+ 601 0
= 24148 313
imp 24149 89
all 24150
imp 24151 89
imp 24152 89
imp 10642 24153
imp 24154 89
spec 24096 0 2511
spec 250 127 2511
mp 10642 2511 24157
* 313 208
+ 24159 0
= 24160 183
spec 24150 208 2511
+ 19283 0
= 24163 1
+ 318 313
= 19128 1
+ 64 1
+ 64 183
= 24167 24168
= 1 591
= 1 183
subst 24171 6 313 2511 15346
refl 313
law 24173
subst 24170 313 6 24172 24174
+ 58 6
refl 24176
law 24177
subst 24169 6 313 24175 24178
subst 24166 24126 183 24139 24179
mulS 313 1
law 24181
add0 24159
law 24183
subst 24164 24159 24165 24182 24184
subst 24164 24165 183 24180 24185
mp 24161 24162 24186
intro 24187
mp 24152 24158 24188
intro 24189
mp 24155 24156 24190
intro 24191
mp 24098 2511 24192
intro 24193
mp 24100 24147 24194
intro 24195
dne 24196
mp 24098 2511 24197
intro 24198
gen 24199
mp 322 24087 24200
intro 24201
dne 24202
intro 24203
mp 325 2511 19019
intro 24205
dne 24206
mp 317 24204 24207
mp 24081 2511 24208
intro 24209
gen 24210
mp 328 2511 24211
intro 24212
dne 24213
intro 24214
gen 24215
mp 24030 24070 24216
gen 24217
mp 331 24018 24218
intro 24219
= 8 313
imp 24221 89
all 24222
imp 24223 89
imp 24224 298
imp 259 24225
all 24226
imp 24227 302
imp 24228 89
imp 24229 89
imp 259 24230
imp 24231 89
imp 24232 89
all 24233
imp 24234 89
imp 310 24235
all 24236
imp 1579 298
imp 259 24238
all 24239
imp 24240 215
imp 24241 89
imp 24242 89
imp 259 24243
imp 24244 89
imp 24245 89
all 24246
imp 24247 89
ind 310
= 59 183
imp 24250 89
all 24251
imp 24252 89
imp 1579 24253
imp 259 24254
all 24255
imp 117 89
imp 24256 24257
imp 24258 89
imp 24259 89
imp 250 24260
imp 24261 89
spec 24246 208 2511
= 246 0
imp 24264 89
all 24265
imp 24266 89
spec 196 0 2511
spec 10651 1 10652
spec 10650 0 24269
mp 259 24270 2511
mp 1579 24271 2511
mp 24267 24268 24272
intro 24273
dne 24274
intro 24275
intro 24276
gen 24277
mp 24256 2511 24278
mp 117 24279 18657
intro 24280
mp 24259 24051 24281
intro 24282
mp 24262 24263 24283
intro 24284
mp 24248 24249 24285
= 8 591
imp 24287 89
all 24288
imp 24289 89
imp 24290 298
imp 259 24291
all 24292
imp 665 89
imp 24293 24294
imp 24295 89
imp 24296 89
imp 259 24297
imp 24298 89
imp 24299 89
all 24300
imp 24301 89
* 5 183
= 246 24303
imp 24304 89
all 24305
imp 24306 89
* 17 313
= 59 24308
imp 24309 89
all 24310
imp 24311 89
imp 24224 24312
imp 259 24313
all 24314
= 128 24303
imp 24316 89
all 24317
imp 24318 89
imp 24319 89
imp 24315 24320
imp 24321 89
imp 24322 89
imp 24307 24323
imp 24324 89
spec 24300 23608 2511
spec 266 1 2511
spec 265 6 24327
mp 259 24328 2511
spec 250 5 2511
mp 11006 24329 24330
mp 24307 2511 24331
imp 24171 89
spec 9013 183 9015
imp 393 446
imp 259 24335
spec 24336 1 2511
mp 259 24337 2511
spec 281 17 9774
spec 224 183 19380
mp 24224 24340 2511
mp 24333 24341 2511
mp 317 24339 24342
mp 294 24338 24343
mp 298 24334 24344
mp 24312 2511 24345
intro 24346
= 64 24303
spec 24310 5 2511
= 4918 24308
subst 1547 1 183 2511 4252
* 1 313
= 318 24352
spec 66 183 2511
spec 24353 5 24354
subst 24350 183 1 24351 24355
mp 24348 24349 24356
intro 24357
mp 24312 2511 24358
intro 24359
mp 24333 24347 24360
intro 24361
dne 24362
intro 24363
intro 24364
gen 24365
mp 24315 2511 24366
= 8 24303
imp 24368 89
all 24369
imp 24370 89
spec 13693 1 13694
spec 19528 23608 24372
mp 136 24373 2511
spec 289 1 2511
spec 288 6 24375
mp 11006 24376 24330
mp 24371 24374 24377
mp 24319 24367 24378
intro 24379
mp 24322 24332 24380
intro 24381
mp 24325 24326 24382
intro 24383
intro 24384
mp 136 2511 2511
intro 24386
intro 24387
mp 303 2511 24388
intro 24389
dne 24390
mp 136 24385 24391
intro 24392
mp 301 2511 2511
intro 24394
intro 24395
mp 303 2511 24396
intro 24397
dne 24398
mp 301 24393 24399
intro 24400
mp 304 2511 2511
intro 24402
intro 24403
mp 306 2511 24404
intro 24405
dne 24406
mp 304 24401 24407
intro 24408
mp 306 2511 18024
intro 24410
dne 24411
mp 259 24409 24412
intro 24413
mp 307 24414 2511
mp 24302 2511 24415
intro 24416
gen 24417
mp 309 2511 24418
intro 24419
dne 24420
intro 24421
gen 24422
mp 24237 24286 24423
gen 24424
mp 312 24220 24425
intro 24426
+ 4867 1
= 24428 69
imp 24429 89
all 24430
imp 24431 89
= 25 4867
imp 24433 89
all 24434
imp 24435 89
= 128 3329
imp 24437 89
all 24438
imp 24439 89
+ 3329 1
= 24441 5
imp 24442 89
all 24443
imp 24444 89
imp 24445 136
imp 24440 24446
spec 19529 4553 19530
spec 24447 59 24448
= 5 4553
spec 19383 4553 19384
= 1 4867
refl 4553
law 24453
subst 24452 4553 5 4872 24454
mp 24450 24451 24455
mp 24436 24449 24456
= 24441 163
imp 24458 89
all 24459
imp 24460 89
imp 259 24461
imp 9663 24462
= 162 1727
imp 24464 89
all 24465
imp 24466 89
imp 123 24467
imp 19572 24468
all 24469
= 10235 163
imp 24471 89
all 24472
imp 24473 89
imp 123 24474
imp 10691 24475
all 24476
all 24477
spec 172 5 2511
spec 24478 5 24479
spec 24470 51 24480
spec 24463 1 24481
mp 9659 24482 9685
mp 259 24483 2511
mp 24432 24457 24484
intro 24485
gen 24486
gen 24487
mp 290 24427 24488
intro 24489
+ 3008 1
= 24491 3006
imp 24492 89
all 24493
imp 24494 89
= 6474 18
imp 24496 89
all 24497
imp 24498 89
imp 24499 19526
all 24500
spec 181 5 2511
spec 24501 1 24502
spec 179 51 24503
= 184 3006
imp 24505 89
all 24506
imp 24507 89
= 24491 183
imp 24509 89
all 24510
imp 24511 89
+ 6425 1
= 24513 313
imp 24514 89
all 24515
imp 24516 89
= 24513 5
imp 24518 89
all 24519
imp 24520 89
imp 9789 24521
imp 24517 24522
+ 6461 1
= 24524 17
imp 24525 89
all 24526
imp 24527 89
= 24524 5
imp 24529 89
all 24530
imp 24531 89
imp 123 24532
imp 24528 24533
all 24534
spec 140 3006 2511
spec 24535 6 24536
spec 24523 3214 24537
= 3006 6
imp 3049 24521
spec 125 3006 2511
spec 24540 6 24541
subst 24171 6 2998 3066 15346
subst 3049 2998 6 24543 3013
mp 24539 24542 24544
mp 24512 24538 24545
= 7 3006
imp 24547 89
all 24548
imp 24549 89
imp 201 9789
imp 10703 24551
spec 13916 208 13917
spec 24552 3214 24553
mp 188 24554 2511
= 208 3214
imp 5451 201
spec 125 208 2511
spec 24557 3214 24558
subst 5454 3214 246 5453 5468
subst 5451 246 3214 24560 5470
mp 24556 24559 24561
mp 24550 24555 24562
mp 24508 24546 24563
mp 24495 24504 24564
intro 24565
gen 24566
gen 24567
mp 283 24490 24568
intro 24569
= 1729 378
imp 24571 89
all 24572
imp 24573 89
* 127 64
= 24575 69
spec 24572 64 2511
* 142 5518
= 24578 1
* 268 5
* 1727 17
= 24581 4918
refl 24580
law 24583
subst 24582 268 17 2511 24584
= 1 24581
spec 7969 5 7975
subst 24586 24580 24575 24587 24584
subst 24579 24580 69 24585 24588
mp 24576 24577 24589
intro 24590
mp 24574 2511 24591
intro 24592
gen 24593
mp 271 2511 24594
intro 24595
dne 24596
intro 24597
gen 24598
gen 24599
gen 24600
mp 280 24570 24601
intro 24602
+ 17406 1
= 24604 69
imp 24605 89
all 24606
imp 24607 89
= 246 17406
imp 24609 89
all 24610
imp 24611 89
= 24604 5
imp 24613 89
all 24614
imp 24615 89
imp 24616 259
imp 24612 24617
spec 10651 17406 10652
spec 24618 59 24619
= 51 17406
imp 13540 259
spec 125 51 2511
spec 24622 17406 24623
= 1 17406
refl 17406
law 24626
subst 24625 17406 51 17471 24627
mp 24621 24624 24628
mp 24612 24620 24629
= 24604 163
imp 24631 89
all 24632
imp 24633 89
imp 259 24634
imp 523 24635
= 19579 1727
imp 24637 89
all 24638
imp 24639 89
imp 123 24640
imp 389 24641
all 24642
spec 19594 5 19595
spec 24643 51 24644
spec 24636 1 24645
mp 255 24646 2511
mp 259 24647 2511
mp 24608 24630 24648
intro 24649
intro 24650
gen 24651
gen 24652
mp 267 24603 24653
intro 24654
gen 11012
mp 251 24655 24656
intro 24657
imp 132 89
= 236 235
= 235 9457
imp 24661 9844
imp 17528 24662
= 9457 236
imp 24664 1838
imp 19526 24665
all 24666
spec 241 5 2511
spec 24667 17 24668
spec 24663 1 24669
imp 24294 393
spec 221 17 2511
spec 24671 5 24672
mp 24659 24673 2511
mp 405 24670 24674
* 127 6
= 1 24676
refl 235
law 24678
subst 24677 235 236 2511 24679
mp 24660 24675 24680
subst 1627 5 17 24681 6359
mp 37 2511 24682
intro 24683
= 9457 235
imp 24685 15253
imp 147 24686
* 142 208
= 24688 236
imp 24689 10451
imp 12369 24690
all 24691
spec 241 17 2511
spec 24692 5 24693
spec 24687 1 24694
mp 132 24695 2511
mp 237 24696 2511
mp 37 2511 24697
intro 24698
mp 24659 24684 24699
intro 24700
dne 24701
intro 24702
gen 24703
gen 24704
gen 24705
mp 245 24658 24706
intro 24707
= 23608 0
= 142 143
= 1 20189
refl 6020
law 24712
subst 24711 6020 127 10180 24713
subst 24710 0 1 10984 24714
subst 3617 128 17 2511 24715
intro 24716
= 24167 0
= 20644 0
imp 24719 206
spec 233 64 2511
spec 24720 1 24721
+ 5518 5
= 24723 1
= 1 24303
mulS 1 5
law 24726
refl 23608
law 24728
subst 24725 23608 24167 24727 24729
subst 24724 23608 0 2511 24730
mp 24718 24722 24731
mp 206 24717 24732
intro 24733
+ 24676 23608
+ 24676 0
= 24735 24736
+ 1 24303
= 24738 5456
= 24303 0
imp 24739 24740
+ 1 24308
= 24742 13
= 24308 5
imp 24743 24744
all 24745
spec 46 23608 2511
spec 24746 0 24747
spec 24741 24676 24748
* 142 183
+ 24750 24303
= 24751 1
* 128 6
* 6473 183
= 24754 1
* 17 6
* 127 183
= 24757 1
+ 24750 0
= 1 24759
add0 24676
law 24761
refl 24736
law 24763
subst 24760 24736 24676 24762 24764
= 1 24750
refl 24676
law 24767
subst 24766 24676 24756 2511 24768
subst 24758 24676 24736 24765 24769
* 1 183
= 24754 24771
refl 24753
law 24773
subst 24772 128 17 2511 24774
subst 24755 24756 24736 24770 24775
+ 5424 127
+ 64 24777
+ 1 24778
= 1 24754
* 5434 2998
* 6742 3003
= 24782 1
+ 1 64
+ 24784 24777
+ 22678 1
+ 5 20644
= 24786 24787
spec 22 64 6760
spec 24788 24777 24789
* 1 2998
* 127 2998
+ 24791 24792
* 5 3003
* 142 3003
+ 24794 24795
= 24796 1
+ 24784 24792
+ 22678 24795
= 24799 24786
= 24795 1
spec 6718 5424 6719
+ 3329 163
+ 3331 161
= 24804 1
+ 127 163
+ 142 161
= 24807 143
refl 24806
law 24809
subst 24808 163 5424 9499 24810
= 24804 22958
refl 24803
law 24813
subst 24812 3329 127 3337 24814
subst 24805 24806 5425 24811 24815
spec 3349 5 3355
subst 24801 24803 5425 24816 24817
subst 24801 5425 24777 24802 24818
refl 24798
law 24820
subst 24800 24792 24777 24819 24821
+ 1 24795
= 24796 24823
= 24794 1
+ 52 64
+ 4553 5518
= 24827 5531
refl 24826
law 24829
subst 24828 52 1 4559 24830
spec 4571 5 4573
subst 24825 24826 24784 24831 24832
refl 24793
law 24834
subst 24824 24791 24784 24833 24835
subst 24797 24798 24785 24822 24836
* 6742 1
+ 59 1729
= 24838 24839
spec 79 127 20099
spec 24840 2998 24841
subst 24783 24793 24785 24837 24842
subst 24783 24785 24779 24790 24843
* 5434 6
* 6742 183
= 24846 24838
refl 24845
law 24848
subst 24847 6 2998 3066 24849
subst 24772 128 5434 6720 24774
subst 24755 24845 24781 24850 24851
subst 24755 24781 24779 24844 24852
subst 24780 24753 24779 24853 24774
+ 24777 24784
+ 1955 142
+ 24856 22678
= 24857 1
+ 64 127
+ 1 24859
+ 5424 24860
+ 5518 142
+ 5 24862
+ 1955 24863
= 24864 1
+ 5424 24859
+ 1 24866
+ 1955 24862
+ 5 24868
= 24869 8
+ 1955 20644
+ 5518 21911
= 24871 24872
spec 22850 64 22851
spec 24873 127 24874
refl 24867
law 24876
subst 24870 24866 24778 24875 24877
spec 22850 1 22851
spec 21913 24859 24879
subst 24865 24867 24779 24878 24880
+ 127 24784
+ 5424 24882
+ 142 22678
+ 1955 24884
= 24885 21911
= 24884 1
+ 127 64
+ 1 24888
+ 142 5518
+ 5 24890
= 24891 8
spec 6718 64 6719
refl 24889
law 24894
subst 24892 24888 24859 24893 24895
spec 6456 64 20417
subst 24887 24889 24860 24896 24897
refl 24883
law 24899
subst 24886 24882 24860 24898 24900
+ 24856 1
+ 1955 143
= 24902 24903
+ 894 5
+ 24905 1
= 24906 22846
all 24907
spec 23 5424 2511
spec 24908 127 24909
spec 24904 24784 24910
subst 24858 24883 24861 24901 24911
subst 24858 24861 24779 24881 24912
+ 24777 23608
+ 24856 24303
= 24915 24902
= 24303 1
= 24303 59
subst 24918 6 2998 3066 24729
subst 24917 24791 24784 24833 24919
refl 24914
law 24921
subst 24916 23608 24784 24920 24922
= 24751 24738
= 24750 1
= 24750 1729
subst 24926 6 2998 3066 24768
subst 24925 24792 24777 24819 24927
refl 24735
law 24929
subst 24924 24676 24777 24928 24930
subst 24752 24914 24855 24923 24931
subst 24752 24855 24779 24913 24932
subst 24752 24779 24753 24854 24933
subst 24752 24753 24736 24776 24934
mp 24737 24749 24935
mp 24709 24734 24936
mp 15253 2511 24937
intro 24938
gen 24939
mp 131 2511 24940
intro 24941
dne 24942
intro 24943
intro 24944
gen 24945
gen 24946
gen 24947
mp 242 24708 24948
intro 24949
+ 5 208
= 24951 0
= 208 0
imp 24952 24953
imp 232 24954
all 24955
= 5456 0
imp 24957 10962
ind 232
mp 24958 24959 10978
= 9 0
nz 8
law 24962
s 18
= 24964 1
+ 17 6
= 1 24966
addS 5 1
law 24968
refl 24951
law 24970
subst 24967 24951 9 24969 24971
subst 24965 24951 0 2511 24972
mp 24961 24963 24973
intro 24974
dne 24975
intro 24976
intro 24977
gen 24978
mp 24956 24960 24979
gen 24980
mp 234 24950 24981
intro 24982
spec 13916 1 13917
spec 9791 5 24984
spec 14559 1 14560
mp 123 24986 2511
mp 202 24987 2511
mp 201 24985 24988
mp 219 24989 2511
mp 13898 13899 24990
intro 24991
dne 24992
intro 24993
intro 24994
gen 24995
gen 24996
mp 230 24983 24997
intro 24998
mp 207 23917 2511
= 592 127
imp 25001 89
all 25002
imp 25003 89
spec 25002 1 2511
+ 591 5
= 25006 1
= 1 148
refl 150
law 25009
subst 25008 150 17 2511 25010
subst 1607 17 150 25011 3320
= 25006 143
+ 6398 1
+ 6449 5
= 25015 1
+ 6449 1
= 25017 6725
spec 3023 127 3024
spec 25018 1 25019
subst 25016 6452 6709 6723 25020
= 25006 13
refl 695
law 25023
subst 25022 313 6398 20967 25024
subst 25007 25014 6709 25021 25025
subst 25007 6709 6706 6740 25026
subst 25013 208 5 12830 25027
subst 25007 150 17 25012 25028
mp 9782 25005 25029
intro 25030
mp 25004 2511 25031
intro 25032
gen 25033
mp 211 25000 25034
intro 25035
dne 25036
mp 9785 2511 25037
intro 25038
= 127 128
subst 25040 0 1 10984 6026
subst 2573 25 5 2511 25041
mp 37 2511 25042
intro 25043
dne 25044
mp 9785 2511 25045
intro 25046
mp 207 25039 25047
intro 25048
dne 25049
mp 9785 2511 25050
intro 25051
gen 25052
mp 122 2511 25053
intro 25054
dne 25055
intro 25056
intro 25057
gen 25058
gen 25059
mp 226 24999 25060
intro 25061
imp 201 89
= 8 183
imp 25064 89
all 25065
imp 25066 89
imp 25063 25067
all 25068
imp 221 25069
all 25070
imp 112 89
imp 25072 1579
all 25073
ind 221
mp 112 2511 10915
intro 25076
dne 25077
intro 25078
gen 25079
mp 25074 25075 25080
spec 190 1 2511
spec 189 17 25082
spec 24671 1 2511
imp 665 10672
spec 190 17 2511
spec 25085 1 25086
mp 136 25087 2511
subst 10646 208 5 12830 25088
mp 9785 2511 25089
intro 25090
mp 302 25084 25091
mp 294 25083 25092
subst 24290 208 5 12830 25093
mp 9694 2511 25094
intro 25095
gen 25096
mp 211 25000 25097
intro 25098
dne 25099
mp 25067 2511 25100
intro 25101
spec 112 6 2511
subst 24224 0 1 10984 25103
mp 25067 2511 25104
intro 25105
mp 207 25102 25106
intro 25107
dne 25108
intro 25109
gen 25110
intro 25111
gen 25112
mp 25071 25081 25113
mp 222 25062 25114
intro 25115
imp 24953 89
= 6 208
imp 25118 89
all 25119
imp 25120 89
imp 25117 25121
imp 213 25122
all 25123
imp 10962 89
= 0 208
imp 25126 89
all 25127
imp 25128 89
imp 25125 25129
ind 213
mp 10962 2511 9816
intro 25132
dne 25133
intro 25134
mp 25130 25131 25135
= 208 208
spec 25119 1 2511
refl 208
law 25139
mp 25137 25138 25140
intro 25141
intro 25142
intro 25143
gen 25144
mp 25124 25136 25145
mp 214 25116 25146
intro 25147
mp 201 24985 2511
spec 125 1 2511
spec 124 5 25150
subst 1627 5 1 2511 6359
mp 1547 25151 25152
mp 219 25149 25153
mp 13898 13899 25154
intro 25155
intro 25156
gen 25157
gen 25158
mp 205 25148 25159
intro 25160
nz 1
law 25162
= 24951 3050
+ 1 6
= 25165 5456
= 6 0
imp 25166 25167
+ 1 183
= 25169 13
= 183 5
imp 25170 25171
all 25172
spec 46 208 2511
spec 25173 0 25174
spec 25168 5 25175
= 24966 1
subst 22438 5 3050 6030 2511
+ 17 2998
= 25179 1
+ 17 246
= 25181 3018
spec 20258 51 20259
spec 25182 1 25183
subst 25180 3021 22435 22445 25184
= 24966 25
subst 25186 208 246 5470 24971
subst 25177 6746 22435 25185 25187
subst 25177 22435 7 22453 25188
subst 25177 7 3050 25178 25189
mp 25164 25176 25190
mp 24953 25163 25191
mp 89 2511 25192
intro 25193
gen 25194
mp 194 2511 25195
intro 25196
dne 25197
intro 25198
gen 25199
mp 197 25161 25200
intro 25201
spec 10701 1 2511
+ 313 5
= 25204 208
= 1 150
refl 25
law 25207
subst 25206 25 5 2511 25208
subst 1627 5 25 25209 6359
= 25204 1
+ 51 42
s 25
s 150
= 1 25214
= 25214 1
+ 42 51
+ 11853 51
= 25218 1
+ 1 3003
spec 6747 17 6749
+ 1 3008
+ 5 6425
= 25223 8
refl 25222
law 25225
subst 25224 3008 3003 6424 25226
+ 11853 1
= 25228 20256
spec 22 17 6760
spec 25229 51 25230
subst 25219 25222 25220 25227 25231
subst 25219 25220 25212 25221 25232
s 42
= 1 25218
+ 42 0
s 25236
+ 11853 0
s 25238
= 25239 208
add0 42
law 25241
refl 25237
law 25243
subst 25240 25236 42 25242 25244
addS 42 0
law 25246
subst 25219 25237 25234 25245 25247
refl 25217
law 25249
subst 25235 25217 25234 25248 25250
= 25214 208
refl 25213
law 25253
subst 25252 25 42 11888 25254
subst 25216 25234 25217 25251 25255
subst 25216 25217 25212 25233 25256
subst 25215 25213 25212 25257 25254
+ 6398 5
= 25259 1
+ 51 150
= 25261 246
refl 3018
law 25263
subst 25262 25 42 11888 25264
= 25014 6452
spec 3023 17 3024
spec 25266 1 25267
subst 25260 3018 25212 25265 25268
= 25204 13
refl 184
law 25271
subst 25270 183 3003 6439 25272
subst 25211 3017 25212 25269 25273
subst 25211 25212 25213 25258 25274
subst 25205 25 5 25210 25275
mp 185 25203 25276
intro 25277
mp 10703 2511 25278
intro 25279
gen 25280
mp 122 2511 25281
intro 25282
dne 25283
intro 25284
gen 25285
gen 25286
mp 191 25202 25287
intro 25288
spec 145 1 2511
+ 128 5
= 25291 18
= 6474 128
= 6473 127
imp 25293 25294
= 17586 8
= 17585 5
imp 25296 25297
all 25298
spec 40 128 2511
spec 25299 17 25300
spec 25295 5 25301
+ 6473 17
= 25303 1
+ 1 11853
+ 148 5
= 1 25306
= 25306 1
+ 6392 5
= 25309 1
+ 5 5434
spec 32 127 20274
+ 17 6473
= 25313 25
refl 20256
law 25315
subst 25314 128 5434 6720 25316
+ 6392 1
+ 17 143
= 25318 25319
spec 19946 127 19947
spec 25320 1 25321
subst 25310 20256 25311 25317 25322
subst 25310 25311 25305 25312 25323
= 25306 13
refl 174
law 25326
subst 25325 150 11853 12173 25327
subst 25308 25228 25305 25324 25328
subst 25307 174 25305 25329 25327
+ 5434 5
+ 6742 17
= 25332 1
+ 1 150
+ 5 148
= 25335 8
refl 25334
law 25337
subst 25336 150 11853 12173 25338
spec 6759 5 6761
subst 25333 25334 25305 25339 25340
= 25303 42
refl 25291
law 25343
subst 25342 128 5434 6720 25344
subst 25304 25331 25305 25341 25345
subst 25304 25305 174 25330 25346
subst 25304 174 18 2511 25347
mp 25292 25302 25348
mp 129 25290 25349
intro 25350
mp 147 2511 25351
intro 25352
gen 25353
mp 177 2511 25354
intro 25355
dne 25356
intro 25357
gen 25358
gen 25359
gen 25360
mp 182 25289 25361
intro 25362
+ 2110 1
= 25364 161
imp 25365 89
all 25366
imp 25367 89
+ 7884 1
= 25369 2110
imp 25370 89
all 25371
imp 25372 89
+ 5424 1729
+ 2110 25374
= 25375 161
spec 25371 25374 2511
+ 1955 64
+ 7884 25378
= 25379 1055
= 1 19836
refl 505
law 25382
subst 25381 505 142 2511 25383
subst 10247 142 505 25384 10821
* 19836 5
+ 1955 25386
+ 7884 25387
* 19836 1
= 25388 25389
= 1 6473
subst 25391 128 17 2511 6546
subst 1607 17 128 25392 3320
= 25388 1
+ 5424 894
+ 7809 25395
+ 64 25396
* 505 128
* 19836 6473
= 1 25399
= 25399 1
+ 5 394
* 25402 5434
+ 17 542
* 25404 6742
= 25405 1
+ 64 5424
+ 7809 894
+ 25407 25408
+ 5518 1955
+ 934 5486
+ 25410 25411
= 25412 1
+ 5424 25408
+ 64 25414
+ 1955 25411
+ 5518 25416
= 25417 20644
+ 1955 19916
+ 934 21911
= 25419 25420
spec 22850 7809 22851
spec 25421 894 25422
refl 25415
law 25424
subst 25418 25414 25396 25423 25425
+ 25410 1
= 25427 24872
spec 20754 5424 20755
spec 25428 25408 25429
subst 25413 25415 25397 25426 25430
* 5 5434
* 394 5434
+ 25432 25433
* 17 6742
* 542 6742
+ 25435 25436
= 25437 1
+ 25407 25433
+ 25410 25436
= 25440 25427
= 25436 1
+ 1696 2110
+ 2443 7884
= 25444 1
+ 7809 2110
+ 934 7884
= 25447 19916
spec 20478 127 20479
refl 25446
law 25450
subst 25448 2110 894 25449 25451
+ 1 7884
= 25444 25453
refl 25443
law 25455
subst 25454 1696 7809 20480 25456
subst 25445 25446 25408 25452 25457
spec 12637 1 12638
spec 6990 127 25459
subst 25442 25443 25408 25458 25460
refl 25439
law 25462
subst 25441 25433 25408 25461 25463
+ 1 25436
= 25437 25465
= 25435 1
+ 59 5424
+ 69 1955
= 25469 22700
refl 25468
law 25471
subst 25470 59 64 21967 25472
spec 4888 1 4889
spec 72 127 25474
subst 25467 25468 25407 25473 25475
refl 25434
law 25477
subst 25466 25432 25407 25476 25478
subst 25438 25439 25409 25464 25479
* 25404 1
+ 70 2445
= 25481 25482
* 150 1
+ 268 59
= 25484 25485
all 25486
spec 80 5 2511
spec 25487 394 25488
spec 25483 5434 25489
subst 25406 25434 25409 25480 25490
subst 25406 25409 25397 25431 25491
* 25402 128
* 25404 6473
= 25494 25481
refl 25493
law 25496
subst 25495 128 5434 6720 25497
* 1 6473
= 25399 25499
spec 11957 5 11958
refl 25398
law 25502
subst 25500 505 25402 25501 25503
subst 25401 25493 25403 25498 25504
subst 25401 25403 25397 25492 25505
subst 25400 25398 25397 25506 25503
+ 7809 5424
+ 64 25508
+ 894 25509
+ 934 1955
+ 5518 25511
+ 5486 25512
= 25513 1
+ 894 25508
+ 64 25515
+ 5486 25511
+ 5518 25517
= 25518 20644
= 25517 1
+ 894 5424
+ 7809 25521
+ 5486 1955
+ 934 25523
= 25524 19916
+ 5486 1
+ 1 5486
= 25526 25527
spec 15 894 2511
spec 25528 5424 25529
refl 25522
law 25531
subst 25525 25521 25395 25530 25532
+ 5486 19916
+ 934 25526
= 25534 25535
+ 2275 8
+ 2275 1
+ 5 25538
= 25537 25539
all 25540
spec 34 894 2511
spec 25541 7809 25542
spec 25536 5424 25543
subst 25520 25522 25396 25533 25544
refl 25516
law 25546
subst 25519 25515 25396 25545 25547
+ 5486 20644
+ 5518 25526
= 25549 25550
spec 25541 64 25542
spec 25551 25508 25552
subst 25514 25516 25397 25548 25553
* 505 1
+ 5424 25555
+ 894 25556
+ 5486 25387
= 25558 25526
= 25387 1
+ 64 7809
+ 5424 25561
+ 5518 934
+ 1955 25563
= 25564 1
+ 5424 7809
+ 64 25566
+ 1955 934
+ 5518 25568
= 25569 20644
spec 22701 7809 22702
refl 25567
law 25572
subst 25570 25566 25508 25571 25573
spec 24873 7809 24874
subst 25565 25567 25509 25574 25575
= 25387 21911
= 25386 1
* 25402 1
* 25404 5
= 25580 1
+ 59 1696
+ 69 2443
= 25583 1
+ 64 1696
+ 5518 2443
= 25586 20644
refl 25585
law 25588
subst 25587 1696 7809 20480 25589
= 25583 12608
refl 25582
law 25592
subst 25591 59 64 21967 25593
subst 25584 25585 25561 25590 25594
spec 25483 1 25489
subst 25581 25582 25561 25595 25596
= 25386 64
refl 25555
law 25599
subst 25598 505 25402 25501 25600
subst 25578 25579 25561 25597 25601
refl 25556
law 25603
subst 25577 25555 25561 25602 25604
subst 25560 25562 25509 25576 25605
refl 25557
law 25607
subst 25559 25556 25509 25606 25608
+ 1 25387
= 25388 25610
+ 2110 25556
refl 25612
law 25613
subst 25611 2110 894 25449 25614
subst 25394 25557 25510 25609 25615
subst 25394 25510 25397 25554 25616
subst 25394 25397 25398 25507 25617
subst 25390 128 17 25393 25618
subst 25380 505 142 25385 25619
mp 25376 25377 25620
intro 25621
mp 25373 2511 25622
intro 25623
gen 25624
mp 131 2511 25625
intro 25626
dne 25627
mp 25368 2511 25628
intro 25629
gen 25630
mp 146 2511 25631
intro 25632
dne 25633
intro 25634
intro 25635
gen 25636
gen 25637
gen 25638
gen 25639
mp 173 25363 25640
intro 25641
+ 2242 1
= 25643 148
imp 25644 89
all 25645
imp 25646 89
+ 2113 1
= 25648 2242
imp 25649 89
all 25650
imp 25651 89
+ 2242 8
= 25653 148
spec 25650 8 2511
+ 2113 18
= 25656 5434
+ 19836 1
= 25656 25658
= 25656 1
+ 5 6446
+ 1 25661
+ 505 128
+ 19836 6473
= 1 25664
= 25664 1
+ 25402 5434
+ 25404 6742
= 25668 1
+ 1 6446
+ 5 25670
spec 32 6446 20274
+ 394 5434
+ 5 25673
+ 542 6742
+ 17 25675
= 25676 25
= 25675 1
+ 1 2242
+ 5 2113
= 25680 8
spec 11957 127 11958
refl 25679
law 25683
subst 25681 2242 6446 25682 25684
+ 549 8
+ 5 3122
= 25686 25687
all 25688
spec 34 394 2511
spec 25689 1 25690
spec 6416 127 25691
subst 25678 25679 25670 25685 25692
refl 25674
law 25694
subst 25677 25673 25670 25693 25695
+ 25404 1
+ 17 2536
= 25697 25698
spec 19946 394 19947
spec 25699 5434 25700
subst 25669 25674 25671 25696 25701
subst 25669 25671 25662 25672 25702
+ 25402 128
+ 25404 6473
= 25705 25697
refl 25704
law 25707
subst 25706 128 5434 6720 25708
+ 1 6473
= 25664 25710
refl 25663
law 25712
subst 25711 505 25402 25501 25713
subst 25666 25704 25667 25709 25714
subst 25666 25667 25662 25703 25715
subst 25665 25663 25662 25716 25713
+ 6446 13
+ 142 542
+ 25719 12295
= 25720 1
+ 1 25402
+ 127 25722
+ 5 25404
+ 142 25724
= 25725 1
+ 127 25402
+ 1 25727
+ 142 25404
+ 5 25729
= 25730 8
+ 142 25
= 25732 25319
spec 6730 5 6731
spec 25733 394 25734
refl 25728
law 25736
subst 25731 25727 25661 25735 25737
spec 6456 25402 20417
subst 25726 25728 25662 25738 25739
+ 394 13
+ 127 25741
+ 542 12295
+ 142 25743
= 25744 143
= 25743 1
+ 1 505
+ 5 19836
= 25748 8
refl 25747
law 25750
subst 25749 505 25402 25501 25751
spec 6416 5 25691
subst 25746 25747 25722 25752 25753
refl 25742
law 25755
subst 25745 25741 25722 25754 25756
+ 25719 1
+ 142 2536
= 25758 25759
= 12361 6727
all 25761
spec 23 127 2511
spec 25762 394 25763
spec 25760 13 25764
subst 25721 25742 25723 25757 25765
subst 25721 25723 25662 25740 25766
+ 6446 8
+ 25719 18
= 25769 25758
refl 25768
law 25771
subst 25770 8 13 12317 25772
+ 1 18
= 25656 25774
refl 25653
law 25776
subst 25775 2242 6446 25682 25777
subst 25660 25768 25718 25773 25778
subst 25660 25718 25662 25767 25779
subst 25660 25662 25663 25717 25780
subst 25659 128 17 25393 25781
subst 25657 505 142 25385 25782
mp 25654 25655 25783
intro 25784
mp 25652 2511 25785
intro 25786
gen 25787
mp 131 2511 25788
intro 25789
dne 25790
mp 25647 2511 25791
intro 25792
gen 25793
mp 146 2511 25794
intro 25795
dne 25796
intro 25797
intro 25798
gen 25799
gen 25800
gen 25801
gen 25802
mp 160 25642 25803
intro 25804
= 6454 17
spec 10689 8 2511
+ 394 18
= 25808 1
= 25808 13
= 1 17585
subst 25811 6473 127 2511 17709
subst 3312 127 6473 25812 3314
+ 1 6742
+ 17585 5
= 1 25815
= 25815 1
+ 17872 5
= 25818 1
+ 5 6717
spec 32 142 20274
+ 17 505
= 25822 25
spec 6405 1 6406
refl 6455
law 25825
subst 25823 143 6717 25824 25826
+ 17872 1
+ 17 2519
= 25828 25829
spec 19946 142 19947
spec 25830 1 25831
subst 25819 6455 25820 25827 25832
subst 25819 25820 25814 25821 25833
= 25815 13
spec 6405 5 6406
refl 6474
law 25837
subst 25835 6473 6742 25836 25838
subst 25817 6758 25814 25834 25839
subst 25816 6474 25814 25840 25838
+ 142 13
+ 394 12295
= 25843 1
+ 5 17585
= 25845 8
refl 25710
law 25847
subst 25846 6473 6742 25836 25848
spec 6417 1 6418
spec 6729 5 25850
subst 25844 25710 25814 25849 25851
= 25808 2519
refl 6454
law 25854
subst 25853 8 13 12317 25855
subst 25809 25842 25814 25852 25856
subst 25809 25814 6474 25841 25857
subst 25810 6473 127 25813 25858
subst 25809 128 17 25393 25859
mp 25806 25807 25860
intro 25861
mp 10691 2511 25862
intro 25863
gen 25864
mp 131 2511 25865
intro 25866
dne 25867
mp 19526 2511 25868
intro 25869
gen 25870
mp 131 2511 25871
intro 25872
dne 25873
intro 25874
intro 25875
gen 25876
gen 25877
gen 25878
mp 141 25805 25879
intro 25880
spec 121 0 2511
= 3052 1
subst 25883 5 1 2511 3056
mp 17562 25882 25884
intro 25885
intro 25886
gen 25887
gen 25888
mp 126 25881 25889
intro 25890
= 3214 208
spec 115 51 2511
subst 1545 208 246 5470 25140
subst 5455 246 208 25894 5453
mp 25892 25893 25895
intro 25896
gen 25897
mp 118 25891 25898
intro 25899
spec 110 1 2511
mp 3 25901 10381
intro 25902
gen 25903
mp 113 25900 25904
intro 25905
= 5456 1
spec 105 0 2511
mp 25907 25908 5460
intro 25909
gen 25910
mp 108 25906 25911
intro 25912
* 1 0
= 25914 0
spec 100 0 2511
mul0 1
law 25917
mp 25915 25916 25918
intro 25919
gen 25920
mp 103 25913 25921
intro 25922
spec 95 1 2511
mp 56 25924 4531
intro 25925
gen 25926
mp 98 25923 25927
intro 25928
spec 90 51 2511
mp 53 25930 4559
intro 25931
gen 25932
mp 93 25929 25933
intro 25934
* 69 208
* 17 236
= 25936 25937
imp 84 25938
all 25939
* 59 0
* 5 25914
= 25941 25942
ind 84
* 69 0
= 25945 1
= 10168 70
= 1 10964
refl 25914
law 25949
subst 25948 25914 0 25918 25950
refl 10964
law 25952
subst 25947 0 25914 25951 25953
= 1 10168
mul0 5
law 25956
subst 25955 10964 0 25957 25953
subst 5915 10964 25942 25954 25958
mul0 59
law 25960
subst 25946 0 25942 25959 25961
mp 25943 25944 25962
* 378 6
= 25964 1
+ 82 69
* 378 5
+ 25967 378
= 25968 1
+ 83 69
+ 23091 378
= 25971 1
+ 59 5
* 17 25973
+ 69 17
* 127 25975
= 25976 268
= 1 24756
mulS 5 1
law 25979
refl 236
law 25981
subst 25978 236 25973 25980 25982
refl 25974
law 25984
subst 25977 25973 236 25983 25985
= 1 25976
* 127 1592
+ 23091 268
= 25988 25989
spec 20816 59 20817
spec 25990 5 25991
subst 25987 25974 25970 25992 25985
subst 25972 25974 25937 25986 25993
= 25968 22251
refl 25966
law 25996
subst 25995 82 83 2511 25997
subst 25969 25970 25937 25994 25998
mulS 69 1
law 26000
subst 25965 25966 25937 25999 26001
intro 26002
gen 26003
mp 25940 25963 26004
gen 26005
gen 26006
mp 87 25935 26007
intro 26008
* 2210 5
= 26010 1
* 1 18
* 5 2210
= 26013 1
+ 4918 64
+ 5424 5518
= 26016 1
+ 70 64
+ 163 5518
= 26019 10128
spec 66 1 2511
spec 65 5 26021
refl 26018
law 26023
subst 26020 64 59 26022 26024
= 26016 5531
spec 65 17 26021
refl 26015
law 26028
subst 26026 4918 70 26027 26029
subst 26017 26018 77 26025 26030
* 5 128
+ 5424 59
= 26032 26033
spec 73 17 4572
spec 26034 5 26035
subst 26014 26015 77 26031 26036
* 2210 1
* 1 2210
= 26038 26039
spec 66 18 2511
spec 26040 1 26041
subst 26011 26012 77 26037 26042
gen 26043
gen 26044
gen 26045
mp 81 26009 26046
intro 26047
* 17 24951
+ 69 235
= 26049 26050
imp 72 26051
all 26052
* 5 5456
+ 59 10964
= 26054 26055
ind 72
* 17 3050
= 26058 1
= 69 1
+ 59 0
+ 69 0
= 26062 1592
refl 26061
law 26064
subst 26063 0 10964 25958 26065
= 1 26062
add0 59
law 26068
subst 26067 26061 59 26069 26065
subst 26060 26061 26055 26066 26070
= 26058 70
refl 26054
law 26073
subst 26072 5456 1 5460 26074
subst 26059 59 26055 26071 26075
mp 26056 26057 26076
* 127 24966
= 26078 1
* 17 9
* 127 24964
= 26081 1
+ 68 17
* 127 18
+ 26084 127
= 26085 1
+ 71 17
+ 378 163
+ 26088 127
= 26089 1
+ 70 17
+ 69 26091
+ 163 127
+ 378 26093
= 26094 1792
mulS 17 1
law 26096
subst 24677 235 26091 26097 24679
refl 26092
law 26099
subst 26095 26091 235 26098 26100
+ 26088 1
+ 378 10128
= 26102 26103
+ 10432 1
+ 1823 8
= 26105 26106
all 26107
spec 23 69 2511
spec 26108 70 26109
spec 26104 17 26110
subst 26090 26092 26050 26101 26111
= 26085 5434
refl 26083
law 26114
subst 26113 68 71 2511 26115
subst 26086 26087 26050 26112 26116
mulS 17 8
law 26118
subst 26082 26083 26050 26117 26119
= 26078 268
refl 26049
law 26122
subst 26121 24951 9 24969 26123
subst 26079 26080 26050 26120 26124
intro 26125
gen 26126
mp 26053 26077 26127
gen 26128
gen 26129
mp 75 26048 26130
intro 26131
= 236 5517
imp 65 26133
all 26134
= 25914 48
ind 65
= 10964 1
subst 26138 0 48 5387 25918
mp 26136 26137 26139
= 24756 1
= 25975 1
spec 62 1 2511
spec 61 5 26143
subst 5523 5517 5521 26144 5541
= 25975 42
refl 25973
law 26147
subst 26146 59 64 2511 26148
subst 26142 5521 5517 26145 26149
subst 26141 25973 5517 26150 25980
intro 26151
gen 26152
mp 26135 26140 26153
gen 26154
mp 67 26132 26155
intro 26156
* 6 208
+ 236 208
= 26158 26159
imp 61 26160
all 26161
+ 25914 0
= 24052 26163
ind 61
= 24056 1
+ 10964 0
= 1 26167
add0 25914
law 26169
refl 26163
law 26171
subst 26168 26163 25914 26170 26172
subst 5915 25914 26163 26173 25951
subst 26166 0 26163 26174 24060
mp 26164 26165 26175
* 183 6
= 26177 1
+ 10715 183
= 26179 1
+ 60 6
+ 69 5
+ 26182 183
= 26183 1
+ 60 5
s 26185
+ 26182 17
s 26187
= 26188 1
+ 25973 1
s 26190
+ 25975 5
s 26192
= 26193 1
+ 25973 208
+ 25975 6
= 26196 25165
refl 26195
law 26198
subst 26197 25973 236 25983 26199
= 1 26196
addS 25973 1
law 26202
subst 26201 26195 26191 26203 26199
subst 26194 26195 26159 26200 26204
= 26188 208
+ 26182 1
+ 1592 5
= 26207 26208
+ 475 1
+ 1792 5
= 26210 26211
all 26212
spec 29 59 2511
spec 26213 1 26214
spec 26209 5 26215
refl 26186
law 26217
subst 26206 26185 26190 26216 26218
subst 26189 26191 26159 26205 26219
addS 60 5
law 26221
subst 26184 26186 26159 26220 26222
= 26179 25169
subst 26224 58 60 2511 24178
subst 26180 26181 26159 26223 26225
mulS 6 1
law 26227
subst 26178 24176 26159 26226 26228
intro 26229
gen 26230
mp 26162 26176 26231
gen 26232
mp 63 26157 26233
intro 26234
* 51 208
= 26236 208
imp 56 26237
all 26238
= 13779 0
ind 56
mp 26240 26241 13858
* 51 6
= 26243 1
+ 55 51
+ 759 51
= 26246 1
+ 55 0
s 26248
+ 759 0
s 26250
= 26251 1
s 55
= 760 208
refl 26253
law 26255
subst 26254 55 1 2511 26256
= 26251 208
add0 55
law 26259
refl 26249
law 26261
subst 26258 26248 55 26260 26262
subst 26252 26253 208 26257 26263
addS 55 0
law 26265
subst 26247 26249 208 26264 26266
mulS 51 1
law 26268
subst 26244 26245 208 26267 26269
intro 26270
gen 26271
mp 26239 26242 26272
mp 57 26235 26273
intro 26274
= 4553 1
+ 25914 1
+ 10964 5
= 26278 1
= 26278 13
refl 26277
law 26281
subst 26280 25914 0 25918 26282
subst 26279 2 1 10381 26283
mulS 1 0
law 26285
subst 26276 26277 1 26284 26286
gen 26287
mp 54 26275 26288
intro 26289
* 0 208
= 26291 0
imp 49 26292
all 26293
* 0 0
= 26295 0
ind 49
mul0 0
law 26298
mp 26296 26297 26299
* 0 6
= 26301 1
+ 48 0
+ 5362 0
= 26304 1
add0 48
law 26306
subst 26305 48 0 2511 26307
mulS 0 1
law 26309
subst 26302 26303 0 26308 26310
intro 26311
gen 26312
mp 26294 26300 26313
mp 50 26290 26314
intro 26315
= 128 25
imp 26317 15253
= 143 8
imp 26319 10451
all 26320
spec 40 17 2511
spec 26321 5 26322
spec 26318 1 26323
= 150 1
= 11853 1
spec 14 5 5452
subst 26326 13 8 26327 2511
subst 26325 42 8 26328 11888
mp 36 26324 26329
intro 26330
gen 26331
gen 26332
gen 26333
mp 47 26316 26334
intro 26335
+ 17 208
= 26337 24951
imp 26338 37
imp 38 26339
all 26340
= 3050 5456
imp 26342 119
ind 38
subst 25883 5456 1 5460 2511
subst 1839 3050 1 26345 6030
intro 26346
mp 26343 26344 26347
= 25213 9
inj 25 8
law 26350
+ 127 6
= 26352 1
subst 26353 24951 9 24969 2511
= 1 26352
addS 17 1
law 26356
refl 26337
law 26358
subst 26355 26337 25213 26357 26359
subst 25216 26337 9 26354 26360
mp 26349 26351 26361
mp 36 2511 26362
intro 26363
intro 26364
gen 26365
mp 26341 26348 26366
gen 26367
gen 26368
mp 41 26336 26369
intro 26370
+ 127 18
= 26372 1
+ 2210 5
= 26374 1
+ 12295 1
+ 12415 1
= 26377 20671
spec 19946 17 19947
spec 26378 1 26379
= 26374 13
spec 5435 5 5436
refl 19
law 26383
subst 26381 18 12295 26382 26384
subst 26375 26376 31 26380 26385
= 1 26374
+ 2210 1
= 26388 20670
spec 6476 5 6477
spec 26389 1 26390
subst 26387 19 20 26391 26384
subst 26373 19 31 26386 26392
gen 26393
gen 26394
gen 26395
mp 35 26371 26396
intro 26397
+ 17 13
+ 150 17
= 1 26400
spec 6476 1 6477
spec 19945 5 26402
refl 26
law 26404
subst 26401 26 26399 26403 26405
= 26372 128
refl 20
law 26408
subst 26407 8 13 12317 26409
subst 26373 26399 26 26406 26410
subst 26375 20 26 26411 26391
gen 26412
gen 26413
gen 26414
mp 30 26398 26415
intro 26416
+ 18 208
+ 17 24951
= 26418 26419
imp 21 26420
all 26421
+ 8 0
+ 5 5456
= 26423 26424
ind 21
+ 18 0
= 26427 1
= 18 25
= 1 3050
refl 5456
law 26431
subst 26430 5456 1 5460 26432
refl 8
law 26434
subst 26429 1 5456 26433 26435
add0 8
law 26437
subst 26428 8 26424 26436 26438
mp 26425 26426 26439
+ 2210 6
= 26441 1
s 19
s 26374
= 26444 1
s 20
s 26372
= 26447 1
+ 17 9
+ 127 24964
= 26450 128
refl 26449
law 26452
subst 26451 9 24951 24972 26453
= 1 26450
addS 17 8
law 26456
subst 26455 26449 26446 26457 26453
subst 26448 26449 26419 26454 26458
= 26444 208
refl 26443
law 26461
subst 26460 19 20 2511 26462
subst 26445 26446 26419 26459 26463
addS 18 1
law 26465
subst 26442 26443 26419 26464 26466
intro 26467
gen 26468
mp 26422 26440 26469
gen 26470
gen 26471
mp 24 26417 26472
intro 26473
= 24951 22430
imp 14 26475
all 26476
= 5456 2
ind 14
= 1 12351
refl 2
law 26481
subst 26480 2 1 10381 26482
subst 17562 1 2 26483 5460
mp 26478 26479 26484
s 13
= 1 22433
spec 11 1 2511
spec 10 5 26488
subst 26487 22430 26486 26489 22459
= 24964 208
refl 9
law 26492
subst 26491 8 13 2511 26493
subst 24965 26486 22430 26490 26494
subst 25177 9 22430 26495 24969
intro 26496
gen 26497
mp 26477 26485 26498
gen 26499
mp 16 26474 26500
intro 26501
+ 6 208
s 24951
= 26503 26504
imp 10 26505
all 26506
+ 208 0
= 26508 5457
ind 10
+ 6 0
= 26511 1
subst 25118 1 5456 26433 25140
add0 208
law 26514
subst 26512 208 5457 26513 26515
mp 26509 26510 26516
+ 183 6
= 26518 1
s 7
s 22436
= 26521 1
s 9
s 24964
= 26524 208
refl 26523
law 26526
subst 26525 9 24951 24972 26527
= 26521 208
refl 26520
law 26530
subst 26529 7 9 2511 26531
subst 26522 26523 26504 26528 26532
addS 6 1
law 26534
subst 26519 26520 26504 26533 26535
intro 26536
gen 26537
mp 26507 26517 26538
gen 26539
mp 12 26502 26540
intro 26541
+ 0 208
= 26543 208
imp 3 26544
all 26545
= 13873 0
ind 3
mp 26547 26548 13875
+ 0 6
= 26550 1
s 2
s 12351
= 26553 208
refl 26552
law 26555
subst 26554 2 1 2511 26556
addS 0 1
law 26558
subst 26551 26552 208 26557 26559
intro 26560
gen 26561
mp 26546 26549 26562
mp 4 26542 26563"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n1) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n5)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n1 * n7)) = ((Nat.succ 0) + (n1 * n8))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n5) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n6)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + (n1 * n8)) = ((Nat.succ 0) + (n1 * n9))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n6 : Nat, (((n2 + n6) = n5) → False)) → False))) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n4))))))))))) → ((((∀ n0 : Nat, ((((((Nat.succ 0) = 0) → (n0 = 0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ 0)) → False)) → False) → ((((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (Nat.succ 0)) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n2 + ((Nat.succ 0) * n3)) = ((Nat.succ 0) + ((Nat.succ 0) * n4))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = (Nat.succ 0)) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + ((Nat.succ 0) * n4)) = ((Nat.succ 0) + ((Nat.succ 0) * n5))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False))) → False)) → False)) → False)) → False) → (n0 = (Nat.succ 0)))) → ((∀ n0 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n0 = 0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n2 + ((Nat.succ (Nat.succ 0)) * n3)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + ((Nat.succ (Nat.succ 0)) * n4)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False))) → False)) → False)) → False)) → False) → (n0 = (Nat.succ 0)))) → False)) → False) → False)) → False) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n1) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n1 * n6)) = ((Nat.succ 0) + (n1 * n7))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n5)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n1 * n7)) = ((Nat.succ 0) + (n1 * n8))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = n4) → False)) → False))) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((Nat.succ (Nat.succ 0)) * n2) = n3))))))))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n0 = (Nat.succ (Nat.succ 0))) → False) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n1) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n1)))))))) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) ∧ (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n1)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n5)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n5))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) → (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n1 * n7)) = ((Nat.succ 0) + (n1 * n8)))))))))) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = n5)) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n6)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n6))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + (n1 * n8)) = ((Nat.succ 0) + (n1 * n9)))))))))) → (∃ n6 : Nat, ((n2 + n6) = n5))))))) → ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (Nat.succ (Nat.succ 0)))) → (n3 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (n2 = n4))))))))))) ∧ ((∀ n0 : Nat, (((((Nat.succ 0) = 0) → (n0 = 0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ 0))) → (((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) ∧ (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (Nat.succ 0))) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n2 + ((Nat.succ 0) * n3)) = ((Nat.succ 0) + ((Nat.succ 0) * n4)))))))))) ∧ (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = (Nat.succ 0))) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + ((Nat.succ 0) * n4)) = ((Nat.succ 0) + ((Nat.succ 0) * n5)))))))))) → (∃ n2 : Nat, ((n0 + n2) = n1))))))) → (n0 = (Nat.succ 0)))) ∧ (∀ n0 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n0 = 0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) → (((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) ∧ (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n2 + ((Nat.succ (Nat.succ 0)) * n3)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ 0)) * n4)))))))))) ∧ (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + ((Nat.succ (Nat.succ 0)) * n4)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ 0)) * n5)))))))))) → (∃ n2 : Nat, ((n0 + n2) = n1))))))) → (n0 = (Nat.succ 0)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = n0)) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n1)))))))) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) ∧ (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n1)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n1 * n6)) = ((Nat.succ 0) + (n1 * n7)))))))))) ∧ (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) ∧ (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n1)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n5)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n5))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) → (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n1 * n7)) = ((Nat.succ 0) + (n1 * n8)))))))))) → (∃ n5 : Nat, ((n2 + n5) = n4))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (((Nat.succ (Nat.succ 0)) * n2) = n3))))))))))) :=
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
