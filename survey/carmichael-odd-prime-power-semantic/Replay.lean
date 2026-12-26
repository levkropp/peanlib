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
v n4
s 5
= 4 6
bot
imp 7 8
all 9
imp 10 8
v n1
* 12 3
v n5
s 14
= 13 15
imp 16 8
all 17
imp 18 8
= 3 1
imp 20 8
= 3 6
imp 21 22
imp 19 23
all 24
imp 25 8
imp 11 26
imp 27 8
s 2
+ 29 3
= 30 6
imp 31 8
all 32
imp 33 8
* 1 12
s 35
= 4 36
imp 37 8
all 38
imp 39 8
v n2
* 3 36
+ 42 1
= 41 43
imp 44 8
all 45
imp 46 8
imp 47 8
imp 40 48
imp 49 8
s 41
+ 51 3
v n7
= 52 53
imp 54 8
all 55
imp 56 8
s 12
+ 58 3
v n3
* 51 60
s 61
= 59 62
imp 63 8
all 64
imp 65 8
* 3 62
+ 67 12
= 5 68
imp 69 8
all 70
imp 71 8
imp 72 8
imp 66 73
imp 74 8
v n8
s 76
* 12 77
s 78
+ 79 3
s 51
* 81 60
s 82
= 80 83
imp 84 8
all 85
imp 86 8
* 3 83
+ 88 78
= 5 89
imp 90 8
all 91
imp 92 8
imp 93 8
imp 87 94
imp 95 8
imp 75 96
imp 57 97
all 98
all 99
+ 6 3
* 15 12
s 102
= 101 103
imp 104 8
all 105
imp 106 8
* 3 103
+ 108 5
= 41 109
imp 110 8
all 111
imp 112 8
imp 113 8
imp 107 114
imp 115 8
imp 116 8
imp 100 117
imp 118 8
imp 119 8
imp 50 120
imp 121 8
imp 122 8
all 123
imp 124 8
imp 125 8
all 126
imp 127 8
s 53
= 52 129
imp 130 8
all 131
imp 132 8
imp 133 97
all 134
all 135
s 60
+ 137 3
s 15
* 139 12
s 140
= 138 141
imp 142 8
all 143
imp 144 8
* 3 141
+ 146 60
= 41 147
imp 148 8
all 149
imp 150 8
imp 151 8
imp 145 152
imp 153 8
imp 154 8
imp 136 155
imp 156 8
imp 157 8
imp 50 158
imp 159 8
imp 160 8
all 161
imp 162 8
imp 163 8
all 164
imp 165 8
+ 1 3
* 60 14
= 167 168
imp 169 8
all 170
imp 171 8
v n6
= 52 173
imp 174 8
all 175
imp 176 8
* 12 53
s 178
+ 179 3
= 180 83
imp 181 8
all 182
imp 183 8
+ 88 178
= 5 185
imp 186 8
all 187
imp 188 8
imp 189 8
imp 184 190
imp 191 8
imp 75 192
imp 177 193
all 194
all 195
* 6 12
s 197
= 138 198
imp 199 8
all 200
imp 201 8
* 3 198
+ 203 60
= 41 204
imp 205 8
all 206
imp 207 8
imp 208 8
imp 202 209
imp 210 8
imp 211 8
imp 196 212
imp 213 8
imp 214 8
imp 50 215
imp 216 8
imp 217 8
all 218
imp 219 8
imp 220 8
all 221
imp 222 8
* 14 12
+ 41 224
* 14 3
+ 1 226
= 225 227
imp 228 8
all 229
imp 230 8
imp 231 8
all 232
imp 233 8
imp 234 8
imp 223 235
imp 236 8
imp 237 8
all 238
imp 239 8
* 5 173
* 241 3
= 242 12
imp 243 8
all 244
imp 245 8
imp 240 246
imp 246 240
imp 248 8
imp 247 249
imp 250 8
all 251
imp 252 8
imp 172 253
imp 254 8
imp 255 8
all 256
imp 257 8
imp 166 258
imp 128 259
imp 34 260
imp 28 261
all 262
all 263
all 264
all 265
= 4 58
imp 267 8
all 268
imp 269 8
= 13 51
imp 271 8
all 272
imp 273 8
= 3 58
imp 21 275
imp 274 276
all 277
imp 278 8
imp 270 279
imp 280 8
= 167 36
imp 282 8
all 283
imp 284 8
+ 42 0
= 41 286
imp 287 8
all 288
imp 289 8
imp 290 8
imp 285 291
imp 292 8
= 52 14
imp 294 8
all 295
imp 296 8
= 13 173
imp 298 8
all 299
imp 300 8
= 13 60
imp 302 8
all 303
imp 304 8
imp 305 20
imp 301 306
all 307
s 58
+ 309 3
= 310 83
imp 311 8
all 312
imp 313 8
+ 88 58
= 5 315
imp 316 8
all 317
imp 318 8
imp 319 8
imp 314 320
imp 321 8
imp 308 322
imp 308 8
= 59 83
imp 325 8
all 326
imp 327 8
+ 88 12
= 5 329
imp 330 8
all 331
imp 332 8
imp 333 8
imp 328 334
imp 335 8
imp 324 336
imp 337 8
imp 323 338
imp 339 8
imp 75 340
imp 297 341
all 342
all 343
s 241
+ 345 3
* 137 12
s 347
= 346 348
imp 349 8
all 350
imp 351 8
* 3 348
+ 353 241
= 41 354
imp 355 8
all 356
imp 357 8
imp 358 8
imp 352 359
imp 360 8
imp 361 8
imp 344 362
imp 363 8
imp 364 8
imp 293 365
imp 366 8
imp 367 8
all 368
imp 369 8
imp 370 8
all 371
imp 372 8
imp 166 373
imp 128 374
all 375
all 376
all 377
imp 281 378
all 379
= 52 76
imp 381 8
all 382
imp 383 8
v n9
* 12 385
s 386
+ 387 3
= 388 83
imp 389 8
all 390
imp 391 8
+ 88 386
= 5 393
imp 394 8
all 395
imp 396 8
imp 397 8
imp 392 398
imp 399 8
imp 75 400
imp 384 401
all 402
all 403
s 173
* 405 12
s 406
= 138 407
imp 408 8
all 409
imp 410 8
* 3 407
+ 412 60
= 41 413
imp 414 8
all 415
imp 416 8
imp 417 8
imp 411 418
imp 419 8
imp 420 8
imp 404 421
imp 422 8
imp 423 8
imp 50 424
imp 425 8
imp 426 8
all 427
imp 428 8
imp 429 8
all 430
imp 431 8
* 53 12
+ 41 433
* 53 3
+ 1 435
= 434 436
imp 437 8
all 438
imp 439 8
imp 440 8
all 441
imp 442 8
imp 443 8
imp 432 444
imp 445 8
imp 446 8
all 447
imp 448 8
+ 41 3
= 450 60
imp 451 8
all 452
imp 453 8
* 12 76
s 455
+ 456 3
= 457 83
imp 458 8
all 459
imp 460 8
+ 88 455
= 5 462
imp 463 8
all 464
imp 465 8
imp 466 8
imp 461 467
imp 468 8
imp 75 469
imp 177 470
all 471
all 472
imp 473 212
imp 474 8
imp 475 8
imp 50 476
imp 477 8
imp 478 8
all 479
imp 480 8
imp 481 8
all 482
imp 483 8
= 13 41
imp 485 8
all 486
imp 487 8
imp 488 20
imp 301 489
all 490
imp 484 491
imp 454 492
imp 449 493
all 494
all 495
all 496
all 497
all 498
* 51 53
s 500
= 59 501
imp 502 8
all 503
imp 504 8
* 3 501
+ 506 12
= 76 507
imp 508 8
all 509
imp 510 8
imp 511 8
imp 505 512
imp 513 8
imp 514 75
imp 177 515
all 516
all 517
imp 518 8
imp 211 519
imp 520 8
imp 521 8
all 522
imp 523 8
imp 524 8
all 525
imp 526 8
all 527
all 528
all 529
all 530
= 13 14
imp 532 8
all 533
imp 534 8
= 13 5
imp 536 8
all 537
imp 538 8
imp 539 20
imp 535 540
all 541
= 13 385
imp 543 8
all 544
imp 545 8
imp 546 306
all 547
imp 548 322
imp 548 8
imp 550 336
imp 551 8
imp 549 552
imp 553 8
imp 75 554
imp 384 555
all 556
all 557
= 101 407
imp 559 8
all 560
imp 561 8
+ 412 5
= 41 563
imp 564 8
all 565
imp 566 8
imp 567 8
imp 562 568
imp 569 8
imp 570 8
imp 558 571
imp 572 8
imp 573 8
imp 293 574
imp 575 8
imp 576 8
all 577
imp 578 8
imp 579 8
all 580
imp 581 8
imp 223 234
imp 582 583
imp 542 584
all 585
all 586
all 587
all 588
* 76 12
+ 5 590
* 76 3
+ 1 592
= 591 593
imp 594 8
all 595
imp 596 8
imp 597 8
all 598
imp 599 8
= 52 385
imp 601 8
all 602
imp 603 8
v n10
* 12 605
s 606
+ 607 3
= 608 83
imp 609 8
all 610
imp 611 8
+ 88 606
= 5 613
imp 614 8
all 615
imp 616 8
imp 617 8
imp 612 618
imp 619 8
imp 75 620
imp 604 621
all 622
all 623
+ 15 3
* 129 12
s 626
= 625 627
imp 628 8
all 629
imp 630 8
* 3 627
+ 632 14
= 41 633
imp 634 8
all 635
imp 636 8
imp 637 8
imp 631 638
imp 639 8
imp 640 8
imp 624 641
imp 642 8
imp 643 8
imp 50 644
imp 645 8
imp 646 8
all 647
imp 648 8
imp 649 8
all 650
imp 651 8
imp 384 621
all 653
all 654
imp 655 571
imp 656 8
imp 657 8
imp 50 658
imp 659 8
imp 660 8
all 661
imp 662 8
imp 663 8
all 664
imp 665 8
+ 76 385
= 52 667
imp 668 8
all 669
imp 670 8
imp 671 621
all 672
all 673
+ 173 53
s 675
* 676 12
s 677
= 138 678
imp 679 8
all 680
imp 681 8
* 3 678
+ 683 60
= 41 684
imp 685 8
all 686
imp 687 8
imp 688 8
imp 682 689
imp 690 8
imp 691 8
imp 674 692
imp 693 8
imp 694 8
imp 50 695
imp 696 8
imp 697 8
all 698
imp 699 8
imp 700 8
all 701
imp 702 8
+ 41 590
+ 60 592
= 704 705
imp 706 8
all 707
imp 708 8
imp 709 8
all 710
imp 711 8
imp 703 712
imp 666 713
imp 652 714
imp 600 715
all 716
all 717
all 718
all 719
all 720
all 721
all 722
+ 60 433
= 724 436
imp 725 8
all 726
imp 727 8
imp 728 8
all 729
imp 730 8
imp 404 571
imp 732 8
imp 733 8
imp 50 734
imp 735 8
imp 736 8
all 737
imp 738 8
imp 739 8
all 740
imp 741 8
imp 57 401
all 743
all 744
= 138 103
imp 746 8
all 747
imp 748 8
+ 108 60
= 41 750
imp 751 8
all 752
imp 753 8
imp 754 8
imp 749 755
imp 756 8
imp 757 8
imp 745 758
imp 759 8
imp 760 8
imp 50 761
imp 762 8
imp 763 8
all 764
imp 765 8
imp 766 8
all 767
imp 768 8
* 173 605
+ 385 770
= 52 771
imp 772 8
all 773
imp 774 8
v n11
* 12 776
s 777
+ 778 3
= 779 83
imp 780 8
all 781
imp 782 8
+ 88 777
= 5 784
imp 785 8
all 786
imp 787 8
imp 788 8
imp 783 789
imp 790 8
imp 75 791
imp 775 792
all 793
all 794
* 5 76
+ 53 796
s 797
* 798 12
s 799
= 138 800
imp 801 8
all 802
imp 803 8
* 3 800
+ 805 60
= 41 806
imp 807 8
all 808
imp 809 8
imp 810 8
imp 804 811
imp 812 8
imp 813 8
imp 795 814
imp 815 8
imp 816 8
imp 50 817
imp 818 8
imp 819 8
all 820
imp 821 8
imp 822 8
all 823
imp 824 8
* 385 12
+ 41 826
* 385 3
+ 5 828
= 827 829
imp 830 8
all 831
imp 832 8
imp 833 8
all 834
imp 835 8
imp 825 836
all 837
all 838
imp 769 839
imp 742 840
imp 731 841
all 842
all 843
all 844
all 845
all 846
all 847
= 13 76
imp 849 8
all 850
imp 851 8
imp 852 20
imp 546 853
all 854
v n12
= 52 856
imp 857 8
all 858
imp 859 8
v n13
= 13 861
imp 862 8
all 863
imp 864 8
imp 865 306
all 866
imp 867 322
imp 867 8
imp 869 336
imp 870 8
imp 868 871
imp 872 8
imp 75 873
imp 860 874
all 875
all 876
+ 77 3
s 605
* 879 12
s 880
= 878 881
imp 882 8
all 883
imp 884 8
* 3 881
+ 886 76
= 41 887
imp 888 8
all 889
imp 890 8
imp 891 8
imp 885 892
imp 893 8
imp 894 8
imp 877 895
imp 896 8
imp 897 8
imp 293 898
imp 899 8
imp 900 8
all 901
imp 902 8
imp 903 8
all 904
imp 905 8
= 14 0
= 60 5
imp 907 908
= 167 173
imp 910 8
all 911
imp 912 8
= 101 173
imp 914 8
all 915
imp 916 8
* 173 3
+ 918 5
= 919 14
imp 920 8
all 921
imp 922 8
imp 923 8
imp 917 924
imp 925 8
imp 913 926
imp 927 8
imp 909 928
imp 929 8
= 52 605
imp 931 8
all 932
imp 933 8
imp 934 792
all 935
all 936
* 77 12
s 938
= 625 939
imp 940 8
all 941
imp 942 8
* 3 939
+ 944 14
= 41 945
imp 946 8
all 947
imp 948 8
imp 949 8
imp 943 950
imp 951 8
imp 952 8
imp 937 953
imp 954 8
imp 955 8
imp 50 956
imp 957 8
imp 958 8
all 959
imp 960 8
imp 961 8
all 962
imp 963 8
imp 604 792
all 965
all 966
= 101 627
imp 968 8
all 969
imp 970 8
+ 632 5
= 41 972
imp 973 8
all 974
imp 975 8
imp 976 8
imp 971 977
imp 978 8
imp 979 8
imp 967 980
imp 981 8
imp 982 8
imp 50 983
imp 984 8
imp 985 8
all 986
imp 987 8
imp 988 8
all 989
imp 990 8
imp 384 792
all 992
all 993
imp 994 421
imp 995 8
imp 996 8
imp 50 997
imp 998 8
imp 999 8
all 1000
imp 1001 8
imp 1002 8
all 1003
imp 1004 8
+ 60 826
+ 41 828
= 1006 1007
imp 1008 8
all 1009
imp 1010 8
imp 1011 8
all 1012
imp 1013 8
imp 1005 1014
imp 991 1015
imp 964 1016
imp 930 1017
imp 906 1018
imp 855 1019
all 1020
all 1021
all 1022
all 1023
all 1024
all 1025
all 1026
all 1027
imp 1028 8
imp 848 1029
imp 1030 8
imp 1031 8
imp 723 1032
imp 1033 8
imp 1034 8
imp 589 1035
imp 1036 8
imp 1037 8
imp 531 1038
imp 1039 8
= 4 14
imp 1041 8
all 1042
imp 1043 8
= 3 14
imp 21 1045
imp 301 1046
all 1047
imp 1048 8
imp 1044 1049
imp 1050 8
= 5 2
imp 1052 8
= 625 407
imp 1054 8
all 1055
imp 1056 8
+ 412 14
= 41 1058
imp 1059 8
all 1060
imp 1061 8
imp 1062 8
imp 1057 1063
imp 1064 8
imp 1065 8
imp 404 1066
imp 1067 8
imp 1068 8
imp 50 1069
imp 1070 8
imp 1071 8
all 1072
imp 1073 8
imp 1074 8
all 1075
imp 1076 8
= 41 0
= 12 0
imp 1078 1079
= 167 60
imp 1081 8
all 1082
imp 1083 8
= 167 41
imp 1085 8
all 1086
imp 1087 8
* 12 173
s 1089
+ 1090 3
= 1091 83
imp 1092 8
all 1093
imp 1094 8
+ 88 1089
= 5 1096
imp 1097 8
all 1098
imp 1099 8
imp 1100 8
imp 1095 1101
imp 1102 8
imp 75 1103
imp 384 1104
all 1105
all 1106
imp 1107 421
imp 1108 8
imp 1109 8
imp 50 1110
imp 1111 8
imp 1112 8
all 1113
imp 1114 8
imp 1115 8
all 1116
imp 1117 8
* 173 12
+ 41 1119
+ 1 918
= 1120 1121
imp 1122 8
all 1123
imp 1124 8
imp 1125 8
all 1126
imp 1127 8
imp 1118 1128
imp 308 1129
all 1130
all 1131
imp 1132 8
imp 1088 1133
imp 1134 8
= 167 12
imp 1136 8
all 1137
imp 1138 8
= 13 53
imp 1140 8
all 1141
imp 1142 8
imp 1143 306
all 1144
imp 57 1104
all 1146
all 1147
imp 1148 758
imp 1149 8
imp 1150 8
imp 50 1151
imp 1152 8
imp 1153 8
all 1154
imp 1155 8
imp 1156 8
all 1157
imp 1158 8
imp 1159 443
imp 1145 1160
all 1161
all 1162
imp 1163 8
imp 1139 1164
imp 1165 8
+ 60 3
= 1167 12
imp 1168 8
all 1169
imp 1170 8
imp 1166 1171
all 1172
imp 1173 8
imp 1135 1174
imp 1175 8
imp 1084 1176
imp 1177 8
imp 1080 1178
imp 1179 8
imp 852 306
all 1181
imp 1182 322
imp 1182 8
imp 1184 336
imp 1185 8
imp 1183 1186
imp 1187 8
imp 75 1188
imp 57 1189
all 1190
all 1191
imp 1192 758
imp 1193 8
imp 1194 8
imp 293 1195
imp 1196 8
imp 1197 8
all 1198
imp 1199 8
imp 1200 8
all 1201
imp 1202 8
= 12 3
imp 1203 1204
imp 1180 1205
imp 1077 1206
imp 1053 1207
imp 1051 1208
all 1209
all 1210
all 1211
all 1212
all 1213
imp 1214 8
imp 531 1215
imp 1216 8
imp 1040 1217
imp 499 1218
imp 380 1219
imp 266 1220"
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
= 7 17
imp 231 89
all 232
imp 233 89
imp 215 234
all 235
all 236
s 142
+ 238 1
v n5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 238 5
+ 246 127
= 247 240
* 238 1
+ 249 17
= 250 240
imp 251 219
imp 248 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
s 127
= 184 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 17
= 267 142
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 7 261
imp 275 89
all 276
imp 277 89
+ 266 5
= 279 142
imp 280 89
all 281
imp 282 89
imp 283 89
imp 278 284
imp 285 89
imp 286 119
imp 274 287
all 288
all 289
all 290
all 291
* 183 127
s 293
= 7 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 5
= 142 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
* 294 1
+ 308 5
= 309 142
imp 310 89
all 311
imp 312 89
imp 313 89
imp 298 314
imp 315 89
imp 307 316
all 317
all 318
all 319
all 320
* 261 142
s 322
= 184 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 17
= 240 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
= 7 323
imp 337 89
all 338
imp 339 89
+ 328 5
= 240 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
imp 348 119
imp 336 349
all 350
all 351
all 352
all 353
all 354
s 51
+ 356 1
* 51 5
s 358
= 357 359
imp 360 89
all 361
imp 362 89
* 1 359
+ 364 51
= 17 365
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
= 184 0
imp 373 89
all 374
imp 375 89
v n6
* 5 377
s 378
+ 379 1
s 183
* 381 127
s 382
= 380 383
imp 384 89
all 385
imp 386 89
* 1 383
+ 388 378
= 142 389
imp 390 89
all 391
imp 392 89
imp 393 89
imp 387 394
imp 395 89
imp 307 396
imp 376 397
all 398
all 399
+ 261 1
= 401 359
imp 402 89
all 403
imp 404 89
+ 364 127
= 17 406
imp 407 89
all 408
imp 409 89
imp 410 89
imp 405 411
imp 412 89
imp 413 89
imp 400 414
imp 415 89
imp 416 89
imp 372 417
imp 418 89
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
= 1 51
imp 425 426
all 427
all 428
+ 51 1
= 430 6
imp 431 89
all 432
imp 433 89
all 434
= 279 17
imp 436 89
all 437
imp 438 89
imp 439 89
imp 278 440
imp 441 89
imp 442 89
all 443
imp 444 89
all 445
all 446
imp 316 307
all 448
all 449
all 450
all 451
imp 307 89
all 453
imp 454 89
all 455
all 456
all 457
s 377
= 184 459
imp 460 89
all 461
imp 462 89
v n7
* 5 464
s 465
+ 466 1
= 467 383
imp 468 89
all 469
imp 470 89
+ 388 465
= 142 472
imp 473 89
all 474
imp 475 89
imp 476 89
imp 471 477
imp 478 89
imp 307 479
imp 463 480
all 481
all 482
s 238
* 484 5
s 485
= 401 486
imp 487 89
all 488
imp 489 89
* 1 486
+ 491 127
= 17 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
imp 499 89
imp 483 500
imp 501 89
imp 502 89
imp 372 503
imp 504 89
imp 505 89
all 506
imp 507 89
imp 508 89
all 509
imp 510 89
= 184 464
imp 512 89
all 513
imp 514 89
v n8
* 5 516
s 517
+ 518 1
= 519 383
imp 520 89
all 521
imp 522 89
+ 388 517
= 142 524
imp 525 89
all 526
imp 527 89
imp 528 89
imp 523 529
imp 530 89
imp 307 531
imp 515 532
all 533
all 534
* 241 5
s 536
= 401 537
imp 538 89
all 539
imp 540 89
* 1 537
+ 542 127
= 17 543
imp 544 89
all 545
imp 546 89
imp 547 89
imp 541 548
imp 549 89
imp 550 89
imp 535 551
imp 552 89
imp 553 89
imp 372 554
imp 555 89
imp 556 89
all 557
imp 558 89
imp 559 89
all 560
imp 561 89
* 1 127
= 5 563
imp 564 89
imp 562 565
imp 566 89
imp 567 89
all 568
imp 569 89
imp 511 570
all 571
all 572
all 573
= 430 17
imp 575 89
all 576
imp 577 89
= 430 5
imp 579 89
all 580
imp 581 89
= 430 69
imp 583 89
all 584
imp 585 89
imp 582 586
imp 578 587
all 588
all 589
= 184 377
imp 591 89
all 592
imp 593 89
imp 594 480
all 595
all 596
s 246
= 401 598
imp 599 89
all 600
imp 601 89
* 1 598
+ 603 127
= 17 604
imp 605 89
all 606
imp 607 89
imp 608 89
imp 602 609
imp 610 89
imp 611 89
imp 597 612
imp 613 89
imp 614 89
imp 372 615
imp 616 89
imp 617 89
all 618
imp 619 89
imp 620 89
all 621
imp 622 89
imp 623 582
all 624
all 625
imp 582 626
all 627
imp 582 212
all 629
* 5 240
s 631
+ 632 1
= 633 383
imp 634 89
all 635
imp 636 89
+ 388 631
= 142 638
imp 639 89
all 640
imp 641 89
imp 642 89
imp 637 643
imp 644 89
imp 307 645
imp 376 646
all 647
all 648
imp 372 89
imp 649 650
imp 651 89
imp 652 89
imp 372 653
imp 654 89
imp 655 89
all 656
imp 657 89
imp 658 89
all 659
imp 660 89
all 661
* 127 1
= 663 17
imp 664 89
all 665
imp 666 89
= 663 69
imp 668 89
all 669
imp 670 89
imp 667 671
all 672
all 673
all 674
imp 188 123
all 676
all 677
= 25 69
imp 679 89
all 680
imp 681 89
imp 582 682
all 683
all 684
= 8 127
imp 686 89
all 687
imp 688 89
= 59 17
imp 690 89
all 691
imp 692 89
imp 689 693
imp 582 694
all 695
imp 136 89
imp 696 697
imp 698 89
imp 699 89
imp 582 700
imp 701 89
imp 702 89
all 703
imp 704 89
all 705
all 706
* 5 5
* 5 708
s 709
= 58 710
imp 711 89
all 712
imp 713 89
imp 582 714
all 715
* 127 17
* 717 59
* 163 70
= 718 719
all 720
all 721
all 722
all 723
= 430 142
imp 725 89
all 726
imp 727 89
= 8 142
imp 729 89
all 730
imp 731 89
= 59 240
imp 733 89
all 734
imp 735 89
imp 732 736
imp 582 737
all 738
= 25 127
imp 740 89
all 741
imp 742 89
* 183 240
s 744
* 745 5
* 261 240
s 747
* 748 1
s 749
= 746 750
imp 751 89
all 752
imp 753 89
imp 754 89
all 755
imp 756 89
imp 234 757
imp 743 758
imp 739 759
imp 728 760
all 761
all 762
all 763
all 764
s 70
* 5 766
+ 767 1
* 17 768
s 769
s 69
* 771 766
= 770 772
all 773
all 774
all 775
= 59 127
imp 777 89
all 778
imp 779 89
imp 219 780
imp 582 781
all 782
= 7 127
imp 784 89
all 785
imp 786 89
* 6 142
s 788
* 789 1
* 323 17
s 791
= 790 792
imp 793 89
all 794
imp 795 89
imp 787 796
all 797
imp 798 89
all 799
imp 800 89
imp 783 801
imp 578 802
all 803
all 804
s 266
+ 717 5
* 806 807
+ 17 808
* 1 807
+ 810 17
* 811 261
+ 812 5
= 809 813
all 814
all 815
all 816
all 817
* 323 1
= 819 5
imp 820 89
all 821
imp 822 89
+ 240 5
= 824 329
imp 825 89
all 826
imp 827 89
imp 828 89
imp 327 829
imp 830 89
imp 823 831
imp 336 832
all 833
all 834
all 835
all 836
all 837
= 430 127
imp 839 89
all 840
imp 841 89
= 59 142
imp 843 89
all 844
imp 845 89
imp 689 846
imp 582 847
all 848
= 5 329
imp 850 89
all 851
imp 852 89
imp 853 89
imp 327 854
imp 855 89
= 184 240
imp 857 89
all 858
imp 859 89
* 183 377
s 861
= 7 862
imp 863 89
all 864
imp 865 89
* 1 862
+ 867 5
= 464 868
imp 869 89
all 870
imp 871 89
imp 872 89
imp 866 873
imp 874 89
= 127 868
imp 876 89
all 877
imp 878 89
imp 879 89
imp 866 880
imp 881 89
imp 875 882
imp 860 883
all 884
all 885
imp 886 89
imp 856 887
imp 888 89
imp 889 89
all 890
imp 891 89
imp 689 892
imp 849 893
imp 842 894
all 895
all 896
all 897
all 898
imp 307 732
all 900
all 901
all 902
all 903
= 143 5
imp 905 89
all 906
imp 907 89
* 183 142
s 909
= 7 910
imp 911 89
all 912
imp 913 89
* 1 910
+ 915 5
= 127 916
imp 917 89
all 918
imp 919 89
imp 920 89
imp 914 921
imp 922 89
imp 875 923
imp 860 924
all 925
all 926
imp 927 89
all 928
imp 929 89
imp 908 930
imp 696 931
imp 582 932
all 933
all 934
all 935
all 936
* 183 464
s 938
= 7 939
imp 940 89
all 941
imp 942 89
* 1 939
+ 944 5
= 516 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 943 950
imp 951 89
imp 952 307
imp 594 953
all 954
all 955
imp 956 89
imp 611 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
all 965
all 966
all 967
all 968
* 183 516
s 970
= 7 971
imp 972 89
all 973
imp 974 89
v n9
* 1 971
+ 977 5
= 976 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 975 983
imp 984 89
imp 985 875
imp 860 986
all 987
all 988
= 184 127
imp 990 89
all 991
imp 992 89
= 240 916
imp 994 89
all 995
imp 996 89
imp 997 89
imp 914 998
imp 999 89
imp 1000 875
imp 993 1001
imp 989 1002
all 1003
all 1004
all 1005
all 1006
all 1007
all 1008
all 1009
* 127 240
s 1011
+ 1012 1
= 1013 486
imp 1014 89
all 1015
imp 1016 89
+ 491 1011
= 17 1018
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 1017 1023
imp 1024 89
imp 1025 89
imp 483 1026
imp 1027 89
imp 1028 89
imp 372 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
all 1035
imp 1036 89
imp 623 1037
all 1038
all 1039
all 1040
imp 623 89
all 1042
imp 1043 89
all 1044
all 1045
= 430 359
imp 1047 89
all 1048
imp 1049 89
+ 364 0
= 17 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1050 1056
imp 1057 89
= 59 464
imp 1059 89
all 1060
imp 1061 89
imp 780 426
imp 1062 1063
all 1064
s 6
+ 1066 1
= 1067 383
imp 1068 89
all 1069
imp 1070 89
+ 388 6
= 142 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1071 1077
imp 1078 89
imp 1065 1079
imp 1065 89
= 7 383
imp 1082 89
all 1083
imp 1084 89
+ 388 5
= 142 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1085 1091
imp 1092 89
imp 1081 1093
imp 1094 89
imp 1080 1095
imp 1096 89
imp 307 1097
imp 376 1098
all 1099
all 1100
imp 1101 414
imp 1102 89
imp 1103 89
imp 1058 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 206
all 1113
all 1114
= 59 516
imp 1116 89
all 1117
imp 1118 89
imp 1119 1063
all 1120
imp 1121 1079
imp 1121 89
imp 1123 1093
imp 1124 89
imp 1122 1125
imp 1126 89
imp 307 1127
imp 463 1128
all 1129
all 1130
imp 1131 500
imp 1132 89
imp 1133 89
imp 1058 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
= 59 976
imp 1143 89
all 1144
imp 1145 89
imp 1146 1063
all 1147
imp 1148 1079
imp 1148 89
imp 1150 1093
imp 1151 89
imp 1149 1152
imp 1153 89
imp 307 1154
imp 515 1155
all 1156
all 1157
imp 1158 551
imp 1159 89
imp 1160 89
imp 1058 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 846 426
imp 736 1170
all 1171
imp 1172 209
imp 1172 89
imp 1174 119
imp 1175 89
imp 1173 1176
imp 1177 89
imp 1178 89
imp 1169 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 1142 1184
all 1185
all 1186
all 1187
= 239 537
imp 1189 89
all 1190
imp 1191 89
+ 542 142
= 17 1193
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
imp 1192 1198
imp 1199 89
imp 1200 89
imp 1158 1201
imp 1202 89
imp 1203 89
imp 1058 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1169 119
imp 1212 1213
all 1214
all 1215
all 1216
all 1217
imp 515 1128
all 1219
all 1220
imp 1221 1201
imp 1222 89
imp 1223 89
imp 1058 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1221 551
imp 1233 89
imp 1234 89
imp 1058 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 119
imp 1232 1244
all 1245
all 1246
all 1247
= 184 51
imp 1249 89
all 1250
imp 1251 89
imp 1252 646
all 1253
all 1254
* 356 5
s 1256
= 401 1257
imp 1258 89
all 1259
imp 1260 89
* 1 1257
+ 1262 127
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1261 1268
imp 1269 89
imp 1270 89
imp 1255 1271
imp 1272 89
imp 1273 89
imp 372 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
all 1282
= 59 377
imp 1284 89
all 1285
imp 1286 89
imp 1287 1063
all 1288
imp 1289 1079
imp 1289 89
imp 1291 1093
imp 1292 89
imp 1290 1293
imp 1294 89
imp 307 1295
imp 376 1296
all 1297
all 1298
imp 1058 89
imp 1299 1300
imp 1301 89
imp 1302 89
imp 1058 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
all 1311
imp 594 1128
all 1313
all 1314
imp 1315 612
imp 1316 89
imp 1317 89
imp 1058 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
all 1324
imp 1325 89
imp 846 1063
all 1327
imp 1328 89
imp 1329 1142
imp 1326 1330
all 1331
all 1332
all 1333
s 261
+ 1335 1
= 1336 486
imp 1337 89
all 1338
imp 1339 89
+ 491 261
= 17 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1340 1346
imp 1347 89
imp 1348 89
imp 1131 1349
imp 1350 89
imp 1351 89
imp 1058 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1328 1360
imp 1326 1361
all 1362
all 1363
all 1364
imp 1326 89
all 1366
imp 1367 89
all 1368
all 1369
s 464
= 184 1371
imp 1372 89
all 1373
imp 1374 89
imp 1375 1155
all 1376
all 1377
s 241
* 1379 5
s 1380
= 401 1381
imp 1382 89
all 1383
imp 1384 89
* 1 1381
+ 1386 127
= 17 1387
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1385 1392
imp 1393 89
imp 1394 89
imp 1378 1395
imp 1396 89
imp 1397 89
imp 1058 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
= 1 6
imp 1172 1407
= 1 5
imp 1174 1409
imp 1410 89
imp 1408 1411
imp 1412 89
imp 1406 1413
imp 1212 1414
all 1415
all 1416
all 1417
all 1418
+ 516 377
= 184 1420
imp 1421 89
all 1422
imp 1423 89
v n10
= 59 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 1063
all 1430
imp 1431 1079
imp 1431 89
imp 1433 1093
imp 1434 89
imp 1432 1435
imp 1436 89
imp 307 1437
imp 1424 1438
all 1439
all 1440
+ 377 142
s 1442
* 1443 5
s 1444
= 401 1445
imp 1446 89
all 1447
imp 1448 89
* 1 1445
+ 1450 127
= 17 1451
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 1449 1456
imp 1457 89
imp 1458 89
imp 1441 1459
imp 1460 89
imp 1461 89
imp 1058 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
+ 127 17
= 8 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
imp 136 1476
imp 1477 89
imp 1470 1478
all 1479
all 1480
imp 1326 1481
all 1482
all 1483
all 1484
= 184 516
imp 1486 89
all 1487
imp 1488 89
imp 1489 1438
all 1490
all 1491
* 459 5
s 1493
= 239 1494
imp 1495 89
all 1496
imp 1497 89
* 1 1494
+ 1499 142
= 17 1500
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 1498 1505
imp 1506 89
imp 1507 89
imp 1492 1508
imp 1509 89
imp 1510 89
imp 1058 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 515 1438
all 1520
all 1521
imp 1522 551
imp 1523 89
imp 1524 89
imp 1058 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 1533 123
imp 1519 1534
imp 147 1535
all 1536
all 1537
all 1538
all 1539
all 1540
= 70 5
imp 1542 89
all 1543
imp 1544 89
imp 207 123
imp 1545 1546
all 1547
all 1548
= 48 5
imp 1550 89
all 1551
imp 1552 89
imp 1553 206
all 1554
imp 693 119
imp 1545 1556
all 1557
all 1558
= 59 51
imp 1560 89
all 1561
imp 1562 89
imp 1563 426
all 1564
imp 693 1564
all 1566
imp 89 89
imp 1567 1568
imp 1568 1567
imp 1570 89
imp 1569 1571
imp 1572 89
all 1573
imp 693 426
imp 1563 1575
all 1576
imp 1577 1568
imp 1568 1577
imp 1579 89
imp 1578 1580
imp 1581 89
all 1582
imp 1563 1063
all 1584
imp 1585 1079
imp 1585 89
imp 1587 1093
imp 1588 89
imp 1586 1589
imp 1590 89
imp 307 1591
imp 1252 1592
all 1593
all 1594
imp 1595 1271
imp 1596 89
imp 1597 89
imp 1058 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 426
all 1607
imp 594 1098
all 1609
all 1610
imp 1611 612
imp 1612 89
imp 1613 89
imp 1058 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 1622 582
imp 578 1623
all 1624
all 1625
= 184 356
imp 1627 89
all 1628
imp 1629 89
= 59 356
imp 1631 89
all 1632
imp 1633 89
imp 1634 1063
all 1635
imp 1636 1079
imp 1636 89
imp 1638 1093
imp 1639 89
imp 1637 1640
imp 1641 89
imp 307 1642
imp 1630 1643
all 1644
all 1645
s 356
* 1647 5
s 1648
= 401 1649
imp 1650 89
all 1651
imp 1652 89
* 1 1649
+ 1654 127
= 17 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1653 1660
imp 1661 89
imp 1662 89
imp 1646 1663
imp 1664 89
imp 1665 89
imp 1058 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 426
all 1675
= 5 51
imp 1677 89
= 5 356
imp 1678 1679
imp 1622 426
imp 1680 1681
all 1682
all 1683
= 357 240
imp 1685 89
all 1686
imp 1687 89
imp 426 89
= 1 240
imp 1689 1690
imp 1287 1691
all 1692
imp 1693 89
imp 1688 1694
imp 1695 89
= 142 356
imp 1697 89
* 5 976
s 1699
+ 1700 1
= 1701 383
imp 1702 89
all 1703
imp 1704 89
+ 388 1699
= 142 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
imp 1705 1711
imp 1712 89
imp 307 1713
imp 1489 1714
all 1715
all 1716
+ 241 1
= 1718 1494
imp 1719 89
all 1720
imp 1721 89
+ 1499 240
= 17 1723
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
imp 1722 1728
imp 1729 89
imp 1730 89
imp 1717 1731
imp 1732 89
imp 1733 89
imp 372 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
= 17 0
= 5 0
imp 1743 1744
imp 1489 397
all 1746
all 1747
= 401 1494
imp 1749 89
all 1750
imp 1751 89
+ 1499 127
= 17 1753
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
imp 1752 1758
imp 1759 89
imp 1760 89
imp 1748 1761
imp 1762 89
imp 1763 89
imp 372 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
* 377 5
+ 17 1773
* 377 1
+ 51 1775
= 1774 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1772 1783
imp 1289 1784
all 1785
all 1786
imp 1787 89
imp 578 1788
imp 1789 89
imp 515 397
all 1791
all 1792
imp 1793 551
imp 1794 89
imp 1795 89
imp 372 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
* 464 5
+ 17 1805
* 464 1
+ 51 1807
= 1806 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1804 1815
imp 1065 1816
all 1817
all 1818
imp 1819 89
imp 582 1820
imp 1821 89
imp 1822 136
all 1823
imp 1824 89
imp 1790 1825
imp 1826 89
imp 842 1827
imp 1828 89
imp 1745 1829
imp 1830 89
imp 1831 1244
imp 1742 1832
imp 1698 1833
imp 1696 1834
all 1835
all 1836
all 1837
all 1838
all 1839
hyp
imp 1489 1155
all 1842
all 1843
imp 1844 1508
imp 1845 89
imp 1846 89
imp 1058 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
* 240 5
+ 17 1856
* 240 1
+ 51 1858
= 1857 1859
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 623 1866
imp 1855 1867
imp 1172 1868
all 1869
all 1870
all 1871
all 1872
* 516 5
+ 142 1874
* 516 1
+ 51 1876
= 1875 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
= 184 976
imp 1885 89
all 1886
imp 1887 89
* 5 1425
s 1889
+ 1890 1
= 1891 383
imp 1892 89
all 1893
imp 1894 89
+ 388 1889
= 142 1896
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
imp 1895 1901
imp 1902 89
imp 307 1903
imp 1888 1904
all 1905
all 1906
* 1371 5
s 1908
= 1718 1909
imp 1910 89
all 1911
imp 1912 89
* 1 1909
+ 1914 240
= 17 1915
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
imp 1913 1920
imp 1921 89
imp 1922 89
imp 1907 1923
imp 1924 89
imp 1925 89
imp 372 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1489 1904
all 1935
all 1936
imp 1937 1508
imp 1938 89
imp 1939 89
imp 372 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
+ 516 976
= 184 1949
imp 1950 89
all 1951
imp 1952 89
imp 1953 1904
all 1954
all 1955
+ 377 464
s 1957
* 1958 5
s 1959
= 401 1960
imp 1961 89
all 1962
imp 1963 89
* 1 1960
+ 1965 127
= 17 1966
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 1964 1971
imp 1972 89
imp 1973 89
imp 1956 1974
imp 1975 89
imp 1976 89
imp 372 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
+ 17 1874
+ 127 1876
= 1986 1987
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1985 1994
imp 1948 1995
imp 1934 1996
imp 1884 1997
all 1998
all 1999
all 2000
all 2001
all 2002
all 2003
all 2004
+ 127 1805
= 2006 1808
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 1717 1508
imp 2014 89
imp 2015 89
imp 372 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 515 1714
all 2025
all 2026
imp 2027 551
imp 2028 89
imp 2029 89
imp 372 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
* 377 1425
+ 976 2039
= 184 2040
imp 2041 89
all 2042
imp 2043 89
v n11
* 5 2045
s 2046
+ 2047 1
= 2048 383
imp 2049 89
all 2050
imp 2051 89
+ 388 2046
= 142 2053
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 2052 2058
imp 2059 89
imp 307 2060
imp 2044 2061
all 2062
all 2063
* 142 516
+ 464 2065
s 2066
* 2067 5
s 2068
= 401 2069
imp 2070 89
all 2071
imp 2072 89
* 1 2069
+ 2074 127
= 17 2075
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 2073 2080
imp 2081 89
imp 2082 89
imp 2064 2083
imp 2084 89
imp 2085 89
imp 372 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
* 976 5
+ 17 2095
* 976 1
+ 142 2097
= 2096 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2094 2105
all 2106
all 2107
imp 2038 2108
imp 2024 2109
imp 2013 2110
all 2111
all 2112
all 2113
all 2114
all 2115
all 2116
imp 1119 426
imp 1146 2118
all 2119
v n12
= 184 2121
imp 2122 89
all 2123
imp 2124 89
v n13
= 59 2126
imp 2127 89
all 2128
imp 2129 89
imp 2130 1063
all 2131
imp 2132 1079
imp 2132 89
imp 2134 1093
imp 2135 89
imp 2133 2136
imp 2137 89
imp 307 2138
imp 2125 2139
all 2140
all 2141
s 516
+ 2143 1
s 1425
* 2145 5
s 2146
= 2144 2147
imp 2148 89
all 2149
imp 2150 89
* 1 2147
+ 2152 516
= 17 2153
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
imp 2151 2158
imp 2159 89
imp 2160 89
imp 2142 2161
imp 2162 89
imp 2163 89
imp 1058 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
= 240 0
= 127 142
imp 2173 2174
= 430 377
imp 2176 89
all 2177
imp 2178 89
= 239 377
imp 2180 89
all 2181
imp 2182 89
+ 1775 142
= 2184 240
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
imp 2183 2189
imp 2190 89
imp 2179 2191
imp 2192 89
imp 2175 2193
imp 2194 89
= 184 1425
imp 2196 89
all 2197
imp 2198 89
imp 2199 2061
all 2200
all 2201
* 2143 5
s 2203
= 1718 2204
imp 2205 89
all 2206
imp 2207 89
* 1 2204
+ 2209 240
= 17 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2208 2215
imp 2216 89
imp 2217 89
imp 2202 2218
imp 2219 89
imp 2220 89
imp 372 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 1888 2061
all 2230
all 2231
= 239 1909
imp 2233 89
all 2234
imp 2235 89
+ 1914 142
= 17 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2236 2242
imp 2243 89
imp 2244 89
imp 2232 2245
imp 2246 89
imp 2247 89
imp 372 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 1489 2061
all 2257
all 2258
imp 2259 1761
imp 2260 89
imp 2261 89
imp 372 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
+ 127 2095
+ 17 2097
= 2271 2272
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2270 2279
imp 2256 2280
imp 2229 2281
imp 2195 2282
imp 2172 2283
imp 2120 2284
all 2285
all 2286
all 2287
all 2288
all 2289
all 2290
all 2291
all 2292
imp 2293 89
imp 2117 2294
imp 2295 89
imp 2296 89
imp 2005 2297
imp 2298 89
imp 2299 89
imp 1873 2300
imp 2301 89
imp 2302 89
imp 969 2303
mp 969 1841 1841
intro 2305
intro 2306
mp 2304 1841 2307
intro 2308
dne 2309
mp 969 1841 2310
= 127 0
imp 2312 89
= 240 208
imp 2314 89
all 2315
= 430 240
imp 2317 89
all 2318
imp 2319 89
spec 629 142 1841
= 430 356
imp 2322 89
all 2323
imp 2324 89
= 357 5
imp 2326 89
all 2327
imp 2328 89
imp 2329 582
imp 2325 2330
imp 123 582
imp 578 2332
all 2333
spec 140 51 1841
spec 2334 356 2335
spec 2331 142 2336
spec 117 51 1841
mp 2325 2337 2338
mp 1688 1841 1841
intro 2340
intro 2341
mp 1695 1841 2342
intro 2343
dne 2344
mp 1688 2339 2345
mp 2320 2321 2346
= 0 142
imp 2348 89
= 2 240
imp 2350 89
all 2351
imp 2352 89
= 0 1
imp 2354 89
imp 2355 582
imp 112 2356
spec 225 0 1841
spec 2357 142 2358
spec 112 142 1841
mp 2353 2359 2360
= 142 0
refl 0
law 2363
subst 206 0 142 1841 2364
mp 2362 1841 2365
intro 2366
mp 2349 2361 2367
mp 2320 2321 2368
= 127 17
* 5 2121
s 2371
+ 2372 1
= 2373 383
imp 2374 89
all 2375
imp 2376 89
+ 388 2371
= 142 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2377 2383
imp 2384 89
imp 307 2385
imp 594 2386
all 2387
all 2388
imp 2389 612
imp 2390 89
imp 2391 89
imp 372 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
* 5 2126
s 2403
+ 2404 1
= 2405 383
imp 2406 89
all 2407
imp 2408 89
+ 388 2403
= 142 2410
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 2409 2415
imp 2416 89
imp 307 2417
imp 594 2418
all 2419
all 2420
imp 2421 612
imp 2422 89
imp 2423 89
imp 372 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
spec 1045 377 1841
spec 2435 1 2436
= 142 127
= 357 261
imp 2439 89
all 2440
imp 2441 89
= 59 238
imp 2443 89
all 2444
imp 2445 89
= 1 261
imp 1689 2447
imp 2446 2448
all 2449
imp 2450 89
imp 2442 2451
imp 2452 89
+ 1647 1
= 2454 261
imp 2455 89
all 2456
imp 2457 89
* 5 1371
s 2459
+ 2460 1
= 2461 383
imp 2462 89
all 2463
imp 2464 89
+ 388 2459
= 142 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2465 2471
imp 2472 89
imp 307 2473
imp 594 2474
all 2475
all 2476
imp 2477 612
imp 2478 89
imp 2479 89
imp 372 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 463 2474
all 2489
all 2490
= 2144 486
imp 2492 89
all 2493
imp 2494 89
+ 491 516
= 17 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 2495 2501
imp 2502 89
imp 2503 89
imp 2491 2504
imp 2505 89
imp 2506 89
imp 372 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
* 1 17
= 127 2516
* 17 142
= 430 2518
imp 2519 89
all 2520
imp 2521 89
* 1425 5
+ 17 2523
* 1425 1
+ 51 2525
= 2524 2526
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
imp 623 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
* 1011 1
= 2540 5
imp 2541 89
all 2542
imp 2543 89
imp 2539 2544
imp 2544 2539
imp 2546 89
imp 2545 2547
imp 2548 89
all 2549
imp 2550 89
imp 2522 2551
imp 2552 89
imp 2553 89
all 2554
= 357 238
imp 2556 89
all 2557
imp 2558 89
= 59 241
imp 2560 89
all 2561
imp 2562 89
= 1 238
imp 1689 2564
imp 2563 2565
all 2566
imp 2567 89
imp 2559 2568
imp 2569 89
= 2454 238
imp 2571 89
all 2572
imp 2573 89
* 5 2143
s 2575
+ 2576 1
= 2577 383
imp 2578 89
all 2579
imp 2580 89
+ 388 2575
= 142 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2581 2587
imp 2588 89
imp 307 2589
imp 515 2590
all 2591
all 2592
imp 2593 1201
imp 2594 89
imp 2595 89
imp 372 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 1375 2590
all 2605
all 2606
imp 2607 1395
imp 2608 89
imp 2609 89
imp 372 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
= 430 1011
imp 2619 89
all 2620
imp 2621 89
imp 1866 89
imp 623 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
* 142 377
* 2629 1
= 2630 5
imp 2631 89
all 2632
imp 2633 89
imp 2628 2634
imp 2634 2628
imp 2636 89
imp 2635 2637
imp 2638 89
all 2639
imp 2640 89
imp 2622 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2618 2646
imp 2604 2647
imp 2574 2648
imp 2570 2649
= 357 241
imp 2651 89
all 2652
imp 2653 89
= 59 459
imp 2655 89
all 2656
imp 2657 89
= 1 241
imp 1689 2659
imp 2658 2660
all 2661
imp 2662 89
imp 2654 2663
imp 2664 89
= 2454 241
imp 2666 89
all 2667
imp 2668 89
s 976
* 5 2670
s 2671
+ 2672 1
= 2673 383
imp 2674 89
all 2675
imp 2676 89
+ 388 2671
= 142 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 2677 2683
imp 2684 89
imp 307 2685
imp 1489 2686
all 2687
all 2688
imp 2689 1508
imp 2690 89
imp 2691 89
imp 372 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
= 184 2143
imp 2701 89
all 2702
imp 2703 89
imp 2704 2686
all 2705
all 2706
s 459
* 2708 5
s 2709
= 401 2710
imp 2711 89
all 2712
imp 2713 89
* 1 2710
+ 2715 127
= 17 2716
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
imp 2714 2721
imp 2722 89
imp 2723 89
imp 2707 2724
imp 2725 89
imp 2726 89
imp 372 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
* 127 377
= 430 2736
imp 2737 89
all 2738
imp 2739 89
* 142 464
* 2741 1
= 2742 5
imp 2743 89
all 2744
imp 2745 89
imp 2628 2746
imp 2746 2628
imp 2748 89
imp 2747 2749
imp 2750 89
all 2751
imp 2752 89
imp 2740 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2735 2758
imp 2700 2759
imp 2669 2760
imp 2665 2761
all 2762
= 357 459
imp 2764 89
all 2765
imp 2766 89
= 59 1371
imp 2768 89
all 2769
imp 2770 89
= 1 459
imp 1689 2772
imp 2771 2773
all 2774
imp 2775 89
imp 2767 2776
imp 2777 89
= 2454 459
imp 2779 89
all 2780
imp 2781 89
* 5 2145
s 2783
+ 2784 1
= 2785 383
imp 2786 89
all 2787
imp 2788 89
+ 388 2783
= 142 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
imp 2789 2795
imp 2796 89
imp 307 2797
imp 515 2798
all 2799
all 2800
imp 2801 1201
imp 2802 89
imp 2803 89
imp 372 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 1375 2798
all 2813
all 2814
imp 2815 1395
imp 2816 89
imp 2817 89
imp 372 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
* 127 464
= 430 2827
imp 2828 89
all 2829
imp 2830 89
* 2065 1
= 2832 5
imp 2833 89
all 2834
imp 2835 89
imp 2628 2836
imp 2836 2628
imp 2838 89
imp 2837 2839
imp 2840 89
all 2841
imp 2842 89
imp 2831 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2826 2848
imp 2812 2849
imp 2782 2850
imp 2778 2851
all 2852
all 2853
all 2650
all 2855
all 2856
spec 2857 17 1841
spec 2854 5 2858
spec 2763 1 2859
spec 2650 240 2860
mp 2453 2861 1841
mp 2458 2862 1841
mp 2488 2863 1841
mp 2515 2864 1841
= 240 142
imp 1119 1575
all 2867
+ 240 1
= 2869 377
imp 2870 89
all 2871
imp 2872 89
+ 377 1
= 2874 240
imp 2875 89
all 2876
imp 2877 89
+ 464 1
= 2879 5
imp 2880 89
all 2881
imp 2882 89
= 8 464
imp 2884 89
all 2885
imp 2886 89
= 377 1
imp 2887 2888
imp 2883 2889
spec 229 240 1841
spec 2890 142 2891
= 184 2045
imp 2893 89
all 2894
imp 2895 89
imp 2896 397
all 2897
all 2898
* 2670 5
s 2900
= 401 2901
imp 2902 89
all 2903
imp 2904 89
* 1 2901
+ 2906 127
= 17 2907
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
imp 2905 2912
imp 2913 89
imp 2914 89
imp 2899 2915
imp 2916 89
imp 2917 89
imp 372 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 2533
imp 1431 2927
all 2928
all 2929
imp 2930 89
imp 2320 2931
imp 2932 89
= 59 2045
imp 2934 89
all 2935
imp 2936 89
imp 2937 1063
all 2938
* 2045 5
+ 17 2940
* 2045 1
+ 51 2942
= 2941 2943
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 1804 2950
imp 2939 2951
all 2952
all 2953
imp 2954 89
imp 582 2955
imp 2956 89
imp 2957 2883
imp 2125 397
all 2959
all 2960
= 401 2147
imp 2962 89
all 2963
imp 2964 89
+ 2152 127
= 17 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2965 2971
imp 2972 89
imp 2973 89
imp 2961 2974
imp 2975 89
imp 2976 89
imp 372 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 2533
imp 1431 2986
all 2987
all 2988
imp 2989 89
imp 2179 2990
imp 2991 89
all 2958
imp 2993 89
imp 2992 2994
= 430 464
imp 2996 89
all 2997
imp 2998 89
= 377 0
imp 3000 2173
imp 2995 89
imp 2999 3002
imp 3003 89
imp 3001 3004
mp 3003 1841 1841
intro 3006
intro 3007
mp 3005 1841 3008
intro 3009
dne 3010
mp 2999 3011 1841
mp 2993 1841 1841
intro 3013
intro 3014
mp 2995 3012 3015
intro 3016
dne 3017
spec 2958 142 3018
= 59 2121
imp 3020 89
all 3021
imp 3022 89
imp 3023 1063
all 3024
imp 3025 1079
imp 3025 89
imp 3027 1093
imp 3028 89
imp 3026 3029
imp 3030 89
imp 307 3031
imp 2896 3032
all 3033
all 3034
+ 1371 1
= 3036 2901
imp 3037 89
all 3038
imp 3039 89
+ 2906 464
= 17 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
imp 3040 3046
imp 3047 89
imp 3048 89
imp 3035 3049
imp 3050 89
imp 3051 89
imp 1058 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
= 430 516
imp 3061 89
all 3062
imp 3063 89
imp 2142 2974
imp 3065 89
imp 3066 89
imp 1058 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 582
imp 3064 3076
spec 1625 377 1841
spec 3077 142 3078
mp 2999 3079 1841
mp 3060 3080 1841
mp 2320 1841 3081
= 184 2126
imp 3083 89
all 3084
imp 3085 89
v n14
= 59 3087
imp 3088 89
all 3089
imp 3090 89
imp 3091 1063
all 3092
imp 3093 1079
imp 3093 89
imp 3095 1093
imp 3096 89
imp 3094 3097
imp 3098 89
imp 307 3099
imp 3086 3100
all 3101
all 3102
+ 2670 1
s 2045
* 3105 5
s 3106
= 3104 3107
imp 3108 89
all 3109
imp 3110 89
* 1 3107
+ 3112 976
= 17 3113
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
imp 3111 3118
imp 3119 89
imp 3120 89
imp 3103 3121
imp 3122 89
imp 3123 89
imp 1058 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 2937 1170
all 3133
= 184 3087
imp 3135 89
all 3136
imp 3137 89
v n15
= 59 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 1063
all 3144
imp 3145 1079
imp 3145 89
imp 3147 1093
imp 3148 89
imp 3146 3149
imp 3150 89
imp 307 3151
imp 3138 3152
all 3153
all 3154
+ 2145 1
s 2121
* 3157 5
s 3158
= 3156 3159
imp 3160 89
all 3161
imp 3162 89
* 1 3159
+ 3164 1425
= 17 3165
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
imp 3163 3170
imp 3171 89
imp 3172 89
imp 3155 3173
imp 3174 89
imp 3175 89
imp 1058 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 2125 480
all 3185
all 3186
imp 3187 2974
imp 3188 89
imp 3189 89
imp 372 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 2950
imp 3184 3199
imp 3134 3200
imp 736 426
imp 3023 3202
all 3203
= 184 3139
imp 3205 89
all 3206
imp 3207 89
v n16
= 59 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 1063
all 3214
imp 3215 1079
imp 3215 89
imp 3217 1093
imp 3218 89
imp 3216 3219
imp 3220 89
imp 307 3221
imp 3208 3222
all 3223
all 3224
s 2126
* 3226 5
s 3227
= 239 3228
imp 3229 89
all 3230
imp 3231 89
* 1 3228
+ 3233 142
= 17 3234
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
imp 3232 3239
imp 3240 89
imp 3241 89
imp 3225 3242
imp 3243 89
imp 3244 89
imp 1058 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 594 532
all 3254
all 3255
imp 3256 612
imp 3257 89
imp 3258 89
imp 372 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
* 2121 5
+ 17 3268
* 2121 1
+ 51 3270
= 3269 3271
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3267 3278
imp 3253 3279
imp 3204 3280
all 3281
imp 2130 1170
all 3283
= 184 3209
imp 3285 89
all 3286
imp 3287 89
v n17
= 59 3289
imp 3290 89
all 3291
imp 3292 89
imp 3293 1063
all 3294
imp 3295 1079
imp 3295 89
imp 3297 1093
imp 3298 89
imp 3296 3299
imp 3300 89
imp 307 3301
imp 3288 3302
all 3303
all 3304
s 3087
* 3306 5
s 3307
= 239 3308
imp 3309 89
all 3310
imp 3311 89
* 1 3308
+ 3313 142
= 17 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3312 3319
imp 3320 89
imp 3321 89
imp 3305 3322
imp 3323 89
imp 3324 89
imp 1058 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
* 2126 5
+ 17 3334
* 2126 1
+ 51 3336
= 3335 3337
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 623 3344
imp 3333 3345
imp 3284 3346
all 3347
all 3348
mp 2302 1841 1841
intro 3350
intro 3351
mp 2304 1841 3352
intro 3353
dne 3354
mp 1873 1841 1841
intro 3356
intro 3357
mp 2301 3355 3358
intro 3359
dne 3360
spec 1872 516 3361
spec 3349 5 3362
spec 3282 377 3363
spec 3201 1 3364
mp 1431 3365 1841
mp 3132 3366 1841
mp 2926 3367 1841
intro 3368
intro 3369
gen 3370
gen 3371
mp 2930 3082 3372
intro 3373
mp 2933 3019 3374
mp 2878 2892 3375
* 5 127
refl 142
law 3378
subst 1690 142 3377 1841 3379
imp 2173 89
* 2518 1
= 3382 377
imp 3383 89
all 3384
imp 3385 89
+ 1011 1
= 3387 5
imp 3388 89
all 3389
imp 3390 89
imp 207 3391
imp 2544 3392
spec 1548 3377 1841
spec 3393 240 3394
+ 51 2097
= 2096 3396
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 2926 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 3386
imp 3386 3409
imp 3411 89
imp 3410 3412
mp 2550 1841 1841
intro 3414
intro 3415
mp 2552 1841 3416
intro 3417
dne 3418
spec 2549 240 3419
mp 3410 1841 1841
intro 3421
intro 3422
mp 3413 3420 3423
intro 3424
dne 3425
imp 2926 89
all 3427
spec 1045 1 1841
spec 1044 240 3429
imp 3198 2534
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
spec 3433 1 1841
mp 2926 1841 1841
imp 1429 1170
all 3438
imp 3198 2533
imp 3439 3440
imp 3086 397
all 3442
all 3443
= 401 3107
imp 3445 89
all 3446
imp 3447 89
+ 3112 127
= 17 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 3448 3454
imp 3455 89
imp 3456 89
imp 3444 3457
imp 3458 89
imp 3459 89
imp 372 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 2950
imp 2939 3469
all 3470
all 3471
imp 3472 89
imp 2999 3473
imp 3474 89
imp 1804 3278
imp 3025 3476
all 3477
all 3478
imp 3479 89
imp 582 3480
imp 3481 89
+ 516 1
= 3483 5
imp 3484 89
all 3485
imp 3486 89
imp 3482 3487
all 3488
imp 3489 89
imp 3475 3490
= 464 0
imp 3492 3000
imp 3491 89
imp 3064 3494
imp 3495 89
imp 3493 3496
mp 3495 1841 1841
intro 3498
intro 3499
mp 3497 1841 3500
intro 3501
dne 3502
mp 3064 3503 1841
mp 3475 1841 1841
intro 3505
intro 3506
mp 3491 3504 3507
intro 3508
dne 3509
mp 3472 1841 1841
intro 3511
intro 3512
mp 3474 3510 3513
intro 3514
dne 3515
spec 3471 5 3516
spec 3441 1 3517
mp 1148 3518 1841
mp 2926 3519 1841
mp 3403 3437 3520
intro 3521
mp 3406 3436 3522
intro 3523
mp 3435 1841 3524
intro 3525
gen 3526
mp 3428 3430 3527
intro 3528
dne 3529
mp 3409 3426 3530
mp 3386 3395 3531
= 0 240
imp 582 2355
spec 204 0 1841
spec 3534 240 3535
mp 2992 1841 1841
intro 3537
intro 3538
mp 2995 3012 3539
intro 3540
dne 3541
mp 2179 1841 1841
intro 3543
intro 3544
mp 2991 3542 3545
intro 3546
dne 3547
mp 2179 3536 3548
= 1 377
refl 240
law 3551
subst 3550 240 0 1841 3552
mp 3533 3549 3553
intro 3554
mp 3381 3532 3555
subst 2887 3377 142 3380 3556
mp 2873 3376 3557
intro 3558
* 464 976
= 184 3560
imp 3561 89
all 3562
imp 3563 89
imp 3564 397
all 3565
all 3566
* 240 464
s 3568
* 3569 5
s 3570
= 401 3571
imp 3572 89
all 3573
imp 3574 89
* 1 3571
+ 3576 127
= 17 3577
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
imp 3575 3582
imp 3583 89
imp 3584 89
imp 3567 3585
imp 3586 89
imp 3587 89
imp 372 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 3404
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
* 516 1425
= 184 3602
imp 3603 89
all 3604
imp 3605 89
imp 3606 480
all 3607
all 3608
* 377 516
s 3610
* 3611 5
s 3612
= 401 3613
imp 3614 89
all 3615
imp 3616 89
* 1 3613
+ 3618 127
= 17 3619
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 3617 3624
imp 3625 89
imp 3626 89
imp 3609 3627
imp 3628 89
imp 3629 89
imp 372 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 2534
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 1252 397
all 3644
all 3645
imp 3646 1271
imp 3647 89
imp 3648 89
imp 372 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 1146 1575
all 3658
imp 3657 3659
imp 2622 3660
imp 3643 3661
* 976 2045
= 184 3663
imp 3664 89
all 3665
imp 3666 89
imp 3667 532
all 3668
all 3669
s 3560
* 3671 5
s 3672
= 401 3673
imp 3674 89
all 3675
imp 3676 89
* 1 3673
+ 3678 127
= 17 3679
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
imp 3677 3684
imp 3685 89
imp 3686 89
imp 3670 3687
imp 3688 89
imp 3689 89
imp 372 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 2950 89
imp 3698 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
= 25 2629
imp 3705 89
all 3706
imp 3707 89
imp 1429 1575
all 3709
imp 623 3710
imp 3708 3711
imp 3704 3712
all 3713
imp 1717 1761
imp 3715 89
imp 3716 89
imp 372 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3278 89
imp 3725 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 2937 1575
all 3732
imp 3267 3733
imp 743 3734
imp 3731 3735
all 3736
all 3737
imp 3344 89
imp 3725 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3023 1575
all 3745
imp 3267 3746
imp 743 3747
imp 3744 3748
all 3749
all 3750
all 3751
imp 1815 89
imp 3725 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 1287 1575
all 3759
imp 3267 3760
imp 743 3761
imp 3758 3762
all 3763
all 3764
all 3765
all 3766
spec 3767 377 1841
spec 3752 1 3768
spec 3738 3377 3769
spec 3714 51 3770
spec 3662 1 3771
= 3382 2518
imp 3773 89
all 3774
imp 3775 89
imp 3601 3776
imp 3776 3601
imp 3778 89
imp 3777 3779
spec 2549 3377 3419
mp 3778 1841 1841
intro 3782
intro 3783
mp 3780 3781 3784
intro 3785
dne 3786
spec 92 3377 1841
mp 3776 3787 3788
mp 3601 3772 3789
mp 2522 1841 1841
intro 3791
intro 3792
mp 2552 1841 3793
intro 3794
dne 3795
mp 2522 3790 3796
spec 1282 1 1841
mp 1282 3797 3798
mp 2868 3559 3799
mp 2866 1841 3800
intro 3801
gen 3802
mp 2555 2865 3803
intro 3804
dne 3805
intro 3806
imp 2939 1079
imp 2939 89
imp 3809 1093
imp 3810 89
imp 3808 3811
imp 3812 89
imp 307 3813
imp 2199 3814
all 3815
all 3816
= 1013 2204
imp 3818 89
all 3819
imp 3820 89
+ 2209 1011
= 17 3822
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
imp 3821 3827
imp 3828 89
imp 3829 89
imp 3817 3830
imp 3831 89
imp 3832 89
imp 1058 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
+ 459 1
= 3842 2204
imp 3843 89
all 3844
imp 3845 89
+ 2209 377
= 17 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3846 3852
imp 3853 89
imp 3854 89
imp 3817 3855
imp 3856 89
imp 3857 89
imp 1058 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3035 2915
imp 3867 89
imp 3868 89
imp 1058 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
= 142 1
imp 3877 3878
imp 3060 3879
= 239 2147
imp 3881 89
all 3882
imp 3883 89
+ 2152 142
= 17 3885
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
imp 3884 3890
imp 3891 89
imp 3892 89
imp 2142 3893
imp 3894 89
imp 3895 89
imp 1058 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3075 119
imp 3904 3905
all 3906
spec 1247 240 1841
spec 3907 127 3908
spec 3880 2516 3909
mp 3866 3910 1841
imp 860 1296
all 3912
all 3913
s 2629
+ 3915 1
* 261 5
s 3917
= 3916 3918
imp 3919 89
all 3920
imp 3921 89
* 1 3918
+ 3923 2629
= 17 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 3922 3929
imp 3930 89
imp 3931 89
imp 3914 3932
imp 3933 89
imp 3934 89
imp 1058 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 2618 3943
imp 2604 3944
s 2741
+ 3946 1
= 3947 3918
imp 3948 89
all 3949
imp 3950 89
+ 3923 2741
= 17 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 3951 3957
imp 3958 89
imp 3959 89
imp 3914 3960
imp 3961 89
imp 3962 89
imp 1058 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 2735 3971
imp 2700 3972
all 3973
s 2065
+ 3975 1
= 3976 3918
imp 3977 89
all 3978
imp 3979 89
+ 3923 2065
= 17 3981
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 3980 3986
imp 3987 89
imp 3988 89
imp 3914 3989
imp 3990 89
imp 3991 89
imp 1058 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 2826 4000
imp 2812 4001
all 4002
all 4003
= 357 6
imp 4005 89
all 4006
imp 4007 89
= 59 183
imp 4009 89
all 4010
imp 4011 89
imp 1689 1407
imp 4012 4013
all 4014
imp 4015 89
imp 4008 4016
imp 4017 89
all 3945
all 4019
all 4020
imp 4018 4021
spec 4022 17 1841
mp 2453 4023 1841
spec 4004 5 4024
spec 3974 1 4025
spec 3945 240 4026
mp 2488 4027 1841
mp 2515 4028 1841
mp 3841 3911 4029
mp 2517 3807 4030
intro 4031
imp 860 2590
all 4033
all 4034
= 3104 3918
imp 4036 89
all 4037
imp 4038 89
+ 3923 976
= 17 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 4039 4045
imp 4046 89
imp 4047 89
imp 4035 4048
imp 4049 89
imp 4050 89
imp 372 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 2125 646
all 4060
all 4061
= 3104 2147
imp 4063 89
all 4064
imp 4065 89
+ 2152 976
= 17 4067
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
imp 4066 4072
imp 4073 89
imp 4074 89
imp 4062 4075
imp 4076 89
imp 4077 89
imp 372 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
subst 4086 464 183 1841 1841
subst 4059 377 6 1841 4087
mp 2515 4032 4088
intro 4089
imp 515 646
all 4091
all 4092
imp 4093 1201
imp 4094 89
imp 4095 89
imp 372 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
subst 4104 464 183 1841 1841
mp 2488 4090 4105
intro 4106
= 2454 5
imp 4108 89
all 4109
imp 4110 89
= 356 464
imp 4112 89
= 357 516
imp 4114 89
all 4115
imp 4116 89
= 356 1
imp 4118 89
imp 4119 4111
imp 2329 4120
spec 225 356 1841
spec 4121 464 4122
= 1 516
imp 1689 4124
imp 1146 4125
all 4126
imp 4127 89
imp 4117 4128
mp 4117 1841 1841
intro 4130
intro 4131
mp 4129 1841 4132
intro 4133
dne 4134
mp 4117 4123 4135
= 464 356
= 1 356
refl 356
law 4139
subst 4138 356 464 1841 4140
mp 4137 1841 4141
intro 4142
mp 4113 4136 4143
subst 4111 464 183 1841 4144
mp 2458 4107 4145
intro 4146
imp 1689 1409
imp 693 4148
all 4149
imp 4150 89
imp 2329 4151
imp 4152 89
subst 4153 464 183 1841 1841
mp 2453 4147 4154
mp 2438 1841 4155
intro 4156
gen 4157
mp 2402 2437 4158
intro 4159
dne 4160
mp 2370 1841 4161
intro 4162
gen 4163
mp 2316 2369 4164
intro 4165
dne 4166
mp 37 1841 4167
intro 4168
gen 4169
mp 2316 2347 4170
intro 4171
dne 4172
mp 119 1841 4173
intro 4174
= 17 51
= 17 1
imp 689 4177
imp 136 4178
spec 229 5 1841
spec 4179 1 4180
imp 1804 1783
imp 1289 4182
all 4183
all 4184
imp 4185 89
imp 582 4186
imp 4187 89
mp 1828 1841 1841
intro 4189
intro 4190
mp 1830 1841 4191
intro 4192
dne 4193
mp 842 4194 1841
mp 1824 1841 1841
intro 4196
intro 4197
mp 1826 4195 4198
intro 4199
dne 4200
spec 1823 1 4201
imp 1844 1761
imp 4203 89
imp 4204 89
imp 1058 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 4213 582
imp 728 4214
spec 1625 17 1841
spec 4215 1 4216
mp 842 4217 1841
mp 1243 4218 1841
mp 582 1841 4219
imp 1888 1438
all 4221
all 4222
imp 4223 1923
imp 4224 89
imp 4225 89
imp 1058 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 1062 1170
all 4235
imp 1489 480
all 4237
all 4238
imp 4239 1761
imp 4240 89
imp 4241 89
imp 372 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 1815
imp 3866 4251
imp 4236 4252
imp 1119 3202
all 4254
= 239 2901
imp 4256 89
all 4257
imp 4258 89
+ 2906 142
= 17 4260
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
imp 4259 4265
imp 4266 89
imp 4267 89
imp 3035 4268
imp 4269 89
imp 4270 89
imp 1058 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
= 1986 1877
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 3267 4286
imp 4279 4287
imp 4255 4288
all 4289
imp 1146 1170
all 4291
imp 623 3403
imp 3904 4293
imp 4292 4294
all 4295
all 4296
spec 1872 142 3361
spec 4297 5 4298
spec 4290 17 4299
spec 4253 1 4300
mp 1289 4301 1841
mp 4234 4302 1841
mp 1804 4303 1841
intro 4304
intro 4305
gen 4306
gen 4307
mp 4185 4220 4308
intro 4309
mp 4188 4202 4310
mp 123 4181 4311
refl 1
law 4313
subst 1409 1 51 1841 4314
mp 1790 1841 1841
intro 4316
intro 4317
mp 1826 4195 4318
intro 4319
dne 4320
mp 578 1841 1841
intro 4322
intro 4323
mp 1789 4321 4324
intro 4325
dne 4326
subst 689 51 1 4315 4327
mp 219 4312 4328
intro 4329
= 51 51
imp 4331 89
= 51 356
imp 4332 4333
imp 4334 1607
spec 1683 51 1841
spec 4335 1 4336
refl 51
law 4338
mp 4331 1841 4339
intro 4340
dne 4341
intro 4342
mp 4334 4337 4343
= 239 3918
imp 4345 89
all 4346
imp 4347 89
+ 3923 142
= 17 4349
imp 4350 89
all 4351
imp 4352 89
imp 4353 89
imp 4348 4354
imp 4355 89
imp 4356 89
imp 3914 4357
imp 4358 89
imp 4359 89
imp 1058 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
subst 4368 17 51 1841 1841
mp 1606 4344 4369
mp 426 4330 4370
intro 4371
imp 376 1714
all 4373
all 4374
= 1718 359
imp 4376 89
all 4377
imp 4378 89
+ 364 240
= 17 4380
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
imp 4379 4385
imp 4386 89
imp 4387 89
imp 4375 4388
imp 4389 89
imp 4390 89
imp 372 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 376 1904
all 4400
all 4401
imp 4402 414
imp 4403 89
imp 4404 89
imp 372 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 426
spec 428 142 1841
spec 4414 17 4415
imp 860 1904
all 4417
all 4418
= 3842 3918
imp 4420 89
all 4421
imp 4422 89
+ 3923 377
= 17 4424
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
imp 4423 4429
imp 4430 89
imp 4431 89
imp 4419 4432
imp 4433 89
imp 4434 89
imp 372 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
subst 4443 127 0 1841 1841
mp 4399 4416 4444
mp 4176 4372 4445
mp 119 1841 4446
intro 4447
mp 2313 4175 4448
intro 4449
dne 4450
intro 4451
= 401 1909
imp 4453 89
all 4454
imp 4455 89
+ 1914 127
= 17 4457
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 4456 4462
imp 4463 89
imp 4464 89
imp 1907 4465
imp 4466 89
imp 4467 89
imp 372 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 582
imp 594 2061
all 4478
all 4479
imp 4480 612
imp 4481 89
imp 4482 89
imp 372 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 4491 582
all 4492
spec 627 142 1841
mp 2320 4494 2346
spec 4493 127 4495
spec 4477 17 4496
mp 1742 4497 1841
mp 842 4452 4498
intro 4499
intro 4500
intro 4501
intro 4502
intro 4503
gen 4504
gen 4505
gen 4506
gen 4507
gen 4508
mp 1840 2311 4509
intro 4510
intro 4511
intro 4512
intro 4513
intro 4514
intro 4515
spec 1675 1 1841
mp 1678 1841 1841
subst 4368 5 356 4518 1841
mp 1674 4517 4519
mp 426 1841 4520
intro 4521
spec 1607 1 1841
subst 4368 5 51 1841 1841
mp 1606 4523 4524
mp 426 1841 4525
intro 4526
mp 1678 4522 4527
intro 4528
dne 4529
intro 4530
intro 4531
gen 4532
gen 4533
mp 1684 4516 4534
intro 4535
= 357 1649
imp 4537 89
all 4538
imp 4539 89
+ 1654 51
= 17 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 4540 4546
imp 4547 89
imp 4548 89
imp 1646 4549
imp 4550 89
imp 4551 89
imp 1058 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
= 239 1649
imp 4561 89
all 4562
imp 4563 89
+ 1654 142
= 17 4565
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
imp 4564 4570
imp 4571 89
imp 4572 89
imp 1646 4573
imp 4574 89
imp 4575 89
imp 1058 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 1674 119
imp 4584 4585
all 4586
imp 515 1643
all 4588
all 4589
imp 4590 1201
imp 4591 89
imp 4592 89
imp 1058 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4590 551
imp 4602 89
imp 4603 89
imp 1058 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 119
imp 4601 4613
all 4614
all 4615
spec 1217 356 1841
spec 4616 356 4617
spec 4587 1 4618
spec 4586 51 4619
mp 1674 4620 1841
imp 1634 1564
all 4622
imp 1252 1643
all 4624
all 4625
= 430 1257
imp 4627 89
all 4628
imp 4629 89
+ 1262 0
= 17 4631
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 4630 4636
imp 4637 89
imp 4638 89
imp 4626 4639
imp 4640 89
imp 4641 89
imp 1058 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4626 1271
imp 4651 89
imp 4652 89
imp 1058 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
= 1336 1649
imp 4662 89
all 4663
imp 4664 89
+ 1654 261
= 17 4666
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
imp 4665 4671
imp 4672 89
imp 4673 89
imp 1646 4674
imp 4675 89
imp 4676 89
imp 1058 4677
imp 4678 89
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4623 4685
imp 4661 4686
imp 594 1643
all 4688
all 4689
imp 4690 612
imp 4691 89
imp 4692 89
imp 1058 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 463 1643
all 4702
all 4703
imp 4704 1349
imp 4705 89
imp 4706 89
imp 1058 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 1636 4715
imp 4701 4716
all 4717
spec 1364 356 1841
spec 4718 51 4719
spec 4687 0 4720
imp 102 426
imp 1634 4722
all 4723
imp 4724 89
imp 376 1643
all 4726
all 4727
imp 4728 1300
imp 4729 89
imp 4730 89
imp 1058 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4728 414
imp 4740 89
imp 4741 89
imp 1058 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4725 4661
imp 4750 4751
imp 4704 500
imp 4753 89
imp 4754 89
imp 1058 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
imp 1638 4763
imp 4701 4764
all 4765
spec 1333 356 1841
spec 4766 0 4767
spec 4752 0 4768
spec 1311 356 1841
mp 4739 4769 4770
= 356 51
= 357 356
imp 4773 89
all 4774
imp 4775 89
= 51 1
imp 4777 89
imp 2329 4778
spec 204 51 1841
spec 4779 356 4780
spec 107 356 1841
mp 4776 4781 4782
subst 4138 356 51 1841 4140
mp 4333 4783 4784
intro 4785
* 356 1
= 4787 0
imp 4788 89
all 4789
imp 4790 89
= 4787 356
imp 4792 89
all 4793
imp 4794 89
spec 4723 356 1841
spec 92 356 1841
mp 4795 4796 4797
spec 102 356 1841
mp 4791 4798 4799
mp 4772 4786 4800
intro 4801
mp 4725 4771 4802
mp 4650 4721 4803
imp 4623 1568
imp 1568 4623
imp 4806 89
imp 4805 4807
spec 1573 356 1841
mp 4806 1841 1841
intro 4810
intro 4811
mp 4808 4809 4812
intro 4813
dne 4814
intro 1841
mp 1568 4815 4816
mp 4623 4804 4817
mp 4560 4621 4818
intro 4819
gen 4820
mp 1676 4536 4821
intro 4822
= 357 17
imp 4824 89
all 4825
imp 4826 89
imp 1630 1098
all 4828
all 4829
imp 4830 4549
imp 4831 89
imp 4832 89
imp 1058 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
= 357 127
imp 4842 89
all 4843
imp 4844 89
imp 1630 1128
all 4846
all 4847
imp 4848 4549
imp 4849 89
imp 4850 89
imp 1058 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 1243 582
imp 4859 4860
imp 4845 4861
= 357 142
imp 4863 89
all 4864
imp 4865 89
imp 1630 1155
all 4867
all 4868
imp 4869 4573
imp 4870 89
imp 4871 89
imp 1058 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4213 123
imp 4880 4881
imp 4866 4882
all 4883
imp 1630 1438
all 4885
all 4886
imp 4887 4573
imp 4888 89
imp 4889 89
imp 1058 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 1534
imp 4845 4899
all 4900
all 4901
imp 1489 3814
all 4903
all 4904
imp 4905 1508
imp 4906 89
imp 4907 89
imp 1058 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 515 3814
all 4917
all 4918
imp 4919 551
imp 4920 89
imp 4921 89
imp 1058 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4930 123
imp 4916 4931
imp 147 4932
all 4933
all 4934
all 4935
spec 1540 5 1841
spec 4936 356 4937
spec 4902 5 4938
spec 4884 51 4939
spec 4862 1 4940
mp 4827 4941 1841
imp 780 1564
all 4943
imp 1252 1098
all 4945
all 4946
imp 4947 4639
imp 4948 89
imp 4949 89
imp 1058 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 1252 1128
all 4959
all 4960
imp 4961 1271
imp 4962 89
imp 4963 89
imp 1058 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 846 1564
all 4973
imp 4848 4674
imp 4975 89
imp 4976 89
imp 1058 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4974 4985
imp 4972 4986
imp 594 1155
all 4988
all 4989
imp 4990 612
imp 4991 89
imp 4992 89
imp 1058 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 736 1063
all 5002
imp 463 1155
all 5004
all 5005
imp 5006 1349
imp 5007 89
imp 5008 89
imp 1058 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5003 5017
imp 5001 5018
all 5019
spec 1364 5 1841
spec 5020 51 5021
spec 4987 0 5022
imp 780 4722
all 5024
imp 5025 89
imp 1101 1300
imp 5027 89
imp 5028 89
imp 1058 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 376 1128
all 5038
all 5039
imp 5040 414
imp 5041 89
imp 5042 89
imp 1058 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 846 4722
all 5052
imp 5053 89
imp 5054 4972
imp 5051 5055
imp 5003 89
imp 5006 500
imp 5058 89
imp 5059 89
imp 1058 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5057 5068
imp 5001 5069
all 5070
spec 1333 5 1841
spec 5071 0 5072
spec 5056 0 5073
spec 1311 5 1841
mp 5037 5074 5075
= 51 5
spec 4779 5 4780
mp 4827 5078 1841
= 1 17
refl 5
law 5081
subst 5080 5 51 1841 5082
mp 5077 5079 5083
intro 5084
= 70 0
imp 5086 89
all 5087
imp 5088 89
= 70 17
imp 5090 89
all 5091
imp 5092 89
spec 5024 5 1841
spec 92 5 1841
mp 5093 5094 5095
spec 102 5 1841
mp 5089 5096 5097
mp 1677 5085 5098
intro 5099
mp 5026 5076 5100
mp 4958 5023 5101
imp 4944 1568
imp 1568 4944
imp 5104 89
imp 5103 5105
spec 1573 5 1841
mp 5104 1841 1841
intro 5108
intro 5109
mp 5106 5107 5110
intro 5111
dne 5112
mp 1568 5113 4816
mp 4944 5102 5114
mp 4841 4942 5115
mp 1622 5116 1841
intro 5117
imp 5077 89
imp 4778 2329
imp 582 5120
spec 225 51 1841
spec 5121 5 5122
mp 578 5123 1841
subst 426 51 5 1841 4339
mp 1677 1841 5125
intro 5126
mp 5119 5124 5127
mp 4827 5118 5128
mp 582 1841 5129
intro 5130
imp 4777 582
spec 125 51 1841
spec 5132 1 5133
subst 1409 1 51 4525 4314
mp 4777 5134 5135
mp 582 1841 5136
intro 5137
mp 1678 5131 5138
intro 5139
dne 5140
intro 5141
intro 5142
gen 5143
gen 5144
mp 1626 4823 5145
intro 5146
= 357 1257
imp 5148 89
all 5149
imp 5150 89
+ 1262 51
= 17 5152
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
imp 5151 5157
imp 5158 89
imp 5159 89
imp 1595 5160
imp 5161 89
imp 5162 89
imp 1058 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
= 239 1257
imp 5172 89
all 5173
imp 5174 89
+ 1262 142
= 17 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 5175 5181
imp 5182 89
imp 5183 89
imp 1595 5184
imp 5185 89
imp 5186 89
imp 1058 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 1606 119
imp 5195 5196
all 5197
imp 515 1592
all 5199
all 5200
imp 5201 1201
imp 5202 89
imp 5203 89
imp 1058 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5201 551
imp 5213 89
imp 5214 89
imp 1058 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5223 119
imp 5212 5224
all 5225
all 5226
spec 1217 51 1841
spec 5227 51 5228
spec 5198 1 5229
spec 5197 51 5230
mp 1606 5231 1841
imp 1563 4722
all 5233
imp 376 1592
all 5235
all 5236
imp 5237 1300
imp 5238 89
imp 5239 89
imp 1058 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 5237 414
imp 5249 89
imp 5250 89
imp 1058 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
= 1336 1257
imp 5260 89
all 5261
imp 5262 89
+ 1262 261
= 17 5264
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 5263 5269
imp 5270 89
imp 5271 89
imp 1595 5272
imp 5273 89
imp 5274 89
imp 1058 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5234 5283
imp 5259 5284
imp 594 1592
all 5286
all 5287
imp 5288 612
imp 5289 89
imp 5290 89
imp 1058 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 463 1592
all 5300
all 5301
imp 5302 1349
imp 5303 89
imp 5304 89
imp 1058 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 1585 5313
imp 5299 5314
all 5315
spec 1364 51 1841
spec 5316 0 5317
spec 5285 0 5318
spec 1311 51 1841
mp 5248 5319 5320
imp 5234 1568
imp 1568 5234
imp 5323 89
imp 5322 5324
spec 1582 0 1841
mp 5323 1841 1841
intro 5327
intro 5328
mp 5325 5326 5329
intro 5330
dne 5331
mp 1568 5332 4816
mp 5234 5321 5333
mp 5171 5232 5334
intro 5335
gen 5336
mp 1608 5147 5337
intro 5338
intro 4816
mp 1578 1841 5340
spec 1564 1 1841
mp 1563 5342 1841
intro 5343
intro 5344
gen 5345
intro 5346
mp 1579 5341 5347
intro 5348
gen 5349
mp 1583 5339 5350
intro 5351
mp 1569 1841 5340
mp 1570 5353 5347
intro 5354
gen 5355
mp 1574 5352 5356
intro 5357
spec 1558 1 1841
spec 1557 51 5359
mp 1563 5360 1841
spec 97 1 1841
mp 97 5361 5362
intro 5363
gen 5364
mp 1565 5358 5365
intro 5366
imp 1744 89
= 663 5
imp 5369 89
all 5370
imp 5371 89
imp 207 136
imp 5372 5373
spec 1548 5 1841
spec 5374 1 5375
mp 1545 5376 1841
mp 207 5377 1841
mp 123 4181 5378
spec 1548 1 1841
spec 1547 5 5380
mp 693 5381 1841
mp 5368 5382 1841
mp 219 5379 5383
mp 119 1841 5384
intro 5385
subst 5080 5 0 1841 5082
subst 119 0 5 5387 1841
intro 5388
= 48 17
imp 5390 89
all 5391
imp 5392 89
spec 1554 5 1841
subst 780 1 0 1841 1841
mp 5393 5394 5395
mp 1744 5389 5396
subst 1409 1 5 5397 4314
mp 119 1841 5398
intro 5399
mp 207 5386 5400
intro 5401
dne 5402
mp 119 1841 5403
intro 5404
subst 1409 1 0 1841 4314
subst 4177 0 1 5406 1841
intro 5407
spec 1554 1 1841
subst 693 5 0 1841 1841
mp 1553 5409 5410
mp 206 5408 5411
mp 119 1841 5412
intro 5413
mp 5368 5405 5414
intro 5415
dne 5416
intro 5417
intro 5418
gen 5419
gen 5420
mp 1559 5367 5421
intro 5422
spec 49 1 1841
* 0 5
= 1 5425
refl 48
law 5427
subst 5426 48 5 1841 5428
subst 4177 48 0 5424 5429
mp 1744 1841 5430
intro 5431
gen 5432
mp 1552 1841 5433
intro 5434
dne 5435
intro 5436
gen 5437
mp 1555 5423 5438
intro 5439
+ 163 1
= 5441 17
imp 5442 89
all 5443
imp 5444 89
= 128 163
imp 5446 89
all 5447
imp 5448 89
= 143 161
imp 5450 89
all 5451
imp 5452 89
= 162 5
imp 5454 89
all 5455
imp 5456 89
imp 5457 908
imp 5453 5458
= 2869 17
imp 5460 89
all 5461
imp 5462 89
= 2869 5
imp 5464 89
all 5465
imp 5466 89
imp 123 5467
imp 5463 5468
all 5469
spec 140 17 1841
spec 5470 70 5471
spec 5459 5 5472
* 142 5
= 143 5474
imp 5475 89
all 5476
imp 5477 89
imp 582 5478
spec 684 17 1841
spec 5479 1 5480
spec 2357 1 2358
spec 112 1 1841
mp 112 5482 5483
subst 206 0 1 1841 2364
mp 206 1841 5485
intro 5486
mp 2355 5484 5487
mp 582 5481 5488
mp 5449 5473 5489
= 163 1
imp 5491 5457
spec 125 70 1841
spec 5492 5 5493
mp 1542 5494 1841
mp 5445 5490 5495
intro 5496
* 17 0
mul0 17
law 5499
= 163 663
refl 70
law 5502
subst 5501 1 0 1841 5503
subst 5491 5498 0 5500 5504
= 1 163
subst 5506 70 5 1841 5503
subst 4177 70 0 5505 5507
mp 1744 1841 5508
intro 5509
mp 207 5497 5510
mp 132 1841 5511
intro 5512
gen 5513
mp 1544 1841 5514
intro 5515
dne 5516
intro 5517
intro 5518
gen 5519
gen 5520
mp 1549 5440 5521
intro 5522
= 25 150
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
imp 132 5528
+ 976 240
= 184 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 3814
all 5535
all 5536
+ 464 127
s 5538
* 5539 5
s 5540
= 239 5541
imp 5542 89
all 5543
imp 5544 89
* 1 5541
+ 5546 142
= 17 5547
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
imp 5545 5552
imp 5553 89
imp 5554 89
imp 5537 5555
imp 5556 89
imp 5557 89
imp 1058 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
+ 1425 377
= 184 5567
imp 5568 89
all 5569
imp 5570 89
imp 5571 3032
all 5572
all 5573
+ 516 142
s 5575
* 5576 5
s 5577
= 401 5578
imp 5579 89
all 5580
imp 5581 89
* 1 5578
+ 5583 127
= 17 5584
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 5582 5589
imp 5590 89
imp 5591 89
imp 5574 5592
imp 5593 89
imp 5594 89
imp 1058 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
= 8 148
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
imp 908 5608
imp 5609 89
imp 5603 5610
+ 2045 377
= 184 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 2139
all 5617
all 5618
+ 976 142
s 5620
* 5621 5
s 5622
= 401 5623
imp 5624 89
all 5625
imp 5626 89
* 1 5623
+ 5628 127
= 17 5629
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
imp 5627 5634
imp 5635 89
imp 5636 89
imp 5619 5637
imp 5638 89
imp 5639 89
imp 1058 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
+ 240 17
= 8 5649
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
imp 5467 5654
imp 5655 89
imp 5648 5656
all 5657
imp 1888 3814
all 5659
all 5660
imp 5661 1923
imp 5662 89
imp 5663 89
imp 1058 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 2199 3032
all 5673
all 5674
= 401 2204
imp 5676 89
all 5677
imp 5678 89
+ 2209 127
= 17 5680
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
imp 5679 5685
imp 5686 89
imp 5687 89
imp 5675 5688
imp 5689 89
imp 5690 89
imp 1058 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
+ 2121 377
= 184 5700
imp 5701 89
all 5702
imp 5703 89
imp 5704 3100
all 5705
all 5706
+ 1425 142
s 5708
* 5709 5
s 5710
= 401 5711
imp 5712 89
all 5713
imp 5714 89
* 1 5711
+ 5716 127
= 17 5717
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
imp 5715 5722
imp 5723 89
imp 5724 89
imp 5707 5725
imp 5726 89
imp 5727 89
imp 1058 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 1478
all 5737
all 5738
imp 5699 5739
imp 594 2139
all 5741
all 5742
imp 5743 612
imp 5744 89
imp 5745 89
imp 1058 5746
imp 5747 89
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 1424 3152
all 5755
all 5756
imp 5757 1459
imp 5758 89
imp 5759 89
imp 1058 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5768 1478
all 5769
all 5770
imp 5754 5771
all 5772
spec 1484 240 1841
spec 5773 142 5774
spec 5740 17 5775
mp 5672 5776 1841
spec 5658 1 5777
spec 5611 5 5778
imp 860 3032
all 5780
all 5781
= 1718 3918
imp 5783 89
all 5784
imp 5785 89
+ 3923 240
= 17 5787
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
imp 5786 5792
imp 5793 89
imp 5794 89
imp 5782 5795
imp 5796 89
imp 5797 89
imp 1058 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
= 1 824
refl 143
law 5808
subst 5807 143 127 1841 5809
subst 5806 127 143 5810 1841
mp 5566 5779 5811
mp 132 1841 1841
intro 5813
intro 5814
mp 5529 5812 5815
intro 5816
dne 5817
mp 132 1841 5818
intro 5819
gen 5820
mp 146 1841 5821
intro 5822
dne 5823
intro 5824
intro 5825
intro 5826
gen 5827
gen 5828
gen 5829
gen 5830
gen 5831
mp 1541 5523 5832
intro 5833
+ 516 459
= 184 5835
imp 5836 89
all 5837
imp 5838 89
imp 5839 1438
all 5840
all 5841
+ 377 238
s 5843
* 5844 5
s 5845
= 401 5846
imp 5847 89
all 5848
imp 5849 89
* 1 5846
+ 5851 127
= 17 5852
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
imp 5850 5857
imp 5858 89
imp 5859 89
imp 5842 5860
imp 5861 89
imp 5862 89
imp 1058 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
+ 127 183
= 8 5872
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
imp 136 5877
imp 5878 89
imp 5871 5879
all 5880
imp 1480 5881
all 5882
+ 464 0
= 184 5884
imp 5885 89
all 5886
imp 5887 89
imp 5888 1155
all 5889
all 5890
+ 240 0
s 5892
* 5893 5
s 5894
= 401 5895
imp 5896 89
all 5897
imp 5898 89
* 1 5895
+ 5900 127
= 17 5901
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 5899 5906
imp 5907 89
imp 5908 89
imp 5891 5909
imp 5910 89
imp 5911 89
imp 1058 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
+ 17 0
= 8 5921
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
imp 123 5926
imp 5927 89
imp 5920 5928
all 5929
ind 1480
imp 4177 136
spec 125 5 1841
spec 5932 1 5933
imp 1492 1731
imp 5935 89
imp 5936 89
imp 1058 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 1492 1761
imp 5946 89
imp 5947 89
imp 1058 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 5956 4177
imp 5945 5957
imp 5661 2245
imp 5959 89
imp 5960 89
imp 1058 5961
imp 5962 89
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 5661 4465
imp 5970 89
imp 5971 89
imp 1058 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 5980 119
imp 5969 5981
all 5982
imp 515 3032
all 5984
all 5985
imp 5986 1201
imp 5987 89
imp 5988 89
imp 1058 5989
imp 5990 89
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 5986 551
imp 5998 89
imp 5999 89
imp 1058 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 6008 119
imp 5997 6009
all 6010
all 6011
spec 1217 127 1841
spec 6012 17 6013
spec 5983 5 6014
spec 5958 1 6015
mp 1212 6016 1841
imp 860 1438
all 6018
all 6019
imp 6020 4357
imp 6021 89
imp 6022 89
imp 1058 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
add0 17
law 6032
subst 6031 5921 17 6033 1841
mp 1169 6017 6034
mp 119 5934 6035
mp 123 1841 6036
+ 5 0
= 1 6038
spec 125 1 1841
spec 124 6038 6040
= 1 5921
add0 5
law 6043
refl 6038
law 6045
subst 6042 6038 5 6044 6046
subst 5080 5 1 6035 5082
subst 119 5 6038 6047 6048
mp 6039 6041 6049
mp 5925 6037 6050
intro 6051
intro 6052
gen 6053
mp 5930 5931 6054
+ 976 464
= 184 6056
imp 6057 89
all 6058
imp 6059 89
imp 6060 3814
all 6061
all 6062
+ 464 240
s 6064
* 6065 5
s 6066
= 401 6067
imp 6068 89
all 6069
imp 6070 89
* 1 6067
+ 6072 127
= 17 6073
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
imp 6071 6078
imp 6079 89
imp 6080 89
imp 6063 6081
imp 6082 89
imp 6083 89
imp 1058 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
all 6093
imp 594 3032
all 6095
all 6096
imp 6097 612
imp 6098 89
imp 6099 89
imp 1058 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
spec 1369 142 1841
spec 6111 150 6112
= 143 17
imp 6114 89
all 6115
imp 6116 89
+ 142 261
= 25 6118
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
imp 6117 6123
imp 6124 89
+ 142 127
= 8 6126
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
imp 908 6131
imp 6132 89
= 59 1442
imp 6134 89
all 6135
imp 6136 89
imp 6137 426
imp 1062 6138
all 6139
imp 6140 89
+ 240 238
= 8 6142
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 5467 6147
imp 6148 89
imp 6140 209
imp 6141 119
imp 6151 89
imp 6150 6152
s 6056
= 184 6154
imp 6155 89
all 6156
imp 6157 89
imp 6158 3814
all 6159
all 6160
s 6065
* 6162 5
s 6163
= 239 6164
imp 6165 89
all 6166
imp 6167 89
* 1 6164
+ 6169 142
= 17 6170
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
imp 6168 6175
imp 6176 89
imp 6177 89
imp 6161 6178
imp 6179 89
imp 6180 89
imp 1058 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
all 6187
imp 6188 89
+ 1425 516
= 184 6190
imp 6191 89
all 6192
imp 6193 89
imp 6194 3032
all 6195
all 6196
s 1420
* 6198 5
s 6199
= 239 6200
imp 6201 89
all 6202
imp 6203 89
* 1 6200
+ 6205 142
= 17 6206
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
imp 6204 6211
imp 6212 89
imp 6213 89
imp 6197 6214
imp 6215 89
imp 6216 89
imp 1058 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
s 6190
= 184 6226
imp 6227 89
all 6228
imp 6229 89
imp 6230 3032
all 6231
all 6232
s 6198
* 6234 5
s 6235
= 401 6236
imp 6237 89
all 6238
imp 6239 89
* 1 6236
+ 6241 127
= 17 6242
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 6240 6247
imp 6248 89
imp 6249 89
imp 6233 6250
imp 6251 89
imp 6252 89
imp 1058 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
= 59 6064
imp 6262 89
all 6263
imp 6264 89
imp 6265 426
imp 1119 6266
all 6267
imp 6268 1407
imp 6268 89
imp 6270 1409
imp 6271 89
imp 6269 6272
imp 6273 89
imp 6261 6274
imp 6225 6275
+ 2045 976
= 184 6277
imp 6278 89
all 6279
imp 6280 89
imp 6281 2139
all 6282
all 6283
* 6154 5
s 6285
= 239 6286
imp 6287 89
all 6288
imp 6289 89
* 1 6286
+ 6291 142
= 17 6292
imp 6293 89
all 6294
imp 6295 89
imp 6296 89
imp 6290 6297
imp 6298 89
imp 6299 89
imp 6284 6300
imp 6301 89
imp 6302 89
imp 1058 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
all 6309
imp 6310 89
s 6277
= 184 6312
imp 6313 89
all 6314
imp 6315 89
imp 6316 2139
all 6317
all 6318
s 6154
* 6320 5
s 6321
= 401 6322
imp 6323 89
all 6324
imp 6325 89
* 1 6322
+ 6327 127
= 17 6328
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
imp 6326 6333
imp 6334 89
imp 6335 89
imp 6319 6336
imp 6337 89
imp 6338 89
imp 1058 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
= 59 1420
imp 6348 89
all 6349
imp 6350 89
imp 6351 426
imp 1146 6352
all 6353
imp 6354 1407
imp 6354 89
imp 6356 1409
imp 6357 89
imp 6355 6358
imp 6359 89
imp 6347 6360
imp 6311 6361
all 6362
imp 515 3100
all 6364
all 6365
imp 6366 1201
imp 6367 89
imp 6368 89
imp 1058 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 1375 3100
all 6378
all 6379
imp 6380 1395
imp 6381 89
imp 6382 89
imp 1058 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 3439 1407
imp 3439 89
imp 6393 1409
imp 6394 89
imp 6392 6395
imp 6396 89
imp 6391 6397
imp 6377 6398
all 6399
all 6400
spec 1418 240 1841
spec 6401 148 6402
spec 6363 1 6403
spec 6276 5 6404
mp 6092 6405 1841
+ 142 183
s 148
+ 240 261
= 6409 1
+ 17 142
+ 51 6411
+ 240 127
s 6413
= 1 6414
= 6414 1
+ 6411 51
+ 127 240
+ 6418 51
= 6419 1
+ 51 142
+ 17 6421
+ 127 430
+ 51 128
= 6423 6424
+ 142 8
+ 5 143
= 6426 6427
all 6428
spec 34 17 1841
spec 6429 51 6430
spec 6425 142 6431
+ 142 51
+ 17 6433
+ 240 51
+ 127 6435
= 6436 128
+ 1 240
= 2869 6438
spec 15 142 1841
spec 6439 51 6440
refl 6434
law 6442
subst 6437 6433 6421 6441 6443
+ 6418 1
+ 127 2869
= 6445 6446
+ 142 5
+ 6448 1
= 6449 6426
all 6450
spec 23 17 1841
spec 6451 142 6452
spec 6447 51 6453
subst 6420 6434 6422 6444 6454
subst 6420 6422 6412 6432 6455
s 6411
= 1 6419
+ 6411 0
s 6459
+ 6418 0
s 6461
= 6462 208
add0 6411
law 6464
refl 6460
law 6466
subst 6463 6459 6411 6465 6467
addS 6411 0
law 6469
subst 6420 6460 6457 6468 6470
refl 6417
law 6472
subst 6458 6417 6457 6471 6473
= 6414 208
spec 6439 17 6440
refl 6408
law 6477
subst 6475 148 6411 6476 6478
subst 6416 6457 6417 6474 6479
subst 6416 6417 6412 6456 6480
subst 6415 6408 6412 6481 6478
+ 51 17
+ 142 6483
+ 51 127
+ 240 6485
= 6486 1
+ 51 148
+ 51 6413
= 6489 430
refl 6488
law 6491
subst 6490 148 6411 6476 6492
+ 240 430
+ 51 2869
= 6494 6495
+ 377 8
+ 5 2874
= 6497 6498
all 6499
spec 34 142 1841
spec 6500 51 6501
spec 6496 17 6502
subst 6487 6488 6412 6493 6503
= 6409 2869
= 261 1
+ 17 51
+ 1 127
= 128 6508
spec 15 17 1841
spec 6509 51 6510
+ 127 51
= 1 6512
= 6512 1
s 5921
+ 127 0
s 6516
= 6517 208
refl 6515
law 6519
subst 6518 5921 17 6033 6520
addS 17 0
law 6522
subst 6514 6515 183 6521 6523
refl 6507
law 6525
subst 6513 6507 183 6524 6526
subst 6506 6507 6483 6511 6527
refl 6407
law 6529
subst 6505 183 6483 6528 6530
subst 6410 6484 6412 6504 6531
subst 6410 6412 6408 6482 6532
subst 5806 6407 6408 6533 1841
mp 6189 6406 6534
mp 6151 1841 1841
intro 6536
intro 6537
mp 6153 6535 6538
intro 6539
dne 6540
mp 6141 6541 1841
subst 5080 5 1 6542 5082
= 8 6118
imp 6544 89
all 6545
imp 6546 89
mp 908 1841 1841
+ 6126 1
= 6549 6118
imp 6550 89
all 6551
imp 6552 89
+ 240 142
= 25 6554
imp 6555 89
all 6556
imp 6557 89
+ 6554 1
= 6559 5
imp 6560 89
all 6561
imp 6562 89
imp 6563 123
imp 6558 6564
spec 140 1 1841
spec 139 1471 6566
spec 6565 5872 6567
mp 6130 6568 1841
= 128 261
imp 6570 89
all 6571
imp 6572 89
= 143 142
imp 6574 89
all 6575
imp 6576 89
= 2869 240
imp 6578 89
all 6579
imp 6580 89
= 6559 824
imp 6582 89
all 6583
imp 6584 89
imp 908 6585
imp 6581 6586
= 2874 377
imp 6588 89
all 6589
imp 6590 89
+ 377 17
+ 6592 1
+ 377 5
= 6593 6594
imp 6595 89
all 6596
imp 6597 89
imp 123 6598
imp 6591 6599
all 6600
= 2879 127
imp 6602 89
all 6603
imp 6604 89
+ 464 17
+ 6606 1
= 6607 150
imp 6608 89
all 6609
imp 6610 89
imp 123 6611
imp 6605 6612
all 6613
all 6614
spec 159 127 1841
spec 6615 127 6616
spec 6601 17 6617
spec 6587 183 6618
spec 107 127 1841
mp 6577 6619 6620
spec 117 17 1841
mp 6573 6621 6622
mp 6553 6569 6623
mp 6547 6548 6624
intro 6625
subst 6149 1 5 6543 6626
mp 6125 1841 6627
intro 6628
mp 6150 1841 1841
intro 6630
intro 6631
mp 6153 6535 6632
intro 6633
dne 6634
mp 6140 6635 1841
subst 5080 5 208 6636 5082
= 7 6118
imp 6638 89
all 6639
imp 6640 89
= 143 6
imp 6642 89
all 6643
imp 6644 89
= 2874 17
imp 6646 89
all 6647
imp 6648 89
= 2874 5
imp 6650 89
all 6651
imp 6652 89
imp 123 6653
imp 6649 6654
all 6655
spec 140 127 1841
spec 6656 1 6657
spec 5469 208 6658
mp 908 6659 1841
spec 117 1 1841
mp 117 6660 6661
mp 6645 1841 6662
= 7 6
imp 6664 89
all 6665
imp 6666 89
= 184 183
imp 6668 89
all 6669
imp 6670 89
imp 201 201
imp 6671 6672
= 401 17
imp 6674 89
all 6675
imp 6676 89
= 401 5
imp 6678 89
all 6679
imp 6680 89
imp 123 6681
imp 6677 6682
all 6683
spec 140 208 1841
spec 6684 208 6685
spec 6673 5872 6686
= 208 208
= 6 1
imp 6689 201
spec 125 208 1841
spec 6690 208 6691
refl 208
law 6693
mp 6688 6692 6694
mp 6667 6687 6695
s 6126
+ 6697 1
= 6698 6118
imp 6699 89
all 6700
imp 6701 89
= 7 6697
imp 6703 89
all 6704
imp 6705 89
s 6554
= 184 6707
imp 6708 89
all 6709
imp 6710 89
+ 6707 1
= 6712 5
imp 6713 89
all 6714
imp 6715 89
imp 6716 201
imp 6711 6717
s 1471
spec 6684 6719 6685
spec 6718 5872 6720
spec 190 1 1841
spec 189 1471 6722
mp 6130 6723 1841
mp 6706 6721 6724
= 6719 5872
= 6697 1
imp 6727 6716
spec 125 6719 1841
spec 6728 5872 6729
+ 17 127
+ 51 6731
= 1 6118
= 6118 1
+ 127 6483
+ 142 6485
= 6736 1
+ 51 1471
+ 51 6126
= 6739 430
+ 1 142
= 143 6741
spec 15 127 1841
spec 6742 17 6743
refl 6738
law 6745
subst 6740 1471 6731 6744 6746
+ 142 430
+ 51 143
= 6748 6749
+ 240 8
+ 5 2869
= 6751 6752
all 6753
spec 34 127 1841
spec 6754 51 6755
spec 6750 17 6756
subst 6737 6738 6732 6747 6757
= 6118 143
refl 5872
law 6760
subst 6759 183 6483 6528 6761
subst 6734 6735 6732 6758 6762
subst 6733 5872 6732 6763 6761
+ 6731 51
+ 127 142
+ 6766 51
= 6767 1
+ 17 6485
spec 6425 127 6431
+ 17 6512
+ 127 6433
= 6772 128
spec 6742 51 6743
refl 6771
law 6775
subst 6773 6512 6485 6774 6776
+ 6766 1
+ 127 143
= 6778 6779
spec 6451 127 6452
spec 6780 51 6781
subst 6768 6771 6769 6777 6782
subst 6768 6769 6732 6770 6783
s 6731
= 1 6767
+ 6731 0
s 6787
+ 6766 0
s 6789
= 6790 208
add0 6731
law 6792
refl 6788
law 6794
subst 6791 6787 6731 6793 6795
addS 6731 0
law 6797
subst 6768 6788 6785 6796 6798
refl 6765
law 6800
subst 6786 6765 6785 6799 6801
= 6697 208
refl 6719
law 6804
subst 6803 1471 6731 6744 6805
subst 6727 6785 6765 6802 6806
subst 6727 6765 6732 6784 6807
subst 6727 6732 5872 6764 6808
mp 6726 6730 6809
mp 6702 6725 6810
mp 6641 6696 6811
mp 6641 6663 6812
intro 6813
subst 6149 208 5 6637 6814
mp 6125 1841 6815
intro 6816
mp 6141 6629 6817
intro 6818
dne 6819
intro 6820
mp 6130 1841 1841
intro 6822
intro 6823
mp 6132 1841 6824
intro 6825
dne 6826
mp 6130 6821 6827
intro 6828
intro 6548
intro 6830
mp 6132 1841 6831
intro 6832
dne 6833
mp 908 6829 6834
intro 6835
= 401 6200
imp 6837 89
all 6838
imp 6839 89
+ 6205 127
= 17 6841
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
imp 6840 6846
imp 6847 89
imp 6848 89
imp 6197 6849
imp 6850 89
imp 6851 89
imp 1058 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
= 8 6554
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
imp 5467 6865
imp 6866 89
imp 6860 6867
spec 6868 1 1841
mp 6092 6869 1841
mp 6133 6836 6870
mp 6125 1841 6871
intro 6872
gen 6873
mp 6094 6113 6874
intro 6875
dne 6876
intro 6877
gen 6878
intro 6879
gen 6880
mp 5883 6055 6881
intro 6882
gen 6883
gen 6884
gen 6885
mp 1485 5834 6886
intro 6887
+ 484 1
= 6889 1381
imp 6890 89
all 6891
imp 6892 89
+ 1386 238
= 17 6894
imp 6895 89
all 6896
imp 6897 89
imp 6898 89
imp 6893 6899
imp 6900 89
imp 6901 89
imp 1378 6902
imp 6903 89
imp 6904 89
imp 1058 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 2704 1438
all 6914
all 6915
= 239 2710
imp 6917 89
all 6918
imp 6919 89
+ 2715 142
= 17 6921
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 6920 6926
imp 6927 89
imp 6928 89
imp 6916 6929
imp 6930 89
imp 6931 89
imp 1058 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 6916 2724
imp 6941 89
imp 6942 89
imp 1058 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 6951 119
imp 6940 6952
= 184 2670
imp 6954 89
all 6955
imp 6956 89
imp 6957 3814
all 6958
all 6959
s 1371
* 6961 5
s 6962
= 239 6963
imp 6964 89
all 6965
imp 6966 89
* 1 6963
+ 6968 142
= 17 6969
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
imp 6967 6974
imp 6975 89
imp 6976 89
imp 6960 6977
imp 6978 89
imp 6979 89
imp 1058 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
= 401 6963
imp 6989 89
all 6990
imp 6991 89
+ 6968 127
= 17 6993
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
imp 6992 6998
imp 6999 89
imp 7000 89
imp 6960 7001
imp 7002 89
imp 7003 89
imp 1058 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 7012 119
imp 6988 7013
all 7014
spec 6012 183 6013
spec 7015 1 7016
spec 6953 6 7017
mp 1406 7018 1841
imp 1287 3202
all 7020
= 1336 2710
imp 7022 89
all 7023
imp 7024 89
+ 2715 261
= 17 7026
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
imp 7025 7031
imp 7032 89
imp 7033 89
imp 6916 7034
imp 7035 89
imp 7036 89
imp 1058 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
imp 7021 7045
imp 5956 7046
imp 594 3814
all 7048
all 7049
imp 7050 612
imp 7051 89
imp 7052 89
imp 1058 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 463 3814
all 7062
all 7063
imp 7064 1349
imp 7065 89
imp 7066 89
imp 1058 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 1065 7075
imp 7061 7076
all 7077
spec 1364 127 1841
spec 7078 17 7079
spec 7047 5 7080
mp 1212 7081 1841
mp 1172 7082 1841
mp 6913 7019 7083
intro 7084
mp 1408 1841 7085
= 239 1381
imp 7087 89
all 7088
imp 7089 89
+ 1386 142
= 17 7091
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
imp 7090 7096
imp 7097 89
imp 7098 89
imp 1378 7099
imp 7100 89
imp 7101 89
imp 1058 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
spec 6953 5 7017
mp 1406 7111 1841
imp 7021 89
imp 7113 6951
imp 5956 7114
imp 7064 500
imp 7116 89
imp 7117 89
imp 1058 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
imp 1081 7126
imp 7061 7127
all 7128
spec 1333 127 1841
spec 7129 17 7130
spec 7115 5 7131
mp 1212 7132 1841
mp 1174 7133 1841
mp 7110 7112 7134
intro 7135
mp 1410 7086 7136
intro 7137
intro 7138
intro 7139
gen 7140
gen 7141
gen 7142
gen 7143
mp 1419 6888 7144
intro 7145
imp 1142 89
all 7147
imp 7148 89
imp 1368 7149
all 7150
imp 1112 89
all 7152
imp 7153 89
ind 1368
spec 7152 0 1841
spec 1311 1 1841
mp 1311 7156 7157
intro 7158
mp 7154 7155 7159
imp 1406 89
all 7161
imp 7162 89
spec 7161 1 1841
imp 1174 1406
imp 1169 7165
imp 594 1438
all 7167
all 7168
imp 7169 612
imp 7170 89
imp 7171 89
imp 1058 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 463 1438
all 7181
all 7182
imp 7183 500
imp 7184 89
imp 7185 89
imp 1058 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 1291 7194
imp 7180 7195
all 7196
spec 1333 17 1841
spec 7197 5 7198
spec 7166 1 7199
mp 1326 7200 1841
mp 1329 7201 1841
mp 1142 7164 7202
intro 7203
mp 7163 1841 7204
intro 7205
spec 7161 208 1841
= 1336 1381
imp 7208 89
all 7209
imp 7210 89
+ 1386 261
= 17 7212
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
imp 7211 7217
imp 7218 89
imp 7219 89
imp 1378 7220
imp 7221 89
imp 7222 89
imp 1058 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 1172 7231
imp 1169 7232
imp 7183 1349
imp 7234 89
imp 7235 89
imp 1058 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
imp 1289 7244
imp 7180 7245
all 7246
spec 1364 17 1841
spec 7247 5 7248
spec 7233 1 7249
mp 1326 7250 1841
mp 1328 7251 1841
mp 1360 7207 7252
intro 7253
mp 7163 1841 7254
intro 7255
mp 1329 7206 7256
intro 7257
dne 7258
mp 7163 1841 7259
intro 7260
gen 7261
mp 1367 1841 7262
intro 7263
dne 7264
intro 7265
gen 7266
mp 7151 7160 7267
gen 7268
mp 1370 7146 7269
intro 7270
+ 1379 1
= 7272 2710
imp 7273 89
all 7274
imp 7275 89
+ 2715 241
= 17 7277
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
imp 7276 7282
imp 7283 89
imp 7284 89
imp 6916 7285
imp 7286 89
imp 7287 89
imp 1058 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
= 7 745
imp 7297 89
all 7298
imp 7299 89
* 1 745
+ 7301 5
= 377 7302
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
imp 7300 7307
imp 7308 89
imp 7309 307
imp 2704 7310
all 7311
all 7312
imp 7313 89
imp 7284 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 7319 89
all 7320
imp 875 307
imp 6957 7322
all 7323
all 7324
imp 7325 89
imp 7000 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
= 976 945
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 943 7339
imp 7340 89
imp 7341 307
imp 594 7342
all 7343
all 7344
imp 7345 89
imp 611 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
all 7354
all 7355
spec 968 5 1841
spec 7356 1 7357
spec 966 261 7358
spec 7334 183 7359
+ 2708 1
= 7361 6963
imp 7362 89
all 7363
imp 7364 89
+ 6968 459
= 17 7366
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 7365 7371
imp 7372 89
imp 7373 89
imp 6960 7374
imp 7375 89
imp 7376 89
imp 1058 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
= 184 2145
imp 7386 89
all 7387
imp 7388 89
imp 7389 3032
all 7390
all 7391
+ 6961 1
s 2143
* 7394 5
s 7395
= 7393 7396
imp 7397 89
all 7398
imp 7399 89
* 1 7396
+ 7401 1371
= 17 7402
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
imp 7400 7407
imp 7408 89
imp 7409 89
imp 7392 7410
imp 7411 89
imp 7412 89
imp 1058 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 1062 426
imp 1119 7422
all 7423
imp 7424 7284
imp 7424 89
= 1718 2710
imp 7427 89
all 7428
imp 7429 89
+ 2715 240
= 17 7431
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
imp 7430 7436
imp 7437 89
imp 7426 7438
imp 7439 89
imp 7425 7440
imp 7441 89
= 127 1051
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
imp 1050 7447
imp 7448 89
= 240 300
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
imp 298 7454
imp 7455 89
= 240 1072
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
imp 1071 7461
imp 7462 89
imp 2939 7463
= 240 1086
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
imp 1085 7469
imp 7470 89
imp 3809 7471
imp 7472 89
imp 7464 7473
imp 7474 89
imp 7456 7475
imp 6957 7476
all 7477
all 7478
= 127 7366
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
imp 7365 7484
imp 7485 89
imp 7486 89
imp 7479 7487
imp 7488 89
imp 7489 89
imp 7449 7490
imp 7491 89
imp 7492 89
all 7493
imp 7494 89
spec 7419 5 1841
spec 7493 1 1841
* 51 127
s 7498
= 430 7499
imp 7500 89
all 7501
imp 7502 89
* 1 7499
+ 7504 0
= 142 7505
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
imp 7503 7510
imp 7511 89
= 430 459
imp 7513 89
all 7514
imp 7515 89
= 430 1371
imp 7517 89
all 7518
imp 7519 89
* 51 142
s 7521
= 7 7522
imp 7523 89
all 7524
imp 7525 89
* 1 7522
+ 7527 5
= 240 7528
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
imp 7526 7533
imp 7534 89
* 51 17
s 7536
= 7 7537
imp 7538 89
all 7539
imp 7540 89
* 1 7537
+ 7542 5
= 127 7543
imp 7544 89
all 7545
imp 7546 89
imp 7547 89
imp 7541 7548
imp 7549 89
imp 7535 7550
imp 7520 7551
spec 7312 0 1841
spec 7552 0 7553
spec 434 240 1841
mp 7516 7554 7555
mp 7512 7556 1841
mp 1058 1841 7557
= 5 464
imp 7559 89
* 381 240
s 7561
= 1067 7562
imp 7563 89
all 7564
imp 7565 89
* 1 7562
+ 7567 6
= 377 7568
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
imp 7566 7573
imp 7574 89
+ 381 1
= 7576 2143
imp 7577 89
all 7578
imp 7579 89
= 1336 2670
imp 7581 89
all 7582
imp 7583 89
* 1335 377
s 7585
= 7 7586
imp 7587 89
all 7588
imp 7589 89
* 1 7586
+ 7591 5
= 464 7592
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
imp 7590 7597
imp 7598 89
* 1335 142
s 7600
= 7 7601
imp 7602 89
all 7603
imp 7604 89
* 1 7601
+ 7606 5
= 240 7607
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
imp 7605 7612
imp 7613 89
imp 7599 7614
imp 7584 7615
imp 952 7309
imp 7389 7617
all 7618
spec 7619 6 1841
spec 7616 208 7620
= 1336 6
imp 7622 89
all 7623
imp 7624 89
imp 6681 7625
spec 190 6 1841
spec 7626 464 7627
mp 1489 7628 1841
mp 7580 7621 7629
imp 1431 7575
= 7 7562
imp 7632 89
all 7633
imp 7634 89
+ 7567 5
= 377 7636
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 7635 7641
imp 7642 89
imp 1433 7643
imp 7644 89
imp 7631 7645
= 401 976
imp 7647 89
all 7648
imp 7649 89
* 261 377
s 7651
= 7 7652
imp 7653 89
all 7654
imp 7655 89
* 1 7652
+ 7657 5
= 464 7658
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
imp 7656 7663
imp 7664 89
= 1067 7586
imp 7666 89
all 7667
imp 7668 89
+ 7591 6
= 464 7670
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
imp 7669 7675
imp 7676 89
imp 3134 7677
imp 3134 89
imp 7679 7599
imp 7680 89
imp 7678 7681
imp 7682 89
imp 7665 7683
imp 7650 7684
* 381 464
s 7686
= 1067 7687
imp 7688 89
all 7689
imp 7690 89
* 1 7687
+ 7692 6
= 516 7693
imp 7694 89
all 7695
imp 7696 89
imp 7697 89
imp 7691 7698
imp 7699 89
imp 3025 7700
= 7 7687
imp 7702 89
all 7703
imp 7704 89
+ 7692 5
= 516 7706
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
imp 7705 7711
imp 7712 89
imp 3027 7713
imp 7714 89
imp 7701 7715
imp 7716 89
imp 952 7717
imp 2199 7718
all 7719
spec 7720 5 1841
spec 7685 1 7721
mp 1489 7722 1841
all 7619
= 184 3105
imp 7725 89
all 7726
imp 7727 89
imp 7728 986
all 7729
all 7730
= 401 2670
imp 7732 89
all 7733
imp 7734 89
imp 348 7665
imp 7735 7736
imp 7731 7737
= 184 3157
imp 7739 89
all 7740
imp 7741 89
* 183 976
s 7743
= 7 7744
imp 7745 89
all 7746
imp 7747 89
* 1 7744
+ 7749 5
= 1425 7750
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
imp 7748 7755
imp 7756 89
imp 7757 952
imp 7742 7758
all 7759
all 7760
imp 7309 952
imp 7389 7762
imp 7761 7763
all 7764
* 183 1425
s 7766
= 7 7767
imp 7768 89
all 7769
imp 7770 89
* 1 7767
+ 7772 5
= 2045 7773
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
imp 7771 7778
imp 7779 89
imp 7780 985
imp 860 7781
all 7782
all 7783
imp 875 985
imp 993 7785
imp 7784 7786
all 7787
all 7788
* 183 2045
s 7790
= 7 7791
imp 7792 89
all 7793
imp 7794 89
* 1 7791
+ 7796 5
= 2121 7797
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
imp 7795 7802
imp 7803 89
= 1425 868
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
imp 866 7809
imp 7810 89
imp 7804 7811
imp 860 7812
all 7813
all 7814
= 516 916
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
imp 914 7820
imp 7821 89
imp 7822 7757
imp 993 7823
imp 7815 7824
all 7825
all 7826
all 7827
* 183 2121
s 7829
= 7 7830
imp 7831 89
all 7832
imp 7833 89
* 1 7830
+ 7835 5
= 2126 7836
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
imp 7834 7841
imp 7842 89
imp 7843 875
imp 860 7844
all 7845
all 7846
imp 1000 7780
imp 993 7848
imp 7847 7849
all 7850
all 7851
all 7852
all 7853
= 3087 978
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 975 7859
imp 7860 89
imp 7861 875
imp 860 7862
all 7863
all 7864
= 2121 868
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 866 7870
imp 7871 89
imp 1000 7872
imp 993 7873
imp 7865 7874
all 7875
all 7876
all 7877
all 7878
all 7879
spec 1009 240 1841
spec 7880 142 7881
spec 7854 127 7882
spec 7828 17 7883
spec 7789 1371 7884
spec 7765 5 7885
spec 7738 1 7886
mp 7724 7887 1841
mp 2704 7888 1841
mp 307 7889 1841
mp 7309 7723 7890
mp 7631 1841 1841
intro 7892
intro 7893
mp 7646 7891 7894
intro 7895
dne 7896
mp 1431 7897 1841
mp 7575 7630 7898
intro 7899
mp 1432 1841 7900
spec 7616 1 7620
mp 7580 7902 7629
mp 7644 1841 1841
intro 7904
intro 7905
mp 7646 7891 7906
intro 7907
dne 7908
mp 1433 7909 1841
mp 7643 7903 7910
intro 7911
mp 1434 7901 7912
intro 7913
intro 7914
= 25 516
imp 7916 89
all 7917
imp 7918 89
imp 4177 89
imp 7920 6681
imp 136 7921
spec 225 5 1841
spec 7922 464 7923
= 401 6
imp 7925 89
all 7926
imp 7927 89
imp 7928 136
spec 677 5 1841
spec 7929 464 7930
mp 2704 7931 1841
mp 7919 7924 7932
mp 7560 7933 1841
mp 1489 7915 7934
mp 1437 1841 7935
intro 7936
* 1066 142
s 7938
= 7576 7939
imp 7940 89
all 7941
imp 7942 89
* 1 7939
+ 7944 183
= 240 7945
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 7943 7950
imp 7951 89
imp 3733 7952
imp 3733 89
= 184 7939
imp 7955 89
all 7956
imp 7957 89
+ 7944 17
= 240 7959
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
imp 7958 7964
imp 7965 89
imp 7954 7966
imp 7967 89
imp 7953 7968
imp 7969 89
subst 5080 5 464 1841 5082
imp 1429 426
imp 2937 7972
all 7973
s 2670
* 7975 142
s 7976
= 1067 7977
imp 7978 89
all 7979
imp 7980 89
* 1 7977
+ 7982 6
= 240 7983
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
imp 7981 7988
imp 7989 89
imp 7974 7990
imp 7974 89
= 7 7977
imp 7993 89
all 7994
imp 7995 89
+ 7982 5
= 240 7997
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
imp 7996 8002
imp 8003 89
imp 7992 8004
imp 8005 89
imp 7991 8006
imp 8007 89
* 2143 127
s 8009
= 7 8010
imp 8011 89
all 8012
imp 8013 89
* 1 8010
+ 8015 5
= 142 8016
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 8014 8021
imp 8022 89
= 3036 8010
imp 8024 89
all 8025
imp 8026 89
+ 8015 464
= 142 8028
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 8027 8033
imp 8034 89
* 2670 142
s 8036
= 2144 8037
imp 8038 89
all 8039
imp 8040 89
* 1 8037
+ 8042 516
= 240 8043
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
imp 8041 8048
imp 8049 89
= 7 8037
imp 8051 89
all 8052
imp 8053 89
+ 8042 5
= 240 8055
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
imp 8054 8060
imp 8061 89
= 464 1
imp 8062 8063
imp 8050 8064
* 2145 240
s 8066
= 184 8067
imp 8068 89
all 8069
imp 8070 89
* 1 8067
+ 8072 17
= 377 8073
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
imp 8071 8078
imp 8079 89
= 7 8067
imp 8081 89
all 8082
imp 8083 89
+ 8072 5
= 377 8085
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
imp 8084 8090
imp 8091 89
imp 8092 119
imp 8080 8093
all 8094
= 184 7652
imp 8096 89
all 8097
imp 8098 89
+ 7657 17
= 464 8100
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
imp 8099 8105
imp 8106 89
imp 7665 119
imp 8107 8108
all 8109
all 8110
= 516 329
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
imp 327 8116
imp 8117 89
= 516 341
imp 8119 89
all 8120
imp 8121 89
imp 8122 89
imp 340 8123
imp 8124 89
imp 8125 119
imp 8118 8126
all 8127
all 8128
all 8129
spec 354 127 1841
spec 8130 17 8131
spec 8111 464 8132
spec 8095 377 8133
spec 8065 1 8134
* 2143 240
s 8136
= 3036 8137
imp 8138 89
all 8139
imp 8140 89
* 1 8137
+ 8142 464
= 377 8143
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
imp 8141 8148
imp 8149 89
= 2144 2143
imp 8151 89
all 8152
imp 8153 89
= 3104 2670
imp 8155 89
all 8156
imp 8157 89
* 2670 377
s 8159
= 7 8160
imp 8161 89
all 8162
imp 8163 89
* 1 8160
+ 8165 5
= 464 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 8164 8171
imp 8172 89
imp 8173 8062
imp 8158 8174
spec 7619 464 1841
spec 8175 377 8176
spec 107 1371 1841
mp 8154 8177 8178
mp 8150 8179 1841
mp 8035 8135 8180
= 184 789
imp 8182 89
all 8183
imp 8184 89
* 1 789
+ 8186 17
= 240 8187
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
imp 8185 8192
imp 8193 89
subst 8194 5 464 1841 1841
mp 8023 8181 8195
subst 8008 377 1 8196 1841
subst 7970 464 5 7971 8197
mp 1437 1841 8198
intro 8199
mp 7560 7937 8200
intro 8201
dne 8202
intro 8203
intro 8204
gen 8205
gen 8206
mp 6916 1841 8207
mp 7284 8208 1841
intro 8209
mp 7287 7558 8210
intro 8211
mp 7290 7497 8212
intro 8213
mp 7495 7496 8214
intro 8215
intro 8216
mp 7425 1841 4816
mp 7424 1841 1841
intro 8219
dne 8220
intro 8221
mp 7439 8218 8222
intro 8223
mp 7442 8217 8224
intro 8225
mp 7313 1841 1841
intro 8227
intro 8228
mp 7315 1841 8229
intro 8230
dne 8231
mp 7313 8226 8232
intro 8233
mp 7284 1841 1841
intro 8235
intro 8236
mp 7315 1841 8237
intro 8238
dne 8239
mp 7284 8234 8240
intro 8241
mp 7316 8242 1841
mp 7421 1841 8243
intro 8244
gen 8245
mp 7318 1841 8246
intro 8247
dne 8248
mp 7385 1841 8249
intro 8250
gen 8251
mp 7321 7360 8252
intro 8253
dne 8254
intro 8255
mp 611 1841 1841
intro 8257
intro 8258
mp 1316 1841 8259
intro 8260
dne 8261
mp 611 8256 8262
intro 8263
mp 1315 1841 1841
intro 8265
intro 8266
mp 1316 1841 8267
intro 8268
dne 8269
mp 1315 8264 8270
intro 8271
mp 1317 1841 1841
intro 8273
intro 8274
mp 1319 1841 8275
intro 8276
dne 8277
mp 1317 8272 8278
intro 8279
mp 1058 1841 1841
intro 8281
intro 8282
mp 1319 1841 8283
intro 8284
dne 8285
mp 1058 8280 8286
intro 8287
mp 1320 8288 1841
mp 7296 1841 8289
intro 8290
gen 8291
mp 1322 1841 8292
intro 8293
dne 8294
mp 6913 1841 8295
intro 8296
gen 8297
mp 1325 1841 8298
intro 8299
dne 8300
intro 8301
intro 8302
gen 8303
gen 8304
gen 8305
mp 1365 7271 8306
intro 8307
imp 7438 89
imp 6916 8309
imp 8310 89
imp 8311 89
imp 1058 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 7438 7314
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
all 8326
spec 7334 17 7359
= 3842 6963
imp 8329 89
all 8330
imp 8331 89
+ 6968 377
= 17 8333
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
imp 8332 8338
imp 8339 89
imp 8340 89
imp 6960 8341
imp 8342 89
imp 8343 89
imp 1058 8344
imp 8345 89
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
= 3036 7396
imp 8353 89
all 8354
imp 8355 89
+ 7401 464
= 17 8357
imp 8358 89
all 8359
imp 8360 89
imp 8361 89
imp 8356 8362
imp 8363 89
imp 8364 89
imp 7392 8365
imp 8366 89
imp 8367 89
imp 1058 8368
imp 8369 89
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
= 127 8333
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
imp 8332 8381
imp 8382 89
imp 8383 89
imp 7479 8384
imp 8385 89
imp 8386 89
imp 7449 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
spec 8374 5 1841
spec 8390 1 1841
mp 7438 8208 1841
intro 8395
mp 8311 7558 8396
intro 8397
mp 8314 8394 8398
intro 8399
mp 8392 8393 8400
intro 8401
intro 8402
mp 7425 1841 8222
mp 7439 8404 4816
intro 8405
mp 7442 8403 8406
intro 8407
mp 8321 1841 8229
intro 8409
dne 8410
mp 7313 8408 8411
intro 8412
mp 7438 1841 1841
intro 8414
intro 8415
mp 8321 1841 8416
intro 8417
dne 8418
mp 7438 8413 8419
intro 8420
mp 8322 8421 1841
mp 8376 1841 8422
intro 8423
gen 8424
mp 8324 1841 8425
intro 8426
dne 8427
mp 8352 1841 8428
intro 8429
gen 8430
mp 8327 8328 8431
intro 8432
dne 8433
intro 8434
mp 611 8435 8262
intro 8436
mp 1315 8437 8270
intro 8438
mp 1317 8439 8278
intro 8440
mp 1058 8441 8286
intro 8442
mp 1320 8443 1841
mp 8320 1841 8444
intro 8445
gen 8446
mp 1322 1841 8447
intro 8448
dne 8449
mp 7110 1841 8450
intro 8451
gen 8452
mp 1325 1841 8453
intro 8454
dne 8455
intro 8456
intro 8457
gen 8458
gen 8459
gen 8460
mp 1334 8308 8461
intro 8462
= 0 1051
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
imp 1050 8468
imp 8469 89
= 0 300
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
imp 298 8475
imp 8476 89
= 0 1072
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 1071 8482
imp 8483 89
imp 5003 8484
= 0 1086
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
imp 1085 8490
imp 8491 89
imp 5057 8492
imp 8493 89
imp 8485 8494
imp 8495 89
imp 8477 8496
imp 376 8497
all 8498
all 8499
imp 8470 89
imp 8500 8501
imp 8502 89
imp 8503 89
imp 8470 8504
imp 8505 89
imp 8506 89
all 8507
imp 8508 89
spec 1309 0 1841
* 51 0
s 8511
= 430 8512
imp 8513 89
all 8514
imp 8515 89
* 1 8512
+ 8517 0
= 0 8518
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
imp 8516 8523
imp 8524 89
* 183 0
s 8526
= 7 8527
imp 8528 89
all 8529
imp 8530 89
* 1 8527
+ 8532 5
= 0 8533
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
imp 8531 8538
imp 8539 89
* 381 0
s 8541
= 1067 8542
imp 8543 89
all 8544
imp 8545 89
* 1 8542
+ 8547 6
= 0 8548
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
imp 8546 8553
imp 8554 89
imp 1328 8555
= 7 8542
imp 8557 89
all 8558
imp 8559 89
+ 8547 5
= 0 8561
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
imp 8560 8566
imp 8567 89
imp 1329 8568
imp 8569 89
imp 8556 8570
imp 8571 89
imp 8540 8572
imp 376 8573
all 8574
all 8575
imp 8525 89
imp 8576 8577
imp 8578 89
imp 8579 89
imp 8525 8580
imp 8581 89
spec 8507 0 1841
+ 51 0
= 8584 8512
spec 8514 0 1841
= 8584 1
= 1 8512
= 8512 208
mul0 51
law 8590
refl 8512
law 8592
subst 8589 8511 0 8591 8593
subst 8588 8512 51 8594 8593
add0 51
law 8596
subst 8587 51 8512 8595 8597
mp 8585 8586 8598
intro 8599
mp 8516 1841 8600
* 0 8512
+ 8602 0
= 0 8603
spec 8520 0 1841
= 1 8603
= 8603 1
+ 0 0
add0 0
law 8609
+ 1 0
= 8603 8611
= 8602 1
* 0 51
spec 49 51 1841
= 8602 48
refl 8602
law 8617
subst 8616 8512 51 8594 8618
subst 8613 8614 0 8615 8619
refl 8603
law 8621
subst 8612 8602 0 8620 8622
subst 8607 8608 0 8610 8623
subst 8606 8603 0 8624 8622
mp 8604 8605 8625
intro 8626
mp 8522 8601 8627
intro 8628
mp 8525 1841 8629
= 184 17
imp 8631 89
all 8632
imp 8633 89
spec 196 5 1841
= 2 17
imp 8636 89
all 8637
imp 8638 89
= 401 0
imp 8640 89
all 8641
imp 8642 89
imp 112 6681
imp 8643 8644
= 239 17
imp 8646 89
all 8647
imp 8648 89
= 239 5
imp 8650 89
all 8651
imp 8652 89
imp 123 8653
imp 8649 8654
all 8655
spec 140 6 1841
spec 8656 0 8657
spec 8645 5 8658
mp 376 8659 1841
spec 112 5 1841
mp 8639 8660 8661
mp 8634 8635 8662
intro 8663
dne 8664
intro 8665
intro 8666
gen 8667
gen 8668
mp 8576 1841 8669
mp 8525 8670 8629
intro 8671
mp 8579 8630 8672
intro 8673
mp 8582 8583 8674
intro 8675
mp 8509 8510 8676
intro 8677
gen 8678
mp 1312 8463 8679
intro 8680
spec 56 1 1841
* 127 142
s 8683
+ 8684 1
= 8685 1257
imp 8686 89
all 8687
imp 8688 89
+ 1262 8683
= 17 8690
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
imp 8689 8695
imp 8696 89
imp 8697 89
imp 3646 8698
imp 8699 89
imp 8700 89
imp 372 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
imp 425 8709
spec 1040 1 1841
spec 1039 0 8711
spec 8710 51 8712
spec 661 1 1841
mp 661 8713 8714
subst 3657 55 1 8682 8715
gen 8716
mp 1283 8681 8717
intro 8718
imp 1844 1731
imp 8720 89
imp 8721 89
imp 1058 8722
imp 8723 89
imp 8724 89
all 8725
imp 8726 89
imp 8727 89
all 8728
imp 8729 89
imp 4213 4177
imp 8730 8731
imp 4223 2245
imp 8733 89
imp 8734 89
imp 1058 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
imp 4223 4465
imp 8744 89
imp 8745 89
imp 1058 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
imp 8751 89
all 8752
imp 8753 89
imp 8754 119
imp 8743 8755
all 8756
imp 4919 1201
imp 8758 89
imp 8759 89
imp 1058 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
all 8766
imp 8767 89
imp 4930 119
imp 8768 8769
all 8770
all 8771
spec 1217 17 1841
spec 8772 17 8773
spec 8757 5 8774
spec 8732 1 8775
mp 1232 8776 1841
mp 1243 8777 1841
intro 8778
intro 8779
gen 8780
gen 8781
gen 8782
mp 1248 8719 8783
intro 8784
imp 1406 119
imp 7110 8786
all 8787
all 8788
imp 1216 8789
all 8790
= 239 359
imp 8792 89
all 8793
imp 8794 89
+ 364 142
= 17 8796
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
imp 8795 8801
imp 8802 89
imp 8803 89
imp 5040 8804
imp 8805 89
imp 8806 89
imp 1058 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
imp 5051 119
imp 8815 8816
all 8817
all 8818
ind 1216
imp 376 1155
all 8821
all 8822
imp 8823 414
imp 8824 89
imp 8825 89
imp 1058 8826
imp 8827 89
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
all 8832
imp 8833 89
imp 8834 206
spec 1114 17 1841
spec 8835 1 8836
mp 5051 8837 1841
subst 1409 1 0 8838 4314
spec 8835 5 8836
mp 8815 8840 1841
subst 4177 0 1 8839 8841
intro 8842
intro 8843
gen 8844
gen 8845
mp 8819 8820 8846
= 17 208
imp 7021 8848
imp 7113 4177
imp 8850 89
imp 8849 8851
imp 8852 89
imp 8853 89
imp 5956 8854
imp 8855 89
imp 8856 89
all 8857
imp 1287 426
imp 1062 8859
all 8860
imp 8861 209
imp 8861 89
imp 8863 119
imp 8864 89
imp 8862 8865
imp 8866 89
imp 8867 89
imp 5980 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
imp 6951 8873
imp 1119 1170
all 8875
imp 8876 209
imp 8876 89
imp 8878 119
imp 8879 89
imp 8877 8880
imp 8881 89
imp 8882 89
imp 6008 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 7126 8888
all 8889
spec 1187 127 1841
spec 8890 17 8891
spec 8874 5 8892
mp 7110 8893 1841
imp 8861 8848
imp 8863 4177
imp 8896 89
imp 8895 8897
imp 8898 89
imp 8899 89
imp 5980 8900
imp 8901 89
imp 8902 89
all 8903
imp 7424 209
imp 7426 119
imp 8906 89
imp 8905 8907
imp 8908 89
imp 8909 89
imp 5699 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
imp 7012 8915
imp 463 3032
all 8917
all 8918
imp 8919 500
imp 8920 89
imp 8921 89
imp 1058 8922
imp 8923 89
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
all 8928
imp 8929 89
imp 515 2139
all 8931
all 8932
imp 8933 551
imp 8934 89
imp 8935 89
imp 1058 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
imp 4292 209
imp 4292 89
imp 8946 119
imp 8947 89
imp 8945 8948
imp 8949 89
imp 8950 89
imp 8944 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 8930 8956
all 8957
spec 1187 142 1841
spec 8958 127 8959
spec 8916 5 8960
mp 6940 8961 1841
= 1 127
mp 8896 1841 1841
intro 8964
intro 8965
mp 8898 1841 8966
intro 8967
dne 8968
mp 8863 8969 1841
refl 17
law 8971
subst 8963 17 1 8970 8972
imp 5675 2218
imp 8974 89
imp 8975 89
imp 1058 8976
imp 8977 89
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
imp 5699 4177
imp 8984 8985
imp 2896 2139
all 8987
all 8988
imp 8989 4268
imp 8990 89
imp 8991 89
imp 1058 8992
imp 8993 89
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
all 8998
imp 8999 89
imp 8989 2915
imp 9001 89
imp 9002 89
imp 1058 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
imp 9011 119
imp 9000 9012
all 9013
spec 9014 5 1841
spec 8986 1 9015
mp 5969 9016 1841
mp 5980 9017 1841
subst 4177 1 17 8973 9018
= 127 6
imp 8861 9020
= 127 5
imp 8863 9022
imp 9023 89
imp 9021 9024
mp 9023 1841 1841
intro 9026
intro 9027
mp 9025 1841 9028
intro 9029
dne 9030
mp 8863 9031 1841
subst 3878 5 17 9019 9032
mp 2370 1841 9033
intro 9034
= 183 1
mp 8895 1841 1841
intro 9037
intro 9038
mp 8898 1841 9039
intro 9040
dne 9041
mp 8861 9042 1841
subst 8963 17 208 9043 8972
= 183 208
refl 6
law 9046
subst 9045 5 1 9018 9047
subst 9036 208 17 9044 9048
mp 9021 1841 1841
intro 9050
intro 9051
mp 9025 1841 9052
intro 9053
dne 9054
mp 8861 9055 1841
subst 3878 6 17 9049 9056
mp 2370 1841 9057
intro 9058
mp 8863 9035 9059
intro 9060
dne 9061
intro 9062
mp 8899 1841 1841
intro 9064
intro 9065
mp 8901 1841 9066
intro 9067
dne 9068
mp 8899 9063 9069
intro 9070
mp 5980 1841 1841
intro 9072
intro 9073
mp 8901 1841 9074
intro 9075
dne 9076
mp 5980 9071 9077
intro 9078
mp 8902 9079 1841
mp 2370 1841 9080
intro 9081
gen 9082
mp 8904 8962 9083
intro 9084
dne 9085
intro 9086
mp 8853 1841 1841
intro 9088
intro 9089
mp 8855 1841 9090
intro 9091
dne 9092
mp 8853 9087 9093
intro 9094
mp 5956 1841 1841
intro 9096
intro 9097
mp 8855 1841 9098
intro 9099
dne 9100
mp 5956 9095 9101
intro 9102
mp 8856 9103 1841
mp 37 1841 9104
intro 9105
gen 9106
mp 8858 8894 9107
intro 9108
dne 9109
intro 9110
intro 9111
gen 9112
gen 9113
intro 9114
gen 9115
mp 8791 8847 9116
gen 9117
mp 1218 8785 9118
intro 9119
imp 8858 89
= 127 208
imp 8861 9122
= 127 1
imp 8863 9124
imp 9125 89
imp 9123 9126
imp 9127 89
imp 9128 89
imp 5980 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
* 241 17
s 9135
= 7 9136
imp 9137 89
all 9138
imp 9139 89
* 1 9136
+ 9141 5
= 127 9142
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
imp 9140 9147
imp 9148 89
imp 9149 89
all 9150
imp 7456 89
all 9152
imp 9153 89
all 9154
spec 457 5 1841
spec 9155 1 9156
spec 455 127 9157
= 142 208
imp 7424 9159
imp 7426 3878
imp 9161 89
imp 9160 9162
imp 9163 89
imp 9164 89
imp 5699 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
spec 9168 1 1841
= 142 1051
imp 9172 89
all 9173
imp 9174 89
imp 9175 89
imp 1050 9176
imp 9177 89
= 377 300
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
imp 298 9183
imp 9184 89
= 377 1072
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
imp 1071 9190
imp 9191 89
imp 1431 9192
= 377 1086
imp 9194 89
all 9195
imp 9196 89
imp 9197 89
imp 1085 9198
imp 9199 89
imp 1433 9200
imp 9201 89
imp 9193 9202
imp 9203 89
imp 9185 9204
imp 1489 9205
all 9206
all 9207
= 184 1494
imp 9209 89
all 9210
imp 9211 89
+ 1499 17
= 142 9213
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
imp 9212 9218
imp 9219 89
imp 9220 89
imp 9208 9221
imp 9222 89
imp 9223 89
imp 9178 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
spec 5978 17 1841
= 430 7537
imp 9231 89
all 9232
imp 9233 89
+ 7542 0
= 127 9235
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
imp 9234 9240
imp 9241 89
* 381 142
s 9243
= 1067 9244
imp 9245 89
all 9246
imp 9247 89
* 1 9244
+ 9249 6
= 240 9250
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
imp 9248 9255
imp 9256 89
imp 1148 9257
= 7 9244
imp 9259 89
all 9260
imp 9261 89
+ 9249 5
= 240 9263
imp 9264 89
all 9265
imp 9266 89
imp 9267 89
imp 9262 9268
imp 9269 89
imp 1150 9270
imp 9271 89
imp 9258 9272
imp 9273 89
imp 1000 9274
imp 515 9275
all 9276
all 9277
imp 9278 9150
imp 9279 89
imp 9280 89
imp 9242 9281
imp 9282 89
spec 9227 5 1841
mp 9242 1841 1841
= 401 2143
imp 9286 89
all 9287
imp 9288 89
= 7 748
imp 9290 89
all 9291
imp 9292 89
* 1 748
+ 9294 5
= 377 9295
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
imp 9293 9300
imp 9301 89
* 1335 240
s 9303
= 1067 9304
imp 9305 89
all 9306
imp 9307 89
* 1 9304
+ 9309 6
= 377 9310
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
imp 9308 9315
imp 9316 89
imp 3439 9317
= 7 9304
imp 9319 89
all 9320
imp 9321 89
+ 9309 5
= 377 9323
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
imp 9322 9328
imp 9329 89
imp 6393 9330
imp 9331 89
imp 9318 9332
imp 9333 89
imp 9302 9334
imp 9289 9335
* 381 377
s 9337
= 1067 9338
imp 9339 89
all 9340
imp 9341 89
* 1 9338
+ 9343 6
= 464 9344
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
imp 9342 9349
imp 9350 89
imp 2939 9351
= 7 9338
imp 9353 89
all 9354
imp 9355 89
+ 9343 5
= 464 9357
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
imp 9356 9362
imp 9363 89
imp 3809 9364
imp 9365 89
imp 9352 9366
imp 9367 89
imp 875 9368
imp 6957 9369
all 9370
spec 9371 5 1841
spec 9336 1 9372
= 2879 1371
imp 9374 89
all 9375
imp 9376 89
= 401 516
imp 9378 89
all 9379
imp 9380 89
imp 3487 6681
imp 9381 9382
spec 8656 377 8657
spec 9383 459 9384
mp 515 9385 1841
spec 117 377 1841
mp 9377 9386 9387
mp 1375 9373 9388
mp 1000 9389 1841
intro 9390
intro 9391
gen 9392
gen 9393
mp 9278 1841 9394
mp 9149 9395 1841
intro 9396
mp 9280 9285 9397
intro 9398
mp 9283 9284 9399
intro 9400
mp 9229 9230 9401
intro 9402
mp 5980 1841 9403
* 1379 17
s 9405
= 1067 9406
imp 9407 89
all 9408
imp 9409 89
* 1 9406
+ 9411 6
= 127 9412
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
imp 9410 9417
imp 9418 89
= 239 9406
imp 9420 89
all 9421
imp 9422 89
+ 9411 142
= 127 9424
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
imp 9423 9429
imp 9430 89
* 2708 127
s 9432
= 1718 9433
imp 9434 89
all 9435
imp 9436 89
* 1 9433
+ 9438 240
= 142 9439
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
imp 9437 9444
imp 9445 89
= 7 9433
imp 9447 89
all 9448
imp 9449 89
+ 9438 5
= 142 9451
imp 9452 89
all 9453
imp 9454 89
imp 9455 89
imp 9450 9456
imp 9457 89
imp 9458 3878
imp 9446 9459
* 6961 142
s 9461
= 184 9462
imp 9463 89
all 9464
imp 9465 89
* 1 9462
+ 9467 17
= 240 9468
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
imp 9466 9473
imp 9474 89
= 7 9462
imp 9476 89
all 9477
imp 9478 89
+ 9467 5
= 240 9480
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
imp 9479 9485
imp 9486 89
imp 9487 119
imp 9475 9488
all 9489
= 184 748
imp 9491 89
all 9492
imp 9493 89
+ 9294 17
= 377 9495
imp 9496 89
all 9497
imp 9498 89
imp 9499 89
imp 9494 9500
imp 9501 89
imp 9302 119
imp 9502 9503
all 9504
all 9505
= 464 329
imp 9507 89
all 9508
imp 9509 89
imp 9510 89
imp 327 9511
imp 9512 89
= 464 341
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
imp 340 9518
imp 9519 89
imp 9520 119
imp 9513 9521
all 9522
all 9523
all 9524
spec 354 17 1841
spec 9525 5 9526
spec 9506 238 9527
spec 9490 127 9528
spec 9460 208 9529
mp 9431 9530 1841
imp 8861 9419
= 7 9406
imp 9533 89
all 9534
imp 9535 89
+ 9411 5
= 127 9537
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
imp 9536 9542
imp 9543 89
imp 8863 9544
imp 9545 89
imp 9532 9546
= 1718 241
imp 9548 89
all 9549
imp 9550 89
= 3842 459
imp 9552 89
all 9553
imp 9554 89
* 459 127
s 9556
= 7 9557
imp 9558 89
all 9559
imp 9560 89
* 1 9557
+ 9562 5
= 142 9563
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
imp 9561 9568
imp 9569 89
= 1067 9433
imp 9571 89
all 9572
imp 9573 89
+ 9438 6
= 142 9575
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
imp 9574 9580
imp 9581 89
imp 7424 9582
imp 7426 9458
imp 9584 89
imp 9583 9585
imp 9586 89
imp 9570 9587
imp 9555 9588
imp 1375 9275
all 9590
spec 9591 142 1841
spec 9589 1 9592
spec 107 238 1841
mp 9551 9593 9594
mp 9149 9595 1841
mp 9532 1841 1841
intro 9597
intro 9598
mp 9547 9596 9599
intro 9600
dne 9601
mp 8861 9602 1841
mp 9419 9531 9603
intro 9604
mp 9123 1841 9605
spec 9460 1 9529
mp 9431 9607 1841
mp 9545 1841 1841
intro 9609
intro 9610
mp 9547 9596 9611
intro 9612
dne 9613
mp 8863 9614 1841
mp 9544 9608 9615
intro 9616
mp 9125 9606 9617
intro 9618
mp 9128 9404 9619
intro 9620
mp 9131 9171 9621
intro 9622
mp 9170 1841 9623
intro 9624
gen 9625
mp 9151 9158 9626
intro 9627
dne 9628
intro 9629
mp 499 1841 1841
intro 9631
intro 9632
mp 1132 1841 9633
intro 9634
dne 9635
mp 499 9630 9636
intro 9637
mp 1131 1841 1841
intro 9639
intro 9640
mp 1132 1841 9641
intro 9642
dne 9643
mp 1131 9638 9644
intro 9645
mp 1133 1841 1841
intro 9647
intro 9648
mp 1135 1841 9649
intro 9650
dne 9651
mp 1133 9646 9652
intro 9653
mp 1135 1841 8283
intro 9655
dne 9656
mp 1058 9654 9657
intro 9658
mp 1136 9659 1841
mp 9134 1841 9660
intro 9661
gen 9662
mp 1138 1841 9663
intro 9664
dne 9665
mp 9121 1841 9666
intro 9667
gen 9668
mp 1141 1841 9669
intro 9670
dne 9671
intro 9672
gen 9673
gen 9674
gen 9675
mp 1188 9120 9676
intro 9677
= 239 7537
imp 9679 89
all 9680
imp 9681 89
+ 7542 142
= 127 9683
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
imp 9682 9688
imp 9689 89
imp 7550 9124
imp 9690 9691
= 184 7499
imp 9693 89
all 9694
imp 9695 89
+ 7504 17
= 142 9697
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
imp 9696 9702
imp 9703 89
= 7 7499
imp 9705 89
all 9706
imp 9707 89
+ 7504 5
= 142 9709
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
imp 9708 9714
imp 9715 89
imp 9716 119
imp 9704 9717
all 9718
= 377 329
imp 9720 89
all 9721
imp 9722 89
imp 9723 89
imp 327 9724
imp 9725 89
= 377 341
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
imp 340 9731
imp 9732 89
imp 9733 119
imp 9726 9734
all 9735
all 9736
all 9737
spec 354 5 1841
spec 9738 1 9739
spec 352 0 9740
spec 9719 17 9741
spec 9692 0 9742
mp 413 9743 1841
mp 1058 9744 1841
intro 9745
mp 413 1841 1841
intro 9747
intro 9748
mp 1102 1841 9749
intro 9750
dne 9751
mp 413 9746 9752
intro 9753
mp 1101 1841 1841
intro 9755
intro 9756
mp 1102 1841 9757
intro 9758
dne 9759
mp 1101 9754 9760
intro 9761
mp 1103 1841 1841
intro 9763
intro 9764
mp 1105 1841 9765
intro 9766
dne 9767
mp 1103 9762 9768
intro 9769
mp 1105 1841 8283
intro 9771
dne 9772
mp 1058 9770 9773
intro 9774
mp 1106 9775 1841
mp 1743 1841 9776
intro 9777
gen 9778
mp 1108 1841 9779
intro 9780
dne 9781
mp 1744 1841 9782
intro 9783
gen 9784
mp 1111 1841 9785
intro 9786
dne 9787
intro 9788
gen 9789
gen 9790
mp 1115 9678 9791
intro 9792
imp 511 89
all 9794
imp 9795 89
imp 1044 9796
all 9797
imp 425 89
all 9799
imp 9800 89
ind 1044
spec 9799 51 1841
mp 661 9803 8714
intro 9804
mp 9801 9802 9805
imp 1375 532
all 9807
all 9808
imp 9809 1395
imp 9810 89
imp 9811 89
imp 372 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
imp 9820 89
all 9821
imp 9822 89
spec 9821 2516 1841
s 2736
+ 9825 1
= 9826 1381
imp 9827 89
all 9828
imp 9829 89
+ 1386 2736
= 17 9831
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
imp 9830 9836
imp 9837 89
imp 9838 89
imp 9809 9839
imp 9840 89
imp 9841 89
imp 372 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
all 9848
imp 9849 89
imp 562 9850
imp 594 1714
all 9852
all 9853
imp 9854 612
imp 9855 89
imp 9856 89
imp 372 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
imp 463 1714
all 9866
all 9867
s 2827
+ 9869 1
= 9870 486
imp 9871 89
all 9872
imp 9873 89
+ 491 2827
= 17 9875
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
imp 9874 9880
imp 9881 89
imp 9882 89
imp 9868 9883
imp 9884 89
imp 9885 89
imp 372 9886
imp 9887 89
imp 9888 89
all 9889
imp 9890 89
imp 9891 89
all 9892
imp 9893 89
imp 9865 9894
all 9895
spec 1040 17 1841
spec 9896 5 9897
spec 9851 1 9898
mp 623 9899 1841
mp 1037 9824 9900
intro 9901
mp 9823 1841 9902
intro 9903
gen 9904
mp 1043 1841 9905
intro 9906
dne 9907
intro 9908
gen 9909
mp 9798 9806 9910
gen 9911
mp 1046 9793 9912
intro 9913
= 3916 1381
imp 9915 89
all 9916
imp 9917 89
+ 1386 2629
= 17 9919
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
imp 9918 9924
imp 9925 89
imp 9926 89
imp 9809 9927
imp 9928 89
imp 9929 89
imp 372 9930
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
imp 2704 1714
all 9939
all 9940
+ 3569 1
= 9942 2710
imp 9943 89
all 9944
imp 9945 89
+ 2715 3568
= 17 9947
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
imp 9946 9952
imp 9953 89
imp 9954 89
imp 9941 9955
imp 9956 89
imp 9957 89
imp 372 9958
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
imp 9954 7314
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
all 9972
spec 7334 2518 7359
imp 6957 1904
all 9975
all 9976
+ 3611 1
= 9978 6963
imp 9979 89
all 9980
imp 9981 89
+ 6968 3610
= 17 9983
imp 9984 89
all 9985
imp 9986 89
imp 9987 89
imp 9982 9988
imp 9989 89
imp 9990 89
imp 9977 9991
imp 9992 89
imp 9993 89
imp 372 9994
imp 9995 89
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
all 10000
imp 10001 89
imp 7389 2061
all 10003
all 10004
+ 3671 1
= 10006 7396
imp 10007 89
all 10008
imp 10009 89
+ 7401 3560
= 17 10011
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
imp 10010 10016
imp 10017 89
imp 10018 89
imp 10005 10019
imp 10020 89
imp 10021 89
imp 372 10022
imp 10023 89
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
= 127 365
imp 10031 89
all 10032
imp 10033 89
imp 10034 89
imp 363 10035
imp 10036 89
= 240 1896
imp 10038 89
all 10039
imp 10040 89
imp 10041 89
imp 1895 10042
imp 10043 89
imp 7456 10044
imp 6957 10045
all 10046
all 10047
= 127 9983
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
imp 9982 10053
imp 10054 89
imp 10055 89
imp 10048 10056
imp 10057 89
imp 10058 89
imp 10037 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
spec 10028 5 1841
spec 10062 1 1841
= 357 7499
imp 10067 89
all 10068
imp 10069 89
+ 7504 51
= 142 10071
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
imp 10070 10076
imp 10077 89
spec 7552 51 7553
mp 7516 10079 7555
mp 10078 10080 1841
mp 372 1841 10081
= 1701 7562
imp 10083 89
all 10084
imp 10085 89
+ 7567 1699
= 377 10087
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
imp 10086 10092
imp 10093 89
* 1 516
spec 7616 10095 7620
mp 7580 10096 7629
= 1891 7586
imp 10098 89
all 10099
imp 10100 89
+ 7591 1889
= 464 10102
imp 10103 89
all 10104
imp 10105 89
imp 10106 89
imp 10101 10107
imp 10108 89
imp 7665 10109
imp 7650 10110
= 2048 7687
imp 10112 89
all 10113
imp 10114 89
+ 7692 2046
= 516 10116
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
imp 10115 10121
imp 10122 89
imp 952 10123
imp 2199 10124
all 10125
spec 10126 5 1841
spec 10111 1 10127
mp 1489 10128 1841
mp 7309 10129 7890
mp 10094 10097 10130
intro 10131
mp 1489 10132 7934
mp 1713 1841 10133
intro 10134
* 17 1425
s 10136
+ 10137 1
= 10138 7939
imp 10139 89
all 10140
imp 10141 89
+ 7944 10136
= 240 10143
imp 10144 89
all 10145
imp 10146 89
imp 10147 89
imp 10142 10148
imp 10149 89
= 1891 7977
imp 10151 89
all 10152
imp 10153 89
+ 7982 1889
= 240 10155
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
imp 10154 10160
imp 10161 89
subst 10162 377 1 8196 1841
subst 10150 464 5 7971 10163
mp 1713 1841 10164
intro 10165
mp 7560 10135 10166
intro 10167
dne 10168
intro 10169
intro 10170
gen 10171
gen 10172
mp 9941 1841 10173
mp 9954 10174 1841
intro 10175
mp 9957 10082 10176
intro 10177
mp 9960 10066 10178
intro 10179
mp 10064 10065 10180
intro 10181
intro 10182
mp 9967 1841 8229
intro 10184
dne 10185
mp 7313 10183 10186
intro 10187
mp 9954 1841 1841
intro 10189
intro 10190
mp 9967 1841 10191
intro 10192
dne 10193
mp 9954 10188 10194
intro 10195
mp 9968 10196 1841
mp 10030 1841 10197
intro 10198
gen 10199
mp 9970 1841 10200
intro 10201
dne 10202
mp 10002 1841 10203
intro 10204
gen 10205
mp 9973 9974 10206
intro 10207
dne 10208
intro 10209
mp 613 1841 8259
intro 10211
dne 10212
mp 611 10210 10213
intro 10214
mp 597 1841 1841
intro 10216
intro 10217
mp 613 1841 10218
intro 10219
dne 10220
mp 597 10215 10221
intro 10222
mp 614 1841 1841
intro 10224
intro 10225
mp 616 1841 10226
intro 10227
dne 10228
mp 614 10223 10229
intro 10230
mp 372 1841 1841
intro 10232
intro 10233
mp 616 1841 10234
intro 10235
dne 10236
mp 372 10231 10237
intro 10238
mp 617 10239 1841
mp 9966 1841 10240
intro 10241
gen 10242
mp 619 1841 10243
intro 10244
dne 10245
mp 9938 1841 10246
intro 10247
gen 10248
mp 622 1841 10249
intro 10250
dne 10251
intro 10252
gen 10253
gen 10254
gen 10255
mp 1041 9914 10256
intro 10257
* 261 464
s 10259
= 7 10260
imp 10261 89
all 10262
imp 10263 89
* 1 10260
+ 10265 5
= 516 10266
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
imp 10264 10271
imp 10272 89
imp 10273 89
all 10274
imp 985 89
all 10276
imp 10277 89
= 1425 300
imp 10279 89
all 10280
imp 10281 89
imp 10282 89
imp 298 10283
imp 10284 89
imp 10285 89
all 10286
imp 10287 89
all 10288
spec 457 377 1841
spec 10289 240 10290
spec 10278 5 10291
= 184 10260
imp 10293 89
all 10294
imp 10295 89
+ 10265 17
= 516 10297
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
imp 10296 10302
imp 10303 89
* 238 516
s 10305
= 7 10306
imp 10307 89
all 10308
imp 10309 89
* 1 10306
+ 10311 5
= 976 10312
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
imp 10310 10317
imp 10318 89
* 238 377
s 10320
= 184 10321
imp 10322 89
all 10323
imp 10324 89
* 1 10321
+ 10326 17
= 464 10327
imp 10328 89
all 10329
imp 10330 89
imp 10331 89
imp 10325 10332
imp 10333 89
= 7 10321
imp 10335 89
all 10336
imp 10337 89
+ 10326 5
= 464 10339
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
imp 10338 10344
imp 10345 89
imp 10346 119
imp 10334 10347
* 241 464
s 10349
= 184 10350
imp 10351 89
all 10352
imp 10353 89
* 1 10350
+ 10355 17
= 516 10356
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
imp 10354 10361
imp 10362 89
= 7 10350
imp 10364 89
all 10365
imp 10366 89
+ 10355 5
= 516 10368
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
imp 10367 10373
imp 10374 89
imp 10375 119
imp 10363 10376
all 10377
* 261 516
s 10379
= 184 10380
imp 10381 89
all 10382
imp 10383 89
* 1 10380
+ 10385 17
= 976 10386
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
imp 10384 10391
imp 10392 89
= 7 10380
imp 10394 89
all 10395
imp 10396 89
+ 10385 5
= 976 10398
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
imp 10397 10403
imp 10404 89
imp 10405 119
imp 10393 10406
all 10407
all 10408
= 1425 329
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
imp 327 10414
imp 10415 89
= 1425 341
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
imp 340 10421
imp 10422 89
imp 10423 119
imp 10416 10424
all 10425
all 10426
all 10427
spec 354 240 1841
spec 10428 142 10429
spec 10409 17 10430
spec 10378 1 10431
spec 10348 5 10432
= 401 142
imp 10434 89
all 10435
imp 10436 89
= 239 240
imp 10438 89
all 10439
imp 10440 89
imp 10319 10346
imp 10441 10442
imp 594 7758
all 10444
spec 10445 17 1841
spec 10443 1 10446
mp 10437 10447 1841
mp 10273 10448 1841
mp 9302 10433 10449
mp 9502 10450 1841
subst 10319 1 5 10451 1841
mp 10304 1841 10452
intro 10453
gen 10454
mp 10275 10292 10455
intro 10456
dne 10457
intro 10458
intro 10459
intro 10460
gen 10461
gen 10462
gen 10463
gen 10464
gen 10465
gen 10466
gen 10467
mp 1010 10258 10468
intro 10469
imp 732 693
imp 582 10471
all 10472
+ 5649 1
= 10474 5
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
imp 10473 10479
imp 10480 89
imp 10481 89
imp 582 10482
imp 10483 89
imp 10484 89
all 10485
+ 377 127
+ 10487 1
= 10488 5
imp 10489 89
all 10490
imp 10491 89
imp 10492 89
imp 696 10493
imp 10494 89
imp 10495 89
imp 582 10496
imp 10497 89
imp 10498 89
all 10499
imp 10500 89
spec 706 128 1841
spec 10501 5 10502
imp 985 307
imp 515 10504
all 10505
all 10506
imp 10507 89
imp 1200 10508
imp 10509 89
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
imp 952 923
imp 594 10517
all 10518
all 10519
imp 10520 89
all 10521
= 8 240
imp 10523 89
all 10524
imp 10525 89
imp 10526 693
imp 582 10527
all 10528
imp 985 923
imp 515 10530
all 10531
all 10532
imp 10533 89
all 10534
imp 10535 89
imp 6653 10536
imp 10529 10537
imp 582 10538
imp 7757 923
imp 860 10540
all 10541
all 10542
imp 10543 89
all 10544
imp 10545 89
imp 2883 10546
imp 696 10547
imp 582 10548
all 10549
= 2045 868
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
imp 866 10555
imp 10556 89
imp 10557 923
imp 860 10558
all 10559
all 10560
imp 10561 89
all 10562
imp 10563 89
imp 3487 10564
imp 696 10565
imp 582 10566
all 10567
all 10568
spec 936 142 1841
spec 10569 127 10570
spec 10550 17 10571
spec 10539 1 10572
mp 582 10573 1841
mp 10473 10574 1841
= 2869 5649
imp 10576 89
all 10577
imp 10578 89
= 2874 10487
imp 10580 89
all 10581
imp 10582 89
imp 10492 6653
imp 10583 10584
= 2879 17
imp 10586 89
all 10587
imp 10588 89
imp 123 2883
imp 10589 10590
all 10591
spec 140 142 1841
spec 10592 6448 10593
spec 10585 1 10594
= 6448 6448
spec 10577 5 1841
refl 6448
law 10598
mp 10596 10597 10599
intro 10600
mp 10579 10595 10601
mp 10478 10602 1841
mp 5467 10575 10603
imp 7757 307
imp 1489 10605
all 10606
all 10607
imp 10608 89
imp 1730 10609
imp 10610 89
imp 10611 89
all 10612
imp 10613 89
imp 10614 89
all 10615
imp 10616 89
* 241 127
s 10618
= 239 10619
imp 10620 89
all 10621
imp 10622 89
* 1 10619
+ 10624 142
= 5 10625
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
imp 10623 10630
imp 10631 89
= 142 7302
imp 10633 89
all 10634
imp 10635 89
imp 10636 89
imp 7300 10637
imp 10638 89
= 127 7302
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
imp 7300 10644
imp 10645 89
imp 10639 10646
imp 515 10647
all 10648
all 10649
imp 10650 89
imp 10632 10651
imp 10652 89
imp 10653 89
all 10654
imp 10526 780
imp 582 10656
all 10657
= 8 377
imp 10659 89
all 10660
imp 10661 89
imp 10662 846
imp 582 10663
all 10664
* 459 142
s 10666
= 184 10667
imp 10668 89
all 10669
imp 10670 89
* 1 10667
+ 10672 17
= 5 10673
imp 10674 89
all 10675
imp 10676 89
imp 10677 89
imp 10671 10678
imp 10679 89
= 240 868
imp 10681 89
all 10682
imp 10683 89
imp 10684 89
imp 866 10685
imp 10686 89
imp 10687 882
imp 1489 10688
all 10689
all 10690
imp 10691 89
imp 10680 10692
imp 10693 89
imp 10694 89
all 10695
imp 10696 89
imp 689 10697
imp 10665 10698
imp 842 10699
imp 689 736
imp 582 10701
all 10702
= 5 9495
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
imp 9494 10708
imp 10709 89
= 377 945
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
imp 943 10715
imp 10716 89
= 127 945
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
imp 943 10722
imp 10723 89
imp 10717 10724
imp 860 10725
all 10726
all 10727
imp 10728 89
imp 10710 10729
imp 10730 89
imp 10731 89
all 10732
imp 10733 89
imp 732 10734
imp 10703 10735
imp 728 10736
all 10737
spec 898 1 1841
spec 897 5 10739
spec 10738 127 10740
spec 10700 17 10741
mp 578 10742 1841
mp 10658 10743 1841
= 10488 17
imp 10745 89
all 10746
imp 10747 89
= 128 10487
imp 10749 89
all 10750
imp 10751 89
+ 464 142
= 143 10753
imp 10754 89
all 10755
imp 10756 89
+ 10753 1
= 10758 5
imp 10759 89
all 10760
imp 10761 89
imp 10762 908
imp 10757 10763
spec 5470 5649 5471
spec 10764 5 10765
+ 17 240
= 10767 5649
spec 10750 240 1841
spec 6509 240 6510
mp 10768 10769 10770
intro 10771
mp 10752 10766 10772
mp 10748 10773 1841
mp 132 10744 10774
= 3842 1909
imp 10776 89
all 10777
imp 10778 89
+ 1914 377
= 17 10780
imp 10781 89
all 10782
imp 10783 89
imp 10784 89
imp 10779 10785
imp 10786 89
imp 7780 307
imp 1888 10788
all 10789
all 10790
imp 10791 89
imp 10787 10792
imp 10793 89
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
all 10798
imp 10799 89
spec 10798 1 1841
imp 985 10646
imp 515 10802
all 10803
all 10804
imp 10805 89
imp 10632 10806
imp 10807 89
spec 10612 17 1841
mp 10632 1841 1841
= 240 7658
imp 10811 89
all 10812
imp 10813 89
imp 10814 89
imp 7656 10815
imp 10816 89
= 142 7658
imp 10818 89
all 10819
imp 10820 89
imp 10821 89
imp 7656 10822
imp 10823 89
imp 10817 10824
imp 9381 10825
= 240 945
imp 10827 89
all 10828
imp 10829 89
imp 10830 89
imp 943 10831
imp 10832 89
imp 10717 10833
imp 1888 10834
all 10835
spec 10836 5 1841
spec 10826 1 10837
mp 515 10838 1841
* 261 976
s 10840
= 7 10841
imp 10842 89
all 10843
imp 10844 89
* 1 10841
+ 10846 5
= 1425 10847
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
imp 10845 10852
imp 10853 89
imp 10854 10817
imp 9381 10855
imp 7780 10717
imp 1888 10857
all 10858
spec 10859 5 1841
spec 10856 1 10860
mp 515 10861 1841
mp 985 10862 1841
mp 10639 10839 10863
intro 10864
intro 10865
gen 10866
gen 10867
mp 10805 10810 10868
intro 10869
mp 10808 10809 10870
intro 10871
mp 10614 10801 10872
intro 10873
intro 10874
mp 10650 1841 1841
intro 10876
intro 10877
mp 10652 1841 10878
intro 10879
dne 10880
mp 10650 10875 10881
intro 10882
intro 10810
intro 10884
mp 10652 1841 10885
intro 10886
dne 10887
mp 10632 10883 10888
intro 10889
mp 10653 10890 1841
mp 10800 1841 10891
intro 10892
gen 10893
mp 10655 10775 10894
intro 10895
dne 10896
mp 10617 1841 10897
intro 10898
gen 10899
mp 10522 10604 10900
intro 10901
dne 10902
intro 10903
mp 10478 1841 1841
intro 10905
intro 10906
mp 10480 1841 10907
intro 10908
dne 10909
mp 10478 10904 10910
intro 10911
mp 10473 1841 1841
intro 10913
intro 10914
mp 10480 1841 10915
intro 10916
dne 10917
mp 10473 10912 10918
intro 10919
mp 10481 1841 1841
intro 10921
intro 10922
mp 10483 1841 10923
intro 10924
dne 10925
mp 10481 10920 10926
intro 10927
mp 582 1841 1841
intro 10929
intro 10930
mp 10483 1841 10931
intro 10932
dne 10933
mp 582 10928 10934
intro 10935
mp 10484 10936 1841
mp 10516 1841 10937
intro 10938
gen 10939
mp 10486 10503 10940
intro 10941
dne 10942
gen 10943
gen 10944
gen 10945
gen 10946
mp 969 10470 10947
intro 10948
= 184 142
imp 10950 89
all 10951
imp 10952 89
imp 952 10646
imp 10953 10954
all 10955
all 10956
imp 10957 89
all 10958
imp 10959 89
imp 689 10960
all 10961
= 25 17
imp 10963 89
all 10964
imp 10965 89
spec 10961 5 1841
spec 107 5 1841
mp 10966 10967 10968
intro 10969
= 184 238
imp 10971 89
all 10972
imp 10973 89
imp 10974 10954
all 10975
all 10976
imp 10977 89
all 10978
imp 10979 89
imp 787 10980
imp 10961 10981
all 10982
imp 376 924
all 10984
all 10985
imp 10986 89
all 10987
imp 10988 89
imp 8639 10989
ind 10961
imp 7309 8477
imp 376 10992
all 10993
all 10994
spec 10987 0 1841
mp 10995 10996 8669
intro 10997
intro 10998
mp 10990 10991 10999
mp 689 1841 1841
= 184 241
imp 11002 89
all 11003
imp 11004 89
imp 985 882
imp 11005 11006
all 11007
all 11008
imp 11009 89
all 11010
imp 11011 89
imp 7665 89
all 11013
imp 952 89
all 11015
imp 11016 89
= 976 300
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
imp 298 11022
imp 11023 89
imp 11024 89
all 11025
imp 11026 89
all 11027
spec 457 240 1841
spec 11028 142 11029
spec 11017 5 11030
imp 7757 10724
imp 463 11032
all 11033
all 11034
imp 11035 89
all 11036
imp 11037 89
* 238 240
s 11039
= 184 11040
imp 11041 89
all 11042
imp 11043 89
* 1 11040
+ 11045 17
= 5 11046
imp 11047 89
all 11048
imp 11049 89
imp 11050 89
imp 11044 11051
imp 11052 89
imp 10833 10724
imp 594 11054
all 11055
all 11056
imp 11057 89
imp 11053 11058
imp 11059 89
imp 11060 89
all 11061
imp 10526 1287
imp 582 11063
all 11064
* 241 377
s 11066
= 184 11067
imp 11068 89
all 11069
imp 11070 89
* 1 11067
+ 11072 17
= 5 11073
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
imp 11071 11078
imp 11079 89
= 377 978
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
imp 975 11085
imp 11086 89
= 127 978
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
imp 975 11092
imp 11093 89
imp 11087 11094
imp 515 11095
all 11096
all 11097
imp 11098 89
imp 11080 11099
imp 11100 89
imp 11101 89
all 11102
imp 11103 89
imp 10526 11104
imp 11065 11105
imp 2320 11106
imp 689 1062
imp 582 11108
all 11109
= 5 10297
imp 11111 89
all 11112
imp 11113 89
imp 11114 89
imp 10296 11115
imp 11116 89
= 464 7750
imp 11118 89
all 11119
imp 11120 89
imp 11121 89
imp 7748 11122
imp 11123 89
= 127 7750
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
imp 7748 11129
imp 11130 89
imp 11124 11131
imp 860 11132
all 11133
all 11134
imp 11135 89
imp 11117 11136
imp 11137 89
imp 11138 89
all 11139
imp 11140 89
imp 10662 11141
imp 11110 11142
imp 2179 11143
all 11144
= 516 868
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
imp 866 11150
imp 11151 89
imp 11152 882
imp 860 11153
all 11154
all 11155
imp 11156 89
imp 856 11157
imp 11158 89
imp 11159 89
all 11160
imp 11161 89
imp 689 11162
imp 849 11163
imp 842 11164
all 11165
all 11166
spec 898 5 1841
spec 11167 127 11168
spec 11145 17 11169
spec 11107 1 11170
mp 728 11171 1841
imp 2887 1287
imp 582 11173
spec 11174 1 1841
mp 582 11175 1841
= 143 377
imp 11177 89
all 11178
imp 11179 89
= 25 240
imp 11181 89
all 11182
imp 11183 89
imp 5467 123
imp 11184 11185
spec 139 127 6566
spec 11186 240 11187
mp 732 11188 1841
mp 11180 11189 1841
mp 10662 11176 11190
intro 11191
intro 11192
gen 11193
mp 739 11172 11194
= 2879 142
imp 11196 89
all 11197
imp 11198 89
imp 3487 123
imp 7919 11200
spec 139 377 6566
spec 11201 127 11202
* 238 464
s 11204
= 7 11205
imp 11206 89
all 11207
imp 11208 89
* 1 11205
+ 11210 5
= 516 11211
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
imp 11209 11216
imp 11217 89
= 8 516
imp 11219 89
all 11220
imp 11221 89
imp 11218 11222
= 8 976
imp 11224 89
all 11225
imp 11226 89
imp 985 11227
all 11228
= 8 1425
imp 11230 89
all 11231
imp 11232 89
imp 10285 11233
all 11234
all 11235
spec 903 377 1841
spec 11236 240 11237
spec 11229 17 11238
spec 11223 1 11239
mp 7665 11240 1841
mp 2887 11203 11241
mp 11199 11242 1841
mp 732 11195 11243
imp 7780 11094
imp 1375 11245
all 11246
all 11247
imp 11248 89
all 11249
imp 11250 89
spec 11249 1 1841
= 5 240
imp 11253 89
= 401 464
imp 11255 89
all 11256
imp 11257 89
= 377 10398
imp 11259 89
all 11260
imp 11261 89
imp 11262 89
imp 10397 11263
imp 11264 89
= 142 10398
imp 11266 89
all 11267
imp 11268 89
imp 11269 89
imp 10397 11270
imp 11271 89
imp 11265 11272
imp 11258 11273
= 240 7750
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
imp 7748 11279
imp 11280 89
imp 11124 11281
imp 1489 11282
all 11283
spec 11284 5 1841
spec 11274 1 11285
mp 594 11286 1841
* 261 1425
s 11288
= 7 11289
imp 11290 89
all 11291
imp 11292 89
* 1 11289
+ 11294 5
= 2045 11295
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
imp 11293 11300
imp 11301 89
imp 11302 11265
imp 11258 11303
imp 7804 11124
imp 1489 11305
all 11306
spec 11307 5 1841
spec 11304 1 11308
mp 594 11309 1841
mp 7757 11310 1841
mp 10833 11287 11311
intro 11312
= 25 377
imp 11314 89
all 11315
imp 11316 89
spec 7922 240 7923
spec 7929 240 7930
mp 463 11319 1841
mp 11317 11318 11320
mp 11254 11321 1841
mp 594 11313 11322
mp 10724 1841 11323
intro 11324
* 6 516
s 11326
= 184 11327
imp 11328 89
all 11329
imp 11330 89
* 1 11327
+ 11332 17
= 142 11333
imp 11334 89
all 11335
imp 11336 89
imp 11337 89
imp 11331 11338
imp 11339 89
subst 5080 5 240 1841 5082
* 459 976
s 11342
= 7 11343
imp 11344 89
all 11345
imp 11346 89
* 1 11343
+ 11348 5
= 1425 11349
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
imp 11347 11354
imp 11355 89
* 1371 516
s 11357
= 7 11358
imp 11359 89
all 11360
imp 11361 89
* 1 11358
+ 11363 5
= 142 11364
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
imp 11362 11369
imp 11370 89
= 239 11343
imp 11372 89
all 11373
imp 11374 89
+ 11348 142
= 1425 11376
imp 11377 89
all 11378
imp 11379 89
imp 11380 89
imp 11375 11381
imp 11382 89
* 1371 1425
s 11384
= 1718 11385
imp 11386 89
all 11387
imp 11388 89
* 1 11385
+ 11390 240
= 2045 11391
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
imp 11389 11396
imp 11397 89
= 7 11385
imp 11399 89
all 11400
imp 11401 89
+ 11390 5
= 2045 11403
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
imp 11402 11408
imp 11409 89
imp 11410 3878
imp 11398 11411
* 2143 2045
s 11413
= 184 11414
imp 11415 89
all 11416
imp 11417 89
* 1 11414
+ 11419 17
= 2121 11420
imp 11421 89
all 11422
imp 11423 89
imp 11424 89
imp 11418 11425
imp 11426 89
= 7 11414
imp 11428 89
all 11429
imp 11430 89
+ 11419 5
= 2121 11432
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
imp 11431 11437
imp 11438 89
imp 11439 119
imp 11427 11440
all 11441
* 261 2121
s 11443
= 184 11444
imp 11445 89
all 11446
imp 11447 89
* 1 11444
+ 11449 17
= 2126 11450
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
imp 11448 11455
imp 11456 89
= 7 11444
imp 11458 89
all 11459
imp 11460 89
+ 11449 5
= 2126 11462
imp 11463 89
all 11464
imp 11465 89
imp 11466 89
imp 11461 11467
imp 11468 89
imp 11469 119
imp 11457 11470
all 11471
all 11472
= 3087 329
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
imp 327 11478
imp 11479 89
= 3087 341
imp 11481 89
all 11482
imp 11483 89
imp 11484 89
imp 340 11485
imp 11486 89
imp 11487 119
imp 11480 11488
all 11489
all 11490
all 11491
spec 354 976 1841
spec 11492 516 11493
spec 11473 240 11494
spec 11442 127 11495
spec 11412 1 11496
mp 11383 11497 1841
mp 11356 11498 1841
subst 11371 127 1 11499 1841
intro 11500
* 6 1425
s 11502
= 184 11503
imp 11504 89
all 11505
imp 11506 89
* 1 11503
+ 11508 17
= 2045 11509
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
imp 11507 11514
imp 11515 89
subst 3550 240 5 11341 3552
subst 11516 5 240 11517 1841
mp 11356 11501 11518
subst 11340 240 5 11341 11519
mp 10724 1841 11520
intro 11521
mp 11254 11325 11522
intro 11523
dne 11524
intro 11525
intro 11526
gen 11527
gen 11528
mp 11035 11252 11529
intro 11530
intro 11531
mp 11057 1841 1841
intro 11533
intro 11534
mp 11059 1841 11535
intro 11536
dne 11537
mp 11057 11532 11538
intro 11539
mp 11053 1841 1841
intro 11541
intro 11542
mp 11059 1841 11543
intro 11544
dne 11545
mp 11053 11540 11546
intro 11547
mp 11060 11548 1841
mp 11251 1841 11549
intro 11550
gen 11551
mp 11062 11244 11552
intro 11553
dne 11554
mp 11038 1841 11555
intro 11556
gen 11557
mp 11014 11031 11558
intro 11559
dne 11560
mp 11012 1841 11561
intro 11562
gen 11563
mp 10959 11001 11564
intro 11565
dne 11566
intro 11567
= 25 183
imp 11569 89
all 11570
imp 11571 89
imp 201 123
imp 11572 11573
spec 139 208 6566
spec 11574 17 11575
mp 117 11576 6661
mp 787 11577 1841
mp 689 11568 11578
intro 11579
intro 11580
gen 11581
mp 10983 11000 11582
mp 10962 10970 11583
intro 11584
intro 11585
intro 11586
gen 11587
gen 11588
gen 11589
gen 11590
mp 937 10949 11591
intro 11592
mp 304 1841 1841
intro 11594
intro 11595
mp 306 1841 11596
intro 11597
dne 11598
+ 5 299
= 11600 142
spec 11182 299 1841
* 5 323
+ 17 11603
= 11604 1
subst 1690 142 300 1841 3379
= 25 42
spec 15 5 1841
spec 11607 299 11608
subst 11605 300 142 11606 11609
mp 11601 11602 11610
intro 11611
mp 11184 1841 11612
intro 11613
gen 11614
mp 303 11599 11615
intro 11616
dne 11617
intro 11618
gen 11619
gen 11620
gen 11621
gen 11622
mp 904 11593 11623
intro 11624
= 7 142
imp 11626 89
all 11627
imp 11628 89
* 6 240
s 11630
* 11631 1
* 11040 17
s 11633
= 11632 11634
imp 11635 89
all 11636
imp 11637 89
imp 11629 11638
all 11639
imp 11640 89
all 11641
imp 219 736
imp 582 11643
all 11644
* 6 377
s 11646
* 11647 1
* 7652 17
s 11649
= 11648 11650
imp 11651 89
all 11652
imp 11653 89
imp 787 11654
all 11655
imp 11656 89
all 11657
imp 11658 89
imp 11645 11659
imp 728 11660
spec 804 17 1841
spec 11661 5 11662
mp 842 11663 1841
mp 849 11664 1841
= 401 11040
imp 11666 89
all 11667
imp 11668 89
+ 11045 127
= 5 11670
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
imp 11669 11675
imp 11676 89
imp 952 10724
imp 594 11678
all 11679
all 11680
imp 11681 89
imp 11677 11682
imp 11683 89
imp 11684 89
all 11685
imp 11686 89
* 323 5
s 11688
* 322 240
+ 11690 17
* 11689 11691
+ 240 11692
= 11693 329
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
imp 327 11698
imp 11699 89
* 11067 127
s 11701
* 11066 464
+ 11703 142
* 11702 11704
+ 464 11705
= 11706 868
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
imp 866 11711
imp 11712 89
imp 875 11713
imp 860 11714
all 11715
all 11716
imp 11717 89
imp 11700 11718
imp 11719 89
s 308
* 293 142
+ 11722 5
* 11721 11723
+ 142 11724
spec 11685 11725 1841
= 25 322
imp 11727 89
all 11728
imp 11729 89
imp 136 7928
spec 190 5 1841
spec 11731 293 11732
= 143 322
imp 11734 89
all 11735
imp 11736 89
= 25 142
imp 11738 89
all 11739
imp 11740 89
= 128 240
imp 11742 89
all 11743
imp 11744 89
imp 5467 136
imp 11745 11746
imp 123 908
imp 6117 11748
all 11749
spec 140 5 1841
spec 11750 127 11751
spec 11747 293 11752
mp 11741 11753 1841
+ 7521 1
= 11755 322
imp 11756 89
all 11757
imp 11758 89
= 143 7521
imp 11760 89
all 11761
imp 11762 89
* 51 240
= 2869 11764
imp 11765 89
all 11766
imp 11767 89
+ 11764 1
= 11769 5
imp 11770 89
all 11771
imp 11772 89
imp 11773 5467
imp 11768 11774
spec 6656 7498 6657
spec 11775 293 11776
= 127 7498
imp 3878 5467
spec 125 127 1841
spec 11779 7498 11780
= 1 7521
spec 56 127 1841
refl 7498
law 11784
subst 11782 7498 127 11783 11785
mp 11778 11781 11786
mp 11763 11777 11787
= 430 261
imp 11789 89
all 11790
imp 11791 89
= 430 238
imp 11793 89
all 11794
imp 11795 89
= 11769 246
imp 11797 89
all 11798
imp 11799 89
imp 5467 11800
imp 11796 11801
= 430 241
imp 11803 89
all 11804
imp 11805 89
+ 7536 1
= 11807 536
imp 11808 89
all 11809
imp 11810 89
imp 123 11811
imp 11806 11812
all 11813
= 11807 163
imp 11815 89
all 11816
imp 11817 89
imp 123 11818
imp 842 11819
all 11820
all 11821
spec 172 51 1841
spec 11822 183 11823
spec 11814 127 11824
spec 11802 127 11825
spec 434 17 1841
mp 11792 11826 11827
mp 6577 11828 6620
mp 11759 11788 11829
mp 11737 11754 11830
mp 11730 11733 11831
mp 327 1841 11832
* 1 11723
+ 11834 142
* 11835 294
+ 11836 5
= 11725 11837
spec 11695 11835 1841
s 819
* 11840 11691
+ 240 11841
* 1 11691
+ 11843 240
* 11844 323
+ 11845 17
= 11842 11846
* 11040 1
s 11848
* 11039 377
+ 11850 5
* 11849 11851
+ 377 11852
* 1 11851
+ 11854 377
* 11855 11040
+ 11856 5
= 11853 11857
all 11858
* 11067 1
s 11860
* 11066 17
+ 11862 5
* 11861 11863
+ 17 11864
* 1 11863
+ 11866 17
* 11867 11067
+ 11868 5
= 11865 11869
all 11870
all 11871
spec 817 293 1841
spec 11872 142 11873
spec 11859 5 11874
spec 11847 1 11875
mp 11838 11839 11876
intro 11877
mp 11697 11833 11878
intro 11879
mp 11700 1841 11880
* 862 1
= 11882 11705
imp 11883 89
all 11884
imp 11885 89
* 10260 1
= 11887 5
imp 11888 89
all 11889
imp 11890 89
+ 516 5
= 11892 10297
imp 11893 89
all 11894
imp 11895 89
imp 11896 89
imp 10296 11897
imp 11898 89
imp 11891 11899
imp 10304 11900
+ 11850 127
* 11634 11902
= 184 10306
imp 11904 89
all 11905
imp 11906 89
+ 10311 17
= 976 11908
imp 11909 89
all 11910
imp 11911 89
imp 11912 89
imp 11907 11913
imp 11914 89
* 10306 1
= 11916 5
imp 11917 89
all 11918
imp 11919 89
+ 976 5
= 11921 11908
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
imp 11907 11926
imp 11927 89
imp 11920 11928
imp 11915 11929
all 11930
= 184 10841
imp 11932 89
all 11933
imp 11934 89
+ 10846 17
= 1425 11936
imp 11937 89
all 11938
imp 11939 89
imp 11940 89
imp 11935 11941
imp 11942 89
* 10841 1
= 11944 5
imp 11945 89
all 11946
imp 11947 89
+ 1425 5
= 11949 11936
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
imp 11935 11954
imp 11955 89
imp 11948 11956
imp 11943 11957
all 11958
all 11959
= 2045 329
imp 11961 89
all 11962
imp 11963 89
imp 11964 89
imp 327 11965
imp 11966 89
+ 2045 5
= 11968 329
imp 11969 89
all 11970
imp 11971 89
imp 11972 89
imp 327 11973
imp 11974 89
imp 823 11975
imp 11967 11976
all 11977
all 11978
all 11979
spec 837 377 1841
spec 11980 240 11981
spec 11960 5 11982
spec 11931 1 11983
spec 11901 11903 11984
mp 875 11985 1841
= 11882 11702
imp 11987 89
all 11988
imp 11989 89
* 459 464
s 11991
* 11992 142
s 11993
= 11887 11994
imp 11995 89
all 11996
imp 11997 89
* 11994 5
= 11887 11999
imp 12000 89
all 12001
imp 12002 89
imp 11998 12003
= 11916 17
imp 12005 89
all 12006
imp 12007 89
= 11916 69
imp 12009 89
all 12010
imp 12011 89
imp 12008 12012
all 12013
spec 674 11631 1841
spec 12014 11634 12015
spec 12004 11902 12016
= 7 377
imp 12018 89
all 12019
imp 12020 89
* 6 464
s 12022
* 12023 1
= 12024 11994
imp 12025 89
all 12026
imp 12027 89
imp 12021 12028
spec 12029 5 1841
mp 860 12030 1841
mp 11990 12017 12031
mp 11886 11986 12032
intro 12033
intro 12034
gen 12035
gen 12036
mp 11717 11881 12037
intro 12038
mp 11720 11726 12039
intro 12040
mp 11687 1841 12041
intro 12042
gen 12043
mp 11642 11665 12044
intro 12045
dne 12046
intro 12047
intro 12048
intro 12049
gen 12050
gen 12051
gen 12052
gen 12053
mp 899 11625 12054
intro 12055
mp 327 1841 1841
intro 12057
intro 12058
mp 335 1841 12059
intro 12060
dne 12061
mp 327 1841 12062
mp 333 1841 1841
intro 12064
intro 12065
mp 335 1841 12066
intro 12067
dne 12068
= 6592 11670
imp 12070 89
all 12071
imp 12072 89
= 11848 17
imp 12074 89
all 12075
+ 11072 142
= 5538 12077
imp 12078 89
all 12079
imp 12080 89
* 8 11040
+ 12082 127
= 6592 12083
spec 12079 8 1841
* 18 11067
+ 12086 142
= 6508 12087
* 5 11040
+ 12089 127
= 1 464
refl 377
law 12092
subst 12091 377 12090 1841 12093
* 17 11067
+ 12095 142
+ 12096 1
= 12097 12087
* 11067 5
= 1 12099
refl 11848
law 12101
subst 12100 11848 17 1841 12102
subst 8963 17 11848 12103 8972
+ 12096 12099
= 12105 1
* 142 240
* 1 12107
* 1 240
* 5 12107
+ 631 127
+ 12110 12111
+ 5 12112
+ 12109 12113
+ 12108 12114
+ 1 12115
= 1 12087
= 12087 1
+ 12110 631
+ 5 12119
+ 12109 12120
+ 12108 12121
+ 1 12122
+ 12123 127
* 240 377
* 5 12125
* 17 12125
* 17 377
+ 12127 12128
+ 17 12129
+ 378 12130
+ 12126 12131
+ 5 12132
+ 12133 142
= 12134 1
+ 12122 127
+ 1 12136
+ 12132 142
+ 5 12138
= 12139 8
= 12138 1
+ 12121 127
+ 12108 12142
+ 12131 142
+ 12126 12144
+ 12126 1
= 12145 12146
= 12144 1
+ 12120 127
+ 12109 12149
+ 12130 142
+ 378 12151
+ 378 1
= 12152 12153
= 12151 1
+ 12119 127
+ 5 12156
+ 12129 142
+ 17 12158
= 12159 25
+ 12129 1
+ 12128 1
+ 12127 12162
= 12161 12163
* 377 464
* 127 12165
+ 12166 5
+ 12167 1
+ 12166 8
= 12168 12169
all 12170
spec 23 12110 1841
spec 12171 631 12172
spec 12164 127 12173
refl 12157
law 12175
subst 12160 12156 12112 12174 12176
+ 12130 1
+ 17 12161
= 12178 12179
+ 127 8
= 174 12181
all 12182
spec 23 5 1841
spec 12183 12119 12184
spec 12180 127 12185
subst 12155 12157 12113 12177 12186
refl 12150
law 12188
subst 12154 12149 12113 12187 12189
+ 12131 1
+ 378 12178
= 12191 12192
* 17 464
+ 12194 5
+ 12195 1
+ 12194 8
= 12196 12197
all 12198
spec 23 12109 1841
spec 12199 12120 12200
spec 12193 127 12201
subst 12148 12150 12114 12190 12202
refl 12143
law 12204
subst 12147 12142 12114 12203 12205
+ 12132 1
+ 12126 12191
= 12207 12208
* 17 12165
+ 12210 5
+ 12211 1
+ 12210 8
= 12212 12213
all 12214
spec 23 12108 1841
spec 12215 12121 12216
spec 12209 127 12217
subst 12141 12143 12115 12206 12218
refl 12137
law 12220
subst 12140 12136 12115 12219 12221
+ 12133 1
+ 5 12207
= 12223 12224
spec 23 1 1841
spec 22 12122 12226
spec 12225 127 12227
subst 12135 12137 12116 12222 12228
= 12087 6741
= 12086 1
+ 12107 240
+ 51 12232
* 13 12233
+ 5 17
+ 12125 377
+ 51 12236
* 12235 12237
= 12238 1
+ 12108 12109
+ 1 12240
+ 12241 12120
+ 12126 378
+ 5 12243
+ 12244 12130
= 12245 1
+ 12240 12120
+ 1 12247
+ 12243 12130
+ 5 12249
= 12250 8
+ 12243 1
+ 12126 12153
= 12252 12253
spec 12215 12109 12216
spec 12254 12120 12255
refl 12248
law 12257
subst 12251 12247 12122 12256 12258
+ 12244 1
+ 5 12252
= 12260 12261
spec 22 12240 12226
spec 12262 12120 12263
subst 12246 12248 12123 12259 12264
* 1 12233
* 5 12233
+ 12266 12267
* 5 12237
* 17 12237
+ 12269 12270
= 12271 1
+ 12241 12267
+ 12244 12270
= 12274 12260
= 12270 1
* 5 51
* 5 12232
+ 12277 12278
* 17 51
* 17 12236
+ 12280 12281
= 12282 1
+ 5 12278
+ 17 12281
= 12285 25
+ 12125 1
* 17 12287
+ 12127 70
= 12288 12289
* 127 8
+ 163 663
= 12291 12292
all 12293
spec 74 5 1841
spec 12294 12107 12295
spec 12290 240 12296
refl 12284
law 12298
subst 12286 12278 12119 12297 12299
+ 1 12281
= 12282 12301
spec 53 5 1841
refl 12279
law 12304
subst 12302 12277 5 12303 12305
subst 12283 12284 12120 12300 12306
* 17 430
+ 12280 70
= 12308 12309
spec 12294 51 12295
spec 12310 12232 12311
subst 12276 12279 12120 12307 12312
refl 12273
law 12314
subst 12275 12267 12120 12313 12315
+ 1 12270
= 12271 12317
= 12269 1
* 1 12232
+ 52 12320
* 5 12236
+ 12277 12322
= 12323 1
+ 1 12320
+ 5 12322
= 12326 8
* 5 12287
+ 12126 59
= 12328 12329
spec 74 1 1841
spec 73 12107 12331
spec 12330 240 12332
refl 12325
law 12334
subst 12327 12320 12240 12333 12335
+ 1 12322
= 12323 12337
spec 53 1 1841
refl 12321
law 12340
subst 12338 52 1 12339 12341
subst 12324 12325 12241 12336 12342
* 5 430
+ 12277 59
= 12344 12345
spec 73 51 12331
spec 12346 12232 12347
subst 12319 12321 12241 12343 12348
refl 12268
law 12350
subst 12318 12266 12241 12349 12351
subst 12272 12273 12242 12316 12352
* 12235 1
+ 59 70
= 12354 12355
spec 80 1 1841
spec 79 5 12357
spec 12356 12233 12358
subst 12239 12268 12242 12353 12359
subst 12239 12242 12123 12265 12360
* 13 11040
* 12235 11067
= 12363 12354
= 11067 1
+ 12232 51
+ 12236 51
= 12367 1
+ 51 240
+ 12107 12369
+ 12125 430
+ 51 12287
= 12371 12372
+ 12165 8
+ 12165 1
+ 5 12375
= 12374 12376
all 12377
spec 34 12107 1841
spec 12378 51 12379
spec 12373 240 12380
+ 12107 6435
+ 377 51
+ 12125 12383
= 12384 12287
+ 1 377
= 2874 12386
spec 15 240 1841
spec 12387 51 12388
refl 12382
law 12390
subst 12385 6435 12369 12389 12391
+ 12236 1
+ 12125 2874
= 12393 12394
+ 12165 5
+ 12396 1
= 12397 12374
all 12398
spec 23 12107 1841
spec 12399 240 12400
spec 12395 51 12401
subst 12368 12382 12370 12392 12402
subst 12368 12370 12233 12381 12403
s 12232
= 1 12367
+ 12232 0
s 12407
+ 12236 0
s 12409
= 12410 208
add0 12232
law 12412
refl 12408
law 12414
subst 12411 12407 12232 12413 12415
addS 12232 0
law 12417
subst 12368 12408 12405 12416 12418
refl 12366
law 12420
subst 12406 12366 12405 12419 12421
= 11067 208
= 11066 1
* 6421 240
* 12369 377
= 12426 1
+ 240 12107
spec 12387 12107 12388
+ 11764 12107
* 51 377
+ 12431 12125
+ 1 12125
= 12432 12433
spec 56 240 1841
refl 12430
law 12436
subst 12434 11764 240 12435 12437
* 12369 1
+ 55 1858
= 12439 12440
+ 51 5
* 12442 1
+ 55 59
= 12443 12444
all 12445
spec 80 51 1841
spec 12446 142 12447
spec 12441 240 12448
subst 12427 12430 12428 12438 12449
subst 12427 12428 12232 12429 12450
* 1 377
= 11066 12452
= 241 1
= 1 6435
= 6435 1
+ 142 0
s 12457
= 5893 208
add0 142
law 12460
refl 12458
law 12462
subst 12459 12457 142 12461 12463
addS 142 0
law 12465
subst 12456 12458 238 12464 12466
refl 6433
law 12468
subst 12455 6433 238 12467 12469
subst 12454 6433 6421 6441 12470
refl 11039
law 12472
subst 12453 238 6421 12471 12473
subst 12424 12425 12232 12451 12474
refl 11040
law 12476
subst 12423 11039 12232 12475 12477
subst 12365 12405 12366 12422 12478
subst 12365 12366 12233 12404 12479
refl 12362
law 12481
subst 12364 11040 12233 12480 12482
= 12086 11072
spec 11607 1 11608
refl 12082
law 12486
subst 12484 8 13 12485 12487
subst 12231 12362 12234 12483 12488
subst 12231 12234 12123 12361 12489
refl 12083
law 12491
subst 12230 12082 12123 12490 12492
subst 12118 12124 12116 12229 12493
subst 12117 12083 12116 12494 12492
+ 12113 12241
+ 12128 142
+ 12127 12497
+ 17 12498
+ 12499 12244
= 12500 1
+ 12109 12112
+ 12108 12502
+ 1 12503
+ 5 12504
+ 378 12498
+ 12126 12506
+ 5 12507
+ 17 12508
= 12509 1
+ 5 12503
+ 1 12511
+ 17 12507
+ 5 12513
= 12514 8
= 12513 1
+ 5 12502
+ 12108 12517
+ 17 12506
+ 12126 12519
= 12520 12146
+ 17 12153
+ 378 25
= 12522 12523
+ 5 128
= 12181 12525
all 12526
spec 34 5 1841
spec 12527 12109 12528
spec 12524 12112 12529
refl 12518
law 12531
subst 12521 12517 12114 12530 12532
+ 17 12146
+ 12126 25
= 12534 12535
spec 12527 12108 12528
spec 12536 12502 12537
subst 12516 12518 12115 12533 12538
refl 12512
law 12540
subst 12515 12511 12115 12539 12541
spec 12527 1 12528
spec 32 12503 12543
subst 12510 12512 12116 12542 12544
+ 12112 12241
+ 5 12546
+ 12498 12244
+ 17 12548
= 12549 25
= 12548 1
+ 12109 12111
+ 12108 12552
+ 1 12553
+ 12110 12554
+ 378 12497
+ 12126 12556
+ 5 12557
+ 12127 12558
= 12559 1
+ 12110 12553
+ 1 12561
+ 12127 12557
+ 5 12563
= 12564 8
= 12563 1
+ 12110 12552
+ 12108 12567
+ 12127 12556
+ 12126 12569
= 12570 12146
+ 12127 12153
+ 12127 1
+ 378 12573
= 12572 12574
+ 12166 1
+ 5 12576
= 12169 12577
all 12578
spec 34 12110 1841
spec 12579 12109 12580
spec 12575 12111 12581
refl 12568
law 12583
subst 12571 12567 12502 12582 12584
+ 12127 12146
+ 12126 12573
= 12586 12587
spec 12579 12108 12580
spec 12588 12552 12589
subst 12566 12568 12503 12585 12590
refl 12562
law 12592
subst 12565 12561 12503 12591 12593
+ 12127 8
+ 5 12573
= 12595 12596
spec 12579 1 12580
spec 12597 12553 12598
subst 12560 12562 12504 12594 12599
+ 12111 12241
+ 12110 12601
+ 12497 12244
+ 12127 12603
= 12604 12573
= 12603 1
+ 12109 127
+ 12108 12607
+ 1 12608
+ 631 12609
+ 378 142
+ 12126 12611
+ 5 12612
+ 12128 12613
= 12614 1
+ 631 12608
+ 1 12616
+ 12128 12612
+ 5 12618
= 12619 8
= 12618 1
+ 631 12607
+ 12108 12622
+ 12128 12611
+ 12126 12624
= 12625 12146
+ 12128 12153
+ 378 12162
= 12627 12628
+ 2827 8
+ 2827 1
+ 5 12631
= 12630 12632
all 12633
spec 34 631 1841
spec 12634 12109 12635
spec 12629 127 12636
refl 12623
law 12638
subst 12626 12622 12552 12637 12639
+ 12128 12146
+ 12126 12162
= 12641 12642
spec 12634 12108 12635
spec 12643 12607 12644
subst 12621 12623 12553 12640 12645
refl 12617
law 12647
subst 12620 12616 12553 12646 12648
+ 12128 8
+ 5 12162
= 12650 12651
spec 12634 1 12635
spec 12652 12608 12653
subst 12615 12617 12554 12649 12654
+ 127 12241
+ 631 12656
+ 142 12244
+ 12128 12658
= 12659 12162
= 12658 1
+ 127 12240
+ 1 12662
+ 142 12243
+ 5 12664
= 12665 8
= 12664 1
+ 127 12109
+ 12108 12668
+ 142 378
+ 12126 12670
= 12671 12146
spec 6742 12109 6743
refl 12669
law 12674
subst 12672 12668 12607 12673 12675
+ 142 12146
+ 12126 143
= 12677 12678
spec 6754 12108 6755
spec 12679 12109 12680
subst 12667 12669 12608 12676 12681
refl 12663
law 12683
subst 12666 12662 12608 12682 12684
spec 6754 1 6755
spec 6428 12240 12686
subst 12661 12663 12609 12685 12687
refl 12657
law 12689
subst 12660 12656 12609 12688 12690
+ 12497 1
+ 12128 143
= 12692 12693
+ 2827 5
+ 12695 1
= 12696 12630
all 12697
spec 23 631 1841
spec 12698 127 12699
spec 12694 12241 12700
subst 12606 12657 12610 12691 12701
subst 12606 12610 12554 12655 12702
refl 12602
law 12704
subst 12605 12601 12554 12703 12705
+ 12498 1
+ 12127 12692
= 12707 12708
spec 12171 12111 12172
spec 12709 12241 12710
subst 12551 12602 12555 12706 12711
subst 12551 12555 12504 12600 12712
refl 12547
law 12714
subst 12550 12546 12504 12713 12715
+ 12499 1
+ 17 12707
= 12717 12718
spec 12183 12112 12184
spec 12719 12241 12720
subst 12501 12547 12505 12716 12721
subst 12501 12505 12116 12545 12722
+ 12113 11848
+ 12499 12099
= 12725 12717
= 12099 1
* 12233 1
* 12237 5
= 12729 1
* 12232 1
+ 55 12731
* 12236 5
+ 358 12733
= 12734 1
+ 1 12731
+ 5 12733
= 12737 8
= 12733 1
* 12107 1
+ 12740 1858
* 12125 5
+ 12742 1773
= 12743 1
+ 12108 1858
+ 12126 1773
= 12746 12146
= 1775 12452
spec 66 240 1841
spec 12748 1 12749
refl 12745
law 12751
subst 12747 1858 12109 12750 12752
+ 1 1773
= 12743 12754
= 12742 1
* 142 12109
* 240 378
= 12758 1
* 1 142
* 12760 240
* 631 1
* 5 1858
= 12762 12763
spec 86 1 1841
spec 85 142 12765
spec 12764 240 12766
* 142 1
* 12768 240
* 1856 377
= 12770 12452
= 1858 12109
spec 66 142 1841
spec 12772 1 12773
refl 12769
law 12775
subst 12771 12768 12760 12774 12776
= 1 12770
* 1856 1
* 240 59
= 12779 12780
* 1773 1
* 377 59
= 12782 12783
all 12784
spec 86 142 1841
spec 12785 1 12786
spec 12781 240 12787
subst 12778 12769 12757 12788 12776
subst 12759 12769 12761 12777 12789
subst 12759 12761 12108 12767 12790
* 142 1858
* 240 1773
= 12793 1858
refl 12792
law 12795
subst 12794 1858 12109 12750 12796
* 12125 1
* 240 1775
= 12798 12799
spec 12785 240 12786
spec 12800 1 12801
subst 12756 12792 12757 12797 12802
subst 12756 12757 12108 12791 12803
refl 12741
law 12805
subst 12755 12740 12108 12804 12806
subst 12744 12745 12240 12753 12807
* 12236 1
+ 12798 1775
= 12809 12810
* 12396 1
* 12165 1
+ 12813 59
= 12812 12814
all 12815
spec 80 12107 1841
spec 12816 240 12817
spec 12811 1 12818
subst 12739 12741 12240 12808 12819
refl 12736
law 12821
subst 12738 12731 12240 12820 12822
+ 1 12733
= 12734 12824
refl 12732
law 12826
subst 12825 55 1 8682 12827
subst 12735 12736 12241 12823 12828
* 12237 1
+ 55 12809
= 12830 12831
spec 12446 12232 12447
spec 12832 1 12833
subst 12730 12732 12241 12829 12834
= 12099 64
subst 12836 11040 12233 12480 12102
subst 12727 12728 12241 12835 12837
refl 12724
law 12839
subst 12726 11848 12241 12838 12840
+ 1 12099
= 12105 12842
= 12096 1
= 12096 6741
= 12095 1
= 12095 70
refl 12089
law 12848
subst 12847 11040 12233 12480 12849
subst 12846 12267 12120 12313 12850
refl 12090
law 12852
subst 12845 12089 12120 12851 12853
subst 12844 12149 12113 12187 12854
+ 12090 11848
refl 12856
law 12857
subst 12843 12090 12113 12855 12858
subst 12106 12724 12496 12841 12859
subst 12106 12496 12116 12723 12860
subst 12106 12116 12083 12495 12861
subst 12098 11848 17 12104 12862
subst 12088 12090 377 12094 12863
mp 12084 12085 12864
intro 12865
mp 12081 1841 12866
intro 12867
gen 12868
mp 12076 1841 12869
intro 12870
dne 12871
mp 12073 1841 12872
intro 12873
gen 12874
mp 332 12069 12875
intro 12876
dne 12877
mp 828 12063 12878
intro 12879
intro 12880
intro 12881
gen 12882
gen 12883
gen 12884
gen 12885
gen 12886
mp 838 12056 12887
intro 12888
* 142 127
+ 12890 17
* 598 12891
+ 127 12892
= 12893 1
* 1 3377
* 17 127
* 1 12896
* 127 127
* 17 12898
* 1 12899
+ 17 12896
+ 5 12901
+ 12900 12902
+ 12897 12903
+ 12895 12904
+ 64 12905
* 5 12891
+ 12907 127
* 12908 238
+ 12909 17
= 1 12910
= 12910 1
+ 12900 12901
+ 12897 12913
+ 12895 12914
+ 64 12915
+ 12916 5
* 5 17
* 5 2518
* 5 8683
* 142 142
* 127 12921
* 5 12922
+ 127 8683
+ 12923 12924
+ 12920 12925
+ 12919 12926
+ 12918 12927
+ 12928 17
= 12929 1
+ 12915 5
+ 64 12931
+ 12927 17
+ 12918 12933
+ 12918 1
= 12934 12935
= 12933 1
+ 12914 5
+ 12895 12938
+ 12926 17
+ 12919 12940
+ 12919 1
= 12941 12942
= 12940 1
+ 12913 5
+ 12897 12945
+ 12925 17
+ 12920 12947
+ 12920 1
= 12948 12949
= 12947 1
+ 12901 5
+ 12900 12952
+ 12924 17
+ 12923 12954
+ 12923 1
= 12955 12956
= 12954 1
+ 5 12896
+ 17 12959
+ 127 25
+ 17 128
= 12961 12962
spec 6429 5 6430
spec 12963 12896 12964
+ 12896 5
+ 17 12966
+ 8683 17
+ 127 12968
= 12969 128
+ 8683 1
+ 1 8683
= 12971 12972
spec 15 12896 1841
spec 12973 5 12974
refl 12967
law 12976
subst 12970 12966 12959 12975 12977
+ 12924 1
+ 127 12971
= 12979 12980
spec 6451 12896 6452
spec 12981 5 12982
subst 12958 12967 12960 12978 12983
subst 12958 12960 12902 12965 12984
refl 12953
law 12986
subst 12957 12952 12902 12985 12987
+ 12925 1
+ 12923 12979
= 12989 12990
* 240 240
* 142 12992
* 17 12993
+ 12994 5
+ 12995 1
+ 12994 8
= 12996 12997
all 12998
spec 23 12900 1841
spec 12999 12901 13000
spec 12991 5 13001
subst 12951 12953 12903 12988 13002
refl 12946
law 13004
subst 12950 12945 12903 13003 13005
+ 12926 1
+ 12920 12989
= 13007 13008
* 17 12107
+ 13010 5
+ 13011 1
+ 13010 8
= 13012 13013
all 13014
spec 23 12897 1841
spec 13015 12913 13016
spec 13009 5 13017
subst 12944 12946 12904 13006 13018
refl 12939
law 13020
subst 12943 12938 12904 13019 13021
+ 12927 1
+ 12919 13007
= 13023 13024
* 17 1011
+ 13026 5
+ 13027 1
+ 13026 8
= 13028 13029
all 13030
spec 23 12895 1841
spec 13031 12914 13032
spec 13025 5 13033
subst 12937 12939 12905 13022 13034
refl 12932
law 13036
subst 12936 12931 12905 13035 13037
+ 12928 1
+ 12918 13023
= 13039 13040
+ 12966 1
+ 12896 8
= 13042 13043
all 13044
spec 23 64 1841
spec 13045 12915 13046
spec 13041 5 13047
subst 12930 12932 12906 13038 13048
= 12910 42
= 12909 1
+ 12897 17
+ 64 13052
* 13053 6485
+ 12920 127
+ 12918 13055
* 13056 6421
= 13057 1
+ 64 12895
+ 13059 12914
+ 12918 12919
+ 13061 1
+ 12918 12942
= 13062 13063
spec 13045 12895 13046
spec 13064 12914 13065
* 64 6485
* 13052 6485
+ 13067 13068
* 12918 6421
* 13055 6421
+ 13070 13071
= 13072 1
+ 13059 13068
+ 13061 13071
= 13075 13062
= 13071 1
+ 12897 12900
+ 13078 12901
+ 12920 12923
+ 13080 1
+ 12920 12956
= 13081 13082
spec 13015 12900 13016
spec 13083 12901 13084
* 12897 6485
* 17 6485
+ 13086 13087
* 12920 6421
* 127 6421
+ 13089 13090
= 13091 1
+ 13078 13087
+ 13080 13090
= 13094 13081
= 13090 1
+ 12280 12896
* 127 51
+ 13098 8683
= 13099 12972
spec 53 17 1841
refl 13097
law 13102
subst 13100 12280 17 13101 13103
* 127 430
+ 13098 663
= 13105 13106
* 142 8
+ 5474 12768
= 13108 13109
all 13110
spec 74 17 1841
spec 13111 51 13112
spec 13107 127 13113
subst 13096 13097 12901 13104 13114
refl 13093
law 13116
subst 13095 13087 12901 13115 13117
+ 1 13090
= 13091 13119
= 13089 1
* 12897 51
* 12897 127
+ 13122 13123
* 12920 51
* 12920 142
+ 13125 13126
= 13127 1
+ 12897 13123
+ 12920 13126
= 13130 12949
= 13126 1
* 12896 127
* 1 13133
* 8683 142
* 5 13135
= 13136 59
* 8683 1
* 127 12768
= 13138 13139
* 5474 1
* 142 59
= 13141 13142
all 13143
spec 86 17 1841
spec 13144 127 13145
spec 13140 127 13146
refl 13134
law 13148
subst 13137 13133 12899 13147 13149
* 12920 1
* 5 13138
= 13151 13152
spec 85 12896 12765
spec 13153 127 13154
subst 13132 13134 12900 13150 13155
refl 13129
law 13157
subst 13131 13123 12900 13156 13158
+ 1 13126
= 13127 13160
spec 53 12897 1841
refl 13124
law 13163
subst 13161 13122 12897 13162 13164
subst 13128 13129 13078 13159 13165
* 12920 430
+ 13125 13151
= 13167 13168
* 13010 8
* 13010 5
* 13010 1
+ 13171 13172
= 13170 13173
all 13174
spec 74 12897 1841
spec 13175 51 13176
spec 13169 127 13177
subst 13121 13124 13078 13166 13178
refl 13088
law 13180
subst 13120 13086 13078 13179 13181
subst 13092 13093 13079 13118 13182
* 13055 1
+ 13151 663
= 13184 13185
* 13011 1
+ 13172 59
= 13187 13188
all 13189
spec 80 12897 1841
spec 13190 17 13191
spec 13186 6485 13192
subst 13077 13088 13079 13183 13193
subst 13077 13079 12914 13085 13194
refl 13074
law 13196
subst 13076 13068 12914 13195 13197
+ 1 13071
= 13072 13199
= 13070 1
* 64 51
* 64 127
+ 13202 13203
* 12918 51
* 12918 142
+ 13205 13206
= 13207 1
+ 64 13203
+ 12918 13206
= 13210 12935
* 12918 1
* 5 70
= 13212 13213
spec 85 5 12765
spec 13214 127 13215
refl 13209
law 13217
subst 13211 13203 12895 13216 13218
+ 1 13206
= 13207 13220
spec 53 64 1841
refl 13204
law 13223
subst 13221 13202 64 13222 13224
subst 13208 13209 13059 13219 13225
* 12918 430
+ 13205 13212
= 13227 13228
* 12896 8
* 12896 5
* 12896 1
+ 13231 13232
= 13230 13233
all 13234
spec 74 64 1841
spec 13235 51 13236
spec 13229 127 13237
subst 13201 13204 13059 13226 13238
refl 13069
law 13240
subst 13200 13067 13059 13239 13241
subst 13073 13074 13060 13198 13242
* 13056 1
+ 13212 13184
= 13244 13245
* 12966 1
+ 13232 59
= 13247 13248
all 13249
spec 80 64 1841
spec 13250 13052 13251
spec 13246 6485 13252
subst 13058 13069 13060 13243 13253
subst 13058 13060 12916 13066 13254
* 13053 261
* 13056 238
= 13257 13244
= 238 1
= 1 6433
= 6433 1
= 12458 208
add0 127
law 13263
refl 6517
law 13265
subst 13262 6516 127 13264 13266
addS 127 0
law 13268
subst 13261 6517 261 13267 13269
refl 6512
law 13271
subst 13260 6512 261 13270 13272
subst 13259 6512 6485 6774 13273
refl 13256
law 13275
subst 13258 261 6485 13274 13276
* 1 238
= 12909 13278
= 12908 1
+ 64 12897
+ 13281 17
+ 12918 12920
+ 13283 1
+ 12918 12949
= 13284 13285
spec 13045 12897 13046
spec 13286 17 13287
= 12908 6508
= 12907 1
* 1 12959
* 5 25
+ 12918 59
= 13292 13293
spec 73 5 12331
spec 13294 12896 13295
= 12907 59
= 12891 1
= 12891 42
= 12768 12760
spec 66 127 1841
spec 13300 17 13301
refl 807
law 13303
subst 13299 717 12896 13302 13304
subst 13298 12966 12959 12975 13305
refl 810
law 13307
subst 13297 807 12959 13306 13308
subst 13290 13291 13281 13296 13309
refl 811
law 13311
subst 13289 810 13281 13310 13312
subst 13280 13282 13053 13288 13313
refl 812
law 13315
subst 13279 811 13053 13314 13316
subst 13051 13256 13054 13277 13317
subst 13051 13054 12916 13255 13318
refl 813
law 13320
subst 13050 812 12916 13319 13321
subst 12912 12917 12906 13049 13322
subst 12911 813 12906 13323 13321
+ 12900 12959
+ 12897 13325
+ 12895 13326
+ 64 13327
+ 17 13328
+ 17 8683
+ 12923 13330
+ 12920 13331
+ 12919 13332
+ 12918 13333
+ 127 13334
= 13335 1
+ 17 13327
+ 64 13337
+ 127 13333
+ 12918 13339
= 13340 12935
= 13339 1
+ 17 13326
+ 12895 13343
+ 127 13332
+ 12919 13345
= 13346 12942
= 13345 1
+ 17 13325
+ 12897 13349
+ 127 13331
+ 12920 13351
= 13352 12949
= 13351 1
+ 12900 12960
+ 127 13330
+ 12923 13356
= 13357 12956
refl 13355
law 13359
subst 13358 12960 12902 12965 13360
+ 127 12956
+ 12923 128
= 13362 13363
spec 6429 12900 6430
spec 13364 12959 13365
subst 13354 13355 12903 13361 13366
refl 13350
law 13368
subst 13353 13349 12903 13367 13369
+ 127 12949
+ 12920 128
= 13371 13372
spec 6429 12897 6430
spec 13373 13325 13374
subst 13348 13350 12904 13370 13375
refl 13344
law 13377
subst 13347 13343 12904 13376 13378
+ 127 12942
+ 12919 128
= 13380 13381
spec 6429 12895 6430
spec 13382 13326 13383
subst 13342 13344 12905 13379 13384
refl 13338
law 13386
subst 13341 13337 12905 13385 13387
+ 127 12935
+ 12918 128
= 13389 13390
spec 6429 64 6430
spec 13391 13327 13392
subst 13336 13338 12906 13388 13393
= 12893 128
= 12892 1
+ 1 563
+ 51 13397
* 13398 12959
* 5 142
+ 5 13400
+ 51 13401
* 13402 13330
= 13403 1
+ 12895 13078
+ 64 13405
+ 12959 13406
+ 12919 13080
+ 12918 13408
+ 13330 13409
= 13410 1
+ 12900 12896
+ 12897 13412
+ 12895 13413
+ 64 13414
+ 5 13415
+ 12923 8683
+ 12920 13417
+ 12919 13418
+ 12918 13419
+ 17 13420
= 13421 1
+ 5 13414
+ 64 13423
+ 17 13419
+ 12918 13425
= 13426 12935
= 13425 1
+ 5 13413
+ 12895 13429
+ 17 13418
+ 12919 13431
= 13432 12942
= 13431 1
+ 5 13412
+ 12897 13435
+ 17 13417
+ 12920 13437
= 13438 12949
+ 17 12956
+ 12923 25
= 13440 13441
spec 12527 12900 12528
spec 13442 12896 13443
refl 13436
law 13445
subst 13439 13435 13325 13444 13446
+ 17 12949
+ 12920 25
= 13448 13449
spec 12527 12897 12528
spec 13450 13412 13451
subst 13434 13436 13326 13447 13452
refl 13430
law 13454
subst 13433 13429 13326 13453 13455
+ 17 12942
+ 12919 25
= 13457 13458
spec 12527 12895 12528
spec 13459 13413 13460
subst 13428 13430 13327 13456 13461
refl 13424
law 13463
subst 13427 13423 13327 13462 13464
+ 17 12935
+ 12918 25
= 13466 13467
spec 12527 64 12528
spec 13468 13414 13469
subst 13422 13424 13328 13465 13470
+ 12896 13406
+ 5 13472
+ 8683 13409
+ 17 13474
= 13475 25
= 13474 1
+ 12896 13405
+ 64 13478
+ 8683 13408
+ 12918 13480
= 13481 12935
= 13480 1
+ 12896 13078
+ 12895 13484
+ 8683 13080
+ 12919 13486
= 13487 12942
= 13486 1
+ 12896 12900
+ 12897 13490
+ 8683 12923
+ 12920 13492
= 13493 12949
spec 12973 12900 12974
refl 13491
law 13496
subst 13494 13490 13412 13495 13497
+ 8683 12949
+ 12920 12971
= 13499 13500
+ 12107 8
+ 12107 1
+ 5 13503
= 13502 13504
all 13505
spec 34 12896 1841
spec 13506 12897 13507
spec 13501 12900 13508
subst 13489 13491 13413 13498 13509
refl 13485
law 13511
subst 13488 13484 13413 13510 13512
+ 8683 12942
+ 12919 12971
= 13514 13515
spec 13506 12895 13507
spec 13516 13078 13517
subst 13483 13485 13414 13513 13518
refl 13479
law 13520
subst 13482 13478 13414 13519 13521
+ 8683 12935
+ 12918 12971
= 13523 13524
spec 13506 64 13507
spec 13525 13405 13526
subst 13477 13479 13415 13522 13527
refl 13473
law 13529
subst 13476 13472 13415 13528 13530
+ 13330 1
+ 17 12971
= 13532 13533
spec 12183 12896 12184
spec 13534 13406 13535
subst 13411 13473 13416 13531 13536
subst 13411 13416 13328 13471 13537
* 51 12959
* 13397 12959
+ 13539 13540
* 51 13330
* 13401 13330
+ 13542 13543
= 13544 1
+ 12959 13540
+ 13330 13543
= 13547 13532
= 13543 1
+ 12895 12900
+ 13281 13550
+ 12919 12923
+ 13283 13552
= 13553 1
+ 12897 13550
+ 64 13555
+ 12920 13552
+ 12918 13557
= 13558 12935
+ 12920 12942
+ 12919 12949
= 13560 13561
+ 13010 1
+ 5 13563
= 13013 13564
all 13565
spec 34 12897 1841
spec 13566 12895 13567
spec 13562 12900 13568
refl 13556
law 13570
subst 13559 13555 13405 13569 13571
spec 13286 13550 13287
subst 13554 13556 13406 13572 13573
* 563 12959
+ 13291 13575
* 5 13330
* 13400 13330
+ 13577 13578
= 13579 1
+ 13281 13575
+ 13283 13578
= 13582 13284
= 13578 1
* 563 5
* 563 12896
+ 13585 13586
* 13400 17
* 13400 8683
+ 13588 13589
= 13590 1
+ 12895 13586
+ 12919 13589
= 13593 12942
= 13589 1
* 127 12896
* 1 13596
* 142 8683
* 5 13598
= 13599 59
= 13598 1
* 717 127
* 12890 142
= 13603 12760
refl 13602
law 13605
subst 13604 717 12896 13302 13606
= 1 13603
* 12890 1
* 142 663
= 13609 13610
all 12781
spec 86 127 1841
spec 13612 17 13613
spec 13611 127 13614
subst 13608 13602 13596 13615 13606
subst 13601 13602 13133 13607 13616
subst 13601 13133 12899 13147 13617
refl 13597
law 13619
subst 13600 13596 12899 13618 13620
* 13400 1
* 5 12768
= 13622 13623
spec 85 127 12765
spec 13624 12896 13625
subst 13595 13597 12900 13621 13626
refl 13592
law 13628
subst 13594 13586 12900 13627 13629
+ 1 13589
= 13590 13631
= 13588 1
* 1 163
* 5 161
= 13635 59
spec 13300 5 13301
refl 13634
law 13638
subst 13636 163 3377 13637 13639
spec 13624 5 13625
subst 13633 13634 12895 13640 13641
refl 13587
law 13643
subst 13632 13585 12895 13642 13644
subst 13591 13592 13550 13630 13645
* 13400 25
+ 13588 13622
= 13647 13648
* 17 240
* 13650 8
* 13650 5
* 13650 1
+ 13652 13653
= 13651 13654
all 13655
spec 74 563 1841
spec 13656 5 13657
spec 13649 12896 13658
subst 13584 13587 13550 13646 13659
refl 13581
law 13661
subst 13583 13575 13550 13660 13662
+ 1 13578
= 13579 13664
refl 13576
law 13666
subst 13665 13291 13281 13296 13667
subst 13580 13581 13551 13663 13668
* 13401 1
+ 59 13622
= 13670 13671
spec 79 563 12357
spec 13672 12959 13673
subst 13549 13576 13551 13669 13674
subst 13549 13551 13406 13574 13675
refl 13546
law 13677
subst 13548 13540 13406 13676 13678
+ 1 13543
= 13544 13680
= 13542 1
* 51 12896
+ 358 13683
* 51 8683
+ 7536 13685
= 13686 1
+ 5 13683
+ 17 13685
= 13689 25
spec 56 12896 1841
refl 13688
law 13692
subst 13690 13683 12896 13691 13693
+ 1 13685
= 13686 13695
spec 56 5 1841
refl 13684
law 13698
subst 13696 358 5 13697 13699
subst 13687 13688 12959 13694 13700
* 51 25
+ 7536 55
= 13702 13703
* 51 8
+ 358 55
= 13705 13706
all 13707
spec 74 51 1841
spec 13708 5 13709
spec 13704 12896 13710
subst 13682 13684 12959 13701 13711
refl 13541
law 13713
subst 13681 13539 12959 13712 13714
subst 13545 13546 13407 13679 13715
* 13402 1
+ 55 13670
= 13717 13718
spec 12446 13397 12447
spec 13719 12959 13720
subst 13404 13541 13407 13716 13721
subst 13404 13407 13328 13538 13722
* 13398 807
* 13402 12891
= 13725 13717
refl 13724
law 13727
subst 13726 807 12959 13306 13728
* 1 12891
= 12892 13730
= 598 1
+ 13397 51
+ 13401 51
= 13734 1
+ 51 563
+ 1 13736
+ 5 430
+ 51 8
= 13738 13739
spec 34 1 1841
spec 33 51 13741
spec 13740 563 13742
+ 563 51
+ 1 13744
+ 13400 51
+ 5 13746
= 13747 8
+ 13400 1
+ 1 13400
= 13749 13750
spec 15 563 1841
spec 13751 51 13752
refl 13745
law 13754
subst 13748 13744 13736 13753 13755
+ 13401 1
+ 5 13749
= 13757 13758
spec 22 563 12226
spec 13759 51 13760
subst 13735 13745 13737 13756 13761
subst 13735 13737 13398 13743 13762
s 13397
= 1 13734
+ 13397 0
s 13766
+ 13401 0
s 13768
= 13769 208
add0 13397
law 13771
refl 13767
law 13773
subst 13770 13766 13397 13772 13774
addS 13397 0
law 13776
subst 13735 13767 13764 13775 13777
refl 13733
law 13779
subst 13765 13733 13764 13778 13780
= 598 208
= 246 1
* 6485 1
* 6421 5
= 13785 1
+ 55 663
+ 358 5474
= 13788 1
+ 1 663
+ 5 5474
= 13791 8
spec 13300 1 13301
refl 13790
law 13794
subst 13792 663 563 13793 13795
+ 1 5474
= 13788 13797
refl 13787
law 13799
subst 13798 55 1 8682 13800
subst 13789 13790 13397 13796 13801
* 6421 1
+ 55 12768
= 13803 13804
spec 12446 127 12447
spec 13805 1 13806
subst 13786 13787 13397 13802 13807
= 246 64
refl 266
law 13810
subst 13809 261 6485 13274 13811
subst 13783 13784 13397 13808 13812
refl 806
law 13814
subst 13782 266 13397 13813 13815
subst 13732 13764 13733 13781 13816
subst 13732 13733 13398 13763 13817
refl 808
law 13819
subst 13731 806 13398 13818 13820
subst 13396 13724 13399 13729 13821
subst 13396 13399 13328 13723 13822
refl 809
law 13824
subst 13395 808 13328 13823 13825
subst 12894 13329 12906 13394 13826
subst 12894 12906 813 13324 13827
gen 13828
gen 13829
gen 13830
gen 13831
mp 818 12889 13832
intro 13833
imp 787 11638
all 13835
imp 13836 89
all 13837
imp 13838 89
imp 219 13839
all 13840
spec 13840 1 1841
spec 107 1 1841
mp 107 13842 13843
intro 13844
imp 278 11638
all 13846
imp 13847 89
all 13848
imp 13849 89
imp 234 13850
imp 13840 13851
all 13852
= 7 0
imp 13854 89
all 13855
imp 13856 89
imp 13857 796
all 13858
imp 13859 89
all 13860
imp 13861 89
imp 112 13862
ind 13840
* 6 127
s 13865
* 13866 1
* 294 0
s 13868
= 13867 13869
imp 13870 89
all 13871
imp 13872 89
imp 13857 13873
all 13874
spec 13860 0 1841
spec 196 1 1841
imp 112 201
imp 376 13878
spec 6684 0 6685
spec 13879 1 13880
mp 13857 13881 1841
mp 112 13882 5483
mp 195 13877 13883
intro 13884
dne 13885
intro 13886
gen 13887
mp 13875 13876 13888
intro 13889
intro 13890
mp 13863 13864 13891
spec 11574 5 11575
mp 117 13893 6661
mp 234 13894 1841
mp 219 1841 13895
= 7 238
imp 13897 89
all 13898
imp 13899 89
* 11067 17
s 13901
= 11648 13902
imp 13903 89
all 13904
imp 13905 89
imp 13900 13906
all 13907
imp 13908 89
all 13909
imp 13910 89
* 748 5
= 13912 11849
imp 13913 89
all 13914
imp 13915 89
imp 13916 89
all 13917
= 128 127
imp 13919 89
all 13920
imp 13921 89
* 862 5
= 13923 11861
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
all 13928
imp 13929 89
imp 11629 13930
imp 6577 13931
imp 11065 13932
imp 2320 13933
imp 10662 1062
imp 582 13935
all 13936
* 939 5
s 11887
= 13938 13939
imp 13940 89
all 13941
imp 13942 89
imp 13943 89
all 13944
imp 13945 89
imp 234 13946
imp 11184 13947
imp 13937 13948
imp 2179 13949
all 13950
imp 732 1119
imp 582 13952
all 13953
* 971 5
* 10380 1
s 13956
= 13955 13957
imp 13958 89
all 13959
imp 13960 89
imp 13961 89
all 13962
imp 13963 89
imp 234 13964
imp 743 13965
imp 13954 13966
imp 2999 13967
all 13968
all 13969
spec 764 127 1841
spec 13970 17 13971
spec 13951 17 13972
spec 13934 5 13973
mp 728 13974 1841
mp 739 13975 1841
spec 107 17 1841
mp 13922 13976 13977
mp 993 13978 1841
= 7 241
imp 13980 89
all 13981
imp 13982 89
* 11992 17
s 13984
= 12024 13985
imp 13986 89
all 13987
imp 13988 89
imp 13983 13989
all 13990
imp 13991 89
all 13992
imp 13993 89
= 7 459
imp 13995 89
all 13996
imp 13997 89
* 11327 1
* 11358 17
s 14000
= 13999 14001
imp 14002 89
all 14003
imp 14004 89
imp 13998 14005
all 14006
imp 14007 89
all 14008
imp 14009 89
* 142 13985
+ 14011 17
* 11992 14012
s 14013
= 12024 14014
imp 14015 89
all 14016
imp 14017 89
imp 13983 14018
all 14019
* 17 11849
+ 14021 1
spec 14008 14022 1841
* 971 1
= 14024 5
imp 14025 89
all 14026
imp 14027 89
s 12099
* 11702 14029
* 127 14029
+ 14031 5
* 11067 14032
s 14033
= 1 14014
* 11992 1
s 14036
* 142 14037
+ 14038 1
* 11992 14039
s 14040
* 11994 14037
= 14041 14042
* 11358 1
s 14044
* 5 14045
+ 14046 1
* 11358 14047
s 14048
* 11358 5
s 14050
* 14051 14045
= 14049 14052
all 14053
spec 775 11067 1841
spec 14054 127 14055
spec 14043 5 14056
refl 14034
law 14058
subst 14035 14034 14030 14057 14059
= 1 142
imp 14061 89
* 11994 13985
= 12024 14063
imp 14064 89
all 14065
imp 14066 89
* 11358 240
s 14068
= 14024 14069
imp 14070 89
all 14071
imp 14072 89
* 14069 5
= 14024 14074
imp 14075 89
all 14076
imp 14077 89
imp 14073 14078
= 11944 17
imp 14080 89
all 14081
imp 14082 89
= 11944 69
imp 14084 89
all 14085
imp 14086 89
imp 14083 14087
all 14088
* 208 377
s 14090
spec 674 14091 1841
spec 14089 11702 14092
spec 14079 14029 14093
= 7 240
imp 14095 89
all 14096
imp 14097 89
= 13999 14069
imp 14099 89
all 14100
imp 14101 89
imp 12021 14102
spec 14103 1 1841
spec 225 1 1841
spec 224 142 14105
spec 677 1 1841
spec 676 142 14107
mp 13983 14108 1841
mp 10526 14106 14109
mp 14062 14110 1841
mp 14098 14104 14111
mp 12028 14094 14112
mp 14067 1841 14113
intro 14114
* 11358 127
s 14116
* 14069 14117
= 13999 14118
imp 14119 89
all 14120
imp 14121 89
subst 1409 1 142 1841 4314
* 459 516
s 14124
* 14125 1
= 14126 5
imp 14127 89
all 14128
imp 14129 89
* 14029 11702
= 1 14063
* 11994 1
* 1 11994
= 14133 14134
spec 66 11702 1841
spec 14135 14029 14136
refl 14030
law 14138
subst 14132 14030 14131 14137 14139
* 10350 1
= 14141 13985
imp 14142 89
all 14143
imp 14144 89
= 14126 14117
imp 14146 89
all 14147
imp 14148 89
* 14117 5
= 14126 14150
imp 14151 89
all 14152
imp 14153 89
imp 14149 14154
* 1371 976
s 14156
* 14157 1
= 14158 17
imp 14159 89
all 14160
imp 14161 89
= 14158 69
imp 14163 89
all 14164
imp 14165 89
imp 14162 14166
all 14167
spec 674 10321 1841
spec 14168 14029 14169
spec 14155 11702 14170
* 10321 17
= 14172 14029
spec 14143 17 1841
mp 14173 14174 1841
intro 14175
mp 14145 14171 14176
subst 14130 14131 14030 14140 14177
subst 14122 142 1 14123 14178
mp 14067 1841 14179
intro 14180
mp 14062 14115 14181
intro 14182
dne 14183
subst 14028 14030 14034 14060 14184
intro 14185
gen 14186
mp 14020 14023 14187
intro 14188
mp 14010 1841 14189
intro 14190
gen 14191
mp 13915 1841 14192
intro 14193
dne 14194
mp 13994 1841 14195
intro 14196
gen 14197
mp 13918 13979 14198
intro 14199
dne 14200
mp 13911 1841 14201
intro 14202
gen 14203
mp 13838 13896 14204
intro 14205
dne 14206
intro 14207
intro 14208
gen 14209
mp 13853 13892 14210
mp 13841 13845 14211
intro 14212
intro 14213
gen 14214
gen 14215
mp 805 13834 14216
intro 14217
s 163
* 17 14219
+ 14220 5
* 127 14221
s 14222
= 14223 1
* 17 17
* 5 14225
* 1 14226
+ 2516 12918
+ 14227 14228
+ 51 14229
s 717
* 14231 14219
= 1 14232
= 14232 1
+ 51 12918
+ 51 2516
* 14235 14236
+ 51 12896
+ 51 3377
* 14238 14239
= 14240 1
+ 14227 12918
+ 14236 14242
* 5 12899
+ 14244 12896
+ 14239 14245
= 14246 1
+ 2516 14242
+ 51 14248
+ 3377 14245
+ 51 14250
= 14251 430
+ 14244 1
+ 3377 14253
+ 3377 1
+ 14244 14255
= 14254 14256
+ 2518 8
+ 2518 1
+ 5 14259
= 14258 14260
all 14261
spec 34 2516 1841
spec 14262 14227 14263
spec 14257 12918 14264
refl 14249
law 14266
subst 14252 14248 14229 14265 14267
+ 14239 1
+ 51 14255
= 14269 14270
+ 12442 1
= 14272 13739
all 14273
spec 23 51 1841
spec 14274 2516 14275
spec 14271 14242 14276
subst 14247 14249 14230 14268 14277
* 51 14236
* 12918 14236
+ 14279 14280
* 51 14239
* 12896 14239
+ 14282 14283
= 14284 1
+ 14236 14280
+ 14239 14283
= 14287 14269
= 14283 1
+ 12918 14227
+ 12896 1
+ 1 12896
= 14291 14292
spec 15 12918 1841
spec 14293 14227 14294
* 12918 2516
+ 13205 14296
* 12896 51
* 12896 3377
+ 14298 14299
= 14300 1
+ 12918 14296
+ 12896 14299
= 14303 14291
= 14299 1
* 1 14225
* 5 14306
* 5 12898
* 17 14308
= 14309 1
* 64 14225
spec 13214 14225 13215
* 59 14225
* 69 12898
* 1 12898
= 14314 14315
= 70 2516
spec 66 5 1841
spec 14317 1 14318
refl 14313
law 14320
subst 14316 59 64 14319 14321
= 1 14314
* 163 1
* 127 59
= 14324 14325
all 14326
spec 86 5 1841
spec 14327 1 14328
spec 84 14225 14329
subst 14323 14313 14307 14330 14321
subst 14310 14313 14311 14322 14331
subst 14310 14311 14227 14312 14332
* 17 2516
* 5 14334
* 127 3377
* 17 14336
= 14337 70
= 14336 1
* 2516 17
* 3377 1
* 5 663
= 14341 14342
spec 85 17 12765
spec 14343 17 14344
* 70 17
* 163 127
= 14347 563
= 663 563
spec 66 17 1841
spec 14349 1 14350
refl 14346
law 14352
subst 14348 70 2516 14351 14353
= 1 14347
spec 13144 1 13145
spec 14326 17 14356
subst 14355 14346 14334 14357 14353
subst 14339 14346 14340 14354 14358
subst 14339 14340 14306 14345 14359
refl 14335
law 14361
subst 14338 14334 14306 14360 14362
* 17 663
= 13232 14364
spec 14327 17 14328
spec 14365 2516 14366
subst 14305 14335 14307 14363 14367
subst 14305 14307 14227 14333 14368
refl 14302
law 14370
subst 14304 14296 14227 14369 14371
+ 1 14299
= 14300 14373
spec 53 12918 1841
refl 14297
law 14376
subst 14374 13205 12918 14375 14377
subst 14301 14302 14290 14372 14378
* 12896 430
+ 14298 13232
= 14380 14381
* 8683 8
* 8683 5
+ 14384 13138
= 14383 14385
all 14386
spec 74 12918 1841
spec 14387 51 14388
spec 14382 2516 14389
subst 14289 14297 14290 14379 14390
subst 14289 14290 14242 14295 14391
refl 14286
law 14393
subst 14288 14280 14242 14392 14394
+ 1 14283
= 14284 14396
= 14282 1
* 51 51
* 51 2516
+ 14399 14400
* 51 3377
+ 14399 14402
= 14403 1
+ 51 14400
+ 51 14402
= 14406 430
spec 56 2516 1841
refl 14405
law 14409
subst 14407 14400 2516 14408 14410
+ 1 14402
= 14403 14412
spec 56 51 1841
refl 14401
law 14415
subst 14413 14399 51 14414 14416
subst 14404 14405 14236 14411 14417
* 51 430
+ 14399 55
= 14419 14420
spec 13708 51 13709
spec 14421 2516 14422
subst 14398 14401 14236 14418 14423
refl 14281
law 14425
subst 14397 14279 14236 14424 14426
subst 14285 14286 14243 14395 14427
* 14238 1
+ 55 13232
= 14429 14430
spec 12446 12918 12447
spec 14431 14236 14432
subst 14241 14281 14243 14428 14433
subst 14241 14243 14230 14278 14434
* 14235 766
* 14238 14219
= 14437 14429
= 14219 1
+ 2516 51
+ 1 3377
= 14255 14441
spec 15 2516 1841
spec 14442 51 14443
s 2516
+ 3377 51
= 1 14446
= 14446 1
+ 2516 0
s 14449
+ 3377 0
s 14451
= 14452 208
add0 2516
law 14454
refl 14450
law 14456
subst 14453 14449 2516 14455 14457
addS 2516 0
law 14459
subst 14448 14450 14445 14458 14460
refl 14440
law 14462
subst 14447 14440 14445 14461 14463
= 14219 208
refl 766
law 14466
subst 14465 70 2516 14351 14467
subst 14439 14445 14440 14464 14468
subst 14439 14440 14236 14444 14469
refl 14436
law 14471
subst 14438 766 14236 14470 14472
* 1 14219
= 14232 14474
= 14231 1
+ 12918 51
spec 14293 51 14294
s 12918
+ 12896 51
= 1 14480
= 14480 1
+ 12918 0
s 14483
+ 12896 0
s 14485
= 14486 208
add0 12918
law 14488
refl 14484
law 14490
subst 14487 14483 12918 14489 14491
addS 12918 0
law 14493
subst 14482 14484 14479 14492 14494
refl 14477
law 14496
subst 14481 14477 14479 14495 14497
= 14231 208
spec 14349 5 14350
refl 771
law 14501
subst 14499 69 12918 14500 14502
subst 14476 14479 14477 14498 14503
subst 14476 14477 14235 14478 14504
refl 772
law 14506
subst 14475 771 14235 14505 14507
subst 14234 14436 14237 14473 14508
subst 14234 14237 14230 14435 14509
subst 14233 772 14230 14510 14507
+ 14229 51
+ 3377 12896
+ 14244 14513
+ 14514 51
= 14515 1
+ 51 14228
+ 14227 14517
+ 14244 430
+ 51 14253
= 14519 14520
* 17 12922
+ 14522 8
+ 14522 1
+ 5 14524
= 14523 14525
all 14526
spec 34 14227 1841
spec 14527 51 14528
spec 14521 14228 14529
+ 14228 51
+ 14227 14531
+ 14513 51
+ 14244 14533
= 14534 14253
= 14533 1
+ 2516 14235
+ 3377 430
= 14538 14270
spec 14262 51 14263
spec 14539 12918 14540
+ 2516 14477
+ 3377 14480
= 14543 14255
refl 14542
law 14545
subst 14544 14477 14235 14478 14546
+ 14513 1
+ 3377 14291
= 14548 14549
+ 2518 5
+ 14551 1
= 14552 14258
all 14553
spec 23 2516 1841
spec 14554 12918 14555
spec 14550 51 14556
subst 14536 14542 14537 14547 14557
subst 14536 14537 14517 14541 14558
refl 14532
law 14560
subst 14535 14531 14517 14559 14561
+ 14514 1
+ 14244 14548
= 14563 14564
+ 14522 5
+ 14566 1
= 14567 14523
all 14568
spec 23 14227 1841
spec 14569 14228 14570
spec 14565 51 14571
subst 14516 14532 14518 14562 14572
subst 14516 14518 14230 14530 14573
s 14229
= 1 14515
+ 14229 0
s 14577
+ 14514 0
s 14579
= 14580 208
add0 14229
law 14582
refl 14578
law 14584
subst 14581 14577 14229 14583 14585
addS 14229 0
law 14587
subst 14516 14578 14575 14586 14588
refl 14512
law 14590
subst 14576 14512 14575 14589 14591
= 14223 208
= 14222 1
* 1 12918
+ 14595 5
+ 1 14596
* 17 14597
* 5 12896
+ 14599 17
+ 5 14600
* 127 14601
= 14602 1
* 17 14596
+ 70 14604
* 127 14600
+ 163 14606
= 14607 1
+ 2516 14604
+ 3377 14606
= 14610 14255
= 14606 1
* 17 14595
+ 14613 69
* 127 14599
+ 14615 717
= 14616 1
+ 14227 69
+ 14244 717
= 14619 14253
refl 14618
law 14621
subst 14620 69 12918 14500 14622
+ 1 717
= 14616 14624
= 14615 1
* 17 12918
* 1 14627
* 5 13596
= 14629 59
= 13596 1
* 12918 17
spec 14365 17 14366
* 69 17
= 13602 563
refl 14634
law 14636
subst 14635 69 12918 14500 14637
= 1 13602
* 717 1
* 127 70
= 14640 14641
spec 13144 5 13145
spec 14642 17 14643
subst 14639 14634 14627 14644 14637
subst 14631 14634 14632 14638 14645
subst 14631 14632 14226 14633 14646
refl 14628
law 14648
subst 14630 14627 14226 14647 14649
* 2516 12918
spec 14343 12918 14344
* 70 12918
* 163 12896
= 14654 12897
refl 14653
law 14656
subst 14655 70 2516 14351 14657
= 1 14654
spec 14326 12918 14356
subst 14659 14653 14613 14660 14657
subst 14626 14653 14651 14658 14661
subst 14626 14651 14628 14652 14662
subst 14626 14628 14227 14650 14663
refl 14614
law 14665
subst 14625 14613 14227 14664 14666
subst 14617 14618 14242 14623 14667
+ 14599 1
* 127 14669
+ 14615 663
= 14670 14671
spec 13111 14595 13112
spec 14672 5 14673
subst 14612 14614 14242 14668 14674
refl 14609
law 14676
subst 14611 14604 14242 14675 14677
+ 1 14606
= 14607 14679
refl 14605
law 14681
subst 14680 70 2516 14351 14682
subst 14608 14609 14248 14678 14683
spec 13111 1 13112
spec 12293 14596 14685
subst 14603 14605 14248 14684 14686
subst 14603 14248 14229 14265 14687
= 14222 663
= 14221 1
+ 14596 1
+ 14600 5
= 14692 1
+ 14595 13
+ 14599 8
+ 5 14669
= 14695 14696
* 17 8683
+ 14698 8
+ 14698 1
+ 5 14700
= 14699 14701
all 14702
spec 34 14595 1841
spec 14703 1 14704
spec 14697 5 14705
+ 14595 8
+ 14599 18
= 14708 14669
refl 14707
law 14710
subst 14709 8 13 12485 14711
+ 14600 1
+ 14599 25
= 14713 14714
+ 14698 5
+ 14716 1
= 14717 14699
all 14718
spec 23 14595 1841
spec 14719 5 14720
spec 14715 1 14721
subst 14693 14707 14694 14712 14722
subst 14693 14694 14597 14706 14723
= 14221 13
= 14220 1
* 5 14236
* 17 14239
= 14728 1
+ 5 14595
spec 11607 14595 11608
* 5 2516
+ 12277 14732
* 17 3377
+ 12280 14734
= 14735 1
+ 5 14732
+ 17 14734
= 14738 25
= 14734 1
* 64 17
spec 13214 17 13215
* 59 17
* 69 127
= 14744 563
refl 14743
law 14746
subst 14745 59 64 14319 14747
= 1 14744
spec 84 17 14329
subst 14749 14743 14732 14750 14747
subst 14740 14743 14741 14748 14751
subst 14740 14741 14595 14742 14752
refl 14737
law 14754
subst 14739 14732 14595 14753 14755
+ 1 14734
= 14735 14757
refl 14733
law 14759
subst 14758 12277 5 12303 14760
subst 14736 14737 14730 14756 14761
spec 12310 2516 12311
subst 14729 14733 14730 14762 14763
subst 14729 14730 14596 14731 14764
= 14220 70
refl 767
law 14767
subst 14766 766 14236 14470 14768
subst 14726 14727 14596 14765 14769
refl 768
law 14771
subst 14725 767 14596 14770 14772
subst 14690 14691 14597 14724 14773
refl 769
law 14775
subst 14689 768 14597 14774 14776
subst 14594 14598 14229 14688 14777
refl 770
law 14779
subst 14593 769 14229 14778 14780
subst 14224 14575 14512 14592 14781
subst 14224 14512 14230 14574 14782
subst 14224 14230 772 14511 14783
gen 14784
gen 14785
gen 14786
mp 776 14218 14787
intro 14788
* 7652 5
* 10321 1
s 14791
= 14790 14792
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
all 14797
imp 14798 89
= 58 240
imp 14800 89
all 14801
spec 11064 208 1841
spec 434 1 1841
mp 434 14803 14804
= 128 142
imp 14806 89
all 14807
imp 14808 89
imp 908 201
imp 10953 14810
spec 6684 17 6685
spec 14811 127 14812
+ 208 5
= 14814 17
spec 785 5 1841
+ 6 17
= 14817 1
+ 51 13
+ 183 5
= 1 14820
= 14820 1
+ 6483 5
= 14823 1
+ 51 18
= 14825 430
refl 13739
law 14827
subst 14826 8 13 12485 14828
+ 6483 1
+ 51 25
= 14830 14831
spec 14274 5 14275
spec 14832 1 14833
subst 14824 13739 14819 14829 14834
= 14820 13
+ 5 51
spec 11607 51 11608
= 1 6507
= 6507 1
s 6038
= 6515 208
refl 14841
law 14843
subst 14842 6038 5 6044 14844
addS 5 0
law 14846
subst 14840 14841 6 14845 14847
refl 14837
law 14849
subst 14839 14837 6 14848 14850
subst 9036 14837 12442 14838 14851
refl 7
law 14853
subst 14836 6 12442 14852 14854
subst 14822 14272 14819 14835 14855
subst 14821 7 14819 14856 14854
+ 430 5
spec 14274 1 14275
spec 14273 5 14859
= 14817 42
+ 1 51
spec 15 1 1841
spec 14 51 14863
= 1 14837
= 14837 1
s 8611
= 14841 208
add0 1
law 14869
refl 14867
law 14871
subst 14868 8611 1 14870 14872
addS 1 0
law 14874
subst 14866 14867 208 14873 14875
refl 14862
law 14877
subst 14865 14862 208 14876 14878
subst 6689 14862 430 14864 14879
refl 14814
law 14881
subst 14861 208 430 14880 14882
subst 14818 14858 14819 14860 14883
subst 14818 14819 7 14857 14884
subst 14818 7 17 1841 14885
mp 14815 14816 14886
intro 14887
mp 787 14813 14888
mp 14809 14889 1841
mp 11629 14805 14890
* 11205 5
s 14141
= 14892 14893
imp 14894 89
all 14895
imp 14896 89
imp 14897 89
all 14898
imp 14899 89
* 7652 1
* 7651 7651
* 7651 14902
s 14903
= 14901 14904
imp 14905 89
all 14906
= 430 7651
imp 14908 89
all 14909
imp 14910 89
spec 715 744 1841
= 430 246
imp 14913 89
all 14914
imp 14915 89
imp 582 14916
imp 11796 14917
spec 589 183 1841
spec 14918 240 14919
mp 11792 14920 11827
mp 2179 14921 1841
mp 14911 14912 14922
* 241 516
s 14924
* 14925 5
s 14126
= 14926 14927
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
all 14932
imp 14933 89
* 238 17
* 238 11204
* 14935 14936
+ 14937 5
* 11205 14938
= 14939 14893
imp 14940 89
all 14941
imp 14942 89
* 261 7651
* 3917 14944
+ 14945 1
spec 14932 14946 1841
* 7652 14946
* 10321 14945
s 14949
= 14948 14950
spec 14941 14945 1841
= 14939 1
* 7652 14945
+ 14954 14901
* 11205 14937
+ 14956 14892
= 14957 1
+ 14954 14904
* 11204 11204
* 11204 14960
s 14961
+ 14956 14962
= 14963 1
* 861 14945
s 14965
+ 14954 14966
* 10259 14937
s 14968
+ 14956 14969
= 14970 1
+ 7652 861
* 14972 14945
s 14973
+ 11205 10259
* 14975 14937
s 14976
* 1 14937
s 14978
= 14977 14979
= 1 10350
= 10350 1
+ 261 183
* 14983 377
s 14984
+ 238 261
* 14986 464
s 14987
= 14988 1
+ 7651 861
s 14990
= 1 14975
+ 11205 1
+ 11204 1
s 14994
= 14993 14995
spec 11 7651 1841
spec 14996 861 14997
refl 14972
law 14999
subst 14992 14972 14991 14998 15000
= 14988 208
* 14986 1
+ 249 266
= 15003 15004
+ 241 5
* 15006 1
* 241 1
+ 15008 59
= 15007 15009
all 15010
spec 80 261 1841
spec 15011 183 15012
spec 15005 377 15013
refl 14985
law 15015
subst 15002 14984 14990 15014 15016
subst 14989 14991 14972 15001 15017
* 1 464
s 15019
= 10350 15020
+ 261 17
s 15022
= 1 14986
addS 261 17
law 15025
refl 14983
law 15027
subst 15024 14983 15023 15026 15028
= 241 208
+ 238 127
= 1 15031
refl 15022
law 15033
subst 15032 15022 142 1841 15034
refl 238
law 15036
subst 15030 142 15022 15035 15037
subst 12454 15023 14983 15029 15038
refl 10321
law 15040
subst 15021 238 14983 15039 15041
subst 14982 14985 14972 15018 15042
subst 14981 10321 14972 15043 15041
refl 14974
law 15045
subst 14980 14972 10321 15044 15046
+ 14954 14965
s 15048
+ 14956 14968
s 15050
= 15051 208
= 1 14976
* 14975 1
* 11205 1
* 10259 1
+ 15055 15056
= 15054 15057
+ 14925 5
* 15059 1
* 14925 1
+ 15061 59
= 15060 15062
all 15063
spec 80 7652 1841
spec 15064 861 15065
spec 15058 14945 15066
refl 14973
law 15068
subst 15053 14973 15048 15067 15069
refl 15049
law 15071
subst 15052 15048 14973 15070 15072
addS 14954 14965
law 15074
subst 14971 15049 14974 15073 15075
subst 14971 14974 14950 15047 15076
+ 14956 208
= 14963 15078
= 1 14968
= 14968 1
* 183 3917
* 377 14944
* 15082 15083
* 464 14936
* 1 15085
= 15086 14961
* 261 14935
= 1 15088
= 15088 1
* 183 5
* 261 15091
* 261 17
* 238 15093
= 15094 249
refl 15092
law 15096
subst 15095 15091 377 1841 15097
+ 14599 3377
+ 12918 15099
+ 5 15100
= 1 15094
= 15094 1
+ 5 12918
* 6485 15104
* 6421 12901
= 15106 1
+ 15104 15099
+ 12901 1
+ 17 14291
= 15109 15110
spec 12183 12918 12184
spec 15111 15099 15112
* 51 15104
* 127 15104
+ 15114 15115
* 51 12901
* 142 12901
+ 15117 15118
= 15119 1
+ 15104 15115
+ 12901 15118
= 15122 15109
= 15118 1
+ 3377 14599
+ 1 2518
= 14259 15126
spec 15 3377 1841
spec 15127 14599 15128
* 127 12918
+ 163 15130
* 142 12896
+ 161 15132
= 15133 1
+ 3377 15130
+ 2518 15132
= 15136 14259
= 15132 1
* 5 717
* 17 12890
= 15140 70
refl 15139
law 15142
subst 15141 717 12896 13302 15143
* 3377 17
* 17 12768
= 3382 15146
spec 14327 127 14328
spec 15147 17 15148
* 163 17
* 161 127
= 15151 563
refl 15150
law 15153
subst 15152 163 3377 13637 15154
= 1 15151
* 161 1
* 142 70
= 15157 15158
spec 13612 5 13613
spec 15159 17 15160
subst 15156 15150 15130 15161 15154
subst 15138 15150 15145 15155 15162
subst 15138 15145 15139 15149 15163
subst 15138 15139 14599 15144 15164
refl 15135
law 15166
subst 15137 15130 14599 15165 15167
+ 1 15132
= 15133 15169
refl 15131
law 15171
subst 15170 163 3377 13637 15172
subst 15134 15135 15125 15168 15173
* 142 25
+ 161 12768
= 15175 15176
* 240 8
+ 1856 1858
= 15178 15179
all 15180
spec 74 127 1841
spec 15181 5 15182
spec 15177 12918 15183
subst 15124 15131 15125 15174 15184
subst 15124 15125 15099 15129 15185
refl 15121
law 15187
subst 15123 15115 15099 15186 15188
+ 1 15118
= 15119 15190
= 15117 1
* 51 12918
+ 358 15193
+ 7536 13683
= 15195 1
+ 5 15193
+ 17 13683
= 15198 25
spec 56 12918 1841
refl 15197
law 15201
subst 15199 15193 12918 15200 15202
+ 1 13683
= 15195 15204
refl 15194
law 15206
subst 15205 358 5 13697 15207
subst 15196 15197 15104 15203 15208
spec 13704 12918 13710
subst 15192 15194 15104 15209 15210
refl 15116
law 15212
subst 15191 15114 15104 15211 15213
subst 15120 15121 15108 15189 15214
spec 13805 15104 13806
subst 15107 15116 15108 15215 15216
subst 15107 15108 15101 15113 15217
* 6485 15091
* 6421 15093
= 15220 13803
= 15093 1
* 6483 5
* 6485 17
= 15224 1
+ 358 69
+ 7536 717
= 15227 1
+ 5 69
+ 17 717
= 15230 25
refl 15229
law 15232
subst 15231 69 12918 14500 15233
= 15227 14624
refl 15226
law 15236
subst 15235 358 5 13697 15237
subst 15228 15229 15104 15234 15238
= 13784 13787
spec 12446 17 12447
spec 15240 5 15241
subst 15225 15226 15104 15239 15242
= 15093 2516
refl 15091
law 15245
subst 15244 183 6483 6528 15246
subst 15222 15223 15104 15243 15247
refl 15219
law 15249
subst 15221 15091 15104 15248 15250
* 1 15093
= 15094 15252
subst 15253 261 6485 13274 15097
subst 15103 15219 15105 15251 15254
subst 15103 15105 15101 15218 15255
subst 15102 15092 15101 15256 15097
+ 5 3377
* 6483 15258
+ 17 2518
* 6485 15260
= 15261 1
+ 12918 14599
+ 15258 15263
+ 12896 14698
+ 15260 15265
= 15266 1
+ 3377 15263
+ 5 15268
+ 2518 15265
+ 17 15270
= 15271 25
= 15270 1
+ 12918 15125
+ 2518 14698
+ 12896 15275
= 15276 14291
refl 15274
law 15278
subst 15277 15125 15099 15129 15279
+ 2518 14291
+ 12896 14259
= 15281 15282
+ 1011 8
+ 5 3387
= 15284 15285
all 15286
spec 34 3377 1841
spec 15287 12918 15288
spec 15283 14599 15289
subst 15273 15274 15100 15280 15290
refl 15269
law 15292
subst 15272 15268 15100 15291 15293
+ 15260 1
+ 17 14259
= 15295 15296
spec 12183 3377 12184
spec 15297 15263 15298
subst 15267 15269 15101 15294 15299
* 51 15258
* 17 15258
+ 15301 15302
* 51 15260
* 127 15260
+ 15304 15305
= 15306 1
+ 15258 15302
+ 15260 15305
= 15309 15295
= 15305 1
+ 69 14734
* 127 2518
+ 717 15313
= 15314 1
+ 12918 14734
+ 12896 15313
= 15317 14291
= 15313 1
* 12918 127
spec 14365 127 14366
* 717 142
= 15322 12760
refl 14744
law 15324
subst 15323 69 12918 14500 15325
= 1 15322
spec 14642 127 14643
subst 15327 14744 14734 15328 15325
subst 15319 14744 15320 15326 15329
subst 15319 15320 14599 15321 15330
refl 15316
law 15332
subst 15318 14734 14599 15331 15333
+ 1 15313
= 15314 15335
refl 15312
law 15337
subst 15336 69 12918 14500 15338
subst 15315 15316 15263 15334 15339
* 127 25
+ 717 663
= 15341 15342
spec 13111 5 13112
spec 15343 3377 15344
subst 15311 15312 15263 15340 15345
refl 15308
law 15347
subst 15310 15302 15263 15346 15348
+ 1 15305
= 15306 15350
= 15304 1
+ 358 14402
* 51 2518
+ 7536 15354
= 15355 1
+ 5 14402
+ 17 15354
= 15358 25
spec 56 3377 1841
refl 15357
law 15361
subst 15359 14402 3377 15360 15362
+ 1 15354
= 15355 15364
refl 15353
law 15366
subst 15365 358 5 13697 15367
subst 15356 15357 15258 15363 15368
spec 13704 3377 13710
subst 15352 15353 15258 15369 15370
refl 15303
law 15372
subst 15351 15301 15258 15371 15373
subst 15307 15308 15264 15349 15374
spec 15240 15258 15241
subst 15262 15303 15264 15375 15376
subst 15262 15264 15101 15300 15377
* 6483 3917
* 6485 14935
= 15380 13784
= 14935 1
* 6485 5
* 6421 17
= 15384 1
+ 358 163
+ 7536 161
= 15387 1
+ 5 163
+ 17 161
= 15390 25
refl 15389
law 15392
subst 15391 163 3377 13637 15393
+ 1 161
= 15387 15395
refl 15386
law 15397
subst 15396 358 5 13697 15398
subst 15388 15389 15258 15394 15399
spec 13805 5 13806
subst 15385 15386 15258 15400 15401
= 14935 2516
refl 3917
law 15404
subst 15403 261 6485 13274 15405
subst 15382 15383 15258 15402 15406
refl 15379
law 15408
subst 15381 3917 15258 15407 15409
* 1 14935
= 15088 15411
refl 15082
law 15413
subst 15412 183 6483 6528 15414
subst 15090 15379 15259 15410 15415
subst 15090 15259 15101 15378 15416
subst 15090 15101 15092 15257 15417
subst 15090 15092 7651 15098 15418
subst 15089 15082 7651 15419 15414
* 11204 1
= 15421 14961
= 1 15085
= 15085 1
* 377 261
* 15425 7651
* 464 238
* 15427 11204
* 1 11204
= 15428 15429
= 1807 15019
spec 66 377 1841
spec 15431 261 15432
refl 15426
law 15434
subst 15430 15425 7651 15433 15435
= 1 15428
* 15427 1
* 464 249
= 15438 15439
* 1874 1
* 516 59
= 15441 15442
all 15443
spec 86 377 1841
spec 15444 261 15445
spec 15440 7651 15446
subst 15437 15426 15083 15447 15435
subst 15424 15426 14902 15436 15448
refl 15083
law 15450
subst 15423 15083 14902 15449 15451
refl 14903
law 15453
subst 15422 14902 15083 15452 15454
subst 15087 7651 15082 15420 15455
* 14935 1
* 10259 15457
* 15088 1807
= 15458 15459
* 10305 59
* 246 1876
= 15461 15462
all 15463
* 9135 59
* 536 70
= 15465 15466
all 15467
all 15468
spec 723 183 1841
spec 15469 377 15470
spec 15464 3917 15471
spec 15460 14944 15472
subst 15081 15084 14903 15456 15473
refl 14965
law 15475
subst 15080 14965 14903 15474 15476
refl 14959
law 15478
subst 15079 14903 14965 15477 15479
subst 14964 14967 14950 15077 15480
+ 14956 1
= 14957 15482
refl 14955
law 15484
subst 15483 14901 14904 1841 15485
subst 14958 14959 14950 15481 15486
+ 14937 1
* 11205 15488
+ 14956 15055
= 15489 15490
* 14925 8
+ 14926 15061
= 15492 15493
all 15494
spec 74 7652 1841
spec 15495 14945 15496
spec 15491 1 15497
subst 14953 14955 14950 15487 15498
mp 14951 14952 15499
intro 15500
mp 14943 14947 15501
intro 15502
mp 14934 1841 15503
intro 15504
gen 15505
mp 14907 14923 15506
intro 15507
dne 15508
mp 14900 1841 15509
intro 15510
gen 15511
mp 14802 14891 15512
intro 15513
dne 15514
mp 14799 1841 15515
intro 15516
gen 15517
mp 233 1841 15518
intro 15519
dne 15520
intro 15521
intro 15522
intro 15523
intro 15524
gen 15525
gen 15526
gen 15527
gen 15528
mp 765 14789 15529
intro 15530
* 12890 69
= 15532 1
* 127 83
* 127 69
* 142 15535
= 15536 1
* 127 13213
* 161 163
= 1 15539
spec 15159 70 15160
refl 719
law 15542
subst 15540 719 15538 15541 15543
= 15536 12768
= 15535 1
* 17 163
= 1 15547
= 15547 1
= 15547 70
refl 13213
law 15551
subst 15550 70 2516 14351 15552
subst 15549 14732 14595 14753 15553
subst 15548 13213 14595 15554 15552
* 17 64
= 15130 1
* 1 69
= 15139 59
refl 15558
law 15560
subst 15559 69 12918 14500 15561
* 2516 5
spec 14343 5 14344
* 70 5
= 15150 2516
refl 15565
law 15567
subst 15566 70 2516 14351 15568
= 1 15150
spec 14326 5 14356
subst 15570 15565 15556 15571 15568
subst 15557 15565 15563 15569 15572
subst 15557 15563 15558 15564 15573
subst 15557 15558 14595 15562 15574
= 15535 663
refl 83
law 15577
subst 15576 59 64 14319 15578
subst 15546 15556 14595 15575 15579
subst 15546 14595 13213 15555 15580
refl 15534
law 15582
subst 15545 83 13213 15581 15583
subst 15537 15538 719 15544 15584
spec 13611 59 13614
subst 15533 15534 719 15585 15586
gen 15587
gen 15588
gen 15589
gen 15590
mp 724 15531 15591
intro 15592
spec 629 1 1841
mp 582 15594 1841
* 183 1
* 17 14225
s 15597
= 15596 15598
imp 15599 89
all 15600
imp 15601 89
s 59
* 6 15603
= 15604 710
spec 15600 15603 1841
s 64
* 208 15607
* 1 1
* 1 15609
s 15610
= 15608 15611
subst 5080 5 208 1841 5082
* 6 5
s 15614
* 1066 15615
= 15616 1
+ 15609 15610
+ 15609 15618
+ 15609 15619
+ 1 15620
+ 1 15621
+ 1 15622
+ 51 15623
+ 51 15624
* 208 208
* 208 15626
s 15627
* 6 6
* 6 15629
s 15630
= 1 15631
= 15631 1
+ 15624 51
+ 708 709
+ 708 15635
+ 708 15636
+ 5 15637
+ 5 15638
+ 5 15639
+ 51 15640
+ 15641 51
= 15642 1
+ 15623 51
+ 51 15644
+ 15640 51
+ 51 15646
= 15647 430
= 15646 1
+ 51 15622
+ 1 15650
spec 13740 15622 13742
+ 15622 51
+ 1 15653
+ 15639 51
+ 5 15655
= 15656 8
= 15655 1
+ 51 15621
+ 1 15659
spec 13740 15621 13742
+ 15621 51
+ 1 15662
+ 15638 51
+ 5 15664
= 15665 8
= 15664 1
+ 51 15620
+ 1 15668
spec 13740 15620 13742
+ 15620 51
+ 1 15671
+ 15637 51
+ 5 15673
= 15674 8
= 15673 1
+ 51 15619
+ 15609 15677
+ 708 430
+ 708 1
+ 51 15680
= 15679 15681
+ 14225 8
+ 14225 1
+ 5 15684
= 15683 15685
all 15686
spec 34 15609 1841
spec 15687 51 15688
spec 15682 15619 15689
+ 15619 51
+ 15609 15691
+ 15636 51
+ 708 15693
= 15694 15680
= 15693 1
+ 51 15618
+ 15609 15697
spec 15682 15618 15689
+ 15618 51
+ 15609 15700
+ 15635 51
+ 708 15702
= 15703 15680
= 15702 1
+ 51 15610
+ 15609 15706
spec 15682 15610 15689
+ 15610 51
+ 15609 15709
+ 709 51
+ 708 15711
= 15712 15680
+ 709 1
+ 1 709
= 15714 15715
spec 15 15610 1841
spec 15716 51 15717
refl 15710
law 15719
subst 15713 15709 15706 15718 15720
+ 15635 1
+ 708 15714
= 15722 15723
+ 14225 5
+ 15725 1
= 15726 15683
all 15727
spec 23 15609 1841
spec 15728 15610 15729
spec 15724 51 15730
subst 15705 15710 15707 15721 15731
subst 15705 15707 15697 15708 15732
refl 15701
law 15734
subst 15704 15700 15697 15733 15735
+ 15636 1
+ 708 15722
= 15737 15738
spec 15728 15618 15729
spec 15739 51 15740
subst 15696 15701 15698 15736 15741
subst 15696 15698 15677 15699 15742
refl 15692
law 15744
subst 15695 15691 15677 15743 15745
+ 15637 1
+ 708 15737
= 15747 15748
spec 15728 15619 15729
spec 15749 51 15750
subst 15676 15692 15678 15746 15751
subst 15676 15678 15668 15690 15752
refl 15672
law 15754
subst 15675 15671 15668 15753 15755
+ 15638 1
+ 5 15747
= 15757 15758
spec 22 15620 12226
spec 15759 51 15760
subst 15667 15672 15669 15756 15761
subst 15667 15669 15659 15670 15762
refl 15663
law 15764
subst 15666 15662 15659 15763 15765
+ 15639 1
+ 5 15757
= 15767 15768
spec 22 15621 12226
spec 15769 51 15770
subst 15658 15663 15660 15766 15771
subst 15658 15660 15650 15661 15772
refl 15654
law 15774
subst 15657 15653 15650 15773 15775
+ 15640 1
+ 5 15767
= 15777 15778
spec 22 15622 12226
spec 15779 51 15780
subst 15649 15654 15651 15776 15781
subst 15649 15651 15624 15652 15782
refl 15645
law 15784
subst 15648 15644 15624 15783 15785
+ 15641 1
+ 51 15777
= 15787 15788
spec 14274 15623 14275
spec 15789 51 15790
subst 15643 15645 15625 15786 15791
s 15624
= 1 15642
+ 15624 0
s 15795
+ 15641 0
s 15797
= 15798 208
add0 15624
law 15800
refl 15796
law 15802
subst 15799 15795 15624 15801 15803
addS 15624 0
law 15805
subst 15643 15796 15793 15804 15806
refl 15634
law 15808
subst 15794 15634 15793 15807 15809
= 15631 208
= 15630 1
+ 1 15609
+ 1 15813
+ 51 15814
* 430 15815
+ 5 708
+ 5 15817
+ 51 15818
* 12442 15819
= 15820 1
+ 1 15619
+ 15815 15822
+ 5 15636
+ 15819 15824
= 15825 1
+ 15814 15822
+ 51 15827
+ 15818 15824
+ 51 15829
= 15830 430
= 15829 1
+ 15813 15822
+ 1 15833
+ 15817 15824
+ 5 15835
= 15836 8
= 15835 1
+ 15609 15822
+ 1 15839
+ 708 15824
+ 5 15841
= 15842 8
+ 708 8
+ 5 15680
= 15844 15845
spec 15687 1 15688
spec 15846 15619 15847
refl 15840
law 15849
subst 15843 15839 15621 15848 15850
+ 15817 1
= 15852 15845
spec 22 15609 12226
spec 15853 15822 15854
subst 15838 15840 15622 15851 15855
refl 15834
law 15857
subst 15837 15833 15622 15856 15858
+ 15818 1
+ 5 15852
= 15860 15861
spec 22 15813 12226
spec 15862 15822 15863
subst 15832 15834 15623 15859 15864
refl 15828
law 15866
subst 15831 15827 15623 15865 15867
+ 15819 1
+ 51 15860
= 15869 15870
spec 14274 15814 14275
spec 15871 15822 15872
subst 15826 15828 15624 15868 15873
* 51 15815
* 1 15815
+ 15875 15876
* 51 15819
* 5 15819
+ 15878 15879
= 15880 1
+ 15815 15876
+ 15819 15879
= 15883 15869
= 15879 1
* 1 15814
+ 52 15886
* 5 15818
+ 12277 15888
= 15889 1
+ 1 15886
+ 5 15888
= 15892 8
= 15888 1
* 1 15813
+ 15609 15895
* 5 15817
+ 708 15897
= 15898 15680
* 5 8
+ 708 59
= 15900 15901
spec 73 1 12331
spec 15902 15609 15903
refl 15896
law 15905
subst 15899 15895 15618 15904 15906
spec 15902 15813 15903
subst 15894 15896 15619 15907 15908
refl 15891
law 15910
subst 15893 15886 15619 15909 15911
+ 1 15888
= 15889 15913
refl 15887
law 15915
subst 15914 52 1 12339 15916
subst 15890 15891 15822 15912 15917
spec 12346 15814 12347
subst 15885 15887 15822 15918 15919
refl 15882
law 15921
subst 15884 15876 15822 15920 15922
+ 1 15879
= 15880 15924
= 15878 1
* 51 15814
+ 14399 15927
* 51 15818
+ 14399 15929
= 15930 1
+ 51 15927
+ 51 15929
= 15933 430
= 15929 1
* 51 15813
+ 55 15936
* 51 15817
+ 358 15938
= 15939 1
+ 1 15936
+ 5 15938
= 15942 8
= 15938 1
* 51 15609
+ 55 15945
* 51 708
+ 358 15947
= 15948 1
+ 1 15945
+ 5 15947
= 15951 8
spec 56 15609 1841
refl 15950
law 15954
subst 15952 15945 15609 15953 15955
+ 1 15947
= 15948 15957
refl 15946
law 15959
subst 15958 55 1 8682 15960
subst 15949 15950 15813 15956 15961
spec 13708 1 13709
spec 13707 15609 15963
subst 15944 15946 15813 15962 15964
refl 15941
law 15966
subst 15943 15936 15813 15965 15967
+ 1 15938
= 15939 15969
refl 15937
law 15971
subst 15970 55 1 8682 15972
subst 15940 15941 15814 15968 15973
spec 13707 15813 15963
subst 15935 15937 15814 15974 15975
refl 15932
law 15977
subst 15934 15927 15814 15976 15978
+ 1 15929
= 15930 15980
refl 15928
law 15982
subst 15981 14399 51 14414 15983
subst 15931 15932 15815 15979 15984
spec 14421 15814 14422
subst 15926 15928 15815 15985 15986
refl 15877
law 15988
subst 15925 15875 15815 15987 15989
subst 15881 15882 15823 15923 15990
spec 12446 1 12447
spec 12445 15815 15992
subst 15821 15877 15823 15991 15993
subst 15821 15823 15624 15874 15994
* 430 15626
* 12442 15629
= 15997 12443
= 15629 1
* 430 430
* 12442 12442
= 16001 1
+ 430 15813
spec 14273 15813 14859
* 1 430
+ 14419 16005
* 51 12442
* 5 12442
+ 16007 16008
= 16009 1
+ 430 16005
+ 12442 16008
= 16012 14272
= 16008 1
+ 52 15609
+ 12277 708
+ 1 708
= 16016 16017
refl 16015
law 16019
subst 16018 52 1 12339 16020
spec 12346 1 12347
subst 16014 16015 15813 16021 16022
refl 16011
law 16024
subst 16013 16005 15813 16023 16025
+ 1 16008
= 16009 16027
= 16007 1
+ 14399 358
= 16030 1
+ 51 55
+ 51 358
= 16033 430
refl 16032
law 16035
subst 16034 55 1 8682 16036
+ 1 358
= 16030 16038
refl 14420
law 16040
subst 16039 14399 51 14414 16041
subst 16031 16032 430 16037 16042
spec 14421 1 14422
subst 16029 14420 430 16043 16044
refl 16006
law 16046
subst 16028 14419 430 16045 16047
subst 16010 16011 16003 16026 16048
spec 12445 430 15992
subst 16002 16006 16003 16049 16050
subst 16002 16003 15815 16004 16051
* 430 208
* 12442 6
= 16054 12443
refl 16053
law 16056
subst 16055 208 430 14880 16057
* 1 6
= 15629 16059
refl 15626
law 16061
subst 16060 208 430 14880 16062
subst 15999 16053 16000 16058 16063
subst 15999 16000 15815 16052 16064
refl 15996
law 16066
subst 15998 15626 15815 16065 16067
* 1 15629
= 15630 16069
refl 15627
law 16071
subst 16070 208 430 14880 16072
subst 15812 15996 15816 16068 16073
subst 15812 15816 15624 15995 16074
refl 15628
law 16076
subst 15811 15627 15624 16075 16077
subst 15633 15793 15634 15810 16078
subst 15633 15634 15625 15792 16079
subst 15632 15628 15625 16080 16077
+ 51 430
+ 51 15813
* 16082 16083
+ 51 12442
+ 51 15817
* 16085 16086
= 16087 1
+ 1 15822
+ 51 16089
+ 16083 16090
+ 5 15824
+ 51 16092
+ 16086 16093
= 16094 1
+ 15813 16090
+ 51 16096
+ 15817 16093
+ 51 16098
= 16099 430
= 16098 1
+ 15609 16090
+ 1 16102
+ 708 16093
+ 5 16104
= 16105 8
= 16104 1
+ 15609 16089
+ 51 16108
+ 708 16092
+ 51 16110
= 16111 430
= 16110 1
spec 15846 15822 15847
subst 16113 15840 15622 15851 16114
refl 16109
law 16116
subst 16112 16108 15622 16115 16117
spec 15682 16089 15689
subst 16107 16109 15650 16118 16119
refl 16103
law 16121
subst 16106 16102 15650 16120 16122
spec 15853 16090 15854
subst 16101 16103 15651 16123 16124
subst 16101 15651 15624 15652 16125
refl 16097
law 16127
subst 16100 16096 15624 16126 16128
+ 16086 1
+ 51 15852
= 16130 16131
spec 14274 15813 14275
spec 16132 16090 16133
subst 16095 16097 15625 16129 16134
* 51 16083
* 430 16083
+ 16136 16137
* 51 16086
* 12442 16086
+ 16139 16140
= 16141 1
+ 16083 16137
+ 16086 16140
= 16144 16130
= 16140 1
+ 1 15618
+ 16083 16147
+ 5 15635
+ 16086 16149
= 16150 1
+ 15813 16147
+ 51 16152
+ 15817 16149
+ 51 16154
= 16155 430
= 16154 1
+ 15609 16147
+ 1 16158
+ 708 16149
+ 5 16160
= 16161 8
spec 15846 15618 15847
refl 16159
law 16164
subst 16162 16158 15822 16163 16165
spec 15853 16147 15854
subst 16157 16159 16089 16166 16167
refl 16153
law 16169
subst 16156 16152 16089 16168 16170
spec 16132 16147 16133
subst 16151 16153 16090 16171 16172
* 1 16083
+ 16136 16174
* 5 16086
+ 16139 16176
= 16177 1
+ 16083 16174
+ 16086 16176
= 16180 16130
= 16176 1
+ 52 15895
+ 12277 15897
= 16184 1
+ 1 15895
+ 5 15897
= 16187 8
refl 16186
law 16189
subst 16188 15895 15618 15904 16190
+ 1 15897
= 16184 16192
refl 16183
law 16194
subst 16193 52 1 12339 16195
subst 16185 16186 16147 16191 16196
spec 12346 15813 12347
subst 16182 16183 16147 16197 16198
refl 16179
law 16200
subst 16181 16174 16147 16199 16201
+ 1 16176
= 16177 16203
= 16139 1
+ 14399 15936
+ 14399 15938
= 16207 1
+ 51 15936
+ 51 15938
= 16210 430
refl 16209
law 16212
subst 16211 15936 15813 15965 16213
= 16207 15969
refl 16206
law 16216
subst 16215 14399 51 14414 16217
subst 16208 16209 16083 16214 16218
spec 14421 15813 14422
subst 16205 16206 16083 16219 16220
refl 16175
law 16222
subst 16204 16136 16083 16221 16223
subst 16178 16179 16148 16202 16224
spec 12445 16083 15992
subst 16146 16175 16148 16225 16226
subst 16146 16148 16090 16173 16227
refl 16143
law 16229
subst 16145 16137 16090 16228 16230
+ 1 16140
= 16141 16232
refl 16138
law 16234
subst 16233 16136 16083 16221 16235
subst 16142 16143 16091 16231 16236
* 16085 1
+ 55 12443
= 16238 16239
spec 12446 430 12447
spec 16240 16083 16241
subst 16088 16138 16091 16237 16242
subst 16088 16091 15625 16135 16243
* 208 1
s 16245
* 16082 16246
* 16085 15615
= 16248 16238
= 15615 1
+ 15813 51
+ 15817 51
= 16252 1
+ 51 15609
+ 1 16254
spec 13740 15609 13742
+ 15609 51
+ 1 16257
+ 708 51
+ 5 16259
= 16260 8
= 15680 16017
spec 15 15609 1841
spec 16262 51 16263
refl 16258
law 16265
subst 16261 16257 16254 16264 16266
spec 15853 51 15854
subst 16253 16258 16255 16267 16268
subst 16253 16255 16083 16256 16269
s 15813
= 1 16252
+ 15813 0
s 16273
+ 15817 0
s 16275
= 16276 208
add0 15813
law 16278
refl 16274
law 16280
subst 16277 16273 15813 16279 16281
addS 15813 0
law 16283
subst 16253 16274 16271 16282 16284
refl 16251
law 16286
subst 16272 16251 16271 16285 16287
= 15615 208
= 15614 1
* 430 1
* 12442 5
= 16292 1
+ 55 15609
+ 358 708
= 16295 16017
refl 16294
law 16297
subst 16296 55 1 8682 16298
spec 12445 1 15992
subst 16293 16294 15813 16299 16300
= 15614 64
refl 16245
law 16303
subst 16302 208 430 14880 16304
subst 16290 16291 15813 16301 16305
refl 16246
law 16307
subst 16289 16245 15813 16306 16308
subst 16250 16271 16251 16288 16309
subst 16250 16251 16083 16270 16310
refl 16247
law 16312
subst 16249 16246 16083 16311 16313
* 1 15615
= 15616 16315
s 208
= 1066 1
+ 430 51
+ 12442 51
= 16320 1
+ 51 14862
+ 51 14837
= 16323 430
refl 16322
law 16325
subst 16324 14862 430 14864 16326
spec 14273 51 14859
subst 16321 16322 16082 16327 16328
s 430
= 1 16320
+ 430 0
s 16332
+ 12442 0
s 16334
= 16335 208
add0 430
law 16337
refl 16333
law 16339
subst 16336 16332 430 16338 16340
addS 430 0
law 16342
subst 16321 16333 16330 16341 16343
refl 16319
law 16345
subst 16331 16319 16330 16344 16346
= 1066 208
refl 16317
law 16349
subst 16348 208 430 14880 16350
subst 16318 16330 16319 16347 16351
subst 16318 16319 16082 16329 16352
* 16317 16246
refl 16354
law 16355
subst 16316 16317 16082 16353 16356
subst 15617 16247 16084 16314 16357
subst 15617 16084 15625 16244 16358
subst 15617 15625 15628 16081 16359
subst 15612 208 5 15613 16360
mp 15605 15606 16361
intro 16362
mp 15602 1841 16363
intro 16364
gen 16365
mp 211 15595 16366
intro 16367
dne 16368
intro 16369
gen 16370
mp 716 15593 16371
intro 16372
= 8 261
imp 16374 89
all 16375
imp 16376 89
imp 16377 693
imp 582 16378
all 16379
imp 16380 697
imp 16381 89
imp 16382 89
imp 582 16383
imp 16384 89
imp 16385 89
all 16386
imp 16387 89
imp 705 16388
all 16389
= 8 0
imp 16391 89
all 16392
imp 16393 89
imp 16394 693
imp 582 16395
all 16396
imp 16397 215
imp 16398 89
imp 16399 89
imp 582 16400
imp 16401 89
imp 16402 89
all 16403
imp 16404 89
ind 705
imp 16394 4012
imp 582 16407
all 16408
imp 117 89
imp 16409 16410
imp 16411 89
imp 16412 89
imp 434 16413
imp 16414 89
spec 16403 208 1841
mp 434 1841 14804
= 430 0
imp 16418 89
all 16419
imp 16420 89
spec 196 0 1841
spec 2334 1 2335
spec 2333 0 16423
mp 582 16424 1841
mp 16394 16425 1841
mp 16421 16422 16426
intro 16427
dne 16428
intro 16429
intro 16430
gen 16431
mp 16409 1841 16432
mp 117 16433 6661
intro 16434
mp 16412 16417 16435
intro 16436
mp 16415 16416 16437
intro 16438
mp 16405 16406 16439
= 8 238
imp 16441 89
all 16442
imp 16443 89
imp 16444 693
imp 582 16445
all 16446
imp 908 89
imp 16447 16448
imp 16449 89
imp 16450 89
imp 582 16451
imp 16452 89
imp 16453 89
all 16454
imp 16455 89
* 5 183
= 430 16457
imp 16458 89
all 16459
imp 16460 89
* 17 261
= 59 16462
imp 16463 89
all 16464
imp 16465 89
imp 16377 16466
imp 582 16467
all 16468
= 128 16457
imp 16470 89
all 16471
imp 16472 89
imp 16473 89
imp 16469 16474
imp 16475 89
imp 16476 89
imp 16461 16477
imp 16478 89
spec 16454 16059 1841
= 430 183
imp 16481 89
all 16482
imp 16483 89
spec 589 1 1841
spec 588 6 16485
mp 582 16486 1841
spec 434 5 1841
mp 16484 16487 16488
mp 16461 1841 16489
= 1 183
imp 16491 89
= 70 127
imp 16493 89
all 16494
imp 16495 89
= 70 163
imp 16497 89
all 16498
imp 16499 89
imp 16496 16500
spec 674 1 1841
spec 673 5 16502
spec 16501 183 16503
imp 732 780
imp 582 16505
spec 16506 1 1841
mp 582 16507 1841
spec 676 17 14107
spec 224 183 14105
mp 16377 16510 1841
mp 16492 16511 1841
mp 278 16509 16512
mp 689 16508 16513
mp 693 16504 16514
mp 16466 1841 16515
intro 16516
= 64 16457
spec 16464 5 1841
= 2516 16462
subst 1409 1 183 1841 4314
* 1 261
= 266 16522
spec 66 183 1841
spec 16523 5 16524
subst 16520 183 1 16521 16525
mp 16518 16519 16526
intro 16527
mp 16466 1841 16528
intro 16529
mp 16492 16517 16530
intro 16531
dne 16532
intro 16533
intro 16534
gen 16535
mp 16469 1841 16536
= 8 16457
imp 16538 89
all 16539
imp 16540 89
spec 5470 1 5471
spec 11749 16059 16542
mp 136 16543 1841
spec 684 1 1841
spec 683 6 16545
mp 16484 16546 16488
mp 16541 16544 16547
mp 16473 16537 16548
intro 16549
mp 16476 16490 16550
intro 16551
mp 16479 16480 16552
intro 16553
intro 16554
mp 136 1841 1841
intro 16556
intro 16557
mp 698 1841 16558
intro 16559
dne 16560
mp 136 16555 16561
intro 16562
mp 696 1841 1841
intro 16564
intro 16565
mp 698 1841 16566
intro 16567
dne 16568
mp 696 16563 16569
intro 16570
mp 699 1841 1841
intro 16572
intro 16573
mp 701 1841 16574
intro 16575
dne 16576
mp 699 16571 16577
intro 16578
mp 701 1841 10931
intro 16580
dne 16581
mp 582 16579 16582
intro 16583
mp 702 16584 1841
mp 16456 1841 16585
intro 16586
gen 16587
mp 704 1841 16588
intro 16589
dne 16590
intro 16591
gen 16592
mp 16390 16440 16593
gen 16594
mp 707 16373 16595
intro 16596
+ 12280 1
= 16598 69
imp 16599 89
all 16600
imp 16601 89
= 25 12280
imp 16603 89
all 16604
imp 16605 89
= 128 13098
imp 16607 89
all 16608
imp 16609 89
+ 13098 1
= 16611 5
imp 16612 89
all 16613
imp 16614 89
imp 16615 136
imp 16610 16616
spec 11750 12277 11751
spec 16617 59 16618
= 5 12277
spec 5932 12277 5933
= 1 12280
refl 12277
law 16623
subst 16622 12277 5 12303 16624
mp 16620 16621 16625
mp 16606 16619 16626
= 16611 163
imp 16628 89
all 16629
imp 16630 89
imp 582 16631
imp 13922 16632
= 162 5474
imp 16634 89
all 16635
imp 16636 89
imp 123 16637
imp 6577 16638
all 16639
= 2869 127
imp 16641 89
all 16642
imp 16643 89
* 240 17
+ 16645 1
= 16646 163
imp 16647 89
all 16648
imp 16649 89
imp 123 16650
imp 16644 16651
all 16652
all 16653
spec 172 5 1841
spec 16654 5 16655
spec 16640 51 16656
spec 16633 1 16657
mp 10966 16658 10968
mp 582 16659 1841
mp 16602 16627 16660
intro 16661
gen 16662
gen 16663
mp 685 16597 16664
intro 16665
+ 6507 1
= 16667 14837
imp 16668 89
all 16669
imp 16670 89
= 6449 18
imp 16672 89
all 16673
imp 16674 89
imp 16675 6117
all 16676
spec 181 5 1841
spec 16677 1 16678
spec 179 51 16679
= 184 14837
imp 16681 89
all 16682
imp 16683 89
= 16667 183
imp 16685 89
all 16686
imp 16687 89
+ 6512 1
= 16689 261
imp 16690 89
all 16691
imp 16692 89
= 16689 5
imp 16694 89
all 16695
imp 16696 89
imp 6681 16697
imp 16693 16698
+ 6433 1
= 16700 17
imp 16701 89
all 16702
imp 16703 89
= 16700 5
imp 16705 89
all 16706
imp 16707 89
imp 123 16708
imp 16704 16709
all 16710
spec 140 14837 1841
spec 16711 6 16712
spec 16699 14862 16713
= 14837 6
imp 14840 16697
spec 125 14837 1841
spec 16716 6 16717
subst 16491 6 12442 14852 9047
subst 14840 12442 6 16719 14838
mp 16715 16718 16720
mp 16688 16714 16721
= 7 14837
imp 16723 89
all 16724
imp 16725 89
= 401 183
imp 16727 89
all 16728
imp 16729 89
imp 201 6681
imp 16730 16731
spec 8656 208 8657
spec 16732 14862 16733
mp 188 16734 1841
= 208 14862
spec 6690 14862 6691
subst 14865 14862 430 14864 14878
subst 6689 430 14862 16738 14880
mp 16736 16737 16739
mp 16726 16735 16740
mp 16684 16722 16741
mp 16671 16680 16742
intro 16743
gen 16744
gen 16745
mp 678 16666 16746
intro 16747
= 12768 717
imp 16749 89
all 16750
imp 16751 89
* 127 64
= 16753 69
spec 16750 64 1841
* 142 12918
= 16756 1
* 663 5
* 5474 17
= 16759 2516
refl 16758
law 16761
subst 16760 663 17 1841 16762
= 1 16759
spec 13612 1 13613
spec 13143 5 16765
subst 16764 16758 16753 16766 16762
subst 16757 16758 69 16763 16767
mp 16754 16755 16768
intro 16769
mp 16752 1841 16770
intro 16771
gen 16772
mp 666 1841 16773
intro 16774
dne 16775
intro 16776
gen 16777
gen 16778
gen 16779
mp 675 16748 16780
intro 16781
= 51 365
imp 16783 89
all 16784
imp 16785 89
imp 16786 89
imp 363 16787
imp 16788 89
= 51 300
imp 16790 89
all 16791
imp 16792 89
imp 16793 89
imp 298 16794
imp 16795 89
s 13400
+ 16797 1
= 16798 383
imp 16799 89
all 16800
imp 16801 89
+ 388 13400
= 51 16803
imp 16804 89
all 16805
imp 16806 89
imp 16807 89
imp 16802 16808
imp 16809 89
imp 16796 16810
imp 376 16811
all 16812
all 16813
imp 16789 89
imp 16814 16815
imp 16816 89
imp 16817 89
imp 16789 16818
imp 16819 89
imp 16820 89
all 16821
imp 16822 89
spec 659 51 1841
s 14399
= 357 16825
imp 16826 89
all 16827
imp 16828 89
* 1 16825
+ 16830 51
= 51 16831
imp 16832 89
all 16833
imp 16834 89
imp 16835 89
imp 16829 16836
imp 16837 89
* 183 51
s 16839
= 7 16840
imp 16841 89
all 16842
imp 16843 89
* 1 16840
+ 16845 5
= 51 16846
imp 16847 89
all 16848
imp 16849 89
imp 16850 89
imp 16844 16851
imp 16852 89
s 3377
+ 16854 1
* 381 51
s 16856
= 16855 16857
imp 16858 89
all 16859
imp 16860 89
* 1 16857
+ 16862 3377
= 51 16863
imp 16864 89
all 16865
imp 16866 89
imp 16867 89
imp 16861 16868
imp 16869 89
imp 16853 16870
imp 376 16871
all 16872
all 16873
imp 16838 89
imp 16874 16875
imp 16876 89
imp 16877 89
imp 16838 16878
imp 16879 89
spec 16821 51 1841
+ 356 0
= 16882 16825
spec 16827 0 1841
= 16882 1
+ 51 51
= 1 16825
= 16825 1
= 1 16886
= 16886 1
s 8584
= 16891 208
refl 16891
law 16893
subst 16892 8584 51 8597 16894
addS 51 0
law 16896
subst 16890 16891 356 16895 16897
refl 16886
law 16899
subst 16889 16886 356 16898 16900
= 16825 208
refl 16825
law 16903
subst 16902 14399 51 14414 16904
subst 16888 356 16886 16901 16905
subst 16887 16825 16886 16906 16904
+ 16886 0
add0 16886
law 16909
= 16882 8611
refl 16882
law 16912
subst 16911 356 16886 16901 16913
subst 16885 16908 16886 16910 16914
subst 16885 16886 16825 16907 16915
mp 16883 16884 16916
intro 16917
mp 16829 1841 16918
* 0 16825
+ 16920 51
= 51 16921
spec 16833 0 1841
= 1 16921
= 16921 1
+ 0 51
spec 3 51 1841
= 16921 14862
= 16920 1
* 0 16886
spec 49 16886 1841
= 16920 48
refl 16920
law 16933
subst 16932 16825 16886 16906 16934
subst 16929 16930 0 16931 16935
refl 16921
law 16937
subst 16928 16920 0 16936 16938
subst 16925 16926 51 16927 16939
subst 16924 16921 51 16940 16938
mp 16922 16923 16941
intro 16942
mp 16835 16919 16943
intro 16944
mp 16838 1841 16945
mp 16874 1841 8669
mp 16838 16947 16945
intro 16948
mp 16877 16946 16949
intro 16950
mp 16880 16881 16951
intro 16952
mp 16823 16824 16953
intro 16954
gen 16955
mp 662 16782 16956
intro 16957
spec 213 1 1841
spec 3534 1 3535
mp 582 16960 1841
mp 2354 16961 5406
intro 16962
mp 207 16959 16963
intro 16964
gen 16965
mp 630 16958 16966
intro 16967
imp 511 582
all 16969
imp 625 16970
all 16971
imp 425 582
all 16973
ind 625
imp 376 480
all 16976
all 16977
imp 16978 414
imp 16979 89
imp 16980 89
imp 372 16981
imp 16982 89
imp 16983 89
all 16984
imp 16985 89
imp 16986 89
all 16987
imp 16988 89
imp 16989 426
spec 428 5 1841
spec 16990 1 16991
mp 425 16992 1841
subst 1409 1 51 16993 4314
spec 107 51 1841
subst 582 51 1 16994 16995
intro 16996
gen 16997
mp 16974 16975 16998
= 5 12760
imp 17000 89
imp 3725 17001
imp 17002 89
imp 17003 89
all 17004
imp 17005 89
imp 9820 17006
imp 9868 500
imp 17008 89
imp 17009 89
imp 372 17010
imp 17011 89
imp 17012 89
all 17013
imp 17014 89
imp 17015 89
all 17016
imp 17017 89
imp 515 1904
all 17019
all 17020
imp 17021 551
imp 17022 89
imp 17023 89
imp 372 17024
imp 17025 89
imp 17026 89
all 17027
imp 17028 89
imp 17029 89
all 17030
imp 17031 89
= 5 12109
imp 17033 89
imp 17032 17034
imp 17035 89
imp 17036 89
all 17037
imp 17038 89
imp 17018 17039
all 17040
spec 573 17 1841
spec 17041 5 17042
spec 17007 1 17043
mp 511 17044 1841
mp 564 1841 1841
intro 17046
intro 17047
mp 566 1841 17048
intro 17049
dne 17050
subst 5080 5 563 17051 5082
spec 588 127 16485
imp 3725 582
spec 17054 1 1841
mp 562 1841 1841
intro 17056
intro 17057
mp 566 1841 17058
intro 17059
dne 17060
mp 562 17055 17061
mp 582 17053 17062
mp 728 17063 1841
subst 582 563 5 17052 17064
mp 578 1841 17065
intro 17066
gen 17067
mp 569 17045 17068
intro 17069
dne 17070
intro 17071
gen 17072
intro 17073
gen 17074
mp 16972 16999 17075
intro 17076
gen 17077
mp 628 16968 17078
intro 17079
+ 14399 1
= 17081 69
imp 17082 89
all 17083
imp 17084 89
= 430 14399
imp 17086 89
all 17087
imp 17088 89
= 17081 5
imp 17090 89
all 17091
imp 17092 89
imp 17093 582
imp 17089 17094
spec 2334 14399 2335
spec 17095 59 17096
= 51 14399
spec 5132 14399 5133
= 1 14399
refl 14399
law 17101
subst 17100 14399 51 14414 17102
mp 17098 17099 17103
mp 17089 17097 17104
= 17081 163
imp 17106 89
all 17107
imp 17108 89
imp 582 17109
imp 842 17110
= 11807 5474
imp 17112 89
all 17113
imp 17114 89
imp 123 17115
imp 728 17116
all 17117
spec 11822 5 11823
spec 17118 51 17119
spec 17111 1 17120
mp 578 17121 1841
mp 582 17122 1841
mp 17085 17105 17123
intro 17124
intro 17125
gen 17126
gen 17127
mp 590 17080 17128
intro 17129
= 17 12760
imp 17131 89
imp 3725 17132
imp 17133 89
imp 17134 89
all 17135
imp 17136 89
= 127 12109
imp 17138 89
imp 4476 17139
imp 17140 89
imp 17141 89
all 17142
imp 17143 89
imp 2202 5688
imp 17145 89
imp 17146 89
imp 372 17147
imp 17148 89
imp 17149 89
all 17150
imp 17151 89
imp 17152 89
all 17153
imp 17154 89
= 142 12452
imp 17156 89
imp 17155 17157
imp 17158 89
imp 17159 89
all 17160
imp 17161 89
spec 17160 1 1841
= 142 365
imp 17164 89
all 17165
imp 17166 89
imp 17167 89
imp 363 17168
imp 17169 89
= 377 1706
imp 17171 89
all 17172
imp 17173 89
imp 17174 89
imp 1705 17175
imp 17176 89
imp 9185 17177
imp 1489 17178
all 17179
all 17180
imp 17181 9221
imp 17182 89
imp 17183 89
imp 17170 17184
imp 17185 89
imp 17186 89
all 17187
imp 17188 89
spec 4474 17 1841
= 357 7537
imp 17191 89
all 17192
imp 17193 89
+ 7542 51
= 127 17195
imp 17196 89
all 17197
imp 17198 89
imp 17199 89
imp 17194 17200
imp 17201 89
= 519 9244
imp 17203 89
all 17204
imp 17205 89
+ 9249 517
= 240 17207
imp 17208 89
all 17209
imp 17210 89
imp 17211 89
imp 17206 17212
imp 17213 89
imp 1000 17214
imp 515 17215
all 17216
all 17217
imp 17218 9150
imp 17219 89
imp 17220 89
imp 17202 17221
imp 17222 89
spec 17187 5 1841
mp 17202 1841 1841
= 1701 9304
imp 17226 89
all 17227
imp 17228 89
+ 9309 1699
= 377 17230
imp 17231 89
all 17232
imp 17233 89
imp 17234 89
imp 17229 17235
imp 17236 89
imp 9302 17237
imp 9289 17238
= 1891 9338
imp 17240 89
all 17241
imp 17242 89
+ 9343 1889
= 464 17244
imp 17245 89
all 17246
imp 17247 89
imp 17248 89
imp 17243 17249
imp 17250 89
imp 875 17251
imp 6957 17252
all 17253
spec 17254 5 1841
spec 17239 1 17255
mp 1375 17256 9388
mp 1000 17257 1841
intro 17258
intro 17259
gen 17260
gen 17261
mp 17218 1841 17262
mp 9149 17263 1841
intro 17264
mp 17220 17225 17265
intro 17266
mp 17223 17224 17267
intro 17268
mp 17189 17190 17269
intro 17270
mp 4476 1841 17271
= 380 9406
imp 17273 89
all 17274
imp 17275 89
+ 9411 378
= 127 17277
imp 17278 89
all 17279
imp 17280 89
imp 17281 89
imp 17276 17282
imp 17283 89
spec 9460 12109 9529
mp 9431 17285 1841
= 467 9433
imp 17287 89
all 17288
imp 17289 89
+ 9438 465
= 142 17291
imp 17292 89
all 17293
imp 17294 89
imp 17295 89
imp 17290 17296
imp 17297 89
imp 9570 17298
imp 9555 17299
imp 1375 17215
all 17301
spec 17302 142 1841
spec 17300 1 17303
mp 9551 17304 9594
mp 9149 17305 1841
mp 17284 17286 17306
mp 17138 17272 17307
intro 17308
mp 17141 17163 17309
intro 17310
mp 17162 1841 17311
intro 17312
gen 17313
mp 9151 9158 17314
intro 17315
dne 17316
intro 17317
mp 501 1841 9633
intro 17319
dne 17320
mp 499 17318 17321
intro 17322
mp 483 1841 1841
intro 17324
intro 17325
mp 501 1841 17326
intro 17327
dne 17328
mp 483 17323 17329
intro 17330
mp 502 1841 1841
intro 17332
intro 17333
mp 504 1841 17334
intro 17335
dne 17336
mp 502 17331 17337
intro 17338
mp 504 1841 10234
intro 17340
dne 17341
mp 372 17339 17342
intro 17343
mp 505 17344 1841
mp 17144 1841 17345
intro 17346
gen 17347
mp 507 1841 17348
intro 17349
dne 17350
mp 17137 1841 17351
intro 17352
gen 17353
mp 510 1841 17354
intro 17355
dne 17356
intro 17357
gen 17358
gen 17359
gen 17360
mp 574 17130 17361
intro 17362
imp 316 89
all 17364
+ 819 5
= 17366 17
imp 17367 89
all 17368
imp 17369 89
imp 17370 89
imp 340 17371
imp 17372 89
imp 17373 89
all 17374
imp 17375 89
* 208 5
spec 446 17377 1841
spec 17376 17 17378
imp 348 89
all 17380
imp 17381 89
spec 17380 1 1841
= 17366 240
imp 17384 89
all 17385
imp 17386 89
imp 17387 89
imp 340 17388
imp 17389 89
imp 17390 348
* 745 1
+ 17392 5
= 17393 377
imp 17394 89
all 17395
imp 17396 89
imp 17397 89
imp 7300 17398
imp 17399 89
imp 17400 7309
all 17401
= 309 464
imp 17403 89
all 17404
imp 17405 89
imp 17406 89
imp 298 17407
imp 17408 89
= 464 300
imp 17410 89
all 17411
imp 17412 89
imp 17413 89
imp 298 17414
imp 17415 89
imp 17409 17416
all 17417
all 17418
spec 451 127 1841
spec 17419 17 17420
spec 17402 5 17421
spec 17391 1 17422
mp 316 17423 1841
mp 307 17383 17424
intro 17425
mp 17382 1841 17426
intro 17427
gen 17428
mp 17365 17379 17429
intro 17430
dne 17431
gen 17432
gen 17433
gen 17434
mp 458 17363 17435
intro 17436
mp 298 1841 1841
intro 17438
intro 17439
mp 315 1841 17440
intro 17441
dne 17442
mp 298 1841 17443
mp 313 1841 1841
intro 17445
intro 17446
mp 315 1841 17447
intro 17448
dne 17449
spec 331 1 1841
= 240 1
+ 11688 17
= 17453 42
= 819 328
spec 66 294 1841
spec 17455 1 17456
refl 309
law 17458
subst 17454 308 299 17457 17459
= 1 17453
subst 17461 309 142 1841 17459
subst 17452 309 300 17460 17462
mp 301 17451 17463
intro 17464
mp 333 1841 17465
intro 17466
gen 17467
mp 312 17450 17468
intro 17469
dne 17470
mp 304 17444 17471
intro 17472
intro 17473
gen 17474
gen 17475
gen 17476
gen 17477
mp 452 17437 17478
intro 17479
= 279 183
imp 17481 89
all 17482
imp 17483 89
imp 17484 89
imp 278 17485
imp 17486 89
imp 17487 89
all 17488
imp 17489 89
imp 445 17490
all 17491
= 7 183
imp 17493 89
all 17494
imp 17495 89
+ 15596 5
= 17497 0
imp 17498 89
all 17499
imp 17500 89
imp 17501 89
imp 17496 17502
imp 17503 89
imp 17504 89
all 17505
imp 17506 89
ind 445
+ 58 0
= 17509 0
imp 17510 89
all 17511
imp 17512 89
imp 17513 89
imp 434 17514
imp 17515 89
spec 17505 0 1841
* 208 0
+ 17518 0
= 17519 0
spec 17511 0 1841
* 6 0
+ 17522 0
= 17523 1
mul0 208
law 17525
add0 17518
law 17527
subst 17524 17518 0 17526 17528
mp 17520 17521 17529
intro 17530
mp 17513 16417 17531
intro 17532
mp 17516 17517 17533
intro 17534
mp 17507 17508 17535
+ 249 5
= 17537 261
imp 17538 89
all 17539
imp 17540 89
imp 17541 89
imp 13900 17542
imp 17543 89
imp 17544 89
all 17545
imp 17546 89
mp 439 1841 1841
intro 17548
intro 17549
mp 441 1841 17550
intro 17551
dne 17552
+ 15008 5
= 17554 238
imp 17555 89
all 17556
imp 17557 89
imp 17558 89
imp 13983 17559
imp 17560 89
imp 17561 89
all 17562
imp 17563 89
= 6 261
imp 17565 89
= 7576 238
imp 17567 89
all 17568
imp 17569 89
+ 249 183
= 17571 261
imp 17572 89
all 17573
imp 17574 89
imp 17575 89
imp 17570 17576
imp 17577 89
spec 17562 6 1841
imp 9036 89
= 1336 5
imp 17581 89
all 17582
imp 17583 89
imp 17580 17584
imp 6681 17585
spec 225 6 1841
spec 17586 261 17587
mp 10974 17588 1841
mp 17566 17589 1841
mp 17570 1841 17590
+ 266 6
= 17592 183
spec 17573 1 1841
+ 246 183
= 17595 1
s 279
+ 246 17
s 17598
= 17599 208
refl 17597
law 17601
subst 17600 279 17 1841 17602
addS 266 5
law 17604
subst 17596 17597 183 17603 17605
mp 17593 17594 17606
intro 17607
mp 17575 17591 17608
intro 17609
mp 17578 17579 17610
intro 17611
mp 17564 1841 17612
intro 17613
+ 249 0
= 17615 261
imp 17616 89
all 17617
imp 17618 89
imp 17619 89
imp 11796 17620
imp 17621 89
spec 17562 0 1841
spec 434 127 1841
mp 11796 1841 17624
* 261 208
+ 17626 0
= 17627 183
spec 17617 208 1841
* 238 6
+ 17630 0
= 17631 1
+ 266 261
+ 246 238
= 17634 1
+ 64 1
+ 64 183
= 17636 17637
subst 16491 6 261 1841 9047
refl 261
law 17640
subst 2564 261 6 17639 17641
+ 58 6
refl 17643
law 17644
subst 17638 6 261 17642 17645
subst 17635 17592 183 17606 17646
mulS 261 1
law 17648
add0 17626
law 17650
subst 17632 17626 17633 17649 17651
subst 17632 17633 183 17647 17652
mp 17628 17629 17653
intro 17654
mp 17619 17625 17655
intro 17656
mp 17622 17623 17657
intro 17658
mp 17564 1841 17659
intro 17660
mp 17566 17614 17661
intro 17662
dne 17663
mp 17564 1841 17664
intro 17665
gen 17666
mp 438 17553 17667
intro 17668
dne 17669
intro 17670
mp 278 1841 1841
intro 17672
intro 17673
mp 441 1841 17674
intro 17675
dne 17676
mp 278 17671 17677
mp 17547 1841 17678
intro 17679
gen 17680
mp 444 1841 17681
intro 17682
dne 17683
intro 17684
gen 17685
mp 17492 17536 17686
gen 17687
mp 447 17480 17688
intro 17689
imp 112 434
spec 190 0 1841
spec 17691 1 17692
mp 112 17693 5483
gen 17694
mp 435 17690 17695
intro 17696
spec 9692 51 9742
mp 413 17698 1841
mp 372 17699 1841
intro 17700
mp 415 1841 9749
intro 17702
dne 17703
mp 413 17701 17704
intro 17705
mp 400 1841 1841
intro 17707
intro 17708
mp 415 1841 17709
intro 17710
dne 17711
mp 400 17706 17712
intro 17713
mp 416 1841 1841
intro 17715
intro 17716
mp 418 1841 17717
intro 17718
dne 17719
mp 416 17714 17720
intro 17721
mp 418 1841 10234
intro 17723
dne 17724
mp 372 17722 17725
intro 17726
mp 419 17727 1841
mp 4176 1841 17728
intro 17729
gen 17730
mp 421 1841 17731
intro 17732
dne 17733
mp 1677 1841 17734
intro 17735
gen 17736
mp 424 1841 17737
intro 17738
dne 17739
intro 17740
gen 17741
gen 17742
mp 429 17697 17743
intro 17744
+ 819 17
= 17746 240
imp 17747 89
all 17748
imp 17749 89
imp 17750 89
imp 327 17751
imp 17752 89
+ 11848 127
= 17754 377
imp 17755 89
all 17756
imp 17757 89
imp 17758 89
imp 11669 17759
imp 17760 89
= 7 11040
imp 17762 89
all 17763
imp 17764 89
+ 11848 5
= 17766 377
imp 17767 89
all 17768
imp 17769 89
imp 17770 89
imp 17765 17771
imp 17772 89
imp 17773 4177
imp 17761 17774
+ 11860 17
= 17776 464
imp 17777 89
all 17778
imp 17779 89
imp 17780 89
imp 11071 17781
imp 17782 89
= 7 11067
imp 17784 89
all 17785
imp 17786 89
+ 11860 5
= 17788 464
imp 17789 89
all 17790
imp 17791 89
imp 17792 89
imp 17787 17793
imp 17794 89
imp 17795 119
imp 17783 17796
all 17797
= 267 516
imp 17799 89
all 17800
imp 17801 89
imp 17802 89
imp 265 17803
imp 17804 89
= 279 516
imp 17806 89
all 17807
imp 17808 89
imp 17809 89
imp 278 17810
imp 17811 89
imp 17812 119
imp 17805 17813
all 17814
all 17815
spec 291 142 1841
spec 17816 293 17817
spec 17798 5 17818
spec 17775 1 17819
+ 11045 5
= 377 17821
imp 17822 89
all 17823
imp 17824 89
imp 17825 89
imp 17765 17826
imp 17827 89
imp 17828 17773
+ 11882 5
= 17830 464
imp 17831 89
all 17832
imp 17833 89
imp 17834 89
imp 866 17835
imp 17836 89
imp 875 17837
all 17838
= 516 300
imp 17840 89
all 17841
imp 17842 89
imp 17843 89
imp 298 17844
imp 17845 89
= 309 516
imp 17847 89
all 17848
imp 17849 89
imp 17850 89
imp 298 17851
imp 17852 89
imp 17846 17853
all 17854
all 17855
spec 320 142 1841
spec 17856 127 17857
spec 17839 17 17858
spec 17829 5 17859
mp 336 17860 1841
mp 17753 17820 17861
spec 17829 1 17859
mp 348 17863 1841
mp 17390 17862 17864
intro 17865
intro 17866
gen 17867
gen 17868
gen 17869
gen 17870
gen 17871
mp 355 17745 17872
intro 17873
mp 306 1841 17440
intro 17875
dne 17876
mp 298 1841 17877
spec 17748 1 1841
= 17453 1
subst 17880 300 142 11606 17460
mp 310 17879 17881
intro 17882
mp 17750 1841 17883
intro 17884
gen 17885
mp 303 11599 17886
intro 17887
dne 17888
mp 313 17878 17889
intro 17890
intro 17891
gen 17892
gen 17893
gen 17894
gen 17895
mp 321 17874 17896
intro 17897
imp 251 89
all 17899
= 247 17598
= 6741 6508
imp 17902 2438
= 6438 13
= 240 5
imp 17904 17905
all 17906
spec 46 127 1841
spec 17907 17 17908
spec 17903 246 17909
+ 9135 142
= 17911 1
+ 15008 127
+ 9135 127
= 17913 17914
= 401 241
imp 17916 89
all 17917
imp 17918 89
= 239 459
imp 17920 89
all 17921
imp 17922 89
+ 536 127
= 17924 377
+ 15008 142
= 17926 377
imp 17927 219
imp 17925 17928
imp 17923 17929
= 1718 1371
imp 17931 89
all 17932
imp 17933 89
+ 1493 142
= 17935 464
* 459 1
+ 17937 240
= 17938 464
imp 17939 219
imp 17936 17940
imp 17934 17941
all 17942
= 3842 2143
imp 17944 89
all 17945
imp 17946 89
+ 1908 240
= 17948 516
* 1371 1
+ 17950 17
= 17951 516
imp 17952 219
imp 17949 17953
imp 17947 17954
all 17955
all 17956
= 239 2670
imp 17958 89
all 17959
imp 17960 89
+ 2203 127
= 17962 976
* 2143 1
+ 17964 17
= 17965 976
imp 17966 219
imp 17963 17967
imp 17961 17968
all 17969
all 17970
all 17971
= 247 1425
= 250 1425
imp 17974 219
imp 17973 17975
imp 245 17976
all 17977
all 17978
all 17979
all 17980
spec 259 240 1841
spec 17981 142 17982
spec 17972 17 17983
spec 17957 127 17984
spec 17943 1 17985
spec 17930 5 17986
mp 17919 17987 1841
mp 251 17988 1841
mp 248 17989 1841
mp 123 4181 17990
= 1718 459
imp 17992 89
all 17993
imp 17994 89
= 17911 377
= 17913 377
imp 17997 689
imp 17996 17998
imp 17995 17999
= 3842 1371
imp 18001 89
all 18002
imp 18003 89
+ 1493 240
= 18005 464
+ 17937 142
= 18007 464
imp 18008 219
imp 18006 18009
imp 18004 18010
all 18011
= 3036 2143
imp 18013 89
all 18014
imp 18015 89
+ 1908 377
= 18017 516
imp 18018 17953
imp 18016 18019
all 18020
all 18021
spec 17972 127 17983
spec 18022 17 18023
spec 18012 5 18024
spec 18000 1 18025
mp 245 18026 1841
mp 248 18027 1841
mp 251 18028 1841
mp 219 17991 18029
subst 5080 5 1 18030 5082
subst 1409 1 5 18031 4314
refl 17598
law 18033
subst 17915 5 1 18032 18034
= 1 17924
refl 250
law 18037
subst 18036 250 240 1841 18038
subst 2888 250 17598 18035 18039
subst 17912 240 17598 18040 1841
mp 17901 17910 18041
mp 2370 1841 18042
intro 18043
gen 18044
mp 17900 1841 18045
intro 18046
dne 18047
mp 37 1841 18048
intro 18049
gen 18050
mp 270 1841 18051
intro 18052
dne 18053
intro 18054
mp 283 1841 1841
intro 18056
intro 18057
mp 285 1841 18058
intro 18059
dne 18060
mp 283 18055 18061
intro 18062
mp 285 1841 17674
intro 18064
dne 18065
mp 278 18063 18066
intro 18067
mp 286 18068 1841
intro 18069
mp 271 1841 1841
intro 18071
intro 18072
mp 273 1841 18073
intro 18074
dne 18075
mp 271 18070 18076
intro 18077
mp 265 1841 1841
intro 18079
intro 18080
mp 273 1841 18081
intro 18082
dne 18083
mp 265 18078 18084
intro 18085
mp 274 18086 1841
intro 18087
intro 18088
gen 18089
gen 18090
gen 18091
gen 18092
mp 292 17898 18093
intro 18094
s 17911
+ 18096 1
= 18097 17911
imp 18098 89
all 18099
imp 18100 89
spec 196 247 1841
+ 17924 1
= 18103 17911
imp 18104 89
all 18105
imp 18106 89
= 18097 17924
imp 18108 89
all 18109
imp 18110 89
+ 9556 240
s 18112
+ 18113 1
* 459 17
+ 18115 142
= 18114 18116
imp 18117 89
all 18118
imp 18119 89
+ 18116 1
= 18121 5
imp 18122 89
all 18123
imp 18124 89
= 18114 5
imp 18126 89
all 18127
imp 18128 89
imp 18125 18129
imp 18120 18130
* 1371 142
+ 18132 377
s 18133
+ 18134 1
= 18135 17
imp 18136 89
all 18137
imp 18138 89
= 18135 5
imp 18140 89
all 18141
imp 18142 89
imp 123 18143
imp 18139 18144
all 18145
s 247
spec 140 18147 1841
spec 18146 250 18148
spec 18131 247 18149
+ 9135 241
+ 18151 1
= 18152 17924
imp 18153 89
all 18154
imp 18155 89
= 18097 18151
imp 18157 89
all 18158
imp 18159 89
+ 9556 459
= 18114 18161
imp 18162 89
all 18163
imp 18164 89
+ 18161 1
= 18166 5
imp 18167 89
all 18168
imp 18169 89
imp 18170 18129
imp 18165 18171
spec 18146 17634 18148
spec 18172 250 18173
+ 9135 238
+ 18175 1
= 18176 18151
imp 18177 89
all 18178
imp 18179 89
= 18097 18175
imp 18181 89
all 18182
imp 18183 89
+ 9556 241
= 18114 18185
imp 18186 89
all 18187
imp 18188 89
+ 18185 1
= 18190 5
imp 18191 89
all 18192
imp 18193 89
imp 18194 18129
imp 18189 18195
+ 246 261
spec 18146 18197 18148
spec 18196 17634 18198
= 18147 18197
= 18096 1
imp 18201 18129
spec 125 18147 1841
spec 18202 18197 18203
= 1 18175
addS 246 127
law 18206
refl 18197
law 18208
subst 18205 18197 18147 18207 18209
mp 18200 18204 18210
mp 18184 18199 18211
+ 9135 1
= 18213 9135
imp 18214 89
all 18215
imp 18216 89
+ 9556 1
= 18218 9556
imp 18219 89
all 18220
imp 18221 89
= 1718 5
imp 18223 89
all 18224
imp 18225 89
+ 9556 5
= 18190 18227
imp 18228 89
all 18229
imp 18230 89
imp 18226 18231
imp 18222 18232
+ 18132 1
= 18234 18132
imp 18235 89
all 18236
imp 18237 89
+ 18132 17
+ 18239 1
+ 18132 5
= 18240 18241
imp 18242 89
all 18243
imp 18244 89
imp 123 18245
imp 18238 18246
all 18247
+ 8136 1
= 18249 127
imp 18250 89
all 18251
imp 18252 89
+ 8136 17
+ 18254 1
= 18255 150
imp 18256 89
all 18257
imp 18258 89
imp 123 18259
imp 18253 18260
all 18261
all 18262
spec 159 246 1841
spec 18263 246 18264
spec 18248 261 18265
spec 18233 238 18266
spec 107 246 1841
mp 18217 18267 18268
mp 245 18269 1841
mp 18180 18212 18270
mp 18160 18174 18271
+ 536 1
= 18273 17924
imp 18274 89
all 18275
imp 18276 89
= 18152 536
imp 18278 89
all 18279
imp 18280 89
= 18166 18115
imp 18282 89
all 18283
imp 18284 89
+ 18115 1
= 18286 5
imp 18287 89
all 18288
imp 18289 89
imp 18290 18170
imp 18285 18291
+ 18132 1371
+ 18293 1
= 18294 17
imp 18295 89
all 18296
imp 18297 89
= 18294 5
imp 18299 89
all 18300
imp 18301 89
imp 123 18302
imp 18298 18303
all 18304
spec 140 17634 1841
spec 18305 249 18306
spec 18292 250 18307
* 241 183
+ 18309 1
= 18310 536
imp 18311 89
all 18312
imp 18313 89
= 18152 18309
imp 18315 89
all 18316
imp 18317 89
* 459 261
= 18166 18319
imp 18320 89
all 18321
imp 18322 89
+ 18319 1
= 18324 5
imp 18325 89
all 18326
imp 18327 89
imp 18328 18170
imp 18323 18329
spec 18305 17630 18306
spec 18330 249 18331
= 17634 17630
= 18151 1
imp 18334 18170
spec 125 17634 1841
spec 18335 17630 18336
= 1 18309
mulS 238 5
law 18339
refl 17630
law 18341
subst 18338 17630 17634 18340 18342
mp 18333 18337 18343
mp 18318 18332 18344
= 18324 1493
imp 18346 89
all 18347
imp 18348 89
imp 6681 18349
imp 9555 18350
= 3036 1371
imp 18352 89
all 18353
imp 18354 89
* 1371 17
+ 18356 1
= 18357 1908
imp 18358 89
all 18359
imp 18360 89
imp 123 18361
imp 18355 18362
all 18363
= 2144 127
imp 18365 89
all 18366
imp 18367 89
* 2143 17
+ 18369 1
= 18370 163
imp 18371 89
all 18372
imp 18373 89
imp 123 18374
imp 18368 18375
all 18376
all 18377
spec 172 238 1841
spec 18378 238 18379
spec 18364 6 18380
spec 18351 1 18381
mp 9551 18382 9594
mp 201 18383 1841
mp 18314 18345 18384
mp 18281 18308 18385
= 250 250
spec 18275 17 1841
mp 18387 18388 18038
intro 18389
mp 18277 18386 18390
mp 18156 18272 18391
mp 18111 18150 18392
= 250 247
= 17924 1
imp 18395 18125
spec 125 250 1841
spec 18396 247 18397
= 1 17911
refl 247
law 18400
subst 18399 247 240 1841 18401
subst 18395 240 247 18402 1841
mp 18394 18398 18403
mp 18107 18393 18404
mp 18101 18102 18405
intro 18406
imp 219 89
spec 236 1 1841
spec 235 5 18409
mp 18408 18410 1841
mp 201 18407 18411
intro 18412
dne 18413
intro 18414
intro 18415
intro 18416
gen 18417
gen 18418
gen 18419
gen 18420
gen 18421
gen 18422
mp 260 18095 18423
intro 18424
imp 1409 89
spec 224 5 14105
imp 697 689
spec 221 5 1841
spec 18428 1 18429
mp 215 18430 1841
mp 219 18427 18431
subst 1409 1 5 1841 4314
mp 119 5934 18433
mp 123 1841 18434
intro 18435
mp 18426 18432 18436
intro 18437
gen 18438
gen 18439
mp 237 18425 18440
intro 18441
spec 8656 1 8657
spec 6683 5 18443
spec 7922 1 7923
mp 123 18445 1841
mp 202 18446 1841
mp 201 18444 18447
mp 219 18448 1841
mp 8634 8635 18449
intro 18450
dne 18451
intro 18452
intro 18453
gen 18454
gen 18455
mp 230 18442 18456
intro 18457
mp 207 16959 1841
= 239 127
imp 18460 89
all 18461
imp 18462 89
spec 18461 1 1841
+ 238 5
= 18465 1
= 1 148
refl 150
law 18468
subst 18467 150 17 1841 18469
subst 8963 17 150 18470 8972
= 18465 143
+ 51 6508
+ 127 208
+ 142 6
= 1 18475
= 18475 1
+ 142 12442
= 18478 1
+ 51 6448
= 18480 430
spec 6742 1 6743
refl 6424
law 18483
subst 18481 128 6508 18482 18484
spec 6750 1 6756
subst 18479 6424 18473 18485 18486
= 18475 143
refl 18474
law 18489
subst 18488 208 430 14880 18490
subst 18477 6423 18473 18487 18491
subst 18476 18474 18473 18492 18490
+ 6485 1
+ 6421 5
= 18495 1
+ 6421 1
= 18497 6749
spec 14274 127 14275
spec 18498 1 18499
subst 18496 6424 18473 18485 18500
= 18465 13
refl 401
law 18503
subst 18502 261 6485 13274 18504
subst 18466 18494 18473 18501 18505
subst 18466 18473 18474 18493 18506
subst 18472 208 5 15613 18507
subst 18466 150 17 18471 18508
mp 6674 18464 18509
intro 18510
mp 18463 1841 18511
intro 18512
gen 18513
mp 211 18459 18514
intro 18515
dne 18516
mp 6677 1841 18517
intro 18518
= 127 128
= 1 6516
refl 5921
law 18522
subst 18521 5921 17 6033 18523
subst 18520 0 1 5406 18524
subst 9124 25 5 1841 18525
mp 37 1841 18526
intro 18527
dne 18528
mp 6677 1841 18529
intro 18530
mp 207 18519 18531
intro 18532
dne 18533
mp 6677 1841 18534
intro 18535
gen 18536
mp 122 1841 18537
intro 18538
dne 18539
intro 18540
intro 18541
gen 18542
gen 18543
mp 226 18458 18544
intro 18545
imp 201 89
= 8 183
imp 18548 89
all 18549
imp 18550 89
imp 18547 18551
all 18552
imp 221 18553
all 18554
imp 112 89
imp 18556 16394
all 18557
ind 221
mp 112 1841 5483
intro 18560
dne 18561
intro 18562
gen 18563
mp 18558 18559 18564
= 25 261
imp 18566 89
all 18567
imp 18568 89
spec 189 17 6722
imp 16448 732
spec 18571 1 1841
= 239 6
imp 18573 89
all 18574
imp 18575 89
imp 908 18576
spec 190 17 1841
spec 18577 1 18578
mp 136 18579 1841
subst 8653 208 5 15613 18580
mp 6677 1841 18581
intro 18582
mp 697 18572 18583
mp 689 18570 18584
subst 16444 208 5 15613 18585
mp 18569 1841 18586
intro 18587
gen 18588
mp 211 18459 18589
intro 18590
dne 18591
mp 18551 1841 18592
intro 18593
spec 112 6 1841
subst 16377 0 1 5406 18595
mp 18551 1841 18596
intro 18597
mp 207 18594 18598
intro 18599
dne 18600
intro 18601
gen 18602
intro 18603
gen 18604
mp 18555 18565 18605
mp 222 18546 18606
intro 18607
= 208 0
imp 18609 89
= 6 208
imp 18611 89
all 18612
imp 18613 89
imp 18610 18614
imp 213 18615
all 18616
= 0 0
imp 18618 89
= 0 208
imp 18620 89
all 18621
imp 18622 89
imp 18619 18623
ind 213
mp 18618 1841 2364
intro 18626
dne 18627
intro 18628
mp 18624 18625 18629
spec 18612 1 1841
mp 6688 18631 6694
intro 18632
intro 18633
intro 18634
gen 18635
mp 18617 18630 18636
mp 214 18608 18637
intro 18638
mp 201 18444 1841
spec 124 5 6040
subst 5080 5 1 1841 5082
mp 1409 18641 18642
mp 219 18640 18643
mp 8634 8635 18644
intro 18645
intro 18646
gen 18647
gen 18648
mp 205 18639 18649
intro 18650
nz 1
law 18652
+ 5 208
= 18654 6038
+ 1 6
= 18656 8611
= 6 0
imp 18657 18658
+ 1 183
= 18660 13
= 183 5
imp 18661 18662
all 18663
spec 46 208 1841
spec 18664 0 18665
spec 18659 5 18666
+ 17 6
= 18668 1
subst 14822 5 6038 6047 1841
+ 17 12442
= 18671 1
+ 17 430
= 18673 14831
spec 12527 51 12528
spec 18674 1 18675
subst 18672 13739 14819 14829 18676
= 18668 25
refl 18654
law 18679
subst 18678 208 430 14880 18680
subst 18669 13738 14819 18677 18681
subst 18669 14819 7 14857 18682
subst 18669 7 6038 18670 18683
mp 18655 18667 18684
mp 18609 18653 18685
mp 89 1841 18686
intro 18687
gen 18688
mp 194 1841 18689
intro 18690
dne 18691
intro 18692
gen 18693
mp 197 18651 18694
intro 18695
spec 16728 1 1841
+ 261 5
= 18698 208
= 1 150
refl 25
law 18701
subst 18700 25 5 1841 18702
subst 5080 5 25 18703 5082
= 18698 1
+ 51 42
s 25
s 150
= 1 18708
= 18708 1
+ 42 51
+ 5 127
+ 18712 51
= 18713 1
+ 1 6483
spec 13740 17 13742
+ 1 6507
+ 5 6512
= 18718 8
refl 18717
law 18720
subst 18719 6507 6483 6511 18721
+ 18712 1
= 18723 12525
spec 22 17 12226
spec 18724 51 18725
subst 18714 18717 18715 18722 18726
subst 18714 18715 18706 18716 18727
s 42
= 1 18713
+ 42 0
s 18731
+ 18712 0
s 18733
= 18734 208
add0 42
law 18736
refl 18732
law 18738
subst 18735 18731 42 18737 18739
addS 42 0
law 18741
subst 18714 18732 18729 18740 18742
refl 18711
law 18744
subst 18730 18711 18729 18743 18745
= 18708 208
spec 6509 1 6510
refl 18707
law 18749
subst 18747 25 42 18748 18750
subst 18710 18729 18711 18746 18751
subst 18710 18711 18706 18728 18752
subst 18709 18707 18706 18753 18750
+ 6485 5
= 18755 1
+ 51 150
= 18757 430
refl 14831
law 18759
subst 18758 25 42 18748 18760
= 18494 6424
spec 14274 17 14275
spec 18762 1 18763
subst 18756 14831 18706 18761 18764
= 18698 13
refl 184
law 18767
subst 18766 183 6483 6528 18768
subst 18705 14830 18706 18765 18769
subst 18705 18706 18707 18754 18770
subst 18699 25 5 18704 18771
mp 185 18697 18772
intro 18773
mp 16730 1841 18774
intro 18775
gen 18776
mp 122 1841 18777
intro 18778
dne 18779
intro 18780
gen 18781
gen 18782
mp 191 18696 18783
intro 18784
spec 145 1 1841
+ 128 5
= 18787 18
= 6449 128
= 6448 127
imp 18789 18790
= 10474 8
= 5649 5
imp 18792 18793
all 18794
spec 40 128 1841
spec 18795 17 18796
spec 18791 5 18797
+ 6448 17
= 18799 1
+ 1 18712
+ 148 5
= 1 18802
= 18802 1
+ 6411 5
= 18805 1
+ 5 6508
spec 32 127 12543
+ 17 6448
= 18809 25
refl 12525
law 18811
subst 18810 128 6508 18482 18812
+ 6411 1
+ 17 143
= 18814 18815
spec 12183 127 12184
spec 18816 1 18817
subst 18806 12525 18807 18813 18818
subst 18806 18807 18801 18808 18819
= 18802 13
spec 6742 5 6743
refl 174
law 18823
subst 18821 150 18712 18822 18824
subst 18804 18723 18801 18820 18825
subst 18803 174 18801 18826 18824
+ 6508 5
+ 5 142
+ 18829 17
= 18830 1
+ 1 150
+ 5 148
= 18833 8
refl 18832
law 18835
subst 18834 150 18712 18822 18836
+ 18829 1
= 18838 6427
spec 22 127 12226
spec 18839 5 18840
subst 18831 18832 18801 18837 18841
= 18799 42
refl 18787
law 18844
subst 18843 128 6508 18482 18845
subst 18800 18828 18801 18842 18846
subst 18800 18801 174 18827 18847
subst 18800 174 18 1841 18848
mp 18788 18798 18849
mp 129 18786 18850
intro 18851
mp 147 1841 18852
intro 18853
gen 18854
mp 177 1841 18855
intro 18856
dne 18857
intro 18858
gen 18859
gen 18860
gen 18861
mp 182 18785 18862
intro 18863
* 240 127
+ 18865 1
= 18866 161
imp 18867 89
all 18868
imp 18869 89
* 377 142
+ 18871 1
= 18872 18865
imp 18873 89
all 18874
imp 18875 89
+ 3377 12768
+ 18865 18877
= 18878 161
spec 18874 18877 1841
+ 2518 64
+ 18871 18881
= 18882 563
= 1 6592
refl 824
law 18885
subst 18884 824 142 1841 18886
subst 1690 142 824 18887 3379
* 6592 5
+ 2518 18889
+ 18871 18890
* 6592 1
= 18891 18892
= 1 6448
refl 128
law 18895
subst 18894 128 17 1841 18896
subst 8963 17 128 18897 8972
= 18891 1
+ 3377 1011
+ 12109 18900
+ 64 18901
* 824 128
* 6592 6448
= 1 18904
= 18904 1
+ 5 240
* 18907 6508
+ 17 377
* 18909 18829
= 18910 1
+ 64 3377
+ 12109 1011
+ 18912 18913
+ 12918 2518
+ 378 2629
+ 18915 18916
= 18917 1
+ 3377 18913
+ 64 18919
+ 2518 18916
+ 12918 18921
= 18922 12935
+ 2518 12153
+ 378 14259
= 18924 18925
spec 15287 12109 15288
spec 18926 1011 18927
refl 18920
law 18929
subst 18923 18919 18901 18928 18930
+ 18915 1
+ 12918 14259
= 18932 18933
spec 13045 3377 13046
spec 18934 18913 18935
subst 18918 18920 18902 18931 18936
* 5 6508
* 240 6508
+ 18938 18939
* 17 18829
* 377 18829
+ 18941 18942
= 18943 1
+ 18912 18939
+ 18915 18942
= 18946 18932
= 18942 1
+ 1858 18865
+ 1773 18871
= 18950 1
+ 12109 18865
+ 378 18871
= 18953 12153
spec 12748 127 12749
refl 18952
law 18956
subst 18954 18865 1011 18955 18957
+ 1 18871
= 18950 18959
refl 18949
law 18961
subst 18960 1858 12109 12750 18962
subst 18951 18952 18913 18958 18963
* 377 8
+ 1773 1775
= 18965 18966
* 464 8
+ 1805 1807
= 18968 18969
all 18970
spec 74 240 1841
spec 18971 1 18972
spec 18967 127 18973
subst 18948 18949 18913 18964 18974
refl 18945
law 18976
subst 18947 18939 18913 18975 18977
+ 1 18942
= 18943 18979
= 18941 1
+ 59 3377
+ 69 2518
= 18983 15126
refl 18982
law 18985
subst 18984 59 64 14319 18986
spec 12294 1 12295
spec 72 127 18988
subst 18981 18982 18912 18987 18989
refl 18940
law 18991
subst 18980 18938 18912 18990 18992
subst 18944 18945 18914 18978 18993
* 18909 1
+ 70 1775
= 18995 18996
* 150 1
+ 663 59
= 18998 18999
all 19000
spec 80 5 1841
spec 19001 240 19002
spec 18997 6508 19003
subst 18911 18940 18914 18994 19004
subst 18911 18914 18902 18937 19005
* 18907 128
* 18909 6448
= 19008 18995
refl 19007
law 19010
subst 19009 128 6508 18482 19011
* 1 6448
= 18904 19013
spec 12387 5 12388
refl 18903
law 19016
subst 19014 824 18907 19015 19017
subst 18906 19007 18908 19012 19018
subst 18906 18908 18902 19006 19019
subst 18905 18903 18902 19020 19017
+ 12109 3377
+ 64 19022
+ 1011 19023
+ 378 2518
+ 12918 19025
+ 2629 19026
= 19027 1
+ 1011 19022
+ 64 19029
+ 2629 19025
+ 12918 19031
= 19032 12935
= 19031 1
+ 1011 3377
+ 12109 19035
+ 2629 2518
+ 378 19037
= 19038 12153
+ 2629 1
+ 1 2629
= 19040 19041
spec 15 1011 1841
spec 19042 3377 19043
refl 19036
law 19045
subst 19039 19035 18900 19044 19046
+ 2629 12153
+ 378 19040
= 19048 19049
+ 3568 8
+ 3568 1
+ 5 19052
= 19051 19053
all 19054
spec 34 1011 1841
spec 19055 12109 19056
spec 19050 3377 19057
subst 19034 19036 18901 19047 19058
refl 19030
law 19060
subst 19033 19029 18901 19059 19061
+ 2629 12935
+ 12918 19040
= 19063 19064
spec 19055 64 19056
spec 19065 19022 19066
subst 19028 19030 18902 19062 19067
* 824 1
+ 3377 19069
+ 1011 19070
+ 2629 18890
= 19072 19040
= 18890 1
+ 64 12109
+ 3377 19075
+ 12918 378
+ 2518 19077
= 19078 1
+ 3377 12109
+ 64 19080
+ 2518 378
+ 12918 19082
= 19083 12935
spec 15127 12109 15128
refl 19081
law 19086
subst 19084 19080 19022 19085 19087
+ 2518 12935
= 19089 18933
spec 15287 64 15288
spec 19090 12109 19091
subst 19079 19081 19023 19088 19092
= 18890 14259
= 18889 1
* 18907 1
* 18909 5
= 19097 1
+ 59 1858
+ 69 1773
= 19100 1
+ 64 1858
+ 12918 1773
= 19103 12935
refl 19102
law 19105
subst 19104 1858 12109 12750 19106
= 19100 12754
refl 19099
law 19109
subst 19108 59 64 14319 19110
subst 19101 19102 19075 19107 19111
spec 18997 1 19003
subst 19098 19099 19075 19112 19113
= 18889 64
refl 19069
law 19116
subst 19115 824 18907 19015 19117
subst 19095 19096 19075 19114 19118
refl 19070
law 19120
subst 19094 19069 19075 19119 19121
subst 19074 19076 19023 19093 19122
refl 19071
law 19124
subst 19073 19070 19023 19123 19125
+ 1 18890
= 18891 19127
+ 18865 19070
refl 19129
law 19130
subst 19128 18865 1011 18955 19131
subst 18899 19071 19024 19126 19132
subst 18899 19024 18902 19068 19133
subst 18899 18902 18903 19021 19134
subst 18893 128 17 18898 19135
subst 18883 824 142 18888 19136
mp 18879 18880 19137
intro 19138
mp 18876 1841 19139
intro 19140
gen 19141
mp 131 1841 19142
intro 19143
dne 19144
mp 18870 1841 19145
intro 19146
gen 19147
mp 146 1841 19148
intro 19149
dne 19150
intro 19151
intro 19152
gen 19153
gen 19154
gen 19155
gen 19156
mp 173 18864 19157
intro 19158
+ 6413 1
= 19160 148
imp 19161 89
all 19162
imp 19163 89
+ 1442 1
= 19165 6413
imp 19166 89
all 19167
imp 19168 89
+ 6413 8
= 19170 148
spec 19167 8 1841
+ 1442 18
= 19173 6508
= 19173 6593
= 19173 1
+ 5 6418
+ 1 19177
+ 824 128
+ 6592 6448
= 1 19180
= 19180 1
+ 18907 6508
+ 18909 18829
= 19184 1
+ 1 6418
+ 5 19186
spec 32 6418 12543
+ 240 6508
+ 5 19189
+ 377 18829
+ 17 19191
= 19192 25
= 19191 1
+ 1 6413
+ 5 1442
= 19196 8
spec 12387 127 12388
refl 19195
law 19199
subst 19197 6413 6418 19198 19200
+ 464 8
+ 5 2879
= 19202 19203
all 19204
spec 34 240 1841
spec 19205 1 19206
spec 6499 127 19207
subst 19194 19195 19186 19201 19208
refl 19190
law 19210
subst 19193 19189 19186 19209 19211
+ 18909 1
+ 17 2874
= 19213 19214
spec 12183 240 12184
spec 19215 6508 19216
subst 19185 19190 19187 19212 19217
subst 19185 19187 19178 19188 19218
+ 18907 128
+ 18909 6448
= 19221 19213
refl 19220
law 19223
subst 19222 128 6508 18482 19224
+ 1 6448
= 19180 19226
refl 19179
law 19228
subst 19227 824 18907 19015 19229
subst 19182 19220 19183 19225 19230
subst 19182 19183 19178 19219 19231
subst 19181 19179 19178 19232 19229
+ 6418 13
+ 142 377
+ 19235 12235
= 19236 1
+ 1 18907
+ 127 19238
+ 5 18909
+ 142 19240
= 19241 1
+ 127 18907
+ 1 19243
+ 142 18909
+ 5 19245
= 19246 8
+ 142 25
= 19248 18815
spec 6754 5 6755
spec 19249 240 19250
refl 19244
law 19252
subst 19247 19243 19177 19251 19253
spec 6428 18907 12686
subst 19242 19244 19178 19254 19255
+ 240 13
+ 127 19257
+ 377 12235
+ 142 19259
= 19260 143
= 19259 1
+ 1 824
+ 5 6592
= 19264 8
refl 19263
law 19266
subst 19265 824 18907 19015 19267
spec 6499 5 19207
subst 19262 19263 19238 19268 19269
refl 19258
law 19271
subst 19261 19257 19238 19270 19272
+ 19235 1
+ 142 2874
= 19274 19275
+ 824 1
= 19277 6751
all 19278
spec 23 127 1841
spec 19279 240 19280
spec 19276 13 19281
subst 19237 19258 19239 19273 19282
subst 19237 19239 19178 19256 19283
+ 6418 8
+ 19235 18
= 19286 19274
refl 19285
law 19288
subst 19287 8 13 12485 19289
+ 1 18
= 19173 19291
refl 19170
law 19293
subst 19292 6413 6418 19198 19294
subst 19176 19285 19234 19290 19295
subst 19176 19234 19178 19284 19296
subst 19176 19178 19179 19233 19297
subst 19175 128 17 18898 19298
subst 19174 824 142 18888 19299
mp 19171 19172 19300
intro 19301
mp 19169 1841 19302
intro 19303
gen 19304
mp 131 1841 19305
intro 19306
dne 19307
mp 19164 1841 19308
intro 19309
gen 19310
mp 146 1841 19311
intro 19312
dne 19313
intro 19314
intro 19315
gen 19316
gen 19317
gen 19318
gen 19319
mp 160 19159 19320
intro 19321
= 6426 17
spec 16642 8 1841
+ 240 18
= 19325 1
= 19325 13
= 1 5649
subst 19328 6448 127 1841 10599
refl 127
law 19330
subst 14061 127 6448 19329 19331
+ 1 18829
+ 5649 5
= 1 19334
= 19334 1
+ 10767 5
= 19337 1
+ 5 6741
spec 32 142 12543
+ 17 824
= 19341 25
spec 6439 1 6440
refl 6427
law 19344
subst 19342 143 6741 19343 19345
+ 10767 1
+ 17 2869
= 19347 19348
spec 12183 142 12184
spec 19349 1 19350
subst 19338 6427 19339 19346 19351
subst 19338 19339 19333 19340 19352
= 19334 13
spec 6439 5 6440
refl 6449
law 19356
subst 19354 6448 18829 19355 19357
subst 19336 18838 19333 19353 19358
subst 19335 6449 19333 19359 19357
+ 142 13
+ 240 12235
= 19362 1
+ 5 5649
= 19364 8
refl 19226
law 19366
subst 19365 6448 18829 19355 19367
spec 6500 1 6501
spec 6753 5 19369
subst 19363 19226 19333 19368 19370
= 19325 2869
refl 6426
law 19373
subst 19372 8 13 12485 19374
subst 19326 19361 19333 19371 19375
subst 19326 19333 6449 19360 19376
subst 19327 6448 127 19332 19377
subst 19326 128 17 18898 19378
mp 19323 19324 19379
intro 19380
mp 16644 1841 19381
intro 19382
gen 19383
mp 131 1841 19384
intro 19385
dne 19386
mp 6117 1841 19387
intro 19388
gen 19389
mp 131 1841 19390
intro 19391
dne 19392
intro 19393
intro 19394
gen 19395
gen 19396
gen 19397
mp 141 19322 19398
intro 19399
= 6038 1
spec 121 0 1841
= 5921 1
subst 19403 5 1 1841 6044
mp 19401 19402 19404
intro 19405
intro 19406
gen 19407
gen 19408
mp 126 19400 19409
intro 19410
= 14862 208
spec 115 51 1841
subst 1407 208 430 14880 6694
subst 14866 430 208 19414 14864
mp 19412 19413 19415
intro 19416
gen 19417
mp 118 19411 19418
intro 19419
spec 110 1 1841
spec 3 1 1841
mp 3 19421 19422
intro 19423
gen 19424
mp 113 19420 19425
intro 19426
= 8611 1
spec 105 0 1841
mp 19428 19429 14870
intro 19430
gen 19431
mp 108 19427 19432
intro 19433
* 1 0
= 19435 0
spec 100 0 1841
mul0 1
law 19438
mp 19436 19437 19439
intro 19440
gen 19441
mp 103 19434 19442
intro 19443
spec 95 1 1841
mp 56 19445 8682
intro 19446
gen 19447
mp 98 19444 19448
intro 19449
spec 90 51 1841
mp 53 19451 12339
intro 19452
gen 19453
mp 93 19450 19454
intro 19455
* 69 208
* 5 208
* 17 19458
= 19457 19459
imp 84 19460
all 19461
* 59 0
* 5 19435
= 19463 19464
ind 84
* 69 0
= 19467 1
* 5 0
= 5498 70
= 1 19469
refl 19435
law 19472
subst 19471 19435 0 19439 19473
refl 19469
law 19475
subst 19470 0 19435 19474 19476
= 1 5498
mul0 5
law 19479
subst 19478 19469 0 19480 19476
subst 2354 19469 19464 19477 19481
mul0 59
law 19483
subst 19468 0 19464 19482 19484
mp 19465 19466 19485
* 717 6
= 19487 1
+ 82 69
* 717 5
+ 19490 717
= 19491 1
+ 83 69
+ 15535 717
= 19494 1
+ 59 5
* 17 19496
+ 69 17
* 127 19498
= 19499 663
* 17 6
= 1 19501
mulS 5 1
law 19503
refl 19458
law 19505
subst 19502 19458 19496 19504 19506
refl 19497
law 19508
subst 19500 19496 19458 19507 19509
= 1 19499
+ 69 1
* 127 19512
+ 15535 663
= 19513 19514
spec 13111 59 13112
spec 19515 5 19516
subst 19511 19497 19493 19517 19509
subst 19495 19497 19459 19510 19518
= 19491 14624
refl 19489
law 19521
subst 19520 82 83 1841 19522
subst 19492 19493 19459 19519 19523
mulS 69 1
law 19525
subst 19488 19489 19459 19524 19526
intro 19527
gen 19528
mp 19462 19486 19529
gen 19530
gen 19531
mp 87 19456 19532
intro 19533
* 1471 5
= 19535 1
* 1 18
* 5 1471
= 19538 1
+ 2516 64
+ 3377 12918
= 19541 1
+ 70 64
+ 163 12918
= 19544 5441
spec 66 1 1841
spec 65 5 19546
refl 19543
law 19548
subst 19545 64 59 19547 19549
+ 1 12918
= 19541 19551
spec 65 17 19546
refl 19540
law 19554
subst 19552 2516 70 19553 19555
subst 19542 19543 77 19550 19556
* 5 128
+ 3377 59
= 19558 19559
spec 73 17 12331
spec 19560 5 19561
subst 19539 19540 77 19557 19562
* 1471 1
* 1 1471
= 19564 19565
spec 66 18 1841
spec 19566 1 19567
subst 19536 19537 77 19563 19568
gen 19569
gen 19570
gen 19571
mp 81 19534 19572
intro 19573
* 17 18654
* 17 208
+ 69 19576
= 19575 19577
imp 72 19578
all 19579
* 5 8611
+ 59 19469
= 19581 19582
ind 72
* 17 6038
= 19585 1
= 69 1
+ 59 0
+ 69 0
= 19589 19512
refl 19588
law 19591
subst 19590 0 19469 19481 19592
= 1 19589
add0 59
law 19595
subst 19594 19588 59 19596 19592
subst 19587 19588 19582 19593 19597
= 19585 70
refl 19581
law 19600
subst 19599 8611 1 14870 19601
subst 19586 59 19582 19598 19602
mp 19583 19584 19603
* 127 18668
= 19605 1
* 17 9
s 18
* 127 19608
= 19609 1
+ 68 17
* 127 18
+ 19612 127
= 19613 1
+ 71 17
+ 717 163
+ 19616 127
= 19617 1
+ 70 17
+ 69 19619
+ 163 127
+ 717 19621
+ 717 1
= 19622 19623
* 127 6
= 1 19625
mulS 17 1
law 19627
refl 19576
law 19629
subst 19626 19576 19619 19628 19630
refl 19620
law 19632
subst 19624 19619 19576 19631 19633
+ 19616 1
+ 717 5441
= 19635 19636
+ 12890 5
+ 19638 1
+ 12890 8
= 19639 19640
all 19641
spec 23 69 1841
spec 19642 70 19643
spec 19637 17 19644
subst 19618 19620 19577 19634 19645
= 19613 6508
refl 19611
law 19648
subst 19647 68 71 1841 19649
subst 19614 19615 19577 19646 19650
mulS 17 8
law 19652
subst 19610 19611 19577 19651 19653
= 19605 663
addS 5 1
law 19656
refl 19575
law 19658
subst 19655 18654 9 19657 19659
subst 19606 19607 19577 19654 19660
intro 19661
gen 19662
mp 19580 19604 19663
gen 19664
gen 19665
mp 75 19574 19666
intro 19667
= 19458 17377
imp 65 19669
all 19670
= 19435 48
ind 65
= 19469 1
subst 5426 48 0 5424 5428
subst 19674 0 48 19675 19439
mp 19672 19673 19676
= 19501 1
= 19498 1
+ 64 5
* 6 17
= 1 19681
spec 62 1 1841
spec 61 5 19683
refl 17377
law 19685
subst 19682 17377 19680 19684 19686
= 19498 42
refl 19496
law 19689
subst 19688 59 64 1841 19690
subst 19679 19680 17377 19687 19691
subst 19678 19496 17377 19692 19504
intro 19693
gen 19694
mp 19671 19677 19695
gen 19696
mp 67 19668 19697
intro 19698
* 6 208
+ 19458 208
= 19700 19701
imp 61 19702
all 19703
+ 19435 0
= 17518 19705
ind 61
= 17522 1
+ 19469 0
= 1 19709
add0 19435
law 19711
refl 19705
law 19713
subst 19710 19705 19435 19712 19714
subst 2354 19435 19705 19715 19474
subst 19708 0 19705 19716 17526
mp 19706 19707 19717
* 183 6
= 19719 1
+ 15091 183
= 19721 1
+ 60 6
+ 69 5
+ 19724 183
= 19725 1
+ 60 5
s 19727
+ 19724 17
s 19729
= 19730 1
+ 19496 1
s 19732
+ 19498 5
s 19734
= 19735 1
+ 19496 208
+ 19498 6
= 19738 18656
refl 19737
law 19740
subst 19739 19496 19458 19507 19741
= 1 19738
addS 19496 1
law 19744
subst 19743 19737 19733 19745 19741
subst 19736 19737 19701 19742 19746
= 19730 208
+ 19724 1
+ 19512 5
= 19749 19750
+ 807 1
+ 19623 5
= 19752 19753
all 19754
spec 29 59 1841
spec 19755 1 19756
spec 19751 5 19757
refl 19728
law 19759
subst 19748 19727 19732 19758 19760
subst 19731 19733 19701 19747 19761
addS 60 5
law 19763
subst 19726 19728 19701 19762 19764
= 19721 18660
subst 19766 58 60 1841 17645
subst 19722 19723 19701 19765 19767
mulS 6 1
law 19769
subst 19720 17643 19701 19768 19770
intro 19771
gen 19772
mp 19704 19718 19773
gen 19774
mp 63 19699 19775
intro 19776
* 51 208
= 19778 208
imp 56 19779
all 19780
= 8511 0
ind 56
mp 19782 19783 8591
* 51 6
= 19785 1
+ 55 51
+ 358 51
= 19788 1
+ 55 0
s 19790
+ 358 0
s 19792
= 19793 1
s 55
= 359 208
refl 19795
law 19797
subst 19796 55 1 1841 19798
= 19793 208
add0 55
law 19801
refl 19791
law 19803
subst 19800 19790 55 19802 19804
subst 19794 19795 208 19799 19805
addS 55 0
law 19807
subst 19789 19791 208 19806 19808
mulS 51 1
law 19810
subst 19786 19787 208 19809 19811
intro 19812
gen 19813
mp 19781 19784 19814
mp 57 19777 19815
intro 19816
= 12277 1
+ 19435 1
+ 19469 5
= 19820 1
= 19820 13
refl 19819
law 19823
subst 19822 19435 0 19439 19824
subst 19821 2 1 19422 19825
mulS 1 0
law 19827
subst 19818 19819 1 19826 19828
gen 19829
mp 54 19817 19830
intro 19831
* 0 208
= 19833 0
imp 49 19834
all 19835
* 0 0
= 19837 0
ind 49
mul0 0
law 19840
mp 19838 19839 19841
* 0 6
= 19843 1
+ 48 0
+ 5425 0
= 19846 1
add0 48
law 19848
subst 19847 48 0 1841 19849
mulS 0 1
law 19851
subst 19844 19845 0 19850 19852
intro 19853
gen 19854
mp 19836 19842 19855
mp 50 19832 19856
intro 19857
= 128 25
imp 19859 2370
= 143 8
= 142 5
imp 19861 19862
all 19863
spec 40 17 1841
spec 19864 5 19865
spec 19860 1 19866
= 150 1
= 18712 1
spec 14 5 14863
subst 19869 13 8 19870 1841
subst 19868 42 8 19871 18748
mp 36 19867 19872
intro 19873
gen 19874
gen 19875
gen 19876
mp 47 19858 19877
intro 19878
+ 17 208
= 19880 18654
imp 19881 37
imp 38 19882
all 19883
= 6038 8611
imp 19885 119
ind 38
subst 19403 8611 1 14870 1841
subst 4177 6038 1 19888 6047
intro 19889
mp 19886 19887 19890
= 18707 9
inj 25 8
law 19893
+ 127 6
= 19895 1
subst 19896 18654 9 19657 1841
= 1 19895
addS 17 1
law 19899
refl 19880
law 19901
subst 19898 19880 18707 19900 19902
subst 18710 19880 9 19897 19903
mp 19892 19894 19904
mp 36 1841 19905
intro 19906
intro 19907
gen 19908
mp 19884 19891 19909
gen 19910
gen 19911
mp 41 19879 19912
intro 19913
+ 127 18
= 19915 1
+ 1471 5
= 19917 1
+ 12235 1
+ 6731 1
= 19920 12962
spec 12183 17 12184
spec 19921 1 19922
= 19917 13
spec 6509 5 6510
refl 19
law 19926
subst 19924 18 12235 19925 19927
subst 19918 19919 31 19923 19928
= 1 19917
+ 1471 1
= 19931 12961
spec 6451 5 6452
spec 19932 1 19933
subst 19930 19 20 19934 19927
subst 19916 19 31 19929 19935
gen 19936
gen 19937
gen 19938
mp 35 19914 19939
intro 19940
+ 17 13
+ 150 17
= 1 19943
spec 6451 1 6452
spec 12182 5 19945
refl 26
law 19947
subst 19944 26 19942 19946 19948
= 19915 128
refl 20
law 19951
subst 19950 8 13 12485 19952
subst 19916 19942 26 19949 19953
subst 19918 20 26 19954 19934
gen 19955
gen 19956
gen 19957
mp 30 19941 19958
intro 19959
+ 18 208
+ 17 18654
= 19961 19962
imp 21 19963
all 19964
+ 8 0
+ 5 8611
= 19966 19967
ind 21
+ 18 0
= 19970 1
= 18 25
refl 8611
law 19973
subst 6039 8611 1 14870 19974
refl 8
law 19976
subst 19972 1 8611 19975 19977
add0 8
law 19979
subst 19971 8 19967 19978 19980
mp 19968 19969 19981
+ 1471 6
= 19983 1
s 19
s 19917
= 19986 1
s 20
s 19915
= 19989 1
+ 17 9
+ 127 19608
= 19992 128
= 1 18668
subst 19994 18654 9 19657 18680
refl 19991
law 19996
subst 19993 9 18654 19995 19997
= 1 19992
addS 17 8
law 20000
subst 19999 19991 19988 20001 19997
subst 19990 19991 19962 19998 20002
= 19986 208
refl 19985
law 20005
subst 20004 19 20 1841 20006
subst 19987 19988 19962 20003 20007
addS 18 1
law 20009
subst 19984 19985 19962 20008 20010
intro 20011
gen 20012
mp 19965 19982 20013
gen 20014
gen 20015
mp 24 19960 20016
intro 20017
= 18654 14814
imp 14 20019
all 20020
= 8611 2
ind 14
+ 0 5
= 1 20024
refl 2
law 20026
subst 20025 2 1 19422 20027
subst 19401 1 2 20028 14870
mp 20022 20023 20029
= 19608 1
s 13
= 1 14817
spec 11 1 1841
spec 10 5 20034
subst 20033 14814 20032 20035 14882
= 19608 208
refl 9
law 20038
subst 20037 8 13 1841 20039
subst 20031 20032 14814 20036 20040
subst 18669 9 14814 20041 19657
intro 20042
gen 20043
mp 20021 20030 20044
gen 20045
mp 16 20018 20046
intro 20047
+ 6 208
s 18654
= 20049 20050
imp 10 20051
all 20052
+ 208 0
= 20054 14867
ind 10
+ 6 0
= 20057 1
subst 18611 1 8611 19975 6694
add0 208
law 20060
subst 20058 208 14867 20059 20061
mp 20055 20056 20062
+ 183 6
= 20064 1
s 7
s 14820
= 20067 1
s 9
s 19608
= 20070 208
refl 20069
law 20072
subst 20071 9 18654 19995 20073
= 20067 208
refl 20066
law 20076
subst 20075 7 9 1841 20077
subst 20068 20069 20050 20074 20078
addS 6 1
law 20080
subst 20065 20066 20050 20079 20081
intro 20082
gen 20083
mp 20053 20063 20084
gen 20085
mp 12 20048 20086
intro 20087
+ 0 208
= 20089 208
imp 3 20090
all 20091
= 8608 0
ind 3
mp 20093 20094 8610
+ 0 6
= 20096 1
s 2
s 20024
= 20099 208
refl 20098
law 20101
subst 20100 2 1 1841 20102
addS 0 1
law 20104
subst 20097 20098 208 20103 20105
intro 20106
gen 20107
mp 20092 20095 20108
mp 4 20088 20109"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = (Nat.succ n0)) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = (Nat.succ n0))))) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = (Nat.succ n0)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ n0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ n0)))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ n0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ n0)))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (n2 * n0)) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n4)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n3 * n7)) = ((Nat.succ 0) + (n3 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, ((((n2 * n0) * n6) = n5) → False)) → False)) → ((((∀ n6 : Nat, ((((n2 * n0) * n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n4)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n3 * n7)) = ((Nat.succ 0) + (n3 * n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False)) → False)) → False) → False)) → False))))))))) → ((∀ n0 : Nat, (((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ n0)) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = (Nat.succ n0)) → False)) → False) → (((n1 = (Nat.succ 0)) → False) → (n1 = (Nat.succ n0))))) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ n0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ n0)))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n1)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ n0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ n0)))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n3) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n3) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ (n2 * n0)) + n6) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + (n2 * n0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((n3 + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))) → False)) → False) → False)) → False)))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((n4 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (n3 + n2)) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (n3 + n2)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n3 + n2)) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n0 * n7)) = (n5 + (n0 * n8))) → False)) → False) → False)) → False)))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((n4 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n3 + (n6 * n2))) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (n3 + (n6 * n2))) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n3 + (n6 * n2))) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + (n0 * n8)) = (n5 + (n0 * n9))) → False)) → False) → False)) → False))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (n8 = (Nat.succ 0))))) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n0) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n10) → False)) → False) → (n12 = (Nat.succ 0))))) → ((((∀ n12 : Nat, ((((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (Nat.succ n11))) → False)) → False) → False)) → False)) → ((((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = n0) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = n10) → False)) → False) → (n12 = (Nat.succ 0))))) → False) → ((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n11)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n2) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n2 = 0) → (n4 = n3)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n2) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = n2) → False)) → False) → (((∀ n8 : Nat, ((((n2 * n8) + n4) = n3) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n6 + (n0 * n8)) = (n7 + (n0 * n9))) → False)) → False) → False)) → False))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0)))) → False)) → False) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n2) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n5)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n2 * n7)) = ((Nat.succ 0) + (n2 * n8))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n5) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n2) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n6)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + (n2 * n8)) = ((Nat.succ 0) + (n2 * n9))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n6 : Nat, (((n3 + n6) = n5) → False)) → False))) → False)) → False)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n2) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → ((((∀ n9 : Nat, ((((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8))) → False)) → False) → False)) → False)) → ((((∀ n9 : Nat, (((∀ n10 : Nat, (((n9 * n10) = n2) → False)) → False) → (((∀ n10 : Nat, (((n9 * n10) = n7) → False)) → False) → (n9 = (Nat.succ 0))))) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n4))))))))))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ n0))) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = (Nat.succ n0))) → (((n4 = (Nat.succ 0)) → False) → (n4 = (Nat.succ n0)))))) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) + n4) = (Nat.succ n0))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ n0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ n0)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ n0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ n0)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)))))))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (n2 * n0))) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n4)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n4))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n3 * n7)) = ((Nat.succ 0) + (n3 * n8))))))) → (∃ n6 : Nat, (((n2 * n0) * n6) = n5))) ∧ ((∃ n6 : Nat, (((n2 * n0) * n6) = n5)) → (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n4)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n4))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n3 * n7)) = ((Nat.succ 0) + (n3 * n8)))))))))))))))))))) → ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = (Nat.succ n0))) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = (Nat.succ n0))) → (((n1 = (Nat.succ 0)) → False) → (n1 = (Nat.succ n0)))))) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ n0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ n0)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n1))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ n0))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ n0)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n3)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n3)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ (n2 * n0)) + n6) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + (n2 * n0)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))))) → ((∃ n5 : Nat, ((n3 + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n1)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n1))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0))))))))))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5)))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, ((n4 + (n0 * n7)) = ((Nat.succ 0) + (n0 * n8))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (n3 + n2))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (n3 + n2)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n3 + n2)) * n8))) + n6)))))))) → (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n0 * n7)) = (n5 + (n0 * n8)))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, ((n4 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n3 + (n6 * n2)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (n3 + (n6 * n2))) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n3 + (n6 * n2))) * n9))) + n7)))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + (n0 * n8)) = (n5 + (n0 * n9))))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n1)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → (((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n0)) → ((∃ n13 : Nat, ((n12 * n13) = n10)) → (n12 = (Nat.succ 0))))) → ((∃ n12 : Nat, (((Nat.succ (Nat.succ n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (Nat.succ n11)))))) ∧ (((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = n0)) → ((∃ n13 : Nat, ((n12 * n13) = n10)) → (n12 = (Nat.succ 0))))) → False) → ((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + n11)))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n2) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n2)))))))) → ((((n2 = 0) → (n4 = n3)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n2)) → ((∃ n8 : Nat, (((Nat.succ n4) + n8) = n2)) ∧ (∃ n8 : Nat, (((n2 * n8) + n4) = n3))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n5)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n6)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n6 + (n0 * n8)) = (n7 + (n0 * n9))))))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n0))))) → (((n0 = (Nat.succ (Nat.succ 0))) → False) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)))))))) → ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) ∧ (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n2)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n5)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n5))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) → (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n2 * n7)) = ((Nat.succ 0) + (n2 * n8)))))))))) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = n5)) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n2)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n6)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n6))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + (n2 * n8)) = ((Nat.succ 0) + (n2 * n9)))))))))) → (∃ n6 : Nat, ((n3 + n6) = n5))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n2)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → ((∃ n9 : Nat, (((Nat.succ (Nat.succ n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (Nat.succ n8)))))) ∧ (((∀ n9 : Nat, ((∃ n10 : Nat, ((n9 * n10) = n2)) → ((∃ n10 : Nat, ((n9 * n10) = n7)) → (n9 = (Nat.succ 0))))) → False) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n8)))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (n3 = n4)))))))))))))))) :=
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
