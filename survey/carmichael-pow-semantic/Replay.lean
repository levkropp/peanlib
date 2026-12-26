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
imp 338 297
all 479
all 480
imp 481 5
imp 478 482
imp 483 5
imp 484 5
imp 473 485
imp 486 5
imp 487 5
imp 436 488
imp 489 5
imp 490 5
imp 342 491
imp 492 5
imp 229 493"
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
imp 1559 1123
all 2317
all 2318
all 2312
all 2320
all 2321
imp 2319 89
imp 2296 2323
imp 2324 89
imp 2325 89
imp 2322 2326
imp 2327 89
imp 2328 89
imp 1624 2329
imp 2330 89
all 1562
hyp
spec 1563 1 2333
mp 1548 2334 2333
gen 2335
mp 2332 2333 2336
mp 1624 2333 2333
= 127 0
imp 2339 1609
imp 2266 1084
imp 966 2341
all 2342
all 2343
imp 2344 89
imp 589 2345
imp 2346 89
imp 2283 89
imp 344 2348
imp 2349 89
imp 2350 730
all 2351
imp 2352 89
imp 2347 2353
imp 2354 89
imp 459 2355
imp 2356 89
imp 2340 2357
imp 2358 89
imp 1500 1580
imp 2360 89
imp 2361 89
imp 246 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
= 353 5
imp 2371 89
all 2372
imp 2373 89
imp 2370 2374
imp 2359 2375
imp 1548 2376
= 142 0
imp 2378 1549
= 231 464
imp 2380 89
all 2381
imp 2382 89
imp 1591 2235
imp 858 2384
all 2385
all 2386
imp 2387 89
imp 340 2388
imp 2389 89
+ 51 2149
= 2148 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 1055 2398
imp 1165 2399
all 2400
all 2401
imp 2402 89
imp 344 2403
imp 2404 89
imp 2405 136
all 2406
imp 2407 89
imp 2390 2408
imp 2409 89
imp 2383 2410
imp 2411 89
imp 2379 2412
imp 2413 89
imp 1936 1303
all 2415
all 2416
imp 2417 2255
imp 2418 89
imp 2419 89
imp 246 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 1410
imp 2414 2429
imp 1548 2430
all 2431
spec 2315 17 2333
spec 2432 5 2433
spec 2377 1 2434
mp 1548 2435 2333
mp 1614 2436 2333
mp 2310 2437 2333
intro 2438
intro 2439
gen 2440
gen 2441
gen 2442
mp 2322 2333 2443
mp 2296 2333 2333
mp 2319 2445 2333
intro 2446
mp 2325 2444 2447
intro 2448
mp 2328 2338 2449
intro 2450
mp 2331 2337 2451
intro 2452
intro 2453
intro 2454
imp 1549 89
mp 1556 2333 2333
intro 2457
intro 2458
mp 1558 2333 2459
intro 2460
dne 2461
= 0 5
imp 2463 89
= 2 17
imp 2465 89
all 2466
imp 2467 89
= 0 1
imp 2469 89
imp 2470 344
imp 112 2471
spec 225 0 2333
spec 2472 5 2473
spec 112 5 2333
mp 2468 2474 2475
refl 0
law 2477
subst 206 0 5 2333 2478
mp 1549 2333 2479
intro 2480
mp 2464 2476 2481
mp 340 2462 2482
mp 1126 2333 2333
intro 2484
intro 2485
mp 1554 2483 2486
intro 2487
dne 2488
mp 1123 2333 2333
intro 2490
intro 2491
mp 1125 2489 2492
intro 2493
dne 2494
mp 1123 2333 2495
intro 2496
+ 127 1056
+ 17 1058
= 2498 2499
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
refl 51
law 2507
imp 250 1527
all 2509
all 2510
imp 2511 1145
imp 2512 89
imp 2513 89
imp 1005 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 275
spec 1725 5 2333
spec 2523 1 2524
imp 607 1527
all 2526
all 2527
* 398 5
s 2529
= 657 2530
imp 2531 89
all 2532
imp 2533 89
* 1 2530
+ 2535 142
= 17 2536
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 2534 2541
imp 2542 89
imp 2543 89
imp 2528 2544
imp 2545 89
imp 2546 89
imp 1005 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
mp 2340 2333 2333
intro 2556
intro 2557
mp 2358 2333 2558
intro 2559
dne 2560
mp 2339 2561 2333
subst 2555 17 0 2562 2333
mp 1723 2525 2563
refl 1
law 2565
subst 1274 1 51 2564 2566
= 1057 2499
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
spec 1806 127 2333
spec 2574 51 2575
subst 1066 51 1 2567 2576
subst 2506 51 51 2508 2577
intro 2578
intro 2579
gen 2580
gen 2581
mp 1123 2333 2582
intro 2583
mp 2456 2497 2584
intro 2585
dne 2586
intro 2587
gen 2588
gen 2589
mp 2319 2455 2590
intro 2591
imp 1609 89
imp 1088 2374
imp 2355 2594
imp 2283 1410
imp 2410 2596
all 2597
spec 2295 17 2333
spec 2598 5 2599
spec 2595 1 2600
mp 1611 2333 2333
intro 2602
intro 2603
mp 1613 2333 2604
intro 2605
dne 2606
= 0 17
imp 2608 89
= 2 127
imp 2610 89
all 2611
imp 2612 89
spec 2472 17 2473
spec 112 17 2333
mp 2613 2614 2615
subst 206 0 17 2333 2478
mp 1609 2333 2617
intro 2618
mp 2609 2616 2619
mp 589 2607 2620
mp 1603 2601 2621
imp 2417 1972
imp 2623 89
imp 2624 89
imp 246 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 964 1187
all 2634
= 59 2097
imp 2636 89
all 2637
imp 2638 89
imp 2639 276
all 2640
imp 2641 296
imp 2641 89
imp 2643 310
imp 2644 89
imp 2642 2645
imp 2646 89
imp 265 2647
imp 2197 2648
all 2649
all 2650
+ 884 1
= 2652 2203
imp 2653 89
all 2654
imp 2655 89
+ 2208 266
= 17 2657
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
imp 2656 2662
imp 2663 89
imp 2664 89
imp 2651 2665
imp 2666 89
imp 2667 89
imp 246 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 1354 1527
all 2677
all 2678
imp 2679 1580
imp 2680 89
imp 2681 89
imp 1005 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 1084
imp 2676 2691
imp 2635 2692
imp 468 275
imp 856 2694
all 2695
= 184 2097
imp 2697 89
all 2698
imp 2699 89
v n12
= 59 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 276
all 2706
imp 2707 296
imp 2707 89
imp 2709 310
imp 2710 89
imp 2708 2711
imp 2712 89
imp 265 2713
imp 2700 2714
all 2715
all 2716
s 818
* 2718 5
s 2719
= 657 2720
imp 2721 89
all 2722
imp 2723 89
* 1 2720
+ 2725 142
= 17 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 2724 2731
imp 2732 89
imp 2733 89
imp 2717 2734
imp 2735 89
imp 2736 89
imp 246 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 778 1753
all 2746
all 2747
imp 2748 869
imp 2749 89
imp 2750 89
imp 1005 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 2235
imp 2745 2760
imp 2696 2761
all 2762
imp 1163 1187
all 2764
= 184 2701
imp 2766 89
all 2767
imp 2768 89
v n13
= 59 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 276
all 2775
imp 2776 296
imp 2776 89
imp 2778 310
imp 2779 89
imp 2777 2780
imp 2781 89
imp 265 2782
imp 2769 2783
all 2784
all 2785
s 1290
* 2787 5
s 2788
= 657 2789
imp 2790 89
all 2791
imp 2792 89
* 1 2789
+ 2794 142
= 17 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2793 2800
imp 2801 89
imp 2802 89
imp 2786 2803
imp 2804 89
imp 2805 89
imp 246 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 1541 2398
imp 2814 2815
imp 2765 2816
all 2817
all 2818
spec 1547 142 2333
spec 2819 5 2820
spec 2763 17 2821
spec 2693 1 2822
mp 278 2823 2333
mp 2633 2824 2333
mp 1055 2825 2333
intro 2826
intro 2827
gen 2828
gen 2829
mp 1070 2622 2830
mp 1410 2333 2831
intro 2832
= 1 17
mp 1610 2333 2333
intro 2835
intro 2836
mp 1613 2333 2837
intro 2838
dne 2839
mp 1609 2840 2333
refl 5
law 2842
subst 2834 5 0 2841 2843
* 0 0
= 2845 1
spec 1416 0 2333
imp 102 276
all 2848
imp 2849 296
imp 2849 89
imp 2851 310
imp 2852 89
imp 2850 2853
imp 2854 89
imp 265 2855
imp 250 2856
all 2857
all 2858
imp 2859 1145
imp 2860 89
imp 2861 89
imp 246 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 206
spec 1158 0 2333
spec 2871 1 2872
imp 607 315
all 2874
all 2875
imp 2876 2544
imp 2877 89
imp 2878 89
imp 246 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
subst 2887 17 0 2333 2333
mp 2870 2873 2888
subst 1274 1 0 2889 2566
mul0 0
law 2891
subst 2846 0 1 2890 2892
mp 2846 2847 2893
intro 2894
subst 383 0 5 2844 2895
mp 1410 2333 2896
intro 2897
mp 2593 2833 2898
intro 2899
dne 2900
intro 2901
intro 2902
intro 2903
gen 2904
gen 2905
gen 2906
mp 2316 2592 2907
intro 2908
imp 2279 89
all 2910
imp 2911 89
imp 2912 89
all 2913
spec 1637 1 2333
spec 1636 5 2915
mp 1598 2333 2333
intro 2917
intro 2918
mp 1602 2333 2919
intro 2920
dne 2921
mp 340 2333 2333
intro 2923
intro 2924
mp 1597 2922 2925
intro 2926
dne 2927
mp 340 2916 2928
= 2172 127
imp 2930 89
all 2931
imp 2932 89
spec 196 1 2333
+ 464 1
= 2935 5
imp 2936 89
all 2937
imp 2938 89
imp 2939 201
imp 607 2940
= 760 17
imp 2942 89
all 2943
imp 2944 89
= 760 5
imp 2946 89
all 2947
imp 2948 89
imp 123 2949
imp 2945 2950
all 2951
spec 140 208 2333
spec 2952 127 2953
spec 2941 1 2954
mp 2274 2333 2333
intro 2956
intro 2957
mp 2278 2333 2958
intro 2959
dne 2960
mp 2274 2955 2961
imp 2405 2939
imp 2239 89
imp 459 2964
imp 2965 89
all 2963
imp 2967 89
imp 2966 2968
mp 2967 2333 2333
intro 2970
intro 2971
mp 2969 2333 2972
intro 2973
dne 2974
spec 2963 1 2975
mp 2350 2976 2333
mp 730 2962 2977
mp 195 2934 2978
intro 2979
dne 2980
intro 2981
spec 2472 1 2473
spec 112 1 2333
mp 112 2983 2984
subst 206 0 1 2333 2478
mp 206 2333 2986
intro 2987
mp 2470 2985 2988
mp 344 2333 2989
imp 2700 1025
all 2991
all 2992
= 760 2720
imp 2994 89
all 2995
imp 2996 89
+ 2725 127
= 17 2998
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
imp 2997 3003
imp 3004 89
imp 3005 89
imp 2993 3006
imp 3007 89
imp 3008 89
imp 1005 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 2398
imp 1165 3018
all 3019
all 3020
imp 2228 2398
imp 1165 3022
all 3023
all 3024
= 7 464
imp 3026 89
all 3027
imp 3028 89
= 162 127
imp 3030 89
imp 3029 3031
imp 3032 89
imp 3033 2402
imp 3025 3034
imp 3021 3035
imp 2769 1025
all 3037
all 3038
= 760 2789
imp 3040 89
all 3041
imp 3042 89
+ 2794 127
= 17 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 3043 3049
imp 3050 89
imp 3051 89
imp 3039 3052
imp 3053 89
imp 3054 89
imp 1005 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
* 1290 5
+ 17 3064
* 1290 1
+ 51 3066
= 3065 3067
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3063 3074
imp 1296 3075
all 3076
all 3077
imp 3017 3074
imp 1296 3079
all 3080
all 3081
= 7 266
imp 3083 89
all 3084
imp 3085 89
+ 1109 1
= 3087 142
imp 3088 89
imp 3086 3089
imp 3090 89
imp 1055 3074
imp 1296 3092
all 3093
all 3094
imp 3091 3095
imp 3082 3096
imp 3078 3097
all 3098
= 184 2770
imp 3100 89
all 3101
imp 3102 89
imp 3103 1025
all 3104
all 3105
s 2097
* 3107 5
s 3108
= 760 3109
imp 3110 89
all 3111
imp 3112 89
* 1 3109
+ 3114 127
= 17 3115
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
imp 3113 3120
imp 3121 89
imp 3122 89
imp 3106 3123
imp 3124 89
imp 3125 89
imp 1005 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
* 2097 5
+ 17 3135
* 2097 1
+ 51 3137
= 3136 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3134 3145
imp 2641 3146
all 3147
all 3148
imp 2266 3145
imp 2641 3150
all 3151
all 3152
= 7 614
imp 3154 89
all 3155
imp 3156 89
+ 1056 1
= 3158 17
imp 3159 89
imp 3157 3160
imp 3161 89
imp 1055 3145
imp 2641 3163
all 3164
all 3165
imp 3162 3166
imp 3153 3167
imp 3149 3168
all 3169
all 3170
* 2701 5
+ 17 3172
* 2701 1
+ 51 3174
= 3173 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 2228 3182
imp 2707 3183
all 3184
all 3185
imp 2266 3182
imp 2707 3187
all 3188
all 3189
imp 1055 3182
imp 2707 3191
all 3192
all 3193
imp 2279 3194
imp 3190 3195
imp 3186 3196
all 3197
all 3198
all 3199
spec 2290 142 2333
spec 3200 127 3201
spec 3171 17 3202
spec 3099 5 3203
spec 3036 1 3204
mp 2966 2333 2333
intro 3206
intro 3207
mp 2969 2333 3208
intro 3209
dne 3210
mp 2239 2333 2333
intro 3212
intro 3213
mp 2965 3211 3214
intro 3215
dne 3216
mp 2239 3205 3217
mp 2270 3218 2333
mp 2279 3219 2333
mp 2283 2990 3220
intro 3221
mp 2350 2982 3222
mp 2933 2333 3223
intro 3224
= 163 17
spec 2931 5 2333
= 161 1
mp 2276 2333 2333
intro 3229
intro 3230
mp 2278 2333 3231
intro 3232
dne 3233
= 161 162
subst 1274 1 0 2333 2566
* 5 127
+ 163 0
+ 161 0
= 1 3239
= 3239 1
+ 3237 0
add0 3237
law 3243
+ 1 0
= 3239 3245
* 1 142
= 2172 3247
spec 66 127 2333
spec 3248 5 3249
refl 3238
law 3251
subst 3246 163 3237 3250 3252
subst 3241 3242 3237 3244 3253
subst 3240 3238 3237 3254 3252
subst 3228 3237 3238 3255 3250
subst 3235 0 1 3236 3256
subst 3228 2275 17 3234 3257
mp 3226 3227 3258
intro 3259
mp 2933 2333 3260
intro 3261
mp 207 3225 3262
intro 3263
dne 3264
mp 2933 2333 3265
intro 3266
gen 3267
mp 2911 2333 3268
intro 3269
dne 3270
mp 357 2333 3271
intro 3272
gen 3273
mp 2914 2929 3274
intro 3275
dne 3276
intro 3277
intro 3278
gen 3279
gen 3280
gen 3281
mp 2296 2909 3282
intro 3283
imp 2700 1527
all 3285
all 3286
imp 3287 3006
imp 3288 89
imp 3289 89
imp 1005 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 2759 89
all 3301
imp 3302 89
spec 1708 5 2333
spec 3303 464 3304
+ 127 2147
= 3306 2391
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 2700 1753
all 3314
all 3315
imp 3316 3006
imp 3317 89
imp 3318 89
imp 1005 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 1868 89
all 3330
imp 3331 89
spec 1708 17 2333
spec 3332 464 3333
+ 142 3064
= 3335 3067
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
all 3340
imp 3341 89
+ 127 3064
= 3343 3067
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
+ 142 3066
= 3065 3351
imp 3352 89
all 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
+ 17 3066
= 3335 3359
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
+ 464 3135
+ 127 3137
= 3367 3368
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
+ 127 3135
+ 17 3137
= 3376 3377
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
= 3367 3377
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 3384 3391
imp 3375 3392
+ 266 3172
+ 127 3174
= 3394 3395
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
+ 127 3172
+ 17 3174
= 3403 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
= 3394 3404
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3411 3418
imp 3402 3419
all 3420
* 2770 5
+ 142 3422
* 2770 1
+ 127 3424
= 3423 3425
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
+ 127 3422
+ 17 3424
= 3433 3434
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
= 3423 3434
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3441 3448
imp 3432 3449
all 3450
all 3451
spec 1837 785 2333
spec 3452 17 3453
spec 3421 1 3454
spec 3393 51 3455
= 3136 3368
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3384 3463
= 3173 3395
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3411 3471
all 3472
spec 2192 785 2333
spec 3473 1 3474
spec 3464 17 3475
mp 3358 3476 2333
mp 3366 3456 3477
mp 3074 3478 2333
intro 3479
* 1290 2701
+ 818 3481
= 184 3482
imp 3483 89
all 3484
imp 3485 89
imp 3486 1753
all 3487
all 3488
* 785 1290
+ 614 3490
s 3491
* 3492 5
s 3493
= 760 3494
imp 3495 89
all 3496
imp 3497 89
* 1 3494
+ 3499 127
= 17 3500
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
imp 3498 3505
imp 3506 89
imp 3507 89
imp 3489 3508
imp 3509 89
imp 3510 89
imp 1005 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
* 2097 2770
+ 1290 3520
= 184 3521
imp 3522 89
all 3523
imp 3524 89
imp 3525 1854
all 3526
all 3527
* 818 2097
+ 785 3529
s 3530
* 3531 5
s 3532
= 760 3533
imp 3534 89
all 3535
imp 3536 89
* 1 3533
+ 3538 127
= 17 3539
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
imp 3537 3544
imp 3545 89
imp 3546 89
imp 3528 3547
imp 3548 89
imp 3549 89
imp 1005 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
+ 464 3137
= 3136 3559
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3558 3566
v n14
* 266 3568
+ 2097 3569
= 184 3570
imp 3571 89
all 3572
imp 3573 89
imp 3574 1952
all 3575
all 3576
* 142 2701
+ 818 3578
s 3579
* 3580 5
s 3581
= 760 3582
imp 3583 89
all 3584
imp 3585 89
* 1 3582
+ 3587 127
= 17 3588
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
imp 3586 3593
imp 3594 89
imp 3595 89
imp 3577 3596
imp 3597 89
imp 3598 89
imp 1005 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
+ 266 3174
= 3173 3608
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 3607 3615
all 3616
imp 1936 1753
all 3618
all 3619
imp 3620 1972
imp 3621 89
imp 3622 89
imp 1005 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 2769 1753
all 3632
all 3633
imp 3634 2803
imp 3635 89
imp 3636 89
imp 1005 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
+ 142 3135
= 3646 3138
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3103 1854
all 3654
all 3655
= 1956 3109
imp 3657 89
all 3658
imp 3659 89
+ 3114 464
= 17 3661
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 3660 3666
imp 3667 89
imp 3668 89
imp 3656 3669
imp 3670 89
imp 3671 89
imp 1005 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 2197 1854
all 3681
all 3682
imp 3683 2217
imp 3684 89
imp 3685 89
imp 1005 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
v n15
* 266 3695
+ 2701 3696
= 184 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 2113
all 3702
all 3703
* 142 2770
+ 1290 3705
s 3706
* 3707 5
s 3708
= 760 3709
imp 3710 89
all 3711
imp 3712 89
* 1 3709
+ 3714 127
= 17 3715
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 3713 3720
imp 3721 89
imp 3722 89
imp 3704 3723
imp 3724 89
imp 3725 89
imp 1005 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
+ 17 3422
+ 142 3424
= 3735 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3734 3743
all 3744
all 3745
imp 3694 3746
imp 3680 3747
imp 3653 3748
= 3403 3175
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
= 184 3568
imp 3757 89
all 3758
imp 3759 89
imp 3760 1952
all 3761
all 3762
s 2701
* 3764 5
s 3765
= 657 3766
imp 3767 89
all 3768
imp 3769 89
* 1 3766
+ 3771 142
= 17 3772
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
imp 3770 3777
imp 3778 89
imp 3779 89
imp 3763 3780
imp 3781 89
imp 3782 89
imp 1005 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 2700 1952
all 3792
all 3793
imp 3794 3006
imp 3795 89
imp 3796 89
imp 1005 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
all 3803
imp 3804 89
v n16
* 266 3806
+ 2770 3807
= 184 3808
imp 3809 89
all 3810
imp 3811 89
* 5 2701
s 3813
+ 3814 1
= 3815 283
imp 3816 89
all 3817
imp 3818 89
+ 288 3813
= 142 3820
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
imp 3819 3825
imp 3826 89
imp 265 3827
imp 3812 3828
all 3829
all 3830
* 142 3568
+ 2097 3832
s 3833
* 3834 5
s 3835
= 760 3836
imp 3837 89
all 3838
imp 3839 89
* 1 3836
+ 3841 127
= 17 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 3840 3847
imp 3848 89
imp 3849 89
imp 3831 3850
imp 3851 89
imp 3852 89
imp 1005 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
* 3568 5
+ 17 3862
* 3568 1
+ 142 3864
= 3863 3865
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3861 3872
all 3873
all 3874
imp 3805 3875
imp 3791 3876
imp 3756 3877
all 3878
+ 51 3424
= 3433 3880
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
= 184 3695
imp 3888 89
all 3889
imp 3890 89
imp 3891 2113
all 3892
all 3893
s 2770
* 3895 5
s 3896
= 657 3897
imp 3898 89
all 3899
imp 3900 89
* 1 3897
+ 3902 142
= 17 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
imp 3901 3908
imp 3909 89
imp 3910 89
imp 3894 3911
imp 3912 89
imp 3913 89
imp 1005 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 1009 2113
all 3923
all 3924
imp 3925 1044
imp 3926 89
imp 3927 89
imp 1005 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
v n17
* 266 3937
+ 818 3938
= 184 3939
imp 3940 89
all 3941
imp 3942 89
* 5 2770
s 3944
+ 3945 1
= 3946 283
imp 3947 89
all 3948
imp 3949 89
+ 288 3944
= 142 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 3950 3956
imp 3957 89
imp 265 3958
imp 3943 3959
all 3960
all 3961
* 142 3695
+ 614 3963
s 3964
* 3965 5
s 3966
= 760 3967
imp 3968 89
all 3969
imp 3970 89
* 1 3967
+ 3972 127
= 17 3973
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 3971 3978
imp 3979 89
imp 3980 89
imp 3962 3981
imp 3982 89
imp 3983 89
imp 1005 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
* 3695 5
+ 17 3993
* 3695 1
+ 142 3995
= 3994 3996
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 3992 4003
all 4004
all 4005
imp 3936 4006
imp 3922 4007
imp 3887 4008
all 4009
all 4010
+ 127 3862
+ 51 3864
= 4012 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 1354 3828
all 4021
all 4022
imp 4023 1373
imp 4024 89
imp 4025 89
imp 1005 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 1009 3828
all 4035
all 4036
imp 4037 1044
imp 4038 89
imp 4039 89
imp 1005 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
* 5 3568
s 4049
+ 4050 1
= 4051 283
imp 4052 89
all 4053
imp 4054 89
+ 288 4049
= 142 4056
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
imp 4055 4061
imp 4062 89
imp 265 4063
imp 2096 4064
all 4065
all 4066
imp 4067 2135
imp 4068 89
imp 4069 89
imp 1005 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
* 3806 5
+ 17 4079
* 3806 1
+ 142 4081
= 4080 4082
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4078 4089
all 4090
all 4091
imp 4048 4092
imp 4034 4093
imp 4020 4094
all 4095
all 4096
all 4097
+ 127 3993
+ 51 3995
= 4099 4100
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
* 3937 5
+ 17 4108
* 3937 1
+ 142 4110
= 4109 4111
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 2146 4118
all 4119
all 4120
imp 2090 4121
imp 2076 4122
imp 4107 4123
all 4124
all 4125
all 4126
all 4127
spec 2168 785 2333
spec 4128 127 4129
spec 4098 614 4130
spec 4011 142 4131
spec 3879 5 4132
spec 3749 17 4133
mp 3350 4134 2333
mp 3645 4135 2333
mp 3631 4136 2333
spec 3617 464 4137
spec 3567 1 4138
imp 607 1854
all 4140
all 4141
imp 4142 2544
imp 4143 89
imp 4144 89
imp 1005 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
* 464 614
+ 142 4154
= 614 1
* 614 464
+ 4157 142
* 785 266
+ 4159 464
= 4160 1
+ 4154 142
* 266 785
+ 4163 1
+ 1 4163
= 4164 4165
spec 15 4154 2333
spec 4166 142 4167
+ 1 464
= 4160 4169
* 1 785
= 1924 4171
spec 66 614 2333
spec 4172 464 4173
refl 4158
law 4175
subst 4170 4157 4154 4174 4176
subst 4161 4162 4155 4168 4177
= 1 4160
= 1956 785
imp 4180 89
all 4181
imp 4182 89
= 4158 266
imp 4184 89
imp 4183 4185
mp 4184 2333 2333
intro 4187
intro 4188
mp 4186 2333 4189
intro 4190
dne 4191
subst 4179 4158 266 4192 4176
subst 4156 4158 4155 4178 4193
subst 4153 266 4155 4194 2333
mp 3519 4139 4195
mp 3358 3480 4196
intro 4197
imp 1294 2694
all 4199
imp 270 275
imp 2639 4201
all 4202
imp 2769 1854
all 4204
all 4205
imp 4206 3052
imp 4207 89
imp 4208 89
imp 1005 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 3145
imp 4203 4218
imp 3134 3182
imp 2707 4220
all 4221
spec 4222 127 2333
spec 4219 1 4223
mp 4200 4224 2333
mp 3327 4225 2333
mp 3074 4198 4226
intro 4227
imp 3656 3123
imp 4229 89
imp 4230 89
imp 1005 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 4239 3145
imp 4203 4240
imp 3760 1025
all 4242
all 4243
= 760 3766
imp 4245 89
all 4246
imp 4247 89
+ 3771 127
= 17 4249
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
imp 4248 4254
imp 4255 89
imp 4256 89
imp 4244 4257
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
imp 4268 3182
imp 2707 4269
all 4270
spec 4271 127 2333
spec 4241 5 4272
mp 4200 4273 2333
mp 3645 4274 2333
mp 3350 4228 4275
mp 3342 2333 4276
intro 4277
gen 4278
mp 3329 3334 4279
intro 4280
dne 4281
mp 3313 2333 4282
intro 4283
gen 4284
mp 3300 3305 4285
intro 4286
dne 4287
intro 4288
intro 4289
gen 4290
gen 4291
intro 4292
intro 4293
intro 4294
gen 4295
gen 4296
gen 4297
gen 4298
gen 4299
mp 2291 3284 4300
intro 4301
+ 142 1111
= 1817 4303
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
+ 142 1056
+ 464 1058
= 4311 4312
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
spec 4317 1 2333
= 2173 2171
spec 4305 5 2333
* 464 17
+ 142 4323
= 1 4324
refl 2171
law 4326
subst 4325 2171 2173 2333 4327
mp 4321 4322 4328
intro 4329
mp 4307 4320 4330
intro 4331
mp 4319 2333 4332
intro 4333
gen 4334
mp 2176 2333 4335
intro 4336
dne 4337
mp 4310 2333 4338
intro 4339
gen 4340
mp 2179 2333 4341
intro 4342
dne 4343
intro 4344
gen 4345
gen 4346
gen 4347
mp 2193 4302 4348
intro 4349
* 884 1290
+ 818 4351
= 184 4352
imp 4353 89
all 4354
imp 4355 89
imp 4356 2113
all 4357
all 4358
* 656 785
+ 614 4360
s 4361
* 4362 5
s 4363
= 760 4364
imp 4365 89
all 4366
imp 4367 89
* 1 4364
+ 4369 127
= 17 4370
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
imp 4368 4375
imp 4376 89
imp 4377 89
imp 4359 4378
imp 4379 89
imp 4380 89
imp 1005 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 2157
all 4390
imp 2159 4391
all 4392
* 0 818
+ 785 4394
= 184 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 1952
all 4400
all 4401
* 0 614
+ 266 4403
s 4404
* 4405 5
s 4406
= 760 4407
imp 4408 89
all 4409
imp 4410 89
* 1 4407
+ 4412 127
= 17 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
imp 4411 4418
imp 4419 89
imp 4420 89
imp 4402 4421
imp 4422 89
imp 4423 89
imp 1005 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 2043
all 4433
ind 2159
+ 17 2149
= 3306 4436
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 1986 1580
imp 4444 89
imp 4445 89
imp 1005 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 1936 2113
all 4455
all 4456
imp 4457 1972
imp 4458 89
imp 4459 89
imp 1005 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4457 2255
imp 4469 89
imp 4470 89
imp 1005 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
= 17 1
imp 4479 4480
imp 4468 4481
imp 2197 3828
all 4483
all 4484
= 657 2203
imp 4486 89
all 4487
imp 4488 89
+ 2208 142
= 17 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 4489 4495
imp 4496 89
imp 4497 89
imp 4485 4498
imp 4499 89
imp 4500 89
imp 1005 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4485 2217
imp 4510 89
imp 4511 89
imp 1005 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 119
imp 4509 4521
all 4522
imp 1009 3959
all 4524
all 4525
imp 4526 1218
imp 4527 89
imp 4528 89
imp 1005 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4526 1044
imp 4538 89
imp 4539 89
imp 1005 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 119
imp 4537 4549
all 4550
all 4551
spec 1795 464 2333
spec 4552 127 4553
spec 4523 5 4554
spec 4482 1 4555
mp 1997 4556 2333
imp 607 2113
all 4558
all 4559
imp 4560 2544
imp 4561 89
imp 4562 89
imp 1005 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
* 0 142
+ 127 4572
* 0 464
+ 142 4574
= 4575 1
+ 127 0
add0 127
law 4578
= 4575 143
spec 49 142 2333
refl 4573
law 4582
subst 4580 4572 0 4581 4583
subst 4576 4577 127 4579 4584
subst 4571 4573 127 4585 2333
mp 4454 4557 4586
= 2148 4436
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
spec 1806 266 2333
spec 4594 5 4595
subst 2157 5 1 4587 4596
subst 4443 5 5 2843 4597
intro 4598
gen 4599
mp 4434 4435 4600
* 614 2097
+ 1290 4602
= 184 4603
imp 4604 89
all 4605
imp 4606 89
imp 4607 3828
all 4608
all 4609
* 464 818
+ 785 4611
s 4612
* 4613 5
s 4614
= 760 4615
imp 4616 89
all 4617
imp 4618 89
* 1 4615
+ 4620 127
= 17 4621
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
imp 4619 4626
imp 4627 89
imp 4628 89
imp 4610 4629
imp 4630 89
imp 4631 89
imp 1005 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 778 3959
all 4643
all 4644
imp 4645 869
imp 4646 89
imp 4647 89
imp 1005 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
+ 142 1639
spec 1708 266 2333
spec 4659 4660 4661
+ 464 3066
= 3343 4663
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
= 3065 4663
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
= 3343 3359
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
= 3646 3368
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
= 3646 3377
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 3384 4698
imp 4691 4699
+ 464 3172
= 4701 3395
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
= 4701 3404
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 3411 4715
imp 4708 4716
all 4717
spec 3452 5 3453
spec 4718 1 4719
spec 4700 127 4720
+ 4603 2097
= 184 4722
imp 4723 89
all 4724
imp 4725 89
imp 4726 3828
all 4727
all 4728
+ 4612 818
s 4730
* 4731 5
s 4732
= 657 4733
imp 4734 89
all 4735
imp 4736 89
* 1 4733
+ 4738 142
= 17 4739
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
imp 4737 4744
imp 4745 89
imp 4746 89
imp 4729 4747
imp 4748 89
imp 4749 89
imp 1005 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 2700 3828
all 4759
all 4760
+ 1236 1
= 4762 2720
imp 4763 89
all 4764
imp 4765 89
+ 2725 614
= 17 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4766 4772
imp 4773 89
imp 4774 89
imp 4761 4775
imp 4776 89
imp 4777 89
imp 1005 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
+ 266 3064
= 4787 3067
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
+ 614 3135
= 4795 3138
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 2769 3959
all 4803
all 4804
+ 2201 1
= 4806 2789
imp 4807 89
all 4808
imp 4809 89
+ 2794 785
= 17 4811
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
imp 4810 4816
imp 4817 89
imp 4818 89
imp 4805 4819
imp 4820 89
imp 4821 89
imp 1005 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
* 785 2701
+ 2097 4831
= 184 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 3959
all 4837
all 4838
s 2092
* 4840 5
s 4841
= 657 4842
imp 4843 89
all 4844
imp 4845 89
* 1 4842
+ 4847 142
= 17 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 4846 4853
imp 4854 89
imp 4855 89
imp 4839 4856
imp 4857 89
imp 4858 89
imp 1005 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
+ 4832 2701
= 184 4868
imp 4869 89
all 4870
imp 4871 89
imp 4872 3959
all 4873
all 4874
+ 2092 1290
s 4876
* 4877 5
s 4878
= 760 4879
imp 4880 89
all 4881
imp 4882 89
* 1 4879
+ 4884 127
= 17 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4883 4890
imp 4891 89
imp 4892 89
imp 4875 4893
imp 4894 89
imp 4895 89
imp 1005 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4904 3463
imp 4867 4905
imp 4830 4906
imp 4802 4907
+ 785 3172
= 4909 3175
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 3103 4064
all 4917
all 4918
+ 2718 1
= 4920 3109
imp 4921 89
all 4922
imp 4923 89
+ 3114 818
= 17 4925
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
imp 4924 4930
imp 4931 89
imp 4932 89
imp 4919 4933
imp 4934 89
imp 4935 89
imp 1005 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
* 818 2770
+ 2701 4945
= 184 4946
imp 4947 89
all 4948
imp 4949 89
imp 4950 4064
all 4951
all 4952
s 4603
* 4954 5
s 4955
= 657 4956
imp 4957 89
all 4958
imp 4959 89
* 1 4956
+ 4961 142
= 17 4962
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
imp 4960 4967
imp 4968 89
imp 4969 89
imp 4953 4970
imp 4971 89
imp 4972 89
imp 1005 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
+ 4946 2770
= 184 4982
imp 4983 89
all 4984
imp 4985 89
imp 4986 4064
all 4987
all 4988
s 4722
* 4990 5
s 4991
= 760 4992
imp 4993 89
all 4994
imp 4995 89
* 1 4992
+ 4997 127
= 17 4998
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 4996 5003
imp 5004 89
imp 5005 89
imp 4989 5006
imp 5007 89
imp 5008 89
imp 1005 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 3471
imp 4981 5018
imp 4944 5019
imp 4916 5020
all 5021
= 3423 3880
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
* 5 3695
s 5030
+ 5031 1
= 5032 283
imp 5033 89
all 5034
imp 5035 89
+ 288 5030
= 142 5037
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 5036 5042
imp 5043 89
imp 265 5044
imp 3760 5045
all 5046
all 5047
= 1956 3766
imp 5049 89
all 5050
imp 5051 89
+ 3771 464
= 17 5053
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
imp 5052 5058
imp 5059 89
imp 5060 89
imp 5048 5061
imp 5062 89
imp 5063 89
imp 1005 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
* 1290 3568
+ 2770 5073
= 184 5074
imp 5075 89
all 5076
imp 5077 89
imp 5078 5045
all 5079
all 5080
s 4832
* 5082 5
s 5083
= 657 5084
imp 5085 89
all 5086
imp 5087 89
* 1 5084
+ 5089 142
= 17 5090
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
imp 5088 5095
imp 5096 89
imp 5097 89
imp 5081 5098
imp 5099 89
imp 5100 89
imp 1005 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
all 5107
imp 5108 89
+ 5074 3568
= 184 5110
imp 5111 89
all 5112
imp 5113 89
imp 5114 5045
all 5115
all 5116
s 4868
* 5118 5
s 5119
= 760 5120
imp 5121 89
all 5122
imp 5123 89
* 1 5120
+ 5125 127
= 17 5126
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
imp 5124 5131
imp 5132 89
imp 5133 89
imp 5117 5134
imp 5135 89
imp 5136 89
imp 1005 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
= 3735 3425
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
imp 5145 5152
imp 5109 5153
imp 5072 5154
imp 5029 5155
all 5156
all 5157
+ 142 3862
= 5159 4013
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
* 5 3806
s 5167
+ 5168 1
= 5169 283
imp 5170 89
all 5171
imp 5172 89
+ 288 5167
= 142 5174
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
imp 5173 5179
imp 5180 89
imp 265 5181
imp 3891 5182
all 5183
all 5184
= 1956 3897
imp 5186 89
all 5187
imp 5188 89
+ 3902 464
= 17 5190
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
imp 5189 5195
imp 5196 89
imp 5197 89
imp 5185 5198
imp 5199 89
imp 5200 89
imp 1005 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 1354 5182
all 5210
all 5211
imp 5212 1373
imp 5213 89
imp 5214 89
imp 1005 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
+ 785 3695
= 184 5224
imp 5225 89
all 5226
imp 5227 89
imp 5228 5182
all 5229
all 5230
+ 266 2770
s 5232
* 5233 5
s 5234
= 760 5235
imp 5236 89
all 5237
imp 5238 89
* 1 5235
+ 5240 127
= 17 5241
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 5239 5246
imp 5247 89
imp 5248 89
imp 5231 5249
imp 5250 89
imp 5251 89
imp 1005 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
+ 127 3864
= 3863 5261
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5260 5268
imp 5223 5269
imp 5209 5270
imp 5166 5271
all 5272
all 5273
all 5274
* 17 266
+ 464 5276
+ 142 3993
= 5278 4100
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
* 5 3937
s 5286
+ 5287 1
= 5288 283
imp 5289 89
all 5290
imp 5291 89
+ 288 5286
= 142 5293
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
imp 5292 5298
imp 5299 89
imp 265 5300
imp 1936 5301
all 5302
all 5303
imp 5304 1972
imp 5305 89
imp 5306 89
imp 1005 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 1354 5301
all 5316
all 5317
imp 5318 1373
imp 5319 89
imp 5320 89
imp 1005 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 2002 5301
all 5330
all 5331
imp 5332 2023
imp 5333 89
imp 5334 89
imp 1005 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
+ 127 3995
= 3994 5344
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5343 5351
imp 5329 5352
imp 5315 5353
imp 5285 5354
all 5355
all 5356
all 5357
all 5358
+ 142 4079
+ 51 4081
= 5360 5361
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
+ 127 4081
= 4080 5369
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 2034 5376
imp 1997 5377
imp 1983 5378
imp 5368 5379
all 5380
all 5381
all 5382
all 5383
all 5384
spec 2053 785 2333
spec 5385 614 5386
spec 5359 266 5387
spec 5275 5277 5388
spec 5158 142 5389
spec 5022 1 5390
spec 4908 5 5391
mp 4794 5392 2333
mp 4786 5393 2333
mp 4640 5394 2333
imp 607 3959
all 5396
all 5397
= 1956 2530
imp 5399 89
all 5400
imp 5401 89
+ 2535 464
= 17 5403
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
imp 5402 5408
imp 5409 89
imp 5410 89
imp 5398 5411
imp 5412 89
imp 5413 89
imp 1005 5414
imp 5415 89
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
all 5420
imp 5421 89
+ 464 608
+ 5277 266
* 398 614
+ 266 5425
= 5426 1
+ 464 266
+ 5276 5428
* 127 614
+ 266 5430
+ 5431 614
= 1 5432
= 5432 1
+ 5276 464
+ 5435 266
+ 5430 266
+ 5437 1
+ 266 1
+ 5430 5439
= 5438 5440
+ 2117 5
+ 5442 1
+ 2117 8
= 5443 5444
all 5445
spec 23 5276 2333
spec 5446 464 5447
spec 5441 266 5448
+ 1 614
= 5432 5450
+ 1 266
= 5439 5452
spec 15 464 2333
spec 5453 5276 5454
refl 5424
law 5456
subst 5451 5277 5435 5455 5457
subst 5434 5436 5429 5449 5458
subst 5433 5424 5429 5459 5457
+ 5276 266
+ 464 5461
+ 5430 1
+ 266 5463
= 5464 5440
+ 614 8
+ 614 1
+ 5 5467
= 5466 5468
all 5469
spec 34 464 2333
spec 5470 5276 5471
spec 5465 266 5472
= 5426 5439
= 5425 1
+ 51 17
* 5476 266
+ 51 127
* 5478 614
= 5479 1
+ 266 5276
= 5467 5450
spec 15 266 2333
spec 5482 5276 5483
* 51 266
+ 5485 5276
* 51 614
+ 5487 5430
+ 1 5430
= 5488 5489
spec 56 266 2333
refl 5486
law 5492
subst 5490 5485 266 5491 5493
* 5478 1
+ 55 353
= 5495 5496
+ 51 5
* 5498 1
+ 55 59
= 5499 5500
all 5501
spec 80 51 2333
spec 5502 17 5503
spec 5497 266 5504
subst 5480 5486 5481 5494 5505
subst 5480 5481 5461 5484 5506
* 1 614
= 5425 5508
= 398 1
+ 17 51
+ 1 127
= 128 5512
spec 15 17 2333
spec 5513 51 5514
+ 127 51
= 1 5516
= 5516 1
+ 17 0
s 5519
s 4577
= 5521 208
add0 17
law 5523
refl 5520
law 5525
subst 5522 5519 17 5524 5526
addS 17 0
law 5528
subst 5518 5520 183 5527 5529
refl 5511
law 5531
subst 5517 5511 183 5530 5532
subst 5510 5511 5476 5515 5533
refl 608
law 5535
subst 5509 183 5476 5534 5536
subst 5475 5477 5461 5507 5537
refl 5423
law 5539
subst 5474 608 5461 5538 5540
subst 5427 5462 5429 5473 5541
subst 5427 5429 5424 5460 5542
subst 5422 5423 5424 5543 2333
mp 4758 5395 5544
mp 4684 4721 5545
= 760 4842
imp 5547 89
all 5548
imp 5549 89
+ 4847 127
= 17 5551
imp 5552 89
all 5553
imp 5554 89
imp 5555 89
imp 5550 5556
imp 5557 89
imp 5558 89
imp 4839 5559
imp 5560 89
imp 5561 89
imp 1005 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
+ 266 3137
= 3136 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 5570 5578
spec 5579 1 2333
mp 4640 5580 2333
mp 4677 5546 5581
mp 4670 2333 5582
intro 5583
gen 5584
mp 4642 4662 5585
intro 5586
dne 5587
intro 5588
gen 5589
intro 5590
gen 5591
mp 4393 4601 5592
intro 5593
intro 5594
intro 5595
gen 5596
gen 5597
gen 5598
gen 5599
gen 5600
gen 5601
mp 2169 4350 5602
intro 5603
* 5 51
spec 53 5 2333
* 142 51
+ 5607 2149
= 2148 5608
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
* 5 17
* 142 464
s 5617
+ 5618 1
= 5619 2009
imp 5620 89
all 5621
imp 5622 89
+ 2014 5617
= 17 5624
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
imp 5623 5629
imp 5630 89
imp 5631 89
imp 2005 5632
imp 5633 89
imp 5634 89
imp 1005 5635
imp 5636 89
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
all 5641
imp 5642 89
+ 818 1290
= 184 5644
imp 5645 89
all 5646
imp 5647 89
imp 5648 2113
all 5649
all 5650
+ 614 785
s 5652
* 5653 5
s 5654
= 657 5655
imp 5656 89
all 5657
imp 5658 89
* 1 5655
+ 5660 142
= 17 5661
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 5659 5666
imp 5667 89
imp 5668 89
imp 5651 5669
imp 5670 89
imp 5671 89
imp 1005 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
all 5678
imp 5679 89
= 760 5655
imp 5681 89
all 5682
imp 5683 89
+ 5660 127
= 17 5685
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 5684 5690
imp 5691 89
imp 5692 89
imp 5651 5693
imp 5694 89
imp 5695 89
imp 1005 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 119
imp 5680 5705
+ 1290 2097
= 184 5707
imp 5708 89
all 5709
imp 5710 89
imp 5711 3828
all 5712
all 5713
s 1998
* 5715 5
s 5716
= 657 5717
imp 5718 89
all 5719
imp 5720 89
* 1 5717
+ 5722 142
= 17 5723
imp 5724 89
all 5725
imp 5726 89
imp 5727 89
imp 5721 5728
imp 5729 89
imp 5730 89
imp 5714 5731
imp 5732 89
imp 5733 89
imp 1005 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
= 760 5717
imp 5743 89
all 5744
imp 5745 89
+ 5722 127
= 17 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5746 5752
imp 5753 89
imp 5754 89
imp 5714 5755
imp 5756 89
imp 5757 89
imp 1005 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 119
imp 5742 5767
all 5768
+ 127 142
spec 4552 5770 4553
spec 5769 1 5771
spec 5706 5616 5772
mp 2034 5773 2333
imp 2197 2113
all 5775
all 5776
imp 5777 2217
imp 5778 89
imp 5779 89
imp 1005 5780
imp 5781 89
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
all 5786
imp 5787 89
= 1874 5655
imp 5789 89
all 5790
imp 5791 89
+ 5660 1872
= 17 5793
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
imp 5792 5798
imp 5799 89
imp 5800 89
imp 5651 5801
imp 5802 89
imp 5803 89
imp 1005 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5788 5812
imp 778 3828
all 5814
all 5815
imp 5816 869
imp 5817 89
imp 5818 89
imp 1005 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
+ 1290 266
= 184 5828
imp 5829 89
all 5830
imp 5831 89
imp 5832 3828
all 5833
all 5834
* 266 127
s 5836
+ 5837 1
+ 785 142
s 5839
* 5840 5
s 5841
= 5838 5842
imp 5843 89
all 5844
imp 5845 89
* 1 5842
+ 5847 5836
= 17 5848
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
imp 5846 5853
imp 5854 89
imp 5855 89
imp 5835 5856
imp 5857 89
imp 5858 89
imp 1005 5859
imp 5860 89
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
all 5865
imp 5866 89
imp 5827 5867
all 5868
+ 2097 266
= 184 5870
imp 5871 89
all 5872
imp 5873 89
imp 5874 3959
all 5875
all 5876
+ 818 142
s 5878
* 5879 5
s 5880
= 1874 5881
imp 5882 89
all 5883
imp 5884 89
* 1 5881
+ 5886 1872
= 17 5887
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
imp 5885 5892
imp 5893 89
imp 5894 89
imp 5877 5895
imp 5896 89
imp 5897 89
imp 1005 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 4656 5906
all 5907
all 5908
imp 4479 5909
imp 778 4064
all 5911
all 5912
imp 5913 869
imp 5914 89
imp 5915 89
imp 1005 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 1289 4064
all 5925
all 5926
imp 5927 1887
imp 5928 89
imp 5929 89
imp 1005 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5924 5938
all 5939
all 5940
imp 5827 5941
all 5942
spec 1904 464 2333
spec 5943 127 5944
spec 5910 5 5945
mp 1997 5946 2333
spec 5869 142 5947
spec 5813 17 5948
mp 1983 5949 2333
mp 5643 5774 5950
subst 1274 1 5616 5951 2566
+ 464 2147
= 5953 2391
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
* 17 464
+ 5961 2147
* 17 51
+ 5963 2149
= 5962 5964
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5960 5971
+ 127 3066
= 4787 5973
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
+ 5276 3064
+ 1908 3066
= 5981 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
imp 5980 5989
all 5990
+ 1906 3135
+ 1908 3137
= 5992 5993
imp 5994 89
all 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 4691 6000
all 6001
all 6002
spec 1920 266 2333
spec 6003 17 6004
spec 5991 51 6005
spec 5972 5 6006
mp 1932 6007 2333
subst 5615 5616 1 5952 6008
subst 4443 5605 5 5606 6009
intro 6010
intro 6011
intro 6012
intro 6013
gen 6014
gen 6015
gen 6016
gen 6017
gen 6018
gen 6019
gen 6020
mp 2054 5604 6021
intro 6022
+ 1674 1056
* 127 142
+ 6025 1058
= 6024 6026
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
* 142 266
+ 6034 1074
+ 5617 1076
= 6035 6036
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
* 266 448
+ 1674 6044
= 6045 6026
imp 6046 89
all 6047
imp 6048 89
spec 6041 69 2333
* 464 69
+ 1906 6051
* 464 70
+ 1908 6053
= 6052 6054
spec 6047 70 2333
= 6045 1
* 17 1808
* 266 17
+ 464 6059
* 127 6060
= 6061 1
* 17 1809
* 127 4311
= 6064 1
* 1 5961
+ 6066 1908
* 266 163
+ 6025 6068
= 1 6069
= 6069 1
+ 1908 6066
+ 6025 1
+ 1 6025
= 6073 6074
spec 15 1908 2333
spec 6075 6066 6076
= 6069 6073
= 6068 1
* 1 17
* 464 6080
* 266 3237
= 6082 1
* 1 4323
* 5 5836
= 6085 59
* 1 266
= 1058 6087
spec 66 464 2333
spec 6088 17 6089
refl 6084
law 6091
subst 6086 4323 5961 6090 6092
* 1 464
* 6094 17
* 1010 1
* 5 1058
= 6096 6097
spec 86 1 2333
spec 85 464 6099
spec 6098 17 6100
* 1111 17
* 1056 127
= 6103 1768
spec 6088 1 6089
refl 6102
law 6106
subst 6104 1111 6094 6105 6107
= 1 6103
* 1056 1
* 266 59
= 6110 6111
* 1074 1
* 614 59
= 6113 6114
all 6115
spec 86 464 2333
spec 6116 1 6117
spec 6112 17 6118
subst 6109 6102 6081 6119 6107
subst 6083 6102 6095 6108 6120
subst 6083 6095 6084 6101 6121
subst 6083 6084 6066 6093 6122
= 6068 1058
= 353 1768
spec 66 17 2333
spec 6125 1 6126
refl 6053
law 6128
subst 6124 70 6080 6127 6129
subst 6079 6081 6066 6123 6130
refl 6054
law 6132
subst 6078 6053 6066 6131 6133
subst 6071 6072 6067 6077 6134
subst 6070 6054 6067 6135 6133
+ 6094 127
* 17 6137
+ 1010 142
* 127 6139
= 6140 1
* 17 6094
+ 6142 1908
* 127 1010
+ 6144 6025
= 6145 6074
= 6144 1
* 6080 464
* 3237 1
* 5 353
= 6149 6150
spec 85 17 6099
spec 6151 464 6152
* 70 464
* 163 266
= 6155 6087
refl 6154
law 6157
subst 6156 70 6080 6127 6158
= 1 6155
* 163 1
* 127 59
= 6161 6162
* 2170 1
* 142 59
= 6164 6165
all 6166
spec 86 17 2333
spec 6167 1 6168
spec 6163 464 6169
subst 6160 6154 6142 6170 6158
subst 6147 6154 6148 6159 6171
subst 6147 6148 6066 6153 6172
refl 6143
law 6174
subst 6146 6142 6066 6173 6175
+ 1010 1
* 127 6177
+ 6144 353
= 6178 6179
* 142 8
+ 2170 2172
= 6181 6182
all 6183
spec 74 17 2333
spec 6184 6094 6185
spec 6180 127 6186
subst 6141 6143 6067 6176 6187
= 6064 353
= 4311 1
+ 127 6094
+ 1 142
= 143 6192
spec 15 127 2333
spec 6193 6094 6194
= 4311 143
refl 1809
law 6197
subst 6196 1111 6094 6105 6198
subst 6190 6191 6137 6195 6199
refl 6063
law 6201
subst 6189 1809 6137 6200 6202
subst 6065 6138 6067 6188 6203
subst 6065 6067 6054 6136 6204
= 6061 353
refl 6058
law 6207
subst 6206 1808 1809 2333 6208
subst 6062 6063 6054 6205 6209
* 5 5961
+ 6211 1906
= 1 6061
+ 1639 142
* 17 6214
* 127 5435
= 6216 1
* 17 1639
+ 6218 1906
* 127 5276
+ 6220 1674
+ 1 1674
= 6221 6222
= 6220 1
* 5616 464
* 1908 1
* 17 353
= 6226 6227
all 6163
spec 86 5 2333
spec 6229 17 6230
spec 6228 464 6231
* 69 464
* 448 266
= 6234 6087
spec 6125 5 6126
refl 6233
law 6237
subst 6235 69 5616 6236 6238
= 1 6234
* 448 1
* 127 70
= 6241 6242
spec 6167 5 6168
spec 6243 464 6244
subst 6240 6233 6218 6245 6238
subst 6224 6233 6225 6239 6246
subst 6224 6225 6211 6232 6247
refl 6219
law 6249
subst 6223 6218 6211 6248 6250
+ 5276 1
* 127 6252
+ 6220 353
= 6253 6254
spec 6184 1639 6185
spec 6255 142 6256
subst 6217 6219 6212 6251 6257
= 6060 1
= 2935 4169
spec 15 142 2333
spec 6260 1639 6261
= 6060 2935
spec 6088 5 6089
refl 1808
law 6265
subst 6263 1109 1639 6264 6266
subst 6259 4660 6214 6262 6267
subst 6206 1808 6214 6268 6208
subst 6062 6215 6212 6258 6269
subst 6213 6058 6212 6270 6208
+ 1906 6211
+ 1674 1
= 6273 6222
spec 15 1906 2333
spec 6274 6211 6275
= 6045 6273
= 6044 1
* 464 5616
* 266 1908
= 6280 1
* 5 4323
* 17 5836
= 6283 70
refl 6282
law 6285
subst 6284 4323 5961 6090 6286
* 1639 17
* 5276 1
* 17 1058
= 6289 6290
spec 6229 464 6230
spec 6291 17 6292
* 1109 17
* 6059 127
= 6295 1768
refl 6294
law 6297
subst 6296 1109 1639 6264 6298
= 1 6295
* 6059 1
* 266 70
= 6301 6302
spec 6116 5 6117
spec 6303 17 6304
subst 6300 6294 6279 6305 6298
subst 6281 6294 6288 6299 6306
subst 6281 6288 6282 6293 6307
subst 6281 6282 6211 6287 6308
= 6044 1058
refl 6051
law 6311
subst 6310 69 5616 6236 6312
subst 6278 6279 6211 6309 6313
refl 6052
law 6315
subst 6277 6051 6211 6314 6316
subst 6057 6272 6212 6276 6317
subst 6057 6212 6058 6271 6318
subst 6057 6058 6054 6210 6319
mp 6055 6056 6320
intro 6321
mp 6049 6050 6322
intro 6323
mp 6043 2333 6324
intro 6325
gen 6326
mp 1812 2333 6327
intro 6328
dne 6329
mp 6033 2333 6330
intro 6331
gen 6332
mp 1815 2333 6333
intro 6334
dne 6335
intro 6336
gen 6337
gen 6338
gen 6339
gen 6340
mp 1921 6023 6341
intro 6342
imp 888 1854
all 6344
all 6345
imp 6346 908
imp 6347 89
imp 6348 89
imp 1005 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
all 6355
imp 6356 89
+ 785 884
= 184 6358
imp 6359 89
all 6360
imp 6361 89
imp 6362 1854
all 6363
all 6364
+ 266 656
s 6366
* 6367 5
s 6368
= 1874 6369
imp 6370 89
all 6371
imp 6372 89
* 1 6369
+ 6374 1872
= 17 6375
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
imp 6373 6380
imp 6381 89
imp 6382 89
imp 6365 6383
imp 6384 89
imp 6385 89
imp 1005 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6357 6394
all 6395
imp 1900 6396
all 6397
imp 250 1753
all 6399
all 6400
imp 6401 1145
imp 6402 89
imp 6403 89
imp 1005 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
all 6410
imp 6411 89
+ 614 0
= 184 6413
imp 6414 89
all 6415
imp 6416 89
imp 6417 1753
all 6418
all 6419
* 142 127
s 6421
+ 6422 1
+ 464 0
s 6424
* 6425 5
s 6426
= 6423 6427
imp 6428 89
all 6429
imp 6430 89
* 1 6427
+ 6432 6421
= 17 6433
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 6431 6438
imp 6439 89
imp 6440 89
imp 6420 6441
imp 6442 89
imp 6443 89
imp 1005 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6412 6452
all 6453
ind 1900
+ 785 0
= 184 6456
imp 6457 89
all 6458
imp 6459 89
imp 6460 1854
all 6461
all 6462
+ 266 0
s 6464
* 6465 5
s 6466
= 760 6467
imp 6468 89
all 6469
imp 6470 89
* 1 6467
+ 6472 127
= 17 6473
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
imp 6471 6478
imp 6479 89
imp 6480 89
imp 6463 6481
imp 6482 89
imp 6483 89
imp 1005 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
all 6490
imp 6491 89
= 1 69
= 70 17
imp 250 1854
all 6495
all 6496
imp 6497 1145
imp 6498 89
imp 6499 89
imp 1005 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6508 275
spec 1725 127 2333
spec 6509 1 6510
mp 6412 6511 2333
subst 1274 1 51 6512 2566
subst 6494 51 1 6513 5606
refl 59
law 6515
subst 6493 59 5 6514 6516
imp 4142 5411
imp 6518 89
imp 6519 89
imp 1005 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
= 1 4577
refl 5519
law 6530
subst 6529 5519 17 5524 6531
subst 6528 17 5519 6532 2333
subst 6492 5 59 6517 6533
intro 6534
gen 6535
mp 6454 6455 6536
imp 1009 1952
all 6538
all 6539
imp 6540 1044
imp 6541 89
imp 6542 89
imp 1005 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
= 5 6094
imp 6552 89
imp 6551 6553
imp 6554 89
imp 6555 89
all 6556
imp 1240 1952
all 6558
all 6559
imp 6560 1260
imp 6561 89
imp 6562 89
imp 1005 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 1354 2113
all 6572
all 6573
imp 6574 1580
imp 6575 89
imp 6576 89
imp 1005 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
= 5 6087
imp 6586 89
imp 6585 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 6571 6592
imp 888 2113
all 6594
all 6595
imp 6596 908
imp 6597 89
imp 6598 89
imp 1005 6599
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
all 6605
imp 6606 89
= 5 5508
imp 6608 89
imp 4048 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6607 6614
all 6615
spec 1778 142 2333
spec 6616 5 6617
spec 6593 1 6618
mp 6357 6619 2333
+ 818 1236
= 184 6621
imp 6622 89
all 6623
imp 6624 89
imp 6625 1952
all 6626
all 6627
* 266 142
s 6629
+ 6630 1
+ 614 658
s 6632
* 6633 5
s 6634
= 6631 6635
imp 6636 89
all 6637
imp 6638 89
* 1 6635
+ 6640 6629
= 17 6641
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
imp 6639 6646
imp 6647 89
imp 6648 89
imp 6628 6649
imp 6650 89
imp 6651 89
imp 1005 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
+ 1290 2201
= 184 6661
imp 6662 89
all 6663
imp 6664 89
imp 6665 2113
all 6666
all 6667
s 6358
* 6669 5
s 6670
= 760 6671
imp 6672 89
all 6673
imp 6674 89
* 1 6671
+ 6676 127
= 17 6677
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 6675 6682
imp 6683 89
imp 6684 89
imp 6668 6685
imp 6686 89
imp 6687 89
imp 1005 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
* 353 464
* 2170 266
= 6698 1
* 127 6094
* 142 1010
= 6701 2172
subst 2834 5 6094 2333 2843
refl 6700
law 6704
subst 6702 6094 5 6703 6705
* 1 1674
= 1 6701
= 6701 1
* 1768 464
* 5 142
* 6711 1
* 5 2172
= 6712 6713
spec 85 127 6099
spec 6714 464 6715
= 6698 6087
spec 3248 1 3249
refl 6697
law 6719
subst 6717 353 1768 6718 6720
= 1 6698
* 1109 1
* 464 59
= 6723 6724
all 6725
spec 86 127 2333
spec 6726 1 6727
spec 6166 464 6728
subst 6722 6697 6700 6729 6720
subst 6709 6697 6710 6721 6730
subst 6709 6710 6707 6716 6731
subst 6708 6700 6707 6732 6705
subst 6699 6710 6707 6716 6721
subst 6699 6707 6700 6733 6734
subst 6699 6700 163 6706 6735
* 614 142
* 6737 818
s 6738
+ 6739 1
= 6740 2530
imp 6741 89
all 6742
imp 6743 89
+ 2535 6738
= 17 6745
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
imp 6744 6750
imp 6751 89
imp 6752 89
imp 4560 6753
imp 6754 89
imp 6755 89
imp 1005 6756
imp 6757 89
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
all 6762
imp 6763 89
s 148
+ 142 183
+ 464 127
s 6767
= 6768 1
+ 17 142
+ 51 6770
+ 464 398
= 1 6772
= 6772 1
+ 142 5476
+ 464 5478
= 6776 1
+ 51 148
+ 51 6767
= 6779 231
spec 6260 17 6261
refl 6778
law 6782
subst 6780 148 6770 6781 6783
+ 464 231
+ 51 2935
= 6785 6786
+ 266 8
+ 5 5439
= 6788 6789
all 6790
spec 34 142 2333
spec 6791 51 6792
spec 6787 17 6793
subst 6777 6778 6771 6784 6794
= 6772 2935
refl 6766
law 6797
subst 6796 183 5476 5534 6798
subst 6774 6775 6771 6795 6799
subst 6773 6766 6771 6800 6798
+ 6770 51
+ 127 464
+ 6803 51
= 6804 1
+ 51 142
+ 17 6806
+ 127 231
+ 51 128
= 6808 6809
+ 142 8
+ 5 143
= 6811 6812
all 6813
spec 34 17 2333
spec 6814 51 6815
spec 6810 142 6816
+ 142 51
+ 17 6818
+ 464 51
+ 127 6820
= 6821 128
spec 6260 51 6261
refl 6819
law 6824
subst 6822 6818 6806 6823 6825
+ 6803 1
+ 127 2935
= 6827 6828
+ 142 5
+ 6830 1
= 6831 6811
all 6832
spec 23 17 2333
spec 6833 142 6834
spec 6829 51 6835
subst 6805 6819 6807 6826 6836
subst 6805 6807 6771 6817 6837
s 6770
= 1 6804
+ 6770 0
s 6841
+ 6803 0
s 6843
= 6844 208
add0 6770
law 6846
refl 6842
law 6848
subst 6845 6841 6770 6847 6849
addS 6770 0
law 6851
subst 6805 6842 6839 6850 6852
refl 6802
law 6854
subst 6840 6802 6839 6853 6855
= 6768 208
refl 6765
law 6858
subst 6857 148 6770 6781 6859
subst 6769 6839 6802 6856 6860
subst 6769 6802 6771 6838 6861
subst 6769 6771 6766 6801 6862
+ 818 614
= 184 6864
imp 6865 89
all 6866
imp 6867 89
imp 6868 1952
all 6869
all 6870
+ 614 464
s 6872
* 6873 5
s 6874
= 5838 6875
imp 6876 89
all 6877
imp 6878 89
* 1 6875
+ 6880 5836
= 17 6881
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
imp 6879 6886
imp 6887 89
imp 6888 89
imp 6871 6889
imp 6890 89
imp 6891 89
imp 1005 6892
imp 6893 89
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
+ 1290 785
= 184 6901
imp 6902 89
all 6903
imp 6904 89
imp 6905 2113
all 6906
all 6907
s 1285
* 6909 5
s 6910
= 760 6911
imp 6912 89
all 6913
imp 6914 89
* 1 6911
+ 6916 127
= 17 6917
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 6915 6922
imp 6923 89
imp 6924 89
imp 6908 6925
imp 6926 89
imp 6927 89
imp 1005 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
s 6901
= 184 6937
imp 6938 89
all 6939
imp 6940 89
imp 6941 2113
all 6942
all 6943
* 127 818
s 6945
+ 6946 1
s 6909
* 6948 5
s 6949
= 6947 6950
imp 6951 89
all 6952
imp 6953 89
* 1 6950
+ 6955 6945
= 17 6956
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
imp 6954 6961
imp 6962 89
imp 6963 89
imp 6944 6964
imp 6965 89
imp 6966 89
imp 1005 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6936 6975
imp 888 3828
all 6977
all 6978
* 127 1290
s 6980
+ 6981 1
= 6982 894
imp 6983 89
all 6984
imp 6985 89
+ 899 6980
= 17 6987
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
imp 6986 6992
imp 6993 89
imp 6994 89
imp 6979 6995
imp 6996 89
imp 6997 89
imp 1005 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
imp 5827 7006
all 7007
spec 1703 464 2333
spec 7008 148 7009
spec 6976 353 7010
* 614 127
s 7012
+ 7013 1
= 7014 6911
imp 7015 89
all 7016
imp 7017 89
+ 6916 7012
= 17 7019
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
imp 7018 7024
imp 7025 89
imp 7026 89
imp 6908 7027
imp 7028 89
imp 7029 89
imp 1005 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 6585 7038
spec 7039 1 2333
mp 6551 7040 2333
mp 6900 7011 7041
subst 6764 6765 6766 6863 7042
subst 6696 6697 163 6736 7043
intro 7044
mp 6552 2333 2333
intro 7046
intro 7047
mp 6554 2333 7048
intro 7049
dne 7050
mp 6552 7045 7051
intro 7052
mp 6551 2333 2333
intro 7054
intro 7055
mp 6554 2333 7056
intro 7057
dne 7058
mp 6551 7053 7059
intro 7060
mp 6555 7061 2333
mp 6660 2333 7062
intro 7063
gen 7064
mp 6557 6620 7065
intro 7066
dne 7067
intro 7068
gen 7069
intro 7070
gen 7071
mp 6398 6537 7072
intro 7073
gen 7074
gen 7075
gen 7076
mp 1905 6343 7077
intro 7078
+ 464 1056
+ 127 1058
= 7080 7081
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
+ 266 1074
+ 142 1076
= 7089 7090
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
+ 464 1074
= 7098 7090
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
all 7103
+ 614 1922
+ 464 1924
= 7105 7106
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
+ 785 2147
+ 266 2149
= 7114 7115
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
* 785 148
+ 614 7123
= 7124 7106
imp 7125 89
all 7126
imp 7127 89
spec 7120 150 2333
* 614 150
+ 266 7130
* 614 25
+ 142 7132
= 7131 7133
spec 7126 25 2333
= 7124 1
+ 266 7012
+ 7137 1074
* 785 142
+ 614 7139
* 785 17
+ 7140 7141
= 7142 1
* 614 17
+ 464 7144
+ 7145 1074
* 785 127
+ 266 7147
+ 7148 7141
= 7149 1
+ 7098 7144
+ 266 7141
+ 7152 7147
= 7153 1
+ 7090 7144
+ 464 1922
+ 7156 7147
= 7157 1
* 17 614
+ 7159 142
+ 5508 7160
* 785 150
+ 464 7162
= 1 7163
= 7163 1
+ 5508 7159
+ 142 7166
* 127 785
+ 1738 7168
+ 464 7169
= 7170 1
+ 142 7159
+ 5508 7172
+ 464 7168
+ 1738 7174
+ 1738 1
= 7175 7176
spec 6260 7159 6261
refl 7173
law 7179
subst 7177 7172 7160 7178 7180
+ 464 7176
+ 1738 2935
= 7182 7183
spec 6791 5508 6792
spec 7184 7159 7185
subst 7171 7173 7161 7181 7186
= 7163 2935
= 7162 1
* 614 42
+ 5 127
* 785 7191
= 7192 1
+ 1076 7144
+ 1922 7147
= 7195 1
+ 5508 7144
+ 1738 7147
= 7198 7176
spec 4172 17 4173
refl 7197
law 7201
subst 7199 7144 7159 7200 7202
+ 1 7147
= 7195 7204
spec 4172 1 4173
refl 7194
law 7207
subst 7205 1076 5508 7206 7208
subst 7196 7197 7166 7203 7209
* 785 8
+ 1922 1924
= 7211 7212
* 818 8
+ 2147 2149
= 7214 7215
all 7216
spec 74 614 2333
spec 7217 1 7218
spec 7213 17 7219
subst 7193 7194 7166 7210 7220
= 7162 1924
spec 5513 1 5514
refl 7132
law 7224
subst 7222 25 42 7223 7225
subst 7189 7190 7166 7221 7226
refl 7133
law 7228
subst 7188 7132 7166 7227 7229
subst 7165 7167 7161 7187 7230
subst 7164 7133 7161 7231 7229
+ 5508 142
+ 7233 7159
+ 1738 464
+ 7235 7168
= 7236 1
+ 7235 1
= 7238 7183
* 17 818
+ 7240 5
+ 7241 1
+ 7240 8
= 7242 7243
all 7244
spec 23 5508 2333
spec 7245 142 7246
spec 7239 7159 7247
subst 7237 7173 7161 7181 7248
+ 7233 7144
+ 7235 7147
= 7251 7238
refl 7250
law 7253
subst 7252 7144 7159 7200 7254
= 7157 7204
= 7156 1
+ 142 5508
spec 6260 5508 6261
= 7156 2935
refl 7090
law 7261
subst 7260 1076 5508 7206 7262
subst 7257 7258 7233 7259 7263
refl 7155
law 7265
subst 7256 7090 7233 7264 7266
subst 7158 7250 7234 7255 7267
subst 7158 7234 7161 7249 7268
subst 7158 7161 7133 7232 7269
= 7153 7204
refl 7151
law 7272
subst 7271 7098 7090 2333 7273
subst 7154 7155 7133 7270 7274
+ 7159 464
+ 1512 7276
= 1 7153
+ 1512 464
+ 7279 7159
* 17 785
+ 7281 266
+ 7282 7168
= 7283 1
+ 464 7159
+ 1512 7285
+ 266 7168
+ 7281 7287
+ 7281 1
= 7288 7289
spec 5453 7159 5454
refl 7286
law 7292
subst 7290 7285 7276 7291 7293
+ 7282 1
+ 7281 5439
= 7295 7296
+ 6945 5
+ 7298 1
+ 6945 8
= 7299 7300
all 7301
spec 23 1512 2333
spec 7302 464 7303
spec 7297 7159 7304
subst 7284 7286 7277 7294 7305
+ 7279 7144
+ 7282 7147
= 7308 7295
refl 7307
law 7310
subst 7309 7144 7159 7200 7311
= 7152 1
+ 464 1512
spec 5453 1512 5454
= 7152 5439
spec 4172 5 4173
refl 7098
law 7318
subst 7316 1074 1512 7317 7319
subst 7313 7314 7279 7315 7320
subst 7271 7098 7279 7321 7273
subst 7154 7307 7280 7312 7322
subst 7154 7280 7277 7306 7323
subst 7278 7151 7277 7324 7273
+ 7276 1512
+ 7168 266
+ 7327 7281
= 7328 1
+ 7159 7279
+ 7168 7289
+ 7168 1
+ 7281 7332
= 7331 7333
* 142 818
+ 7335 8
+ 7335 1
+ 5 7337
= 7336 7338
all 7339
spec 34 7159 2333
spec 7340 1512 7341
spec 7334 464 7342
+ 7159 7314
+ 266 7281
+ 7168 7345
= 7346 7332
refl 7344
law 7348
subst 7347 7314 7279 7315 7349
+ 7327 1
+ 7168 5439
= 7351 7352
+ 7335 5
+ 7354 1
= 7355 7336
all 7356
spec 23 7159 2333
spec 7357 464 7358
spec 7353 1512 7359
subst 7329 7344 7330 7350 7360
subst 7329 7330 7277 7343 7361
+ 7276 1074
+ 7327 7141
= 7364 7351
refl 7363
law 7366
subst 7365 1074 1512 7317 7367
+ 1 7141
= 7149 7369
= 7148 1
= 7148 5439
refl 7145
law 7373
subst 7372 7144 7159 7200 7374
subst 7371 7285 7276 7291 7375
refl 7146
law 7377
subst 7370 7145 7276 7376 7378
subst 7150 7363 7326 7368 7379
subst 7150 7326 7277 7362 7380
subst 7150 7277 7151 7325 7381
subst 7150 7151 7133 7275 7382
= 7142 7369
refl 7138
law 7385
subst 7384 7137 7145 2333 7386
subst 7143 7146 7133 7383 7387
+ 1512 5437
= 1 7142
+ 5437 1512
+ 2117 614
+ 7392 7281
= 7393 1
+ 1512 266
+ 5430 7395
+ 2117 7289
+ 2117 1
+ 7281 7398
= 7397 7399
+ 4611 8
+ 4611 1
+ 5 7402
= 7401 7403
all 7404
spec 34 5430 2333
spec 7405 1512 7406
spec 7400 266 7407
+ 266 1512
+ 5430 7409
+ 614 7281
+ 2117 7411
= 7412 7398
spec 5482 1512 5483
refl 7410
law 7415
subst 7413 7409 7395 7414 7416
+ 7392 1
+ 2117 5467
= 7418 7419
+ 4611 5
+ 7421 1
= 7422 7401
all 7423
spec 23 5430 2333
spec 7424 266 7425
spec 7420 1512 7426
subst 7394 7410 7396 7417 7427
subst 7394 7396 7389 7408 7428
+ 5437 1074
+ 7392 7141
= 7431 7418
refl 7430
law 7433
subst 7432 1074 1512 7317 7434
= 7140 1
spec 5482 5430 5483
= 7140 5467
spec 4172 127 4173
refl 7137
law 7440
subst 7438 7012 5430 7439 7441
subst 7436 5431 5437 7437 7442
subst 7384 7137 5437 7443 7386
subst 7143 7430 7391 7435 7444
subst 7143 7391 7389 7429 7445
subst 7390 7138 7389 7446 7386
+ 1512 5430
+ 266 7448
+ 7281 2117
+ 614 7450
= 7451 1
+ 1512 5431
+ 7281 2118
= 7454 7289
refl 7453
law 7456
subst 7455 5431 5437 7437 7457
+ 614 7289
+ 7281 5467
= 7459 7460
+ 785 8
+ 785 1
+ 5 7463
= 7462 7464
all 7465
spec 34 266 2333
spec 7466 1512 7467
spec 7461 5430 7468
subst 7452 7453 7389 7458 7469
= 7124 5467
= 7123 1
* 614 7191
* 785 6770
= 7474 1
+ 1074 7012
+ 7141 7139
= 7477 1
+ 1512 7012
+ 7281 7139
= 7480 7289
refl 7479
law 7482
subst 7481 7012 5430 7439 7483
+ 1 7139
= 7477 7485
refl 7476
law 7487
subst 7486 1074 1512 7317 7488
subst 7478 7479 7448 7484 7489
* 785 25
+ 7141 1924
= 7491 7492
spec 7217 5 7218
spec 7493 127 7494
subst 7475 7476 7448 7490 7495
= 7123 1924
spec 6193 5 6194
refl 7130
law 7499
subst 7497 150 7191 7498 7500
subst 7472 7473 7448 7496 7501
refl 7131
law 7503
subst 7471 7130 7448 7502 7504
subst 7136 7449 7389 7470 7505
subst 7136 7389 7138 7447 7506
subst 7136 7138 7133 7388 7507
mp 7134 7135 7508
intro 7509
mp 7128 7129 7510
intro 7511
mp 7122 2333 7512
intro 7513
gen 7514
mp 7101 2333 7515
intro 7516
dne 7517
mp 7113 2333 7518
intro 7519
gen 7520
mp 7104 2333 7521
intro 7522
dne 7523
mp 7097 2333 7524
intro 7525
gen 7526
mp 1812 2333 7527
intro 7528
dne 7529
mp 7088 2333 7530
intro 7531
gen 7532
mp 1815 2333 7533
intro 7534
dne 7535
intro 7536
intro 7537
gen 7538
gen 7539
gen 7540
gen 7541
mp 1838 7079 7542
intro 7543
* 17 0
+ 5 7545
+ 5 70
= 7546 7547
imp 7548 89
all 7549
imp 7550 89
spec 1803 0 2333
* 5 0
+ 1 7553
= 7554 7554
spec 7549 0 2333
refl 7554
law 7557
mp 7555 7556 7558
intro 7559
mp 7551 7552 7560
intro 7561
gen 7562
gen 7563
mp 1807 7544 7564
intro 7565
imp 1240 1753
all 7567
all 7568
= 657 1246
imp 7570 89
all 7571
imp 7572 89
+ 1251 142
= 17 7574
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
imp 7573 7579
imp 7580 89
imp 7581 89
imp 7569 7582
imp 7583 89
imp 7584 89
imp 1005 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 7569 1260
imp 7594 89
imp 7595 89
imp 1005 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
imp 7604 119
imp 7593 7605
all 7606
all 7607
imp 1794 7608
all 7609
= 657 233
imp 7611 89
all 7612
imp 7613 89
+ 238 142
= 17 7615
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
imp 7614 7620
imp 7621 89
imp 7622 89
imp 2511 7623
imp 7624 89
imp 7625 89
imp 1005 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 2522 119
imp 7634 7635
all 7636
all 7637
ind 1794
imp 6412 275
spec 1725 17 2333
spec 7640 1 7641
mp 2522 7642 2333
subst 1274 1 51 7643 2566
spec 7640 5 7641
mp 7634 7645 2333
subst 4480 51 1 7644 7646
intro 7647
intro 7648
gen 7649
gen 7650
mp 7638 7639 7651
imp 2065 1580
imp 7653 89
imp 7654 89
imp 1005 7655
imp 7656 89
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
= 17 3247
imp 7664 89
imp 7663 7665
imp 7666 89
imp 7667 89
all 7668
= 184 2201
imp 7670 89
all 7671
imp 7672 89
imp 7673 1854
all 7674
all 7675
s 884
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
imp 1955 2255
imp 7705 89
imp 7706 89
imp 1005 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 7715 6553
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 7704 7720
imp 888 1952
all 7722
all 7723
imp 7724 908
imp 7725 89
imp 7726 89
imp 1005 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
imp 3936 6587
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 7735 7740
all 7741
spec 1778 127 2333
spec 7742 17 7743
spec 7721 5 7744
mp 7593 7745 2333
= 17 6094
imp 7747 89
imp 7715 7748
imp 7749 89
imp 7750 89
all 7751
= 657 7679
imp 7753 89
all 7754
imp 7755 89
+ 7684 142
= 17 7757
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
imp 7756 7762
imp 7763 89
imp 7764 89
imp 7676 7765
imp 7766 89
imp 7767 89
imp 1005 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
= 184 2718
imp 7777 89
all 7778
imp 7779 89
imp 7780 1952
all 7781
all 7782
s 1236
* 7784 5
s 7785
= 760 7786
imp 7787 89
all 7788
imp 7789 89
* 1 7786
+ 7791 127
= 17 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 7790 7797
imp 7798 89
imp 7799 89
imp 7783 7800
imp 7801 89
imp 7802 89
imp 1005 7803
imp 7804 89
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
all 7809
imp 7810 89
imp 5788 6587
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
imp 7811 7816
spec 6616 127 6617
spec 7817 5 7818
mp 7776 7819 2333
= 127 17
= 142 1
= 5276 1
= 1 127
mp 7747 2333 2333
intro 7825
intro 7826
mp 7749 2333 7827
intro 7828
dne 7829
refl 17
law 7831
subst 7824 17 6094 7830 7832
= 5276 6087
= 657 1958
imp 7835 89
all 7836
imp 7837 89
+ 1963 142
= 17 7839
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
imp 7838 7844
imp 7845 89
imp 7846 89
imp 1955 7847
imp 7848 89
imp 7849 89
imp 1005 7850
imp 7851 89
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
= 1956 2203
imp 7859 89
all 7860
imp 7861 89
+ 2208 464
= 17 7863
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
imp 7862 7868
imp 7869 89
imp 7870 89
imp 5777 7871
imp 7872 89
imp 7873 89
imp 1005 7874
imp 7875 89
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
imp 5788 4480
imp 7882 7883
imp 4761 2734
imp 7885 89
imp 7886 89
imp 1005 7887
imp 7888 89
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 4761 3006
imp 7896 89
imp 7897 89
imp 1005 7898
imp 7899 89
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 7906 119
imp 7895 7907
all 7908
spec 7909 5 2333
spec 7884 1 7910
= 127 1639
imp 7912 89
imp 7858 7913
mp 7858 2333 2333
intro 7915
intro 7916
mp 7914 2333 7917
intro 7918
dne 7919
mp 7858 7911 7920
mp 7715 2333 2333
intro 7922
intro 7923
mp 7749 2333 7924
intro 7925
dne 7926
mp 7715 7921 7927
refl 1639
law 7929
subst 7834 5 1 7928 7930
subst 7823 6094 17 7833 7931
mp 7912 2333 2333
intro 7933
intro 7934
mp 7914 2333 7935
intro 7936
dne 7937
subst 7822 1639 17 7932 7938
mp 7821 2333 7939
intro 7940
gen 7941
mp 7752 7820 7942
intro 7943
dne 7944
mp 37 2333 7945
intro 7946
gen 7947
mp 7669 7746 7948
intro 7949
dne 7950
intro 7951
intro 7952
gen 7953
gen 7954
intro 7955
gen 7956
mp 7610 7652 7957
gen 7958
mp 1796 7566 7959
intro 7960
imp 7669 89
= 127 6094
imp 7963 89
imp 7715 7964
imp 7965 89
imp 7966 89
all 7967
imp 7968 89
* 658 17
s 7970
= 7 7971
imp 7972 89
all 7973
imp 7974 89
* 1 7971
+ 7976 5
= 127 7977
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
imp 7975 7982
imp 7983 89
imp 7984 89
all 7985
= 464 258
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
imp 256 7991
imp 7992 89
imp 7993 89
all 7994
imp 7995 89
all 7996
spec 435 5 2333
spec 7997 1 7998
spec 433 127 7999
= 142 6087
imp 8001 89
imp 5788 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
spec 8005 1 2333
= 142 998
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
imp 997 8013
imp 8014 89
= 266 258
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
imp 256 8020
imp 8021 89
= 266 1846
imp 8023 89
all 8024
imp 8025 89
imp 8026 89
imp 1845 8027
imp 8028 89
imp 8022 8029
imp 1354 8030
all 8031
all 8032
= 184 1359
imp 8034 89
all 8035
imp 8036 89
+ 1364 17
= 142 8038
imp 8039 89
all 8040
imp 8041 89
imp 8042 89
imp 8037 8043
imp 8044 89
imp 8045 89
imp 8033 8046
imp 8047 89
imp 8048 89
imp 8015 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
spec 7713 17 2333
* 51 17
s 8056
= 993 8057
imp 8058 89
all 8059
imp 8060 89
* 1 8057
+ 8062 51
= 127 8063
imp 8064 89
all 8065
imp 8066 89
imp 8067 89
imp 8061 8068
imp 8069 89
* 281 142
s 8071
= 1740 8072
imp 8073 89
all 8074
imp 8075 89
* 1 8072
+ 8077 1738
= 464 8078
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
imp 8076 8083
imp 8084 89
imp 842 8085
imp 1009 8086
all 8087
all 8088
imp 8089 7985
imp 8090 89
imp 8091 89
imp 8070 8092
imp 8093 89
spec 8052 5 2333
mp 8070 2333 2333
= 760 2201
imp 8097 89
all 8098
imp 8099 89
= 7 484
imp 8101 89
all 8102
imp 8103 89
* 1 484
+ 8105 5
= 266 8106
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
imp 8104 8111
imp 8112 89
* 925 464
s 8114
= 1841 8115
imp 8116 89
all 8117
imp 8118 89
* 1 8115
+ 8120 1839
= 266 8121
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
imp 8119 8126
imp 8127 89
imp 8113 8128
imp 8100 8129
* 281 266
s 8131
= 1939 8132
imp 8133 89
all 8134
imp 8135 89
* 1 8132
+ 8137 1937
= 614 8138
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 8136 8143
imp 8144 89
imp 623 8145
imp 7780 8146
all 8147
spec 8148 5 2333
spec 8130 1 8149
= 5467 1236
imp 8151 89
all 8152
imp 8153 89
= 760 785
imp 8155 89
all 8156
imp 8157 89
= 7463 5
imp 8159 89
all 8160
imp 8161 89
imp 8162 2949
imp 8158 8163
= 657 17
imp 8165 89
all 8166
imp 8167 89
= 657 5
imp 8169 89
all 8170
imp 8171 89
imp 123 8172
imp 8168 8173
all 8174
spec 140 6 2333
spec 8175 266 8176
spec 8164 884 8177
mp 1009 8178 2333
spec 117 266 2333
mp 8154 8179 8180
mp 1240 8150 8181
mp 842 8182 2333
intro 8183
intro 8184
gen 8185
gen 8186
mp 8089 2333 8187
mp 7984 8188 2333
intro 8189
mp 8091 8096 8190
intro 8191
mp 8094 8095 8192
intro 8193
mp 8054 8055 8194
intro 8195
mp 7715 2333 8196
* 1244 17
s 8198
= 1012 8199
imp 8200 89
all 8201
imp 8202 89
* 1 8199
+ 8204 1010
= 127 8205
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 8203 8210
imp 8211 89
= 657 8199
imp 8213 89
all 8214
imp 8215 89
+ 8204 142
= 127 8217
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
imp 8216 8222
imp 8223 89
* 7677 127
s 8225
= 1956 8226
imp 8227 89
all 8228
imp 8229 89
* 1 8226
+ 8231 464
= 142 8232
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
imp 8230 8237
imp 8238 89
= 7 8226
imp 8240 89
all 8241
imp 8242 89
+ 8231 5
= 142 8244
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
imp 8243 8249
imp 8250 89
imp 8251 7822
imp 8239 8252
* 7784 142
s 8254
= 184 8255
imp 8256 89
all 8257
imp 8258 89
* 1 8255
+ 8260 17
= 464 8261
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
imp 8259 8266
imp 8267 89
= 7 8255
imp 8269 89
all 8270
imp 8271 89
+ 8260 5
= 464 8273
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
imp 8272 8278
imp 8279 89
imp 8280 119
imp 8268 8281
all 8282
= 184 484
imp 8284 89
all 8285
imp 8286 89
+ 8105 17
= 266 8288
imp 8289 89
all 8290
imp 8291 89
imp 8292 89
imp 8287 8293
imp 8294 89
imp 8113 119
imp 8295 8296
all 8297
all 8298
= 614 558
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
imp 556 8304
imp 8305 89
= 614 712
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
imp 711 8311
imp 8312 89
imp 8313 119
imp 8306 8314
all 8315
all 8316
all 8317
spec 725 17 2333
spec 8318 5 8319
spec 8299 656 8320
spec 8283 127 8321
spec 8253 6094 8322
mp 8224 8323 2333
= 1956 658
imp 8325 89
all 8326
imp 8327 89
= 2652 884
imp 8329 89
all 8330
imp 8331 89
* 884 127
s 8333
= 7 8334
imp 8335 89
all 8336
imp 8337 89
* 1 8334
+ 8339 5
= 142 8340
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
imp 8338 8345
imp 8346 89
= 1514 8226
imp 8348 89
all 8349
imp 8350 89
+ 8231 1512
= 142 8352
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 8351 8357
imp 8358 89
imp 8347 8359
imp 8332 8360
imp 1240 8086
all 8362
spec 8363 142 2333
spec 8361 1 8364
spec 107 656 2333
mp 8328 8365 8366
mp 7984 8367 2333
mp 8212 8324 8368
mp 7963 8197 8369
intro 8370
mp 7966 8008 8371
intro 8372
mp 8007 2333 8373
intro 8374
gen 8375
mp 7986 8000 8376
intro 8377
dne 8378
intro 8379
mp 907 2333 2333
intro 8381
intro 8382
mp 1727 2333 8383
intro 8384
dne 8385
mp 907 8380 8386
intro 8387
mp 1673 2333 2333
intro 8389
intro 8390
mp 1727 2333 8391
intro 8392
dne 8393
mp 1673 8388 8394
intro 8395
mp 1728 2333 2333
intro 8397
intro 8398
mp 1730 2333 8399
intro 8400
dne 8401
mp 1728 8396 8402
intro 8403
mp 1005 2333 2333
intro 8405
intro 8406
mp 1730 2333 8407
intro 8408
dne 8409
mp 1005 8404 8410
intro 8411
mp 1731 8412 2333
mp 7969 2333 8413
intro 8414
gen 8415
mp 1733 2333 8416
intro 8417
dne 8418
mp 7962 2333 8419
intro 8420
gen 8421
mp 1736 2333 8422
intro 8423
dne 8424
intro 8425
gen 8426
gen 8427
gen 8428
mp 1779 7961 8429
intro 8430
= 5 51
= 17 51
= 657 8057
imp 8434 89
all 8435
imp 8436 89
+ 8062 142
= 127 8438
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
imp 8437 8443
imp 8444 89
= 7 8057
imp 8446 89
all 8447
imp 8448 89
+ 8062 5
= 127 8450
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
imp 8449 8455
imp 8456 89
= 127 1
imp 8457 8458
imp 8445 8459
* 51 127
s 8461
= 184 8462
imp 8463 89
all 8464
imp 8465 89
* 1 8462
+ 8467 17
= 142 8468
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
imp 8466 8473
imp 8474 89
= 7 8462
imp 8476 89
all 8477
imp 8478 89
+ 8467 5
= 142 8480
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
imp 8479 8485
imp 8486 89
imp 8487 119
imp 8475 8488
all 8489
= 266 558
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
imp 556 8495
imp 8496 89
= 266 712
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
imp 711 8502
imp 8503 89
imp 8504 119
imp 8497 8505
all 8506
all 8507
all 8508
spec 725 5 2333
spec 8509 1 8510
spec 723 0 8511
spec 8490 17 8512
spec 8460 51 8513
mp 1144 8514 2333
mp 1005 8515 2333
intro 8516
mp 1144 2333 2333
intro 8518
intro 8519
mp 1713 2333 8520
intro 8521
dne 8522
mp 1144 8517 8523
intro 8524
mp 1712 2333 2333
intro 8526
intro 8527
mp 1713 2333 8528
intro 8529
dne 8530
mp 1712 8525 8531
intro 8532
mp 1714 2333 2333
intro 8534
intro 8535
mp 1716 2333 8536
intro 8537
dne 8538
mp 1714 8533 8539
intro 8540
mp 1716 2333 8407
intro 8542
dne 8543
mp 1005 8541 8544
intro 8545
mp 1717 8546 2333
mp 8433 2333 8547
intro 8548
gen 8549
mp 1719 2333 8550
intro 8551
dne 8552
mp 8432 2333 8553
intro 8554
gen 8555
mp 1722 2333 8556
intro 8557
dne 8558
intro 8559
gen 8560
gen 8561
mp 1726 8431 8562
intro 8563
imp 1737 89
all 8565
imp 8566 89
imp 1707 8567
all 8568
imp 1723 89
all 8570
imp 8571 89
ind 1707
spec 8570 51 2333
spec 1669 1 2333
mp 1669 8574 8575
intro 8576
mp 8572 8573 8577
imp 7604 89
all 8579
imp 8580 89
spec 8579 6080 2333
* 127 266
s 8583
+ 8584 1
= 8585 1246
imp 8586 89
all 8587
imp 8588 89
+ 1251 8583
= 17 8590
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
imp 8589 8595
imp 8596 89
imp 8597 89
imp 7569 8598
imp 8599 89
imp 8600 89
imp 1005 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
imp 1767 8609
s 5430
+ 8611 1
= 8612 894
imp 8613 89
all 8614
imp 8615 89
+ 899 5430
= 17 8617
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
imp 8616 8622
imp 8623 89
imp 8624 89
imp 6346 8625
imp 8626 89
imp 8627 89
imp 1005 8628
imp 8629 89
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
imp 1868 8636
all 8637
spec 1703 17 2333
spec 8638 5 8639
spec 8610 1 8640
mp 1541 8641 2333
mp 1700 8582 8642
intro 8643
mp 8581 2333 8644
intro 8645
gen 8646
mp 1706 2333 8647
intro 8648
dne 8649
intro 8650
gen 8651
mp 8569 8578 8652
gen 8653
mp 1709 8564 8654
intro 8655
s 6034
+ 8657 1
= 8658 1246
imp 8659 89
all 8660
imp 8661 89
+ 1251 6034
= 17 8663
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
imp 8662 8668
imp 8669 89
imp 8670 89
imp 7569 8671
imp 8672 89
imp 8673 89
imp 1005 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
s 4154
+ 8683 1
= 8684 7679
imp 8685 89
all 8686
imp 8687 89
+ 7684 4154
= 17 8689
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
imp 8688 8694
imp 8695 89
imp 8696 89
imp 7676 8697
imp 8698 89
imp 8699 89
imp 1005 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
= 7 481
imp 8709 89
all 8710
imp 8711 89
* 1 481
+ 8713 5
= 266 8714
imp 8715 89
all 8716
imp 8717 89
imp 8718 89
imp 8712 8719
imp 8720 89
imp 8721 265
imp 7673 8722
all 8723
all 8724
imp 8725 89
imp 8696 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 8731 89
all 8732
imp 623 265
imp 7780 8734
all 8735
all 8736
imp 8737 89
imp 7799 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
all 8744
imp 8745 89
= 818 787
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
imp 784 8751
imp 8752 89
imp 8753 265
imp 778 8754
all 8755
all 8756
imp 8757 89
imp 774 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
all 8764
imp 8765 89
all 8766
all 8767
spec 810 5 2333
spec 8768 1 8769
spec 808 398 8770
spec 8746 1906 8771
s 4163
+ 8773 1
= 8774 7786
imp 8775 89
all 8776
imp 8777 89
+ 7791 4163
= 17 8779
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
imp 8778 8784
imp 8785 89
imp 8786 89
imp 7783 8787
imp 8788 89
imp 8789 89
imp 1005 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
= 184 2787
imp 8799 89
all 8800
imp 8801 89
imp 8802 2113
all 8803
all 8804
* 614 818
s 8806
+ 8807 1
s 2201
* 8809 5
s 8810
= 8808 8811
imp 8812 89
all 8813
imp 8814 89
* 1 8811
+ 8816 8806
= 17 8817
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
imp 8815 8822
imp 8823 89
imp 8824 89
imp 8805 8825
imp 8826 89
imp 8827 89
imp 1005 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
= 127 998
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
imp 997 8841
imp 8842 89
= 464 1944
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
imp 1943 8848
imp 8849 89
imp 7993 8850
imp 7780 8851
all 8852
all 8853
= 127 8779
imp 8855 89
all 8856
imp 8857 89
imp 8858 89
imp 8778 8859
imp 8860 89
imp 8861 89
imp 8854 8862
imp 8863 89
imp 8864 89
imp 8843 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
spec 8834 5 2333
spec 8868 1 2333
= 993 8462
imp 8873 89
all 8874
imp 8875 89
+ 8467 51
= 142 8877
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 8876 8882
imp 8883 89
= 231 884
imp 8885 89
all 8886
imp 8887 89
= 231 1236
imp 8889 89
all 8890
imp 8891 89
* 51 142
s 8893
= 7 8894
imp 8895 89
all 8896
imp 8897 89
* 1 8894
+ 8899 5
= 464 8900
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 8898 8905
imp 8906 89
imp 8907 8457
imp 8892 8908
spec 8724 0 2333
spec 8909 51 8910
spec 335 464 2333
mp 8888 8911 8912
mp 8884 8913 2333
mp 1005 2333 8914
= 5 614
imp 8916 89
* 281 464
s 8918
= 1841 8919
imp 8920 89
all 8921
imp 8922 89
* 1 8919
+ 8924 1839
= 266 8925
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
imp 8923 8930
imp 8931 89
+ 281 1
= 8933 2201
imp 8934 89
all 8935
imp 8936 89
= 926 2718
imp 8938 89
all 8939
imp 8940 89
* 925 266
s 8942
= 7 8943
imp 8944 89
all 8945
imp 8946 89
* 1 8943
+ 8948 5
= 614 8949
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
imp 8947 8954
imp 8955 89
* 925 142
s 8957
= 7 8958
imp 8959 89
all 8960
imp 8961 89
* 1 8958
+ 8963 5
= 464 8964
imp 8965 89
all 8966
imp 8967 89
imp 8968 89
imp 8962 8969
imp 8970 89
imp 8956 8971
imp 8941 8972
imp 794 8721
imp 8802 8974
all 8975
spec 8976 6 2333
spec 8973 4171 8977
= 926 6
imp 8979 89
all 8980
imp 8981 89
imp 2949 8982
spec 190 6 2333
spec 8983 614 8984
mp 1354 8985 2333
mp 8937 8978 8986
= 760 818
imp 8988 89
all 8989
imp 8990 89
* 398 266
s 8992
= 7 8993
imp 8994 89
all 8995
imp 8996 89
* 1 8993
+ 8998 5
= 614 8999
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
imp 8997 9004
imp 9005 89
= 1939 8943
imp 9007 89
all 9008
imp 9009 89
+ 8948 1937
= 614 9011
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
imp 9010 9016
imp 9017 89
imp 9006 9018
imp 8991 9019
* 281 614
s 9021
= 2100 9022
imp 9023 89
all 9024
imp 9025 89
* 1 9022
+ 9027 2098
= 785 9028
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
imp 9026 9033
imp 9034 89
imp 794 9035
imp 2197 9036
all 9037
spec 9038 5 2333
spec 9020 1 9039
mp 1354 9040 2333
all 8976
= 184 3107
imp 9043 89
all 9044
imp 9045 89
imp 9046 828
all 9047
all 9048
= 760 2718
imp 9050 89
all 9051
imp 9052 89
imp 719 9006
imp 9053 9054
imp 9049 9055
= 184 3764
imp 9057 89
all 9058
imp 9059 89
* 183 818
s 9061
= 7 9062
imp 9063 89
all 9064
imp 9065 89
* 1 9062
+ 9067 5
= 1290 9068
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
imp 9066 9073
imp 9074 89
imp 9075 794
imp 9060 9076
all 9077
all 9078
imp 8721 794
imp 8802 9080
imp 9079 9081
all 9082
* 183 1290
s 9084
= 7 9085
imp 9086 89
all 9087
imp 9088 89
* 1 9085
+ 9090 5
= 2097 9091
imp 9092 89
all 9093
imp 9094 89
imp 9095 89
imp 9089 9096
imp 9097 89
imp 9098 827
imp 607 9099
all 9100
all 9101
imp 623 827
imp 835 9103
imp 9102 9104
all 9105
all 9106
* 183 2097
s 9108
= 7 9109
imp 9110 89
all 9111
imp 9112 89
* 1 9109
+ 9114 5
= 2701 9115
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
imp 9113 9120
imp 9121 89
= 1290 616
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
imp 613 9127
imp 9128 89
imp 9122 9129
imp 607 9130
all 9131
all 9132
= 785 738
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
imp 736 9138
imp 9139 89
imp 9140 9075
imp 835 9141
imp 9133 9142
all 9143
all 9144
all 9145
* 183 2701
s 9147
= 7 9148
imp 9149 89
all 9150
imp 9151 89
* 1 9148
+ 9153 5
= 2770 9154
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
imp 9152 9159
imp 9160 89
imp 9161 623
imp 607 9162
all 9163
all 9164
imp 842 9098
imp 835 9166
imp 9165 9167
all 9168
all 9169
all 9170
all 9171
= 3568 820
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
imp 817 9177
imp 9178 89
imp 9179 623
imp 607 9180
all 9181
all 9182
= 2701 616
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
imp 613 9188
imp 9189 89
imp 842 9190
imp 835 9191
imp 9183 9192
all 9193
all 9194
all 9195
all 9196
all 9197
spec 851 464 2333
spec 9198 142 9199
spec 9172 127 9200
spec 9146 17 9201
spec 9107 1236 9202
spec 9083 5 9203
spec 9056 1 9204
mp 9042 9205 2333
mp 7673 9206 2333
mp 265 9207 2333
mp 8721 9041 9208
mp 8932 8987 9209
intro 9210
= 25 785
imp 9212 89
all 9213
imp 9214 89
imp 4480 89
imp 9216 2949
imp 136 9217
spec 225 5 2333
spec 9218 614 9219
= 760 6
imp 9221 89
all 9222
imp 9223 89
imp 9224 136
spec 367 5 2333
spec 9225 614 9226
mp 7673 9227 2333
mp 9215 9220 9228
mp 8917 9229 2333
mp 1354 9211 9230
mp 1853 2333 9231
intro 9232
* 17 1290
s 9234
+ 9235 1
* 279 142
s 9237
= 9236 9238
imp 9239 89
all 9240
imp 9241 89
* 1 9238
+ 9243 9234
= 464 9244
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
imp 9242 9249
imp 9250 89
subst 2834 5 614 2333 2843
s 2718
* 9253 142
s 9254
= 1939 9255
imp 9256 89
all 9257
imp 9258 89
* 1 9255
+ 9260 1937
= 464 9261
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
imp 9259 9266
imp 9267 89
* 2201 127
s 9269
= 7 9270
imp 9271 89
all 9272
imp 9273 89
* 1 9270
+ 9275 5
= 142 9276
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
imp 9274 9281
imp 9282 89
= 4762 9270
imp 9284 89
all 9285
imp 9286 89
+ 9275 614
= 142 9288
imp 9289 89
all 9290
imp 9291 89
imp 9292 89
imp 9287 9293
imp 9294 89
* 2718 142
s 9296
= 4806 9297
imp 9298 89
all 9299
imp 9300 89
* 1 9297
+ 9302 785
= 464 9303
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
imp 9301 9308
imp 9309 89
= 7 9297
imp 9311 89
all 9312
imp 9313 89
+ 9302 5
= 464 9315
imp 9316 89
all 9317
imp 9318 89
imp 9319 89
imp 9314 9320
imp 9321 89
imp 9322 4156
imp 9310 9323
* 2787 464
s 9325
= 184 9326
imp 9327 89
all 9328
imp 9329 89
* 1 9326
+ 9331 17
= 266 9332
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
imp 9330 9337
imp 9338 89
= 7 9326
imp 9340 89
all 9341
imp 9342 89
+ 9331 5
= 266 9344
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
imp 9343 9349
imp 9350 89
imp 9351 119
imp 9339 9352
all 9353
= 184 8993
imp 9355 89
all 9356
imp 9357 89
+ 8998 17
= 614 9359
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
imp 9358 9364
imp 9365 89
imp 9006 119
imp 9366 9367
all 9368
all 9369
= 785 558
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
imp 556 9375
imp 9376 89
= 785 712
imp 9378 89
all 9379
imp 9380 89
imp 9381 89
imp 711 9382
imp 9383 89
imp 9384 119
imp 9377 9385
all 9386
all 9387
all 9388
spec 725 127 2333
spec 9389 17 9390
spec 9370 614 9391
spec 9354 266 9392
spec 9324 1 9393
* 2201 464
s 9395
= 4762 9396
imp 9397 89
all 9398
imp 9399 89
* 1 9396
+ 9401 614
= 266 9402
imp 9403 89
all 9404
imp 9405 89
imp 9406 89
imp 9400 9407
imp 9408 89
= 4806 2201
imp 9410 89
all 9411
imp 9412 89
= 4920 2718
imp 9414 89
all 9415
imp 9416 89
* 2718 266
s 9418
= 7 9419
imp 9420 89
all 9421
imp 9422 89
* 1 9419
+ 9424 5
= 614 9425
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
imp 9423 9430
imp 9431 89
imp 9432 9322
imp 9417 9433
spec 8976 614 2333
spec 9434 266 9435
spec 107 1236 2333
mp 9413 9436 9437
mp 9409 9438 2333
mp 9295 9394 9439
= 184 521
imp 9441 89
all 9442
imp 9443 89
* 1 521
+ 9445 17
= 464 9446
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
imp 9444 9451
imp 9452 89
subst 9453 5 614 2333 2333
mp 9283 9440 9454
subst 9268 266 1 9455 2333
subst 9251 614 5 9252 9456
mp 1853 2333 9457
intro 9458
mp 8917 9233 9459
intro 9460
dne 9461
intro 9462
intro 9463
gen 9464
gen 9465
mp 7676 2333 9466
mp 8696 9467 2333
intro 9468
mp 8699 8915 9469
intro 9470
mp 8702 8872 9471
intro 9472
mp 8870 8871 9473
intro 9474
intro 9475
mp 8725 2333 2333
intro 9477
intro 9478
mp 8727 2333 9479
intro 9480
dne 9481
mp 8725 9476 9482
intro 9483
mp 8696 2333 2333
intro 9485
intro 9486
mp 8727 2333 9487
intro 9488
dne 9489
mp 8696 9484 9490
intro 9491
mp 8728 9492 2333
mp 8836 2333 9493
intro 9494
gen 9495
mp 8730 2333 9496
intro 9497
dne 9498
mp 8798 2333 9499
intro 9500
gen 9501
mp 8733 8772 9502
intro 9503
dne 9504
intro 9505
mp 774 2333 2333
intro 9507
intro 9508
mp 1531 2333 9509
intro 9510
dne 9511
mp 774 9506 9512
intro 9513
mp 1530 2333 2333
intro 9515
intro 9516
mp 1531 2333 9517
intro 9518
dne 9519
mp 1530 9514 9520
intro 9521
mp 1532 2333 2333
intro 9523
intro 9524
mp 1534 2333 9525
intro 9526
dne 9527
mp 1532 9522 9528
intro 9529
mp 1534 2333 8407
intro 9531
dne 9532
mp 1005 9530 9533
intro 9534
mp 1535 9535 2333
mp 8708 2333 9536
intro 9537
gen 9538
mp 1537 2333 9539
intro 9540
dne 9541
mp 8682 2333 9542
intro 9543
gen 9544
mp 1540 2333 9545
intro 9546
dne 9547
intro 9548
gen 9549
gen 9550
gen 9551
mp 1704 8656 9552
intro 9553
= 51 998
imp 9555 89
all 9556
imp 9557 89
imp 9558 89
imp 997 9559
imp 9560 89
= 51 258
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
imp 256 9566
imp 9567 89
s 6711
+ 9569 1
= 9570 283
imp 9571 89
all 9572
imp 9573 89
+ 288 6711
= 51 9575
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
imp 9574 9580
imp 9581 89
imp 9568 9582
imp 250 9583
all 9584
all 9585
imp 9561 89
imp 9586 9587
imp 9588 89
imp 9589 89
imp 9561 9590
imp 9591 89
imp 9592 89
all 9593
imp 9594 89
spec 1667 51 2333
* 51 51
s 9597
= 993 9598
imp 9599 89
all 9600
imp 9601 89
* 1 9598
+ 9603 51
= 51 9604
imp 9605 89
all 9606
imp 9607 89
imp 9608 89
imp 9602 9609
imp 9610 89
* 183 51
s 9612
= 7 9613
imp 9614 89
all 9615
imp 9616 89
* 1 9613
+ 9618 5
= 51 9619
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
imp 9617 9624
imp 9625 89
s 3237
+ 9627 1
* 281 51
s 9629
= 9628 9630
imp 9631 89
all 9632
imp 9633 89
* 1 9630
+ 9635 3237
= 51 9636
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
imp 9634 9641
imp 9642 89
imp 9626 9643
imp 250 9644
all 9645
all 9646
imp 9611 89
imp 9647 9648
imp 9649 89
imp 9650 89
imp 9611 9651
imp 9652 89
spec 9593 51 2333
+ 992 0
= 9655 9598
spec 9600 0 2333
= 9655 1
+ 51 51
= 1 9598
= 9598 1
= 1 9659
= 9659 1
+ 51 0
s 9664
= 9665 208
add0 51
law 9667
refl 9665
law 9669
subst 9666 9664 51 9668 9670
addS 51 0
law 9672
subst 9663 9665 992 9671 9673
refl 9659
law 9675
subst 9662 9659 992 9674 9676
= 9598 208
spec 56 51 2333
refl 9598
law 9680
subst 9678 9597 51 9679 9681
subst 9661 992 9659 9677 9682
subst 9660 9598 9659 9683 9681
+ 9659 0
add0 9659
law 9686
= 9655 3245
refl 9655
law 9689
subst 9688 992 9659 9677 9690
subst 9658 9685 9659 9687 9691
subst 9658 9659 9598 9684 9692
mp 9656 9657 9693
intro 9694
mp 9602 2333 9695
* 0 9598
+ 9697 51
= 51 9698
spec 9606 0 2333
= 1 9698
= 9698 1
+ 0 51
spec 3 51 2333
+ 1 51
= 9698 9705
= 9697 1
* 0 9659
spec 49 9659 2333
= 9697 48
refl 9697
law 9711
subst 9710 9598 9659 9683 9712
subst 9707 9708 0 9709 9713
refl 9698
law 9715
subst 9706 9697 0 9714 9716
subst 9702 9703 51 9704 9717
subst 9701 9698 51 9718 9716
mp 9699 9700 9719
intro 9720
mp 9608 9696 9721
intro 9722
mp 9611 2333 9723
= 184 17
imp 9725 89
all 9726
imp 9727 89
spec 196 5 2333
= 760 0
imp 9730 89
all 9731
imp 9732 89
imp 112 2949
imp 9733 9734
spec 8175 0 8176
spec 9735 5 9736
mp 250 9737 2333
mp 2468 9738 2475
mp 9728 9729 9739
intro 9740
dne 9741
intro 9742
intro 9743
gen 9744
gen 9745
mp 9647 2333 9746
mp 9611 9747 9723
intro 9748
mp 9650 9724 9749
intro 9750
mp 9653 9654 9751
intro 9752
mp 9595 9596 9753
intro 9754
gen 9755
mp 1670 9554 9756
intro 9757
spec 437 1 2333
mp 344 9759 2333
= 2275 142
imp 9761 89
imp 2274 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
= 1625 464
imp 9771 89
imp 519 9772
imp 9773 89
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
all 9778
imp 9779 89
subst 2834 5 208 2333 2843
= 7 183
imp 9782 89
all 9783
imp 9784 89
* 183 1
+ 9786 5
= 9787 142
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
imp 9785 9792
imp 9793 89
imp 9794 89
all 9795
spec 415 1 2333
spec 414 17 9797
= 7 656
imp 9799 89
all 9800
imp 9801 89
+ 2529 1
= 9803 464
imp 9804 89
imp 9802 9805
imp 9806 89
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
all 9811
imp 9812 89
= 7 658
imp 9814 89
all 9815
imp 9816 89
+ 663 1
= 9818 266
imp 9819 89
imp 9817 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
spec 9826 1 2333
imp 681 9789
imp 9830 89
spec 9808 5 2333
mp 681 2333 2333
mp 9788 9833 2333
intro 9834
mp 9831 9832 9835
intro 9836
mp 9810 9829 9837
intro 9838
mp 9828 2333 9839
intro 9840
gen 9841
mp 9790 2333 9842
intro 9843
dne 9844
intro 9845
mp 9791 2333 2333
intro 9847
intro 9848
mp 9793 2333 9849
intro 9850
dne 9851
mp 9791 9846 9852
intro 9853
mp 9785 2333 2333
intro 9855
intro 9856
mp 9793 2333 9857
intro 9858
dne 9859
mp 9785 9854 9860
intro 9861
mp 9794 9862 2333
mp 9813 2333 9863
intro 9864
gen 9865
mp 9796 9798 9866
intro 9867
dne 9868
subst 9780 208 5 9781 9869
mp 9770 2333 9870
intro 9871
gen 9872
mp 211 9760 9873
intro 9874
dne 9875
intro 9876
gen 9877
gen 9878
mp 1638 9758 9879
intro 9880
imp 2350 123
all 9882
imp 9883 89
imp 1091 9884
imp 9885 89
imp 9886 4480
imp 2355 9887
imp 2405 123
all 9889
imp 9890 89
imp 2350 9891
imp 9892 89
imp 9893 119
imp 2410 9894
all 9895
spec 1607 17 2333
spec 9896 5 9897
spec 9888 1 9898
mp 1603 9899 2621
mp 1616 2333 2333
intro 9901
intro 9902
mp 1618 2333 9903
intro 9904
dne 9905
mp 589 9906 2620
mp 1096 9900 9907
mp 119 2333 9908
intro 9909
mp 1615 2333 2333
intro 9911
intro 9912
mp 1618 2333 9913
intro 9914
dne 9915
mp 1609 9916 2333
subst 1274 1 0 9917 2566
subst 4480 0 1 9918 2841
mp 119 2333 9919
intro 9920
mp 2593 9910 9921
intro 9922
dne 9923
intro 9924
intro 9925
gen 9926
gen 9927
gen 9928
mp 1624 9881 9929
intro 9930
imp 379 4480
imp 136 9932
spec 229 5 2333
spec 9933 1 9934
mp 1600 2333 2333
intro 9936
intro 9937
mp 1602 2333 9938
intro 9939
dne 9940
spec 1599 1 9941
mp 1073 2333 2333
intro 9943
intro 9944
mp 1095 2333 9945
intro 9946
dne 9947
mp 1073 9942 9948
mp 123 9935 9949
mp 1093 2333 2333
intro 9951
intro 9952
mp 1095 2333 9953
intro 9954
dne 9955
spec 1092 5 9956
mp 1598 9957 2922
mp 219 9950 9958
intro 9959
intro 9960
gen 9961
gen 9962
gen 9963
mp 1608 9931 9964
intro 9965
spec 990 1 2333
imp 1619 89
all 9968
imp 9969 89
imp 9886 89
all 9971
imp 9972 89
imp 1073 9973
spec 1128 5 2333
spec 9974 1 9975
imp 2310 344
imp 589 9977
spec 1496 5 2333
spec 9978 1 9979
mp 340 9980 2333
mp 987 9981 2333
mp 344 2333 9982
= 1956 1359
imp 9984 89
all 9985
imp 9986 89
+ 1364 464
= 17 9988
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
imp 9987 9993
imp 9994 89
imp 9995 89
imp 1500 9996
imp 9997 89
imp 9998 89
imp 246 9999
imp 10000 89
imp 10001 89
all 10002
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
imp 270 1187
all 10008
= 2652 1958
imp 10010 89
all 10011
imp 10012 89
+ 1963 266
= 17 10014
imp 10015 89
all 10016
imp 10017 89
imp 10018 89
imp 10013 10019
imp 10020 89
imp 10021 89
imp 2417 10022
imp 10023 89
imp 10024 89
imp 246 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
all 10031
imp 10032 89
imp 2690 1066
imp 10033 10034
imp 10009 10035
imp 964 2694
all 10037
imp 2651 4498
imp 10039 89
imp 10040 89
imp 246 10041
imp 10042 89
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
all 10047
imp 10048 89
imp 2759 1084
imp 10049 10050
imp 10038 10051
all 10052
imp 856 1187
all 10054
imp 1541 2235
imp 2745 10056
imp 10055 10057
all 10058
all 10059
spec 1547 127 2333
spec 10060 5 10061
spec 10053 17 10062
spec 10036 1 10063
mp 1108 10064 2333
mp 10007 10065 2333
mp 1055 10066 2333
intro 10067
intro 10068
gen 10069
gen 10070
mp 1123 9983 10071
intro 10072
mp 1126 9976 10073
imp 2339 206
imp 459 9886
imp 10076 89
imp 10075 10077
imp 10078 89
imp 10079 89
all 10080
imp 10081 89
spec 10080 1 2333
mp 1609 2333 2333
intro 10084
dne 10085
intro 10086
mp 1615 2333 10087
intro 2333
mp 1616 10088 10089
intro 10090
mp 1619 10083 10091
intro 10092
mp 10082 2333 10093
intro 10094
gen 10095
mp 1098 10074 10096
intro 10097
dne 10098
intro 10099
mp 340 10100 2482
mp 9970 2333 10101
intro 10102
gen 10103
mp 989 9967 10104
intro 10105
dne 10106
mp 1562 2333 10107
intro 10108
= 0 0
imp 206 10110
= 231 0
imp 10112 89
all 10113
imp 10114 89
+ 51 2172
= 2181 10116
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
all 10121
imp 10122 89
imp 1723 10123
imp 882 10124
all 10125
all 10126
imp 10127 89
imp 10115 10128
imp 10129 89
imp 1126 112
all 10131
imp 10132 89
imp 10130 10133
imp 10134 89
imp 344 10135
imp 10136 89
imp 10111 10137
imp 10138 89
spec 1560 0 2333
intro 2478
mp 10111 2333 10141
spec 196 0 2333
= 8 0
imp 10144 89
all 10145
imp 10146 89
imp 123 344
imp 340 10148
all 10149
spec 140 51 2333
spec 10150 1 10151
spec 10149 0 10152
mp 344 10153 2333
spec 125 1 2333
spec 124 0 10155
mp 206 10156 2333
mp 10147 10154 10157
mp 10115 10143 10158
intro 10159
dne 10160
intro 10161
mp 10136 10142 10162
intro 10163
mp 10139 10140 10164
intro 10165
mp 1562 2333 10166
intro 10167
mp 207 10109 10168
intro 10169
dne 10170
intro 10171
gen 10172
mp 1564 9966 10173
intro 10174
imp 8432 89
= 993 17
imp 10177 89
all 10178
imp 10179 89
= 184 992
imp 10181 89
all 10182
imp 10183 89
imp 10184 973
all 10185
all 10186
s 992
* 10188 5
s 10189
= 993 10190
imp 10191 89
all 10192
imp 10193 89
* 1 10190
+ 10195 51
= 17 10196
imp 10197 89
all 10198
imp 10199 89
imp 10200 89
imp 10194 10201
imp 10202 89
imp 10203 89
imp 10187 10204
imp 10205 89
imp 10206 89
imp 246 10207
imp 10208 89
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
all 10213
imp 10214 89
= 993 127
imp 10216 89
all 10217
imp 10218 89
imp 10184 865
all 10220
all 10221
imp 10222 10204
imp 10223 89
imp 10224 89
imp 246 10225
imp 10226 89
imp 10227 89
all 10228
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
imp 10233 9977
imp 10219 10234
= 993 142
imp 10236 89
all 10237
imp 10238 89
imp 10184 1172
all 10240
all 10241
= 657 10190
imp 10243 89
all 10244
imp 10245 89
+ 10195 142
= 17 10247
imp 10248 89
all 10249
imp 10250 89
imp 10251 89
imp 10246 10252
imp 10253 89
imp 10254 89
imp 10242 10255
imp 10256 89
imp 10257 89
imp 246 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
imp 2370 123
imp 10266 10267
imp 10239 10268
all 10269
imp 10184 1303
all 10271
all 10272
imp 10273 10255
imp 10274 89
imp 10275 89
imp 246 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
imp 10284 1399
imp 10219 10285
all 10286
all 10287
imp 1354 2648
all 10289
all 10290
imp 10291 1373
imp 10292 89
imp 10293 89
imp 246 10294
imp 10295 89
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 1009 2648
all 10303
all 10304
imp 10305 1044
imp 10306 89
imp 10307 89
imp 246 10308
imp 10309 89
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
all 10314
imp 10315 89
imp 10316 123
imp 10302 10317
imp 147 10318
all 10319
all 10320
all 10321
spec 1405 5 2333
spec 10322 992 10323
spec 10288 5 10324
spec 10270 51 10325
spec 10235 1 10326
mp 10180 10327 2333
imp 274 1429
all 10329
imp 1452 973
all 10331
all 10332
= 231 1466
imp 10334 89
all 10335
imp 10336 89
+ 1471 0
= 17 10338
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
imp 10337 10343
imp 10344 89
imp 10345 89
imp 10333 10346
imp 10347 89
imp 10348 89
imp 246 10349
imp 10350 89
imp 10351 89
all 10352
imp 10353 89
imp 10354 89
all 10355
imp 10356 89
imp 1452 865
all 10358
all 10359
imp 10360 1480
imp 10361 89
imp 10362 89
imp 246 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
imp 10368 89
all 10369
imp 10370 89
imp 593 1429
all 10372
= 926 10190
imp 10374 89
all 10375
imp 10376 89
+ 10195 398
= 17 10378
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
imp 10377 10383
imp 10384 89
imp 10385 89
imp 10222 10386
imp 10387 89
imp 10388 89
imp 246 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 10373 10397
imp 10371 10398
imp 778 1172
all 10400
all 10401
imp 10402 869
imp 10403 89
imp 10404 89
imp 246 10405
imp 10406 89
imp 10407 89
all 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 888 1172
all 10414
all 10415
imp 10416 939
imp 10417 89
imp 10418 89
imp 246 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
imp 1108 10427
imp 10413 10428
all 10429
spec 954 5 2333
spec 10430 51 10431
spec 10399 0 10432
imp 102 275
imp 274 10434
all 10435
imp 10436 89
imp 1132 319
imp 10438 89
imp 10439 89
imp 246 10440
imp 10441 89
imp 10442 89
all 10443
imp 10444 89
imp 10445 89
all 10446
imp 10447 89
imp 250 865
all 10449
all 10450
imp 10451 1145
imp 10452 89
imp 10453 89
imp 246 10454
imp 10455 89
imp 10456 89
all 10457
imp 10458 89
imp 10459 89
all 10460
imp 10461 89
imp 593 10434
all 10463
imp 10464 89
imp 10465 10371
imp 10462 10466
imp 1108 89
imp 10416 908
imp 10469 89
imp 10470 89
imp 246 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
imp 10468 10479
imp 10413 10480
all 10481
spec 923 5 2333
spec 10482 0 10483
spec 10467 0 10484
spec 330 5 2333
mp 10448 10485 10486
= 51 5
= 993 5
imp 10489 89
all 10490
imp 10491 89
= 51 1
imp 10493 89
imp 10492 10494
spec 204 51 2333
spec 10495 5 10496
mp 10180 10497 2333
subst 2834 5 51 2333 2843
mp 10488 10498 10499
intro 10500
= 70 0
imp 10502 89
all 10503
imp 10504 89
imp 6494 89
all 10506
imp 10507 89
spec 10435 5 2333
spec 92 5 2333
mp 10508 10509 10510
spec 102 5 2333
mp 10505 10511 10512
mp 8432 10501 10513
intro 10514
mp 10437 10487 10515
mp 10357 10433 10516
imp 10330 1433
imp 1433 10330
imp 10519 89
imp 10518 10520
spec 1438 5 2333
mp 10519 2333 2333
intro 10523
intro 10524
mp 10521 10522 10525
intro 10526
dne 10527
mp 1433 10528 10089
mp 10330 10517 10529
mp 10215 10328 10530
mp 987 10531 2333
intro 10532
imp 10488 89
imp 10494 10492
imp 344 10535
spec 225 51 2333
spec 10536 5 10537
mp 340 10538 2333
subst 275 51 5 2333 2508
mp 8432 2333 10540
intro 10541
mp 10534 10539 10542
mp 10180 10533 10543
mp 344 2333 10544
intro 10545
imp 10493 344
spec 125 51 2333
spec 10547 1 10548
spec 1492 1 2333
subst 2887 5 51 2333 2333
mp 1491 10550 10551
subst 1274 1 51 10552 2566
mp 10493 10549 10553
mp 344 2333 10554
intro 10555
mp 10176 10546 10556
intro 10557
dne 10558
intro 10559
intro 10560
gen 10561
gen 10562
mp 1497 10175 10563
intro 10564
= 993 1466
imp 10566 89
all 10567
imp 10568 89
+ 1471 51
= 17 10570
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
imp 10569 10575
imp 10576 89
imp 10577 89
imp 1464 10578
imp 10579 89
imp 10580 89
imp 246 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
= 657 1466
imp 10590 89
all 10591
imp 10592 89
+ 1471 142
= 17 10594
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
imp 10593 10599
imp 10600 89
imp 10601 89
imp 1464 10602
imp 10603 89
imp 10604 89
imp 246 10605
imp 10606 89
imp 10607 89
all 10608
imp 10609 89
imp 10610 89
all 10611
imp 10612 89
imp 1491 119
imp 10613 10614
all 10615
imp 1009 1461
all 10617
all 10618
imp 10619 1218
imp 10620 89
imp 10621 89
imp 246 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
imp 10627 89
all 10628
imp 10629 89
imp 10619 1044
imp 10631 89
imp 10632 89
imp 246 10633
imp 10634 89
imp 10635 89
all 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
imp 10641 119
imp 10630 10642
all 10643
all 10644
spec 1234 51 2333
spec 10645 51 10646
spec 10616 1 10647
spec 10615 51 10648
mp 1491 10649 2333
imp 1428 10434
all 10651
imp 250 1461
all 10653
all 10654
imp 10655 319
imp 10656 89
imp 10657 89
imp 246 10658
imp 10659 89
imp 10660 89
all 10661
imp 10662 89
imp 10663 89
all 10664
imp 10665 89
imp 10655 1145
imp 10667 89
imp 10668 89
imp 246 10669
imp 10670 89
imp 10671 89
all 10672
imp 10673 89
imp 10674 89
all 10675
imp 10676 89
= 926 1466
imp 10678 89
all 10679
imp 10680 89
+ 1471 398
= 17 10682
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
imp 10681 10687
imp 10688 89
imp 10689 89
imp 1464 10690
imp 10691 89
imp 10692 89
imp 246 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
imp 10652 10701
imp 10677 10702
imp 778 1461
all 10704
all 10705
imp 10706 869
imp 10707 89
imp 10708 89
imp 246 10709
imp 10710 89
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
all 10715
imp 10716 89
imp 888 1461
all 10718
all 10719
imp 10720 939
imp 10721 89
imp 10722 89
imp 246 10723
imp 10724 89
imp 10725 89
all 10726
imp 10727 89
imp 10728 89
all 10729
imp 10730 89
imp 1454 10731
imp 10717 10732
all 10733
spec 954 51 2333
spec 10734 0 10735
spec 10703 0 10736
spec 330 51 2333
mp 10666 10737 10738
imp 10652 1433
imp 1433 10652
imp 10741 89
imp 10740 10742
spec 1447 0 2333
mp 10741 2333 2333
intro 10745
intro 10746
mp 10743 10744 10747
intro 10748
dne 10749
mp 1433 10750 10089
mp 10652 10739 10751
mp 10589 10650 10752
intro 10753
gen 10754
mp 1493 10565 10755
intro 10756
intro 10089
mp 1443 2333 10758
spec 1429 1 2333
mp 1428 10760 2333
intro 10761
intro 10762
gen 10763
intro 10764
mp 1444 10759 10765
intro 10766
gen 10767
mp 1448 10757 10768
intro 10769
mp 1434 2333 10758
mp 1435 10771 10765
intro 10772
gen 10773
mp 1439 10770 10774
intro 10775
spec 1423 1 2333
spec 1422 51 10777
mp 1428 10778 2333
spec 97 1 2333
mp 97 10779 10780
intro 10781
gen 10782
mp 1430 10776 10783
intro 10784
imp 207 136
imp 2374 10786
spec 1413 5 2333
spec 10787 1 10788
mp 1410 10789 2333
mp 207 10790 2333
mp 123 9935 10791
spec 1413 1 2333
spec 1412 5 10793
mp 383 10794 2333
mp 2456 10795 2333
mp 219 10792 10796
mp 119 2333 10797
intro 10798
subst 2834 5 0 2333 2843
subst 119 0 5 10800 2333
intro 10801
= 48 17
imp 10803 89
all 10804
imp 10805 89
spec 1419 5 2333
subst 274 1 0 2333 2333
mp 10806 10807 10808
mp 1549 10802 10809
subst 1274 1 5 10810 2566
mp 119 2333 10811
intro 10812
mp 207 10799 10813
intro 10814
dne 10815
mp 119 2333 10816
intro 10817
subst 4480 0 1 3236 2333
intro 10819
spec 1419 1 2333
subst 383 5 0 2333 2333
mp 1418 10821 10822
mp 206 10820 10823
mp 119 2333 10824
intro 10825
mp 2456 10818 10826
intro 10827
dne 10828
intro 10829
intro 10830
gen 10831
gen 10832
mp 1424 10785 10833
intro 10834
spec 49 1 2333
* 0 5
= 1 10837
refl 48
law 10839
subst 10838 48 5 2333 10840
subst 4480 48 0 10836 10841
mp 1549 2333 10842
intro 10843
gen 10844
mp 1417 2333 10845
intro 10846
dne 10847
intro 10848
gen 10849
mp 1420 10835 10850
intro 10851
all 2277
imp 10853 89
= 128 163
imp 10855 89
all 10856
imp 10857 89
= 143 161
imp 10859 89
all 10860
imp 10861 89
= 162 5
imp 10863 89
all 10864
imp 10865 89
imp 10866 730
imp 10862 10867
= 2935 17
imp 10869 89
all 10870
imp 10871 89
imp 123 2939
imp 10872 10873
all 10874
spec 140 17 2333
spec 10875 70 10876
spec 10868 5 10877
= 143 2170
imp 10879 89
all 10880
imp 10881 89
imp 344 10882
spec 374 17 2333
spec 10883 1 10884
mp 344 10885 2989
mp 10858 10878 10886
= 163 1
imp 10888 10866
spec 125 70 2333
spec 10889 5 10890
mp 1407 10891 2333
mp 10854 10887 10892
intro 10893
mul0 17
law 10895
= 163 353
refl 70
law 10898
subst 10897 1 0 2333 10899
subst 10888 7545 0 10896 10900
= 1 163
subst 10902 70 5 2333 10899
subst 4480 70 0 10901 10903
mp 1549 2333 10904
intro 10905
mp 207 10894 10906
mp 132 2333 10907
intro 10908
gen 10909
mp 1409 2333 10910
intro 10911
dne 10912
intro 10913
intro 10914
gen 10915
gen 10916
mp 1414 10852 10917
intro 10918
= 25 150
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
imp 132 10924
+ 818 464
= 184 10926
imp 10927 89
all 10928
imp 10929 89
imp 10930 2648
all 10931
all 10932
+ 614 127
s 10934
* 10935 5
s 10936
= 657 10937
imp 10938 89
all 10939
imp 10940 89
* 1 10937
+ 10942 142
= 17 10943
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 10941 10948
imp 10949 89
imp 10950 89
imp 10933 10951
imp 10952 89
imp 10953 89
imp 246 10954
imp 10955 89
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
imp 5832 2714
all 10963
all 10964
= 760 5842
imp 10966 89
all 10967
imp 10968 89
+ 5847 127
= 17 10970
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
imp 10969 10975
imp 10976 89
imp 10977 89
imp 10965 10978
imp 10979 89
imp 10980 89
imp 246 10981
imp 10982 89
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
all 10987
imp 10988 89
= 8 148
imp 10990 89
all 10991
imp 10992 89
imp 10993 89
imp 730 10994
imp 10995 89
imp 10989 10996
imp 5874 2783
all 10998
all 10999
= 760 5881
imp 11001 89
all 11002
imp 11003 89
+ 5886 127
= 17 11005
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
imp 11004 11010
imp 11011 89
imp 11012 89
imp 11000 11013
imp 11014 89
imp 11015 89
imp 246 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
+ 464 17
= 8 11025
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
imp 2939 11030
imp 11031 89
imp 11024 11032
all 11033
imp 1936 2648
all 11035
all 11036
imp 11037 1972
imp 11038 89
imp 11039 89
imp 246 11040
imp 11041 89
imp 11042 89
all 11043
imp 11044 89
imp 11045 89
all 11046
imp 11047 89
imp 2197 2714
all 11049
all 11050
imp 11051 2217
imp 11052 89
imp 11053 89
imp 246 11054
imp 11055 89
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
+ 2701 266
= 184 11063
imp 11064 89
all 11065
imp 11066 89
= 59 3568
imp 11068 89
all 11069
imp 11070 89
imp 11071 276
all 11072
imp 11073 296
imp 11073 89
imp 11075 310
imp 11076 89
imp 11074 11077
imp 11078 89
imp 265 11079
imp 11067 11080
all 11081
all 11082
+ 1290 142
s 11084
* 11085 5
s 11086
= 760 11087
imp 11088 89
all 11089
imp 11090 89
* 1 11087
+ 11092 127
= 17 11093
imp 11094 89
all 11095
imp 11096 89
imp 11097 89
imp 11091 11098
imp 11099 89
imp 11100 89
imp 11083 11101
imp 11102 89
imp 11103 89
imp 246 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
imp 11112 1343
all 11113
all 11114
imp 11062 11115
imp 778 2783
all 11117
all 11118
imp 11119 869
imp 11120 89
imp 11121 89
imp 246 11122
imp 11123 89
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
all 11128
imp 11129 89
= 59 3695
imp 11131 89
all 11132
imp 11133 89
imp 11134 276
all 11135
imp 11136 296
imp 11136 89
imp 11138 310
imp 11139 89
imp 11137 11140
imp 11141 89
imp 265 11142
imp 1289 11143
all 11144
all 11145
imp 11146 1324
imp 11147 89
imp 11148 89
imp 246 11149
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
imp 11157 1343
all 11158
all 11159
imp 11130 11160
all 11161
spec 1349 464 2333
spec 11162 142 11163
spec 11116 17 11164
mp 11048 11165 2333
spec 11034 1 11166
spec 10997 5 11167
imp 607 2714
all 11169
all 11170
imp 11171 5411
imp 11172 89
imp 11173 89
imp 246 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 11179 89
all 11180
imp 11181 89
= 1 571
refl 143
law 11184
subst 11183 143 127 2333 11185
subst 11182 127 143 11186 2333
mp 10962 11168 11187
mp 132 2333 2333
intro 11189
intro 11190
mp 10925 11188 11191
intro 11192
dne 11193
mp 132 2333 11194
intro 11195
gen 11196
mp 146 2333 11197
intro 11198
dne 11199
intro 11200
intro 11201
intro 11202
gen 11203
gen 11204
gen 11205
gen 11206
gen 11207
mp 1406 10919 11208
intro 11209
imp 6362 1303
all 11211
all 11212
= 760 6369
imp 11214 89
all 11215
imp 11216 89
+ 6374 127
= 17 11218
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
imp 11217 11223
imp 11224 89
imp 11225 89
imp 11213 11226
imp 11227 89
imp 11228 89
imp 246 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
+ 127 183
= 8 11238
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
imp 136 11243
imp 11244 89
imp 11237 11245
all 11246
imp 1345 11247
all 11248
imp 6417 1172
all 11250
all 11251
= 760 6427
imp 11253 89
all 11254
imp 11255 89
+ 6432 127
= 17 11257
imp 11258 89
all 11259
imp 11260 89
imp 11261 89
imp 11256 11262
imp 11263 89
imp 11264 89
imp 11252 11265
imp 11266 89
imp 11267 89
imp 246 11268
imp 11269 89
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
all 11274
imp 11275 89
= 8 5519
imp 11277 89
all 11278
imp 11279 89
imp 11280 89
imp 123 11281
imp 11282 89
imp 11276 11283
all 11284
ind 1345
imp 4480 136
spec 125 5 2333
spec 11287 1 11288
imp 1357 9996
imp 11290 89
imp 11291 89
imp 246 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
all 11298
imp 11299 89
imp 1357 1580
imp 11301 89
imp 11302 89
imp 246 11303
imp 11304 89
imp 11305 89
all 11306
imp 11307 89
imp 11308 89
all 11309
imp 11310 89
imp 11311 4480
imp 11300 11312
imp 11037 7847
imp 11314 89
imp 11315 89
imp 246 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 11037 2255
imp 11325 89
imp 11326 89
imp 246 11327
imp 11328 89
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
imp 11335 119
imp 11324 11336
all 11337
imp 1009 2714
all 11339
all 11340
imp 11341 1218
imp 11342 89
imp 11343 89
imp 246 11344
imp 11345 89
imp 11346 89
all 11347
imp 11348 89
imp 11349 89
all 11350
imp 11351 89
imp 11341 1044
imp 11353 89
imp 11354 89
imp 246 11355
imp 11356 89
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
all 11361
imp 11362 89
imp 11363 119
imp 11352 11364
all 11365
all 11366
spec 1234 127 2333
spec 11367 17 11368
spec 11338 5 11369
spec 11313 1 11370
mp 1229 11371 2333
imp 607 1303
all 11373
all 11374
imp 11375 2544
imp 11376 89
imp 11377 89
imp 246 11378
imp 11379 89
imp 11380 89
all 11381
imp 11382 89
imp 11383 89
all 11384
imp 11385 89
subst 11386 5519 17 5524 2333
mp 1186 11372 11387
mp 119 11289 11388
mp 123 2333 11389
+ 5 0
= 1 11391
spec 124 11391 10155
= 1 5519
add0 5
law 11395
refl 11391
law 11397
subst 11394 11391 5 11396 11398
subst 2834 5 1 11388 2843
subst 119 5 11391 11399 11400
mp 11392 11393 11401
mp 11280 11390 11402
intro 11403
intro 11404
gen 11405
mp 11285 11286 11406
imp 6868 2648
all 11408
all 11409
= 760 6875
imp 11411 89
all 11412
imp 11413 89
+ 6880 127
= 17 11415
imp 11416 89
all 11417
imp 11418 89
imp 11419 89
imp 11414 11420
imp 11421 89
imp 11422 89
imp 11410 11423
imp 11424 89
imp 11425 89
imp 246 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
all 11435
imp 778 2714
all 11437
all 11438
imp 11439 869
imp 11440 89
imp 11441 89
imp 246 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
imp 11450 89
all 11451
imp 11452 89
spec 959 142 2333
spec 11453 150 11454
= 143 17
imp 11456 89
all 11457
imp 11458 89
+ 142 398
= 25 11460
imp 11461 89
all 11462
imp 11463 89
imp 11464 89
imp 11459 11465
imp 11466 89
+ 142 127
= 8 11468
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
imp 730 11473
imp 11474 89
= 59 1307
imp 11476 89
all 11477
imp 11478 89
imp 11479 275
imp 964 11480
all 11481
imp 11482 89
+ 464 656
= 8 11484
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
imp 2939 11489
imp 11490 89
imp 11482 209
imp 11483 119
imp 11493 89
imp 11492 11494
s 6864
= 184 11496
imp 11497 89
all 11498
imp 11499 89
imp 11500 2648
all 11501
all 11502
s 6873
* 11504 5
s 11505
= 657 11506
imp 11507 89
all 11508
imp 11509 89
* 1 11506
+ 11511 142
= 17 11512
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
imp 11510 11517
imp 11518 89
imp 11519 89
imp 11503 11520
imp 11521 89
imp 11522 89
imp 246 11523
imp 11524 89
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
all 11529
imp 11530 89
imp 6905 2714
all 11532
all 11533
= 657 6911
imp 11535 89
all 11536
imp 11537 89
+ 6916 142
= 17 11539
imp 11540 89
all 11541
imp 11542 89
imp 11543 89
imp 11538 11544
imp 11545 89
imp 11546 89
imp 11534 11547
imp 11548 89
imp 11549 89
imp 246 11550
imp 11551 89
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
all 11556
imp 11557 89
imp 6941 2714
all 11559
all 11560
= 760 6950
imp 11562 89
all 11563
imp 11564 89
+ 6955 127
= 17 11566
imp 11567 89
all 11568
imp 11569 89
imp 11570 89
imp 11565 11571
imp 11572 89
imp 11573 89
imp 11561 11574
imp 11575 89
imp 11576 89
imp 246 11577
imp 11578 89
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
= 59 6872
imp 11586 89
all 11587
imp 11588 89
imp 11589 275
imp 856 11590
all 11591
imp 11592 1272
imp 11592 89
imp 11594 1274
imp 11595 89
imp 11593 11596
imp 11597 89
imp 11585 11598
imp 11558 11599
+ 2097 818
= 184 11601
imp 11602 89
all 11603
imp 11604 89
imp 11605 2783
all 11606
all 11607
* 11496 5
s 11609
= 657 11610
imp 11611 89
all 11612
imp 11613 89
* 1 11610
+ 11615 142
= 17 11616
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
imp 11614 11621
imp 11622 89
imp 11623 89
imp 11608 11624
imp 11625 89
imp 11626 89
imp 246 11627
imp 11628 89
imp 11629 89
all 11630
imp 11631 89
imp 11632 89
all 11633
imp 11634 89
s 11601
= 184 11636
imp 11637 89
all 11638
imp 11639 89
imp 11640 2783
all 11641
all 11642
s 11496
* 11644 5
s 11645
= 760 11646
imp 11647 89
all 11648
imp 11649 89
* 1 11646
+ 11651 127
= 17 11652
imp 11653 89
all 11654
imp 11655 89
imp 11656 89
imp 11650 11657
imp 11658 89
imp 11659 89
imp 11643 11660
imp 11661 89
imp 11662 89
imp 246 11663
imp 11664 89
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
= 59 1285
imp 11672 89
all 11673
imp 11674 89
imp 11675 275
imp 1163 11676
all 11677
imp 11678 1272
imp 11678 89
imp 11680 1274
imp 11681 89
imp 11679 11682
imp 11683 89
imp 11671 11684
imp 11635 11685
all 11686
imp 1009 11080
all 11688
all 11689
imp 11690 1218
imp 11691 89
imp 11692 89
imp 246 11693
imp 11694 89
imp 11695 89
all 11696
imp 11697 89
imp 11698 89
all 11699
imp 11700 89
imp 1240 11080
all 11702
all 11703
imp 11704 1260
imp 11705 89
imp 11706 89
imp 246 11707
imp 11708 89
imp 11709 89
all 11710
imp 11711 89
imp 11712 89
all 11713
imp 11714 89
imp 1294 1187
all 11716
imp 11717 1272
imp 11717 89
imp 11719 1274
imp 11720 89
imp 11718 11721
imp 11722 89
imp 11715 11723
imp 11701 11724
all 11725
all 11726
spec 1283 464 2333
spec 11727 148 11728
spec 11687 1 11729
spec 11600 5 11730
mp 11434 11731 2333
= 1 6768
subst 11733 6765 6771 6862 6859
subst 6774 6771 6765 11734 6800
subst 11182 6766 6765 11735 2333
mp 11531 11732 11736
mp 11493 2333 2333
intro 11738
intro 11739
mp 11495 11737 11740
intro 11741
dne 11742
mp 11483 11743 2333
subst 2834 5 1 11744 2843
= 8 11460
imp 11746 89
all 11747
imp 11748 89
mp 730 2333 2333
+ 11468 1
= 11751 11460
imp 11752 89
all 11753
imp 11754 89
+ 464 142
= 25 11756
imp 11757 89
all 11758
imp 11759 89
+ 11756 1
= 11761 5
imp 11762 89
all 11763
imp 11764 89
imp 11765 123
imp 11760 11766
spec 140 1 2333
spec 139 1336 11768
spec 11767 11238 11769
mp 11472 11770 2333
= 128 398
imp 11772 89
all 11773
imp 11774 89
= 143 142
imp 11776 89
all 11777
imp 11778 89
= 2935 464
imp 11780 89
all 11781
imp 11782 89
= 11761 571
imp 11784 89
all 11785
imp 11786 89
imp 730 11787
imp 11783 11788
= 5439 266
imp 11790 89
all 11791
imp 11792 89
+ 266 17
+ 11794 1
+ 266 5
= 11795 11796
imp 11797 89
all 11798
imp 11799 89
imp 123 11800
imp 11793 11801
all 11802
= 5467 127
imp 11804 89
all 11805
imp 11806 89
+ 614 17
+ 11808 1
= 11809 150
imp 11810 89
all 11811
imp 11812 89
imp 123 11813
imp 11807 11814
all 11815
all 11816
spec 159 127 2333
spec 11817 127 11818
spec 11803 17 11819
spec 11789 183 11820
spec 107 127 2333
mp 11779 11821 11822
spec 117 17 2333
mp 11775 11823 11824
mp 11755 11771 11825
mp 11749 11750 11826
intro 11827
subst 11491 1 5 11745 11828
mp 11467 2333 11829
intro 11830
mp 11492 2333 2333
intro 11832
intro 11833
mp 11495 11737 11834
intro 11835
dne 11836
mp 11482 11837 2333
subst 2834 5 208 11838 2843
= 7 11460
imp 11840 89
all 11841
imp 11842 89
= 143 6
imp 11844 89
all 11845
imp 11846 89
= 5439 17
imp 11848 89
all 11849
imp 11850 89
= 5439 5
imp 11852 89
all 11853
imp 11854 89
imp 123 11855
imp 11851 11856
all 11857
spec 140 127 2333
spec 11858 1 11859
spec 10874 208 11860
mp 730 11861 2333
spec 117 1 2333
mp 117 11862 11863
mp 11847 2333 11864
= 7 6
imp 11866 89
all 11867
imp 11868 89
= 184 183
imp 11870 89
all 11871
imp 11872 89
imp 201 201
imp 11873 11874
spec 2952 208 2953
spec 11875 11238 11876
= 208 208
= 6 1
imp 11879 201
spec 125 208 2333
spec 11880 208 11881
refl 208
law 11883
mp 11878 11882 11884
mp 11869 11877 11885
s 11468
+ 11887 1
= 11888 11460
imp 11889 89
all 11890
imp 11891 89
= 7 11887
imp 11893 89
all 11894
imp 11895 89
s 11756
= 184 11897
imp 11898 89
all 11899
imp 11900 89
+ 11897 1
= 11902 5
imp 11903 89
all 11904
imp 11905 89
imp 11906 201
imp 11901 11907
s 1336
spec 2952 11909 2953
spec 11908 11238 11910
spec 190 1 2333
spec 189 1336 11912
mp 11472 11913 2333
mp 11896 11911 11914
= 11909 11238
= 11887 1
imp 11917 11906
spec 125 11909 2333
spec 11918 11238 11919
+ 17 127
+ 51 11921
= 1 11460
= 11460 1
+ 127 5476
+ 142 5478
= 11926 1
+ 51 1336
+ 51 11468
= 11929 231
spec 6193 17 6194
refl 11928
law 11932
subst 11930 1336 11921 11931 11933
+ 142 231
+ 51 143
= 11935 11936
+ 464 8
+ 5 2935
= 11938 11939
all 11940
spec 34 127 2333
spec 11941 51 11942
spec 11937 17 11943
subst 11927 11928 11922 11934 11944
= 11460 143
refl 11238
law 11947
subst 11946 183 5476 5534 11948
subst 11924 11925 11922 11945 11949
subst 11923 11238 11922 11950 11948
+ 11921 51
+ 5770 51
= 11953 1
+ 17 5478
spec 6810 127 6816
+ 17 5516
+ 127 6818
= 11958 128
spec 6193 51 6194
refl 11957
law 11961
subst 11959 5516 5478 11960 11962
+ 5770 1
+ 127 143
= 11964 11965
spec 6833 127 6834
spec 11966 51 11967
subst 11954 11957 11955 11963 11968
subst 11954 11955 11922 11956 11969
s 11921
= 1 11953
+ 11921 0
s 11973
+ 5770 0
s 11975
= 11976 208
add0 11921
law 11978
refl 11974
law 11980
subst 11977 11973 11921 11979 11981
addS 11921 0
law 11983
subst 11954 11974 11971 11982 11984
refl 11952
law 11986
subst 11972 11952 11971 11985 11987
= 11887 208
refl 11909
law 11990
subst 11989 1336 11921 11931 11991
subst 11917 11971 11952 11988 11992
subst 11917 11952 11922 11970 11993
subst 11917 11922 11238 11951 11994
mp 11916 11920 11995
mp 11892 11915 11996
mp 11843 11886 11997
mp 11843 11865 11998
intro 11999
subst 11491 208 5 11839 12000
mp 11467 2333 12001
intro 12002
mp 11483 11831 12003
intro 12004
dne 12005
intro 12006
mp 11472 2333 2333
intro 12008
intro 12009
mp 11474 2333 12010
intro 12011
dne 12012
mp 11472 12007 12013
intro 12014
intro 11750
intro 12016
mp 11474 2333 12017
intro 12018
dne 12019
mp 730 12015 12020
intro 12021
imp 11534 6925
imp 12023 89
imp 12024 89
imp 246 12025
imp 12026 89
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
all 12031
imp 12032 89
= 8 11756
imp 12034 89
all 12035
imp 12036 89
imp 12037 89
imp 2939 12038
imp 12039 89
imp 12033 12040
spec 12041 1 2333
mp 11434 12042 2333
mp 11475 12022 12043
mp 11467 2333 12044
intro 12045
gen 12046
mp 11436 11455 12047
intro 12048
dne 12049
intro 12050
gen 12051
intro 12052
gen 12053
mp 11249 11407 12054
intro 12055
gen 12056
gen 12057
gen 12058
mp 1350 11210 12059
intro 12060
+ 892 1
= 12062 1246
imp 12063 89
all 12064
imp 12065 89
+ 1251 656
= 17 12067
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
imp 12066 12072
imp 12073 89
imp 12074 89
imp 1243 12075
imp 12076 89
imp 12077 89
imp 246 12078
imp 12079 89
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
all 12084
imp 12085 89
imp 7673 1303
all 12087
all 12088
imp 12089 7765
imp 12090 89
imp 12091 89
imp 246 12092
imp 12093 89
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
all 12098
imp 12099 89
imp 12089 7693
imp 12101 89
imp 12102 89
imp 246 12103
imp 12104 89
imp 12105 89
all 12106
imp 12107 89
imp 12108 89
all 12109
imp 12110 89
imp 12111 119
imp 12100 12112
imp 7780 2648
all 12114
all 12115
= 657 7786
imp 12117 89
all 12118
imp 12119 89
+ 7791 142
= 17 12121
imp 12122 89
all 12123
imp 12124 89
imp 12125 89
imp 12120 12126
imp 12127 89
imp 12128 89
imp 12116 12129
imp 12130 89
imp 12131 89
imp 246 12132
imp 12133 89
imp 12134 89
all 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 12116 7800
imp 12141 89
imp 12142 89
imp 246 12143
imp 12144 89
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
all 12149
imp 12150 89
imp 12151 119
imp 12140 12152
all 12153
spec 11367 183 11368
spec 12154 1 12155
spec 12113 6 12156
mp 1271 12157 2333
imp 270 2694
all 12159
= 926 7679
imp 12161 89
all 12162
imp 12163 89
+ 7684 398
= 17 12165
imp 12166 89
all 12167
imp 12168 89
imp 12169 89
imp 12164 12170
imp 12171 89
imp 12172 89
imp 12089 12173
imp 12174 89
imp 12175 89
imp 246 12176
imp 12177 89
imp 12178 89
all 12179
imp 12180 89
imp 12181 89
all 12182
imp 12183 89
imp 12160 12184
imp 11311 12185
imp 778 2648
all 12187
all 12188
imp 12189 869
imp 12190 89
imp 12191 89
imp 246 12192
imp 12193 89
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
imp 888 2648
all 12201
all 12202
imp 12203 939
imp 12204 89
imp 12205 89
imp 246 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 12211 89
all 12212
imp 12213 89
imp 966 12214
imp 12200 12215
all 12216
spec 954 127 2333
spec 12217 17 12218
spec 12186 5 12219
mp 1229 12220 2333
mp 1189 12221 2333
mp 12086 12158 12222
intro 12223
mp 1273 2333 12224
imp 1243 7582
imp 12226 89
imp 12227 89
imp 246 12228
imp 12229 89
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
all 12234
imp 12235 89
spec 12113 5 12156
mp 1271 12237 2333
imp 12160 89
imp 12239 12111
imp 11311 12240
imp 12203 908
imp 12242 89
imp 12243 89
imp 246 12244
imp 12245 89
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
all 12250
imp 12251 89
imp 968 12252
imp 12200 12253
all 12254
spec 923 127 2333
spec 12255 17 12256
spec 12241 5 12257
mp 1229 12258 2333
mp 1191 12259 2333
mp 12236 12238 12260
intro 12261
mp 1275 12225 12262
intro 12263
intro 12264
intro 12265
gen 12266
gen 12267
gen 12268
gen 12269
mp 1284 12061 12270
intro 12271
imp 1271 119
imp 12236 12273
all 12274
all 12275
imp 1233 12276
all 12277
imp 10451 7623
imp 12279 89
imp 12280 89
imp 246 12281
imp 12282 89
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
all 12287
imp 12288 89
imp 10462 119
imp 12289 12290
all 12291
all 12292
ind 1233
imp 250 1172
all 12295
all 12296
imp 12297 1145
imp 12298 89
imp 12299 89
imp 246 12300
imp 12301 89
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
all 12306
imp 12307 89
imp 12308 206
spec 1158 17 2333
spec 12309 1 12310
mp 10462 12311 2333
subst 1274 1 0 12312 2566
spec 12309 5 12310
mp 12289 12314 2333
subst 4480 0 1 12313 12315
intro 12316
intro 12317
gen 12318
gen 12319
mp 12293 12294 12320
= 17 208
imp 12160 12322
imp 12239 4480
imp 12324 89
imp 12323 12325
imp 12326 89
imp 12327 89
imp 11311 12328
imp 12329 89
imp 12330 89
all 12331
imp 964 4201
all 12333
imp 12334 209
imp 12334 89
imp 12336 119
imp 12337 89
imp 12335 12338
imp 12339 89
imp 12340 89
imp 11335 12341
imp 12342 89
imp 12343 89
all 12344
imp 12345 89
imp 12111 12346
imp 10055 209
imp 10055 89
imp 12349 119
imp 12350 89
imp 12348 12351
imp 12352 89
imp 12353 89
imp 11363 12354
imp 12355 89
imp 12356 89
all 12357
imp 12358 89
imp 12252 12359
all 12360
spec 1204 127 2333
spec 12361 17 12362
spec 12347 5 12363
mp 12236 12364 2333
imp 12334 12322
imp 12336 4480
imp 12367 89
imp 12366 12368
imp 12369 89
imp 12370 89
imp 11335 12371
imp 12372 89
imp 12373 89
all 12374
imp 964 275
imp 856 12376
all 12377
imp 12378 209
imp 12378 89
imp 12380 119
imp 12381 89
imp 12379 12382
imp 12383 89
imp 12384 89
imp 11062 12385
imp 12386 89
imp 12387 89
all 12388
imp 12389 89
imp 12151 12390
imp 888 2714
all 12392
all 12393
imp 12394 908
imp 12395 89
imp 12396 89
imp 246 12397
imp 12398 89
imp 12399 89
all 12400
imp 12401 89
imp 12402 89
all 12403
imp 12404 89
imp 1009 2783
all 12406
all 12407
imp 12408 1044
imp 12409 89
imp 12410 89
imp 246 12411
imp 12412 89
imp 12413 89
all 12414
imp 12415 89
imp 12416 89
all 12417
imp 12418 89
imp 2765 209
imp 2765 89
imp 12421 119
imp 12422 89
imp 12420 12423
imp 12424 89
imp 12425 89
imp 12419 12426
imp 12427 89
imp 12428 89
all 12429
imp 12430 89
imp 12405 12431
all 12432
spec 1204 142 2333
spec 12433 127 12434
spec 12391 5 12435
mp 12100 12436 2333
mp 12367 2333 2333
intro 12438
intro 12439
mp 12369 2333 12440
intro 12441
dne 12442
mp 12336 12443 2333
subst 7824 17 1 12444 7832
imp 11051 7871
imp 12446 89
imp 12447 89
imp 246 12448
imp 12449 89
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
all 12454
imp 12455 89
imp 11062 4480
imp 12456 12457
imp 2700 2783
all 12459
all 12460
imp 12461 2734
imp 12462 89
imp 12463 89
imp 246 12464
imp 12465 89
imp 12466 89
all 12467
imp 12468 89
imp 12469 89
all 12470
imp 12471 89
imp 12461 3006
imp 12473 89
imp 12474 89
imp 246 12475
imp 12476 89
imp 12477 89
all 12478
imp 12479 89
imp 12480 89
all 12481
imp 12482 89
imp 12483 119
imp 12472 12484
all 12485
spec 12486 5 2333
spec 12458 1 12487
mp 11324 12488 2333
mp 11335 12489 2333
subst 4480 1 17 12445 12490
= 127 6
imp 12334 12492
= 127 5
imp 12336 12494
imp 12495 89
imp 12493 12496
mp 12495 2333 2333
intro 12498
intro 12499
mp 12497 2333 12500
intro 12501
dne 12502
mp 12336 12503 2333
subst 7822 5 17 12491 12504
mp 7821 2333 12505
intro 12506
= 183 1
mp 12366 2333 2333
intro 12509
intro 12510
mp 12369 2333 12511
intro 12512
dne 12513
mp 12334 12514 2333
subst 7824 17 208 12515 7832
= 183 208
refl 6
law 12518
subst 12517 5 1 12490 12519
subst 12508 208 17 12516 12520
mp 12493 2333 2333
intro 12522
intro 12523
mp 12497 2333 12524
intro 12525
dne 12526
mp 12334 12527 2333
subst 7822 6 17 12521 12528
mp 7821 2333 12529
intro 12530
mp 12336 12507 12531
intro 12532
dne 12533
intro 12534
mp 12370 2333 2333
intro 12536
intro 12537
mp 12372 2333 12538
intro 12539
dne 12540
mp 12370 12535 12541
intro 12542
mp 11335 2333 2333
intro 12544
intro 12545
mp 12372 2333 12546
intro 12547
dne 12548
mp 11335 12543 12549
intro 12550
mp 12373 12551 2333
mp 7821 2333 12552
intro 12553
gen 12554
mp 12375 12437 12555
intro 12556
dne 12557
intro 12558
mp 12327 2333 2333
intro 12560
intro 12561
mp 12329 2333 12562
intro 12563
dne 12564
mp 12327 12559 12565
intro 12566
mp 11311 2333 2333
intro 12568
intro 12569
mp 12329 2333 12570
intro 12571
dne 12572
mp 11311 12567 12573
intro 12574
mp 12330 12575 2333
mp 37 2333 12576
intro 12577
gen 12578
mp 12332 12365 12579
intro 12580
dne 12581
intro 12582
intro 12583
gen 12584
gen 12585
intro 12586
gen 12587
mp 12278 12321 12588
gen 12589
mp 1235 12272 12590
intro 12591
imp 12332 89
= 127 208
imp 12334 12594
imp 12336 8458
imp 12596 89
imp 12595 12597
imp 12598 89
imp 12599 89
imp 11335 12600
imp 12601 89
imp 12602 89
all 12603
imp 12604 89
= 142 208
imp 12378 12606
imp 12380 7822
imp 12608 89
imp 12607 12609
imp 12610 89
imp 12611 89
imp 11062 12612
imp 12613 89
imp 12614 89
all 12615
imp 12616 89
spec 12615 1 2333
= 142 239
imp 12619 89
all 12620
imp 12621 89
imp 12622 89
imp 237 12623
imp 12624 89
= 266 289
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
imp 287 12630
imp 12631 89
imp 1296 12632
= 266 303
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
imp 302 12638
imp 12639 89
imp 1298 12640
imp 12641 89
imp 12633 12642
imp 12643 89
imp 8022 12644
imp 1354 12645
all 12646
all 12647
imp 12648 8046
imp 12649 89
imp 12650 89
imp 12625 12651
imp 12652 89
imp 12653 89
all 12654
imp 12655 89
spec 11333 17 2333
= 231 8057
imp 12658 89
all 12659
imp 12660 89
+ 8062 0
= 127 12662
imp 12663 89
all 12664
imp 12665 89
imp 12666 89
imp 12661 12667
imp 12668 89
= 280 8072
imp 12670 89
all 12671
imp 12672 89
+ 8077 6
= 464 12674
imp 12675 89
all 12676
imp 12677 89
imp 12678 89
imp 12673 12679
imp 12680 89
imp 1165 12681
= 7 8072
imp 12683 89
all 12684
imp 12685 89
+ 8077 5
= 464 12687
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
imp 12686 12692
imp 12693 89
imp 1167 12694
imp 12695 89
imp 12682 12696
imp 12697 89
imp 842 12698
imp 1009 12699
all 12700
all 12701
imp 12702 7985
imp 12703 89
imp 12704 89
imp 12669 12705
imp 12706 89
spec 12654 5 2333
mp 12669 2333 2333
= 280 8115
imp 12710 89
all 12711
imp 12712 89
+ 8120 6
= 266 12714
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
imp 12713 12719
imp 12720 89
imp 11717 12721
= 7 8115
imp 12723 89
all 12724
imp 12725 89
+ 8120 5
= 266 12727
imp 12728 89
all 12729
imp 12730 89
imp 12731 89
imp 12726 12732
imp 12733 89
imp 11719 12734
imp 12735 89
imp 12722 12736
imp 12737 89
imp 8113 12738
imp 8100 12739
= 280 8132
imp 12741 89
all 12742
imp 12743 89
+ 8137 6
= 614 12745
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
imp 12744 12750
imp 12751 89
imp 2641 12752
= 7 8132
imp 12754 89
all 12755
imp 12756 89
+ 8137 5
= 614 12758
imp 12759 89
all 12760
imp 12761 89
imp 12762 89
imp 12757 12763
imp 12764 89
imp 2643 12765
imp 12766 89
imp 12753 12767
imp 12768 89
imp 623 12769
imp 7780 12770
all 12771
spec 12772 5 2333
spec 12740 1 12773
mp 1240 12774 8181
mp 842 12775 2333
intro 12776
intro 12777
gen 12778
gen 12779
mp 12702 2333 12780
mp 7984 12781 2333
intro 12782
mp 12704 12709 12783
intro 12784
mp 12707 12708 12785
intro 12786
mp 12656 12657 12787
intro 12788
mp 11335 2333 12789
= 280 8199
imp 12791 89
all 12792
imp 12793 89
+ 8204 6
= 127 12795
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
imp 12794 12800
imp 12801 89
spec 8253 208 8322
mp 8224 12803 2333
imp 12334 12802
= 7 8199
imp 12806 89
all 12807
imp 12808 89
+ 8204 5
= 127 12810
imp 12811 89
all 12812
imp 12813 89
imp 12814 89
imp 12809 12815
imp 12816 89
imp 12336 12817
imp 12818 89
imp 12805 12819
= 280 8226
imp 12821 89
all 12822
imp 12823 89
+ 8231 6
= 142 12825
imp 12826 89
all 12827
imp 12828 89
imp 12829 89
imp 12824 12830
imp 12831 89
imp 12378 12832
imp 12380 8251
imp 12834 89
imp 12833 12835
imp 12836 89
imp 8347 12837
imp 8332 12838
imp 1240 12699
all 12840
spec 12841 142 2333
spec 12839 1 12842
mp 8328 12843 8366
mp 7984 12844 2333
mp 12805 2333 2333
intro 12846
intro 12847
mp 12820 12845 12848
intro 12849
dne 12850
mp 12334 12851 2333
mp 12802 12804 12852
intro 12853
mp 12595 2333 12854
spec 8253 1 8322
mp 8224 12856 2333
mp 12818 2333 2333
intro 12858
intro 12859
mp 12820 12845 12860
intro 12861
dne 12862
mp 12336 12863 2333
mp 12817 12857 12864
intro 12865
mp 12596 12855 12866
intro 12867
mp 12599 12790 12868
intro 12869
mp 12602 12618 12870
intro 12871
mp 12617 2333 12872
intro 12873
gen 12874
mp 7986 8000 12875
intro 12876
dne 12877
intro 12878
mp 909 2333 8383
intro 12880
dne 12881
mp 907 12879 12882
intro 12883
mp 891 2333 2333
intro 12885
intro 12886
mp 909 2333 12887
intro 12888
dne 12889
mp 891 12884 12890
intro 12891
mp 910 2333 2333
intro 12893
intro 12894
mp 912 2333 12895
intro 12896
dne 12897
mp 910 12892 12898
intro 12899
mp 246 2333 2333
intro 12901
intro 12902
mp 912 2333 12903
intro 12904
dne 12905
mp 246 12900 12906
intro 12907
mp 913 12908 2333
mp 12605 2333 12909
intro 12910
gen 12911
mp 915 2333 12912
intro 12913
dne 12914
mp 12593 2333 12915
intro 12916
gen 12917
mp 918 2333 12918
intro 12919
dne 12920
intro 12921
gen 12922
gen 12923
gen 12924
mp 1205 12592 12925
intro 12926
spec 8460 0 8513
mp 1144 12928 2333
mp 246 12929 2333
intro 12930
mp 1146 2333 8520
intro 12932
dne 12933
mp 1144 12931 12934
intro 12935
mp 1132 2333 2333
intro 12937
intro 12938
mp 1146 2333 12939
intro 12940
dne 12941
mp 1132 12936 12942
intro 12943
mp 1147 2333 2333
intro 12945
intro 12946
mp 1149 2333 12947
intro 12948
dne 12949
mp 1147 12944 12950
intro 12951
mp 1149 2333 12903
intro 12953
dne 12954
mp 246 12952 12955
intro 12956
mp 1150 12957 2333
mp 1609 2333 12958
intro 12959
gen 12960
mp 1152 2333 12961
intro 12962
dne 12963
mp 1549 2333 12964
intro 12965
gen 12966
mp 1155 2333 12967
intro 12968
dne 12969
intro 12970
gen 12971
gen 12972
mp 1159 12927 12973
intro 12974
imp 9973 89
imp 1091 89
imp 219 12977
all 12978
imp 12976 12979
spec 1105 5 2333
spec 12980 1 12981
mp 1100 12982 2333
spec 1102 1 12983
spec 107 1 2333
mp 107 12984 12985
mp 1126 12986 2333
intro 12987
dne 12988
intro 12989
gen 12990
gen 12991
mp 1129 12975 12992
intro 12993
= 8 183
imp 12995 89
all 12996
imp 12997 89
imp 12998 1101
all 12999
imp 1100 13000
imp 1104 13001
all 13002
imp 1555 89
all 13004
imp 13005 89
imp 13006 89
imp 1126 89
imp 10147 13008
all 13009
imp 13007 13010
ind 1104
mp 344 2333 2333
intro 13013
intro 13014
mp 1125 2333 13015
intro 13016
dne 13017
mp 344 10153 13018
mp 10147 13019 2333
mp 10115 10143 13020
intro 13021
intro 13022
gen 13023
intro 13024
mp 13011 13012 13025
imp 219 89
spec 9971 1 2333
imp 379 89
= 25 398
imp 13030 89
all 13031
imp 13032 89
= 128 656
imp 13034 89
all 13035
imp 13036 89
imp 8172 136
imp 13037 13038
imp 123 730
imp 11459 13040
all 13041
spec 140 5 2333
spec 13042 183 13043
spec 13039 1 13044
mp 13033 13045 2333
spec 654 1 2333
spec 653 17 13047
mp 13029 13048 2333
mp 2949 13046 13049
mp 123 2333 13050
intro 13051
imp 2350 89
imp 463 13053
imp 9893 89
all 13055
imp 13056 89
imp 13057 89
mp 13058 2333 2333
spec 13054 1 13059
mp 379 13060 2333
mp 1091 13061 2333
intro 13062
dne 13063
mp 123 2333 13064
intro 13065
mp 13029 13052 13066
intro 13067
dne 13068
intro 13069
gen 13070
mp 1093 9943 13071
intro 13072
mp 1096 13028 13073
intro 13074
mp 9973 2333 13075
intro 13076
spec 653 5 13047
mp 13027 13078 2333
mp 201 13077 13079
mp 89 2333 13080
intro 13081
imp 379 12977
mp 12976 2333 2333
spec 13083 1 13084
mp 219 13085 2333
mp 1073 13086 2333
mp 89 2333 13087
intro 13088
mp 13027 13082 13089
intro 13090
dne 13091
intro 13092
intro 13093
gen 13094
intro 13095
intro 13096
gen 13097
mp 13003 13026 13098
gen 13099
mp 1106 12994 13100
intro 13101
spec 959 1 2333
spec 958 1 13103
gen 13104
mp 991 13102 13105
intro 13106
imp 919 89
all 13108
imp 13109 89
imp 958 13110
all 13111
imp 1156 89
all 13113
imp 13114 89
ind 958
spec 13113 0 2333
spec 330 1 2333
mp 330 13117 13118
intro 13119
mp 13115 13116 13120
imp 1271 89
all 13122
imp 13123 89
spec 13122 1 2333
imp 1191 1271
imp 1186 13126
imp 778 1303
all 13128
all 13129
imp 13130 869
imp 13131 89
imp 13132 89
imp 246 13133
imp 13134 89
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
all 13139
imp 13140 89
imp 888 1303
all 13142
all 13143
imp 13144 908
imp 13145 89
imp 13146 89
imp 246 13147
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
imp 13152 89
all 13153
imp 13154 89
imp 298 13155
imp 13141 13156
all 13157
spec 923 17 2333
spec 13158 5 13159
spec 13127 1 13160
mp 880 13161 2333
mp 883 13162 2333
mp 919 13125 13163
intro 13164
mp 13124 2333 13165
intro 13166
spec 13122 208 2333
= 926 1246
imp 13169 89
all 13170
imp 13171 89
+ 1251 398
= 17 13173
imp 13174 89
all 13175
imp 13176 89
imp 13177 89
imp 13172 13178
imp 13179 89
imp 13180 89
imp 1243 13181
imp 13182 89
imp 13183 89
imp 246 13184
imp 13185 89
imp 13186 89
all 13187
imp 13188 89
imp 13189 89
all 13190
imp 13191 89
imp 1189 13192
imp 1186 13193
imp 13144 939
imp 13195 89
imp 13196 89
imp 246 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
imp 13202 89
all 13203
imp 13204 89
imp 278 13205
imp 13141 13206
all 13207
spec 954 17 2333
spec 13208 5 13209
spec 13194 1 13210
mp 880 13211 2333
mp 882 13212 2333
mp 950 13168 13213
intro 13214
mp 13124 2333 13215
intro 13216
mp 883 13167 13217
intro 13218
dne 13219
mp 13124 2333 13220
intro 13221
gen 13222
mp 957 2333 13223
intro 13224
dne 13225
intro 13226
gen 13227
mp 13112 13121 13228
gen 13229
mp 960 13107 13230
intro 13231
+ 1244 1
= 13233 7679
imp 13234 89
all 13235
imp 13236 89
+ 7684 658
= 17 13238
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
imp 13237 13243
imp 13244 89
imp 13245 89
imp 12089 13246
imp 13247 89
imp 13248 89
imp 246 13249
imp 13250 89
imp 13251 89
all 13252
imp 13253 89
imp 13254 89
all 13255
imp 13256 89
imp 13245 8726
imp 13258 89
imp 13259 89
all 13260
imp 13261 89
imp 13262 89
all 13263
spec 8746 183 8771
+ 7677 1
= 13266 7786
imp 13267 89
all 13268
imp 13269 89
+ 7791 884
= 17 13271
imp 13272 89
all 13273
imp 13274 89
imp 13275 89
imp 13270 13276
imp 13277 89
imp 13278 89
imp 12116 13279
imp 13280 89
imp 13281 89
imp 246 13282
imp 13283 89
imp 13284 89
all 13285
imp 13286 89
imp 13287 89
all 13288
imp 13289 89
imp 8802 2714
all 13291
all 13292
+ 7784 1
= 13294 8811
imp 13295 89
all 13296
imp 13297 89
+ 8816 1236
= 17 13299
imp 13300 89
all 13301
imp 13302 89
imp 13303 89
imp 13298 13304
imp 13305 89
imp 13306 89
imp 13293 13307
imp 13308 89
imp 13309 89
imp 246 13310
imp 13311 89
imp 13312 89
all 13313
imp 13314 89
imp 13315 89
all 13316
imp 13317 89
imp 12378 13245
= 1956 7679
imp 13320 89
all 13321
imp 13322 89
+ 7684 464
= 17 13324
imp 13325 89
all 13326
imp 13327 89
imp 13328 89
imp 13323 13329
imp 13330 89
imp 12380 13331
imp 13332 89
imp 13319 13333
imp 13334 89
= 127 239
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
imp 237 13340
imp 13341 89
= 464 289
imp 13343 89
all 13344
imp 13345 89
imp 13346 89
imp 287 13347
imp 13348 89
imp 2641 13349
= 464 303
imp 13351 89
all 13352
imp 13353 89
imp 13354 89
imp 302 13355
imp 13356 89
imp 2643 13357
imp 13358 89
imp 13350 13359
imp 13360 89
imp 7993 13361
imp 7780 13362
all 13363
all 13364
= 127 13271
imp 13366 89
all 13367
imp 13368 89
imp 13369 89
imp 13270 13370
imp 13371 89
imp 13372 89
imp 13365 13373
imp 13374 89
imp 13375 89
imp 13342 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
spec 13316 5 2333
spec 13379 1 2333
= 231 8462
imp 13384 89
all 13385
imp 13386 89
+ 8467 0
= 142 13388
imp 13389 89
all 13390
imp 13391 89
imp 13392 89
imp 13387 13393
imp 13394 89
spec 8909 0 8910
mp 8888 13396 8912
mp 13395 13397 2333
mp 246 2333 13398
= 280 8919
imp 13400 89
all 13401
imp 13402 89
+ 8924 6
= 266 13404
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
imp 13403 13409
imp 13410 89
spec 8973 208 8977
mp 8937 13412 8986
imp 1296 13411
= 7 8919
imp 13415 89
all 13416
imp 13417 89
+ 8924 5
= 266 13419
imp 13420 89
all 13421
imp 13422 89
imp 13423 89
imp 13418 13424
imp 13425 89
imp 1298 13426
imp 13427 89
imp 13414 13428
imp 2639 1187
all 13430
= 280 8943
imp 13432 89
all 13433
imp 13434 89
+ 8948 6
= 614 13436
imp 13437 89
all 13438
imp 13439 89
imp 13440 89
imp 13435 13441
imp 13442 89
imp 13431 13443
imp 13431 89
imp 13445 8956
imp 13446 89
imp 13444 13447
imp 13448 89
imp 9006 13449
imp 8991 13450
= 280 9022
imp 13452 89
all 13453
imp 13454 89
+ 9027 6
= 785 13456
imp 13457 89
all 13458
imp 13459 89
imp 13460 89
imp 13455 13461
imp 13462 89
imp 2707 13463
= 7 9022
imp 13465 89
all 13466
imp 13467 89
+ 9027 5
= 785 13469
imp 13470 89
all 13471
imp 13472 89
imp 13473 89
imp 13468 13474
imp 13475 89
imp 2709 13476
imp 13477 89
imp 13464 13478
imp 13479 89
imp 794 13480
imp 2197 13481
all 13482
spec 13483 5 2333
spec 13451 1 13484
mp 1354 13485 2333
mp 8721 13486 9208
mp 13414 2333 2333
intro 13488
intro 13489
mp 13429 13487 13490
intro 13491
dne 13492
mp 1296 13493 2333
mp 13411 13413 13494
intro 13495
mp 1297 2333 13496
spec 8973 1 8977
mp 8937 13498 8986
mp 13427 2333 2333
intro 13500
intro 13501
mp 13429 13487 13502
intro 13503
dne 13504
mp 1298 13505 2333
mp 13426 13499 13506
intro 13507
mp 1299 13497 13508
intro 13509
intro 13510
mp 1354 13511 9230
mp 1302 2333 13512
intro 13513
imp 2639 1440
all 13515
= 8933 9238
imp 13517 89
all 13518
imp 13519 89
+ 9243 183
= 464 13521
imp 13522 89
all 13523
imp 13524 89
imp 13525 89
imp 13520 13526
imp 13527 89
imp 13516 13528
imp 13516 89
= 184 9238
imp 13531 89
all 13532
imp 13533 89
+ 9243 17
= 464 13535
imp 13536 89
all 13537
imp 13538 89
imp 13539 89
imp 13534 13540
imp 13541 89
imp 13530 13542
imp 13543 89
imp 13529 13544
imp 13545 89
imp 1294 275
imp 2639 13547
all 13548
= 280 9255
imp 13550 89
all 13551
imp 13552 89
+ 9260 6
= 464 13554
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
imp 13553 13559
imp 13560 89
imp 13549 13561
imp 13549 89
= 7 9255
imp 13564 89
all 13565
imp 13566 89
+ 9260 5
= 464 13568
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 13567 13573
imp 13574 89
imp 13563 13575
imp 13576 89
imp 13562 13577
imp 13578 89
subst 13579 266 1 9455 2333
subst 13546 614 5 9252 13580
mp 1302 2333 13581
intro 13582
mp 8917 13514 13583
intro 13584
dne 13585
intro 13586
intro 13587
gen 13588
gen 13589
mp 12089 2333 13590
mp 13245 13591 2333
intro 13592
mp 13248 13399 13593
intro 13594
mp 13251 13383 13595
intro 13596
mp 13381 13382 13597
intro 13598
intro 13599
mp 13319 2333 10089
mp 12378 2333 2333
intro 13602
dne 13603
intro 13604
mp 13332 13601 13605
intro 13606
mp 13335 13600 13607
intro 13608
mp 13258 2333 9479
intro 13610
dne 13611
mp 8725 13609 13612
intro 13613
mp 13245 2333 2333
intro 13615
intro 13616
mp 13258 2333 13617
intro 13618
dne 13619
mp 13245 13614 13620
intro 13621
mp 13259 13622 2333
mp 13318 2333 13623
intro 13624
gen 13625
mp 13261 2333 13626
intro 13627
dne 13628
mp 13290 2333 13629
intro 13630
gen 13631
mp 13264 13265 13632
intro 13633
dne 13634
intro 13635
mp 870 2333 9509
intro 13637
dne 13638
mp 774 13636 13639
intro 13640
mp 868 2333 2333
intro 13642
intro 13643
mp 870 2333 13644
intro 13645
dne 13646
mp 868 13641 13647
intro 13648
mp 871 2333 2333
intro 13650
intro 13651
mp 873 2333 13652
intro 13653
dne 13654
mp 871 13649 13655
intro 13656
mp 873 2333 12903
intro 13658
dne 13659
mp 246 13657 13660
intro 13661
mp 874 13662 2333
mp 13257 2333 13663
intro 13664
gen 13665
mp 876 2333 13666
intro 13667
dne 13668
mp 12086 2333 13669
intro 13670
gen 13671
mp 879 2333 13672
intro 13673
dne 13674
intro 13675
intro 13676
gen 13677
gen 13678
gen 13679
mp 955 13232 13680
intro 13681
imp 13331 89
imp 12089 13683
imp 13684 89
imp 13685 89
imp 246 13686
imp 13687 89
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
all 13692
imp 13693 89
imp 13331 8726
imp 13695 89
imp 13696 89
all 13697
imp 13698 89
imp 13699 89
all 13700
spec 8746 17 8771
= 2652 7786
imp 13703 89
all 13704
imp 13705 89
+ 7791 266
= 17 13707
imp 13708 89
all 13709
imp 13710 89
imp 13711 89
imp 13706 13712
imp 13713 89
imp 13714 89
imp 12116 13715
imp 13716 89
imp 13717 89
imp 246 13718
imp 13719 89
imp 13720 89
all 13721
imp 13722 89
imp 13723 89
all 13724
imp 13725 89
= 4762 8811
imp 13727 89
all 13728
imp 13729 89
+ 8816 614
= 17 13731
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
imp 13730 13736
imp 13737 89
imp 13738 89
imp 13293 13739
imp 13740 89
imp 13741 89
imp 246 13742
imp 13743 89
imp 13744 89
all 13745
imp 13746 89
imp 13747 89
all 13748
imp 13749 89
= 127 13707
imp 13751 89
all 13752
imp 13753 89
imp 13754 89
imp 13706 13755
imp 13756 89
imp 13757 89
imp 13365 13758
imp 13759 89
imp 13760 89
imp 13342 13761
imp 13762 89
imp 13763 89
all 13764
imp 13765 89
spec 13748 5 2333
spec 13764 1 2333
mp 13331 13591 2333
intro 13769
mp 13685 13399 13770
intro 13771
mp 13688 13768 13772
intro 13773
mp 13766 13767 13774
intro 13775
intro 13776
mp 13319 2333 13605
mp 13332 13778 10089
intro 13779
mp 13335 13777 13780
intro 13781
mp 13695 2333 9479
intro 13783
dne 13784
mp 8725 13782 13785
intro 13786
mp 13331 2333 2333
intro 13788
intro 13789
mp 13695 2333 13790
intro 13791
dne 13792
mp 13331 13787 13793
intro 13794
mp 13696 13795 2333
mp 13750 2333 13796
intro 13797
gen 13798
mp 13698 2333 13799
intro 13800
dne 13801
mp 13726 2333 13802
intro 13803
gen 13804
mp 13701 13702 13805
intro 13806
dne 13807
intro 13808
mp 774 13809 13639
intro 13810
mp 868 13811 13647
intro 13812
mp 871 13813 13655
intro 13814
mp 246 13815 13660
intro 13816
mp 874 13817 2333
mp 13694 2333 13818
intro 13819
gen 13820
mp 876 2333 13821
intro 13822
dne 13823
mp 12236 2333 13824
intro 13825
gen 13826
mp 879 2333 13827
intro 13828
dne 13829
intro 13830
intro 13831
gen 13832
gen 13833
gen 13834
mp 924 13682 13835
intro 13836
s 5425
= 7 13838
imp 13839 89
all 13840
imp 13841 89
* 1 13838
+ 13843 5
= 785 13844
imp 13845 89
all 13846
imp 13847 89
imp 13848 89
imp 13842 13849
imp 13850 89
imp 13851 89
all 13852
imp 827 89
all 13854
imp 13855 89
= 1290 258
imp 13857 89
all 13858
imp 13859 89
imp 13860 89
imp 256 13861
imp 13862 89
imp 13863 89
all 13864
imp 13865 89
all 13866
spec 435 266 2333
spec 13867 464 13868
spec 13856 5 13869
= 184 13838
imp 13871 89
all 13872
imp 13873 89
+ 13843 17
= 785 13875
imp 13876 89
all 13877
imp 13878 89
imp 13879 89
imp 13874 13880
imp 13881 89
s 4360
= 7 13883
imp 13884 89
all 13885
imp 13886 89
* 1 13883
+ 13888 5
= 818 13889
imp 13890 89
all 13891
imp 13892 89
imp 13893 89
imp 13887 13894
imp 13895 89
* 656 266
s 13897
= 184 13898
imp 13899 89
all 13900
imp 13901 89
* 1 13898
+ 13903 17
= 614 13904
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
imp 13902 13909
imp 13910 89
= 7 13898
imp 13912 89
all 13913
imp 13914 89
+ 13903 5
= 614 13916
imp 13917 89
all 13918
imp 13919 89
imp 13920 89
imp 13915 13921
imp 13922 89
imp 13923 119
imp 13911 13924
* 658 614
s 13926
= 184 13927
imp 13928 89
all 13929
imp 13930 89
* 1 13927
+ 13932 17
= 785 13933
imp 13934 89
all 13935
imp 13936 89
imp 13937 89
imp 13931 13938
imp 13939 89
= 7 13927
imp 13941 89
all 13942
imp 13943 89
+ 13932 5
= 785 13945
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
imp 13944 13950
imp 13951 89
imp 13952 119
imp 13940 13953
all 13954
* 398 785
s 13956
= 184 13957
imp 13958 89
all 13959
imp 13960 89
* 1 13957
+ 13962 17
= 818 13963
imp 13964 89
all 13965
imp 13966 89
imp 13967 89
imp 13961 13968
imp 13969 89
= 7 13957
imp 13971 89
all 13972
imp 13973 89
+ 13962 5
= 818 13975
imp 13976 89
all 13977
imp 13978 89
imp 13979 89
imp 13974 13980
imp 13981 89
imp 13982 119
imp 13970 13983
all 13984
all 13985
= 1290 558
imp 13987 89
all 13988
imp 13989 89
imp 13990 89
imp 556 13991
imp 13992 89
= 1290 712
imp 13994 89
all 13995
imp 13996 89
imp 13997 89
imp 711 13998
imp 13999 89
imp 14000 119
imp 13993 14001
all 14002
all 14003
all 14004
spec 725 464 2333
spec 14005 142 14006
spec 13986 17 14007
spec 13955 1 14008
spec 13925 5 14009
= 760 142
imp 14011 89
all 14012
imp 14013 89
= 657 464
imp 14015 89
all 14016
imp 14017 89
imp 13896 13923
imp 14018 14019
imp 778 9076
all 14021
spec 14022 17 2333
spec 14020 1 14023
mp 14014 14024 2333
mp 13851 14025 2333
mp 8113 14010 14026
mp 8295 14027 2333
subst 13896 1 5 14028 2333
mp 13882 2333 14029
intro 14030
gen 14031
mp 13853 13870 14032
intro 14033
dne 14034
intro 14035
intro 14036
intro 14037
gen 14038
gen 14039
gen 14040
gen 14041
gen 14042
gen 14043
gen 14044
mp 852 13837 14045
intro 14046
imp 463 383
imp 344 14048
all 14049
+ 11025 1
= 14051 5
imp 14052 89
all 14053
imp 14054 89
imp 14055 89
imp 14050 14056
imp 14057 89
imp 14058 89
imp 344 14059
imp 14060 89
imp 14061 89
all 14062
+ 266 127
+ 14064 1
= 14065 5
imp 14066 89
all 14067
imp 14068 89
imp 14069 89
imp 386 14070
imp 14071 89
imp 14072 89
imp 344 14073
imp 14074 89
imp 14075 89
all 14076
imp 14077 89
spec 396 128 2333
spec 14078 5 14079
imp 827 265
imp 1009 14081
all 14082
all 14083
imp 14084 89
imp 1217 14085
imp 14086 89
imp 14087 89
all 14088
imp 14089 89
imp 14090 89
all 14091
imp 14092 89
imp 794 745
imp 778 14094
all 14095
all 14096
imp 14097 89
all 14098
= 8 464
imp 14100 89
all 14101
imp 14102 89
imp 14103 383
imp 344 14104
all 14105
imp 827 745
imp 1009 14107
all 14108
all 14109
imp 14110 89
all 14111
imp 14112 89
imp 11855 14113
imp 14106 14114
imp 344 14115
= 5467 5
imp 14117 89
all 14118
imp 14119 89
imp 9075 745
imp 607 14121
all 14122
all 14123
imp 14124 89
all 14125
imp 14126 89
imp 14120 14127
imp 386 14128
imp 344 14129
all 14130
= 2097 616
imp 14132 89
all 14133
imp 14134 89
imp 14135 89
imp 613 14136
imp 14137 89
imp 14138 745
imp 607 14139
all 14140
all 14141
imp 14142 89
all 14143
imp 14144 89
imp 8162 14145
imp 386 14146
imp 344 14147
all 14148
all 14149
spec 758 142 2333
spec 14150 127 14151
spec 14131 17 14152
spec 14116 1 14153
mp 344 14154 2333
mp 14050 14155 2333
= 2935 11025
imp 14157 89
all 14158
imp 14159 89
= 5439 14064
imp 14161 89
all 14162
imp 14163 89
imp 14069 11855
imp 14164 14165
= 5467 17
imp 14167 89
all 14168
imp 14169 89
imp 123 14120
imp 14170 14171
all 14172
spec 140 142 2333
spec 14173 6830 14174
spec 14166 1 14175
= 6830 6830
spec 14158 5 2333
refl 6830
law 14179
mp 14177 14178 14180
intro 14181
mp 14160 14176 14182
mp 14055 14183 2333
mp 2939 14156 14184
imp 9075 265
imp 1354 14186
all 14187
all 14188
imp 14189 89
imp 9995 14190
imp 14191 89
imp 14192 89
all 14193
imp 14194 89
imp 14195 89
all 14196
imp 14197 89
* 658 127
s 14199
= 657 14200
imp 14201 89
all 14202
imp 14203 89
* 1 14200
+ 14205 142
= 5 14206
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
imp 14204 14211
imp 14212 89
= 142 8714
imp 14214 89
all 14215
imp 14216 89
imp 14217 89
imp 8712 14218
imp 14219 89
= 127 8714
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
imp 8712 14225
imp 14226 89
imp 14220 14227
imp 1009 14228
all 14229
all 14230
imp 14231 89
imp 14213 14232
imp 14233 89
imp 14234 89
all 14235
imp 14103 274
imp 344 14237
all 14238
= 8 266
imp 14240 89
all 14241
imp 14242 89
imp 14243 593
imp 344 14244
all 14245
* 884 142
s 14247
= 184 14248
imp 14249 89
all 14250
imp 14251 89
* 1 14248
+ 14253 17
= 5 14254
imp 14255 89
all 14256
imp 14257 89
imp 14258 89
imp 14252 14259
imp 14260 89
= 464 616
imp 14262 89
all 14263
imp 14264 89
imp 14265 89
imp 613 14266
imp 14267 89
imp 14268 630
imp 1354 14269
all 14270
all 14271
imp 14272 89
imp 14261 14273
imp 14274 89
imp 14275 89
all 14276
imp 14277 89
imp 379 14278
imp 14246 14279
imp 589 14280
imp 379 468
imp 344 14282
all 14283
= 5 8288
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
imp 8287 14289
imp 14290 89
= 266 787
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
imp 784 14296
imp 14297 89
= 127 787
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
imp 784 14303
imp 14304 89
imp 14298 14305
imp 607 14306
all 14307
all 14308
imp 14309 89
imp 14291 14310
imp 14311 89
imp 14312 89
all 14313
imp 14314 89
imp 463 14315
imp 14284 14316
imp 459 14317
all 14318
spec 646 1 2333
spec 645 5 14320
spec 14319 127 14321
spec 14281 17 14322
mp 340 14323 2333
mp 14239 14324 2333
= 14065 17
imp 14326 89
all 14327
imp 14328 89
= 128 14064
imp 14330 89
all 14331
imp 14332 89
+ 614 142
= 143 14334
imp 14335 89
all 14336
imp 14337 89
+ 14334 1
= 14339 5
imp 14340 89
all 14341
imp 14342 89
imp 14343 730
imp 14338 14344
spec 10875 11025 10876
spec 14345 5 14346
+ 17 464
= 14348 11025
spec 14331 464 2333
spec 5513 464 5514
mp 14349 14350 14351
intro 14352
mp 14333 14347 14353
mp 14329 14354 2333
mp 132 14325 14355
imp 9098 265
imp 1936 14357
all 14358
all 14359
imp 14360 89
imp 10021 14361
imp 14362 89
imp 14363 89
all 14364
imp 14365 89
imp 14366 89
all 14367
imp 14368 89
spec 14367 1 2333
imp 827 14227
imp 1009 14371
all 14372
all 14373
imp 14374 89
imp 14213 14375
imp 14376 89
spec 14193 17 2333
mp 14213 2333 2333
= 464 8999
imp 14380 89
all 14381
imp 14382 89
imp 14383 89
imp 8997 14384
imp 14385 89
= 142 8999
imp 14387 89
all 14388
imp 14389 89
imp 14390 89
imp 8997 14391
imp 14392 89
imp 14386 14393
imp 8158 14394
= 464 787
imp 14396 89
all 14397
imp 14398 89
imp 14399 89
imp 784 14400
imp 14401 89
imp 14298 14402
imp 1936 14403
all 14404
spec 14405 5 2333
spec 14395 1 14406
mp 1009 14407 2333
* 398 818
s 14409
= 7 14410
imp 14411 89
all 14412
imp 14413 89
* 1 14410
+ 14415 5
= 1290 14416
imp 14417 89
all 14418
imp 14419 89
imp 14420 89
imp 14414 14421
imp 14422 89
imp 14423 14386
imp 8158 14424
imp 9098 14298
imp 1936 14426
all 14427
spec 14428 5 2333
spec 14425 1 14429
mp 1009 14430 2333
mp 827 14431 2333
mp 14220 14408 14432
intro 14433
intro 14434
gen 14435
gen 14436
mp 14374 14379 14437
intro 14438
mp 14377 14378 14439
intro 14440
mp 14195 14370 14441
intro 14442
intro 14443
mp 14231 2333 2333
intro 14445
intro 14446
mp 14233 2333 14447
intro 14448
dne 14449
mp 14231 14444 14450
intro 14451
intro 14379
intro 14453
mp 14233 2333 14454
intro 14455
dne 14456
mp 14213 14452 14457
intro 14458
mp 14234 14459 2333
mp 14369 2333 14460
intro 14461
gen 14462
mp 14236 14356 14463
intro 14464
dne 14465
mp 14198 2333 14466
intro 14467
gen 14468
mp 14099 14185 14469
intro 14470
dne 14471
intro 14472
mp 14055 2333 2333
intro 14474
intro 14475
mp 14057 2333 14476
intro 14477
dne 14478
mp 14055 14473 14479
intro 14480
mp 14050 2333 2333
intro 14482
intro 14483
mp 14057 2333 14484
intro 14485
dne 14486
mp 14050 14481 14487
intro 14488
mp 14058 2333 2333
intro 14490
intro 14491
mp 14060 2333 14492
intro 14493
dne 14494
mp 14058 14489 14495
intro 14496
mp 14060 2333 13015
intro 14498
dne 14499
mp 344 14497 14500
intro 14501
mp 14061 14502 2333
mp 14093 2333 14503
intro 14504
gen 14505
mp 14063 14080 14506
intro 14507
dne 14508
gen 14509
gen 14510
gen 14511
gen 14512
mp 811 14047 14513
intro 14514
= 184 142
imp 14516 89
all 14517
imp 14518 89
imp 794 14227
imp 14519 14520
all 14521
all 14522
imp 14523 89
all 14524
imp 14525 89
imp 379 14526
all 14527
= 25 17
imp 14529 89
all 14530
imp 14531 89
spec 14527 5 2333
spec 107 5 2333
mp 14532 14533 14534
intro 14535
= 184 656
imp 14537 89
all 14538
imp 14539 89
imp 14540 14520
all 14541
all 14542
imp 14543 89
all 14544
imp 14545 89
imp 519 14546
imp 14527 14547
all 14548
imp 250 746
all 14550
all 14551
imp 14552 89
all 14553
imp 14554 89
imp 2468 14555
ind 14527
= 0 258
imp 14558 89
all 14559
imp 14560 89
imp 14561 89
imp 256 14562
imp 14563 89
imp 8721 14564
imp 250 14565
all 14566
all 14567
spec 14553 0 2333
mp 14568 14569 9746
intro 14570
intro 14571
mp 14556 14557 14572
mp 379 2333 2333
= 184 658
imp 14575 89
all 14576
imp 14577 89
imp 827 630
imp 14578 14579
all 14580
all 14581
imp 14582 89
all 14583
imp 14584 89
imp 9006 89
all 14586
imp 794 89
all 14588
imp 14589 89
= 818 258
imp 14591 89
all 14592
imp 14593 89
imp 14594 89
imp 256 14595
imp 14596 89
imp 14597 89
all 14598
imp 14599 89
all 14600
spec 435 464 2333
spec 14601 142 14602
spec 14590 5 14603
imp 9075 14305
imp 888 14605
all 14606
all 14607
imp 14608 89
all 14609
imp 14610 89
* 656 464
s 14612
= 184 14613
imp 14614 89
all 14615
imp 14616 89
* 1 14613
+ 14618 17
= 5 14619
imp 14620 89
all 14621
imp 14622 89
imp 14623 89
imp 14617 14624
imp 14625 89
imp 14402 14305
imp 778 14627
all 14628
all 14629
imp 14630 89
imp 14626 14631
imp 14632 89
imp 14633 89
all 14634
imp 14103 270
imp 344 14636
all 14637
* 658 266
s 14639
= 184 14640
imp 14641 89
all 14642
imp 14643 89
* 1 14640
+ 14645 17
= 5 14646
imp 14647 89
all 14648
imp 14649 89
imp 14650 89
imp 14644 14651
imp 14652 89
= 266 820
imp 14654 89
all 14655
imp 14656 89
imp 14657 89
imp 817 14658
imp 14659 89
= 127 820
imp 14661 89
all 14662
imp 14663 89
imp 14664 89
imp 817 14665
imp 14666 89
imp 14660 14667
imp 1009 14668
all 14669
all 14670
imp 14671 89
imp 14653 14672
imp 14673 89
imp 14674 89
all 14675
imp 14676 89
imp 14103 14677
imp 14638 14678
imp 2383 14679
= 231 266
imp 14681 89
all 14682
imp 14683 89
imp 379 964
imp 344 14685
all 14686
= 5 13875
imp 14688 89
all 14689
imp 14690 89
imp 14691 89
imp 13874 14692
imp 14693 89
= 614 9068
imp 14695 89
all 14696
imp 14697 89
imp 14698 89
imp 9066 14699
imp 14700 89
= 127 9068
imp 14702 89
all 14703
imp 14704 89
imp 14705 89
imp 9066 14706
imp 14707 89
imp 14701 14708
imp 607 14709
all 14710
all 14711
imp 14712 89
imp 14694 14713
imp 14714 89
imp 14715 89
all 14716
imp 14717 89
imp 14243 14718
imp 14687 14719
imp 14684 14720
all 14721
= 785 616
imp 14723 89
all 14724
imp 14725 89
imp 14726 89
imp 613 14727
imp 14728 89
imp 14729 630
imp 607 14730
all 14731
all 14732
imp 14733 89
imp 603 14734
imp 14735 89
imp 14736 89
all 14737
imp 14738 89
imp 379 14739
imp 596 14740
imp 589 14741
all 14742
all 14743
spec 646 5 2333
spec 14744 127 14745
spec 14722 17 14746
spec 14680 1 14747
mp 459 14748 2333
= 8 614
imp 14750 89
all 14751
imp 14752 89
imp 14753 270
imp 344 14754
spec 14755 1 2333
mp 344 14756 2333
= 143 266
imp 14758 89
all 14759
imp 14760 89
= 25 464
imp 14762 89
all 14763
imp 14764 89
imp 2939 123
imp 14765 14766
spec 139 127 11768
spec 14767 464 14768
mp 463 14769 2333
mp 14761 14770 2333
mp 14243 14757 14771
intro 14772
intro 14773
gen 14774
mp 471 14749 14775
= 5467 142
imp 14777 89
all 14778
imp 14779 89
imp 8162 123
imp 9215 14781
spec 139 266 11768
spec 14782 127 14783
* 656 614
s 14785
= 7 14786
imp 14787 89
all 14788
imp 14789 89
* 1 14786
+ 14791 5
= 785 14792
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
imp 14790 14797
imp 14798 89
= 8 785
imp 14800 89
all 14801
imp 14802 89
imp 14799 14803
= 8 818
imp 14805 89
all 14806
imp 14807 89
imp 827 14808
all 14809
= 8 1290
imp 14811 89
all 14812
imp 14813 89
imp 13863 14814
all 14815
all 14816
spec 651 266 2333
spec 14817 464 14818
spec 14810 17 14819
spec 14804 1 14820
mp 9006 14821 2333
mp 14753 14784 14822
mp 14780 14823 2333
mp 463 14776 14824
imp 9098 14667
imp 1240 14826
all 14827
all 14828
imp 14829 89
all 14830
imp 14831 89
spec 14830 1 2333
= 5 464
imp 14834 89
= 760 614
imp 14836 89
all 14837
imp 14838 89
= 266 13975
imp 14840 89
all 14841
imp 14842 89
imp 14843 89
imp 13974 14844
imp 14845 89
= 142 13975
imp 14847 89
all 14848
imp 14849 89
imp 14850 89
imp 13974 14851
imp 14852 89
imp 14846 14853
imp 14839 14854
= 464 9068
imp 14856 89
all 14857
imp 14858 89
imp 14859 89
imp 9066 14860
imp 14861 89
imp 14701 14862
imp 1354 14863
all 14864
spec 14865 5 2333
spec 14855 1 14866
mp 778 14867 2333
* 398 1290
s 14869
= 7 14870
imp 14871 89
all 14872
imp 14873 89
* 1 14870
+ 14875 5
= 2097 14876
imp 14877 89
all 14878
imp 14879 89
imp 14880 89
imp 14874 14881
imp 14882 89
imp 14883 14846
imp 14839 14884
imp 9122 14701
imp 1354 14886
all 14887
spec 14888 5 2333
spec 14885 1 14889
mp 778 14890 2333
mp 9075 14891 2333
mp 14402 14868 14892
intro 14893
= 25 266
imp 14895 89
all 14896
imp 14897 89
spec 9218 464 9219
spec 9225 464 9226
mp 888 14900 2333
mp 14898 14899 14901
mp 14835 14902 2333
mp 778 14894 14903
mp 14305 2333 14904
intro 14905
* 6 785
s 14907
= 184 14908
imp 14909 89
all 14910
imp 14911 89
* 1 14908
+ 14913 17
= 142 14914
imp 14915 89
all 14916
imp 14917 89
imp 14918 89
imp 14912 14919
imp 14920 89
subst 2834 5 464 2333 2843
* 884 818
s 14923
= 7 14924
imp 14925 89
all 14926
imp 14927 89
* 1 14924
+ 14929 5
= 1290 14930
imp 14931 89
all 14932
imp 14933 89
imp 14934 89
imp 14928 14935
imp 14936 89
* 1236 785
s 14938
= 7 14939
imp 14940 89
all 14941
imp 14942 89
* 1 14939
+ 14944 5
= 142 14945
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
imp 14943 14950
imp 14951 89
= 657 14924
imp 14953 89
all 14954
imp 14955 89
+ 14929 142
= 1290 14957
imp 14958 89
all 14959
imp 14960 89
imp 14961 89
imp 14956 14962
imp 14963 89
* 1236 1290
s 14965
= 1956 14966
imp 14967 89
all 14968
imp 14969 89
* 1 14966
+ 14971 464
= 2097 14972
imp 14973 89
all 14974
imp 14975 89
imp 14976 89
imp 14970 14977
imp 14978 89
= 7 14966
imp 14980 89
all 14981
imp 14982 89
+ 14971 5
= 2097 14984
imp 14985 89
all 14986
imp 14987 89
imp 14988 89
imp 14983 14989
imp 14990 89
imp 14991 7822
imp 14979 14992
* 2201 2097
s 14994
= 184 14995
imp 14996 89
all 14997
imp 14998 89
* 1 14995
+ 15000 17
= 2701 15001
imp 15002 89
all 15003
imp 15004 89
imp 15005 89
imp 14999 15006
imp 15007 89
= 7 14995
imp 15009 89
all 15010
imp 15011 89
+ 15000 5
= 2701 15013
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
imp 15012 15018
imp 15019 89
imp 15020 119
imp 15008 15021
all 15022
* 398 2701
s 15024
= 184 15025
imp 15026 89
all 15027
imp 15028 89
* 1 15025
+ 15030 17
= 2770 15031
imp 15032 89
all 15033
imp 15034 89
imp 15035 89
imp 15029 15036
imp 15037 89
= 7 15025
imp 15039 89
all 15040
imp 15041 89
+ 15030 5
= 2770 15043
imp 15044 89
all 15045
imp 15046 89
imp 15047 89
imp 15042 15048
imp 15049 89
imp 15050 119
imp 15038 15051
all 15052
all 15053
= 3568 558
imp 15055 89
all 15056
imp 15057 89
imp 15058 89
imp 556 15059
imp 15060 89
= 3568 712
imp 15062 89
all 15063
imp 15064 89
imp 15065 89
imp 711 15066
imp 15067 89
imp 15068 119
imp 15061 15069
all 15070
all 15071
all 15072
spec 725 818 2333
spec 15073 785 15074
spec 15054 464 15075
spec 15023 127 15076
spec 14993 1 15077
mp 14964 15078 2333
mp 14937 15079 2333
subst 14952 127 1 15080 2333
intro 15081
* 6 1290
s 15083
= 184 15084
imp 15085 89
all 15086
imp 15087 89
* 1 15084
+ 15089 17
= 2097 15090
imp 15091 89
all 15092
imp 15093 89
imp 15094 89
imp 15088 15095
imp 15096 89
= 1 266
refl 464
law 15099
subst 15098 464 5 14922 15100
subst 15097 5 464 15101 2333
mp 14937 15082 15102
subst 14921 464 5 14922 15103
mp 14305 2333 15104
intro 15105
mp 14835 14906 15106
intro 15107
dne 15108
intro 15109
intro 15110
gen 15111
gen 15112
mp 14608 14833 15113
intro 15114
intro 15115
mp 14630 2333 2333
intro 15117
intro 15118
mp 14632 2333 15119
intro 15120
dne 15121
mp 14630 15116 15122
intro 15123
mp 14626 2333 2333
intro 15125
intro 15126
mp 14632 2333 15127
intro 15128
dne 15129
mp 14626 15124 15130
intro 15131
mp 14633 15132 2333
mp 14832 2333 15133
intro 15134
gen 15135
mp 14635 14825 15136
intro 15137
dne 15138
mp 14611 2333 15139
intro 15140
gen 15141
mp 14587 14604 15142
intro 15143
dne 15144
mp 14585 2333 15145
intro 15146
gen 15147
mp 14525 14574 15148
intro 15149
dne 15150
intro 15151
= 25 183
imp 15153 89
all 15154
imp 15155 89
imp 201 123
imp 15156 15157
spec 139 208 11768
spec 15158 17 15159
mp 117 15160 11863
mp 519 15161 2333
mp 379 15152 15162
intro 15163
intro 15164
gen 15165
mp 14549 14573 15166
mp 14528 14536 15167
intro 15168
intro 15169
intro 15170
gen 15171
gen 15172
gen 15173
gen 15174
mp 759 14515 15175
intro 15176
+ 566 5
= 15178 464
imp 15179 89
all 15180
imp 15181 89
imp 15182 89
imp 711 15183
imp 15184 89
+ 566 17
= 15186 464
imp 15187 89
all 15188
imp 15189 89
imp 15190 89
imp 556 15191
imp 15192 89
= 760 14613
imp 15194 89
all 15195
imp 15196 89
* 14613 1
+ 15198 127
= 15199 266
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
imp 15197 15204
imp 15205 89
= 7 14613
imp 15207 89
all 15208
imp 15209 89
+ 15198 5
= 15211 266
imp 15212 89
all 15213
imp 15214 89
imp 15215 89
imp 15210 15216
imp 15217 89
imp 15218 4480
imp 15206 15219
* 14640 1
+ 15221 17
= 15222 614
imp 15223 89
all 15224
imp 15225 89
imp 15226 89
imp 14644 15227
imp 15228 89
= 7 14640
imp 15230 89
all 15231
imp 15232 89
+ 15221 5
= 15234 614
imp 15235 89
all 15236
imp 15237 89
imp 15238 89
imp 15233 15239
imp 15240 89
imp 15241 119
imp 15229 15242
all 15243
= 682 785
imp 15245 89
all 15246
imp 15247 89
imp 15248 89
imp 681 15249
imp 15250 89
= 404 785
imp 15252 89
all 15253
imp 15254 89
imp 15255 89
imp 402 15256
imp 15257 89
imp 15258 119
imp 15251 15259
all 15260
all 15261
spec 701 142 2333
spec 15262 251 15263
spec 15244 5 15264
spec 15220 1 15265
+ 14618 5
= 266 15267
imp 15268 89
all 15269
imp 15270 89
imp 15271 89
imp 15210 15272
imp 15273 89
imp 15274 15218
* 609 1
+ 15276 5
= 15277 614
imp 15278 89
all 15279
imp 15280 89
imp 15281 89
imp 613 15282
imp 15283 89
imp 623 15284
all 15285
= 785 258
imp 15287 89
all 15288
imp 15289 89
imp 15290 89
imp 256 15291
imp 15292 89
= 418 785
imp 15294 89
all 15295
imp 15296 89
imp 15297 89
imp 256 15298
imp 15299 89
imp 15293 15300
all 15301
all 15302
spec 706 142 2333
spec 15303 127 15304
spec 15286 17 15305
spec 15275 5 15306
mp 565 15307 2333
mp 15193 15266 15308
spec 15275 1 15306
mp 719 15310 2333
mp 15185 15309 15311
intro 15312
intro 15313
gen 15314
gen 15315
gen 15316
gen 15317
gen 15318
mp 726 15177 15319
intro 15320
mp 256 2333 2333
intro 15322
intro 15323
mp 264 2333 15324
intro 15325
dne 15326
mp 256 2333 15327
mp 262 2333 2333
intro 15329
intro 15330
mp 264 2333 15331
intro 15332
dne 15333
spec 15188 1 2333
* 524 5
+ 15336 17
= 15337 1
= 1 464
refl 142
law 15340
subst 15339 142 258 2333 15341
= 15337 42
= 566 557
spec 66 252 2333
spec 15344 1 15345
refl 418
law 15347
subst 15343 417 257 15346 15348
subst 15338 258 142 15342 15349
mp 419 15335 15350
intro 15351
mp 15190 2333 15352
intro 15353
gen 15354
mp 261 15334 15355
intro 15356
dne 15357
mp 422 15328 15358
intro 15359
intro 15360
gen 15361
gen 15362
gen 15363
gen 15364
mp 707 15321 15365
intro 15366
imp 668 89
all 15368
+ 663 17
= 664 15370
= 6192 5512
= 142 127
imp 15372 15373
= 4169 13
= 464 5
imp 15375 15376
all 15377
spec 46 127 2333
spec 15378 17 15379
spec 15374 663 15380
+ 7970 142
= 15382 1
= 266 1
* 658 1
+ 15385 127
+ 7970 127
= 15386 15387
= 760 658
imp 15389 89
all 15390
imp 15391 89
= 657 884
imp 15393 89
all 15394
imp 15395 89
+ 1029 127
= 15397 266
+ 15385 142
= 15399 266
imp 15400 219
imp 15398 15401
imp 15396 15402
= 1956 1236
imp 15404 89
all 15405
imp 15406 89
+ 1358 142
= 15408 614
* 884 1
+ 15410 464
= 15411 614
imp 15412 219
imp 15409 15413
imp 15407 15414
all 15415
= 2652 2201
imp 15417 89
all 15418
imp 15419 89
+ 1957 464
= 15421 785
* 1236 1
+ 15423 17
= 15424 785
imp 15425 219
imp 15422 15426
imp 15420 15427
all 15428
all 15429
= 657 2718
imp 15431 89
all 15432
imp 15433 89
+ 2202 127
= 15435 818
* 2201 1
+ 15437 17
= 15438 818
imp 15439 219
imp 15436 15440
imp 15434 15441
all 15442
all 15443
all 15444
= 664 1290
= 667 1290
imp 15447 219
imp 15446 15448
imp 662 15449
all 15450
all 15451
all 15452
all 15453
spec 676 464 2333
spec 15454 142 15455
spec 15445 17 15456
spec 15430 127 15457
spec 15416 1 15458
spec 15403 5 15459
mp 15392 15460 2333
mp 668 15461 2333
mp 665 15462 2333
mp 123 9935 15463
= 1956 884
imp 15465 89
all 15466
imp 15467 89
= 15382 266
= 15386 266
imp 15470 379
imp 15469 15471
imp 15468 15472
= 2652 1236
imp 15474 89
all 15475
imp 15476 89
+ 1358 464
= 15478 614
+ 15410 142
= 15480 614
imp 15481 219
imp 15479 15482
imp 15477 15483
all 15484
= 4762 2201
imp 15486 89
all 15487
imp 15488 89
+ 1957 266
= 15490 785
imp 15491 15426
imp 15489 15492
all 15493
all 15494
spec 15445 127 15456
spec 15495 17 15496
spec 15485 5 15497
spec 15473 1 15498
mp 662 15499 2333
mp 665 15500 2333
mp 668 15501 2333
mp 219 15464 15502
subst 2834 5 1 15503 2843
subst 1274 1 5 15504 2566
refl 15370
law 15506
subst 15388 5 1 15505 15507
= 1 15397
refl 667
law 15510
subst 15509 667 464 2333 15511
subst 15384 667 15370 15508 15512
subst 15383 464 15370 15513 2333
mp 15371 15381 15514
mp 7821 2333 15515
intro 15516
gen 15517
mp 15369 2333 15518
intro 15519
dne 15520
mp 37 2333 15521
intro 15522
gen 15523
mp 685 2333 15524
intro 15525
dne 15526
intro 15527
mp 693 2333 2333
intro 15529
intro 15530
mp 695 2333 15531
intro 15532
dne 15533
mp 693 15528 15534
intro 15535
mp 402 2333 2333
intro 15537
intro 15538
mp 695 2333 15539
intro 15540
dne 15541
mp 402 15536 15542
intro 15543
mp 696 15544 2333
intro 15545
mp 686 2333 2333
intro 15547
intro 15548
mp 688 2333 15549
intro 15550
dne 15551
mp 686 15546 15552
intro 15553
intro 9833
intro 15555
mp 688 2333 15556
intro 15557
dne 15558
mp 681 15554 15559
intro 15560
mp 689 15561 2333
intro 15562
intro 15563
gen 15564
gen 15565
gen 15566
gen 15567
mp 702 15367 15568
intro 15569
s 15382
+ 15571 1
= 15572 15382
imp 15573 89
all 15574
imp 15575 89
spec 196 664 2333
+ 15397 1
= 15578 15382
imp 15579 89
all 15580
imp 15581 89
= 15572 15397
imp 15583 89
all 15584
imp 15585 89
+ 8333 464
s 15587
+ 15588 1
* 884 17
+ 15590 142
= 15589 15591
imp 15592 89
all 15593
imp 15594 89
+ 15591 1
= 15596 5
imp 15597 89
all 15598
imp 15599 89
= 15589 5
imp 15601 89
all 15602
imp 15603 89
imp 15600 15604
imp 15595 15605
* 1236 142
+ 15607 266
s 15608
+ 15609 1
= 15610 17
imp 15611 89
all 15612
imp 15613 89
= 15610 5
imp 15615 89
all 15616
imp 15617 89
imp 123 15618
imp 15614 15619
all 15620
s 664
spec 140 15622 2333
spec 15621 667 15623
spec 15606 664 15624
+ 7970 658
+ 15626 1
= 15627 15397
imp 15628 89
all 15629
imp 15630 89
= 15572 15626
imp 15632 89
all 15633
imp 15634 89
+ 8333 884
= 15589 15636
imp 15637 89
all 15638
imp 15639 89
+ 15636 1
= 15641 5
imp 15642 89
all 15643
imp 15644 89
imp 15645 15604
imp 15640 15646
+ 663 656
spec 15621 15648 15623
spec 15647 667 15649
+ 7970 656
+ 15651 1
= 15652 15626
imp 15653 89
all 15654
imp 15655 89
= 15572 15651
imp 15657 89
all 15658
imp 15659 89
+ 8333 658
= 15589 15661
imp 15662 89
all 15663
imp 15664 89
+ 15661 1
= 15666 5
imp 15667 89
all 15668
imp 15669 89
imp 15670 15604
imp 15665 15671
+ 663 398
spec 15621 15673 15623
spec 15672 15648 15674
= 15622 15673
= 15571 1
imp 15677 15604
spec 125 15622 2333
spec 15678 15673 15679
= 1 15651
addS 663 127
law 15682
refl 15673
law 15684
subst 15681 15673 15622 15683 15685
mp 15676 15680 15686
mp 15660 15675 15687
+ 7970 1
= 15689 7970
imp 15690 89
all 15691
imp 15692 89
+ 8333 1
= 15694 8333
imp 15695 89
all 15696
imp 15697 89
= 1956 5
imp 15699 89
all 15700
imp 15701 89
+ 8333 5
= 15666 15703
imp 15704 89
all 15705
imp 15706 89
imp 15702 15707
imp 15698 15708
+ 15607 1
= 15710 15607
imp 15711 89
all 15712
imp 15713 89
+ 15607 17
+ 15715 1
+ 15607 5
= 15716 15717
imp 15718 89
all 15719
imp 15720 89
imp 123 15721
imp 15714 15722
all 15723
+ 9395 1
= 15725 127
imp 15726 89
all 15727
imp 15728 89
+ 9395 17
+ 15730 1
= 15731 150
imp 15732 89
all 15733
imp 15734 89
imp 123 15735
imp 15729 15736
all 15737
all 15738
spec 159 663 2333
spec 15739 663 15740
spec 15724 398 15741
spec 15709 656 15742
spec 107 663 2333
mp 15693 15743 15744
mp 662 15745 2333
mp 15656 15688 15746
mp 15635 15650 15747
+ 1029 1
= 15749 15397
imp 15750 89
all 15751
imp 15752 89
= 15627 1029
imp 15754 89
all 15755
imp 15756 89
= 15641 15590
imp 15758 89
all 15759
imp 15760 89
+ 15590 1
= 15762 5
imp 15763 89
all 15764
imp 15765 89
imp 15766 15645
imp 15761 15767
+ 15607 1236
+ 15769 1
= 15770 17
imp 15771 89
all 15772
imp 15773 89
= 15770 5
imp 15775 89
all 15776
imp 15777 89
imp 123 15778
imp 15774 15779
all 15780
spec 140 15648 2333
spec 15781 666 15782
spec 15768 667 15783
* 658 183
+ 15785 1
= 15786 1029
imp 15787 89
all 15788
imp 15789 89
= 15627 15785
imp 15791 89
all 15792
imp 15793 89
* 884 398
= 15641 15795
imp 15796 89
all 15797
imp 15798 89
+ 15795 1
= 15800 5
imp 15801 89
all 15802
imp 15803 89
imp 15804 15645
imp 15799 15805
* 656 6
spec 15781 15807 15782
spec 15806 666 15808
= 15648 15807
= 15626 1
imp 15811 15645
spec 125 15648 2333
spec 15812 15807 15813
= 1 15785
mulS 656 5
law 15816
refl 15807
law 15818
subst 15815 15807 15648 15817 15819
mp 15810 15814 15820
mp 15794 15809 15821
= 15800 1358
imp 15823 89
all 15824
imp 15825 89
imp 2949 15826
imp 8332 15827
= 4762 1236
imp 15829 89
all 15830
imp 15831 89
* 1236 17
+ 15833 1
= 15834 1957
imp 15835 89
all 15836
imp 15837 89
imp 123 15838
imp 15832 15839
all 15840
= 4806 127
imp 15842 89
all 15843
imp 15844 89
* 2201 17
+ 15846 1
= 15847 163
imp 15848 89
all 15849
imp 15850 89
imp 123 15851
imp 15845 15852
all 15853
all 15854
spec 172 656 2333
spec 15855 656 15856
spec 15841 6 15857
spec 15828 1 15858
mp 8328 15859 8366
mp 201 15860 2333
mp 15790 15822 15861
mp 15757 15784 15862
= 667 667
spec 15751 17 2333
mp 15864 15865 15511
intro 15866
mp 15753 15863 15867
mp 15631 15748 15868
mp 15586 15625 15869
= 667 664
= 15397 1
imp 15872 15600
spec 125 667 2333
spec 15873 664 15874
= 1 15382
refl 664
law 15877
subst 15876 664 464 2333 15878
subst 15872 464 664 15879 2333
mp 15871 15875 15880
mp 15582 15870 15881
mp 15576 15577 15882
intro 15883
mp 201 15884 13079
intro 15885
dne 15886
intro 15887
intro 15888
intro 15889
gen 15890
gen 15891
gen 15892
gen 15893
gen 15894
gen 15895
mp 677 15570 15896
intro 15897
imp 1274 89
spec 225 1 2333
spec 224 5 15900
imp 387 379
spec 221 5 2333
spec 15902 1 15903
mp 215 15904 2333
mp 219 15901 15905
subst 1274 1 5 2333 2566
mp 119 11289 15907
mp 123 2333 15908
intro 15909
mp 15899 15906 15910
intro 15911
gen 15912
gen 15913
mp 655 15898 15914
intro 15915
+ 5 257
= 15917 142
spec 14763 257 2333
* 5 524
+ 17 15920
= 15921 1
= 25 42
spec 15 5 2333
spec 15923 257 15924
subst 15922 258 142 15342 15925
mp 15918 15919 15926
intro 15927
mp 14765 2333 15928
intro 15929
gen 15930
mp 261 15334 15931
intro 15932
dne 15933
intro 15934
gen 15935
gen 15936
gen 15937
gen 15938
mp 652 15916 15939
intro 15940
* 6 464
s 15942
* 15943 1
* 14613 17
s 15945
= 15944 15946
imp 15947 89
all 15948
imp 15949 89
imp 2274 15950
all 15951
imp 15952 89
all 15953
imp 219 468
imp 344 15955
all 15956
* 6 266
s 15958
* 15959 1
* 8993 17
s 15961
= 15960 15962
imp 15963 89
all 15964
imp 15965 89
imp 519 15966
all 15967
imp 15968 89
all 15969
imp 15970 89
imp 15957 15971
imp 459 15972
spec 538 17 2333
spec 15973 5 15974
mp 589 15975 2333
mp 596 15976 2333
+ 14618 127
= 5 15978
imp 15979 89
all 15980
imp 15981 89
imp 15982 89
imp 15197 15983
imp 15984 89
imp 794 14305
imp 778 15986
all 15987
all 15988
imp 15989 89
imp 15985 15990
imp 15991 89
imp 15992 89
all 15993
imp 15994 89
s 15336
* 523 464
+ 15997 17
* 15996 15998
+ 464 15999
= 16000 558
imp 16001 89
all 16002
imp 16003 89
imp 16004 89
imp 556 16005
imp 16006 89
* 14640 127
s 16008
* 14639 614
+ 16010 142
* 16009 16011
+ 614 16012
= 16013 616
imp 16014 89
all 16015
imp 16016 89
imp 16017 89
imp 613 16018
imp 16019 89
imp 623 16020
imp 607 16021
all 16022
all 16023
imp 16024 89
imp 16007 16025
imp 16026 89
s 417
* 251 142
+ 16029 5
* 16028 16030
+ 142 16031
spec 15993 16032 2333
= 25 523
imp 16034 89
all 16035
imp 16036 89
imp 136 9224
spec 190 5 2333
spec 16038 251 16039
= 143 523
imp 16041 89
all 16042
imp 16043 89
= 25 142
imp 16045 89
all 16046
imp 16047 89
= 128 464
imp 16049 89
all 16050
imp 16051 89
imp 2939 136
imp 16052 16053
spec 13042 127 13043
spec 16054 251 16055
mp 16048 16056 2333
+ 8893 1
= 16058 523
imp 16059 89
all 16060
imp 16061 89
= 143 8893
imp 16063 89
all 16064
imp 16065 89
* 51 464
= 2935 16067
imp 16068 89
all 16069
imp 16070 89
+ 16067 1
= 16072 5
imp 16073 89
all 16074
imp 16075 89
imp 16076 2939
imp 16071 16077
spec 11858 8461 11859
spec 16078 251 16079
= 127 8461
imp 7822 2939
spec 125 127 2333
spec 16082 8461 16083
= 1 8893
spec 56 127 2333
refl 8461
law 16087
subst 16085 8461 127 16086 16088
mp 16081 16084 16089
mp 16066 16080 16090
= 231 398
imp 16092 89
all 16093
imp 16094 89
= 231 656
imp 16096 89
all 16097
imp 16098 89
= 16072 663
imp 16100 89
all 16101
imp 16102 89
imp 2939 16103
imp 16099 16104
= 231 658
imp 16106 89
all 16107
imp 16108 89
+ 8056 1
= 16110 1029
imp 16111 89
all 16112
imp 16113 89
imp 123 16114
imp 16109 16115
all 16116
= 16110 163
imp 16118 89
all 16119
imp 16120 89
imp 123 16121
imp 589 16122
all 16123
all 16124
spec 172 51 2333
spec 16125 183 16126
spec 16117 127 16127
spec 16105 127 16128
spec 335 17 2333
mp 16095 16129 16130
mp 11779 16131 11822
mp 16062 16091 16132
mp 16044 16057 16133
mp 16037 16040 16134
mp 556 2333 16135
* 1 16030
+ 16137 142
* 16138 252
+ 16139 5
= 16032 16140
spec 16002 16138 2333
s 566
* 16143 15998
+ 464 16144
* 1 15998
+ 16146 464
* 16147 524
+ 16148 17
= 16145 16149
s 15198
* 14612 266
+ 16152 5
* 16151 16153
+ 266 16154
* 1 16153
+ 16156 266
* 16157 14613
+ 16158 5
= 16155 16159
all 16160
s 15221
* 14639 17
+ 16163 5
* 16162 16164
+ 17 16165
* 1 16164
+ 16167 17
* 16168 14640
+ 16169 5
= 16166 16170
all 16171
all 16172
spec 551 251 2333
spec 16173 142 16174
spec 16161 5 16175
spec 16150 1 16176
mp 16141 16142 16177
intro 16178
mp 16004 16136 16179
intro 16180
mp 16007 2333 16181
= 15276 16012
imp 16183 89
all 16184
imp 16185 89
* 13838 1
= 16187 5
imp 16188 89
all 16189
imp 16190 89
+ 785 5
= 16192 13875
imp 16193 89
all 16194
imp 16195 89
imp 16196 89
imp 13874 16197
imp 16198 89
imp 16191 16199
imp 13882 16200
+ 16152 127
* 15946 16202
= 184 13883
imp 16204 89
all 16205
imp 16206 89
+ 13888 17
= 818 16208
imp 16209 89
all 16210
imp 16211 89
imp 16212 89
imp 16207 16213
imp 16214 89
* 13883 1
= 16216 5
imp 16217 89
all 16218
imp 16219 89
+ 818 5
= 16221 16208
imp 16222 89
all 16223
imp 16224 89
imp 16225 89
imp 16207 16226
imp 16227 89
imp 16220 16228
imp 16215 16229
all 16230
= 184 14410
imp 16232 89
all 16233
imp 16234 89
+ 14415 17
= 1290 16236
imp 16237 89
all 16238
imp 16239 89
imp 16240 89
imp 16235 16241
imp 16242 89
* 14410 1
= 16244 5
imp 16245 89
all 16246
imp 16247 89
+ 1290 5
= 16249 16236
imp 16250 89
all 16251
imp 16252 89
imp 16253 89
imp 16235 16254
imp 16255 89
imp 16248 16256
imp 16243 16257
all 16258
all 16259
= 2097 558
imp 16261 89
all 16262
imp 16263 89
imp 16264 89
imp 556 16265
imp 16266 89
+ 2097 5
= 16268 558
imp 16269 89
all 16270
imp 16271 89
imp 16272 89
imp 556 16273
imp 16274 89
imp 570 16275
imp 16267 16276
all 16277
all 16278
all 16279
spec 584 266 2333
spec 16280 464 16281
spec 16260 5 16282
spec 16231 1 16283
spec 16201 16203 16284
mp 623 16285 2333
= 15276 16009
imp 16287 89
all 16288
imp 16289 89
* 884 614
s 16291
* 16292 142
s 16293
= 16187 16294
imp 16295 89
all 16296
imp 16297 89
* 16294 5
= 16187 16299
imp 16300 89
all 16301
imp 16302 89
imp 16298 16303
= 16216 17
imp 16305 89
all 16306
imp 16307 89
= 16216 69
imp 16309 89
all 16310
imp 16311 89
imp 16308 16312
all 16313
spec 364 15943 2333
spec 16314 15946 16315
spec 16304 16202 16316
* 6 614
s 16318
* 16319 1
= 16320 16294
imp 16321 89
all 16322
imp 16323 89
imp 3086 16324
spec 16325 5 2333
mp 607 16326 2333
mp 16290 16317 16327
mp 16186 16286 16328
intro 16329
intro 16330
gen 16331
gen 16332
mp 16024 16182 16333
intro 16334
mp 16027 16033 16335
intro 16336
mp 15995 2333 16337
intro 16338
gen 16339
mp 15954 15977 16340
intro 16341
dne 16342
intro 16343
intro 16344
intro 16345
gen 16346
gen 16347
gen 16348
gen 16349
mp 647 15941 16350
intro 16351
mp 556 2333 2333
intro 16353
intro 16354
mp 564 2333 16355
intro 16356
dne 16357
mp 556 2333 16358
mp 562 2333 2333
intro 16360
intro 16361
mp 564 2333 16362
intro 16363
dne 16364
= 11794 15978
imp 16366 89
all 16367
imp 16368 89
= 15198 17
imp 16370 89
all 16371
+ 14645 142
= 10934 16373
imp 16374 89
all 16375
imp 16376 89
* 8 14613
+ 16378 127
= 11794 16379
spec 16375 8 2333
* 18 14640
+ 16382 142
= 5512 16383
* 5 14613
+ 16385 127
= 1 614
refl 266
law 16388
subst 16387 266 16386 2333 16389
* 17 14640
+ 16391 142
+ 16392 1
= 16393 16383
* 14640 5
= 1 16395
refl 15198
law 16397
subst 16396 15198 17 2333 16398
subst 7824 17 15198 16399 7832
+ 16392 16395
= 16401 1
* 1 5617
* 5 5617
+ 1639 127
+ 16404 16405
+ 5 16406
+ 6094 16407
+ 16403 16408
+ 1 16409
= 1 16383
= 16383 1
+ 16404 1639
+ 5 16413
+ 6094 16414
+ 16403 16415
+ 1 16416
+ 16417 127
* 464 266
* 5 16419
* 17 16419
+ 16421 5276
+ 17 16422
+ 1010 16423
+ 16420 16424
+ 5 16425
+ 16426 142
= 16427 1
+ 16416 127
+ 1 16429
+ 16425 142
+ 5 16431
= 16432 8
= 16431 1
+ 16415 127
+ 16403 16435
+ 16424 142
+ 16420 16437
+ 16420 1
= 16438 16439
= 16437 1
+ 16414 127
+ 6094 16442
+ 16423 142
+ 1010 16444
= 16445 6177
= 16444 1
+ 16413 127
+ 5 16448
+ 16422 142
+ 17 16450
= 16451 25
+ 16422 1
+ 16421 6252
= 16453 16454
* 266 614
* 127 16456
+ 16457 5
+ 16458 1
+ 16457 8
= 16459 16460
all 16461
spec 23 16404 2333
spec 16462 1639 16463
spec 16455 127 16464
refl 16449
law 16466
subst 16452 16448 16406 16465 16467
+ 16423 1
+ 17 16453
= 16469 16470
+ 127 8
= 174 16472
all 16473
spec 23 5 2333
spec 16474 16413 16475
spec 16471 127 16476
subst 16447 16449 16407 16468 16477
refl 16443
law 16479
subst 16446 16442 16407 16478 16480
+ 16424 1
+ 1010 16469
= 16482 16483
+ 7159 5
+ 16485 1
+ 7159 8
= 16486 16487
all 16488
spec 23 6094 2333
spec 16489 16414 16490
spec 16484 127 16491
subst 16441 16443 16408 16481 16492
refl 16436
law 16494
subst 16440 16435 16408 16493 16495
+ 16425 1
+ 16420 16482
= 16497 16498
* 17 16456
+ 16500 5
+ 16501 1
+ 16500 8
= 16502 16503
all 16504
spec 23 16403 2333
spec 16505 16415 16506
spec 16499 127 16507
subst 16434 16436 16409 16496 16508
refl 16430
law 16510
subst 16433 16429 16409 16509 16511
+ 16426 1
+ 5 16497
= 16513 16514
spec 23 1 2333
spec 22 16416 16516
spec 16515 127 16517
subst 16428 16430 16410 16512 16518
= 16383 6192
= 16382 1
+ 5617 464
+ 51 16522
* 13 16523
+ 5 17
+ 16419 266
+ 51 16526
* 16525 16527
= 16528 1
+ 16403 6094
+ 1 16530
+ 16531 16414
+ 16420 1010
+ 5 16533
+ 16534 16423
= 16535 1
+ 16530 16414
+ 1 16537
+ 16533 16423
+ 5 16539
= 16540 8
+ 16533 1
+ 16420 6177
= 16542 16543
spec 16505 6094 16506
spec 16544 16414 16545
refl 16538
law 16547
subst 16541 16537 16416 16546 16548
+ 16534 1
+ 5 16542
= 16550 16551
spec 22 16530 16516
spec 16552 16414 16553
subst 16536 16538 16417 16549 16554
* 1 16523
* 5 16523
+ 16556 16557
* 5 16527
* 17 16527
+ 16559 16560
= 16561 1
+ 16531 16557
+ 16534 16560
= 16564 16550
= 16560 1
* 5 16522
+ 5605 16567
* 17 16526
+ 5963 16569
= 16570 1
+ 5 16567
+ 17 16569
= 16573 25
+ 16419 1
* 17 16575
+ 16421 70
= 16576 16577
* 127 8
+ 163 353
= 16579 16580
all 16581
spec 74 5 2333
spec 16582 5617 16583
spec 16578 464 16584
refl 16572
law 16586
subst 16574 16567 16413 16585 16587
+ 1 16569
= 16570 16589
refl 16568
law 16591
subst 16590 5605 5 5606 16592
subst 16571 16572 16414 16588 16593
* 17 231
+ 5963 70
= 16595 16596
spec 16582 51 16583
spec 16597 16522 16598
subst 16566 16568 16414 16594 16599
refl 16563
law 16601
subst 16565 16557 16414 16600 16602
+ 1 16560
= 16561 16604
= 16559 1
* 1 16522
+ 52 16607
* 5 16526
+ 5605 16609
= 16610 1
+ 1 16607
+ 5 16609
= 16613 8
* 5 16575
+ 16420 59
= 16615 16616
spec 74 1 2333
spec 73 5617 16618
spec 16617 464 16619
refl 16612
law 16621
subst 16614 16607 16530 16620 16622
+ 1 16609
= 16610 16624
spec 53 1 2333
refl 16608
law 16627
subst 16625 52 1 16626 16628
subst 16611 16612 16531 16623 16629
* 5 231
+ 5605 59
= 16631 16632
spec 73 51 16618
spec 16633 16522 16634
subst 16606 16608 16531 16630 16635
refl 16558
law 16637
subst 16605 16556 16531 16636 16638
subst 16562 16563 16532 16603 16639
* 16525 1
+ 59 70
= 16641 16642
spec 80 1 2333
spec 79 5 16644
spec 16643 16523 16645
subst 16529 16558 16532 16640 16646
subst 16529 16532 16417 16555 16647
* 13 14613
* 16525 14640
= 16650 16641
= 14640 1
+ 16522 51
+ 16526 51
= 16654 1
+ 51 464
+ 5617 16656
+ 16419 231
+ 51 16575
= 16658 16659
+ 16456 8
+ 16456 1
+ 5 16662
= 16661 16663
all 16664
spec 34 5617 2333
spec 16665 51 16666
spec 16660 464 16667
+ 5617 6820
+ 266 51
+ 16419 16670
= 16671 16575
spec 5453 51 5454
refl 16669
law 16674
subst 16672 6820 16656 16673 16675
+ 16526 1
+ 16419 5439
= 16677 16678
+ 16456 5
+ 16680 1
= 16681 16661
all 16682
spec 23 5617 2333
spec 16683 464 16684
spec 16679 51 16685
subst 16655 16669 16657 16676 16686
subst 16655 16657 16523 16668 16687
s 16522
= 1 16654
+ 16522 0
s 16691
+ 16526 0
s 16693
= 16694 208
add0 16522
law 16696
refl 16692
law 16698
subst 16695 16691 16522 16697 16699
addS 16522 0
law 16701
subst 16655 16692 16689 16700 16702
refl 16653
law 16704
subst 16690 16653 16689 16703 16705
= 14640 208
= 14639 1
* 6806 464
* 16656 266
= 16710 1
+ 464 5617
spec 5453 5617 5454
+ 16067 5617
+ 5485 16419
+ 1 16419
= 16715 16716
spec 56 464 2333
refl 16714
law 16719
subst 16717 16067 464 16718 16720
* 16656 1
+ 55 1111
= 16722 16723
spec 5502 142 5503
spec 16724 464 16725
subst 16711 16714 16712 16721 16726
subst 16711 16712 16522 16713 16727
= 14639 6087
= 658 1
= 1 6820
= 6820 1
+ 142 0
s 16733
= 6425 208
add0 142
law 16736
refl 16734
law 16738
subst 16735 16733 142 16737 16739
addS 142 0
law 16741
subst 16732 16734 656 16740 16742
refl 6818
law 16744
subst 16731 6818 656 16743 16745
subst 16730 6818 6806 6823 16746
refl 14612
law 16748
subst 16729 656 6806 16747 16749
subst 16708 16709 16522 16728 16750
refl 14613
law 16752
subst 16707 14612 16522 16751 16753
subst 16652 16689 16653 16706 16754
subst 16652 16653 16523 16688 16755
refl 16649
law 16757
subst 16651 14613 16523 16756 16758
= 16382 14645
spec 15923 1 15924
refl 16378
law 16762
subst 16760 8 13 16761 16763
subst 16521 16649 16524 16759 16764
subst 16521 16524 16417 16648 16765
refl 16379
law 16767
subst 16520 16378 16417 16766 16768
subst 16412 16418 16410 16519 16769
subst 16411 16379 16410 16770 16768
+ 16407 16531
+ 5276 142
+ 16421 16773
+ 17 16774
+ 16775 16534
= 16776 1
+ 6094 16406
+ 16403 16778
+ 1 16779
+ 5 16780
+ 1010 16774
+ 16420 16782
+ 5 16783
+ 17 16784
= 16785 1
+ 5 16779
+ 1 16787
+ 17 16783
+ 5 16789
= 16790 8
= 16789 1
+ 5 16778
+ 16403 16793
+ 17 16782
+ 16420 16795
= 16796 16439
+ 17 6177
+ 1010 25
= 16798 16799
+ 5 128
= 16472 16801
all 16802
spec 34 5 2333
spec 16803 6094 16804
spec 16800 16406 16805
refl 16794
law 16807
subst 16797 16793 16408 16806 16808
+ 17 16439
+ 16420 25
= 16810 16811
spec 16803 16403 16804
spec 16812 16778 16813
subst 16792 16794 16409 16809 16814
refl 16788
law 16816
subst 16791 16787 16409 16815 16817
spec 16803 1 16804
spec 32 16779 16819
subst 16786 16788 16410 16818 16820
+ 16406 16531
+ 5 16822
+ 16774 16534
+ 17 16824
= 16825 25
= 16824 1
+ 6094 16405
+ 16403 16828
+ 1 16829
+ 16404 16830
+ 1010 16773
+ 16420 16832
+ 5 16833
+ 16421 16834
= 16835 1
+ 16404 16829
+ 1 16837
+ 16421 16833
+ 5 16839
= 16840 8
= 16839 1
+ 16404 16828
+ 16403 16843
+ 16421 16832
+ 16420 16845
= 16846 16439
+ 16421 6177
+ 16421 1
+ 1010 16849
= 16848 16850
+ 16457 1
+ 5 16852
= 16460 16853
all 16854
spec 34 16404 2333
spec 16855 6094 16856
spec 16851 16405 16857
refl 16844
law 16859
subst 16847 16843 16778 16858 16860
+ 16421 16439
+ 16420 16849
= 16862 16863
spec 16855 16403 16856
spec 16864 16828 16865
subst 16842 16844 16779 16861 16866
refl 16838
law 16868
subst 16841 16837 16779 16867 16869
+ 16421 8
+ 5 16849
= 16871 16872
spec 16855 1 16856
spec 16873 16829 16874
subst 16836 16838 16780 16870 16875
+ 16405 16531
+ 16404 16877
+ 16773 16534
+ 16421 16879
= 16880 16849
= 16879 1
+ 16403 6137
+ 1 16883
+ 1639 16884
+ 16420 6139
+ 5 16886
+ 5276 16887
= 16888 1
+ 1639 16883
+ 1 16890
+ 5276 16886
+ 5 16892
= 16893 8
= 16892 1
+ 1639 6137
+ 16403 16896
+ 5276 6139
+ 16420 16898
= 16899 16439
+ 5276 6177
+ 1010 6252
= 16901 16902
+ 5430 8
+ 5 5463
= 16904 16905
all 16906
spec 34 1639 2333
spec 16907 6094 16908
spec 16903 127 16909
refl 16897
law 16911
subst 16900 16896 16828 16910 16912
+ 5276 16439
+ 16420 6252
= 16914 16915
spec 16907 16403 16908
spec 16916 6137 16917
subst 16895 16897 16829 16913 16918
refl 16891
law 16920
subst 16894 16890 16829 16919 16921
+ 5276 8
+ 5 6252
= 16923 16924
spec 16907 1 16908
spec 16925 16883 16926
subst 16889 16891 16830 16922 16927
+ 127 16531
+ 1639 16929
+ 142 16534
+ 5276 16931
= 16932 6252
= 16931 1
+ 127 16530
+ 1 16935
+ 142 16533
+ 5 16937
= 16938 8
= 16937 1
+ 16403 6191
+ 142 1010
+ 16420 16942
= 16943 16439
refl 16941
law 16945
subst 16944 6191 6137 6195 16946
+ 142 16439
+ 16420 143
= 16948 16949
spec 11941 16403 11942
spec 16950 6094 16951
subst 16940 16941 16883 16947 16952
refl 16936
law 16954
subst 16939 16935 16883 16953 16955
spec 11941 1 11942
spec 6813 16530 16957
subst 16934 16936 16884 16956 16958
refl 16930
law 16960
subst 16933 16929 16884 16959 16961
+ 16773 1
+ 5276 143
= 16963 16964
+ 5430 5
+ 16966 1
= 16967 16904
all 16968
spec 23 1639 2333
spec 16969 127 16970
spec 16965 16531 16971
subst 16882 16930 16885 16962 16972
subst 16882 16885 16830 16928 16973
refl 16878
law 16975
subst 16881 16877 16830 16974 16976
+ 16774 1
+ 16421 16963
= 16978 16979
spec 16462 16405 16463
spec 16980 16531 16981
subst 16827 16878 16831 16977 16982
subst 16827 16831 16780 16876 16983
refl 16823
law 16985
subst 16826 16822 16780 16984 16986
+ 16775 1
+ 17 16978
= 16988 16989
spec 16474 16406 16475
spec 16990 16531 16991
subst 16777 16823 16781 16987 16992
subst 16777 16781 16410 16821 16993
+ 16407 15198
+ 16775 16395
= 16996 16988
= 16395 1
* 16523 1
* 16527 5
= 17000 1
* 16522 1
+ 55 17002
* 16526 5
+ 232 17004
= 17005 1
+ 1 17002
+ 5 17004
= 17008 8
= 17004 1
* 5617 1
+ 17011 1111
* 16419 5
+ 17013 1056
= 17014 1
+ 16403 1111
+ 16420 1056
= 17017 16439
refl 17016
law 17019
subst 17018 1111 6094 6105 17020
+ 1 1056
= 17014 17022
= 17013 1
* 142 6094
* 464 1010
= 17026 1
* 3247 464
* 1639 1
* 5 1111
= 17029 17030
spec 85 142 6099
spec 17031 464 17032
* 2172 464
* 1109 266
= 17035 6087
= 1111 6094
spec 66 142 2333
spec 17037 1 17038
refl 17034
law 17040
subst 17036 2172 3247 17039 17041
= 1 17035
all 6112
spec 86 142 2333
spec 17044 1 17045
spec 6725 464 17046
subst 17043 17034 17025 17047 17041
subst 17027 17034 17028 17042 17048
subst 17027 17028 16403 17033 17049
* 142 1111
* 464 1056
= 17052 1111
refl 17051
law 17054
subst 17053 1111 6094 6105 17055
* 16419 1
* 464 1058
= 17057 17058
spec 17044 464 17045
spec 17059 1 17060
subst 17024 17051 17025 17056 17061
subst 17024 17025 16403 17050 17062
refl 17012
law 17064
subst 17023 17011 16403 17063 17065
subst 17015 17016 16530 17021 17066
* 16526 1
+ 17057 1058
= 17068 17069
* 16680 1
* 16456 1
+ 17072 59
= 17071 17073
all 17074
spec 80 5617 2333
spec 17075 464 17076
spec 17070 1 17077
subst 17010 17012 16530 17067 17078
refl 17007
law 17080
subst 17009 17002 16530 17079 17081
+ 1 17004
= 17005 17083
spec 56 1 2333
refl 17003
law 17086
subst 17084 55 1 17085 17087
subst 17006 17007 16531 17082 17088
* 16527 1
+ 55 17068
= 17090 17091
spec 5502 16522 5503
spec 17092 1 17093
subst 17001 17003 16531 17089 17094
= 16395 64
subst 17096 14613 16523 16756 16398
subst 16998 16999 16531 17095 17097
refl 16995
law 17099
subst 16997 15198 16531 17098 17100
+ 1 16395
= 16401 17102
= 16392 1
= 16392 6192
= 16391 1
= 16391 70
refl 16385
law 17108
subst 17107 14613 16523 16756 17109
subst 17106 16557 16414 16600 17110
refl 16386
law 17112
subst 17105 16385 16414 17111 17113
subst 17104 16442 16407 16478 17114
+ 16386 15198
refl 17116
law 17117
subst 17103 16386 16407 17115 17118
subst 16402 16995 16772 17101 17119
subst 16402 16772 16410 16994 17120
subst 16402 16410 16379 16771 17121
subst 16394 15198 17 16400 17122
subst 16384 16386 266 16390 17123
mp 16380 16381 17124
intro 17125
mp 16377 2333 17126
intro 17127
gen 17128
mp 16372 2333 17129
intro 17130
dne 17131
mp 16369 2333 17132
intro 17133
gen 17134
mp 561 16365 17135
intro 17136
dne 17137
mp 575 16359 17138
intro 17139
intro 17140
intro 17141
gen 17142
gen 17143
gen 17144
gen 17145
gen 17146
mp 585 16352 17147
intro 17148
+ 6421 17
* 761 17150
+ 127 17151
= 17152 1
* 1 3237
* 1 1908
* 127 127
* 17 17156
* 1 17157
+ 17 1908
+ 5 17159
+ 17158 17160
+ 17155 17161
+ 17154 17162
+ 64 17163
* 5 17150
+ 17165 127
* 17166 656
+ 17167 17
= 1 17168
= 17168 1
+ 17158 17159
+ 17155 17171
+ 17154 17172
+ 64 17173
+ 17174 5
* 5 1906
* 5 6025
* 142 142
* 127 17178
* 5 17179
+ 127 6025
+ 17180 17181
+ 17177 17182
+ 17176 17183
+ 5616 17184
+ 17185 17
= 17186 1
+ 17173 5
+ 64 17188
+ 17184 17
+ 5616 17190
+ 5616 1
= 17191 17192
= 17190 1
+ 17172 5
+ 17154 17195
+ 17183 17
+ 17176 17197
+ 17176 1
= 17198 17199
= 17197 1
+ 17171 5
+ 17155 17202
+ 17182 17
+ 17177 17204
+ 17177 1
= 17205 17206
= 17204 1
+ 17159 5
+ 17158 17209
+ 17181 17
+ 17180 17211
+ 17180 1
= 17212 17213
= 17211 1
+ 5 1908
+ 17 17216
+ 127 25
+ 17 128
= 17218 17219
spec 6814 5 6815
spec 17220 1908 17221
+ 1908 5
+ 17 17223
+ 6025 17
+ 127 17225
= 17226 128
spec 6075 5 6076
refl 17224
law 17229
subst 17227 17223 17216 17228 17230
+ 17181 1
+ 127 6073
= 17232 17233
spec 6833 1908 6834
spec 17234 5 17235
subst 17215 17224 17217 17231 17236
subst 17215 17217 17160 17222 17237
refl 17210
law 17239
subst 17214 17209 17160 17238 17240
+ 17182 1
+ 17180 17232
= 17242 17243
* 464 464
* 142 17245
* 17 17246
+ 17247 5
+ 17248 1
+ 17247 8
= 17249 17250
all 17251
spec 23 17158 2333
spec 17252 17159 17253
spec 17244 5 17254
subst 17208 17210 17161 17241 17255
refl 17203
law 17257
subst 17207 17202 17161 17256 17258
+ 17183 1
+ 17177 17242
= 17260 17261
* 17 5617
+ 17263 5
+ 17264 1
+ 17263 8
= 17265 17266
all 17267
spec 23 17155 2333
spec 17268 17171 17269
spec 17262 5 17270
subst 17201 17203 17162 17259 17271
refl 17196
law 17273
subst 17200 17195 17162 17272 17274
+ 17184 1
+ 17176 17260
= 17276 17277
* 17 1674
+ 17279 5
+ 17280 1
+ 17279 8
= 17281 17282
all 17283
spec 23 17154 2333
spec 17284 17172 17285
spec 17278 5 17286
subst 17194 17196 17163 17275 17287
refl 17189
law 17289
subst 17193 17188 17163 17288 17290
+ 17185 1
+ 5616 17276
= 17292 17293
+ 17223 1
+ 1908 8
= 17295 17296
all 17297
spec 23 64 2333
spec 17298 17173 17299
spec 17294 5 17300
subst 17187 17189 17164 17291 17301
= 17168 42
= 17167 1
+ 17155 17
+ 64 17305
* 17306 5478
+ 17177 127
+ 5616 17308
* 17309 6806
= 17310 1
+ 64 17154
+ 17312 17172
+ 5616 17176
+ 17314 1
+ 5616 17199
= 17315 17316
spec 17298 17154 17299
spec 17317 17172 17318
* 64 5478
* 17305 5478
+ 17320 17321
* 5616 6806
* 17308 6806
+ 17323 17324
= 17325 1
+ 17312 17321
+ 17314 17324
= 17328 17315
= 17324 1
+ 17155 17158
+ 17331 17159
+ 17177 17180
+ 17333 1
+ 17177 17213
= 17334 17335
spec 17268 17158 17269
spec 17336 17159 17337
* 17155 5478
* 17 5478
+ 17339 17340
* 17177 6806
* 127 6806
+ 17342 17343
= 17344 1
+ 17331 17340
+ 17333 17343
= 17347 17334
= 17343 1
+ 5963 1908
* 127 51
+ 17351 6025
= 17352 6074
spec 53 17 2333
refl 17350
law 17355
subst 17353 5963 17 17354 17356
* 127 231
+ 17351 353
= 17358 17359
spec 6184 51 6185
spec 17360 127 17361
subst 17349 17350 17159 17357 17362
refl 17346
law 17364
subst 17348 17340 17159 17363 17365
+ 1 17343
= 17344 17367
= 17342 1
* 17155 51
* 17155 127
+ 17370 17371
* 17177 51
* 17177 142
+ 17373 17374
= 17375 1
+ 17155 17371
+ 17177 17374
= 17378 17206
= 17374 1
* 1908 127
* 1 17381
* 6025 142
* 5 17383
= 17384 59
* 6025 1
* 127 2172
= 17386 17387
spec 6167 127 6168
spec 17388 127 17389
refl 17382
law 17391
subst 17385 17381 17157 17390 17392
* 17177 1
* 5 17386
= 17394 17395
spec 85 1908 6099
spec 17396 127 17397
subst 17380 17382 17158 17393 17398
refl 17377
law 17400
subst 17379 17371 17158 17399 17401
+ 1 17374
= 17375 17403
spec 53 17155 2333
refl 17372
law 17406
subst 17404 17370 17155 17405 17407
subst 17376 17377 17331 17402 17408
* 17177 231
+ 17373 17394
= 17410 17411
* 17263 8
* 17263 5
* 17263 1
+ 17414 17415
= 17413 17416
all 17417
spec 74 17155 2333
spec 17418 51 17419
spec 17412 127 17420
subst 17369 17372 17331 17409 17421
refl 17341
law 17423
subst 17368 17339 17331 17422 17424
subst 17345 17346 17332 17366 17425
* 17308 1
+ 17394 353
= 17427 17428
* 17264 1
+ 17415 59
= 17430 17431
all 17432
spec 80 17155 2333
spec 17433 17 17434
spec 17429 5478 17435
subst 17330 17341 17332 17426 17436
subst 17330 17332 17172 17338 17437
refl 17327
law 17439
subst 17329 17321 17172 17438 17440
+ 1 17324
= 17325 17442
= 17323 1
* 64 51
* 64 127
+ 17445 17446
* 5616 51
* 5616 142
+ 17448 17449
= 17450 1
+ 64 17446
+ 5616 17449
= 17453 17192
* 5616 1
* 5 70
= 17455 17456
spec 85 5 6099
spec 17457 127 17458
refl 17452
law 17460
subst 17454 17446 17154 17459 17461
+ 1 17449
= 17450 17463
spec 53 64 2333
refl 17447
law 17466
subst 17464 17445 64 17465 17467
subst 17451 17452 17312 17462 17468
* 5616 231
+ 17448 17455
= 17470 17471
* 1908 8
* 1908 5
+ 17474 6226
= 17473 17475
all 17476
spec 74 64 2333
spec 17477 51 17478
spec 17472 127 17479
subst 17444 17447 17312 17469 17480
refl 17322
law 17482
subst 17443 17320 17312 17481 17483
subst 17326 17327 17313 17441 17484
* 17309 1
+ 17455 17427
= 17486 17487
* 17223 1
+ 6226 59
= 17489 17490
all 17491
spec 80 64 2333
spec 17492 17305 17493
spec 17488 5478 17494
subst 17311 17322 17313 17485 17495
subst 17311 17313 17174 17319 17496
* 17306 398
* 17309 656
= 17499 17486
= 656 1
= 1 6818
= 6818 1
= 16734 208
refl 5521
law 17505
subst 17504 4577 127 4579 17506
addS 127 0
law 17508
subst 17503 5521 398 17507 17509
refl 5516
law 17511
subst 17502 5516 398 17510 17512
subst 17501 5516 5478 11960 17513
refl 17498
law 17515
subst 17500 398 5478 17514 17516
* 1 656
= 17167 17518
= 17166 1
+ 64 17155
+ 17521 17
+ 5616 17177
+ 17523 1
+ 5616 17206
= 17524 17525
spec 17298 17155 17299
spec 17526 17 17527
= 17166 5512
= 17165 1
* 1 17216
* 5 25
+ 5616 59
= 17532 17533
spec 73 5 16618
spec 17534 1908 17535
= 17165 59
= 17150 1
= 17150 42
spec 3248 17 3249
refl 541
law 17541
subst 17539 448 1908 17540 17542
subst 17538 17223 17216 17228 17543
refl 544
law 17545
subst 17537 541 17216 17544 17546
subst 17530 17531 17521 17536 17547
refl 545
law 17549
subst 17529 544 17521 17548 17550
subst 17520 17522 17306 17528 17551
refl 546
law 17553
subst 17519 545 17306 17552 17554
subst 17304 17498 17307 17517 17555
subst 17304 17307 17174 17497 17556
refl 547
law 17558
subst 17303 546 17174 17557 17559
subst 17170 17175 17164 17302 17560
subst 17169 547 17164 17561 17559
+ 17158 17216
+ 17155 17563
+ 17154 17564
+ 64 17565
+ 17 17566
+ 17 6025
+ 17180 17568
+ 17177 17569
+ 17176 17570
+ 5616 17571
+ 127 17572
= 17573 1
+ 17 17565
+ 64 17575
+ 127 17571
+ 5616 17577
= 17578 17192
= 17577 1
+ 17 17564
+ 17154 17581
+ 127 17570
+ 17176 17583
= 17584 17199
= 17583 1
+ 17 17563
+ 17155 17587
+ 127 17569
+ 17177 17589
= 17590 17206
= 17589 1
+ 17158 17217
+ 127 17568
+ 17180 17594
= 17595 17213
refl 17593
law 17597
subst 17596 17217 17160 17222 17598
+ 127 17213
+ 17180 128
= 17600 17601
spec 6814 17158 6815
spec 17602 17216 17603
subst 17592 17593 17161 17599 17604
refl 17588
law 17606
subst 17591 17587 17161 17605 17607
+ 127 17206
+ 17177 128
= 17609 17610
spec 6814 17155 6815
spec 17611 17563 17612
subst 17586 17588 17162 17608 17613
refl 17582
law 17615
subst 17585 17581 17162 17614 17616
+ 127 17199
+ 17176 128
= 17618 17619
spec 6814 17154 6815
spec 17620 17564 17621
subst 17580 17582 17163 17617 17622
refl 17576
law 17624
subst 17579 17575 17163 17623 17625
+ 127 17192
+ 5616 128
= 17627 17628
spec 6814 64 6815
spec 17629 17565 17630
subst 17574 17576 17164 17626 17631
= 17152 128
= 17151 1
+ 1 1768
+ 51 17635
* 17636 17216
+ 5 6711
+ 51 17638
* 17639 17568
= 17640 1
+ 17154 17331
+ 64 17642
+ 17216 17643
+ 17176 17333
+ 5616 17645
+ 17568 17646
= 17647 1
+ 17158 1908
+ 17155 17649
+ 17154 17650
+ 64 17651
+ 5 17652
+ 17180 6025
+ 17177 17654
+ 17176 17655
+ 5616 17656
+ 17 17657
= 17658 1
+ 5 17651
+ 64 17660
+ 17 17656
+ 5616 17662
= 17663 17192
= 17662 1
+ 5 17650
+ 17154 17666
+ 17 17655
+ 17176 17668
= 17669 17199
= 17668 1
+ 5 17649
+ 17155 17672
+ 17 17654
+ 17177 17674
= 17675 17206
+ 17 17213
+ 17180 25
= 17677 17678
spec 16803 17158 16804
spec 17679 1908 17680
refl 17673
law 17682
subst 17676 17672 17563 17681 17683
+ 17 17206
+ 17177 25
= 17685 17686
spec 16803 17155 16804
spec 17687 17649 17688
subst 17671 17673 17564 17684 17689
refl 17667
law 17691
subst 17670 17666 17564 17690 17692
+ 17 17199
+ 17176 25
= 17694 17695
spec 16803 17154 16804
spec 17696 17650 17697
subst 17665 17667 17565 17693 17698
refl 17661
law 17700
subst 17664 17660 17565 17699 17701
+ 17 17192
+ 5616 25
= 17703 17704
spec 16803 64 16804
spec 17705 17651 17706
subst 17659 17661 17566 17702 17707
+ 1908 17643
+ 5 17709
+ 6025 17646
+ 17 17711
= 17712 25
= 17711 1
+ 1908 17642
+ 64 17715
+ 6025 17645
+ 5616 17717
= 17718 17192
= 17717 1
+ 1908 17331
+ 17154 17721
+ 6025 17333
+ 17176 17723
= 17724 17199
= 17723 1
+ 1908 17158
+ 17155 17727
+ 6025 17180
+ 17177 17729
= 17730 17206
spec 6075 17158 6076
refl 17728
law 17733
subst 17731 17727 17649 17732 17734
+ 6025 17206
+ 17177 6073
= 17736 17737
+ 5617 8
+ 5617 1
+ 5 17740
= 17739 17741
all 17742
spec 34 1908 2333
spec 17743 17155 17744
spec 17738 17158 17745
subst 17726 17728 17650 17735 17746
refl 17722
law 17748
subst 17725 17721 17650 17747 17749
+ 6025 17199
+ 17176 6073
= 17751 17752
spec 17743 17154 17744
spec 17753 17331 17754
subst 17720 17722 17651 17750 17755
refl 17716
law 17757
subst 17719 17715 17651 17756 17758
+ 6025 17192
+ 5616 6073
= 17760 17761
spec 17743 64 17744
spec 17762 17642 17763
subst 17714 17716 17652 17759 17764
refl 17710
law 17766
subst 17713 17709 17652 17765 17767
+ 17568 1
+ 17 6073
= 17769 17770
spec 16474 1908 16475
spec 17771 17643 17772
subst 17648 17710 17653 17768 17773
subst 17648 17653 17566 17708 17774
* 51 17216
* 17635 17216
+ 17776 17777
* 51 17568
* 17638 17568
+ 17779 17780
= 17781 1
+ 17216 17777
+ 17568 17780
= 17784 17769
= 17780 1
+ 17154 17158
+ 17521 17787
+ 17176 17180
+ 17523 17789
= 17790 1
+ 17155 17787
+ 64 17792
+ 17177 17789
+ 5616 17794
= 17795 17192
+ 17177 17199
+ 17176 17206
= 17797 17798
+ 17263 1
+ 5 17800
= 17266 17801
all 17802
spec 34 17155 2333
spec 17803 17154 17804
spec 17799 17158 17805
refl 17793
law 17807
subst 17796 17792 17642 17806 17808
spec 17526 17787 17527
subst 17791 17793 17643 17809 17810
* 1768 17216
+ 17531 17812
* 5 17568
* 6711 17568
+ 17814 17815
= 17816 1
+ 17521 17812
+ 17523 17815
= 17819 17524
= 17815 1
* 1768 5
* 1768 1908
+ 17822 17823
* 6711 17
* 6711 6025
+ 17825 17826
= 17827 1
+ 17154 17823
+ 17176 17826
= 17830 17199
= 17826 1
* 127 1908
* 1 17833
* 142 6025
* 5 17835
= 17836 59
= 17835 1
* 448 127
* 6421 142
= 17840 3247
refl 17839
law 17842
subst 17841 448 1908 17540 17843
= 1 17840
* 6421 1
* 142 353
= 17846 17847
spec 6726 17 6727
spec 17848 127 17849
subst 17845 17839 17833 17850 17843
subst 17838 17839 17381 17844 17851
subst 17838 17381 17157 17390 17852
refl 17834
law 17854
subst 17837 17833 17157 17853 17855
spec 6714 1908 6715
subst 17832 17834 17158 17856 17857
refl 17829
law 17859
subst 17831 17823 17158 17858 17860
+ 1 17826
= 17827 17862
= 17825 1
* 1 163
* 5 161
= 17866 59
refl 17865
law 17868
subst 17867 163 3237 3250 17869
spec 6714 5 6715
subst 17864 17865 17154 17870 17871
refl 17824
law 17873
subst 17863 17822 17154 17872 17874
subst 17828 17829 17787 17861 17875
* 6711 25
+ 17825 6712
= 17877 17878
* 5961 8
* 5961 5
* 5961 1
+ 17881 17882
= 17880 17883
all 17884
spec 74 1768 2333
spec 17885 5 17886
spec 17879 1908 17887
subst 17821 17824 17787 17876 17888
refl 17818
law 17890
subst 17820 17812 17787 17889 17891
+ 1 17815
= 17816 17893
refl 17813
law 17895
subst 17894 17531 17521 17536 17896
subst 17817 17818 17788 17892 17897
* 17638 1
+ 59 6712
= 17899 17900
spec 79 1768 16644
spec 17901 17216 17902
subst 17786 17813 17788 17898 17903
subst 17786 17788 17643 17811 17904
refl 17783
law 17906
subst 17785 17777 17643 17905 17907
+ 1 17780
= 17781 17909
= 17779 1
* 51 1908
+ 232 17912
* 51 6025
+ 8056 17914
= 17915 1
+ 5 17912
+ 17 17914
= 17918 25
spec 56 1908 2333
refl 17917
law 17921
subst 17919 17912 1908 17920 17922
+ 1 17914
= 17915 17924
spec 56 5 2333
refl 17913
law 17927
subst 17925 232 5 17926 17928
subst 17916 17917 17216 17923 17929
* 51 25
+ 8056 55
= 17931 17932
* 51 8
+ 232 55
= 17934 17935
all 17936
spec 74 51 2333
spec 17937 5 17938
spec 17933 1908 17939
subst 17911 17913 17216 17930 17940
refl 17778
law 17942
subst 17910 17776 17216 17941 17943
subst 17782 17783 17644 17908 17944
* 17639 1
+ 55 17899
= 17946 17947
spec 5502 17635 5503
spec 17948 17216 17949
subst 17641 17778 17644 17945 17950
subst 17641 17644 17566 17775 17951
* 17636 541
* 17639 17150
= 17954 17946
refl 17953
law 17956
subst 17955 541 17216 17544 17957
* 1 17150
= 17151 17959
= 761 1
+ 17635 51
+ 17638 51
= 17963 1
+ 51 1768
+ 1 17965
+ 5 231
+ 51 8
= 17967 17968
spec 34 1 2333
spec 33 51 17970
spec 17969 1768 17971
+ 1768 51
+ 1 17973
+ 6711 51
+ 5 17975
= 17976 8
+ 6711 1
+ 1 6711
= 17978 17979
spec 15 1768 2333
spec 17980 51 17981
refl 17974
law 17983
subst 17977 17973 17965 17982 17984
+ 17638 1
+ 5 17978
= 17986 17987
spec 22 1768 16516
spec 17988 51 17989
subst 17964 17974 17966 17985 17990
subst 17964 17966 17636 17972 17991
s 17635
= 1 17963
+ 17635 0
s 17995
+ 17638 0
s 17997
= 17998 208
add0 17635
law 18000
refl 17996
law 18002
subst 17999 17995 17635 18001 18003
addS 17635 0
law 18005
subst 17964 17996 17993 18004 18006
refl 17962
law 18008
subst 17994 17962 17993 18007 18009
= 761 208
= 663 1
* 6806 5
= 18013 1
+ 232 2170
= 18015 1
+ 1 353
+ 5 2170
= 18018 8
refl 18017
law 18020
subst 18019 353 1768 6718 18021
+ 1 2170
= 18015 18023
refl 5496
law 18025
subst 18024 55 1 17085 18026
subst 18016 18017 17635 18022 18027
* 6806 1
+ 55 2172
= 18029 18030
spec 5502 127 5503
spec 18031 1 18032
subst 18014 5496 17635 18028 18033
= 663 64
refl 403
law 18036
subst 18035 398 5478 17514 18037
subst 18012 5495 17635 18034 18038
refl 540
law 18040
subst 18011 403 17635 18039 18041
subst 17961 17993 17962 18010 18042
subst 17961 17962 17636 17992 18043
refl 542
law 18045
subst 17960 540 17636 18044 18046
subst 17634 17953 17637 17958 18047
subst 17634 17637 17566 17952 18048
refl 543
law 18050
subst 17633 542 17566 18049 18051
subst 17153 17567 17164 17632 18052
subst 17153 17164 547 17562 18053
gen 18054
gen 18055
gen 18056
gen 18057
mp 552 17149 18058
intro 18059
imp 519 15950
all 18061
imp 18062 89
all 18063
imp 18064 89
imp 219 18065
all 18066
spec 18066 1 2333
mp 107 18068 12985
intro 18069
imp 402 15950
all 18071
imp 18072 89
all 18073
imp 18074 89
imp 479 18075
imp 18066 18076
all 18077
= 7 0
imp 18079 89
all 18080
imp 18081 89
imp 18082 530
all 18083
imp 18084 89
all 18085
imp 18086 89
imp 112 18087
ind 18066
* 6 127
s 18090
* 18091 1
* 252 0
s 18093
= 18092 18094
imp 18095 89
all 18096
imp 18097 89
imp 18082 18098
all 18099
spec 18085 0 2333
imp 112 201
imp 250 18102
spec 2952 0 2953
spec 18103 1 18104
mp 18082 18105 2333
mp 112 18106 2984
mp 195 2934 18107
intro 18108
dne 18109
intro 18110
gen 18111
mp 18100 18101 18112
intro 18113
intro 18114
mp 18088 18089 18115
spec 15158 5 15159
mp 117 18117 11863
mp 479 18118 2333
mp 219 2333 18119
* 14640 17
s 18121
= 15960 18122
imp 18123 89
all 18124
imp 18125 89
imp 9802 18126
all 18127
imp 18128 89
all 18129
imp 18130 89
* 484 5
= 18132 16151
imp 18133 89
all 18134
imp 18135 89
imp 18136 89
all 18137
= 128 127
imp 18139 89
all 18140
imp 18141 89
* 609 5
= 18143 16162
imp 18144 89
all 18145
imp 18146 89
imp 18147 89
all 18148
imp 18149 89
imp 2274 18150
imp 11779 18151
imp 14638 18152
imp 2383 18153
imp 14243 964
imp 344 18155
all 18156
* 780 5
s 16187
= 18158 18159
imp 18160 89
all 18161
imp 18162 89
imp 18163 89
all 18164
imp 18165 89
imp 479 18166
imp 14765 18167
imp 18157 18168
imp 14684 18169
all 18170
= 231 614
imp 18172 89
all 18173
imp 18174 89
imp 463 856
imp 344 18176
all 18177
* 813 5
* 13957 1
s 18180
= 18179 18181
imp 18182 89
all 18183
imp 18184 89
imp 18185 89
all 18186
imp 18187 89
imp 479 18188
imp 475 18189
imp 18178 18190
imp 18175 18191
all 18192
all 18193
spec 500 127 2333
spec 18194 17 18195
spec 18171 17 18196
spec 18154 5 18197
mp 459 18198 2333
mp 471 18199 2333
spec 107 17 2333
mp 18142 18200 18201
mp 835 18202 2333
* 16292 17
s 18204
= 16320 18205
imp 18206 89
all 18207
imp 18208 89
imp 9817 18209
all 18210
imp 18211 89
all 18212
imp 18213 89
= 7 884
imp 18215 89
all 18216
imp 18217 89
* 14908 1
* 14939 17
s 18220
= 18219 18221
imp 18222 89
all 18223
imp 18224 89
imp 18218 18225
all 18226
imp 18227 89
all 18228
imp 18229 89
* 142 18205
+ 18231 17
* 16292 18232
s 18233
= 16320 18234
imp 18235 89
all 18236
imp 18237 89
imp 9817 18238
all 18239
* 17 16151
+ 18241 1
spec 18228 18242 2333
* 813 1
= 18244 5
imp 18245 89
all 18246
imp 18247 89
s 16395
* 16009 18249
* 127 18249
+ 18251 5
* 14640 18252
s 18253
= 1 18234
* 16292 1
s 18256
* 142 18257
+ 18258 1
* 16292 18259
s 18260
* 16294 18257
= 18261 18262
* 14939 1
s 18264
* 5 18265
+ 18266 1
* 14939 18267
s 18268
* 14939 5
s 18270
* 18271 18265
= 18269 18272
all 18273
spec 511 14640 2333
spec 18274 127 18275
spec 18263 5 18276
refl 18254
law 18278
subst 18255 18254 18250 18277 18279
= 1 142
imp 18281 89
* 16294 18205
= 16320 18283
imp 18284 89
all 18285
imp 18286 89
* 14939 464
s 18288
= 18244 18289
imp 18290 89
all 18291
imp 18292 89
* 18289 5
= 18244 18294
imp 18295 89
all 18296
imp 18297 89
imp 18293 18298
= 16244 17
imp 18300 89
all 18301
imp 18302 89
= 16244 69
imp 18304 89
all 18305
imp 18306 89
imp 18303 18307
all 18308
* 208 266
s 18310
spec 364 18311 2333
spec 18309 16009 18312
spec 18299 18249 18313
= 18219 18289
imp 18315 89
all 18316
imp 18317 89
imp 3086 18318
spec 18319 1 2333
spec 224 142 15900
spec 367 1 2333
spec 366 142 18322
mp 9817 18323 2333
mp 14103 18321 18324
mp 18282 18325 2333
mp 3029 18320 18326
mp 16324 18314 18327
mp 18287 2333 18328
intro 18329
* 14939 127
s 18331
* 18289 18332
= 18219 18333
imp 18334 89
all 18335
imp 18336 89
subst 1274 1 142 2333 2566
* 884 785
s 18339
* 18340 1
= 18341 5
imp 18342 89
all 18343
imp 18344 89
* 18249 16009
= 1 18283
* 16294 1
* 1 16294
= 18348 18349
spec 66 16009 2333
spec 18350 18249 18351
refl 18250
law 18353
subst 18347 18250 18346 18352 18354
* 13927 1
= 18356 18205
imp 18357 89
all 18358
imp 18359 89
= 18341 18332
imp 18361 89
all 18362
imp 18363 89
* 18332 5
= 18341 18365
imp 18366 89
all 18367
imp 18368 89
imp 18364 18369
* 1236 818
s 18371
* 18372 1
= 18373 17
imp 18374 89
all 18375
imp 18376 89
= 18373 69
imp 18378 89
all 18379
imp 18380 89
imp 18377 18381
all 18382
spec 364 13898 2333
spec 18383 18249 18384
spec 18370 16009 18385
* 13898 17
= 18387 18249
spec 18358 17 2333
mp 18388 18389 2333
intro 18390
mp 18360 18386 18391
subst 18345 18346 18250 18355 18392
subst 18337 142 1 18338 18393
mp 18287 2333 18394
intro 18395
mp 18282 18330 18396
intro 18397
dne 18398
subst 18248 18250 18254 18280 18399
intro 18400
gen 18401
mp 18240 18243 18402
intro 18403
mp 18230 2333 18404
intro 18405
gen 18406
mp 18135 2333 18407
intro 18408
dne 18409
mp 18214 2333 18410
intro 18411
gen 18412
mp 18138 18203 18413
intro 18414
dne 18415
mp 18131 2333 18416
intro 18417
gen 18418
mp 18064 18120 18419
intro 18420
dne 18421
intro 18422
intro 18423
gen 18424
mp 18078 18116 18425
mp 18067 18070 18426
intro 18427
intro 18428
gen 18429
gen 18430
mp 539 18060 18431
intro 18432
s 163
* 17 18434
+ 18435 5
* 127 18436
s 18437
= 18438 1
* 17 17
* 5 18440
* 1 18441
+ 6080 5616
+ 18442 18443
+ 51 18444
s 448
* 18446 18434
= 1 18447
= 18447 1
+ 51 5616
+ 51 6080
* 18450 18451
+ 51 1908
+ 51 3237
* 18453 18454
= 18455 1
+ 18442 5616
+ 18451 18457
* 5 17157
+ 18459 1908
+ 18454 18460
= 18461 1
+ 6080 18457
+ 51 18463
+ 3237 18460
+ 51 18465
= 18466 231
+ 18459 1
+ 3237 18468
+ 3237 1
+ 18459 18470
= 18469 18471
+ 1906 8
+ 1906 1
+ 5 18474
= 18473 18475
all 18476
spec 34 6080 2333
spec 18477 18442 18478
spec 18472 5616 18479
refl 18464
law 18481
subst 18467 18463 18444 18480 18482
+ 18454 1
+ 51 18470
= 18484 18485
+ 5498 1
= 18487 17968
all 18488
spec 23 51 2333
spec 18489 6080 18490
spec 18486 18457 18491
subst 18462 18464 18445 18483 18492
* 51 18451
* 5616 18451
+ 18494 18495
* 51 18454
* 1908 18454
+ 18497 18498
= 18499 1
+ 18451 18495
+ 18454 18498
= 18502 18484
= 18498 1
+ 5616 18442
+ 1908 1
+ 1 1908
= 18506 18507
spec 15 5616 2333
spec 18508 18442 18509
* 5616 6080
+ 17448 18511
* 1908 51
* 1908 3237
+ 18513 18514
= 18515 1
+ 5616 18511
+ 1908 18514
= 18518 18506
= 18514 1
* 1 18440
* 5 18521
* 5 17156
* 17 18523
= 18524 1
* 64 18440
spec 17457 18440 17458
* 59 18440
* 69 17156
* 1 17156
= 18529 18530
= 70 6080
spec 66 5 2333
spec 18532 1 18533
refl 18528
law 18535
subst 18531 59 64 18534 18536
= 1 18529
spec 6229 1 6230
spec 84 18440 18539
subst 18538 18528 18522 18540 18536
subst 18525 18528 18526 18537 18541
subst 18525 18526 18442 18527 18542
* 17 6080
* 5 18544
* 127 3237
* 17 18546
= 18547 70
= 18546 1
* 6080 17
spec 6151 17 6152
* 70 17
* 163 127
= 18553 1768
refl 18552
law 18555
subst 18554 70 6080 6127 18556
= 1 18553
spec 6163 17 6169
subst 18558 18552 18544 18559 18556
subst 18549 18552 18550 18557 18560
subst 18549 18550 18521 18551 18561
refl 18545
law 18563
subst 18548 18544 18521 18562 18564
spec 6228 6080 6231
subst 18520 18545 18522 18565 18566
subst 18520 18522 18442 18543 18567
refl 18517
law 18569
subst 18519 18511 18442 18568 18570
+ 1 18514
= 18515 18572
spec 53 5616 2333
refl 18512
law 18575
subst 18573 17448 5616 18574 18576
subst 18516 18517 18505 18571 18577
* 1908 231
+ 18513 6226
= 18579 18580
* 6025 8
* 6025 5
+ 18583 17386
= 18582 18584
all 18585
spec 74 5616 2333
spec 18586 51 18587
spec 18581 6080 18588
subst 18504 18512 18505 18578 18589
subst 18504 18505 18457 18510 18590
refl 18501
law 18592
subst 18503 18495 18457 18591 18593
+ 1 18498
= 18499 18595
= 18497 1
* 51 6080
+ 9597 18598
* 51 3237
+ 9597 18600
= 18601 1
+ 51 18598
+ 51 18600
= 18604 231
spec 56 6080 2333
refl 18603
law 18607
subst 18605 18598 6080 18606 18608
+ 1 18600
= 18601 18610
refl 18599
law 18612
subst 18611 9597 51 9679 18613
subst 18602 18603 18451 18609 18614
* 51 231
+ 9597 55
= 18616 18617
spec 17937 51 17938
spec 18618 6080 18619
subst 18597 18599 18451 18615 18620
refl 18496
law 18622
subst 18596 18494 18451 18621 18623
subst 18500 18501 18458 18594 18624
* 18453 1
+ 55 6226
= 18626 18627
spec 5502 5616 5503
spec 18628 18451 18629
subst 18456 18496 18458 18625 18630
subst 18456 18458 18445 18493 18631
* 18450 502
* 18453 18434
= 18634 18626
= 18434 1
+ 6080 51
+ 1 3237
= 18470 18638
spec 15 6080 2333
spec 18639 51 18640
s 6080
+ 3237 51
= 1 18643
= 18643 1
+ 6080 0
s 18646
s 3242
= 18648 208
add0 6080
law 18650
refl 18647
law 18652
subst 18649 18646 6080 18651 18653
addS 6080 0
law 18655
subst 18645 18647 18642 18654 18656
refl 18637
law 18658
subst 18644 18637 18642 18657 18659
= 18434 208
refl 502
law 18662
subst 18661 70 6080 6127 18663
subst 18636 18642 18637 18660 18664
subst 18636 18637 18451 18641 18665
refl 18633
law 18667
subst 18635 502 18451 18666 18668
* 1 18434
= 18447 18670
= 18446 1
+ 5616 51
spec 18508 51 18509
s 5616
+ 1908 51
= 1 18676
= 18676 1
+ 5616 0
s 18679
+ 1908 0
s 18681
= 18682 208
add0 5616
law 18684
refl 18680
law 18686
subst 18683 18679 5616 18685 18687
addS 5616 0
law 18689
subst 18678 18680 18675 18688 18690
refl 18673
law 18692
subst 18677 18673 18675 18691 18693
= 18446 208
refl 507
law 18696
subst 18695 69 5616 6236 18697
subst 18672 18675 18673 18694 18698
subst 18672 18673 18450 18674 18699
refl 508
law 18701
subst 18671 507 18450 18700 18702
subst 18449 18633 18452 18669 18703
subst 18449 18452 18445 18632 18704
subst 18448 508 18445 18705 18702
+ 18444 51
+ 3237 1908
+ 18459 18708
+ 18709 51
= 18710 1
+ 51 18443
+ 18442 18712
+ 18459 231
+ 51 18468
= 18714 18715
* 17 17179
+ 18717 8
+ 18717 1
+ 5 18719
= 18718 18720
all 18721
spec 34 18442 2333
spec 18722 51 18723
spec 18716 18443 18724
+ 18443 51
+ 18442 18726
+ 18708 51
+ 18459 18728
= 18729 18468
= 18728 1
+ 6080 18450
+ 3237 231
= 18733 18485
spec 18477 51 18478
spec 18734 5616 18735
+ 6080 18673
+ 3237 18676
= 18738 18470
refl 18737
law 18740
subst 18739 18673 18450 18674 18741
+ 18708 1
+ 3237 18506
= 18743 18744
+ 1906 5
+ 18746 1
= 18747 18473
all 18748
spec 23 6080 2333
spec 18749 5616 18750
spec 18745 51 18751
subst 18731 18737 18732 18742 18752
subst 18731 18732 18712 18736 18753
refl 18727
law 18755
subst 18730 18726 18712 18754 18756
+ 18709 1
+ 18459 18743
= 18758 18759
+ 18717 5
+ 18761 1
= 18762 18718
all 18763
spec 23 18442 2333
spec 18764 18443 18765
spec 18760 51 18766
subst 18711 18727 18713 18757 18767
subst 18711 18713 18445 18725 18768
s 18444
= 1 18710
+ 18444 0
s 18772
+ 18709 0
s 18774
= 18775 208
add0 18444
law 18777
refl 18773
law 18779
subst 18776 18772 18444 18778 18780
addS 18444 0
law 18782
subst 18711 18773 18770 18781 18783
refl 18707
law 18785
subst 18771 18707 18770 18784 18786
= 18438 208
= 18437 1
* 1 5616
+ 18790 5
+ 1 18791
* 17 18792
* 5 1908
+ 18794 17
+ 5 18795
* 127 18796
= 18797 1
* 17 18791
+ 70 18799
* 127 18795
+ 163 18801
= 18802 1
+ 6080 18799
+ 3237 18801
= 18805 18470
= 18801 1
* 17 18790
+ 18808 69
* 127 18794
+ 18810 448
= 18811 1
+ 18442 69
+ 18459 448
= 18814 18468
refl 18813
law 18816
subst 18815 69 5616 6236 18817
+ 1 448
= 18811 18819
= 18810 1
* 17 5616
* 1 18822
* 5 17833
= 18824 59
= 17833 1
* 5616 17
spec 6228 17 6231
* 69 17
= 17839 1768
refl 18829
law 18831
subst 18830 69 5616 6236 18832
= 1 17839
spec 6243 17 6244
subst 18834 18829 18822 18835 18832
subst 18826 18829 18827 18833 18836
subst 18826 18827 18441 18828 18837
refl 18823
law 18839
subst 18825 18822 18441 18838 18840
* 6080 5616
spec 6151 5616 6152
* 70 5616
* 163 1908
= 18845 17155
refl 18844
law 18847
subst 18846 70 6080 6127 18848
= 1 18845
spec 6163 5616 6169
subst 18850 18844 18808 18851 18848
subst 18821 18844 18842 18849 18852
subst 18821 18842 18823 18843 18853
subst 18821 18823 18442 18841 18854
refl 18809
law 18856
subst 18820 18808 18442 18855 18857
subst 18812 18813 18457 18818 18858
+ 18794 1
* 127 18860
+ 18810 353
= 18861 18862
spec 6184 18790 6185
spec 18863 5 18864
subst 18807 18809 18457 18859 18865
refl 18804
law 18867
subst 18806 18799 18457 18866 18868
+ 1 18801
= 18802 18870
refl 18800
law 18872
subst 18871 70 6080 6127 18873
subst 18803 18804 18463 18869 18874
spec 6184 1 6185
spec 16581 18791 18876
subst 18798 18800 18463 18875 18877
subst 18798 18463 18444 18480 18878
= 18437 353
= 18436 1
+ 18791 1
+ 18795 5
= 18883 1
+ 18790 13
+ 18794 8
+ 5 18860
= 18886 18887
* 17 6025
+ 18889 8
+ 18889 1
+ 5 18891
= 18890 18892
all 18893
spec 34 18790 2333
spec 18894 1 18895
spec 18888 5 18896
+ 18790 8
+ 18794 18
= 18899 18860
refl 18898
law 18901
subst 18900 8 13 16761 18902
+ 18795 1
+ 18794 25
= 18904 18905
+ 18889 5
+ 18907 1
= 18908 18890
all 18909
spec 23 18790 2333
spec 18910 5 18911
spec 18906 1 18912
subst 18884 18898 18885 18903 18913
subst 18884 18885 18792 18897 18914
= 18436 13
= 18435 1
* 5 18451
* 17 18454
= 18919 1
+ 5 18790
spec 15923 18790 15924
* 5 6080
+ 5605 18923
* 17 3237
+ 5963 18925
= 18926 1
+ 5 18923
+ 17 18925
= 18929 25
= 18925 1
* 64 17
spec 17457 17 17458
* 59 17
* 69 127
= 18935 1768
refl 18934
law 18937
subst 18936 59 64 18534 18938
= 1 18935
spec 84 17 18539
subst 18940 18934 18923 18941 18938
subst 18931 18934 18932 18939 18942
subst 18931 18932 18790 18933 18943
refl 18928
law 18945
subst 18930 18923 18790 18944 18946
+ 1 18925
= 18926 18948
refl 18924
law 18950
subst 18949 5605 5 5606 18951
subst 18927 18928 18921 18947 18952
spec 16597 6080 16598
subst 18920 18924 18921 18953 18954
subst 18920 18921 18791 18922 18955
= 18435 70
refl 503
law 18958
subst 18957 502 18451 18666 18959
subst 18917 18918 18791 18956 18960
refl 504
law 18962
subst 18916 503 18791 18961 18963
subst 18881 18882 18792 18915 18964
refl 505
law 18966
subst 18880 504 18792 18965 18967
subst 18789 18793 18444 18879 18968
refl 506
law 18970
subst 18788 505 18444 18969 18971
subst 18439 18770 18707 18787 18972
subst 18439 18707 18445 18769 18973
subst 18439 18445 508 18706 18974
gen 18975
gen 18976
gen 18977
mp 512 18433 18978
intro 18979
* 8993 5
* 13898 1
s 18982
= 18981 18983
imp 18984 89
all 18985
imp 18986 89
imp 18987 89
all 18988
imp 18989 89
= 58 464
imp 18991 89
all 18992
spec 14637 208 2333
spec 335 1 2333
mp 335 18994 18995
= 128 142
imp 18997 89
all 18998
imp 18999 89
imp 730 201
imp 14519 19001
spec 2952 17 2953
spec 19002 127 19003
+ 208 5
= 19005 17
spec 517 5 2333
+ 6 17
= 19008 1
+ 51 13
+ 183 5
= 1 19011
= 19011 1
+ 5476 5
= 19014 1
+ 51 18
= 19016 231
refl 17968
law 19018
subst 19017 8 13 16761 19019
+ 5476 1
+ 51 25
= 19021 19022
spec 18489 5 18490
spec 19023 1 19024
subst 19015 17968 19010 19020 19025
= 19011 13
+ 5 51
spec 15923 51 15924
= 1 5511
= 5511 1
s 11391
= 5520 208
refl 19032
law 19034
subst 19033 11391 5 11396 19035
addS 5 0
law 19037
subst 19031 19032 6 19036 19038
refl 19028
law 19040
subst 19030 19028 6 19039 19041
subst 12508 19028 5498 19029 19042
refl 7
law 19044
subst 19027 6 5498 19043 19045
subst 19013 18487 19010 19026 19046
subst 19012 7 19010 19047 19045
+ 231 5
spec 18489 1 18490
spec 18488 5 19050
= 19008 42
spec 15 1 2333
spec 14 51 19053
= 1 19028
= 19028 1
s 3245
= 19032 208
add0 1
law 19059
refl 19057
law 19061
subst 19058 3245 1 19060 19062
addS 1 0
law 19064
subst 19056 19057 208 19063 19065
refl 9705
law 19067
subst 19055 9705 208 19066 19068
subst 11879 9705 231 19054 19069
refl 19005
law 19071
subst 19052 208 231 19070 19072
subst 19009 19049 19010 19051 19073
subst 19009 19010 7 19048 19074
subst 19009 7 17 2333 19075
mp 19006 19007 19076
intro 19077
mp 519 19004 19078
mp 19000 19079 2333
mp 2274 18996 19080
* 14786 5
s 18356
= 19082 19083
imp 19084 89
all 19085
imp 19086 89
imp 19087 89
all 19088
imp 19089 89
* 8993 1
* 8992 8992
* 8992 19092
s 19093
= 19091 19094
imp 19095 89
all 19096
= 231 8992
imp 19098 89
all 19099
imp 19100 89
spec 446 480 2333
= 231 663
imp 19103 89
all 19104
imp 19105 89
imp 344 19106
imp 16099 19107
spec 351 183 2333
spec 19108 464 19109
mp 16095 19110 16130
mp 14684 19111 2333
mp 19101 19102 19112
* 658 785
s 19114
* 19115 5
s 18341
= 19116 19117
imp 19118 89
all 19119
imp 19120 89
imp 19121 89
all 19122
imp 19123 89
* 656 17
* 656 14785
* 19125 19126
+ 19127 5
* 14786 19128
= 19129 19083
imp 19130 89
all 19131
imp 19132 89
* 398 8992
* 2529 19134
+ 19135 1
spec 19122 19136 2333
* 8993 19136
* 13898 19135
s 19139
= 19138 19140
spec 19131 19135 2333
= 19129 1
* 8993 19135
+ 19144 19091
* 14786 19127
+ 19146 19082
= 19147 1
+ 19144 19094
* 14785 14785
* 14785 19150
s 19151
+ 19146 19152
= 19153 1
* 608 19135
s 19155
+ 19144 19156
* 5425 19127
s 19158
+ 19146 19159
= 19160 1
+ 8993 608
* 19162 19135
s 19163
+ 14786 5425
* 19165 19127
s 19166
* 1 19127
s 19168
= 19167 19169
= 1 13927
= 13927 1
+ 398 183
* 19173 266
s 19174
+ 656 398
* 19176 614
s 19177
= 19178 1
+ 8992 608
s 19180
= 1 19165
+ 14786 1
+ 14785 1
s 19184
= 19183 19185
spec 11 8992 2333
spec 19186 608 19187
refl 19162
law 19189
subst 19182 19162 19181 19188 19190
= 19178 208
* 19176 1
+ 666 403
= 19193 19194
+ 658 5
* 19196 1
+ 15385 59
= 19197 19198
all 19199
spec 80 398 2333
spec 19200 183 19201
spec 19195 266 19202
refl 19175
law 19204
subst 19192 19174 19180 19203 19205
subst 19179 19181 19162 19191 19206
s 5508
= 13927 19208
+ 398 17
s 19210
= 1 19176
addS 398 17
law 19213
refl 19173
law 19215
subst 19212 19173 19211 19214 19216
= 658 208
+ 656 127
= 1 19219
refl 19210
law 19221
subst 19220 19210 142 2333 19222
refl 656
law 19224
subst 19218 142 19210 19223 19225
subst 16730 19211 19173 19217 19226
refl 13898
law 19228
subst 19209 656 19173 19227 19229
subst 19172 19175 19162 19207 19230
subst 19171 13898 19162 19231 19229
refl 19164
law 19233
subst 19170 19162 13898 19232 19234
+ 19144 19155
s 19236
+ 19146 19158
s 19238
= 19239 208
= 1 19166
* 19165 1
* 14786 1
* 5425 1
+ 19243 19244
= 19242 19245
+ 19115 5
* 19247 1
* 19115 1
+ 19249 59
= 19248 19250
all 19251
spec 80 8993 2333
spec 19252 608 19253
spec 19246 19135 19254
refl 19163
law 19256
subst 19241 19163 19236 19255 19257
refl 19237
law 19259
subst 19240 19236 19163 19258 19260
addS 19144 19155
law 19262
subst 19161 19237 19164 19261 19263
subst 19161 19164 19140 19235 19264
+ 19146 208
= 19153 19266
= 1 19158
= 19158 1
* 183 2529
* 266 19134
* 19270 19271
* 614 19126
* 1 19273
= 19274 19151
* 398 19125
= 1 19276
= 19276 1
* 183 5
* 398 19279
* 398 17
* 656 19281
= 19282 666
refl 19280
law 19284
subst 19283 19279 266 2333 19285
+ 18794 3237
+ 5616 19287
+ 5 19288
= 1 19282
= 19282 1
+ 5 5616
* 5478 19292
* 6806 17159
= 19294 1
+ 19292 19287
+ 17159 1
+ 17 18506
= 19297 19298
spec 16474 5616 16475
spec 19299 19287 19300
* 51 19292
* 127 19292
+ 19302 19303
* 51 17159
* 142 17159
+ 19305 19306
= 19307 1
+ 19292 19303
+ 17159 19306
= 19310 19297
= 19306 1
+ 3237 18794
+ 1 1906
= 18474 19314
spec 15 3237 2333
spec 19315 18794 19316
* 127 5616
+ 163 19318
* 142 1908
+ 161 19320
= 19321 1
+ 3237 19318
+ 1906 19320
= 19324 18474
= 19320 1
* 5 448
* 17 6421
= 19328 70
refl 19327
law 19330
subst 19329 448 1908 17540 19331
* 3237 17
* 1906 1
* 17 2172
= 19334 19335
spec 6229 127 6230
spec 19336 17 19337
* 163 17
* 161 127
= 19340 1768
refl 19339
law 19342
subst 19341 163 3237 3250 19343
= 1 19340
* 161 1
* 142 70
= 19346 19347
spec 6726 5 6727
spec 19348 17 19349
subst 19345 19339 19318 19350 19343
subst 19326 19339 19333 19344 19351
subst 19326 19333 19327 19338 19352
subst 19326 19327 18794 19332 19353
refl 19323
law 19355
subst 19325 19318 18794 19354 19356
+ 1 19320
= 19321 19358
refl 19319
law 19360
subst 19359 163 3237 3250 19361
subst 19322 19323 19313 19357 19362
* 142 25
+ 161 2172
= 19364 19365
* 464 8
+ 1109 1111
= 19367 19368
all 19369
spec 74 127 2333
spec 19370 5 19371
spec 19366 5616 19372
subst 19312 19319 19313 19363 19373
subst 19312 19313 19287 19317 19374
refl 19309
law 19376
subst 19311 19303 19287 19375 19377
+ 1 19306
= 19307 19379
= 19305 1
* 51 5616
+ 232 19382
+ 8056 17912
= 19384 1
+ 5 19382
+ 17 17912
= 19387 25
spec 56 5616 2333
refl 19386
law 19390
subst 19388 19382 5616 19389 19391
+ 1 17912
= 19384 19393
refl 19383
law 19395
subst 19394 232 5 17926 19396
subst 19385 19386 19292 19392 19397
spec 17933 5616 17939
subst 19381 19383 19292 19398 19399
refl 19304
law 19401
subst 19380 19302 19292 19400 19402
subst 19308 19309 19296 19378 19403
spec 18031 19292 18032
subst 19295 19304 19296 19404 19405
subst 19295 19296 19289 19301 19406
* 5478 19279
* 6806 19281
= 19409 18029
= 19281 1
* 5476 5
* 5478 17
= 19413 1
+ 232 69
+ 8056 448
= 19416 1
+ 5 69
+ 17 448
= 19419 25
refl 19418
law 19421
subst 19420 69 5616 6236 19422
= 19416 18819
refl 19415
law 19425
subst 19424 232 5 17926 19426
subst 19417 19418 19292 19423 19427
spec 5497 5 5504
subst 19414 19415 19292 19428 19429
= 19281 6080
refl 19279
law 19432
subst 19431 183 5476 5534 19433
subst 19411 19412 19292 19430 19434
refl 19408
law 19436
subst 19410 19279 19292 19435 19437
* 1 19281
= 19282 19439
subst 19440 398 5478 17514 19285
subst 19291 19408 19293 19438 19441
subst 19291 19293 19289 19407 19442
subst 19290 19280 19289 19443 19285
+ 5 3237
* 5476 19445
+ 17 1906
* 5478 19447
= 19448 1
+ 5616 18794
+ 19445 19450
+ 1908 18889
+ 19447 19452
= 19453 1
+ 3237 19450
+ 5 19455
+ 1906 19452
+ 17 19457
= 19458 25
= 19457 1
+ 5616 19313
+ 1906 18889
+ 1908 19462
= 19463 18506
refl 19461
law 19465
subst 19464 19313 19287 19317 19466
+ 1906 18506
+ 1908 18474
= 19468 19469
+ 1674 8
+ 5 6273
= 19471 19472
all 19473
spec 34 3237 2333
spec 19474 5616 19475
spec 19470 18794 19476
subst 19460 19461 19288 19467 19477
refl 19456
law 19479
subst 19459 19455 19288 19478 19480
+ 19447 1
+ 17 18474
= 19482 19483
spec 16474 3237 16475
spec 19484 19450 19485
subst 19454 19456 19289 19481 19486
* 51 19445
* 17 19445
+ 19488 19489
* 51 19447
* 127 19447
+ 19491 19492
= 19493 1
+ 19445 19489
+ 19447 19492
= 19496 19482
= 19492 1
+ 69 18925
* 127 1906
+ 448 19500
= 19501 1
+ 5616 18925
+ 1908 19500
= 19504 18506
= 19500 1
* 5616 127
spec 6228 127 6231
* 448 142
= 19509 3247
refl 18935
law 19511
subst 19510 69 5616 6236 19512
= 1 19509
spec 6243 127 6244
subst 19514 18935 18925 19515 19512
subst 19506 18935 19507 19513 19516
subst 19506 19507 18794 19508 19517
refl 19503
law 19519
subst 19505 18925 18794 19518 19520
+ 1 19500
= 19501 19522
refl 19499
law 19524
subst 19523 69 5616 6236 19525
subst 19502 19503 19450 19521 19526
* 127 25
+ 448 353
= 19528 19529
spec 6184 5 6185
spec 19530 3237 19531
subst 19498 19499 19450 19527 19532
refl 19495
law 19534
subst 19497 19489 19450 19533 19535
+ 1 19492
= 19493 19537
= 19491 1
+ 232 18600
* 51 1906
+ 8056 19541
= 19542 1
+ 5 18600
+ 17 19541
= 19545 25
spec 56 3237 2333
refl 19544
law 19548
subst 19546 18600 3237 19547 19549
+ 1 19541
= 19542 19551
refl 19540
law 19553
subst 19552 232 5 17926 19554
subst 19543 19544 19445 19550 19555
spec 17933 3237 17939
subst 19539 19540 19445 19556 19557
refl 19490
law 19559
subst 19538 19488 19445 19558 19560
subst 19494 19495 19451 19536 19561
spec 5497 19445 5504
subst 19449 19490 19451 19562 19563
subst 19449 19451 19289 19487 19564
* 5476 2529
* 5478 19125
= 19567 5495
= 19125 1
* 5478 5
* 6806 17
= 19571 1
+ 232 163
+ 8056 161
= 19574 1
+ 5 163
+ 17 161
= 19577 25
refl 19576
law 19579
subst 19578 163 3237 3250 19580
+ 1 161
= 19574 19582
refl 19573
law 19584
subst 19583 232 5 17926 19585
subst 19575 19576 19445 19581 19586
spec 18031 5 18032
subst 19572 19573 19445 19587 19588
= 19125 6080
refl 2529
law 19591
subst 19590 398 5478 17514 19592
subst 19569 19570 19445 19589 19593
refl 19566
law 19595
subst 19568 2529 19445 19594 19596
* 1 19125
= 19276 19598
refl 19270
law 19600
subst 19599 183 5476 5534 19601
subst 19278 19566 19446 19597 19602
subst 19278 19446 19289 19565 19603
subst 19278 19289 19280 19444 19604
subst 19278 19280 8992 19286 19605
subst 19277 19270 8992 19606 19601
* 14785 1
= 19608 19151
= 1 19273
= 19273 1
* 266 398
* 19612 8992
* 614 656
* 19614 14785
* 1 14785
= 19615 19616
= 1076 5508
spec 66 266 2333
spec 19618 398 19619
refl 19613
law 19621
subst 19617 19612 8992 19620 19622
= 1 19615
* 19614 1
* 614 666
= 19625 19626
* 1922 1
* 785 59
= 19628 19629
all 19630
spec 86 266 2333
spec 19631 398 19632
spec 19627 8992 19633
subst 19624 19613 19271 19634 19622
subst 19611 19613 19092 19623 19635
refl 19271
law 19637
subst 19610 19271 19092 19636 19638
refl 19093
law 19640
subst 19609 19092 19271 19639 19641
subst 19275 8992 19270 19607 19642
* 19125 1
* 5425 19644
* 19276 1076
= 19645 19646
* 4360 59
* 663 1924
= 19648 19649
all 19650
* 7970 59
* 1029 70
= 19652 19653
all 19654
all 19655
spec 454 183 2333
spec 19656 266 19657
spec 19651 2529 19658
spec 19647 19134 19659
subst 19269 19272 19093 19643 19660
refl 19155
law 19662
subst 19268 19155 19093 19661 19663
refl 19149
law 19665
subst 19267 19093 19155 19664 19666
subst 19154 19157 19140 19265 19667
+ 19146 1
= 19147 19669
refl 19145
law 19671
subst 19670 19091 19094 2333 19672
subst 19148 19149 19140 19668 19673
+ 19127 1
* 14786 19675
+ 19146 19243
= 19676 19677
* 19115 8
+ 19116 19249
= 19679 19680
all 19681
spec 74 8993 2333
spec 19682 19135 19683
spec 19678 1 19684
subst 19143 19145 19140 19674 19685
mp 19141 19142 19686
intro 19687
mp 19133 19137 19688
intro 19689
mp 19124 2333 19690
intro 19691
gen 19692
mp 19097 19113 19693
intro 19694
dne 19695
mp 19090 2333 19696
intro 19697
gen 19698
mp 18993 19081 19699
intro 19700
dne 19701
mp 18990 2333 19702
intro 19703
gen 19704
mp 478 2333 19705
intro 19706
dne 19707
intro 19708
intro 19709
intro 19710
intro 19711
gen 19712
gen 19713
gen 19714
gen 19715
mp 501 18980 19716
intro 19717
* 6421 69
= 19719 1
* 127 83
* 127 69
* 142 19722
= 19723 1
* 127 17456
* 161 163
= 1 19726
spec 19348 70 19349
refl 450
law 19729
subst 19727 450 19725 19728 19730
= 19723 2172
= 19722 1
* 17 163
= 1 19734
= 19734 1
= 19734 70
refl 17456
law 19738
subst 19737 70 6080 6127 19739
subst 19736 18923 18790 18944 19740
subst 19735 17456 18790 19741 19739
* 17 64
= 19318 1
* 1 69
= 19327 59
refl 19745
law 19747
subst 19746 69 5616 6236 19748
* 6080 5
spec 6151 5 6152
* 70 5
= 19339 6080
refl 19752
law 19754
subst 19753 70 6080 6127 19755
= 1 19339
spec 6163 5 6169
subst 19757 19752 19743 19758 19755
subst 19744 19752 19750 19756 19759
subst 19744 19750 19745 19751 19760
subst 19744 19745 18790 19749 19761
= 19722 353
refl 83
law 19764
subst 19763 59 64 18534 19765
subst 19733 19743 18790 19762 19766
subst 19733 18790 17456 19742 19767
refl 19721
law 19769
subst 19732 83 17456 19768 19770
subst 19724 19725 450 19731 19771
spec 17848 59 17849
subst 19720 19721 450 19772 19773
gen 19774
gen 19775
gen 19776
gen 19777
mp 455 19718 19778
intro 19779
* 17 18440
s 19781
= 9786 19782
imp 19783 89
all 19784
imp 19785 89
s 59
* 6 19787
= 19788 441
spec 19784 19787 2333
s 64
* 208 19791
* 1 1
* 1 19793
s 19794
= 19792 19795
* 6 5
s 19797
* 279 19798
= 19799 1
+ 19793 19794
+ 19793 19801
+ 19793 19802
+ 1 19803
+ 1 19804
+ 1 19805
+ 51 19806
+ 51 19807
* 208 208
* 208 19809
s 19810
* 6 6
* 6 19812
s 19813
= 1 19814
= 19814 1
+ 19807 51
+ 439 440
+ 439 19818
+ 439 19819
+ 5 19820
+ 5 19821
+ 5 19822
+ 51 19823
+ 19824 51
= 19825 1
+ 19806 51
+ 51 19827
+ 19823 51
+ 51 19829
= 19830 231
= 19829 1
+ 51 19805
+ 1 19833
spec 17969 19805 17971
+ 19805 51
+ 1 19836
+ 19822 51
+ 5 19838
= 19839 8
= 19838 1
+ 51 19804
+ 1 19842
spec 17969 19804 17971
+ 19804 51
+ 1 19845
+ 19821 51
+ 5 19847
= 19848 8
= 19847 1
+ 51 19803
+ 1 19851
spec 17969 19803 17971
+ 19803 51
+ 1 19854
+ 19820 51
+ 5 19856
= 19857 8
= 19856 1
+ 51 19802
+ 19793 19860
+ 439 231
+ 439 1
+ 51 19863
= 19862 19864
+ 18440 8
+ 18440 1
+ 5 19867
= 19866 19868
all 19869
spec 34 19793 2333
spec 19870 51 19871
spec 19865 19802 19872
+ 19802 51
+ 19793 19874
+ 19819 51
+ 439 19876
= 19877 19863
= 19876 1
+ 51 19801
+ 19793 19880
spec 19865 19801 19872
+ 19801 51
+ 19793 19883
+ 19818 51
+ 439 19885
= 19886 19863
= 19885 1
+ 51 19794
+ 19793 19889
spec 19865 19794 19872
+ 19794 51
+ 19793 19892
+ 440 51
+ 439 19894
= 19895 19863
+ 440 1
+ 1 440
= 19897 19898
spec 15 19794 2333
spec 19899 51 19900
refl 19893
law 19902
subst 19896 19892 19889 19901 19903
+ 19818 1
+ 439 19897
= 19905 19906
+ 18440 5
+ 19908 1
= 19909 19866
all 19910
spec 23 19793 2333
spec 19911 19794 19912
spec 19907 51 19913
subst 19888 19893 19890 19904 19914
subst 19888 19890 19880 19891 19915
refl 19884
law 19917
subst 19887 19883 19880 19916 19918
+ 19819 1
+ 439 19905
= 19920 19921
spec 19911 19801 19912
spec 19922 51 19923
subst 19879 19884 19881 19919 19924
subst 19879 19881 19860 19882 19925
refl 19875
law 19927
subst 19878 19874 19860 19926 19928
+ 19820 1
+ 439 19920
= 19930 19931
spec 19911 19802 19912
spec 19932 51 19933
subst 19859 19875 19861 19929 19934
subst 19859 19861 19851 19873 19935
refl 19855
law 19937
subst 19858 19854 19851 19936 19938
+ 19821 1
+ 5 19930
= 19940 19941
spec 22 19803 16516
spec 19942 51 19943
subst 19850 19855 19852 19939 19944
subst 19850 19852 19842 19853 19945
refl 19846
law 19947
subst 19849 19845 19842 19946 19948
+ 19822 1
+ 5 19940
= 19950 19951
spec 22 19804 16516
spec 19952 51 19953
subst 19841 19846 19843 19949 19954
subst 19841 19843 19833 19844 19955
refl 19837
law 19957
subst 19840 19836 19833 19956 19958
+ 19823 1
+ 5 19950
= 19960 19961
spec 22 19805 16516
spec 19962 51 19963
subst 19832 19837 19834 19959 19964
subst 19832 19834 19807 19835 19965
refl 19828
law 19967
subst 19831 19827 19807 19966 19968
+ 19824 1
+ 51 19960
= 19970 19971
spec 18489 19806 18490
spec 19972 51 19973
subst 19826 19828 19808 19969 19974
s 19807
= 1 19825
+ 19807 0
s 19978
+ 19824 0
s 19980
= 19981 208
add0 19807
law 19983
refl 19979
law 19985
subst 19982 19978 19807 19984 19986
addS 19807 0
law 19988
subst 19826 19979 19976 19987 19989
refl 19817
law 19991
subst 19977 19817 19976 19990 19992
= 19814 208
= 19813 1
+ 1 19793
+ 1 19996
+ 51 19997
* 231 19998
+ 5 439
+ 5 20000
+ 51 20001
* 5498 20002
= 20003 1
+ 1 19802
+ 19998 20005
+ 5 19819
+ 20002 20007
= 20008 1
+ 19997 20005
+ 51 20010
+ 20001 20007
+ 51 20012
= 20013 231
= 20012 1
+ 19996 20005
+ 1 20016
+ 20000 20007
+ 5 20018
= 20019 8
= 20018 1
+ 19793 20005
+ 1 20022
+ 439 20007
+ 5 20024
= 20025 8
+ 439 8
+ 5 19863
= 20027 20028
spec 19870 1 19871
spec 20029 19802 20030
refl 20023
law 20032
subst 20026 20022 19804 20031 20033
+ 20000 1
= 20035 20028
spec 22 19793 16516
spec 20036 20005 20037
subst 20021 20023 19805 20034 20038
refl 20017
law 20040
subst 20020 20016 19805 20039 20041
+ 20001 1
+ 5 20035
= 20043 20044
spec 22 19996 16516
spec 20045 20005 20046
subst 20015 20017 19806 20042 20047
refl 20011
law 20049
subst 20014 20010 19806 20048 20050
+ 20002 1
+ 51 20043
= 20052 20053
spec 18489 19997 18490
spec 20054 20005 20055
subst 20009 20011 19807 20051 20056
* 51 19998
* 1 19998
+ 20058 20059
* 51 20002
* 5 20002
+ 20061 20062
= 20063 1
+ 19998 20059
+ 20002 20062
= 20066 20052
= 20062 1
* 1 19997
+ 52 20069
* 5 20001
+ 5605 20071
= 20072 1
+ 1 20069
+ 5 20071
= 20075 8
= 20071 1
* 1 19996
+ 19793 20078
* 5 20000
+ 439 20080
= 20081 19863
* 5 8
+ 439 59
= 20083 20084
spec 73 1 16618
spec 20085 19793 20086
refl 20079
law 20088
subst 20082 20078 19801 20087 20089
spec 20085 19996 20086
subst 20077 20079 19802 20090 20091
refl 20074
law 20093
subst 20076 20069 19802 20092 20094
+ 1 20071
= 20072 20096
refl 20070
law 20098
subst 20097 52 1 16626 20099
subst 20073 20074 20005 20095 20100
spec 16633 19997 16634
subst 20068 20070 20005 20101 20102
refl 20065
law 20104
subst 20067 20059 20005 20103 20105
+ 1 20062
= 20063 20107
= 20061 1
* 51 19997
+ 9597 20110
* 51 20001
+ 9597 20112
= 20113 1
+ 51 20110
+ 51 20112
= 20116 231
= 20112 1
* 51 19996
+ 55 20119
* 51 20000
+ 232 20121
= 20122 1
+ 1 20119
+ 5 20121
= 20125 8
= 20121 1
* 51 19793
+ 55 20128
* 51 439
+ 232 20130
= 20131 1
+ 1 20128
+ 5 20130
= 20134 8
spec 56 19793 2333
refl 20133
law 20137
subst 20135 20128 19793 20136 20138
+ 1 20130
= 20131 20140
refl 20129
law 20142
subst 20141 55 1 17085 20143
subst 20132 20133 19996 20139 20144
spec 17937 1 17938
spec 17936 19793 20146
subst 20127 20129 19996 20145 20147
refl 20124
law 20149
subst 20126 20119 19996 20148 20150
+ 1 20121
= 20122 20152
refl 20120
law 20154
subst 20153 55 1 17085 20155
subst 20123 20124 19997 20151 20156
spec 17936 19996 20146
subst 20118 20120 19997 20157 20158
refl 20115
law 20160
subst 20117 20110 19997 20159 20161
+ 1 20112
= 20113 20163
refl 20111
law 20165
subst 20164 9597 51 9679 20166
subst 20114 20115 19998 20162 20167
spec 18618 19997 18619
subst 20109 20111 19998 20168 20169
refl 20060
law 20171
subst 20108 20058 19998 20170 20172
subst 20064 20065 20006 20106 20173
spec 5502 1 5503
spec 5501 19998 20175
subst 20004 20060 20006 20174 20176
subst 20004 20006 19807 20057 20177
* 231 19809
* 5498 19812
= 20180 5499
= 19812 1
* 231 231
* 5498 5498
= 20184 1
+ 231 19996
spec 18488 19996 19050
* 1 231
+ 18616 20188
* 51 5498
* 5 5498
+ 20190 20191
= 20192 1
+ 231 20188
+ 5498 20191
= 20195 18487
= 20191 1
+ 52 19793
+ 5605 439
+ 1 439
= 20199 20200
refl 20198
law 20202
subst 20201 52 1 16626 20203
spec 16633 1 16634
subst 20197 20198 19996 20204 20205
refl 20194
law 20207
subst 20196 20188 19996 20206 20208
+ 1 20191
= 20192 20210
= 20190 1
+ 9597 232
= 20213 1
+ 51 55
+ 51 232
= 20216 231
refl 20215
law 20218
subst 20217 55 1 17085 20219
+ 1 232
= 20213 20221
refl 18617
law 20223
subst 20222 9597 51 9679 20224
subst 20214 20215 231 20220 20225
spec 18618 1 18619
subst 20212 18617 231 20226 20227
refl 20189
law 20229
subst 20211 18616 231 20228 20230
subst 20193 20194 20186 20209 20231
spec 5501 231 20175
subst 20185 20189 20186 20232 20233
subst 20185 20186 19998 20187 20234
* 231 208
* 5498 6
= 20237 5499
refl 20236
law 20239
subst 20238 208 231 19070 20240
* 1 6
= 19812 20242
refl 19809
law 20244
subst 20243 208 231 19070 20245
subst 20182 20236 20183 20241 20246
subst 20182 20183 19998 20235 20247
refl 20179
law 20249
subst 20181 19809 19998 20248 20250
* 1 19812
= 19813 20252
refl 19810
law 20254
subst 20253 208 231 19070 20255
subst 19995 20179 19999 20251 20256
subst 19995 19999 19807 20178 20257
refl 19811
law 20259
subst 19994 19810 19807 20258 20260
subst 19816 19976 19817 19993 20261
subst 19816 19817 19808 19975 20262
subst 19815 19811 19808 20263 20260
+ 51 231
+ 51 19996
* 20265 20266
+ 51 5498
+ 51 20000
* 20268 20269
= 20270 1
+ 1 20005
+ 51 20272
+ 20266 20273
+ 5 20007
+ 51 20275
+ 20269 20276
= 20277 1
+ 19996 20273
+ 51 20279
+ 20000 20276
+ 51 20281
= 20282 231
= 20281 1
+ 19793 20273
+ 1 20285
+ 439 20276
+ 5 20287
= 20288 8
= 20287 1
+ 19793 20272
+ 51 20291
+ 439 20275
+ 51 20293
= 20294 231
= 20293 1
spec 20029 20005 20030
subst 20296 20023 19805 20034 20297
refl 20292
law 20299
subst 20295 20291 19805 20298 20300
spec 19865 20272 19872
subst 20290 20292 19833 20301 20302
refl 20286
law 20304
subst 20289 20285 19833 20303 20305
spec 20036 20273 20037
subst 20284 20286 19834 20306 20307
subst 20284 19834 19807 19835 20308
refl 20280
law 20310
subst 20283 20279 19807 20309 20311
+ 20269 1
+ 51 20035
= 20313 20314
spec 18489 19996 18490
spec 20315 20273 20316
subst 20278 20280 19808 20312 20317
* 51 20266
* 231 20266
+ 20319 20320
* 51 20269
* 5498 20269
+ 20322 20323
= 20324 1
+ 20266 20320
+ 20269 20323
= 20327 20313
= 20323 1
+ 1 19801
+ 20266 20330
+ 5 19818
+ 20269 20332
= 20333 1
+ 19996 20330
+ 51 20335
+ 20000 20332
+ 51 20337
= 20338 231
= 20337 1
+ 19793 20330
+ 1 20341
+ 439 20332
+ 5 20343
= 20344 8
spec 20029 19801 20030
refl 20342
law 20347
subst 20345 20341 20005 20346 20348
spec 20036 20330 20037
subst 20340 20342 20272 20349 20350
refl 20336
law 20352
subst 20339 20335 20272 20351 20353
spec 20315 20330 20316
subst 20334 20336 20273 20354 20355
* 1 20266
+ 20319 20357
* 5 20269
+ 20322 20359
= 20360 1
+ 20266 20357
+ 20269 20359
= 20363 20313
= 20359 1
+ 52 20078
+ 5605 20080
= 20367 1
+ 1 20078
+ 5 20080
= 20370 8
refl 20369
law 20372
subst 20371 20078 19801 20087 20373
+ 1 20080
= 20367 20375
refl 20366
law 20377
subst 20376 52 1 16626 20378
subst 20368 20369 20330 20374 20379
spec 16633 19996 16634
subst 20365 20366 20330 20380 20381
refl 20362
law 20383
subst 20364 20357 20330 20382 20384
+ 1 20359
= 20360 20386
= 20322 1
+ 9597 20119
+ 9597 20121
= 20390 1
+ 51 20119
+ 51 20121
= 20393 231
refl 20392
law 20395
subst 20394 20119 19996 20148 20396
= 20390 20152
refl 20389
law 20399
subst 20398 9597 51 9679 20400
subst 20391 20392 20266 20397 20401
spec 18618 19996 18619
subst 20388 20389 20266 20402 20403
refl 20358
law 20405
subst 20387 20319 20266 20404 20406
subst 20361 20362 20331 20385 20407
spec 5501 20266 20175
subst 20329 20358 20331 20408 20409
subst 20329 20331 20273 20356 20410
refl 20326
law 20412
subst 20328 20320 20273 20411 20413
+ 1 20323
= 20324 20415
refl 20321
law 20417
subst 20416 20319 20266 20404 20418
subst 20325 20326 20274 20414 20419
* 20268 1
+ 55 5499
= 20421 20422
spec 5502 231 5503
spec 20423 20266 20424
subst 20271 20321 20274 20420 20425
subst 20271 20274 19808 20318 20426
* 208 1
s 20428
* 20265 20429
* 20268 19798
= 20431 20421
= 19798 1
+ 19996 51
+ 20000 51
= 20435 1
+ 51 19793
+ 1 20437
spec 17969 19793 17971
+ 19793 51
+ 1 20440
+ 439 51
+ 5 20442
= 20443 8
= 19863 20200
spec 15 19793 2333
spec 20445 51 20446
refl 20441
law 20448
subst 20444 20440 20437 20447 20449
spec 20036 51 20037
subst 20436 20441 20438 20450 20451
subst 20436 20438 20266 20439 20452
s 19996
= 1 20435
+ 19996 0
s 20456
+ 20000 0
s 20458
= 20459 208
add0 19996
law 20461
refl 20457
law 20463
subst 20460 20456 19996 20462 20464
addS 19996 0
law 20466
subst 20436 20457 20454 20465 20467
refl 20434
law 20469
subst 20455 20434 20454 20468 20470
= 19798 208
= 19797 1
* 231 1
* 5498 5
= 20475 1
+ 55 19793
+ 232 439
= 20478 20200
refl 20477
law 20480
subst 20479 55 1 17085 20481
spec 5501 1 20175
subst 20476 20477 19996 20482 20483
= 19797 64
refl 20428
law 20486
subst 20485 208 231 19070 20487
subst 20473 20474 19996 20484 20488
refl 20429
law 20490
subst 20472 20428 19996 20489 20491
subst 20433 20454 20434 20471 20492
subst 20433 20434 20266 20453 20493
refl 20430
law 20495
subst 20432 20429 20266 20494 20496
* 1 19798
= 19799 20498
s 208
= 279 1
+ 231 51
+ 5498 51
= 20503 1
+ 51 9705
+ 51 19028
= 20506 231
refl 20505
law 20508
subst 20507 9705 231 19054 20509
spec 18488 51 19050
subst 20504 20505 20265 20510 20511
s 231
= 1 20503
+ 231 0
s 20515
+ 5498 0
s 20517
= 20518 208
add0 231
law 20520
refl 20516
law 20522
subst 20519 20515 231 20521 20523
addS 231 0
law 20525
subst 20504 20516 20513 20524 20526
refl 20502
law 20528
subst 20514 20502 20513 20527 20529
= 279 208
refl 20500
law 20532
subst 20531 208 231 19070 20533
subst 20501 20513 20502 20530 20534
subst 20501 20502 20265 20512 20535
* 20500 20429
refl 20537
law 20538
subst 20499 20500 20265 20536 20539
subst 19800 20430 20267 20497 20540
subst 19800 20267 19808 20427 20541
subst 19800 19808 19811 20264 20542
subst 19796 208 5 9781 20543
mp 19789 19790 20544
intro 20545
mp 19786 2333 20546
intro 20547
gen 20548
mp 211 9760 20549
intro 20550
dne 20551
intro 20552
gen 20553
mp 447 19780 20554
intro 20555
spec 213 1 2333
imp 344 2470
spec 204 0 2333
spec 20558 1 20559
mp 344 20560 2333
mp 2469 20561 3236
intro 20562
mp 207 20557 20563
intro 20564
gen 20565
mp 438 20556 20566
intro 20567
imp 425 89
all 20569
= 15178 17
imp 20571 89
all 20572
imp 20573 89
imp 20574 89
imp 711 20575
imp 20576 89
imp 20577 89
all 20578
imp 20579 89
* 208 5
spec 415 20581 2333
spec 20580 17 20582
imp 719 89
all 20584
imp 20585 89
spec 20584 1 2333
imp 15185 719
* 481 1
+ 20589 5
= 20590 266
imp 20591 89
all 20592
imp 20593 89
imp 20594 89
imp 8712 20595
imp 20596 89
imp 20597 8721
all 20598
= 418 614
imp 20600 89
all 20601
imp 20602 89
imp 20603 89
imp 256 20604
imp 20605 89
= 614 258
imp 20607 89
all 20608
imp 20609 89
imp 20610 89
imp 256 20611
imp 20612 89
imp 20606 20613
all 20614
all 20615
spec 429 127 2333
spec 20616 17 20617
spec 20599 5 20618
spec 20588 1 20619
mp 425 20620 2333
mp 265 20587 20621
intro 20622
mp 20586 2333 20623
intro 20624
gen 20625
mp 20570 20583 20626
intro 20627
dne 20628
gen 20629
gen 20630
gen 20631
mp 436 20568 20632
intro 20633
mp 424 2333 15324
intro 20635
dne 20636
mp 256 2333 20637
mp 422 2333 2333
intro 20639
intro 20640
mp 424 2333 20641
intro 20642
dne 20643
spec 560 1 2333
= 464 1
= 1 15337
subst 20647 418 142 2333 15348
subst 20646 418 258 15349 20648
mp 259 20645 20649
intro 20650
mp 562 2333 20651
intro 20652
gen 20653
mp 421 20644 20654
intro 20655
dne 20656
mp 262 20638 20657
intro 20658
intro 20659
gen 20660
gen 20661
gen 20662
gen 20663
mp 430 20634 20664
intro 20665
= 404 183
imp 20667 89
all 20668
imp 20669 89
imp 20670 89
imp 402 20671
imp 20672 89
imp 20673 89
all 20674
imp 20675 89
imp 414 20676
all 20677
= 9787 0
imp 20679 89
all 20680
imp 20681 89
imp 20682 89
imp 9785 20683
imp 20684 89
imp 20685 89
all 20686
imp 20687 89
ind 414
+ 58 0
= 20690 0
imp 20691 89
all 20692
imp 20693 89
imp 20694 89
imp 335 20695
imp 20696 89
spec 20686 0 2333
mp 335 2333 18995
* 208 0
+ 20700 0
= 20701 0
spec 20692 0 2333
* 6 0
+ 20704 0
= 20705 1
mul0 208
law 20707
add0 20700
law 20709
subst 20706 20700 0 20708 20710
mp 20702 20703 20711
intro 20712
mp 20694 20699 20713
intro 20714
mp 20697 20698 20715
intro 20716
mp 20688 20689 20717
+ 666 5
= 20719 398
imp 20720 89
all 20721
imp 20722 89
imp 20723 89
imp 9802 20724
imp 20725 89
imp 20726 89
all 20727
imp 20728 89
mp 408 2333 2333
intro 20730
intro 20731
mp 410 2333 20732
intro 20733
dne 20734
+ 15385 5
= 20736 656
imp 20737 89
all 20738
imp 20739 89
imp 20740 89
imp 9817 20741
imp 20742 89
imp 20743 89
all 20744
imp 20745 89
= 6 398
imp 20747 89
= 8933 656
imp 20749 89
all 20750
imp 20751 89
+ 666 183
= 20753 398
imp 20754 89
all 20755
imp 20756 89
imp 20757 89
imp 20752 20758
imp 20759 89
spec 20744 6 2333
imp 12508 89
= 926 5
imp 20763 89
all 20764
imp 20765 89
imp 20762 20766
imp 2949 20767
spec 225 6 2333
spec 20768 398 20769
mp 14540 20770 2333
mp 20748 20771 2333
mp 20752 2333 20772
+ 403 6
= 20774 183
spec 20755 1 2333
+ 663 183
= 20777 1
s 404
s 15370
= 20780 208
refl 20779
law 20782
subst 20781 404 17 2333 20783
addS 403 5
law 20785
subst 20778 20779 183 20784 20786
mp 20775 20776 20787
intro 20788
mp 20757 20773 20789
intro 20790
mp 20760 20761 20791
intro 20792
mp 20746 2333 20793
intro 20794
+ 666 0
= 20796 398
imp 20797 89
all 20798
imp 20799 89
imp 20800 89
imp 16099 20801
imp 20802 89
spec 20744 0 2333
spec 335 127 2333
mp 16099 2333 20805
* 398 208
+ 20807 0
= 20808 183
spec 20798 208 2333
+ 15807 0
= 20811 1
+ 403 398
= 15648 1
+ 64 1
+ 64 183
= 20815 20816
= 1 656
= 1 183
subst 20819 6 398 2333 12519
refl 398
law 20821
subst 20818 398 6 20820 20822
+ 58 6
refl 20824
law 20825
subst 20817 6 398 20823 20826
subst 20814 20774 183 20787 20827
mulS 398 1
law 20829
add0 20807
law 20831
subst 20812 20807 20813 20830 20832
subst 20812 20813 183 20828 20833
mp 20809 20810 20834
intro 20835
mp 20800 20806 20836
intro 20837
mp 20803 20804 20838
intro 20839
mp 20746 2333 20840
intro 20841
mp 20748 20795 20842
intro 20843
dne 20844
mp 20746 2333 20845
intro 20846
gen 20847
mp 407 20735 20848
intro 20849
dne 20850
intro 20851
mp 410 2333 15539
intro 20853
dne 20854
mp 402 20852 20855
mp 20729 2333 20856
intro 20857
gen 20858
mp 413 2333 20859
intro 20860
dne 20861
intro 20862
gen 20863
mp 20678 20718 20864
gen 20865
mp 416 20666 20866
intro 20867
= 8 398
imp 20869 89
all 20870
imp 20871 89
imp 20872 383
imp 344 20873
all 20874
imp 20875 387
imp 20876 89
imp 20877 89
imp 344 20878
imp 20879 89
imp 20880 89
all 20881
imp 20882 89
imp 395 20883
all 20884
imp 10147 383
imp 344 20886
all 20887
imp 20888 215
imp 20889 89
imp 20890 89
imp 344 20891
imp 20892 89
imp 20893 89
all 20894
imp 20895 89
ind 395
= 59 183
imp 20898 89
all 20899
imp 20900 89
imp 10147 20901
imp 344 20902
all 20903
imp 117 89
imp 20904 20905
imp 20906 89
imp 20907 89
imp 335 20908
imp 20909 89
spec 20894 208 2333
mp 10147 10154 2333
mp 10115 10143 20912
intro 20913
dne 20914
intro 20915
intro 20916
gen 20917
mp 20904 2333 20918
mp 117 20919 11863
intro 20920
mp 20907 20699 20921
intro 20922
mp 20910 20911 20923
intro 20924
mp 20896 20897 20925
= 8 656
imp 20927 89
all 20928
imp 20929 89
imp 20930 383
imp 344 20931
all 20932
imp 730 89
imp 20933 20934
imp 20935 89
imp 20936 89
imp 344 20937
imp 20938 89
imp 20939 89
all 20940
imp 20941 89
* 5 183
= 231 20943
imp 20944 89
all 20945
imp 20946 89
* 17 398
= 59 20948
imp 20949 89
all 20950
imp 20951 89
imp 20872 20952
imp 344 20953
all 20954
= 128 20943
imp 20956 89
all 20957
imp 20958 89
imp 20959 89
imp 20955 20960
imp 20961 89
imp 20962 89
imp 20947 20963
imp 20964 89
spec 20940 20242 2333
= 231 183
imp 20967 89
all 20968
imp 20969 89
spec 351 1 2333
spec 350 6 20971
mp 344 20972 2333
spec 335 5 2333
mp 20970 20973 20974
mp 20947 2333 20975
imp 20819 89
= 70 127
imp 20978 89
all 20979
imp 20980 89
= 70 163
imp 20982 89
all 20983
imp 20984 89
imp 20981 20985
spec 364 1 2333
spec 363 5 20987
spec 20986 183 20988
imp 463 274
imp 344 20990
spec 20991 1 2333
mp 344 20992 2333
spec 366 17 18322
spec 224 183 15900
mp 20872 20995 2333
mp 20977 20996 2333
mp 402 20994 20997
mp 379 20993 20998
mp 383 20989 20999
mp 20952 2333 21000
intro 21001
= 64 20943
spec 20950 5 2333
= 6080 20948
subst 1274 1 183 2333 2566
* 1 398
= 403 21007
spec 66 183 2333
spec 21008 5 21009
subst 21005 183 1 21006 21010
mp 21003 21004 21011
intro 21012
mp 20952 2333 21013
intro 21014
mp 20977 21002 21015
intro 21016
dne 21017
intro 21018
intro 21019
gen 21020
mp 20955 2333 21021
= 8 20943
imp 21023 89
all 21024
imp 21025 89
spec 10875 1 10876
spec 13041 20242 21027
mp 136 21028 2333
spec 374 1 2333
spec 373 6 21030
mp 20970 21031 20974
mp 21026 21029 21032
mp 20959 21022 21033
intro 21034
mp 20962 20976 21035
intro 21036
mp 20965 20966 21037
intro 21038
intro 21039
mp 136 2333 2333
intro 21041
intro 21042
mp 388 2333 21043
intro 21044
dne 21045
mp 136 21040 21046
intro 21047
mp 386 2333 2333
intro 21049
intro 21050
mp 388 2333 21051
intro 21052
dne 21053
mp 386 21048 21054
intro 21055
mp 389 2333 2333
intro 21057
intro 21058
mp 391 2333 21059
intro 21060
dne 21061
mp 389 21056 21062
intro 21063
mp 391 2333 13015
intro 21065
dne 21066
mp 344 21064 21067
intro 21068
mp 392 21069 2333
mp 20942 2333 21070
intro 21071
gen 21072
mp 394 2333 21073
intro 21074
dne 21075
intro 21076
gen 21077
mp 20885 20926 21078
gen 21079
mp 397 20868 21080
intro 21081
+ 5963 1
= 21083 69
imp 21084 89
all 21085
imp 21086 89
= 25 5963
imp 21088 89
all 21089
imp 21090 89
= 128 17351
imp 21092 89
all 21093
imp 21094 89
+ 17351 1
= 21096 5
imp 21097 89
all 21098
imp 21099 89
imp 21100 136
imp 21095 21101
spec 13042 5605 13043
spec 21102 59 21103
= 5 5605
spec 11287 5605 11288
= 1 5963
refl 5605
law 21108
subst 21107 5605 5 5606 21109
mp 21105 21106 21110
mp 21091 21104 21111
= 21096 163
imp 21113 89
all 21114
imp 21115 89
imp 344 21116
imp 18142 21117
= 162 2170
imp 21119 89
all 21120
imp 21121 89
imp 123 21122
imp 11779 21123
all 21124
= 2935 127
imp 21126 89
all 21127
imp 21128 89
+ 4323 1
= 21130 163
imp 21131 89
all 21132
imp 21133 89
imp 123 21134
imp 21129 21135
all 21136
all 21137
spec 172 5 2333
spec 21138 5 21139
spec 21125 51 21140
spec 21118 1 21141
mp 14532 21142 14534
mp 344 21143 2333
mp 21087 21112 21144
intro 21145
gen 21146
gen 21147
mp 375 21082 21148
intro 21149
+ 5511 1
= 21151 19028
imp 21152 89
all 21153
imp 21154 89
= 6831 18
imp 21156 89
all 21157
imp 21158 89
imp 21159 11459
all 21160
spec 181 5 2333
spec 21161 1 21162
spec 179 51 21163
= 184 19028
imp 21165 89
all 21166
imp 21167 89
= 21151 183
imp 21169 89
all 21170
imp 21171 89
+ 5516 1
= 21173 398
imp 21174 89
all 21175
imp 21176 89
= 21173 5
imp 21178 89
all 21179
imp 21180 89
imp 2949 21181
imp 21177 21182
+ 6818 1
= 21184 17
imp 21185 89
all 21186
imp 21187 89
= 21184 5
imp 21189 89
all 21190
imp 21191 89
imp 123 21192
imp 21188 21193
all 21194
spec 140 19028 2333
spec 21195 6 21196
spec 21183 9705 21197
= 19028 6
imp 19031 21181
spec 125 19028 2333
spec 21200 6 21201
subst 20819 6 5498 19043 12519
subst 19031 5498 6 21203 19029
mp 21199 21202 21204
mp 21172 21198 21205
= 7 19028
imp 21207 89
all 21208
imp 21209 89
= 760 183
imp 21211 89
all 21212
imp 21213 89
imp 201 2949
imp 21214 21215
spec 8175 208 8176
spec 21216 9705 21217
mp 188 21218 2333
= 208 9705
spec 11880 9705 11881
subst 19055 9705 231 19054 19068
subst 11879 231 9705 21222 19070
mp 21220 21221 21223
mp 21210 21219 21224
mp 21168 21206 21225
mp 21155 21164 21226
intro 21227
gen 21228
gen 21229
mp 368 21150 21230
intro 21231
= 2172 448
imp 21233 89
all 21234
imp 21235 89
* 127 64
= 21237 69
spec 21234 64 2333
* 142 5616
= 21240 1
* 353 5
* 2170 17
= 21243 6080
refl 21242
law 21245
subst 21244 353 17 2333 21246
= 1 21243
spec 6166 5 6728
subst 21248 21242 21237 21249 21246
subst 21241 21242 69 21247 21250
mp 21238 21239 21251
intro 21252
mp 21236 2333 21253
intro 21254
gen 21255
mp 356 2333 21256
intro 21257
dne 21258
intro 21259
gen 21260
gen 21261
gen 21262
mp 365 21232 21263
intro 21264
+ 9597 1
= 21266 69
imp 21267 89
all 21268
imp 21269 89
= 231 9597
imp 21271 89
all 21272
imp 21273 89
= 21266 5
imp 21275 89
all 21276
imp 21277 89
imp 21278 344
imp 21274 21279
spec 10150 9597 10151
spec 21280 59 21281
= 51 9597
spec 10547 9597 10548
= 1 9597
refl 9597
law 21286
subst 21285 9597 51 9679 21287
mp 21283 21284 21288
mp 21274 21282 21289
= 21266 163
imp 21291 89
all 21292
imp 21293 89
imp 344 21294
imp 589 21295
= 16110 2170
imp 21297 89
all 21298
imp 21299 89
imp 123 21300
imp 459 21301
all 21302
spec 16125 5 16126
spec 21303 51 21304
spec 21296 1 21305
mp 340 21306 2333
mp 344 21307 2333
mp 21270 21290 21308
intro 21309
intro 21310
gen 21311
gen 21312
mp 352 21265 21313
intro 21314
imp 112 335
spec 190 0 2333
spec 21316 1 21317
mp 112 21318 2984
gen 21319
mp 336 21315 21320
intro 21321
= 0 239
imp 21323 89
all 21324
imp 21325 89
imp 21326 89
imp 237 21327
imp 21328 89
= 0 289
imp 21330 89
all 21331
imp 21332 89
imp 21333 89
imp 287 21334
imp 21335 89
imp 1108 21336
= 0 303
imp 21338 89
all 21339
imp 21340 89
imp 21341 89
imp 302 21342
imp 21343 89
imp 10468 21344
imp 21345 89
imp 21337 21346
imp 21347 89
imp 14564 21348
imp 250 21349
all 21350
all 21351
imp 21329 89
imp 21352 21353
imp 21354 89
imp 21355 89
imp 21329 21356
imp 21357 89
imp 21358 89
all 21359
imp 21360 89
spec 328 0 2333
* 51 0
s 21363
= 231 21364
imp 21365 89
all 21366
imp 21367 89
* 1 21364
+ 21369 0
= 0 21370
imp 21371 89
all 21372
imp 21373 89
imp 21374 89
imp 21368 21375
imp 21376 89
* 183 0
s 21378
= 7 21379
imp 21380 89
all 21381
imp 21382 89
* 1 21379
+ 21384 5
= 0 21385
imp 21386 89
all 21387
imp 21388 89
imp 21389 89
imp 21383 21390
imp 21391 89
* 281 0
s 21393
= 280 21394
imp 21395 89
all 21396
imp 21397 89
* 1 21394
+ 21399 6
= 0 21400
imp 21401 89
all 21402
imp 21403 89
imp 21404 89
imp 21398 21405
imp 21406 89
imp 882 21407
= 7 21394
imp 21409 89
all 21410
imp 21411 89
+ 21399 5
= 0 21413
imp 21414 89
all 21415
imp 21416 89
imp 21417 89
imp 21412 21418
imp 21419 89
imp 883 21420
imp 21421 89
imp 21408 21422
imp 21423 89
imp 21392 21424
imp 250 21425
all 21426
all 21427
imp 21377 89
imp 21428 21429
imp 21430 89
imp 21431 89
imp 21377 21432
imp 21433 89
spec 21359 0 2333
= 9664 21364
spec 21366 0 2333
= 9664 1
= 1 21364
= 21364 208
mul0 51
law 21441
refl 21364
law 21443
subst 21440 21363 0 21442 21444
subst 21439 21364 51 21445 21444
subst 21438 51 21364 21446 9668
mp 21436 21437 21447
intro 21448
mp 21368 2333 21449
* 0 21364
+ 21451 0
= 0 21452
spec 21372 0 2333
= 1 21452
= 21452 1
+ 0 0
add0 0
law 21458
= 21452 3245
= 21451 1
* 0 51
spec 49 51 2333
= 21451 48
refl 21451
law 21465
subst 21464 21364 51 21445 21466
subst 21461 21462 0 21463 21467
refl 21452
law 21469
subst 21460 21451 0 21468 21470
subst 21456 21457 0 21459 21471
subst 21455 21452 0 21472 21470
mp 21453 21454 21473
intro 21474
mp 21374 21450 21475
intro 21476
mp 21377 2333 21477
mp 21428 2333 9746
mp 21377 21479 21477
intro 21480
mp 21431 21478 21481
intro 21482
mp 21434 21435 21483
intro 21484
mp 21361 21362 21485
intro 21486
gen 21487
mp 331 21322 21488
intro 21489
spec 8175 1 8176
spec 2951 5 21491
spec 9218 1 9219
mp 123 21493 2333
mp 202 21494 2333
mp 201 21492 21495
mp 219 21496 2333
mp 9728 9729 21497
intro 21498
dne 21499
intro 21500
intro 21501
gen 21502
gen 21503
mp 230 21490 21504
intro 21505
mp 207 20557 2333
= 657 127
imp 21508 89
all 21509
imp 21510 89
spec 21509 1 2333
+ 656 5
= 21513 1
= 1 148
refl 150
law 21516
subst 21515 150 17 2333 21517
subst 7824 17 150 21518 7832
= 21513 143
+ 51 5512
+ 127 208
+ 142 6
= 1 21523
= 21523 1
+ 142 5498
= 21526 1
+ 51 6830
= 21528 231
spec 6193 1 6194
refl 6809
law 21531
subst 21529 128 5512 21530 21532
spec 11937 1 11943
subst 21527 6809 21521 21533 21534
= 21523 143
refl 21522
law 21537
subst 21536 208 231 19070 21538
subst 21525 6808 21521 21535 21539
subst 21524 21522 21521 21540 21538
+ 5478 1
+ 6806 5
= 21543 1
+ 6806 1
= 21545 11936
spec 18489 127 18490
spec 21546 1 21547
subst 21544 6809 21521 21533 21548
= 21513 13
refl 760
law 21551
subst 21550 398 5478 17514 21552
subst 21514 21542 21521 21549 21553
subst 21514 21521 21522 21541 21554
subst 21520 208 5 9781 21555
subst 21514 150 17 21519 21556
mp 2942 21512 21557
intro 21558
mp 21511 2333 21559
intro 21560
gen 21561
mp 211 21507 21562
intro 21563
dne 21564
mp 2945 2333 21565
intro 21566
= 127 128
subst 21568 0 1 3236 6532
subst 8458 25 5 2333 21569
mp 37 2333 21570
intro 21571
dne 21572
mp 2945 2333 21573
intro 21574
mp 207 21567 21575
intro 21576
dne 21577
mp 2945 2333 21578
intro 21579
gen 21580
mp 122 2333 21581
intro 21582
dne 21583
intro 21584
intro 21585
gen 21586
gen 21587
mp 226 21506 21588
intro 21589
imp 201 89
imp 21591 12998
all 21592
imp 221 21593
all 21594
imp 112 89
imp 21596 10147
all 21597
ind 221
mp 112 2333 2984
intro 21600
dne 21601
intro 21602
gen 21603
mp 21598 21599 21604
spec 189 17 11912
imp 20934 463
spec 21607 1 2333
= 657 6
imp 21609 89
all 21610
imp 21611 89
imp 730 21612
spec 190 17 2333
spec 21613 1 21614
mp 136 21615 2333
subst 8172 208 5 9781 21616
mp 2945 2333 21617
intro 21618
mp 387 21608 21619
mp 379 21606 21620
subst 20930 208 5 9781 21621
mp 13033 2333 21622
intro 21623
gen 21624
mp 211 21507 21625
intro 21626
dne 21627
mp 12998 2333 21628
intro 21629
spec 112 6 2333
subst 20872 0 1 3236 21631
mp 12998 2333 21632
intro 21633
mp 207 21630 21634
intro 21635
dne 21636
intro 21637
gen 21638
intro 21639
gen 21640
mp 21595 21605 21641
mp 222 21590 21642
intro 21643
= 208 0
imp 21645 89
= 6 208
imp 21647 89
all 21648
imp 21649 89
imp 21646 21650
imp 213 21651
all 21652
imp 10110 89
= 0 208
imp 21655 89
all 21656
imp 21657 89
imp 21654 21658
ind 213
mp 10110 2333 2478
intro 21661
dne 21662
intro 21663
mp 21659 21660 21664
spec 21648 1 2333
mp 11878 21666 11884
intro 21667
intro 21668
intro 21669
gen 21670
mp 21653 21665 21671
mp 214 21644 21672
intro 21673
mp 201 21492 2333
spec 124 5 10155
subst 2834 5 1 2333 2843
mp 1274 21676 21677
mp 219 21675 21678
mp 9728 9729 21679
intro 21680
intro 21681
gen 21682
gen 21683
mp 205 21674 21684
intro 21685
nz 1
law 21687
+ 5 208
= 21689 11391
+ 1 6
= 21691 3245
= 6 0
imp 21692 21693
+ 1 183
= 21695 13
= 183 5
imp 21696 21697
all 21698
spec 46 208 2333
spec 21699 0 21700
spec 21694 5 21701
+ 17 6
= 21703 1
subst 19013 5 11391 11399 2333
+ 17 5498
= 21706 1
+ 17 231
= 21708 19022
spec 16803 51 16804
spec 21709 1 21710
subst 21707 17968 19010 19020 21711
= 21703 25
refl 21689
law 21714
subst 21713 208 231 19070 21715
subst 21704 17967 19010 21712 21716
subst 21704 19010 7 19048 21717
subst 21704 7 11391 21705 21718
mp 21690 21702 21719
mp 21645 21688 21720
mp 89 2333 21721
intro 21722
gen 21723
mp 194 2333 21724
intro 21725
dne 21726
intro 21727
gen 21728
mp 197 21686 21729
intro 21730
spec 21212 1 2333
+ 398 5
= 21733 208
= 1 150
refl 25
law 21736
subst 21735 25 5 2333 21737
subst 2834 5 25 21738 2843
= 21733 1
+ 51 42
s 25
s 150
= 1 21743
= 21743 1
+ 42 51
+ 7191 51
= 21747 1
+ 1 5476
spec 17969 17 17971
+ 1 5511
+ 5 5516
= 21752 8
refl 21751
law 21754
subst 21753 5511 5476 5515 21755
+ 7191 1
= 21757 16801
spec 22 17 16516
spec 21758 51 21759
subst 21748 21751 21749 21756 21760
subst 21748 21749 21741 21750 21761
s 42
= 1 21747
+ 42 0
s 21765
+ 7191 0
s 21767
= 21768 208
add0 42
law 21770
refl 21766
law 21772
subst 21769 21765 42 21771 21773
addS 42 0
law 21775
subst 21748 21766 21763 21774 21776
refl 21746
law 21778
subst 21764 21746 21763 21777 21779
= 21743 208
refl 21742
law 21782
subst 21781 25 42 7223 21783
subst 21745 21763 21746 21780 21784
subst 21745 21746 21741 21762 21785
subst 21744 21742 21741 21786 21783
+ 5478 5
= 21788 1
+ 51 150
= 21790 231
refl 19022
law 21792
subst 21791 25 42 7223 21793
= 21542 6809
spec 18489 17 18490
spec 21795 1 21796
subst 21789 19022 21741 21794 21797
= 21733 13
refl 184
law 21800
subst 21799 183 5476 5534 21801
subst 21740 19021 21741 21798 21802
subst 21740 21741 21742 21787 21803
subst 21734 25 5 21739 21804
mp 185 21732 21805
intro 21806
mp 21214 2333 21807
intro 21808
gen 21809
mp 122 2333 21810
intro 21811
dne 21812
intro 21813
gen 21814
gen 21815
mp 191 21731 21816
intro 21817
spec 145 1 2333
+ 128 5
= 21820 18
= 6831 128
= 6830 127
imp 21822 21823
= 14051 8
= 11025 5
imp 21825 21826
all 21827
spec 40 128 2333
spec 21828 17 21829
spec 21824 5 21830
+ 6830 17
= 21832 1
+ 1 7191
+ 148 5
= 1 21835
= 21835 1
+ 6770 5
= 21838 1
+ 5 5512
spec 32 127 16819
+ 17 6830
= 21842 25
refl 16801
law 21844
subst 21843 128 5512 21530 21845
+ 6770 1
+ 17 143
= 21847 21848
spec 16474 127 16475
spec 21849 1 21850
subst 21839 16801 21840 21846 21851
subst 21839 21840 21834 21841 21852
= 21835 13
refl 174
law 21855
subst 21854 150 7191 7498 21856
subst 21837 21757 21834 21853 21857
subst 21836 174 21834 21858 21856
+ 5512 5
+ 5 142
+ 21861 17
= 21862 1
+ 1 150
+ 5 148
= 21865 8
refl 21864
law 21867
subst 21866 150 7191 7498 21868
+ 21861 1
= 21870 6812
spec 22 127 16516
spec 21871 5 21872
subst 21863 21864 21834 21869 21873
= 21832 42
refl 21820
law 21876
subst 21875 128 5512 21530 21877
subst 21833 21860 21834 21874 21878
subst 21833 21834 174 21859 21879
subst 21833 174 18 2333 21880
mp 21821 21831 21881
mp 129 21819 21882
intro 21883
mp 147 2333 21884
intro 21885
gen 21886
mp 177 2333 21887
intro 21888
dne 21889
intro 21890
gen 21891
gen 21892
gen 21893
mp 182 21818 21894
intro 21895
+ 1872 1
= 21897 161
imp 21898 89
all 21899
imp 21900 89
+ 6629 1
= 21902 1872
imp 21903 89
all 21904
imp 21905 89
+ 3237 2172
+ 1872 21907
= 21908 161
spec 21904 21907 2333
+ 1906 64
+ 6629 21911
= 21912 1768
= 1 11794
refl 571
law 21915
subst 21914 571 142 2333 21916
subst 15339 142 571 21917 15341
* 11794 5
+ 1906 21919
+ 6629 21920
* 11794 1
= 21921 21922
= 1 6830
refl 128
law 21925
subst 21924 128 17 2333 21926
subst 7824 17 128 21927 7832
= 21921 1
+ 3237 1674
+ 6094 21930
+ 64 21931
* 571 128
* 11794 6830
= 1 21934
= 21934 1
+ 5 464
* 21937 5512
+ 17 266
* 21939 21861
= 21940 1
+ 64 3237
+ 6094 1674
+ 21942 21943
+ 5616 1906
+ 1010 6034
+ 21945 21946
= 21947 1
+ 3237 21943
+ 64 21949
+ 1906 21946
+ 5616 21951
= 21952 17192
+ 1906 6177
+ 1010 18474
= 21954 21955
spec 19474 6094 19475
spec 21956 1674 21957
refl 21950
law 21959
subst 21953 21949 21931 21958 21960
+ 21945 1
+ 5616 18474
= 21962 21963
spec 17298 3237 17299
spec 21964 21943 21965
subst 21948 21950 21932 21961 21966
* 5 5512
* 464 5512
+ 21968 21969
* 17 21861
* 266 21861
+ 21971 21972
= 21973 1
+ 21942 21969
+ 21945 21972
= 21976 21962
= 21972 1
+ 1111 1872
+ 1056 6629
= 21980 1
+ 6094 1872
+ 1010 6629
= 21983 6177
spec 6088 127 6089
refl 21982
law 21986
subst 21984 1872 1674 21985 21987
+ 1 6629
= 21980 21989
refl 21979
law 21991
subst 21990 1111 6094 6105 21992
subst 21981 21982 21943 21988 21993
* 266 8
+ 1056 1058
= 21995 21996
* 614 8
+ 1074 1076
= 21998 21999
all 22000
spec 74 464 2333
spec 22001 1 22002
spec 21997 127 22003
subst 21978 21979 21943 21994 22004
refl 21975
law 22006
subst 21977 21969 21943 22005 22007
+ 1 21972
= 21973 22009
= 21971 1
+ 59 3237
+ 69 1906
= 22013 19314
refl 22012
law 22015
subst 22014 59 64 18534 22016
spec 16582 1 16583
spec 72 127 22018
subst 22011 22012 21942 22017 22019
refl 21970
law 22021
subst 22010 21968 21942 22020 22022
subst 21974 21975 21944 22008 22023
* 21939 1
+ 70 1058
= 22025 22026
* 150 1
+ 353 59
= 22028 22029
all 22030
spec 80 5 2333
spec 22031 464 22032
spec 22027 5512 22033
subst 21941 21970 21944 22024 22034
subst 21941 21944 21932 21967 22035
* 21937 128
* 21939 6830
= 22038 22025
refl 22037
law 22040
subst 22039 128 5512 21530 22041
* 1 6830
= 21934 22043
spec 5453 5 5454
refl 21933
law 22046
subst 22044 571 21937 22045 22047
subst 21936 22037 21938 22042 22048
subst 21936 21938 21932 22036 22049
subst 21935 21933 21932 22050 22047
+ 6094 3237
+ 64 22052
+ 1674 22053
+ 1010 1906
+ 5616 22055
+ 6034 22056
= 22057 1
+ 1674 22052
+ 64 22059
+ 6034 22055
+ 5616 22061
= 22062 17192
= 22061 1
+ 1674 3237
+ 6094 22065
+ 6034 1906
+ 1010 22067
= 22068 6177
+ 6034 1
+ 1 6034
= 22070 22071
spec 15 1674 2333
spec 22072 3237 22073
refl 22066
law 22075
subst 22069 22065 21930 22074 22076
+ 6034 6177
+ 1010 22070
= 22078 22079
+ 4154 8
+ 4154 1
+ 5 22082
= 22081 22083
all 22084
spec 34 1674 2333
spec 22085 6094 22086
spec 22080 3237 22087
subst 22064 22066 21931 22077 22088
refl 22060
law 22090
subst 22063 22059 21931 22089 22091
+ 6034 17192
+ 5616 22070
= 22093 22094
spec 22085 64 22086
spec 22095 22052 22096
subst 22058 22060 21932 22092 22097
* 571 1
+ 3237 22099
+ 1674 22100
+ 6034 21920
= 22102 22070
= 21920 1
+ 64 6094
+ 3237 22105
+ 5616 1010
+ 1906 22107
= 22108 1
+ 3237 6094
+ 64 22110
+ 1906 1010
+ 5616 22112
= 22113 17192
spec 19315 6094 19316
refl 22111
law 22116
subst 22114 22110 22052 22115 22117
+ 1906 17192
= 22119 21963
spec 19474 64 19475
spec 22120 6094 22121
subst 22109 22111 22053 22118 22122
= 21920 18474
= 21919 1
* 21937 1
* 21939 5
= 22127 1
+ 59 1111
+ 69 1056
= 22130 1
+ 64 1111
+ 5616 1056
= 22133 17192
refl 22132
law 22135
subst 22134 1111 6094 6105 22136
= 22130 17022
refl 22129
law 22139
subst 22138 59 64 18534 22140
subst 22131 22132 22105 22137 22141
spec 22027 1 22033
subst 22128 22129 22105 22142 22143
= 21919 64
refl 22099
law 22146
subst 22145 571 21937 22045 22147
subst 22125 22126 22105 22144 22148
refl 22100
law 22150
subst 22124 22099 22105 22149 22151
subst 22104 22106 22053 22123 22152
refl 22101
law 22154
subst 22103 22100 22053 22153 22155
+ 1 21920
= 21921 22157
+ 1872 22100
refl 22159
law 22160
subst 22158 1872 1674 21985 22161
subst 21929 22101 22054 22156 22162
subst 21929 22054 21932 22098 22163
subst 21929 21932 21933 22051 22164
subst 21923 128 17 21928 22165
subst 21913 571 142 21918 22166
mp 21909 21910 22167
intro 22168
mp 21906 2333 22169
intro 22170
gen 22171
mp 131 2333 22172
intro 22173
dne 22174
mp 21901 2333 22175
intro 22176
gen 22177
mp 146 2333 22178
intro 22179
dne 22180
intro 22181
intro 22182
gen 22183
gen 22184
gen 22185
gen 22186
mp 173 21896 22187
intro 22188
+ 6767 1
= 22190 148
imp 22191 89
all 22192
imp 22193 89
+ 1307 1
= 22195 6767
imp 22196 89
all 22197
imp 22198 89
+ 6767 8
= 22200 148
spec 22197 8 2333
+ 1307 18
= 22203 5512
= 22203 11795
= 22203 1
+ 5 6803
+ 1 22207
+ 571 128
+ 11794 6830
= 1 22210
= 22210 1
+ 21937 5512
+ 21939 21861
= 22214 1
+ 1 6803
+ 5 22216
spec 32 6803 16819
+ 464 5512
+ 5 22219
+ 266 21861
+ 17 22221
= 22222 25
= 22221 1
+ 1 6767
+ 5 1307
= 22226 8
spec 5453 127 5454
refl 22225
law 22229
subst 22227 6767 6803 22228 22230
spec 5470 1 5471
spec 6790 127 22232
subst 22224 22225 22216 22231 22233
refl 22220
law 22235
subst 22223 22219 22216 22234 22236
+ 21939 1
+ 17 5439
= 22238 22239
spec 16474 464 16475
spec 22240 5512 22241
subst 22215 22220 22217 22237 22242
subst 22215 22217 22208 22218 22243
+ 21937 128
+ 21939 6830
= 22246 22238
refl 22245
law 22248
subst 22247 128 5512 21530 22249
+ 1 6830
= 22210 22251
refl 22209
law 22253
subst 22252 571 21937 22045 22254
subst 22212 22245 22213 22250 22255
subst 22212 22213 22208 22244 22256
subst 22211 22209 22208 22257 22254
+ 6803 13
+ 142 266
+ 22260 16525
= 22261 1
+ 1 21937
+ 127 22263
+ 5 21939
+ 142 22265
= 22266 1
+ 127 21937
+ 1 22268
+ 142 21939
+ 5 22270
= 22271 8
+ 142 25
= 22273 21848
spec 11941 5 11942
spec 22274 464 22275
refl 22269
law 22277
subst 22272 22268 22207 22276 22278
spec 6813 21937 16957
subst 22267 22269 22208 22279 22280
+ 464 13
+ 127 22282
+ 266 16525
+ 142 22284
= 22285 143
= 22284 1
+ 1 571
+ 5 11794
= 22289 8
refl 22288
law 22291
subst 22290 571 21937 22045 22292
spec 6790 5 22232
subst 22287 22288 22263 22293 22294
refl 22283
law 22296
subst 22286 22282 22263 22295 22297
+ 22260 1
+ 142 5439
= 22299 22300
+ 571 1
= 22302 11938
all 22303
spec 23 127 2333
spec 22304 464 22305
spec 22301 13 22306
subst 22262 22283 22264 22298 22307
subst 22262 22264 22208 22281 22308
+ 6803 8
+ 22260 18
= 22311 22299
refl 22310
law 22313
subst 22312 8 13 16761 22314
+ 1 18
= 22203 22316
refl 22200
law 22318
subst 22317 6767 6803 22228 22319
subst 22206 22310 22259 22315 22320
subst 22206 22259 22208 22309 22321
subst 22206 22208 22209 22258 22322
subst 22205 128 17 21928 22323
subst 22204 571 142 21918 22324
mp 22201 22202 22325
intro 22326
mp 22199 2333 22327
intro 22328
gen 22329
mp 131 2333 22330
intro 22331
dne 22332
mp 22194 2333 22333
intro 22334
gen 22335
mp 146 2333 22336
intro 22337
dne 22338
intro 22339
intro 22340
gen 22341
gen 22342
gen 22343
gen 22344
mp 160 22189 22345
intro 22346
= 6811 17
spec 21127 8 2333
+ 464 18
= 22350 1
= 22350 13
= 1 11025
subst 22353 6830 127 2333 14180
refl 127
law 22355
subst 18281 127 6830 22354 22356
+ 1 21861
+ 11025 5
= 1 22359
= 22359 1
+ 14348 5
= 22362 1
+ 5 6192
spec 32 142 16819
+ 17 571
= 22366 25
spec 6260 1 6261
refl 6812
law 22369
subst 22367 143 6192 22368 22370
+ 14348 1
+ 17 2935
= 22372 22373
spec 16474 142 16475
spec 22374 1 22375
subst 22363 6812 22364 22371 22376
subst 22363 22364 22358 22365 22377
= 22359 13
spec 6260 5 6261
refl 6831
law 22381
subst 22379 6830 21861 22380 22382
subst 22361 21870 22358 22378 22383
subst 22360 6831 22358 22384 22382
+ 142 13
+ 464 16525
= 22387 1
+ 5 11025
= 22389 8
refl 22251
law 22391
subst 22390 6830 21861 22380 22392
spec 6791 1 6792
spec 11940 5 22394
subst 22388 22251 22358 22393 22395
= 22350 2935
refl 6811
law 22398
subst 22397 8 13 16761 22399
subst 22351 22386 22358 22396 22400
subst 22351 22358 6831 22385 22401
subst 22352 6830 127 22357 22402
subst 22351 128 17 21928 22403
mp 22348 22349 22404
intro 22405
mp 21129 2333 22406
intro 22407
gen 22408
mp 131 2333 22409
intro 22410
dne 22411
mp 11459 2333 22412
intro 22413
gen 22414
mp 131 2333 22415
intro 22416
dne 22417
intro 22418
intro 22419
gen 22420
gen 22421
gen 22422
mp 141 22347 22423
intro 22424
= 11391 1
spec 121 0 2333
= 5519 1
subst 22428 5 1 2333 11396
mp 22426 22427 22429
intro 22430
intro 22431
gen 22432
gen 22433
mp 126 22425 22434
intro 22435
= 9705 208
spec 115 51 2333
subst 1272 208 231 19070 11884
subst 19056 231 208 22439 19054
mp 22437 22438 22440
intro 22441
gen 22442
mp 118 22436 22443
intro 22444
spec 110 1 2333
spec 3 1 2333
mp 3 22446 22447
intro 22448
gen 22449
mp 113 22445 22450
intro 22451
= 3245 1
spec 105 0 2333
mp 22453 22454 19060
intro 22455
gen 22456
mp 108 22452 22457
intro 22458
* 1 0
= 22460 0
spec 100 0 2333
mul0 1
law 22463
mp 22461 22462 22464
intro 22465
gen 22466
mp 103 22459 22467
intro 22468
spec 95 1 2333
mp 56 22470 17085
intro 22471
gen 22472
mp 98 22469 22473
intro 22474
spec 90 51 2333
mp 53 22476 16626
intro 22477
gen 22478
mp 93 22475 22479
intro 22480
* 69 208
* 5 208
* 17 22483
= 22482 22484
imp 84 22485
all 22486
* 59 0
* 5 22460
= 22488 22489
ind 84
* 69 0
= 22492 1
= 7545 70
= 1 7553
refl 22460
law 22496
subst 22495 22460 0 22464 22497
refl 7553
law 22499
subst 22494 0 22460 22498 22500
= 1 7545
mul0 5
law 22503
subst 22502 7553 0 22504 22500
subst 2469 7553 22489 22501 22505
mul0 59
law 22507
subst 22493 0 22489 22506 22508
mp 22490 22491 22509
* 448 6
= 22511 1
+ 82 69
* 448 5
+ 22514 448
= 22515 1
+ 83 69
+ 19722 448
= 22518 1
+ 59 5
* 17 22520
+ 69 17
* 127 22522
= 22523 353
* 17 6
= 1 22525
mulS 5 1
law 22527
refl 22483
law 22529
subst 22526 22483 22520 22528 22530
refl 22521
law 22532
subst 22524 22520 22483 22531 22533
= 1 22523
* 127 1625
+ 19722 353
= 22536 22537
spec 6184 59 6185
spec 22538 5 22539
subst 22535 22521 22517 22540 22533
subst 22519 22521 22484 22534 22541
= 22515 18819
refl 22513
law 22544
subst 22543 82 83 2333 22545
subst 22516 22517 22484 22542 22546
mulS 69 1
law 22548
subst 22512 22513 22484 22547 22549
intro 22550
gen 22551
mp 22487 22510 22552
gen 22553
gen 22554
mp 87 22481 22555
intro 22556
* 1336 5
= 22558 1
* 1 18
* 5 1336
= 22561 1
+ 6080 64
+ 3237 5616
= 22564 1
+ 70 64
+ 163 5616
= 22567 2275
spec 66 1 2333
spec 65 5 22569
refl 22566
law 22571
subst 22568 64 59 22570 22572
+ 1 5616
= 22564 22574
spec 65 17 22569
refl 22563
law 22577
subst 22575 6080 70 22576 22578
subst 22565 22566 77 22573 22579
* 5 128
+ 3237 59
= 22581 22582
spec 73 17 16618
spec 22583 5 22584
subst 22562 22563 77 22580 22585
* 1336 1
* 1 1336
= 22587 22588
spec 66 18 2333
spec 22589 1 22590
subst 22559 22560 77 22586 22591
gen 22592
gen 22593
gen 22594
mp 81 22557 22595
intro 22596
* 17 21689
* 17 208
+ 69 22599
= 22598 22600
imp 72 22601
all 22602
* 5 3245
+ 59 7553
= 22604 22605
ind 72
* 17 11391
= 22608 1
= 69 1
+ 59 0
+ 69 0
= 22612 1625
refl 22611
law 22614
subst 22613 0 7553 22505 22615
= 1 22612
add0 59
law 22618
subst 22617 22611 59 22619 22615
subst 22610 22611 22605 22616 22620
= 22608 70
refl 22604
law 22623
subst 22622 3245 1 19060 22624
subst 22609 59 22605 22621 22625
mp 22606 22607 22626
* 127 21703
= 22628 1
* 17 9
s 18
* 127 22631
= 22632 1
+ 68 17
* 127 18
+ 22635 127
= 22636 1
+ 71 17
+ 448 163
+ 22639 127
= 22640 1
+ 70 17
+ 69 22642
+ 163 127
+ 448 22644
+ 448 1
= 22645 22646
* 127 6
= 1 22648
mulS 17 1
law 22650
refl 22599
law 22652
subst 22649 22599 22642 22651 22653
refl 22643
law 22655
subst 22647 22642 22599 22654 22656
+ 22639 1
+ 448 2275
= 22658 22659
+ 6421 5
+ 22661 1
+ 6421 8
= 22662 22663
all 22664
spec 23 69 2333
spec 22665 70 22666
spec 22660 17 22667
subst 22641 22643 22600 22657 22668
= 22636 5512
refl 22634
law 22671
subst 22670 68 71 2333 22672
subst 22637 22638 22600 22669 22673
mulS 17 8
law 22675
subst 22633 22634 22600 22674 22676
= 22628 353
addS 5 1
law 22679
refl 22598
law 22681
subst 22678 21689 9 22680 22682
subst 22629 22630 22600 22677 22683
intro 22684
gen 22685
mp 22603 22627 22686
gen 22687
gen 22688
mp 75 22597 22689
intro 22690
= 22483 20581
imp 65 22692
all 22693
= 22460 48
ind 65
= 7553 1
subst 10838 48 0 10836 10840
subst 22697 0 48 22698 22464
mp 22695 22696 22699
= 22525 1
= 22522 1
+ 64 5
* 6 17
= 1 22704
spec 62 1 2333
spec 61 5 22706
refl 20581
law 22708
subst 22705 20581 22703 22707 22709
= 22522 42
refl 22520
law 22712
subst 22711 59 64 2333 22713
subst 22702 22703 20581 22710 22714
subst 22701 22520 20581 22715 22528
intro 22716
gen 22717
mp 22694 22700 22718
gen 22719
mp 67 22691 22720
intro 22721
* 6 208
+ 22483 208
= 22723 22724
imp 61 22725
all 22726
+ 22460 0
= 20700 22728
ind 61
= 20704 1
+ 7553 0
= 1 22732
add0 22460
law 22734
refl 22728
law 22736
subst 22733 22728 22460 22735 22737
subst 2469 22460 22728 22738 22498
subst 22731 0 22728 22739 20708
mp 22729 22730 22740
* 183 6
= 22742 1
+ 19279 183
= 22744 1
+ 60 6
+ 69 5
+ 22747 183
= 22748 1
+ 60 5
s 22750
+ 22747 17
s 22752
= 22753 1
+ 22520 1
s 22755
+ 22522 5
s 22757
= 22758 1
+ 22520 208
+ 22522 6
= 22761 21691
refl 22760
law 22763
subst 22762 22520 22483 22531 22764
= 1 22761
addS 22520 1
law 22767
subst 22766 22760 22756 22768 22764
subst 22759 22760 22724 22765 22769
= 22753 208
+ 22747 1
+ 1625 5
= 22772 22773
+ 541 1
+ 22646 5
= 22775 22776
all 22777
spec 29 59 2333
spec 22778 1 22779
spec 22774 5 22780
refl 22751
law 22782
subst 22771 22750 22755 22781 22783
subst 22754 22756 22724 22770 22784
addS 60 5
law 22786
subst 22749 22751 22724 22785 22787
= 22744 21695
subst 22789 58 60 2333 20826
subst 22745 22746 22724 22788 22790
mulS 6 1
law 22792
subst 22743 20824 22724 22791 22793
intro 22794
gen 22795
mp 22727 22741 22796
gen 22797
mp 63 22722 22798
intro 22799
* 51 208
= 22801 208
imp 56 22802
all 22803
= 21363 0
ind 56
mp 22805 22806 21442
* 51 6
= 22808 1
+ 55 51
+ 232 51
= 22811 1
+ 55 0
s 22813
+ 232 0
s 22815
= 22816 1
s 55
= 233 208
refl 22818
law 22820
subst 22819 55 1 2333 22821
= 22816 208
add0 55
law 22824
refl 22814
law 22826
subst 22823 22813 55 22825 22827
subst 22817 22818 208 22822 22828
addS 55 0
law 22830
subst 22812 22814 208 22829 22831
mulS 51 1
law 22833
subst 22809 22810 208 22832 22834
intro 22835
gen 22836
mp 22804 22807 22837
mp 57 22800 22838
intro 22839
= 5605 1
+ 22460 1
+ 7553 5
= 22843 1
= 22843 13
refl 22842
law 22846
subst 22845 22460 0 22464 22847
subst 22844 2 1 22447 22848
mulS 1 0
law 22850
subst 22841 22842 1 22849 22851
gen 22852
mp 54 22840 22853
intro 22854
* 0 208
= 22856 0
imp 49 22857
all 22858
= 2845 0
ind 49
mp 22860 22861 2892
* 0 6
= 22863 1
+ 48 0
+ 10837 0
= 22866 1
add0 48
law 22868
subst 22867 48 0 2333 22869
mulS 0 1
law 22871
subst 22864 22865 0 22870 22872
intro 22873
gen 22874
mp 22859 22862 22875
mp 50 22855 22876
intro 22877
= 128 25
imp 22879 7821
= 143 8
= 142 5
imp 22881 22882
all 22883
spec 40 17 2333
spec 22884 5 22885
spec 22880 1 22886
= 150 1
= 7191 1
spec 14 5 19053
subst 22889 13 8 22890 2333
subst 22888 42 8 22891 7223
mp 36 22887 22892
intro 22893
gen 22894
gen 22895
gen 22896
mp 47 22878 22897
intro 22898
+ 17 208
= 22900 21689
imp 22901 37
imp 38 22902
all 22903
= 11391 3245
imp 22905 119
ind 38
subst 22428 3245 1 19060 2333
subst 4480 11391 1 22908 11399
intro 22909
mp 22906 22907 22910
= 21742 9
inj 25 8
law 22913
+ 127 6
= 22915 1
subst 22916 21689 9 22680 2333
= 1 22915
addS 17 1
law 22919
refl 22900
law 22921
subst 22918 22900 21742 22920 22922
subst 21745 22900 9 22917 22923
mp 22912 22914 22924
mp 36 2333 22925
intro 22926
intro 22927
gen 22928
mp 22904 22911 22929
gen 22930
gen 22931
mp 41 22899 22932
intro 22933
+ 127 18
= 22935 1
+ 1336 5
= 22937 1
+ 16525 1
+ 11921 1
= 22940 17219
spec 16474 17 16475
spec 22941 1 22942
= 22937 13
spec 5513 5 5514
refl 19
law 22946
subst 22944 18 16525 22945 22947
subst 22938 22939 31 22943 22948
= 1 22937
+ 1336 1
= 22951 17218
spec 6833 5 6834
spec 22952 1 22953
subst 22950 19 20 22954 22947
subst 22936 19 31 22949 22955
gen 22956
gen 22957
gen 22958
mp 35 22934 22959
intro 22960
+ 17 13
+ 150 17
= 1 22963
spec 6833 1 6834
spec 16473 5 22965
refl 26
law 22967
subst 22964 26 22962 22966 22968
= 22935 128
refl 20
law 22971
subst 22970 8 13 16761 22972
subst 22936 22962 26 22969 22973
subst 22938 20 26 22974 22954
gen 22975
gen 22976
gen 22977
mp 30 22961 22978
intro 22979
+ 18 208
+ 17 21689
= 22981 22982
imp 21 22983
all 22984
+ 8 0
+ 5 3245
= 22986 22987
ind 21
+ 18 0
= 22990 1
= 18 25
refl 3245
law 22993
subst 11392 3245 1 19060 22994
refl 8
law 22996
subst 22992 1 3245 22995 22997
add0 8
law 22999
subst 22991 8 22987 22998 23000
mp 22988 22989 23001
+ 1336 6
= 23003 1
s 19
s 22937
= 23006 1
s 20
s 22935
= 23009 1
+ 17 9
+ 127 22631
= 23012 128
= 1 21703
subst 23014 21689 9 22680 21715
refl 23011
law 23016
subst 23013 9 21689 23015 23017
= 1 23012
addS 17 8
law 23020
subst 23019 23011 23008 23021 23017
subst 23010 23011 22982 23018 23022
= 23006 208
refl 23005
law 23025
subst 23024 19 20 2333 23026
subst 23007 23008 22982 23023 23027
addS 18 1
law 23029
subst 23004 23005 22982 23028 23030
intro 23031
gen 23032
mp 22985 23002 23033
gen 23034
gen 23035
mp 24 22980 23036
intro 23037
= 21689 19005
imp 14 23039
all 23040
= 3245 2
ind 14
+ 0 5
= 1 23044
refl 2
law 23046
subst 23045 2 1 22447 23047
subst 22426 1 2 23048 19060
mp 23042 23043 23049
= 22631 1
s 13
= 1 19008
spec 11 1 2333
spec 10 5 23054
subst 23053 19005 23052 23055 19072
= 22631 208
refl 9
law 23058
subst 23057 8 13 2333 23059
subst 23051 23052 19005 23056 23060
subst 21704 9 19005 23061 22680
intro 23062
gen 23063
mp 23041 23050 23064
gen 23065
mp 16 23038 23066
intro 23067
+ 6 208
s 21689
= 23069 23070
imp 10 23071
all 23072
+ 208 0
= 23074 19057
ind 10
+ 6 0
= 23077 1
subst 21647 1 3245 22995 11884
add0 208
law 23080
subst 23078 208 19057 23079 23081
mp 23075 23076 23082
+ 183 6
= 23084 1
s 7
s 19011
= 23087 1
s 9
s 22631
= 23090 208
refl 23089
law 23092
subst 23091 9 21689 23015 23093
= 23087 208
refl 23086
law 23096
subst 23095 7 9 2333 23097
subst 23088 23089 23070 23094 23098
addS 6 1
law 23100
subst 23085 23086 23070 23099 23101
intro 23102
gen 23103
mp 23073 23083 23104
gen 23105
mp 12 23068 23106
intro 23107
+ 0 208
= 23109 208
imp 3 23110
all 23111
= 21457 0
ind 3
mp 23113 23114 21459
+ 0 6
= 23116 1
s 2
s 23044
= 23119 208
refl 23118
law 23121
subst 23120 2 1 2333 23122
addS 0 1
law 23124
subst 23117 23118 208 23123 23125
intro 23126
gen 23127
mp 23112 23115 23128
mp 4 23108 23129"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n0) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))) → False)) → False) → False)) → False)))))))) → (((∀ n0 : Nat, ((∀ n1 : Nat, (((((n0 = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False))) → False)) → False)) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False))) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False))) → False)) → False)) → False)) → False) → (n1 = n2)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((n0 = 0) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False))) → False)) → False)) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → ((((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False))) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False))))) → ((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (((((n0 = 0) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False))) → False)) → False)) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))) → False)) → False) → False)) → False)))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n1)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n0)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5)))))))))))) → ((∀ n0 : Nat, (∃ n1 : Nat, (((n0 = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5)))))))))) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6)))))))))) → (∃ n3 : Nat, ((n1 + n3) = n2))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6)))))))))) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7)))))))))) → (∃ n4 : Nat, ((n1 + n4) = n3))))))) → ((((n0 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6)))))))))) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7)))))))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))) → (n1 = n2)))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((n0 = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6)))))))))) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7)))))))))) → (∃ n4 : Nat, ((n1 + n4) = n3))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ (((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∃ n3 : Nat, ((n1 * n3) = n2))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6)))))))))) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7)))))))))) → (∃ n4 : Nat, ((n1 + n4) = n3))))) → ((∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))))) → (∃ n3 : Nat, ((n1 * n3) = n2))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = 0) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5)))))))))) ∧ (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6)))))))))) → (∃ n3 : Nat, ((n1 + n3) = n2))))))) → (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + (n0 * n4)) = ((Nat.succ 0) + (n0 * n5))))))))))))))))) :=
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
