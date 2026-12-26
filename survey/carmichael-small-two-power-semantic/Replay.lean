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
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n4
s 4
v n1
* 5 6
s 7
= 3 8
bot
imp 9 10
all 11
imp 12 10
v n2
* 2 8
+ 15 0
= 14 16
imp 17 10
all 18
imp 19 10
imp 20 10
imp 13 21
imp 22 10
s 14
+ 24 2
v n6
= 25 26
imp 27 10
all 28
imp 29 10
s 6
+ 31 2
v n7
* 24 33
s 34
= 32 35
imp 36 10
all 37
imp 38 10
v n8
* 2 35
+ 41 6
= 40 42
imp 43 10
all 44
imp 45 10
imp 46 10
imp 39 47
imp 48 10
* 24 0
s 50
= 32 51
imp 52 10
all 53
imp 54 10
* 2 51
+ 56 6
= 4 57
imp 58 10
all 59
imp 60 10
imp 61 10
imp 55 62
imp 63 10
imp 49 64
imp 30 65
all 66
all 67
imp 68 10
imp 23 69
imp 70 10
imp 71 10
all 72
imp 73 10
imp 74 10
all 75
imp 76 10
all 77
all 78
all 79
all 80
v n5
+ 82 2
z
s 84
s 85
= 83 86
imp 87 10
all 88
imp 89 10
+ 86 2
* 85 6
s 92
= 91 93
imp 94 10
all 95
imp 96 10
* 2 93
+ 98 85
= 14 99
imp 100 10
all 101
imp 102 10
imp 103 10
imp 97 104
imp 105 10
v n9
= 25 107
imp 108 10
all 109
imp 110 10
* 6 86
s 112
+ 113 2
s 24
* 115 0
s 116
= 114 117
imp 118 10
all 119
imp 120 10
* 2 117
+ 122 112
= 4 123
imp 124 10
all 125
imp 126 10
imp 127 10
imp 121 128
imp 129 10
imp 64 130
imp 111 131
all 132
all 133
s 26
+ 135 2
s 33
* 137 6
s 138
= 136 139
imp 140 10
all 141
imp 142 10
* 2 139
+ 144 26
= 14 145
imp 146 10
all 147
imp 148 10
imp 149 10
imp 143 150
imp 151 10
imp 152 10
imp 134 153
imp 154 10
imp 155 10
imp 106 156
imp 157 10
imp 158 10
all 159
imp 160 10
imp 161 10
all 162
imp 163 10
= 0 84
= 14 84
imp 165 166
+ 85 2
= 168 4
imp 169 10
all 170
imp 171 10
= 168 0
imp 173 10
all 174
imp 175 10
* 6 2
= 177 33
imp 178 10
all 179
imp 180 10
= 177 0
imp 182 10
all 183
imp 184 10
= 2 85
imp 185 186
imp 181 187
all 188
* 6 26
s 190
+ 191 2
= 192 117
imp 193 10
all 194
imp 195 10
+ 122 190
= 4 197
imp 198 10
all 199
imp 200 10
imp 201 10
imp 196 202
imp 203 10
imp 64 204
imp 111 205
all 206
all 207
= 3 139
imp 209 10
all 210
imp 211 10
+ 144 0
= 14 213
imp 214 10
all 215
imp 216 10
imp 217 10
imp 212 218
imp 219 10
imp 220 10
imp 208 221
imp 222 10
imp 223 10
imp 106 224
imp 225 10
imp 226 10
all 227
imp 228 10
imp 229 10
all 230
imp 231 10
* 33 6
+ 14 233
* 33 2
+ 85 235
= 234 236
imp 237 10
all 238
imp 239 10
imp 240 10
all 241
imp 242 10
imp 232 243
imp 189 244
all 245
all 246
imp 247 10
imp 176 248
imp 249 10
= 168 6
imp 251 10
all 252
imp 253 10
= 177 40
imp 255 10
all 256
imp 257 10
imp 258 187
all 259
= 25 33
imp 261 10
all 262
imp 263 10
imp 264 205
all 265
all 266
s 82
* 268 6
s 269
= 3 270
imp 271 10
all 272
imp 273 10
* 2 270
+ 275 0
= 14 276
imp 277 10
all 278
imp 279 10
imp 280 10
imp 274 281
imp 282 10
imp 283 10
imp 267 284
imp 285 10
imp 286 10
imp 106 287
imp 288 10
imp 289 10
all 290
imp 291 10
imp 292 10
all 293
imp 294 10
* 40 6
+ 14 296
* 40 2
+ 85 298
= 297 299
imp 300 10
all 301
imp 302 10
imp 303 10
all 304
imp 305 10
imp 295 306
imp 260 307
all 308
all 309
imp 310 10
imp 254 311
imp 312 10
+ 4 2
= 314 6
imp 315 10
all 316
imp 317 10
imp 313 318
all 319
imp 320 10
imp 250 321
imp 322 10
imp 172 323
imp 324 10
imp 167 325
imp 326 10
= 168 82
imp 328 10
all 329
imp 330 10
+ 85 6
= 332 4
imp 331 333
= 83 85
imp 335 10
all 336
imp 337 10
= 6 84
imp 338 339
imp 340 10
imp 334 341
imp 342 10
imp 30 131
all 344
all 345
imp 23 10
imp 346 347
imp 348 10
imp 349 10
imp 106 350
imp 351 10
imp 352 10
all 353
imp 354 10
imp 355 10
all 356
imp 357 10
= 14 2
imp 358 359
imp 343 360
imp 327 361
imp 164 362
imp 90 363
all 364
all 365
all 366
all 367
all 368
= 85 84
= 2 84
imp 370 371
= 168 85
imp 373 10
all 374
imp 375 10
= 177 85
imp 377 10
all 378
imp 379 10
imp 380 187
all 381
+ 14 92
* 85 2
+ 85 384
= 383 385
imp 386 10
all 387
imp 388 10
imp 389 10
all 390
imp 391 10
imp 295 392
imp 382 393
all 394
all 395
imp 396 10
imp 254 397
imp 398 10
+ 14 2
= 400 6
imp 401 10
all 402
imp 403 10
imp 399 404
all 405
imp 406 10
imp 399 407
imp 408 10
imp 376 409
imp 410 10
imp 372 411
imp 412 10
imp 413 186
all 414
= 86 84
imp 416 371
= 168 86
imp 418 10
all 419
imp 420 10
= 177 86
imp 422 10
all 423
imp 424 10
imp 425 187
all 426
* 86 6
+ 14 428
* 86 2
+ 85 430
= 429 431
imp 432 10
all 433
imp 434 10
imp 435 10
all 436
imp 437 10
imp 295 438
imp 427 439
all 440
all 441
imp 442 10
imp 254 443
imp 444 10
imp 445 404
all 446
imp 447 10
imp 445 448
imp 449 10
imp 421 450
imp 451 10
imp 417 452
imp 453 10
imp 454 186
all 455
s 86
s 457
= 458 84
imp 459 371
= 168 458
imp 461 10
all 462
imp 463 10
= 177 458
imp 465 10
all 466
imp 467 10
imp 468 187
all 469
* 458 6
+ 14 471
* 458 2
+ 85 473
= 472 474
imp 475 10
all 476
imp 477 10
imp 478 10
all 479
imp 480 10
imp 295 481
imp 470 482
all 483
all 484
imp 485 10
imp 254 486
imp 487 10
imp 488 404
all 489
imp 490 10
imp 488 491
imp 492 10
imp 464 493
imp 494 10
imp 460 495
imp 496 10
= 2 86
imp 497 498
all 499
imp 500 10
imp 456 501
imp 502 10
imp 503 10
imp 415 504
imp 505 10
imp 506 10
imp 369 507
imp 508 10
imp 509 10
imp 81 510
imp 511 10"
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
= 231 6
imp 232 89
all 233
imp 234 89
all 235
= 231 17
imp 237 89
all 238
imp 239 89
= 231 5
imp 241 89
all 242
imp 243 89
= 231 69
imp 245 89
all 246
imp 247 89
imp 244 248
imp 240 249
all 250
all 251
* 127 1
= 253 17
imp 254 89
all 255
imp 256 89
= 253 69
imp 258 89
all 259
imp 260 89
imp 257 261
all 262
all 263
all 264
imp 188 123
all 266
all 267
= 25 69
imp 269 89
all 270
imp 271 89
imp 244 272
all 273
all 274
= 8 127
imp 276 89
all 277
imp 278 89
= 59 17
imp 280 89
all 281
imp 282 89
imp 279 283
imp 244 284
all 285
imp 136 89
imp 286 287
imp 288 89
imp 289 89
imp 244 290
imp 291 89
imp 292 89
all 293
imp 294 89
all 295
all 296
s 127
= 7 298
imp 299 89
all 300
imp 301 89
* 298 1
+ 303 5
= 304 17
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 311 89
all 312
imp 313 89
all 314
all 315
* 183 127
s 317
= 7 318
imp 319 89
all 320
imp 321 89
* 318 1
+ 323 5
= 324 142
imp 325 89
all 326
imp 327 89
imp 328 89
imp 322 329
imp 330 89
* 1 318
+ 332 5
= 142 333
imp 334 89
all 335
imp 336 89
imp 337 89
imp 322 338
imp 339 89
imp 331 340
all 341
all 342
all 343
all 344
imp 340 89
all 346
imp 347 89
all 348
all 349
all 350
imp 244 212
all 352
* 5 5
* 5 354
s 355
= 58 356
imp 357 89
all 358
imp 359 89
imp 244 360
all 361
* 127 17
* 363 59
* 163 70
= 364 365
all 366
all 367
all 368
all 369
= 231 142
imp 371 89
all 372
imp 373 89
= 8 142
imp 375 89
all 376
imp 377 89
v n5
= 59 379
imp 380 89
all 381
imp 382 89
imp 378 383
imp 244 384
all 385
= 25 127
imp 387 89
all 388
imp 389 89
= 7 17
imp 391 89
all 392
imp 393 89
* 183 379
s 395
* 396 5
* 298 379
s 398
* 399 1
s 400
= 397 401
imp 402 89
all 403
imp 404 89
imp 405 89
all 406
imp 407 89
imp 394 408
imp 390 409
imp 386 410
imp 374 411
all 412
all 413
all 414
all 415
s 70
* 5 417
+ 418 1
* 17 419
s 420
s 69
* 422 417
= 421 423
all 424
all 425
all 426
= 59 127
imp 428 89
all 429
imp 430 89
imp 219 431
imp 244 432
all 433
= 7 127
imp 435 89
all 436
imp 437 89
* 6 142
s 439
* 440 1
* 298 142
s 442
* 443 17
s 444
= 441 445
imp 446 89
all 447
imp 448 89
imp 438 449
all 450
imp 451 89
all 452
imp 453 89
imp 434 454
imp 240 455
all 456
all 457
s 303
+ 363 5
* 459 460
+ 17 461
* 1 460
+ 463 17
* 464 298
+ 465 5
= 462 466
all 467
all 468
all 469
all 470
= 184 443
imp 472 89
all 473
imp 474 89
* 1 443
+ 476 17
= 379 477
imp 478 89
all 479
imp 480 89
imp 481 89
imp 475 482
imp 483 89
* 443 1
= 485 5
imp 486 89
all 487
imp 488 89
+ 379 5
= 490 477
imp 491 89
all 492
imp 493 89
imp 494 89
imp 475 495
imp 496 89
imp 489 497
imp 484 498
all 499
all 500
all 501
all 502
all 503
= 231 127
imp 505 89
all 506
imp 507 89
= 59 142
imp 509 89
all 510
imp 511 89
imp 279 512
imp 244 513
all 514
= 5 477
imp 516 89
all 517
imp 518 89
imp 519 89
imp 475 520
imp 521 89
= 184 379
imp 523 89
all 524
imp 525 89
v n6
* 183 527
s 528
= 7 529
imp 530 89
all 531
imp 532 89
v n7
* 1 529
+ 535 5
= 534 536
imp 537 89
all 538
imp 539 89
imp 540 89
imp 533 541
imp 542 89
= 127 536
imp 544 89
all 545
imp 546 89
imp 547 89
imp 533 548
imp 549 89
imp 543 550
imp 526 551
all 552
all 553
imp 554 89
imp 522 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 279 560
imp 515 561
imp 508 562
all 563
all 564
all 565
all 566
imp 340 378
all 568
all 569
all 570
all 571
imp 215 394
all 573
all 574
s 142
+ 576 1
s 379
= 577 578
imp 579 89
all 580
imp 581 89
* 576 5
+ 583 127
= 584 379
* 576 1
+ 586 17
= 587 379
imp 588 219
imp 585 589
imp 582 590
all 591
all 592
all 593
all 594
all 595
all 596
= 184 298
imp 598 89
all 599
imp 600 89
+ 303 17
= 602 142
imp 603 89
all 604
imp 605 89
imp 606 89
imp 601 607
imp 608 89
= 304 142
imp 610 89
all 611
imp 612 89
imp 613 89
imp 302 614
imp 615 89
imp 616 119
imp 609 617
all 618
all 619
all 620
all 621
imp 340 331
all 623
all 624
all 625
all 626
= 7 443
imp 628 89
all 629
imp 630 89
+ 476 5
= 379 632
imp 633 89
all 634
imp 635 89
imp 636 89
imp 631 637
imp 638 89
imp 639 119
imp 484 640
all 641
all 642
all 643
all 644
all 645
= 143 5
imp 647 89
all 648
imp 649 89
* 183 142
s 651
= 7 652
imp 653 89
all 654
imp 655 89
* 1 652
+ 657 5
= 127 658
imp 659 89
all 660
imp 661 89
imp 662 89
imp 656 663
imp 664 89
imp 543 665
imp 526 666
all 667
all 668
imp 669 89
all 670
imp 671 89
imp 650 672
imp 286 673
imp 244 674
all 675
all 676
all 677
all 678
+ 298 1
s 583
= 680 681
imp 682 89
all 683
imp 684 89
* 1 681
+ 686 127
= 17 687
imp 688 89
all 689
imp 690 89
imp 691 89
imp 685 692
imp 693 89
= 184 527
imp 695 89
all 696
imp 697 89
* 183 534
s 699
= 7 700
imp 701 89
all 702
imp 703 89
v n8
* 1 700
+ 706 5
= 705 707
imp 708 89
all 709
imp 710 89
imp 711 89
imp 704 712
imp 713 89
imp 714 340
imp 698 715
all 716
all 717
imp 718 89
imp 694 719
imp 720 89
imp 721 89
all 722
imp 723 89
imp 724 89
all 725
imp 726 89
all 727
all 728
all 729
all 730
s 51
+ 732 1
* 51 5
s 734
= 733 735
imp 736 89
all 737
imp 738 89
* 1 735
+ 740 51
= 17 741
imp 742 89
all 743
imp 744 89
imp 745 89
imp 739 746
imp 747 89
= 184 0
imp 749 89
all 750
imp 751 89
* 5 527
s 753
+ 754 1
s 183
* 756 127
s 757
= 755 758
imp 759 89
all 760
imp 761 89
* 1 758
+ 763 753
= 142 764
imp 765 89
all 766
imp 767 89
imp 768 89
imp 762 769
imp 770 89
imp 340 771
imp 752 772
all 773
all 774
= 680 735
imp 776 89
all 777
imp 778 89
+ 740 127
= 17 780
imp 781 89
all 782
imp 783 89
imp 784 89
imp 779 785
imp 786 89
imp 787 89
imp 775 788
imp 789 89
imp 790 89
imp 748 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
= 1 51
imp 799 800
all 801
all 802
s 527
= 184 804
imp 805 89
all 806
imp 807 89
* 5 534
s 809
+ 810 1
= 811 758
imp 812 89
all 813
imp 814 89
+ 763 809
= 142 816
imp 817 89
all 818
imp 819 89
imp 820 89
imp 815 821
imp 822 89
imp 340 823
imp 808 824
all 825
all 826
s 576
* 828 5
s 829
= 680 830
imp 831 89
all 832
imp 833 89
* 1 830
+ 835 127
= 17 836
imp 837 89
all 838
imp 839 89
imp 840 89
imp 834 841
imp 842 89
imp 843 89
imp 827 844
imp 845 89
imp 846 89
imp 748 847
imp 848 89
imp 849 89
all 850
imp 851 89
imp 852 89
all 853
imp 854 89
= 184 534
imp 856 89
all 857
imp 858 89
* 5 705
s 860
+ 861 1
= 862 758
imp 863 89
all 864
imp 865 89
+ 763 860
= 142 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 866 872
imp 873 89
imp 340 874
imp 859 875
all 876
all 877
* 578 5
s 879
= 680 880
imp 881 89
all 882
imp 883 89
* 1 880
+ 885 127
= 17 886
imp 887 89
all 888
imp 889 89
imp 890 89
imp 884 891
imp 892 89
imp 893 89
imp 878 894
imp 895 89
imp 896 89
imp 748 897
imp 898 89
imp 899 89
all 900
imp 901 89
imp 902 89
all 903
imp 904 89
* 1 127
= 5 906
imp 907 89
imp 905 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 855 913
all 914
all 915
all 916
= 577 880
imp 918 89
all 919
imp 920 89
+ 885 142
= 17 922
imp 923 89
all 924
imp 925 89
imp 926 89
imp 921 927
imp 928 89
imp 929 89
imp 878 930
imp 931 89
imp 932 89
imp 748 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 905 119
imp 941 942
all 943
all 944
all 945
all 946
* 183 705
s 948
= 7 949
imp 950 89
all 951
imp 952 89
v n9
* 1 949
+ 955 5
= 954 956
imp 957 89
all 958
imp 959 89
imp 960 89
imp 953 961
imp 962 89
imp 963 543
imp 526 964
all 965
all 966
= 184 127
imp 968 89
all 969
imp 970 89
= 379 658
imp 972 89
all 973
imp 974 89
imp 975 89
imp 656 976
imp 977 89
imp 978 543
imp 971 979
imp 967 980
all 981
all 982
all 983
all 984
all 985
all 986
all 987
imp 698 824
all 989
all 990
imp 694 89
imp 991 992
imp 993 89
imp 994 89
imp 748 995
imp 996 89
imp 997 89
all 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
* 127 379
s 1004
+ 1005 1
= 1006 830
imp 1007 89
all 1008
imp 1009 89
+ 835 1004
= 17 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1010 1016
imp 1017 89
imp 1018 89
imp 827 1019
imp 1020 89
imp 1021 89
imp 748 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 1003 1030
all 1031
all 1032
all 1033
* 5 379
s 1035
+ 1036 1
= 1037 758
imp 1038 89
all 1039
imp 1040 89
+ 763 1035
= 142 1042
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
imp 1041 1047
imp 1048 89
imp 340 1049
imp 752 1050
all 1051
all 1052
imp 748 89
imp 1053 1054
imp 1055 89
imp 1056 89
imp 748 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
all 1065
= 184 51
imp 1067 89
all 1068
imp 1069 89
imp 1070 1050
all 1071
all 1072
* 732 5
s 1074
= 680 1075
imp 1076 89
all 1077
imp 1078 89
* 1 1075
+ 1080 127
= 17 1081
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
imp 1079 1086
imp 1087 89
imp 1088 89
imp 1073 1089
imp 1090 89
imp 1091 89
imp 748 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
all 1100
= 184 732
imp 1102 89
all 1103
imp 1104 89
imp 1105 1050
all 1106
all 1107
* 127 127
s 1109
+ 1110 1
s 732
* 1112 5
s 1113
= 1111 1114
imp 1115 89
all 1116
imp 1117 89
* 1 1114
+ 1119 1109
= 17 1120
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
imp 1118 1125
imp 1126 89
imp 1127 89
imp 1108 1128
imp 1129 89
imp 1130 89
imp 748 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
all 1139
+ 69 1
= 1141 127
imp 1142 89
imp 438 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 244 1151
all 1152
all 1153
= 17 0
= 5 0
imp 1155 1156
= 7 142
imp 1158 89
all 1159
imp 1160 89
+ 363 1
= 1162 142
imp 1163 89
imp 1161 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 508 1169
imp 1170 89
imp 1157 1171
imp 1172 89
imp 1145 1173
all 1174
all 1175
all 1176
all 1177
imp 1156 206
imp 240 1148
imp 1180 89
imp 1179 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
all 1186
all 1187
= 1 127
imp 1155 1189
+ 253 5
= 1191 142
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 438 1196
imp 1197 89
imp 508 1198
imp 1199 89
imp 1190 1200
imp 1201 89
imp 1145 1202
all 1203
all 1204
all 1205
all 1206
= 1 17
imp 1156 1208
+ 70 5
= 1210 127
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
imp 394 1215
imp 1216 89
imp 240 1217
imp 1218 89
imp 1209 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
all 1224
all 1225
= 732 0
= 1 5
imp 1227 1228
= 231 732
imp 1230 89
all 1231
imp 1232 89
= 7 732
imp 1234 89
all 1235
imp 1236 89
* 732 1
+ 1238 5
= 1239 17
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
imp 1237 1244
imp 1245 89
imp 1233 1246
imp 1247 89
imp 1229 1248
imp 1249 89
imp 207 800
imp 1250 1251
all 1252
all 1253
+ 1 1
= 5 1255
imp 1256 89
all 1257
imp 1258 89
= 1238 5
imp 1260 89
all 1261
imp 1262 89
imp 1259 1263
imp 1263 1259
imp 1265 89
imp 1264 1266
imp 1267 89
all 1268
= 8 0
imp 1270 89
all 1271
imp 1272 89
imp 1273 206
all 1274
= 253 18
imp 1276 89
all 1277
imp 1278 89
= 253 5
imp 1280 89
all 1281
imp 1282 89
imp 1279 1283
imp 257 1284
all 1285
all 1286
all 1287
imp 1279 257
imp 1283 1289
all 1290
all 1291
all 1292
+ 17 163
+ 0 253
= 1294 1295
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
= 70 5
imp 1303 89
all 1304
imp 1305 89
imp 1302 1306
all 1307
all 1308
* 142 5
+ 127 1310
* 142 1
+ 17 1312
= 1311 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
+ 17 1310
+ 127 1312
= 1321 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1320 1329
all 1330
all 1331
all 1332
= 680 379
imp 1334 89
all 1335
imp 1336 89
* 142 127
+ 1338 17
= 1339 379
imp 1340 89
imp 1337 1341
imp 1342 89
= 7 379
imp 1344 89
all 1345
imp 1346 89
+ 1310 1
= 1348 379
imp 1349 89
imp 1347 1350
imp 1351 89
= 127 5
= 17 1
imp 1354 89
imp 1353 1355
imp 1356 89
imp 1352 1357
imp 1343 1358
all 1359
all 1360
all 1361
all 1362
all 1363
all 1364
imp 1202 1145
imp 1173 1366
imp 508 1367
all 1368
all 1369
all 1370
all 1371
imp 1202 1142
imp 1173 1373
all 1374
all 1375
all 1376
all 1377
+ 142 253
= 1294 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1221 1386
all 1387
all 1388
all 1389
imp 207 123
imp 1306 1391
all 1392
all 1393
+ 17 142
* 379 5
+ 1395 1396
+ 17 127
* 379 1
+ 1398 1399
= 1397 1400
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
+ 142 1396
+ 127 1399
= 1408 1409
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1407 1416
all 1417
all 1418
all 1419
all 1420
imp 1416 1407
all 1422
all 1423
all 1424
all 1425
imp 1306 1302
all 1427
all 1428
+ 127 17
+ 1430 1312
= 1311 1431
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 1283
imp 1283 1438
imp 1440 89
imp 1439 1441
imp 1442 89
all 1443
all 1444
all 1445
+ 1398 1
= 1447 5
imp 1448 89
all 1449
imp 1450 89
imp 201 1451
imp 1320 1452
all 1453
all 1454
all 1455
+ 5 127
= 184 1457
imp 1458 89
all 1459
imp 1460 89
imp 1461 123
imp 1320 1462
all 1463
all 1464
all 1465
imp 438 119
imp 971 1467
imp 1320 1468
all 1469
all 1470
all 1471
+ 127 1396
+ 17 1399
= 1473 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
= 1408 1474
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1481 1488
imp 1416 1489
all 1490
all 1491
all 1492
all 1493
+ 17 253
= 1294 1495
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
all 1502
all 1503
* 0 5
+ 127 1505
+ 17 48
= 1506 1507
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 1514 119
imp 119 1514
imp 1516 89
imp 1515 1517
imp 1518 89
all 1519
all 1520
= 142 0
= 5 127
imp 1522 1523
= 231 379
imp 1525 89
all 1526
imp 1527 89
+ 1399 17
= 1529 142
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
imp 526 1534
imp 1535 89
imp 1528 1536
imp 1537 89
imp 1524 1538
imp 1539 89
imp 1522 1208
+ 1399 5
= 1542 127
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
imp 1347 1547
imp 1548 89
imp 1528 1549
imp 1550 89
imp 1541 1551
imp 1552 89
* 527 5
+ 379 1554
* 527 1
+ 142 1556
= 1555 1557
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1564 119
imp 119 1564
imp 1566 89
imp 1565 1567
imp 1568 89
imp 1553 1569
imp 1540 1570
all 1571
all 1572
all 1573
all 1574
all 1575
imp 1155 1523
+ 253 17
= 1578 142
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 971 1583
imp 1584 89
imp 508 1585
imp 1586 89
imp 1577 1587
imp 1588 89
imp 1202 119
imp 1589 1590
all 1591
all 1592
all 1593
all 1594
= 1210 0
imp 1596 89
all 1597
imp 1598 89
imp 1599 89
imp 394 1600
imp 1601 89
imp 240 1602
imp 1603 89
imp 1179 1604
imp 1605 89
imp 1606 206
all 1607
all 1608
= 70 127
imp 1610 89
all 1611
imp 1612 89
imp 206 1613
imp 1613 206
imp 1615 89
imp 1614 1616
imp 1617 89
imp 1221 1618
all 1619
all 1620
all 1621
+ 142 69
+ 127 70
= 1623 1624
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1156 1189
= 1210 142
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
imp 394 1637
imp 1638 89
imp 240 1639
imp 1640 89
imp 1632 1641
imp 1642 89
imp 1643 1208
all 1644
imp 201 1645
imp 1631 1646
all 1647
all 1648
all 1649
imp 1250 206
all 1651
imp 1259 1652
imp 1652 1259
imp 1654 89
imp 1653 1655
imp 1656 89
all 1657
imp 1259 89
imp 1250 800
all 1660
imp 1659 1661
imp 1661 1659
imp 1663 89
imp 1662 1664
imp 1665 89
all 1666
+ 1074 51
= 1238 1668
imp 1669 89
all 1670
all 1671
imp 1671 89
imp 1673 89
all 1674
= 1668 1255
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
+ 1238 51
= 5 1682
imp 1683 89
all 1684
imp 1685 89
imp 1659 1686
imp 1686 1659
imp 1688 89
imp 1687 1689
imp 1690 89
all 1691
imp 283 800
imp 431 1693
all 1694
imp 431 800
imp 283 1696
all 1697
imp 1695 1698
all 1699
all 1700
= 48 5
imp 1702 89
all 1703
imp 1704 89
imp 1705 206
all 1706
imp 283 119
imp 1306 1708
all 1709
all 1710
= 59 51
imp 1712 89
all 1713
imp 1714 89
imp 1715 800
all 1716
+ 363 51
= 59 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 1693
all 1723
all 1724
all 1725
= 59 732
imp 1727 89
all 1728
imp 1729 89
imp 1730 1693
all 1731
imp 1732 1686
imp 1686 1732
imp 1734 89
imp 1733 1735
imp 1736 89
all 1737
imp 1306 1283
imp 257 1739
all 1740
all 1741
all 1742
imp 512 1693
all 1744
imp 1695 1745
imp 257 1746
all 1747
all 1748
all 1749
= 1312 127
imp 1751 89
all 1752
imp 1753 89
imp 1320 1481
imp 1754 1755
all 1756
all 1757
all 1758
all 1759
* 127 142
+ 1761 69
+ 51 70
= 1762 1763
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1770 1695
all 1771
all 1772
all 1773
s 1112
= 1775 0
imp 1776 206
= 231 1775
imp 1778 89
all 1779
imp 1780 89
= 59 1775
imp 1782 89
all 1783
imp 1784 89
imp 1785 1696
all 1786
imp 859 772
all 1788
all 1789
imp 1790 894
imp 1791 89
imp 1792 89
imp 748 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
* 1775 5
+ 17 1802
* 1775 1
+ 51 1804
= 1803 1805
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1801 1812
imp 1787 1813
all 1814
all 1815
imp 1816 89
imp 244 1817
imp 1818 89
imp 1819 123
all 1820
imp 1821 89
imp 1819 1822
imp 1823 89
imp 1781 1824
imp 1825 89
imp 1777 1826
imp 1827 89
= 1 732
imp 1828 1829
all 1830
= 128 1430
imp 1832 89
all 1833
imp 1834 89
= 25 18
imp 1835 1836
+ 1430 1
= 1838 127
imp 1839 89
all 1840
imp 1841 89
imp 1842 206
imp 1843 89
imp 1837 1844
imp 1845 89
imp 1846 1228
all 1847
all 1848
all 1849
imp 1227 206
imp 1730 1696
all 1852
+ 17 1074
+ 51 1238
= 1854 1855
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1801 1862
imp 1853 1863
all 1864
all 1865
imp 1866 89
imp 244 1867
imp 1868 89
imp 1869 123
all 1870
imp 1871 89
imp 1869 1872
imp 1873 89
imp 1233 1874
imp 1875 89
imp 1851 1876
imp 1877 89
imp 1878 800
all 1879
imp 390 216
imp 132 206
imp 1882 89
imp 1881 1883
imp 1884 89
imp 1885 1882
all 1886
all 1887
all 1888
+ 127 734
+ 17 55
= 1890 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
all 1898
all 1899
= 51 0
imp 1901 206
= 231 51
imp 1903 89
all 1904
imp 1905 89
imp 1715 1696
all 1907
+ 17 734
+ 51 55
= 1909 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1801 1917
imp 1908 1918
all 1919
all 1920
imp 1921 89
imp 244 1922
imp 1923 89
imp 1924 123
all 1925
imp 1926 89
imp 1924 1927
imp 1928 89
imp 1906 1929
imp 1930 89
imp 1902 1931
imp 1932 89
imp 1933 800
all 1934
+ 379 1
= 1936 732
imp 1937 89
all 1938
imp 1939 89
= 184 954
imp 1941 89
all 1942
imp 1943 89
* 5 732
s 1945
+ 1946 1
= 1947 758
imp 1948 89
all 1949
imp 1950 89
+ 763 1945
= 142 1952
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
imp 1951 1957
imp 1958 89
imp 340 1959
imp 1944 1960
all 1961
all 1962
+ 804 1
s 534
* 1965 5
s 1966
= 1964 1967
imp 1968 89
all 1969
imp 1970 89
* 1 1967
+ 1972 527
= 17 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
imp 1971 1978
imp 1979 89
imp 1980 89
imp 1963 1981
imp 1982 89
imp 1983 89
imp 748 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
= 127 0
imp 1993 1155
= 59 534
imp 1995 89
all 1996
imp 1997 89
imp 1998 1696
all 1999
imp 1944 772
all 2001
all 2002
= 680 1967
imp 2004 89
all 2005
imp 2006 89
+ 1972 127
= 17 2008
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
imp 2007 2013
imp 2014 89
imp 2015 89
imp 2003 2016
imp 2017 89
imp 2018 89
imp 748 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
* 534 5
+ 17 2028
* 534 1
+ 51 2030
= 2029 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2027 2038
imp 2000 2039
all 2040
all 2041
imp 2042 89
imp 508 2043
imp 2044 89
= 59 705
imp 2046 89
all 2047
imp 2048 89
imp 2049 1696
all 2050
* 705 5
+ 17 2052
* 705 1
+ 51 2054
= 2053 2055
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 1801 2062
imp 2051 2063
all 2064
all 2065
imp 2066 89
imp 244 2067
imp 2068 89
imp 2069 650
all 2070
imp 2071 89
imp 2045 2072
imp 2073 89
imp 374 2074
imp 2075 89
imp 1994 2076
imp 2077 89
+ 51 5
= 2079 142
imp 1528 2080
= 1936 51
imp 2082 89
all 2083
imp 2084 89
imp 2085 1156
imp 2086 89
imp 2081 2087
imp 2088 89
imp 698 1960
all 2090
all 2091
imp 2092 992
imp 2093 89
imp 2094 89
imp 748 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 1354
imp 2089 2104
imp 2078 2105
imp 1992 2106
imp 1940 2107
all 2108
all 2109
all 2110
all 2111
all 2112
imp 1831 89
imp 1880 2114
imp 2115 89
imp 2116 89
imp 1935 2117
imp 2118 89
imp 2119 89
imp 2113 2120
imp 2121 89
hyp
mp 731 2123 2123
imp 2085 89
= 142 732
= 127 1775
= 127 1
imp 1070 1960
all 2129
all 2130
+ 1112 1
= 2132 1075
imp 2133 89
all 2134
imp 2135 89
+ 1080 732
= 17 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 2136 2142
imp 2143 89
imp 2144 89
imp 2131 2145
imp 2146 89
imp 2147 89
imp 748 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2131 1089
imp 2157 89
imp 2158 89
imp 748 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
= 577 1075
imp 2168 89
all 2169
imp 2170 89
+ 1080 142
= 17 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2171 2177
imp 2178 89
imp 2179 89
imp 2131 2180
imp 2181 89
imp 2182 89
imp 748 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2167 119
imp 2191 2192
all 2193
imp 859 1960
all 2195
all 2196
imp 2197 930
imp 2198 89
imp 2199 89
imp 748 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2197 894
imp 2209 89
imp 2210 89
imp 748 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 119
imp 2208 2220
all 2221
all 2222
spec 946 732 2123
spec 2223 51 2224
spec 2194 1 2225
spec 2193 732 2226
imp 526 1960
all 2228
all 2229
* 298 5
s 2231
= 577 2232
imp 2233 89
all 2234
imp 2235 89
* 1 2232
+ 2237 142
= 17 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
imp 2236 2243
imp 2244 89
imp 2245 89
imp 2230 2246
imp 2247 89
imp 2248 89
imp 748 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
+ 51 51
= 231 2258
imp 2259 89
all 2260
imp 2261 89
= 2079 2258
imp 2262 2263
+ 2258 1
= 2265 51
imp 2266 89
all 2267
imp 2268 89
imp 2269 1156
imp 2270 89
imp 2264 2271
imp 2272 89
imp 2262 2259
imp 2269 206
imp 2275 89
imp 2274 2276
imp 2277 89
imp 2278 800
+ 51 17
= 231 2280
imp 2281 89
all 2282
imp 2283 89
= 231 2079
imp 2284 2285
+ 2280 1
= 2287 51
imp 2288 89
all 2289
imp 2290 89
imp 2291 206
imp 2292 89
imp 2286 2293
imp 2294 89
imp 2295 1228
all 2296
spec 1849 51 2123
spec 2297 51 2298
spec 2279 5 2299
= 2280 1
imp 244 2301
= 8 51
imp 2303 89
all 2304
imp 2305 89
imp 2306 1155
imp 2307 89
imp 2302 2308
imp 2309 89
= 379 1
= 1 2258
= 2258 1
+ 51 0
s 2314
= 2315 208
add0 51
law 2317
refl 2315
law 2319
subst 2316 2314 51 2318 2320
addS 51 0
law 2322
subst 2313 2315 732 2321 2323
refl 2258
law 2325
subst 2312 2258 732 2324 2326
subst 2311 732 2258 2327 2123
subst 2310 142 2258 2328 2123
mp 2273 2300 2329
subst 2257 5 51 2330 2123
mp 2167 2227 2331
spec 1100 732 2123
mp 2156 2332 2333
refl 1
law 2335
subst 1228 1 732 2334 2336
imp 1776 1155
imp 2027 1812
imp 1787 2339
all 2340
all 2341
imp 2342 89
imp 508 2343
imp 2344 89
imp 1819 650
all 2346
imp 2347 89
imp 2345 2348
imp 2349 89
imp 1781 2350
imp 2351 89
imp 2338 2352
imp 2353 89
spec 1830 17 2123
imp 206 1993
imp 512 1696
all 2357
v n10
= 184 2359
imp 2360 89
all 2361
imp 2362 89
imp 2363 772
all 2364
all 2365
s 705
* 2367 5
s 2368
= 680 2369
imp 2370 89
all 2371
imp 2372 89
* 1 2369
+ 2374 127
= 17 2375
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
imp 2373 2380
imp 2381 89
imp 2382 89
imp 2366 2383
imp 2384 89
imp 2385 89
imp 748 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
+ 51 1312
= 1321 2395
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2394 2402
imp 2358 2403
all 2404
all 2405
imp 2406 89
imp 374 2407
imp 2408 89
imp 383 1696
all 2410
+ 17 1396
+ 51 1399
= 2412 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 1801 2420
imp 2411 2421
all 2422
all 2423
imp 2424 89
imp 244 2425
imp 2426 89
= 1936 5
imp 2428 89
all 2429
imp 2430 89
imp 2427 2431
all 2432
imp 2433 89
imp 2409 2434
imp 2435 89
imp 244 2436
imp 2437 89
imp 2356 2438
imp 2439 89
subst 2440 127 1775 2123 2123
mp 2354 2355 2441
subst 2128 732 1 2337 2442
intro 2443
imp 1105 1960
all 2445
all 2446
s 1775
+ 2448 1
= 2449 1114
imp 2450 89
all 2451
imp 2452 89
+ 1119 1775
= 17 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2453 2459
imp 2460 89
imp 2461 89
imp 2447 2462
imp 2463 89
imp 2464 89
imp 748 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
= 1964 1114
imp 2474 89
all 2475
imp 2476 89
+ 1119 527
= 17 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
imp 2477 2483
imp 2484 89
imp 2485 89
imp 2447 2486
imp 2487 89
imp 2488 89
imp 748 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
+ 1965 1
= 2498 1114
imp 2499 89
all 2500
imp 2501 89
+ 1119 534
= 17 2503
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
imp 2502 2508
imp 2509 89
imp 2510 89
imp 2447 2511
imp 2512 89
imp 2513 89
imp 748 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
= 680 1114
imp 2523 89
all 2524
imp 2525 89
+ 1119 127
= 17 2527
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
imp 2526 2532
imp 2533 89
imp 2534 89
imp 2447 2535
imp 2536 89
imp 2537 89
imp 748 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
= 142 1
imp 2546 2547
imp 2522 2548
= 577 1114
imp 2550 89
all 2551
imp 2552 89
+ 1119 142
= 17 2554
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
imp 2553 2559
imp 2560 89
imp 2561 89
imp 2447 2562
imp 2563 89
imp 2564 89
imp 748 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2546 119
imp 2573 2574
all 2575
spec 2223 732 2224
spec 2576 127 2577
spec 2549 1775 2578
= 2498 2232
imp 2580 89
all 2581
imp 2582 89
+ 2237 534
= 17 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 2583 2589
imp 2590 89
imp 2591 89
imp 2230 2592
imp 2593 89
imp 2594 89
imp 748 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
subst 2603 142 732 2123 2123
mp 2497 2579 2604
* 732 732
= 2606 1
+ 51 2258
+ 51 2608
= 1 1775
= 1775 1
+ 2608 51
= 2612 1
+ 2258 51
+ 51 2614
= 2615 231
+ 51 231
= 2265 2617
+ 2079 1
+ 51 8
= 2619 2620
all 2621
spec 23 51 2123
spec 2622 51 2623
spec 2618 51 2624
refl 2615
law 2626
subst 2616 2614 2608 2625 2627
+ 2608 1
+ 51 2265
= 2629 2630
spec 2622 2258 2623
spec 2631 51 2632
subst 2613 2615 2609 2628 2633
s 2608
= 1 2612
+ 2608 0
s 2637
= 2638 208
add0 2608
law 2640
refl 2638
law 2642
subst 2639 2637 2608 2641 2643
addS 2608 0
law 2645
subst 2613 2638 2635 2644 2646
refl 2612
law 2648
subst 2636 2612 2635 2647 2649
= 1775 208
= 1112 1
s 2258
= 1 2614
= 2614 1
+ 2258 0
s 2656
= 2657 208
add0 2258
law 2659
refl 2657
law 2661
subst 2658 2656 2258 2660 2662
addS 2258 0
law 2664
subst 2655 2657 2653 2663 2665
refl 2614
law 2667
subst 2654 2614 2653 2666 2668
= 1112 208
refl 1112
law 2671
subst 2670 732 2258 2327 2672
subst 2652 2653 2614 2669 2673
subst 2652 2614 2608 2625 2674
refl 1775
law 2676
subst 2651 1112 2608 2675 2677
subst 2611 2635 2612 2650 2678
subst 2611 2612 2609 2634 2679
subst 2610 1775 2609 2680 2677
* 2258 2258
= 2682 1
+ 2258 2258
spec 2618 2258 2624
* 51 2258
+ 2686 2686
= 2687 1
+ 2258 2686
= 2689 2265
= 2686 1
* 51 51
+ 2692 2692
= 2693 1
+ 51 2692
= 2695 231
spec 56 51 2123
refl 2695
law 2698
subst 2696 2692 51 2697 2699
+ 1 2692
= 2693 2701
refl 2693
law 2703
subst 2702 2692 51 2697 2704
subst 2694 2695 2258 2700 2705
* 51 231
+ 2692 55
= 2707 2708
* 51 8
+ 734 55
= 2710 2711
all 2712
spec 74 51 2123
spec 2713 51 2714
spec 2709 51 2715
subst 2691 2693 2258 2706 2716
refl 2689
law 2718
subst 2690 2686 2258 2717 2719
+ 1 2686
= 2687 2721
refl 2687
law 2723
subst 2722 2686 2258 2717 2724
subst 2688 2689 2684 2720 2725
* 2258 1
+ 55 55
= 2727 2728
* 2079 1
+ 55 59
= 2730 2731
all 2732
spec 80 51 2123
spec 2733 51 2734
spec 2729 2258 2735
subst 2683 2687 2684 2726 2736
subst 2683 2684 2609 2685 2737
* 2258 732
= 2739 2727
refl 2739
law 2741
subst 2740 732 2258 2327 2742
* 1 732
= 2606 2744
refl 2606
law 2746
subst 2745 732 2258 2327 2747
subst 2607 2739 2682 2743 2748
subst 2607 2682 2609 2738 2749
subst 2607 2609 1775 2681 2750
spec 1139 732 2123
subst 2546 2606 1775 2751 2752
mp 2473 2605 2753
mp 2127 2444 2754
intro 2755
= 733 379
imp 2757 89
all 2758
imp 2759 89
+ 527 1
= 2761 5
imp 2762 89
all 2763
imp 2764 89
= 8 527
imp 2766 89
all 2767
imp 2768 89
imp 2769 2311
imp 2765 2770
spec 229 142 2123
spec 2771 732 2772
mp 1940 2773 2123
imp 2765 89
= 7 527
imp 2776 89
all 2777
imp 2778 89
imp 2775 2779
spec 574 142 2123
spec 2780 51 2781
mp 2125 2782 2123
mp 2760 2774 2783
mp 2126 2756 2784
mp 1354 2123 2785
intro 2786
imp 1522 89
= 142 51
= 127 732
imp 752 1960
all 2791
all 2792
imp 2793 788
imp 2794 89
imp 2795 89
imp 748 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 800
spec 802 732 2123
spec 2805 1 2806
= 231 527
imp 2808 89
all 2809
imp 2810 89
imp 2811 1525
= 2761 51
imp 2813 89
all 2814
imp 2815 89
imp 2816 206
imp 2817 89
imp 2812 2818
imp 2819 89
imp 2820 2817
= 25 534
imp 2822 89
all 2823
imp 2824 89
imp 2825 2766
+ 534 1
= 2827 17
imp 2828 89
all 2829
imp 2830 89
imp 2831 206
imp 2832 89
imp 2826 2833
imp 2834 89
imp 2835 2832
all 2836
spec 1888 142 2123
spec 2837 51 2838
spec 2821 5 2839
mp 2089 2840 2123
mp 2085 2841 2123
subst 2257 5 0 2842 2123
mp 2804 2807 2843
subst 1228 1 51 2844 2336
imp 1227 1155
imp 2027 1862
imp 1853 2847
all 2848
all 2849
imp 2850 89
imp 508 2851
imp 2852 89
imp 1869 650
all 2854
imp 2855 89
imp 2853 2856
imp 2857 89
imp 1233 2858
imp 2859 89
imp 2846 2860
imp 2861 89
spec 1879 17 2123
subst 2440 127 732 2123 2123
mp 2862 2863 2864
subst 2128 51 1 2845 2865
intro 2866
= 1964 1075
imp 2868 89
all 2869
imp 2870 89
+ 1080 527
= 17 2872
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
imp 2871 2877
imp 2878 89
imp 2879 89
imp 2131 2880
imp 2881 89
imp 2882 89
imp 748 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
= 2498 1075
imp 2892 89
all 2893
imp 2894 89
+ 1080 534
= 17 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 2895 2901
imp 2902 89
imp 2903 89
imp 2131 2904
imp 2905 89
imp 2906 89
imp 748 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2167 2547
imp 2915 2916
spec 2194 127 2225
spec 2917 732 2918
subst 2603 142 51 2123 2123
mp 2891 2919 2920
mp 2156 2921 2333
mp 2790 2867 2922
intro 2923
spec 2771 51 2772
mp 2085 2925 2123
= 0 142
imp 2927 89
= 2 379
imp 2929 89
all 2930
imp 2931 89
= 0 1
imp 2933 89
imp 2934 244
imp 112 2935
spec 225 0 2123
spec 2936 142 2937
spec 112 142 2123
mp 2932 2938 2939
refl 0
law 2941
subst 206 0 142 2123 2942
mp 1522 2123 2943
intro 2944
mp 2928 2940 2945
mp 1528 2926 2946
mp 2789 2924 2947
mp 1354 2123 2948
intro 2949
= 127 51
imp 1901 1155
imp 2027 1917
imp 1908 2953
all 2954
all 2955
imp 2956 89
imp 508 2957
imp 2958 89
imp 1924 650
all 2960
imp 2961 89
imp 2959 2962
imp 2963 89
imp 1906 2964
imp 2965 89
imp 2952 2966
imp 2967 89
spec 1934 17 2123
subst 2440 127 51 2123 2123
mp 2968 2969 2970
subst 2128 51 1 2845 2971
intro 2972
= 1964 735
imp 2974 89
all 2975
imp 2976 89
+ 740 527
= 17 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2977 2983
imp 2984 89
imp 2985 89
imp 2793 2986
imp 2987 89
imp 2988 89
imp 748 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
spec 2805 127 2806
subst 2603 142 0 2123 2123
mp 2997 2998 2999
mp 2951 2973 3000
mp 1354 2123 3001
intro 3002
mp 2788 2950 3003
intro 3004
dne 3005
mp 1354 2123 3006
intro 3007
mp 2125 2787 3008
intro 3009
dne 3010
intro 3011
intro 3012
intro 3013
intro 3014
intro 3015
gen 3016
gen 3017
gen 3018
gen 3019
gen 3020
mp 2113 2123 3021
mp 1935 2123 2123
mp 1880 2123 2123
mp 1831 3024 2123
intro 3025
mp 2116 3023 3026
intro 3027
mp 2119 3022 3028
intro 3029
mp 2122 2124 3030
intro 3031
intro 3032
spec 229 1 2123
spec 228 51 3034
imp 1070 772
all 3036
all 3037
imp 3038 1089
imp 3039 89
imp 3040 89
imp 748 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3049 1917
imp 1908 3050
all 3051
all 3052
imp 3053 89
imp 1906 3054
imp 3055 89
mp 1930 2123 2123
intro 3057
intro 3058
mp 1932 2123 3059
intro 3060
dne 3061
= 2314 51
spec 1904 0 2123
mp 3063 3064 2318
intro 3065
mp 1906 3062 3066
mp 1926 2123 2123
intro 3068
intro 3069
mp 1928 3067 3070
intro 3071
dne 3072
spec 1925 51 3073
mp 1906 2123 3066
spec 1899 1 2123
spec 1898 51 3076
intro 3077
intro 3078
gen 3079
gen 3080
mp 3053 3075 3081
intro 3082
mp 3056 3074 3083
mp 2306 3035 3084
mp 1924 2123 2123
intro 3086
intro 3087
mp 1928 3067 3088
intro 3089
dne 3090
mp 244 2123 2123
intro 3092
intro 3093
mp 1923 3091 3094
intro 3095
dne 3096
mp 244 3085 3097
intro 3098
gen 3099
mp 1935 3033 3100
intro 3101
+ 5 55
= 1909 3103
imp 3104 89
all 3105
imp 3106 89
spec 1896 1 2123
+ 1 734
= 3103 3109
spec 3105 5 2123
= 1909 1
* 51 17
+ 5 3113
= 1 3114
= 3114 8
spec 56 5 2123
refl 3109
law 3118
subst 3116 734 5 3117 3119
subst 3115 3109 13 3120 3119
= 25 42
spec 15 5 2123
spec 3122 1 3123
= 1909 25
spec 56 1 2123
refl 3103
law 3127
subst 3125 55 1 3126 3128
subst 3112 8 13 3124 3129
subst 3112 13 3109 3121 3130
mp 3110 3111 3131
intro 3132
mp 3107 3108 3133
intro 3134
gen 3135
gen 3136
mp 1900 3102 3137
intro 3138
mp 1882 2123 2123
intro 3140
intro 3141
mp 1884 2123 3142
intro 3143
dne 3144
mp 132 3145 2123
intro 3146
intro 3147
gen 3148
gen 3149
gen 3150
mp 1889 3139 3151
intro 3152
imp 3049 1862
imp 1853 3154
all 3155
all 3156
imp 3157 89
imp 1906 3158
imp 3159 89
mp 1875 2123 2123
intro 3161
intro 3162
mp 1877 2123 3163
intro 3164
dne 3165
= 2258 732
spec 1231 51 2123
refl 732
law 3169
subst 1829 732 2258 2327 3170
mp 3167 3168 3171
intro 3172
mp 1233 3166 3173
mp 1871 2123 2123
intro 3175
intro 3176
mp 1873 3174 3177
intro 3178
dne 3179
spec 1870 51 3180
= 17 1682
imp 3182 89
all 3183
imp 3184 89
imp 1853 3185
imp 3185 1853
imp 3187 89
imp 3186 3188
spec 1737 5 2123
mp 3186 2123 2123
intro 3191
intro 3192
mp 3189 3190 3193
intro 3194
dne 3195
mp 1853 3196 2123
+ 127 1074
= 3198 1855
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
* 732 0
+ 17 3206
= 3207 1855
imp 3208 89
all 3209
imp 3210 89
spec 3203 0 2123
+ 5 3206
= 3213 1855
spec 3209 1 2123
= 3207 1
= 1668 1
+ 51 1255
+ 51 1074
= 1 3219
= 3219 231
= 1074 1
* 2258 5
= 3223 1
+ 734 734
= 3225 1
+ 1 55
+ 5 734
= 3228 8
refl 3227
law 3230
subst 3229 55 1 3126 3231
= 3225 3109
refl 2728
law 3234
subst 3233 55 1 3126 3235
subst 3226 3227 1255 3232 3236
spec 2729 1 2735
subst 3224 2728 1255 3237 3238
= 1074 64
refl 1238
law 3241
subst 3240 732 2258 2327 3242
subst 3222 2727 1255 3239 3243
refl 1855
law 3245
subst 3221 1238 1255 3244 3246
subst 3220 1855 3218 3247 3246
+ 1255 51
+ 5 5
+ 3250 51
= 3251 1
+ 1 231
+ 5 231
= 3254 2620
spec 34 1 2123
spec 33 51 3256
spec 3255 1 3257
+ 1 51
+ 1 3259
+ 5 51
+ 5 3261
= 3262 8
spec 15 1 2123
spec 14 51 3264
refl 3260
law 3266
subst 3263 3259 231 3265 3267
+ 3250 1
+ 5 8
= 3269 3270
spec 23 1 2123
spec 22 1 3272
spec 3271 51 3273
subst 3252 3260 3253 3268 3274
subst 3252 3253 3218 3258 3275
= 1668 3259
refl 1682
law 3278
subst 3277 1238 1255 3244 3279
subst 3217 3249 3218 3276 3280
subst 3217 3218 1855 3248 3281
subst 2128 1682 1855 3282 2123
subst 1354 17 1855 3283 2123
+ 5 0
add0 5
law 3286
= 3207 25
= 3206 1
* 2258 0
mul0 2258
law 3291
* 1 0
= 3206 3293
refl 3206
law 3295
subst 3294 732 2258 2327 3296
subst 3289 3290 0 3292 3297
refl 3213
law 3299
subst 3288 3206 0 3298 3300
subst 3216 3285 5 3287 3301
subst 3216 5 1855 3284 3302
mp 3214 3215 3303
intro 3304
mp 3211 3212 3305
intro 3306
mp 3205 2123 3307
intro 3308
gen 3309
mp 3184 3197 3310
intro 3311
dne 3312
intro 3313
imp 3038 2180
imp 3315 89
imp 3316 89
imp 748 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 1070 824
all 3326
all 3327
imp 3328 2180
imp 3329 89
imp 3330 89
imp 748 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3328 1089
imp 3340 89
imp 3341 89
imp 748 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 119
imp 3339 3351
imp 1070 875
all 3353
all 3354
imp 3355 2180
imp 3356 89
imp 3357 89
imp 748 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3355 1089
imp 3367 89
imp 3368 89
imp 748 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 3377 119
imp 3366 3378
all 3379
* 5 954
s 3381
+ 3382 1
= 3383 758
imp 3384 89
all 3385
imp 3386 89
+ 763 3381
= 142 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 3387 3393
imp 3394 89
imp 340 3395
imp 859 3396
all 3397
all 3398
imp 3399 930
imp 3400 89
imp 3401 89
imp 748 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3399 894
imp 3411 89
imp 3412 89
imp 748 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 119
imp 3410 3422
all 3423
all 3424
spec 946 5 2123
spec 3425 51 3426
spec 3380 1 3427
spec 3352 5 3428
mp 3049 3429 2123
spec 1100 5 2123
mp 3325 3430 3431
mp 1228 3314 3432
intro 3433
intro 3434
gen 3435
gen 3436
mp 3157 3075 3437
intro 3438
mp 3160 3181 3439
mp 2306 3035 3440
mp 1869 2123 2123
intro 3442
intro 3443
mp 1873 3174 3444
intro 3445
dne 3446
mp 1868 3447 3094
intro 3448
dne 3449
mp 244 3441 3450
intro 3451
gen 3452
mp 1880 3153 3453
intro 3454
= 13 42
= 5 17
imp 3456 3457
spec 46 1 2123
spec 45 5 3459
spec 3458 17 3460
mp 1837 2123 2123
intro 3462
intro 3463
mp 1845 2123 3464
intro 3465
dne 3466
= 18 18
spec 1833 5 2123
refl 18
law 3470
mp 3468 3469 3471
intro 3472
mp 1835 3467 3473
mp 1836 3461 3474
intro 3475
gen 3476
gen 3477
gen 3478
mp 1850 3455 3479
intro 3480
= 733 5
imp 3482 89
all 3483
imp 3484 89
= 8 732
imp 3486 89
all 3487
imp 3488 89
spec 228 732 3034
imp 1105 772
all 3491
all 3492
imp 3493 2535
imp 3494 89
imp 3495 89
imp 748 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 1812
imp 1787 3505
all 3506
all 3507
imp 3508 89
imp 1233 3509
imp 3510 89
mp 1825 2123 2123
intro 3512
intro 3513
mp 1827 2123 3514
intro 3515
dne 3516
+ 51 1112
= 3518 1775
spec 1779 1112 2123
= 3518 1
= 3518 231
refl 3518
law 3523
subst 3522 1112 2608 2675 3524
subst 3521 2609 1775 2681 3525
mp 3519 3520 3526
intro 3527
mp 1781 3517 3528
mp 1821 2123 2123
intro 3530
intro 3531
mp 1823 3529 3532
intro 3533
dne 3534
spec 1820 732 3535
mp 1233 2123 3173
= 1 354
= 1238 1775
imp 3539 89
all 3540
imp 3541 89
imp 1785 1693
all 3543
imp 3544 1732
imp 3542 3545
= 1238 17
imp 3547 89
all 3548
imp 3549 89
imp 1695 1732
imp 3550 3551
all 3552
spec 1749 732 2123
spec 3553 1775 3554
spec 3546 5 3555
= 2606 1775
spec 3540 732 2123
mp 3557 3558 2751
intro 3559
mp 3542 3556 3560
mp 1787 3561 2123
mp 1853 3196 3562
+ 127 1802
= 3564 1805
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
* 1775 0
+ 17 3572
= 3573 1805
imp 3574 89
all 3575
imp 3576 89
spec 3569 0 2123
+ 5 3572
* 1 208
* 1775 3580
+ 51 3581
= 3579 3582
spec 3575 3580 2123
= 3573 1
* 17 17
= 1109 1
* 1682 1682
* 1668 1668
= 3589 1
* 1 1
+ 3591 3591
+ 3591 3592
+ 3591 3593
+ 1 3594
+ 1 3595
+ 1 3596
+ 1 3597
+ 51 3598
* 5 6
* 1775 3600
+ 51 3601
= 1 3602
= 3602 231
= 3601 1
+ 1 3591
* 2609 3606
+ 5 354
* 2609 3608
= 3609 1
+ 1 3593
+ 1 3611
+ 1 3612
+ 3606 3613
+ 354 354
+ 354 3615
+ 5 3616
+ 5 3617
+ 5 3618
+ 3608 3619
= 3620 1
+ 3591 3613
+ 1 3622
+ 354 3619
+ 5 3624
= 3625 8
= 3624 1
+ 3591 3612
+ 1 3628
+ 354 3618
+ 5 3630
= 3631 8
= 3630 1
+ 3591 3611
+ 1 3634
+ 354 3617
+ 5 3636
= 3637 8
+ 354 8
+ 354 1
+ 5 3640
= 3639 3641
+ 3586 8
+ 3586 1
+ 5 3644
= 3643 3645
all 3646
spec 34 3591 2123
spec 3647 1 3648
spec 3642 3593 3649
refl 3635
law 3651
subst 3638 3634 3595 3650 3652
spec 3642 3611 3649
subst 3633 3635 3596 3653 3654
refl 3629
law 3656
subst 3632 3628 3596 3655 3657
spec 3642 3612 3649
subst 3627 3629 3597 3658 3659
refl 3623
law 3661
subst 3626 3622 3597 3660 3662
+ 3608 1
= 3664 3641
spec 22 3591 3272
spec 3665 3613 3666
subst 3621 3623 3598 3663 3667
* 51 3606
* 2608 3606
+ 3669 3670
* 51 3608
* 2608 3608
+ 3672 3673
= 3674 1
+ 3606 3670
+ 3608 3673
= 3677 3664
= 3673 1
+ 1 3592
+ 1 3680
+ 3606 3681
+ 5 3615
+ 5 3683
+ 3608 3684
= 3685 1
+ 3591 3681
+ 1 3687
+ 354 3684
+ 5 3689
= 3690 8
= 3689 1
+ 3591 3680
+ 1 3693
+ 354 3683
+ 5 3695
= 3696 8
spec 3642 3592 3649
refl 3694
law 3699
subst 3697 3693 3611 3698 3700
spec 3642 3680 3649
subst 3692 3694 3612 3701 3702
refl 3688
law 3704
subst 3691 3687 3612 3703 3705
spec 3665 3681 3666
subst 3686 3688 3613 3706 3707
* 2258 3606
+ 3669 3709
* 2258 3608
+ 3672 3711
= 3712 1
+ 3606 3709
+ 3608 3711
= 3715 3664
= 3711 1
+ 3606 3606
+ 3608 3608
= 3719 1
+ 3591 3606
+ 1 3721
+ 354 3608
+ 5 3723
= 3724 8
spec 3642 3591 3649
refl 3722
law 3727
subst 3725 3721 3680 3726 3728
spec 3665 3606 3666
subst 3720 3722 3681 3729 3730
+ 3669 3669
+ 3672 3672
= 3733 1
+ 3606 3669
+ 3608 3672
= 3736 3664
= 3672 1
* 51 3591
+ 55 3739
* 51 354
+ 734 3741
= 3742 1
+ 1 3739
+ 5 3741
= 3745 8
spec 56 3591 2123
refl 3744
law 3748
subst 3746 3739 3591 3747 3749
+ 1 3741
= 3742 3751
refl 3740
law 3753
subst 3752 55 1 3126 3754
subst 3743 3744 3606 3750 3755
spec 2713 1 2714
spec 2712 3591 3757
subst 3738 3740 3606 3756 3758
refl 3735
law 3760
subst 3737 3669 3606 3759 3761
+ 1 3672
= 3733 3763
refl 3732
law 3765
subst 3764 3669 3606 3759 3766
subst 3734 3735 3718 3762 3767
spec 2729 3606 2735
subst 3717 3732 3718 3768 3769
subst 3717 3718 3681 3731 3770
refl 3714
law 3772
subst 3716 3709 3681 3771 3773
+ 1 3711
= 3712 3775
refl 3710
law 3777
subst 3776 3669 3606 3759 3778
subst 3713 3714 3682 3774 3779
* 2608 1
+ 55 2727
= 3781 3782
spec 2733 2258 2734
spec 3783 3606 3784
subst 3679 3710 3682 3780 3785
subst 3679 3682 3613 3708 3786
refl 3676
law 3788
subst 3678 3670 3613 3787 3789
+ 1 3673
= 3674 3791
refl 3671
law 3793
subst 3792 3669 3606 3759 3794
subst 3675 3676 3614 3790 3795
* 2609 1
+ 55 3781
= 3797 3798
spec 2733 2608 2734
spec 3799 3606 3800
subst 3610 3671 3614 3796 3801
subst 3610 3614 3598 3668 3802
* 2609 3580
* 2609 3600
= 3805 3797
= 3600 1
* 1 231
* 5 2079
= 3809 1
+ 52 3591
* 5 51
+ 3812 354
+ 1 354
= 3813 3814
spec 53 1 2123
refl 3811
law 3817
subst 3815 52 1 3816 3818
* 5 231
+ 3812 59
= 3820 3821
spec 74 1 2123
spec 73 51 3823
spec 3822 1 3824
subst 3810 3811 3606 3819 3825
= 3600 59
= 6 1
= 1 3261
= 3261 1
+ 1 0
s 3831
s 3285
= 3833 208
add0 1
law 3835
refl 3832
law 3837
subst 3834 3831 1 3836 3838
addS 1 0
law 3840
subst 3830 3832 208 3839 3841
refl 3259
law 3843
subst 3829 3259 208 3842 3844
subst 3828 3259 231 3265 3845
refl 3580
law 3847
subst 3827 208 231 3846 3848
subst 3807 3808 3606 3826 3849
refl 3804
law 3851
subst 3806 3580 3606 3850 3852
* 1 3600
= 3601 3854
refl 3581
law 3856
subst 3855 1775 2609 2680 3857
subst 3605 3804 3607 3853 3858
subst 3605 3607 3598 3803 3859
refl 3582
law 3861
subst 3604 3581 3598 3860 3862
subst 3603 3582 3599 3863 3862
* 3218 3218
+ 51 3250
* 3866 3866
= 3867 1
+ 3218 3596
+ 354 3616
+ 5 3870
+ 5 3871
+ 3866 3872
= 3873 1
+ 1255 3596
+ 51 3875
+ 3250 3872
+ 51 3877
= 3878 231
spec 3271 3596 3273
refl 3876
law 3881
subst 3879 3875 3598 3880 3882
+ 3866 1
+ 51 3269
= 3884 3885
spec 2622 1255 2623
spec 3886 3596 3887
subst 3874 3876 3599 3883 3888
* 51 3218
* 1255 3218
+ 3890 3891
* 51 3866
* 3250 3866
+ 3893 3894
= 3895 1
+ 3218 3891
+ 3866 3894
= 3898 3884
= 3894 1
+ 3680 3680
+ 3683 3683
= 3902 1
+ 3592 3680
+ 1 3904
+ 3615 3683
+ 5 3906
= 3907 8
= 3906 1
+ 3591 3693
+ 354 3695
= 3911 3640
refl 3910
law 3913
subst 3912 3693 3611 3698 3914
+ 3615 1
+ 354 3640
= 3916 3917
+ 3586 5
+ 3919 1
= 3920 3643
all 3921
spec 23 3591 2123
spec 3922 3591 3923
spec 3918 3680 3924
subst 3909 3910 3634 3915 3925
subst 3909 3634 3595 3650 3926
refl 3905
law 3928
subst 3908 3904 3595 3927 3929
+ 3683 1
+ 5 3916
= 3931 3932
spec 22 3592 3272
spec 3933 3680 3934
subst 3903 3905 3596 3930 3935
* 1 3218
+ 3937 3937
* 5 3866
+ 3939 3939
= 3940 1
+ 3680 3937
+ 3683 3939
= 3943 3931
= 3939 1
* 1 1255
+ 52 3946
* 5 3250
+ 3812 3948
= 3949 1
+ 1 3946
+ 5 3948
= 3952 8
* 5 8
+ 354 59
= 3954 3955
spec 73 1 3823
spec 3956 1 3957
refl 3951
law 3959
subst 3953 3946 3592 3958 3960
+ 1 3948
= 3949 3962
refl 3947
law 3964
subst 3963 52 1 3816 3965
subst 3950 3951 3680 3961 3966
spec 3822 1255 3824
subst 3945 3947 3680 3967 3968
refl 3942
law 3970
subst 3944 3937 3680 3969 3971
+ 1 3939
= 3940 3973
refl 3938
law 3975
subst 3974 3937 3680 3969 3976
subst 3941 3942 3901 3972 3977
* 3250 1
+ 59 59
= 3979 3980
spec 80 1 2123
spec 79 1 3982
spec 3981 3218 3983
subst 3900 3938 3901 3978 3984
subst 3900 3901 3596 3936 3985
refl 3897
law 3987
subst 3899 3891 3596 3986 3988
+ 1 3894
= 3895 3990
= 3893 1
* 51 1255
+ 2692 3993
* 51 3250
+ 2692 3995
= 3996 1
+ 51 3993
+ 51 3995
= 3999 231
= 3995 1
spec 2712 1 3757
subst 4001 2728 1255 3237 4002
refl 3998
law 4004
subst 4000 3993 1255 4003 4005
+ 1 3995
= 3996 4007
refl 3994
law 4009
subst 4008 2692 51 2697 4010
subst 3997 3998 3218 4006 4011
spec 2709 1255 2715
subst 3992 3994 3218 4012 4013
refl 3892
law 4015
subst 3991 3890 3218 4014 4016
subst 3896 3897 3869 3989 4017
* 3866 1
+ 55 3979
= 4019 4020
spec 2733 1255 2734
spec 4021 3218 4022
subst 3868 3892 3869 4018 4023
subst 3868 3869 3599 3889 4024
* 3218 1682
* 3866 1668
= 4027 4019
refl 4026
law 4029
subst 4028 1682 3218 3281 4030
* 1 1668
= 3589 4032
refl 3588
law 4034
subst 4033 1682 3218 3281 4035
subst 3590 4026 3865 4031 4036
subst 3590 3865 3599 4025 4037
subst 3590 3599 3582 3864 4038
= 3591 3589
refl 17
law 4041
subst 1189 17 1682 2123 4042
subst 4040 1682 17 4043 4035
subst 3587 3588 3582 4039 4044
subst 1354 3586 3582 4045 2123
= 3573 25
= 3572 1
* 2609 0
mul0 2609
law 4050
= 3572 3293
refl 3572
law 4053
subst 4052 1775 2609 2680 4054
subst 4048 4049 0 4051 4055
refl 3579
law 4057
subst 4047 3572 0 4056 4058
subst 3585 3285 5 3287 4059
subst 3585 5 3582 4046 4060
mp 3583 3584 4061
intro 4062
mp 3577 3578 4063
intro 4064
mp 3571 2123 4065
intro 4066
gen 4067
mp 3184 3563 4068
intro 4069
dne 4070
intro 4071
* 142 142
s 4073
+ 4074 1
= 4075 1114
imp 4076 89
all 4077
imp 4078 89
+ 1119 4073
= 17 4080
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
imp 4079 4085
imp 4086 89
imp 4087 89
imp 3493 4088
imp 4089 89
imp 4090 89
imp 748 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 1105 824
all 4100
all 4101
imp 4102 2562
imp 4103 89
imp 4104 89
imp 748 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4102 2535
imp 4114 89
imp 4115 89
imp 748 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 119
imp 4113 4125
imp 1105 875
all 4127
all 4128
imp 4129 2562
imp 4130 89
imp 4131 89
imp 748 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4129 2535
imp 4141 89
imp 4142 89
imp 748 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 119
imp 4140 4152
all 4153
spec 3425 732 3426
spec 4154 1 4155
spec 4126 354 4156
mp 3504 4157 2123
spec 1139 5 2123
mp 4099 4158 4159
mp 3538 4072 4160
intro 4161
intro 4162
gen 4163
gen 4164
mp 3508 3537 4165
intro 4166
mp 3511 3536 4167
mp 3489 3490 4168
= 51 1
imp 4170 89
imp 4171 3485
imp 244 4172
spec 225 51 2123
spec 4173 1 4174
mp 1819 2123 2123
intro 4176
intro 4177
mp 1823 3529 4178
intro 4179
dne 4180
mp 1818 4181 3094
intro 4182
dne 4183
mp 244 4175 4184
= 51 1112
= 733 1112
imp 4187 89
all 4188
imp 4189 89
imp 3485 4171
spec 204 51 2123
spec 4191 1112 4192
+ 732 51
= 4194 1112
spec 4188 51 2123
= 4194 1
= 1 1112
subst 4198 1112 2608 2675 2672
= 4194 3259
refl 4194
law 4201
subst 4200 732 2258 2327 4202
subst 4197 2614 2608 2625 4203
subst 4197 2608 1112 4199 4204
mp 4195 4196 4205
intro 4206
mp 4190 4193 4207
= 733 1775
imp 4209 89
all 4210
imp 4211 89
+ 1775 1
= 4213 1775
imp 4214 89
all 4215
imp 4216 89
+ 1112 1802
= 4218 1805
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
+ 17 1804
= 4218 4226
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
= 7 1775
imp 4234 89
all 4235
imp 4236 89
imp 4237 2652
imp 4217 4238
imp 4233 4239
= 3564 4226
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
= 184 1775
imp 4248 89
all 4249
imp 4250 89
imp 4237 119
imp 4251 4252
imp 4247 4253
all 4254
spec 1471 1775 2123
spec 4255 1112 4256
spec 4240 51 4257
* 5 1112
s 4259
+ 4260 1
= 4261 758
imp 4262 89
all 4263
imp 4264 89
+ 763 4259
= 142 4266
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
imp 4265 4271
imp 4272 89
imp 340 4273
imp 526 4274
all 4275
all 4276
= 4213 2232
imp 4278 89
all 4279
imp 4280 89
+ 2237 1112
= 17 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4281 4287
imp 4288 89
imp 4289 89
imp 4277 4290
imp 4291 89
imp 4292 89
imp 748 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
= 59 1112
imp 4302 89
all 4303
imp 4304 89
imp 4305 800
imp 1785 4306
all 4307
imp 698 4274
all 4309
all 4310
imp 4311 992
imp 4312 89
imp 4313 89
imp 748 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4322 1812
imp 4308 4323
mp 1816 2123 2123
intro 4325
intro 4326
mp 1818 4181 4327
intro 4328
dne 4329
spec 1815 1112 4330
spec 4324 1112 4331
imp 1785 800
imp 4305 4333
all 4334
imp 4305 1693
all 4336
imp 283 4306
all 4338
imp 4337 4339
spec 1700 1112 2123
spec 4340 1775 4341
* 1112 1112
+ 4343 1802
= 4344 1805
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
+ 4343 69
= 4352 1763
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 4337
* 127 1112
+ 4361 69
= 4362 1763
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 1695
all 4370
spec 1773 1112 2123
spec 4371 1112 4372
spec 4360 1775 4373
+ 4343 3572
= 4375 1805
imp 4376 89
all 4377
imp 4378 89
spec 4349 0 2123
* 1775 732
+ 51 4381
= 4375 4382
spec 4377 732 2123
= 4375 1
+ 51 2609
+ 51 4386
+ 51 4387
+ 51 4388
+ 51 4389
= 1 4382
= 4382 231
= 4381 1
* 2609 2258
= 4394 1
+ 2258 4387
spec 2618 4387 2624
* 2608 2258
+ 2686 4398
= 4399 1
+ 2258 4398
= 4401 2265
= 4398 1
+ 2258 2609
spec 2618 2609 2624
+ 2686 2682
= 4406 1
+ 2258 2682
= 4408 2265
refl 4408
law 4410
subst 4409 2682 2609 2738 4411
+ 1 2682
= 4406 4413
refl 4406
law 4415
subst 4414 2686 2258 2717 4416
subst 4407 4408 4404 4412 4417
spec 3783 2258 3784
subst 4403 4406 4404 4418 4419
subst 4403 4404 4387 4405 4420
refl 4401
law 4422
subst 4402 4398 4387 4421 4423
+ 1 4398
= 4399 4425
refl 4399
law 4427
subst 4426 2686 2258 2717 4428
subst 4400 4401 4396 4424 4429
spec 3799 2258 3800
subst 4395 4399 4396 4430 4431
subst 4395 4396 4389 4397 4432
* 2609 732
= 4434 3797
refl 4434
law 4436
subst 4435 732 2258 2327 4437
= 4381 2744
refl 4381
law 4440
subst 4439 1775 2609 2680 4441
subst 4393 4434 4394 4438 4442
subst 4393 4394 4389 4433 4443
refl 4382
law 4445
subst 4392 4381 4389 4444 4446
subst 4391 4382 4390 4447 4446
+ 4390 0
add0 4390
law 4450
+ 4390 3572
+ 4390 1
= 4452 4453
refl 4452
law 4455
subst 4454 3572 0 4056 4456
+ 1 3572
= 4375 4458
= 4343 1
* 2608 2608
= 4461 1
+ 2608 4387
= 4463 1
+ 51 4396
= 4465 231
refl 4465
law 4467
subst 4466 4396 4389 4397 4468
spec 2631 4387 2632
subst 4464 4465 4390 4469 4470
* 51 2608
* 2258 2608
+ 4472 4473
= 4474 1
+ 2608 4473
= 4476 2629
= 4473 1
+ 2608 2608
= 4479 1
+ 2258 2608
+ 51 4481
= 4482 231
spec 2618 2608 2624
refl 4482
law 4485
subst 4483 4481 4386 4484 4486
spec 2631 2608 2632
subst 4480 4482 4387 4487 4488
+ 4472 4472
= 4490 1
+ 2608 4472
= 4492 2629
= 4472 1
+ 2692 2686
= 4495 1
+ 51 2686
= 4497 231
refl 4497
law 4499
subst 4498 2686 2258 2717 4500
= 4495 2721
refl 4495
law 4503
subst 4502 2692 51 2697 4504
subst 4496 4497 2608 4501 4505
spec 2709 2258 2715
subst 4494 4495 2608 4506 4507
refl 4492
law 4509
subst 4493 4472 2608 4508 4510
+ 1 4472
= 4490 4512
refl 4490
law 4514
subst 4513 4472 2608 4508 4515
subst 4491 4492 4479 4511 4516
spec 2729 2608 2735
subst 4478 4490 4479 4517 4518
subst 4478 4479 4387 4489 4519
refl 4476
law 4521
subst 4477 4473 4387 4520 4522
+ 1 4473
= 4474 4524
refl 4474
law 4526
subst 4525 4472 2608 4508 4527
subst 4475 4476 4463 4523 4528
spec 3783 2608 3784
subst 4462 4474 4463 4529 4530
subst 4462 4463 4390 4471 4531
* 2608 1112
= 4533 3781
refl 4533
law 4535
subst 4534 1112 2608 2675 4536
* 1 1112
= 4343 4538
refl 4343
law 4540
subst 4539 1112 2608 2675 4541
subst 4460 4533 4461 4537 4542
subst 4460 4461 4390 4532 4543
refl 4375
law 4545
subst 4459 4343 4390 4544 4546
subst 4385 4452 4449 4457 4547
subst 4385 4449 4390 4451 4548
subst 4385 4390 4382 4448 4549
mp 4383 4384 4550
intro 4551
mp 4379 4380 4552
intro 4553
mp 4351 4374 4554
mp 4335 4342 4555
mp 4308 4332 4556
spec 1100 1112 2123
subst 4301 51 1 2123 4558
mp 4301 4557 4559
mp 4225 4258 4560
+ 1775 0
= 4562 1775
spec 4215 0 2123
= 4562 1
+ 2609 0
add0 2609
law 4567
= 4562 3831
refl 4562
law 4570
subst 4569 1775 2609 2680 4571
subst 4565 4566 2609 4568 4572
subst 4565 2609 1775 2681 4573
mp 4563 4564 4574
intro 4575
mp 4217 4561 4576
+ 732 732
= 4578 1775
spec 4210 732 2123
= 4578 1
+ 2258 732
= 4582 2265
refl 4582
law 4584
subst 4583 732 2258 2327 4585
+ 1 732
= 4578 4587
refl 4578
law 4589
subst 4588 732 2258 2327 4590
subst 4581 4582 2684 4586 4591
subst 4581 2684 2609 2685 4592
subst 4581 2609 1775 2681 4593
mp 4579 4580 4594
intro 4595
mp 4212 4577 4596
subst 4198 1112 51 4597 2672
mp 4186 4208 4598
intro 4599
mp 4171 4185 4600
mp 3485 4169 4601
intro 4602
gen 4603
mp 1831 3481 4604
intro 4605
spec 1716 1 2123
+ 51 69
+ 0 70
= 4608 4609
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
spec 1308 1 2123
spec 1307 51 4617
* 142 379
+ 4619 69
= 4620 4609
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
+ 4619 70
= 4608 4628
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
+ 51 163
* 379 527
+ 4637 253
= 4636 4638
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
+ 4637 163
= 4646 1495
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
= 4636 1495
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4653 4660
imp 4645 4661
+ 51 1310
= 4663 1322
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
= 4663 1313
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 1320 4677
imp 4670 4678
all 4679
* 17 127
spec 1493 1 2123
spec 1492 51 4682
spec 4680 4681 4683
spec 4662 0 4684
= 4620 1763
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
= 1294 4638
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4653 4699
spec 1332 1 2123
spec 1331 4681 4701
spec 4700 51 4702
+ 4619 163
+ 51 253
= 4704 4705
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
+ 4637 1310
= 4713 1313
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 4653
imp 1613 4721
= 253 142
imp 4723 89
all 4724
imp 4725 89
imp 1481 1320
imp 4726 4727
all 4728
spec 1759 1 2123
spec 1758 5 4730
spec 4729 4681 4731
spec 4722 51 4732
mp 283 4733 2123
mp 4712 4734 2123
mp 4692 4703 4735
mp 4635 4685 4736
= 59 1761
imp 4738 89
all 4739
imp 4740 89
spec 1428 1 2123
spec 1427 4681 4742
= 70 142
imp 4744 89
all 4745
imp 4746 89
= 70 1310
imp 4748 89
all 4749
imp 4750 89
imp 4747 4751
spec 264 1 2123
spec 263 17 4753
spec 4752 127 4754
mp 431 4755 2123
mp 4741 4743 4756
mp 4627 4737 4757
mp 4616 4618 4758
mp 1715 4607 4759
intro 4760
intro 4761
gen 4762
intro 4763
gen 4764
gen 4765
gen 4766
mp 1774 4606 4767
intro 4768
+ 142 1554
+ 127 1556
= 4770 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
+ 379 2028
+ 142 2030
= 4779 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
+ 527 2052
+ 379 2054
= 4788 4789
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
* 534 363
+ 379 4797
= 4798 4780
imp 4799 89
all 4800
imp 4801 89
spec 4794 69 2123
* 527 69
+ 142 4804
* 527 70
+ 127 4806
= 4805 4807
spec 4800 70 2123
= 4798 1
* 527 17
* 4811 5
+ 142 4812
* 534 127
* 4814 17
+ 379 4815
= 4816 1
+ 379 4811
= 4818 1
= 4770 1
* 4811 1
+ 127 4821
* 4814 5
+ 142 4823
= 4824 1
* 17 527
* 1 4826
+ 4827 127
* 534 163
+ 142 4829
= 1 4830
= 4830 1
+ 127 4827
+ 1 142
= 143 4834
spec 15 127 2123
spec 4835 4827 4836
= 4830 143
= 4829 1
* 1 17
* 527 4840
* 5 127
* 534 4842
= 4843 1
* 1 4811
* 5 4814
= 4846 59
* 1 534
= 2030 4848
spec 66 527 2123
spec 4849 17 4850
refl 4845
law 4852
subst 4847 4811 4826 4851 4853
* 1 527
* 4855 17
* 809 1
* 5 2030
= 4857 4858
spec 86 1 2123
spec 85 527 4860
spec 4859 17 4861
* 1556 17
* 2028 127
= 4864 906
spec 4849 1 4850
refl 4863
law 4867
subst 4865 1556 4855 4866 4868
= 1 4864
* 2028 1
* 534 59
= 4871 4872
* 2052 1
* 705 59
= 4874 4875
all 4876
spec 86 527 2123
spec 4877 1 4878
spec 4873 17 4879
subst 4870 4863 4841 4880 4868
subst 4844 4863 4856 4869 4881
subst 4844 4856 4845 4862 4882
subst 4844 4845 4827 4854 4883
= 4829 2030
= 253 906
spec 66 17 2123
spec 4886 1 4887
refl 4806
law 4889
subst 4885 70 4840 4888 4890
subst 4839 4841 4827 4884 4891
refl 4807
law 4893
subst 4838 4806 4827 4892 4894
subst 4832 4833 4828 4837 4895
subst 4831 4807 4828 4896 4894
= 4824 143
= 4823 1
* 4826 1
* 127 534
* 4901 5
= 4902 1
* 17 4855
* 127 809
= 4905 1
* 4840 527
* 4842 1
* 5 253
= 4908 4909
spec 85 17 4860
spec 4910 527 4911
* 70 527
* 163 534
= 4914 4848
refl 4913
law 4916
subst 4915 70 4840 4888 4917
= 1 4914
* 163 1
* 127 59
= 4920 4921
* 1310 1
* 142 59
= 4923 4924
all 4925
spec 86 17 2123
spec 4926 1 4927
spec 4922 527 4928
subst 4919 4913 4904 4929 4917
subst 4906 4913 4907 4918 4930
subst 4906 4907 4827 4912 4931
* 17 1556
* 127 2028
= 4934 253
refl 4933
law 4936
subst 4935 1556 4855 4866 4937
* 4901 1
* 127 2030
= 4939 4940
spec 4926 527 4927
spec 4941 1 4942
subst 4903 4933 4904 4938 4943
subst 4903 4904 4827 4932 4944
= 4823 64
refl 4821
law 4947
subst 4946 4811 4826 4851 4948
subst 4899 4900 4827 4945 4949
refl 4822
law 4951
subst 4898 4821 4827 4950 4952
subst 4825 4833 4828 4837 4953
subst 4825 4828 4807 4897 4954
+ 142 64
= 4770 4956
= 1 4814
refl 4811
law 4959
subst 4958 4811 379 2123 4960
refl 1409
law 4962
subst 4957 379 4811 4961 4963
subst 4820 4822 4807 4955 4964
subst 4819 1409 4807 4965 2123
+ 379 4840
= 4816 4967
refl 4813
law 4969
subst 4968 4811 379 2123 4970
subst 4817 1408 4807 4966 4971
* 5 4826
+ 4973 142
= 1 4816
+ 142 4973
+ 1 379
= 1936 4977
spec 15 142 2123
spec 4978 4973 4979
= 4816 1936
= 4815 1
* 4826 5
* 4901 17
= 4984 1
* 17 753
* 17 534
* 127 4987
= 4988 1
* 5 17
* 4990 527
* 4681 1
* 17 253
= 4992 4993
all 4922
spec 86 5 2123
spec 4995 17 4996
spec 4994 527 4997
* 69 527
* 363 534
= 5000 4848
spec 4886 5 4887
refl 4999
law 5003
subst 5001 69 4990 5002 5004
= 1 5000
* 363 1
* 127 70
= 5007 5008
spec 4926 5 4927
spec 5009 527 5010
subst 5006 4999 4986 5011 5004
subst 4989 4999 4991 5005 5012
subst 4989 4991 4973 4998 5013
* 17 1554
* 534 17
* 127 5016
= 5017 253
spec 4849 5 4850
refl 5015
law 5020
subst 5018 1554 753 5019 5021
spec 4941 5 4942
subst 4985 5015 4986 5022 5023
subst 4985 4986 4973 5014 5024
= 4815 4840
refl 4812
law 5027
subst 5026 4811 4826 4851 5028
subst 4982 4983 4973 5025 5029
subst 4981 4812 4973 5030 4970
subst 4817 4976 4974 4980 5031
subst 4975 4813 4974 5032 4970
= 4798 1936
= 4797 1
* 527 4990
* 534 4681
= 5037 1
* 5 4811
* 17 4814
= 5040 70
refl 5039
law 5042
subst 5041 4811 4826 4851 5043
* 753 17
* 4987 1
* 17 2030
= 5046 5047
spec 4995 527 4996
spec 5048 17 5049
* 1554 17
* 5016 127
= 5052 906
refl 5051
law 5054
subst 5053 1554 753 5019 5055
= 1 5052
* 5016 1
* 534 70
= 5058 5059
spec 4877 5 4878
spec 5060 17 5061
subst 5057 5051 5036 5062 5055
subst 5038 5051 5045 5056 5063
subst 5038 5045 5039 5050 5064
subst 5038 5039 4973 5044 5065
= 4797 2030
refl 4804
law 5068
subst 5067 69 4990 5002 5069
subst 5035 5036 4973 5066 5070
refl 4805
law 5072
subst 5034 4804 4973 5071 5073
subst 4810 4976 4974 4980 5074
subst 4810 4974 4813 5033 5075
subst 4810 4813 4807 4972 5076
mp 4808 4809 5077
intro 5078
mp 4802 4803 5079
intro 5080
mp 4796 2123 5081
intro 5082
gen 5083
mp 1412 2123 5084
intro 5085
dne 5086
mp 4787 2123 5087
intro 5088
gen 5089
mp 1415 2123 5090
intro 5091
dne 5092
mp 4778 2123 5093
intro 5094
gen 5095
mp 1753 2123 5096
intro 5097
dne 5098
intro 5099
intro 5100
gen 5101
gen 5102
gen 5103
gen 5104
mp 1760 4769 5105
intro 5106
spec 2357 1 2123
= 70 379
imp 5109 89
all 5110
imp 5111 89
= 1399 5
imp 5113 89
all 5114
imp 5115 89
imp 5116 1306
imp 5112 5117
spec 1742 1 2123
spec 1741 127 5119
spec 5118 17 5120
mp 512 5121 2123
mp 1754 5122 2123
mp 431 5108 5123
mp 283 5124 2123
intro 5125
intro 5126
gen 5127
intro 5128
intro 5129
gen 5130
gen 5131
gen 5132
mp 1750 5107 5133
intro 5134
= 1312 17
imp 5136 89
all 5137
imp 5138 89
= 1399 127
imp 5140 89
all 5141
imp 5142 89
= 4924 17
spec 5141 59 2123
* 379 69
= 5146 1
* 379 17
* 5148 5
= 5149 1
= 5149 64
refl 4923
law 5152
subst 5151 1310 127 2123 5153
subst 5150 253 17 2123 5154
= 1 5149
* 5148 1
* 379 70
= 5157 5158
* 1554 1
* 527 59
= 5160 5161
all 5162
spec 86 142 2123
spec 5163 5 5164
spec 5159 1 5165
subst 5156 4923 4924 5166 5153
subst 5147 4923 17 5155 5167
mp 5144 5145 5168
intro 5169
mp 5143 2123 5170
intro 5171
gen 5172
mp 256 2123 5173
intro 5174
dne 5175
mp 5139 2123 5176
intro 5177
gen 5178
mp 256 2123 5179
intro 5180
dne 5181
intro 5182
intro 5183
gen 5184
gen 5185
gen 5186
mp 1743 5135 5187
intro 5188
spec 1691 1 2123
mp 1687 2123 2123
intro 5191
intro 5192
mp 1690 5190 5193
intro 5194
dne 5195
= 51 732
= 733 732
imp 5198 89
all 5199
imp 5200 89
spec 4191 732 4192
+ 732 0
= 5203 732
spec 5199 0 2123
= 5203 1
= 5203 3831
refl 5203
law 5208
subst 5207 732 2258 2327 5209
subst 5206 2656 2258 2660 5210
subst 5206 2258 732 3171 5211
mp 5204 5205 5212
intro 5213
mp 5201 5202 5214
= 1238 732
imp 5216 89
all 5217
imp 5218 89
spec 1731 732 2123
spec 92 732 2123
mp 5219 5220 5221
spec 1268 1 2123
mp 1264 2123 2123
intro 5224
intro 5225
mp 1267 5223 5226
intro 5227
dne 5228
mp 1259 5229 2123
mp 1263 5222 5230
subst 1829 732 51 5231 3170
mp 5197 5215 5232
intro 5233
mp 1659 5196 5234
intro 5235
mp 1733 2123 5236
+ 2744 51
+ 1945 51
= 5239 1
refl 5
law 5241
subst 1208 5 1682 2123 5242
= 1 1668
subst 5244 1682 3218 3281 3279
= 5239 3259
= 1945 1
* 1 2258
* 5 2258
= 5249 1
+ 52 52
+ 3812 3812
= 5252 1
+ 1 52
+ 5 3812
= 5255 8
refl 5254
law 5257
subst 5256 52 1 3816 5258
+ 1 3812
= 5252 5260
refl 5251
law 5262
subst 5261 52 1 3816 5263
subst 5253 5254 1255 5259 5264
spec 3822 51 3824
subst 5250 5251 1255 5265 5266
= 1945 59
refl 2744
law 5269
subst 5268 732 2258 2327 5270
subst 5247 5248 1255 5267 5271
refl 5238
law 5273
subst 5246 2744 1255 5272 5274
subst 5240 3249 3218 3276 5275
subst 5240 3218 1682 5245 5276
subst 5240 1682 5 5243 5277
* 17 732
+ 5279 51
= 59 5280
imp 5281 89
all 5282
imp 5283 89
imp 1730 800
imp 5284 5285
all 5286
* 127 732
+ 5288 51
= 59 5289
imp 5290 89
all 5291
imp 5292 89
imp 5293 1693
all 5294
imp 5293 800
imp 283 5296
all 5297
imp 5295 5298
spec 1700 5238 2123
spec 5299 732 5300
spec 1725 1 2123
spec 1724 732 5302
mp 5287 5301 5303
subst 1732 5238 5 5278 5304
mp 1853 2123 5305
intro 5306
gen 5307
mp 1685 2123 5308
intro 5309
dne 5310
intro 5311
mp 1734 5237 5312
intro 5313
gen 5314
mp 1738 5189 5315
intro 5316
= 59 363
imp 5318 89
all 5319
imp 5320 89
= 70 1338
imp 5322 89
all 5323
imp 5324 89
+ 1338 5
= 70 5326
imp 5327 89
all 5328
imp 5329 89
imp 5330 1306
imp 5325 5331
spec 1287 1 2123
spec 1286 69 5333
spec 5332 51 5334
= 1 363
refl 69
law 5337
subst 5336 69 4990 5002 5338
= 70 163
imp 5340 89
all 5341
imp 5342 89
imp 1613 5343
spec 263 5 4753
spec 5344 17 5345
mp 283 5346 2123
subst 1306 4990 69 5339 5347
mp 5321 5335 5348
mp 1722 5349 2123
mp 1715 4607 5350
intro 5351
intro 5352
gen 5353
gen 5354
gen 5355
mp 1726 5317 5356
intro 5357
spec 1710 1 2123
spec 1709 51 5359
mp 1715 5360 2123
spec 97 1 2123
mp 97 5361 5362
intro 5363
gen 5364
mp 1717 5358 5365
intro 5366
imp 1156 89
imp 279 1354
imp 136 5369
spec 229 5 2123
spec 5370 1 5371
imp 207 136
imp 1283 5373
spec 1393 5 2123
spec 5374 1 5375
mp 1306 5376 2123
mp 207 5377 2123
mp 123 5372 5378
spec 1393 1 2123
spec 1392 5 5380
mp 283 5381 2123
mp 5368 5382 2123
mp 219 5379 5383
mp 119 2123 5384
intro 5385
subst 1208 5 0 2123 5242
subst 119 0 5 5387 2123
intro 5388
= 48 17
imp 5390 89
all 5391
imp 5392 89
spec 1706 5 2123
subst 431 1 0 2123 2123
mp 5393 5394 5395
mp 1156 5389 5396
subst 1228 1 5 5397 2336
mp 119 2123 5398
intro 5399
mp 207 5386 5400
intro 5401
dne 5402
mp 119 2123 5403
intro 5404
subst 1228 1 0 2123 2336
subst 1354 0 1 5406 2123
intro 5407
spec 1706 1 2123
subst 283 5 0 2123 2123
mp 1705 5409 5410
mp 206 5408 5411
mp 119 2123 5412
intro 5413
mp 5368 5405 5414
intro 5415
dne 5416
intro 5417
intro 5418
gen 5419
gen 5420
mp 1711 5367 5421
intro 5422
spec 49 1 2123
= 1 1505
refl 48
law 5426
subst 5425 48 5 2123 5427
subst 1354 48 0 5424 5428
mp 1156 2123 5429
intro 5430
gen 5431
mp 1704 2123 5432
intro 5433
dne 5434
intro 5435
gen 5436
mp 1707 5423 5437
intro 5438
mp 431 5108 2123
mp 283 5440 2123
intro 5441
intro 5442
gen 5443
intro 5444
gen 5445
gen 5446
mp 1701 5439 5447
intro 5448
+ 1074 1
= 5450 17
imp 5451 89
imp 1237 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
imp 1233 5457
imp 5458 89
imp 1851 5459
imp 5460 89
imp 5461 89
all 5462
spec 1187 1 2123
spec 1186 732 5464
imp 1227 1208
= 1239 127
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 1237 5471
imp 5472 89
imp 1233 5473
imp 5474 89
imp 5466 5475
imp 5476 89
imp 5477 89
all 5478
imp 1643 89
all 5480
imp 5481 89
spec 1225 5 2123
spec 5482 732 5483
= 127 1682
imp 5485 89
all 5486
imp 5487 89
= 17 1668
spec 5486 5 2123
* 732 17
+ 5491 51
= 1 5492
= 5492 1
imp 1227 1156
+ 5491 1
= 5496 127
imp 5497 89
imp 1237 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 1233 5503
imp 5504 89
imp 5495 5505
imp 5506 89
* 732 127
+ 5508 1
= 5509 142
imp 5510 89
imp 1237 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 1233 5516
imp 5517 89
imp 2846 5518
imp 5519 89
imp 1227 1189
= 1239 142
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
imp 1237 5526
imp 5527 89
imp 1233 5528
imp 5529 89
imp 5521 5530
imp 5531 89
imp 5532 5497
imp 5520 5533
= 5496 379
imp 5535 89
imp 1237 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 1233 5541
imp 5542 89
imp 5495 5543
imp 5544 89
= 1 142
imp 1227 5546
= 1239 379
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
imp 1237 5552
imp 5553 89
imp 1233 5554
imp 5555 89
imp 5547 5556
imp 5557 89
= 5450 142
imp 5558 5559
imp 5545 5560
all 5561
= 1162 527
imp 5563 89
imp 1161 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 508 5569
imp 5570 89
imp 1157 5571
imp 5572 89
= 1 379
imp 1155 5574
= 1191 527
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
imp 438 5580
imp 5581 89
imp 508 5582
imp 5583 89
imp 5575 5584
imp 5585 89
= 1141 379
imp 5586 5587
imp 5573 5588
all 5589
all 5590
spec 1377 17 2123
spec 5591 732 5592
spec 5562 5 5593
spec 5534 1 5594
mp 5507 5595 2123
mp 5477 5596 2123
= 5492 5496
imp 5532 800
= 127 1255
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
all 5599
imp 5604 5605
imp 5605 5604
imp 5607 89
imp 5606 5608
spec 1666 17 2123
mp 5606 2123 2123
intro 5611
intro 5612
mp 5609 5610 5613
intro 5614
dne 5615
mp 5604 5616 2123
spec 5599 1 5617
mp 5477 5618 2123
subst 1228 1 51 5619 2336
refl 1668
law 5621
subst 5598 51 1 5620 5622
subst 5494 5450 17 5597 5623
subst 5493 1668 17 5624 5622
mp 5489 5490 5625
intro 5626
mp 5488 2123 5627
intro 5628
gen 5629
mp 5479 5484 5630
intro 5631
dne 5632
mp 3185 2123 5633
intro 5634
gen 5635
mp 5463 5465 5636
intro 5637
dne 5638
intro 5639
mp 1687 2123 5640
= 17 1255
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
spec 1680 1 2123
subst 1659 1682 5 5243 5647
mp 5646 2123 5648
intro 5649
gen 5650
mp 1685 2123 5651
intro 5652
dne 5653
intro 5654
mp 1688 5641 5655
intro 5656
gen 5657
mp 1692 5449 5658
intro 5659
spec 1674 1 2123
imp 1679 1673
imp 1673 1679
imp 5663 89
imp 5662 5664
spec 1268 1682 2123
mp 5662 2123 2123
intro 5667
intro 5668
mp 5665 5666 5669
intro 5670
dne 5671
mp 1679 5672 2123
mp 1673 5661 5673
intro 5674
gen 5675
mp 1681 5660 5676
intro 5677
= 1238 5492
imp 5679 89
spec 1671 5 2123
spec 5680 1 5681
mp 1669 5682 2123
mp 89 2123 5683
intro 5684
gen 5685
mp 1671 2123 5686
intro 5687
dne 5688
intro 5689
gen 5690
mp 1675 5678 5691
intro 5692
imp 219 89
s 5492
+ 5695 1
= 5696 5492
imp 5697 89
all 5698
imp 5699 89
spec 196 1668 2123
+ 5492 1
= 5702 5492
imp 5703 89
all 5704
imp 5705 89
+ 5508 51
s 5707
+ 5708 1
= 5709 5707
imp 5710 89
all 5711
imp 5712 89
+ 5707 1
= 5714 5
imp 5715 89
all 5716
imp 5717 89
= 5709 5
imp 5719 89
all 5720
imp 5721 89
imp 5718 5722
imp 5713 5723
* 732 142
+ 5725 51
s 5726
+ 5727 1
= 5728 17
imp 5729 89
all 5730
imp 5731 89
= 5728 5
imp 5733 89
all 5734
imp 5735 89
imp 123 5736
imp 5732 5737
all 5738
s 1668
spec 140 5740 2123
spec 5739 1668 5741
spec 5724 1668 5742
* 732 183
+ 5744 1
= 5745 5492
imp 5746 89
all 5747
imp 5748 89
= 5696 5744
imp 5750 89
all 5751
imp 5752 89
* 732 298
= 5709 5754
imp 5755 89
all 5756
imp 5757 89
+ 5754 1
= 5759 5
imp 5760 89
all 5761
imp 5762 89
imp 5763 5722
imp 5758 5764
* 732 6
spec 5739 5766 5741
spec 5765 1668 5767
= 5740 5766
= 5695 1
imp 5770 5722
spec 125 5740 2123
spec 5771 5766 5772
+ 51 3866
= 1 5744
= 5744 1
* 2258 2079
* 2258 2280
= 5778 1
+ 2079 2079
+ 2280 2280
= 5781 1
+ 5 2079
+ 51 5783
+ 17 2280
+ 51 5785
= 5786 231
+ 17 231
+ 51 25
= 5788 5789
+ 127 8
+ 5 128
= 5791 5792
all 5793
spec 34 5 2123
spec 5794 51 5795
spec 5790 5 5796
refl 5784
law 5798
subst 5787 5783 3866 5797 5799
= 2287 5789
spec 2622 5 2623
spec 5801 2079 5802
subst 5782 5784 5774 5800 5803
* 51 2079
+ 5805 5805
* 51 2280
+ 5807 5807
= 5808 1
+ 2079 5805
+ 2280 5807
= 5811 2287
= 5807 1
+ 2692 734
+ 2692 3113
= 5815 1
+ 51 734
+ 51 3113
= 5818 231
refl 5817
law 5820
subst 5819 734 5 3117 5821
+ 1 3113
= 5815 5823
refl 5814
law 5825
subst 5824 2692 51 2697 5826
subst 5816 5817 2079 5822 5827
spec 2709 5 2715
subst 5813 5814 2079 5828 5829
refl 5810
law 5831
subst 5812 5805 2079 5830 5832
+ 1 5807
= 5808 5834
refl 5806
law 5836
subst 5835 5805 2079 5830 5837
subst 5809 5810 5780 5833 5838
spec 2729 2079 2735
subst 5779 5806 5780 5839 5840
subst 5779 5780 5774 5804 5841
* 2258 6
* 2258 183
= 5844 2727
= 183 1
spec 3122 51 3123
+ 17 51
= 1 5848
= 5848 1
+ 17 0
s 5851
= 5852 208
refl 3833
law 5854
subst 5853 3285 5 3287 5855
addS 5 0
law 5857
subst 5850 3833 6 5856 5858
refl 3261
law 5860
subst 5849 3261 6 5859 5861
subst 5846 3261 2079 5847 5862
refl 5843
law 5864
subst 5845 6 2079 5863 5865
* 1 183
= 5744 5867
refl 5766
law 5869
subst 5868 732 2258 2327 5870
subst 5776 5843 5777 5866 5871
subst 5776 5777 5774 5842 5872
subst 5775 5766 5774 5873 5870
+ 3866 51
+ 17 17
+ 51 5876
+ 5877 51
= 5878 1
+ 51 3251
+ 5876 51
+ 51 5881
= 5882 231
= 5881 1
+ 17 5848
= 5885 25
refl 3262
law 5887
subst 5886 3261 2079 5847 5888
+ 5876 1
+ 17 25
= 5890 5891
= 174 5791
all 5893
spec 23 5 2123
spec 5894 5 5895
spec 5892 51 5896
subst 5884 3262 5783 5889 5897
subst 5884 5783 3866 5797 5898
refl 5880
law 5900
subst 5883 3251 3866 5899 5901
+ 5877 1
+ 51 5890
= 5903 5904
spec 2622 3250 2623
spec 5905 51 5906
subst 5879 5880 5774 5902 5907
s 3866
= 1 5878
+ 3866 0
s 5911
+ 5877 0
s 5913
= 5914 208
add0 3866
law 5916
refl 5912
law 5918
subst 5915 5911 3866 5917 5919
addS 3866 0
law 5921
subst 5879 5912 5909 5920 5922
refl 5875
law 5924
subst 5910 5875 5909 5923 5925
= 5695 208
= 5492 3259
= 5491 1
* 2258 17
= 5930 1
+ 3113 3113
= 5932 1
+ 17 3113
= 5934 25
refl 3228
law 5936
subst 5935 734 5 3117 5937
= 5932 5823
refl 3225
law 5940
subst 5939 734 5 3117 5941
subst 5933 3228 3250 5938 5942
spec 2729 5 2735
subst 5931 3225 3250 5943 5944
= 5491 4840
refl 1074
law 5947
subst 5946 732 2258 2327 5948
subst 5929 3223 3250 5945 5949
subst 5928 1074 3250 5950 5622
subst 5494 3251 3866 5899 5951
refl 5740
law 5953
subst 5927 1668 3866 5952 5954
subst 5770 5909 5875 5926 5955
subst 5770 5875 5774 5908 5956
subst 5770 5774 5766 5874 5957
mp 5769 5773 5958
mp 5753 5768 5959
= 5450 5492
imp 5961 89
all 5962
imp 5963 89
= 5745 1074
imp 5965 89
all 5966
imp 5967 89
= 5759 5491
imp 5969 89
all 5970
imp 5971 89
= 5496 5
imp 5973 89
all 5974
imp 5975 89
imp 5976 5763
imp 5972 5977
* 732 576
+ 5979 1
= 5980 17
imp 5981 89
all 5982
imp 5983 89
= 5980 5
imp 5985 89
all 5986
imp 5987 89
imp 123 5988
imp 5984 5989
all 5990
spec 140 5766 2123
spec 5991 1238 5992
spec 5978 1668 5993
= 680 5
imp 5995 89
all 5996
imp 5997 89
= 5759 1074
imp 5999 89
all 6000
imp 6001 89
imp 5998 6002
imp 5201 6003
= 5496 1074
imp 6005 89
all 6006
imp 6007 89
imp 123 6008
imp 5201 6009
all 6010
= 733 127
imp 6012 89
all 6013
imp 6014 89
= 5496 163
imp 6016 89
all 6017
imp 6018 89
imp 123 6019
imp 6015 6020
all 6021
all 6022
spec 172 732 2123
spec 6023 732 6024
spec 6011 6 6025
spec 6004 1 6026
spec 107 732 2123
mp 5201 6027 6028
spec 574 1 2123
spec 573 5 6030
mp 5694 6031 2123
mp 201 6029 6032
mp 5968 5994 6033
imp 3222 5976
spec 125 1238 2123
spec 6035 1668 6036
mp 1669 6037 2123
mp 5964 6034 6038
mp 5749 5960 6039
mp 5700 5743 6040
spec 107 1668 2123
mp 5706 6041 6042
mp 5700 5701 6043
mp 89 2123 6044
intro 6045
s 5491
+ 6047 1
= 6048 5491
imp 6049 89
all 6050
imp 6051 89
spec 196 1074 2123
= 5496 5491
imp 6054 89
all 6055
imp 6056 89
s 5508
+ 6058 1
= 6059 5508
imp 6060 89
all 6061
imp 6062 89
= 5509 5
imp 6064 89
all 6065
imp 6066 89
= 6059 5
imp 6068 89
all 6069
imp 6070 89
imp 6067 6071
imp 6063 6072
s 5725
+ 6074 1
= 6075 17
imp 6076 89
all 6077
imp 6078 89
= 6075 5
imp 6080 89
all 6081
imp 6082 89
imp 123 6083
imp 6079 6084
all 6085
spec 140 1075 2123
spec 6086 1074 6087
spec 6073 1074 6088
= 5450 5491
imp 6090 89
all 6091
imp 6092 89
= 6048 1074
imp 6094 89
all 6095
imp 6096 89
= 6059 5491
imp 6098 89
all 6099
imp 6100 89
imp 5976 6071
imp 6101 6102
spec 6086 1238 6087
spec 6103 1074 6104
= 1075 1238
= 6047 1
imp 6107 6071
spec 125 1075 2123
spec 6108 1238 6109
= 1 1074
subst 6111 1238 1668 2123 3242
subst 5493 1668 3866 5952 5622
s 3250
= 1 5881
+ 3250 0
s 6116
+ 5876 0
s 6118
= 6119 208
add0 3250
law 6121
refl 6117
law 6123
subst 6120 6116 3250 6122 6124
addS 3250 0
law 6126
subst 5884 6117 6114 6125 6127
refl 3251
law 6129
subst 6115 3251 6114 6128 6130
= 6047 208
refl 1075
law 6133
subst 6132 1074 3250 5950 6134
subst 6107 6114 3251 6131 6135
subst 6107 3251 3866 5899 6136
subst 6107 3866 1668 6113 6137
subst 6107 1668 1238 6112 6138
mp 6106 6110 6139
mp 6097 6105 6140
spec 6011 1 6025
spec 6010 5 6142
mp 5201 6143 6028
mp 219 6144 2123
mp 6093 6141 6145
mp 6052 6089 6146
spec 107 1074 2123
mp 6057 6147 6148
mp 6052 6053 6149
mp 89 2123 6150
intro 6151
mp 5694 6046 6152
intro 6153
dne 6154
intro 6155
gen 6156
gen 6157
mp 1672 5693 6158
intro 6159
imp 5477 1251
spec 1253 5 2123
spec 6161 1 6162
mp 1250 6163 2123
imp 5645 3550
imp 3550 5645
imp 6166 89
imp 6165 6167
spec 1268 5 2123
mp 6166 2123 2123
intro 6170
intro 6171
mp 6168 6169 6172
intro 6173
dne 6174
imp 206 3550
imp 3550 206
imp 6177 89
imp 6176 6178
= 1238 127
imp 6180 89
all 6181
imp 6182 89
imp 206 6183
imp 6183 206
imp 6185 89
imp 6184 6186
imp 6187 89
imp 5477 6188
imp 206 4747
imp 4747 206
imp 6191 89
imp 6190 6192
imp 6193 89
imp 1643 6194
all 6195
spec 1621 5 2123
spec 6196 732 6197
spec 6189 1 6198
mp 1250 6199 2123
mp 6176 2123 2123
intro 6201
intro 6202
mp 6179 6200 6203
intro 6204
dne 6205
mp 206 6206 2123
mp 3550 6175 6207
mp 5645 2123 6208
intro 6209
mp 207 6164 6210
intro 6211
gen 6212
intro 6213
mp 1662 2123 6214
imp 1250 89
all 6216
spec 1225 1 2123
spec 1224 732 6218
= 0 51
imp 244 2934
spec 204 0 2123
spec 6221 51 6222
spec 235 0 2123
mp 1906 6223 6224
imp 5477 800
spec 6226 1 2123
mp 1250 6227 2123
imp 5477 206
all 6229
imp 5645 6230
imp 6230 5645
imp 6232 89
imp 6231 6233
spec 1657 5 2123
mp 6231 2123 2123
intro 6236
intro 6237
mp 6234 6235 6238
intro 6239
dne 6240
mp 5645 6241 2123
spec 6229 1 6242
mp 1250 6243 2123
subst 1228 1 0 6244 2336
subst 2933 1 51 6228 6245
mp 6220 6225 6246
mp 89 2123 6247
intro 6248
gen 6249
mp 6217 6219 6250
intro 6251
dne 6252
intro 6253
intro 6254
mp 1663 6215 6255
intro 6256
gen 6257
mp 1667 6160 6258
intro 6259
+ 0 1238
= 1854 6261
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
+ 127 69
= 6269 4609
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 1221 206
all 6277
imp 244 6278
imp 6276 6279
spec 1649 1 2123
spec 1648 0 6281
spec 6280 732 6282
imp 1263 6268
spec 1428 732 2123
spec 6284 1 6285
mp 1263 6286 5230
mp 6268 6283 6287
mp 1233 6288 3173
intro 6289
mp 1653 2123 6290
mp 1265 2123 2123
intro 6292
intro 6293
mp 1267 5223 6294
intro 6295
dne 6296
imp 6268 1263
spec 1308 732 2123
spec 6298 1 6299
= 3198 6261
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
+ 142 1074
+ 17 1238
= 6308 6309
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
spec 6229 1 2123
mp 1250 6317 2123
+ 127 1238
= 1854 6319
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
= 3198 6309
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 6326
all 6334
spec 1332 732 2123
spec 6335 1 6336
spec 6334 5 6337
+ 142 1238
= 1854 6339
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 5477 6346
+ 379 253
= 1294 6348
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 1643 6355
all 6356
spec 1389 5 2123
spec 6357 732 6358
spec 6347 1 6359
mp 1250 6360 2123
mp 6326 6338 6361
subst 6316 1 0 6318 6362
mp 6307 2123 6363
intro 6364
gen 6365
mp 6217 6219 6366
intro 6367
dne 6368
mp 6268 6300 6369
mp 1263 6297 6370
intro 6371
mp 1654 6291 6372
intro 6373
gen 6374
mp 1658 6260 6375
intro 6376
= 680 17
imp 6378 89
all 6379
imp 6380 89
= 184 142
imp 6382 89
all 6383
imp 6384 89
imp 1161 119
imp 6385 6386
imp 1481 6387
all 6388
spec 1471 5 2123
spec 6389 1 6390
spec 1469 17 6391
+ 379 163
= 6393 1379
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
+ 527 1312
= 1311 6401
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
+ 527 1310
= 6409 1313
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 1320
imp 6408 6417
+ 127 1554
+ 17 1556
= 6419 6420
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
= 4770 6420
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6427 6434
imp 4778 6435
all 6436
all 6437
spec 1493 5 2123
spec 6438 1 6439
spec 1491 127 6440
spec 6418 17 6441
imp 1155 5546
= 1191 379
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
imp 438 6448
imp 6449 89
imp 508 6450
imp 6451 89
imp 6443 6452
imp 6453 89
= 1321 6401
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 6454 6461
imp 1156 5574
= 1210 527
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
imp 394 6468
imp 6469 89
imp 240 6470
imp 6471 89
imp 6463 6472
imp 6473 89
+ 534 253
= 1294 6475
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6474 6482
all 6483
spec 1389 127 2123
spec 6484 5 6485
spec 6462 1 6486
mp 1643 6487 2123
mp 6355 6442 6488
mp 6400 6489 2123
mp 1386 6392 6490
mp 1640 2123 2123
intro 6492
intro 6493
mp 1642 2123 6494
intro 6495
dne 6496
= 231 298
imp 6498 89
all 6499
imp 6500 89
= 231 576
imp 6502 89
all 6503
imp 6504 89
= 577 5
imp 6506 89
all 6507
imp 6508 89
imp 6509 244
imp 6505 6510
imp 123 244
imp 240 6512
all 6513
spec 140 51 2123
spec 6514 183 6515
spec 6511 5 6516
= 2 127
imp 6518 89
all 6519
imp 6520 89
imp 112 235
spec 190 0 2123
spec 6522 17 6523
spec 112 17 2123
mp 6521 6524 6525
mp 6501 6517 6526
mp 6381 6527 2123
mp 240 6497 6528
mp 394 2123 2123
intro 6530
intro 6531
mp 1638 6529 6532
intro 6533
dne 6534
mp 394 6491 6535
mp 6381 6536 2123
intro 6537
gen 6538
intro 6539
intro 6540
gen 6541
gen 6542
gen 6543
mp 1650 6377 6544
intro 6545
+ 142 163
= 6547 1295
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
+ 0 1312
= 1321 6555
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
imp 6562 1283
spec 1308 5 2123
spec 6563 17 6564
+ 379 1310
= 6566 1313
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
= 2412 1409
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 1481 6580
all 6581
spec 1332 5 2123
spec 6582 1 6583
spec 1330 17 6584
+ 379 1312
= 1321 6586
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 1202 6593
imp 1156 5546
= 1210 379
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
imp 394 6600
imp 6601 89
imp 240 6602
imp 6603 89
imp 6595 6604
imp 6605 89
+ 527 253
= 1294 6607
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6606 6614
all 6615
spec 1389 17 2123
spec 6616 5 6617
spec 6594 1 6618
mp 1221 6619 2123
mp 1386 6585 6620
subst 6573 1 0 2123 6621
mp 6554 6565 6622
intro 6623
mp 1614 2123 6624
imp 1155 206
= 1191 0
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 438 6631
imp 6632 89
imp 508 6633
imp 6634 89
imp 6626 6635
imp 6636 89
imp 6637 89
all 6638
imp 1606 89
all 6640
imp 6641 89
spec 1225 0 2123
spec 6642 5 6643
imp 1993 206
+ 1312 5
= 6646 0
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
imp 1161 6651
imp 6652 89
imp 374 6653
imp 6654 89
imp 6645 6655
imp 6656 89
imp 6657 206
spec 1608 17 2123
spec 6658 1 6659
mp 6637 6660 2123
= 6566 6555
imp 6662 89
all 6663
imp 6664 89
imp 6665 89
all 6666
imp 6667 89
imp 6668 119
imp 119 6668
imp 6670 89
imp 6669 6671
= 17 142
imp 1993 6673
= 680 142
imp 6675 89
all 6676
imp 6677 89
+ 1312 127
= 6679 379
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
imp 6678 6684
imp 6685 89
imp 374 6686
imp 6687 89
imp 6674 6688
imp 6689 89
+ 527 1396
+ 0 1399
= 6691 6692
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6699 1354
imp 1354 6699
imp 6701 89
imp 6700 6702
imp 6703 89
imp 6657 6704
imp 6690 6705
= 5 379
imp 1522 6707
= 1529 527
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
imp 526 6713
imp 6714 89
imp 1528 6715
imp 6716 89
imp 6708 6717
imp 6718 89
imp 1522 206
= 1542 0
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
imp 1347 6725
imp 6726 89
imp 1528 6727
imp 6728 89
imp 6720 6729
imp 6730 89
+ 534 1554
+ 0 1556
= 6732 6733
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6740 119
imp 119 6740
imp 6742 89
imp 6741 6743
imp 6744 89
imp 6731 6745
imp 6719 6746
all 6747
= 379 0
= 5 527
imp 6749 6750
+ 1556 17
= 6752 534
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
imp 698 6757
imp 6758 89
imp 2811 6759
imp 6760 89
imp 6751 6761
imp 6762 89
imp 6749 1208
+ 1556 5
= 6765 127
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 2779 6770
imp 6771 89
imp 2811 6772
imp 6773 89
imp 6764 6774
imp 6775 89
+ 705 2028
= 6777 4780
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 6784 119
imp 119 6784
imp 6786 89
imp 6785 6787
imp 6788 89
imp 6776 6789
imp 6763 6790
all 6791
all 6792
= 527 0
imp 6794 1523
= 231 534
imp 6796 89
all 6797
imp 6798 89
+ 2030 17
= 6800 142
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
imp 859 6805
imp 6806 89
imp 6799 6807
imp 6808 89
imp 6795 6809
imp 6810 89
imp 6794 1208
= 7 534
imp 6813 89
all 6814
imp 6815 89
+ 2030 5
= 6817 127
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
imp 6816 6822
imp 6823 89
imp 6799 6824
imp 6825 89
imp 6812 6826
imp 6827 89
+ 379 2052
+ 142 2054
= 6829 6830
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 6837 119
imp 119 6837
imp 6839 89
imp 6838 6840
imp 6841 89
imp 6828 6842
imp 6811 6843
all 6844
all 6845
all 6846
spec 1575 17 2123
spec 6847 127 6848
spec 6793 0 6849
spec 6748 5 6850
spec 6706 1 6851
mp 1589 6852 2123
mp 6637 6853 2123
mp 6669 2123 2123
intro 6855
intro 6856
mp 6672 6854 6857
intro 6858
dne 6859
= 1312 5
imp 6861 89
all 6862
imp 6863 89
= 2412 6692
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
imp 6864 6871
spec 1428 17 2123
spec 6872 127 6873
mp 4726 6874 2123
mp 6668 6860 6875
subst 1354 1 0 6661 6876
mp 1156 2123 6877
intro 6878
gen 6879
mp 6639 6644 6880
intro 6881
dne 6882
intro 6883
mp 1615 6625 6884
intro 6885
intro 6886
gen 6887
gen 6888
gen 6889
mp 1622 6546 6890
intro 6891
= 0 0
imp 1156 6893
+ 70 0
= 6895 0
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
imp 240 6900
imp 6901 89
imp 240 6902
imp 6903 89
imp 6894 6904
imp 6905 89
= 1578 0
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
imp 971 6911
imp 6912 89
imp 508 6913
imp 6914 89
imp 1157 6915
imp 6916 89
imp 6637 119
imp 6917 6918
imp 1993 1156
+ 1312 17
= 6921 0
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 6385 6926
imp 6927 89
imp 374 6928
imp 6929 89
imp 6920 6930
imp 6931 89
imp 6657 119
imp 6932 6933
all 6934
all 6919
all 6936
spec 1594 0 2123
spec 6937 5 6938
spec 6935 1 6939
spec 6919 0 6940
mp 1606 6941 2123
intro 2942
mp 6894 2123 6943
mp 240 2123 2123
* 5 0
+ 6946 0
= 6947 0
spec 6897 0 2123
* 17 0
+ 6950 0
= 6951 1
+ 0 0
add0 0
law 6954
= 6951 3831
mul0 5
law 6957
refl 6947
law 6959
subst 6956 6946 0 6958 6960
subst 6952 6953 0 6955 6961
mp 6948 6949 6962
intro 6963
mp 6899 6945 6964
intro 6965
intro 6966
mp 6903 6944 6967
intro 6968
mp 6906 6942 6969
intro 6970
gen 6971
gen 6972
mp 1609 6892 6973
intro 6974
imp 1155 89
imp 6678 1580
imp 6977 89
= 6921 379
imp 6979 89
all 6980
imp 6981 89
imp 6982 89
imp 6385 6983
imp 6984 89
= 127 17
imp 1337 6980
imp 6987 89
imp 6986 89
imp 119 6989
= 577 379
imp 6991 89
all 6992
imp 6993 89
+ 1310 127
= 6995 379
imp 6996 89
imp 6994 6997
imp 6998 89
+ 578 1
= 7000 527
imp 7001 89
all 7002
imp 7003 89
+ 5148 142
= 7005 527
imp 7006 89
imp 7004 7007
imp 7008 89
+ 1396 1
= 7010 527
imp 7011 89
imp 2779 7012
imp 7013 89
imp 2547 89
imp 37 7015
imp 7016 89
imp 7014 7017
imp 7009 7018
= 1964 534
imp 7020 89
all 7021
imp 7022 89
* 527 127
+ 7024 379
= 7025 534
imp 7026 89
imp 7023 7027
imp 7028 89
+ 1554 1
= 7030 534
imp 7031 89
imp 6816 7032
imp 7033 89
imp 2311 89
imp 1353 7035
imp 7036 89
imp 7034 7037
imp 7029 7038
all 7039
= 680 705
imp 7041 89
all 7042
imp 7043 89
* 534 142
+ 7045 17
= 7046 705
imp 7047 89
imp 7044 7048
imp 7049 89
= 7 705
imp 7051 89
all 7052
imp 7053 89
+ 2028 1
= 7055 705
imp 7056 89
imp 7054 7057
imp 7058 89
= 142 5
imp 7060 1355
imp 7061 89
imp 7059 7062
imp 7050 7063
all 7064
all 7065
= 680 954
imp 7067 89
all 7068
imp 7069 89
* 705 127
+ 7071 17
= 7072 954
imp 7073 89
imp 7070 7074
imp 7075 89
= 7 954
imp 7077 89
all 7078
imp 7079 89
+ 2052 1
= 7081 954
imp 7082 89
imp 7080 7083
imp 7084 89
imp 7085 1357
imp 7076 7086
all 7087
all 7088
all 7089
= 1339 2359
imp 7091 89
imp 1337 7092
imp 7093 89
= 1348 2359
imp 7095 89
imp 1347 7096
imp 7097 89
imp 7098 1357
imp 7094 7099
all 7100
all 7101
all 7102
all 7103
spec 1364 379 2123
spec 7104 142 7105
spec 7090 5 7106
spec 7066 127 7107
spec 7040 1 7108
spec 7019 17 7109
mp 6999 7110 2123
mp 6988 7111 2123
mp 6986 2123 2123
intro 7113
intro 7114
mp 6990 7112 7115
intro 7116
dne 7117
intro 7118
mp 1337 2123 2123
mp 6979 7120 2123
intro 7121
mp 6988 7119 7122
mp 6986 2123 7123
intro 7124
gen 7125
mp 6981 2123 7126
intro 7127
dne 7128
intro 7129
mp 6982 2123 2123
intro 7131
intro 7132
mp 6984 2123 7133
intro 7134
dne 7135
mp 6982 7130 7136
intro 7137
mp 6385 2123 2123
intro 7139
intro 7140
mp 6984 2123 7141
intro 7142
dne 7143
mp 6385 7138 7144
intro 7145
= 5 142
imp 1993 7147
imp 374 6985
imp 7149 89
imp 7148 7150
mp 7149 2123 2123
intro 7152
intro 7153
mp 7151 2123 7154
intro 7155
dne 7156
= 0 127
imp 7158 89
= 2 142
imp 7160 89
all 7161
imp 7162 89
spec 2936 127 2937
spec 112 127 2123
mp 7163 7164 7165
subst 206 0 127 2123 2942
mp 1993 2123 7167
intro 7168
mp 7159 7166 7169
mp 374 7157 7170
mp 6985 7146 7171
intro 7172
mp 6678 2123 2123
mp 1579 7174 2123
intro 7175
mp 6978 7173 7176
mp 37 2123 7177
intro 7178
gen 7179
mp 1581 2123 7180
intro 7181
dne 7182
intro 7183
mp 1582 2123 2123
intro 7185
intro 7186
mp 1584 2123 7187
intro 7188
dne 7189
mp 1582 7184 7190
intro 7191
mp 971 2123 2123
intro 7193
intro 7194
mp 1584 2123 7195
intro 7196
dne 7197
mp 971 7192 7198
intro 7199
mp 1586 2123 2123
intro 7201
intro 7202
mp 1588 2123 7203
intro 7204
dne 7205
= 0 17
imp 7207 89
spec 2936 17 2937
mp 6521 7209 6525
subst 206 0 17 2123 2942
mp 1155 2123 7211
intro 7212
mp 7208 7210 7213
mp 508 7206 7214
mp 1585 7200 7215
mp 119 2123 7216
intro 7217
mp 1190 2123 2123
intro 7219
intro 7220
mp 1201 2123 7221
intro 7222
dne 7223
mp 1155 7224 2123
subst 1228 1 127 7225 2336
mp 1577 2123 2123
intro 7227
intro 7228
mp 1588 2123 7229
intro 7230
dne 7231
mp 1155 7232 2123
subst 1354 127 1 7226 7233
mp 119 2123 7234
intro 7235
mp 6976 7218 7236
intro 7237
dne 7238
intro 7239
intro 7240
gen 7241
gen 7242
gen 7243
gen 7244
mp 1595 6975 7245
intro 7246
+ 142 2028
+ 17 2030
= 7248 7249
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
= 680 527
imp 7257 89
all 7258
imp 7259 89
imp 2779 1354
imp 7260 7261
imp 7256 7262
+ 127 2052
+ 17 2054
= 7264 7265
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
imp 6816 119
imp 859 7273
imp 7272 7274
all 7275
spec 1471 142 2123
spec 7276 5 7277
spec 7263 1 7278
= 1555 6420
imp 7280 89
all 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
+ 379 1556
= 6419 7287
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
+ 527 2030
= 7248 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
all 7300
imp 7301 89
+ 527 2028
= 7303 7249
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 7310 7256
imp 7302 7311
+ 127 2054
= 6829 7313
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
= 6829 7265
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
imp 7272 7327
imp 7320 7328
all 7329
* 954 5
+ 142 7331
* 954 1
+ 127 7333
= 7332 7334
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
all 7339
imp 7340 89
+ 127 7331
+ 17 7333
= 7342 7343
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
= 7332 7343
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7350 7357
imp 7341 7358
all 7359
all 7360
spec 1493 142 2123
spec 7361 5 7362
spec 7330 127 7363
spec 7312 1 7364
imp 6749 5546
= 6765 379
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 2779 7371
imp 7372 89
imp 2811 7373
imp 7374 89
imp 7366 7375
imp 7376 89
= 2029 7295
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 7377 7384
spec 6484 142 6485
spec 7385 5 7386
mp 1540 7387 2123
mp 7294 7365 7388
+ 379 2030
= 7303 7390
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
all 7395
imp 7396 89
= 4779 7249
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 7404 7310
imp 7397 7405
+ 534 2052
= 7407 7313
imp 7408 89
all 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
= 7407 7265
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
all 7419
imp 7420 89
imp 7272 7421
imp 7414 7422
all 7423
spec 7361 127 7362
spec 7424 17 7425
spec 7406 1 7426
mp 1564 7427 2123
+ 17 1554
= 7429 1557
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
+ 127 2028
= 7437 7249
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
all 7442
imp 7443 89
+ 127 2030
= 2029 7445
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
imp 7444 7452
= 2053 7313
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7272 7460
all 7461
spec 1332 142 2123
spec 7462 1 7463
spec 7453 17 7464
imp 6749 1189
= 6765 142
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
imp 2779 7471
imp 7472 89
imp 2811 7473
imp 7474 89
imp 7466 7475
imp 7476 89
= 2029 7390
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7477 7484
spec 6616 142 6617
spec 7485 1 7486
mp 1553 7487 2123
mp 7436 7465 7488
mp 6434 7428 7489
mp 7286 7389 7490
mp 6427 7279 7491
mp 1537 2123 2123
intro 7493
intro 7494
mp 1539 2123 7495
intro 7496
dne 7497
mp 1528 7498 2946
mp 526 2123 2123
intro 7500
intro 7501
mp 1535 7499 7502
intro 7503
dne 7504
mp 526 7492 7505
mp 1550 2123 2123
intro 7507
intro 7508
mp 1552 2123 7509
intro 7510
dne 7511
mp 1528 7512 2946
mp 1347 2123 2123
intro 7514
intro 7515
mp 1548 7513 7516
intro 7517
dne 7518
mp 1347 7506 7519
mp 119 2123 7520
intro 7521
mp 1541 2123 2123
intro 7523
intro 7524
mp 1552 2123 7525
intro 7526
dne 7527
mp 1522 7528 2123
subst 1228 1 17 7529 2336
+ 379 1505
+ 142 48
= 7531 7532
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7539 6986
imp 6986 7539
imp 7541 89
imp 7540 7542
+ 527 1505
= 7544 1507
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
all 7549
imp 7550 89
imp 7551 2547
imp 2547 7551
imp 7553 89
imp 7552 7554
imp 7555 89
spec 1520 127 2123
spec 7556 17 7557
mp 7540 2123 2123
intro 7559
intro 7560
mp 7543 7558 7561
intro 7562
dne 7563
+ 527 69
+ 379 70
= 7565 7566
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
all 7571
imp 7572 89
subst 7573 142 0 2123 2123
mp 7539 7564 7574
subst 2547 17 1 7530 7575
mp 1524 2123 2123
intro 7577
intro 7578
mp 1539 2123 7579
intro 7580
dne 7581
mp 1522 7582 2123
subst 1354 127 1 7576 7583
mp 119 2123 7584
intro 7585
mp 2788 7522 7586
intro 7587
dne 7588
intro 7589
mp 1565 2123 7590
= 6419 1557
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
all 7596
imp 7597 89
= 1555 4771
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
= 7303 4780
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
imp 7256 7310
imp 7612 7613
spec 7424 5 7425
spec 7614 17 7615
= 2029 4780
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
imp 7256 7623
spec 7462 5 7463
spec 7624 127 7625
mp 7294 7626 7388
mp 7605 7616 7627
subst 1208 5 1 2123 5242
subst 7484 1 5 7629 7488
mp 7598 7628 7630
intro 7631
mp 1566 7591 7632
intro 7633
intro 7634
intro 7635
gen 7636
gen 7637
gen 7638
gen 7639
gen 7640
mp 1576 7247 7641
intro 7642
* 0 17
+ 142 7644
= 7645 1
= 1506 1
add0 17
law 7648
= 1506 128
refl 1507
law 7651
subst 7650 48 0 5424 7652
subst 7647 5851 17 7649 7653
subst 7646 1507 17 7654 2123
= 1 7645
+ 127 0
add0 127
law 7658
= 7645 143
spec 49 5 2123
refl 1506
law 7662
subst 7660 1505 0 7661 7663
subst 7646 7657 127 7659 7664
subst 7656 1506 127 7665 7663
subst 2547 1506 17 7655 7666
mp 6986 2123 7667
intro 7668
gen 7669
mp 1510 2123 7670
intro 7671
dne 7672
mp 37 2123 7673
intro 7674
gen 7675
mp 1513 2123 7676
intro 7677
dne 7678
intro 7679
mp 1515 2123 7680
+ 142 1505
= 7682 1507
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
+ 17 1505
= 7690 1507
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
spec 1503 0 2123
spec 7697 5 7698
subst 7689 5 1 2123 7699
intro 7700
mp 1516 7681 7701
intro 7702
gen 7703
gen 7704
mp 1521 7643 7705
intro 7706
+ 5 6950
+ 5 70
= 7708 7709
imp 7710 89
all 7711
imp 7712 89
spec 1500 0 2123
+ 1 6946
= 7715 7715
spec 7711 0 2123
refl 7715
law 7718
mp 7716 7717 7719
intro 7720
mp 7713 7714 7721
intro 7722
gen 7723
gen 7724
mp 1504 7707 7725
intro 7726
= 7407 4789
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
+ 705 7331
+ 527 7333
= 7735 7736
imp 7737 89
all 7738
imp 7739 89
imp 7740 89
all 7741
imp 7742 89
* 705 148
+ 534 7744
= 7745 4789
imp 7746 89
all 7747
imp 7748 89
spec 7741 150 2123
* 534 150
+ 527 7751
* 534 25
+ 142 7753
= 7752 7754
spec 7747 25 2123
= 7745 1
+ 527 4814
+ 7758 2028
* 705 142
+ 534 7760
* 705 17
+ 7761 7762
= 7763 1
+ 379 5016
+ 7765 2028
+ 527 7071
+ 7767 7762
= 7768 1
+ 4779 5016
+ 527 7762
+ 7771 7071
= 7772 1
+ 4780 5016
+ 6829 7071
= 7775 1
+ 4987 142
+ 4848 7777
* 705 150
+ 379 7779
= 1 7780
= 7780 1
+ 4848 4987
+ 142 7783
* 127 705
+ 860 7785
+ 379 7786
= 7787 1
+ 142 4987
+ 4848 7789
+ 379 7785
+ 860 7791
+ 860 1
= 7792 7793
spec 4978 4987 4979
refl 7790
law 7796
subst 7794 7789 7777 7795 7797
+ 379 7793
+ 860 1936
= 7799 7800
+ 527 8
+ 5 2761
= 7802 7803
all 7804
spec 34 142 2123
spec 7805 4848 7806
spec 7801 4987 7807
subst 7788 7790 7778 7798 7808
= 7780 1936
= 7779 1
* 534 42
* 705 1457
= 7813 1
+ 2030 5016
+ 2052 7071
= 7816 1
+ 4848 5016
+ 860 7071
= 7819 7793
* 1 705
= 2054 7821
spec 66 534 2123
spec 7822 17 7823
refl 7818
law 7825
subst 7820 5016 4987 7824 7826
+ 1 7071
= 7816 7828
spec 7822 1 7823
refl 7815
law 7831
subst 7829 2030 4848 7830 7832
subst 7817 7818 7783 7827 7833
* 705 8
+ 2052 2054
= 7835 7836
* 954 8
+ 7331 7333
= 7838 7839
all 7840
spec 74 534 2123
spec 7841 1 7842
spec 7837 17 7843
subst 7814 7815 7783 7834 7844
= 7779 2054
+ 1 127
= 128 7847
spec 15 17 2123
spec 7848 1 7849
refl 7753
law 7851
subst 7846 25 42 7850 7852
subst 7811 7812 7783 7845 7853
refl 7754
law 7855
subst 7810 7753 7783 7854 7856
subst 7782 7784 7778 7809 7857
subst 7781 7754 7778 7858 7856
+ 4848 142
+ 7860 4987
+ 860 379
+ 7862 7785
= 7863 1
+ 7862 1
= 7865 7800
* 17 954
+ 7867 5
+ 7868 1
+ 7867 8
= 7869 7870
all 7871
spec 23 4848 2123
spec 7872 142 7873
spec 7866 4987 7874
subst 7864 7790 7778 7798 7875
+ 7860 5016
+ 7862 7071
= 7878 7865
refl 7877
law 7880
subst 7879 5016 4987 7824 7881
= 7775 7828
= 6829 1
+ 142 4848
spec 4978 4848 4979
= 6829 1936
refl 4780
law 7888
subst 7887 2030 4848 7830 7889
subst 7884 7885 7860 7886 7890
refl 7774
law 7892
subst 7883 4780 7860 7891 7893
subst 7776 7877 7861 7882 7894
subst 7776 7861 7778 7876 7895
subst 7776 7778 7754 7859 7896
= 7772 7828
refl 7770
law 7899
subst 7898 4779 4780 2123 7900
subst 7773 7774 7754 7897 7901
+ 4987 379
+ 809 7903
= 1 7772
+ 809 379
+ 7906 4987
* 17 705
+ 7908 527
+ 7909 7785
= 7910 1
+ 379 4987
+ 809 7912
+ 527 7785
+ 7908 7914
+ 7908 1
= 7915 7916
+ 1 527
= 2761 7918
spec 15 379 2123
spec 7919 4987 7920
refl 7913
law 7922
subst 7917 7912 7903 7921 7923
+ 7909 1
+ 7908 2761
= 7925 7926
* 127 954
+ 7928 5
+ 7929 1
+ 7928 8
= 7930 7931
all 7932
spec 23 809 2123
spec 7933 379 7934
spec 7927 4987 7935
subst 7911 7913 7904 7924 7936
+ 7906 5016
+ 7909 7071
= 7939 7925
refl 7938
law 7941
subst 7940 5016 4987 7824 7942
= 7771 1
+ 379 809
spec 7919 809 7920
= 7771 2761
spec 7822 5 7823
refl 4779
law 7949
subst 7947 2028 809 7948 7950
subst 7944 7945 7906 7946 7951
subst 7898 4779 7906 7952 7900
subst 7773 7938 7907 7943 7953
subst 7773 7907 7904 7937 7954
subst 7905 7770 7904 7955 7900
+ 7903 809
+ 7785 527
+ 7958 7908
= 7959 1
+ 4987 7906
+ 7785 7916
+ 7785 1
+ 7908 7963
= 7962 7964
* 142 954
+ 7966 8
+ 7966 1
+ 5 7968
= 7967 7969
all 7970
spec 34 4987 2123
spec 7971 809 7972
spec 7965 379 7973
+ 4987 7945
+ 527 7908
+ 7785 7976
= 7977 7963
refl 7975
law 7979
subst 7978 7945 7906 7946 7980
+ 7958 1
+ 7785 2761
= 7982 7983
+ 7966 5
+ 7985 1
= 7986 7967
all 7987
spec 23 4987 2123
spec 7988 379 7989
spec 7984 809 7990
subst 7960 7975 7961 7981 7991
subst 7960 7961 7904 7974 7992
+ 7903 2028
+ 7958 7762
= 7995 7982
refl 7994
law 7997
subst 7996 2028 809 7948 7998
+ 1 7762
= 7768 8000
= 7767 1
= 7767 2761
refl 7765
law 8004
subst 8003 5016 4987 7824 8005
subst 8002 7912 7903 7921 8006
refl 7766
law 8008
subst 8001 7765 7903 8007 8009
subst 7769 7994 7957 7999 8010
subst 7769 7957 7904 7993 8011
subst 7769 7904 7770 7956 8012
subst 7769 7770 7754 7902 8013
= 7763 8000
refl 7759
law 8016
subst 8015 7758 7765 2123 8017
subst 7764 7766 7754 8014 8018
+ 4901 527
+ 809 8020
= 1 7763
+ 8020 809
* 142 705
+ 8024 534
+ 8025 7908
= 8026 1
+ 809 527
+ 4901 8028
+ 8024 7916
+ 8024 1
+ 7908 8031
= 8030 8032
* 379 954
+ 8034 8
+ 8034 1
+ 5 8036
= 8035 8037
all 8038
spec 34 4901 2123
spec 8039 809 8040
spec 8033 527 8041
+ 527 809
+ 4901 8043
+ 534 7908
+ 8024 8045
= 8046 8031
+ 1 534
= 2827 8048
spec 15 527 2123
spec 8049 809 8050
refl 8044
law 8052
subst 8047 8043 8028 8051 8053
+ 8025 1
+ 8024 2827
= 8055 8056
+ 8034 5
+ 8058 1
= 8059 8035
all 8060
spec 23 4901 2123
spec 8061 527 8062
spec 8057 809 8063
subst 8027 8044 8029 8054 8064
subst 8027 8029 8021 8042 8065
+ 8020 2028
+ 8025 7762
= 8068 8055
refl 8067
law 8070
subst 8069 2028 809 7948 8071
= 7761 1
+ 527 4901
spec 8049 4901 8050
= 7761 2827
spec 7822 127 7823
refl 7758
law 8078
subst 8076 4814 4901 8077 8079
subst 8073 8074 8020 8075 8080
subst 8015 7758 8020 8081 8017
subst 7764 8067 8023 8072 8082
subst 7764 8023 8021 8066 8083
subst 8022 7759 8021 8084 8017
+ 809 4901
+ 527 8086
+ 7908 8024
+ 534 8088
= 8089 1
+ 809 8074
+ 534 8024
+ 7908 8092
= 8093 7916
refl 8091
law 8095
subst 8094 8074 8020 8075 8096
+ 534 7916
+ 7908 2827
= 8098 8099
+ 705 8
+ 705 1
+ 5 8102
= 8101 8103
all 8104
spec 34 527 2123
spec 8105 809 8106
spec 8100 4901 8107
subst 8090 8091 8021 8097 8108
= 7745 2827
= 7744 1
* 534 1457
* 705 1395
= 8113 1
+ 2028 4814
+ 7762 7760
= 8116 1
+ 809 4814
+ 7908 7760
= 8119 7916
refl 8118
law 8121
subst 8120 4814 4901 8077 8122
+ 1 7760
= 8116 8124
refl 8115
law 8126
subst 8125 2028 809 7948 8127
subst 8117 8118 8086 8123 8128
* 705 25
+ 7762 2054
= 8130 8131
spec 7841 5 7842
spec 8132 127 8133
subst 8114 8115 8086 8129 8134
= 7744 2054
spec 4835 5 4836
refl 7751
law 8138
subst 8136 150 1457 8137 8139
subst 8111 8112 8086 8135 8140
refl 7752
law 8142
subst 8110 7751 8086 8141 8143
subst 7757 8087 8021 8109 8144
subst 7757 8021 7759 8085 8145
subst 7757 7759 7754 8019 8146
mp 7755 7756 8147
intro 8148
mp 7749 7750 8149
intro 8150
mp 7743 2123 8151
intro 8152
gen 8153
mp 4783 2123 8154
intro 8155
dne 8156
mp 7734 2123 8157
intro 8158
gen 8159
mp 4786 2123 8160
intro 8161
dne 8162
mp 7612 2123 8163
intro 8164
gen 8165
mp 1412 2123 8166
intro 8167
dne 8168
mp 7605 2123 8169
intro 8170
gen 8171
mp 1415 2123 8172
intro 8173
dne 8174
intro 8175
intro 8176
gen 8177
gen 8178
gen 8179
gen 8180
mp 1494 7727 8181
intro 8182
+ 5 142
= 680 8184
imp 8185 89
all 8186
imp 8187 89
imp 8188 136
imp 1488 8189
+ 5 379
= 184 8191
imp 8192 89
all 8193
imp 8194 89
imp 8195 123
imp 6427 8196
all 8197
spec 1465 17 2123
spec 8198 5 8199
spec 8190 1 8200
mp 1320 8201 2123
= 128 1457
imp 8203 89
all 8204
imp 8205 89
imp 650 5998
imp 6678 8207
= 577 17
imp 8209 89
all 8210
imp 8211 89
imp 123 6509
imp 8212 8213
all 8214
spec 140 6 2123
spec 8215 17 8216
spec 8208 42 8217
mp 971 8218 2123
spec 8204 1 2123
mp 3122 8220 7850
intro 8221
mp 8206 8219 8222
mp 1461 8202 8223
mp 123 5372 8224
= 7 1398
imp 8226 89
all 8227
imp 8228 89
= 184 8184
imp 8230 89
all 8231
imp 8232 89
imp 8233 123
imp 1481 8234
spec 8198 1 8199
spec 8235 5 8236
+ 142 1399
= 2412 8238
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 1488 8245
= 7429 4771
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
imp 6427 8253
all 8254
spec 1332 17 2123
spec 8255 5 8256
spec 8246 1 8257
mp 1320 8258 2123
mp 1329 8237 8259
= 128 1398
imp 8261 89
all 8262
imp 8263 89
imp 650 201
imp 6385 8265
+ 5 17
imp 123 5998
imp 6381 8268
all 8269
spec 140 208 2123
spec 8270 17 8271
spec 8266 8267 8272
mp 438 8273 2123
= 18 8267
spec 8262 5 2123
spec 7848 5 7849
mp 8275 8276 8277
intro 8278
mp 8264 8274 8279
mp 8229 8260 8280
mp 219 8225 8281
intro 8282
intro 8283
intro 8284
gen 8285
gen 8286
gen 8287
mp 1472 8183 8288
intro 8289
= 184 17
imp 8291 89
all 8292
imp 8293 89
spec 196 5 2123
+ 1457 1
= 8296 17
imp 8297 89
all 8298
imp 8299 89
= 680 1395
imp 8301 89
all 8302
imp 8303 89
+ 1395 1
= 8305 5
imp 8306 89
all 8307
imp 8308 89
imp 8309 5998
imp 8304 8310
spec 8215 42 8216
spec 8311 5 8312
mp 1461 8313 2123
imp 201 8309
imp 1481 8315
+ 17 379
+ 8317 1
= 8318 5
imp 8319 89
all 8320
imp 8321 89
imp 201 8322
imp 6427 8323
all 8324
spec 1455 17 2123
spec 8325 1 8326
spec 8316 5 8327
mp 1329 8328 8259
imp 287 438
spec 574 5 2123
spec 8330 1 8331
mp 215 8332 2123
mp 394 8329 8333
mp 8300 8314 8334
mp 8294 8295 8335
intro 8336
dne 8337
intro 8338
intro 8339
gen 8340
gen 8341
gen 8342
mp 1466 8290 8343
intro 8344
= 25 183
imp 8346 89
all 8347
imp 8348 89
= 128 298
imp 8350 89
all 8351
imp 8352 89
imp 5998 136
imp 8353 8354
= 143 17
imp 8356 89
all 8357
imp 8358 89
imp 123 650
imp 8359 8360
all 8361
spec 140 5 2123
spec 8362 6 8363
spec 8355 1 8364
spec 117 5 2123
mp 8349 8365 8366
mp 201 8367 2123
+ 127 142
+ 8369 1
= 8370 17
imp 8371 89
all 8372
imp 8373 89
= 174 17
imp 8375 89
all 8376
imp 8377 89
= 8370 150
imp 8379 89
all 8380
imp 8381 89
+ 142 379
+ 8383 1
= 8384 148
imp 8385 89
all 8386
imp 8387 89
= 149 5
imp 8389 89
all 8390
imp 8391 89
= 8384 5
imp 8393 89
all 8394
imp 8395 89
imp 8392 8396
imp 8388 8397
+ 379 527
+ 8399 1
= 8400 17
imp 8401 89
all 8402
imp 8403 89
= 8400 5
imp 8405 89
all 8406
imp 8407 89
imp 123 8408
imp 8404 8409
all 8410
spec 140 1398 2123
spec 8411 25 8412
spec 8398 5 8413
= 128 127
imp 8415 89
all 8416
imp 8417 89
= 143 142
imp 8419 89
all 8420
imp 8421 89
+ 142 5
= 8384 8423
imp 8424 89
all 8425
imp 8426 89
imp 2431 8427
imp 8422 8428
= 1936 379
imp 8430 89
all 8431
imp 8432 89
+ 379 17
+ 8434 1
= 8435 490
imp 8436 89
all 8437
imp 8438 89
imp 123 8439
imp 8433 8440
all 8441
= 2761 127
imp 8443 89
all 8444
imp 8445 89
+ 527 17
+ 8447 1
= 8448 150
imp 8449 89
all 8450
imp 8451 89
imp 123 8452
imp 8446 8453
all 8454
all 8455
spec 159 17 2123
spec 8456 17 8457
spec 8442 127 8458
spec 8429 1 8459
spec 107 17 2123
mp 8418 8460 8461
imp 207 2431
imp 5116 8463
spec 1393 127 2123
spec 8464 1 8465
+ 148 1399
= 1408 8467
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 8474 6864
imp 6864 8474
imp 8476 89
imp 8475 8477
+ 8434 1556
= 1555 8479
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
imp 8486 5116
imp 5116 8486
imp 8488 89
imp 8487 8489
imp 8490 89
+ 1430 2030
= 7437 8492
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
all 8497
imp 8498 89
= 1556 5
imp 8500 89
all 8501
imp 8502 89
imp 8499 8503
imp 8503 8499
imp 8505 89
imp 8504 8506
imp 8507 89
all 8508
spec 1445 127 2123
spec 8509 17 8510
spec 8491 1 8511
mp 8475 2123 2123
intro 8513
intro 8514
mp 8478 8512 8515
intro 8516
dne 8517
= 1 150
refl 25
law 8520
subst 8519 25 5 2123 8521
subst 7286 5 25 8522 2123
mp 8474 8518 8523
mp 6864 8466 8524
mp 207 8525 2123
mp 650 8462 8526
mp 8382 8414 8527
= 150 1
imp 8529 8392
spec 125 25 2123
spec 8530 5 8531
mp 120 8532 2123
mp 8378 8528 8533
intro 8534
imp 2128 89
imp 6509 8536
spec 204 17 2123
spec 8537 5 8538
mp 6381 8539 2123
= 7657 1
= 7657 128
refl 5851
law 8543
subst 8542 0 1 5406 8544
subst 8541 25 5 2123 8545
= 1 7657
subst 8547 5851 17 7649 8544
subst 2128 5851 5 8546 8548
mp 37 8540 8549
intro 8550
mp 207 8535 8551
mp 8374 2123 8552
intro 8553
gen 8554
mp 122 8368 8555
intro 8556
dne 8557
intro 8558
intro 8559
gen 8560
gen 8561
gen 8562
mp 1456 8345 8563
intro 8564
imp 6871 6864
spec 1308 17 2123
spec 8566 1 8567
+ 1430 1310
+ 7657 1312
= 8569 8570
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
+ 1398 1396
+ 5851 1399
= 8578 8579
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
all 8584
imp 8585 89
= 1473 6692
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
all 8591
imp 8592 89
imp 8586 8593
+ 1395 1554
+ 1398 1556
= 8595 8596
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
imp 8603 4778
all 8604
+ 1395 2028
+ 1398 2030
= 8606 8607
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
= 7248 7445
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
all 8619
imp 8620 89
imp 8614 8621
all 8622
all 8623
spec 1420 17 2123
spec 8624 1 8625
spec 8605 0 8626
spec 8594 5 8627
+ 142 127
+ 8629 1396
= 8630 1474
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
all 8635
imp 8636 89
= 1 5851
refl 3285
law 8639
subst 8638 3285 5 3287 8640
refl 8
law 8642
spec 8246 8 8257
mp 1438 8644 2123
subst 8245 8 8 8643 8645
subst 8637 5 3285 8641 8646
mp 8577 8628 8647
mp 6562 8568 8648
intro 8649
mp 1439 2123 8650
= 8569 1322
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
+ 8629 1399
= 2412 8659
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
all 8664
imp 8665 89
imp 8637 8666
spec 8255 8 8256
spec 8667 5 8668
+ 142 0
+ 8670 1399
= 2412 8671
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
all 8676
imp 8677 89
imp 8593 8586
imp 4778 8603
all 8680
imp 8621 8614
all 8682
all 8683
spec 1425 17 2123
spec 8684 1 8685
spec 8681 0 8686
spec 8679 5 8687
spec 6872 1 6873
mp 1283 8689 2123
mp 6562 8688 8690
subst 8678 8 8 8643 8691
subst 8637 3285 5 3287 8692
mp 8658 8669 8693
intro 8694
mp 1440 8651 8695
intro 8696
gen 8697
gen 8698
gen 8699
mp 1446 8565 8700
intro 8701
= 1311 6555
imp 8703 89
all 8704
imp 8705 89
imp 8706 89
all 8707
imp 8708 89
* 127 0
+ 17 8710
= 8711 1295
imp 8712 89
all 8713
imp 8714 89
spec 8707 0 2123
= 7708 4609
spec 8713 1 2123
= 8711 1
= 163 1
+ 0 163
= 1 8721
= 8721 1
+ 0 4840
spec 3 4840 2123
= 8721 2
refl 4609
law 8727
subst 8726 70 4840 4888 8728
subst 8723 8724 4840 8725 8729
subst 8722 4609 4840 8730 8728
subst 8720 4840 4609 8731 4888
= 1 163
refl 70
law 8734
subst 8733 70 5 2123 8735
subst 1354 70 4609 8732 8736
= 8711 25
mul0 17
law 8739
refl 7708
law 8741
subst 8738 6950 0 8740 8742
subst 8719 3285 5 3287 8743
subst 8719 5 4609 8737 8744
mp 8717 8718 8745
intro 8746
mp 8715 8716 8747
intro 8748
mp 8709 2123 8749
intro 8750
gen 8751
mp 1305 2123 8752
intro 8753
dne 8754
intro 8755
gen 8756
gen 8757
mp 1429 8702 8758
intro 8759
+ 127 379
+ 8761 1554
+ 8369 1556
= 8762 8763
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
+ 142 527
+ 8771 2028
+ 8383 2030
= 8772 8773
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
+ 8761 4811
= 8781 8763
imp 8782 89
all 8783
imp 8784 89
spec 8778 5 2123
spec 8783 1 2123
= 8781 1
+ 17 1408
+ 127 4818
= 8790 1
+ 17 1409
+ 127 4770
= 8793 1
* 1 379
+ 8795 1398
+ 8369 1554
= 1 8797
= 8797 1
+ 1398 8795
+ 8369 753
= 8801 1
+ 8795 127
+ 17 8803
+ 753 1
+ 127 8805
+ 753 128
= 8806 8807
+ 142 8
+ 5 143
= 8809 8810
all 8811
spec 34 17 2123
spec 8812 8795 8813
spec 8808 127 8814
+ 127 8795
+ 17 8816
+ 142 753
+ 127 8818
= 8819 128
spec 4835 8795 4836
refl 8817
law 8822
subst 8820 8816 8803 8821 8823
+ 127 143
= 8370 8825
+ 8423 1
= 8827 8809
all 8828
spec 23 17 2123
spec 8829 127 8830
spec 8826 8795 8831
subst 8802 8817 8804 8824 8832
subst 8802 8804 8796 8815 8833
= 8797 8370
= 1556 4855
spec 66 379 2123
spec 8836 1 8837
refl 1400
law 8839
subst 8835 1399 8795 8838 8840
subst 8799 8800 8796 8834 8841
subst 8798 1400 8796 8842 8840
= 8793 128
= 4770 143
subst 8845 1399 8795 8838 4963
subst 4820 8816 8803 8821 8846
refl 8792
law 8848
subst 8844 1409 8803 8847 8849
subst 8794 8804 8796 8815 8850
subst 8794 8796 1400 8843 8851
= 8790 128
refl 8789
law 8854
subst 8853 1408 1409 2123 8855
subst 8791 8792 1400 8852 8856
+ 1035 1395
= 1 8790
+ 1035 142
+ 17 8860
+ 4826 1
+ 127 8862
+ 4826 128
= 8863 8864
spec 8812 1035 8813
spec 8865 142 8866
+ 142 1035
spec 4978 1035 4979
= 4818 1936
spec 8836 5 8837
refl 1408
law 8872
subst 8870 1396 1035 8871 8873
subst 4819 8868 8860 8869 8874
subst 8853 1408 8860 8875 8855
subst 8791 8861 8858 8867 8876
subst 8859 8789 8858 8877 8855
+ 1395 1035
+ 8761 4826
= 8880 1
+ 17 8868
+ 379 4826
+ 127 8883
= 8884 128
refl 8882
law 8886
subst 8885 8868 8860 8869 8887
+ 8761 1
+ 127 1936
= 8889 8890
spec 8829 142 8830
spec 8891 1035 8892
subst 8881 8882 8861 8888 8893
subst 8881 8861 8858 8867 8894
= 8781 8889
refl 1397
law 8897
subst 8896 1396 1035 8871 8898
subst 8788 8879 8858 8895 8899
subst 8788 8858 8789 8878 8900
subst 8788 8789 1400 8857 8901
mp 1401 8787 8902
intro 8903
mp 8785 8786 8904
intro 8905
mp 8780 2123 8906
intro 8907
gen 8908
mp 1412 2123 8909
intro 8910
dne 8911
mp 8770 2123 8912
intro 8913
gen 8914
mp 1415 2123 8915
intro 8916
dne 8917
intro 8918
gen 8919
gen 8920
gen 8921
gen 8922
mp 1426 8760 8923
intro 8924
= 4818 1557
imp 8926 89
all 8927
imp 8928 89
spec 7395 5 2123
spec 8927 1 2123
= 8789 8792
+ 1 4818
+ 1 4770
= 8933 8934
= 4818 4770
imp 8935 8936
+ 1 7758
= 8938 13
= 7758 5
imp 8939 8940
all 8941
spec 46 1408 2123
spec 8942 1409 8943
spec 8937 17 8944
= 1 8793
subst 8946 8792 8796 8851 8849
subst 8799 8796 8792 8947 8842
subst 8788 1400 8792 8948 2123
= 1 8781
subst 8950 1397 8858 8900 8898
subst 8791 8858 1397 8951 8877
subst 8791 1397 8792 8949 8952
mp 8932 8945 8953
mp 1410 8931 8954
intro 8955
mp 8929 8930 8956
intro 8957
mp 7397 2123 8958
intro 8959
gen 8960
mp 1403 2123 8961
intro 8962
dne 8963
mp 1564 2123 8964
intro 8965
gen 8966
mp 1406 2123 8967
intro 8968
dne 8969
intro 8970
gen 8971
gen 8972
gen 8973
gen 8974
mp 1421 8925 8975
intro 8976
+ 163 1
= 8978 17
imp 8979 89
all 8980
imp 8981 89
= 128 163
imp 8983 89
all 8984
imp 8985 89
= 143 161
imp 8987 89
all 8988
imp 8989 89
= 162 5
imp 8991 89
all 8992
imp 8993 89
imp 8994 650
imp 8990 8995
= 1936 17
imp 8997 89
all 8998
imp 8999 89
imp 123 2431
imp 9000 9001
all 9002
spec 140 17 2123
spec 9003 70 9004
spec 8996 5 9005
= 143 1310
imp 9007 89
all 9008
imp 9009 89
imp 244 9010
spec 274 17 2123
spec 9011 1 9012
spec 2936 1 2937
spec 112 1 2123
mp 112 9014 9015
subst 206 0 1 2123 2942
mp 206 2123 9017
intro 9018
mp 2934 9016 9019
mp 244 9013 9020
mp 8986 9006 9021
imp 8720 8994
spec 125 70 2123
spec 9023 5 9024
mp 1303 9025 2123
mp 8982 9022 9026
intro 9027
= 163 253
subst 9029 1 0 2123 8735
subst 8720 6950 0 8740 9030
subst 1354 70 0 9031 8736
mp 1156 2123 9032
intro 9033
mp 207 9028 9034
mp 132 2123 9035
intro 9036
gen 9037
mp 1305 2123 9038
intro 9039
dne 9040
intro 9041
intro 9042
gen 9043
gen 9044
mp 1394 8977 9045
intro 9046
= 8978 142
imp 9048 89
imp 1161 9049
imp 9050 89
imp 9051 89
all 9052
imp 9053 89
imp 508 9054
imp 9055 89
imp 6626 9056
imp 9057 89
imp 9058 89
all 9059
imp 5587 89
imp 438 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
imp 240 9066
imp 9067 89
imp 1179 9068
imp 9069 89
imp 9070 89
all 9071
imp 9072 89
spec 1187 17 2123
spec 9073 5 9074
= 1311 6586
imp 9076 89
all 9077
imp 9078 89
imp 9079 89
all 9080
imp 9081 89
spec 9080 1 2123
+ 127 6950
= 7709 9084
spec 1381 0 2123
= 1294 1
+ 163 17
= 9088 1
+ 142 8710
= 1 9090
= 9090 1
= 9090 143
refl 9084
law 9094
subst 9093 6950 0 8740 9095
subst 9092 7657 127 7659 9096
subst 9091 9084 127 9097 9095
= 162 379
imp 9099 89
imp 1347 9100
imp 9101 89
imp 9102 89
all 9103
imp 9104 89
imp 374 9105
imp 9106 89
imp 6920 9107
imp 9108 89
imp 1993 5546
= 6646 379
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
imp 1161 9115
imp 9116 89
imp 374 9117
imp 9118 89
imp 9110 9119
imp 9120 89
imp 9121 9048
imp 9109 9122
imp 1522 1156
+ 5148 1
= 9125 527
imp 9126 89
imp 2779 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
imp 1528 9132
imp 9133 89
imp 9124 9134
imp 9135 89
imp 1522 5574
= 1542 527
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
imp 1347 9142
imp 9143 89
imp 1528 9144
imp 9145 89
imp 9137 9146
imp 9147 89
imp 9148 1349
imp 9136 9149
all 9150
= 1162 534
imp 9152 89
imp 1161 9153
imp 9154 89
imp 9155 89
all 9156
imp 9157 89
imp 508 9158
imp 9159 89
imp 1157 9160
imp 9161 89
= 1 527
imp 1155 9163
= 1191 534
imp 9165 89
all 9166
imp 9167 89
imp 9168 89
imp 438 9169
imp 9170 89
imp 508 9171
imp 9172 89
imp 9164 9173
imp 9174 89
= 1141 527
imp 9175 9176
imp 9162 9177
all 9178
all 9179
spec 1377 127 2123
spec 9180 17 9181
spec 9151 1 9182
spec 9123 5 9183
mp 9058 9184 2123
mp 1589 9185 2123
subst 9089 127 9084 9098 9186
+ 4840 5
= 1 9088
= 9088 42
refl 1210
law 9191
subst 9190 70 4840 4888 9192
subst 9189 1210 9188 9193 9192
+ 5 4840
spec 3122 4840 3123
= 1294 25
refl 7709
law 9198
subst 9197 70 4840 4888 9199
subst 9087 9195 9188 9196 9200
subst 9087 9188 1210 9194 9201
subst 9087 1210 9084 9187 9202
mp 9085 9086 9203
intro 9204
mp 1383 9083 9205
intro 9206
mp 9082 2123 9207
intro 9208
gen 9209
mp 9060 9075 9210
intro 9211
dne 9212
intro 9213
gen 9214
gen 9215
gen 9216
mp 1390 9047 9217
intro 9218
+ 1338 1
= 9220 379
imp 9221 89
imp 1347 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
imp 374 9227
imp 9228 89
imp 1994 9229
imp 9230 89
imp 9121 1166
imp 9231 9232
imp 374 9233
imp 9148 1352
imp 9136 9235
imp 1528 9236
all 9237
imp 9176 89
imp 438 9239
imp 9240 89
imp 9175 9241
imp 9162 9242
imp 508 9243
all 9244
all 9245
spec 1371 127 2123
spec 9246 17 9247
spec 9238 5 9248
spec 9234 1 9249
mp 508 9250 7214
mp 1173 9251 2123
mp 1202 9252 2123
mp 1142 2123 2123
intro 9254
intro 9255
mp 1144 9253 9256
intro 9257
dne 9258
mp 1142 2123 9259
intro 9260
= 460 1
spec 3 1 2123
= 460 13
= 363 1
= 363 4840
subst 9266 17 0 2123 5338
subst 9265 1505 0 7661 9267
refl 1141
law 9269
subst 9264 69 0 9268 9270
subst 9262 2 1 9263 9271
subst 9262 1 127 7225 9272
mp 1142 2123 9273
intro 9274
mp 6976 9261 9275
intro 9276
dne 9277
intro 9278
intro 9279
gen 9280
gen 9281
gen 9282
gen 9283
mp 1378 9219 9284
intro 9285
mp 1170 2123 2123
intro 9287
intro 9288
mp 1172 2123 9289
intro 9290
dne 9291
mp 508 9292 2123
= 460 142
imp 9294 89
imp 6385 9295
imp 9296 89
* 379 142
+ 9298 1
= 9299 527
imp 9300 89
imp 2779 9301
imp 9302 89
imp 3457 89
imp 2128 9304
= 5326 379
imp 9306 89
imp 526 9307
imp 9308 89
+ 9298 17
= 9310 527
imp 9311 89
imp 7260 9312
imp 9313 89
imp 7014 7062
imp 9314 9315
= 577 534
imp 9317 89
all 9318
imp 9319 89
* 527 379
+ 9321 127
= 9322 534
imp 9323 89
imp 9320 9324
imp 9325 89
= 379 5
imp 9327 8536
imp 9328 89
imp 7034 9329
imp 9326 9330
all 9331
* 534 527
+ 9333 17
= 9334 705
imp 9335 89
imp 7044 9336
imp 9337 89
= 527 5
imp 9339 1355
imp 9340 89
imp 7059 9341
imp 9338 9342
all 9343
all 9344
spec 7090 127 7106
spec 9345 5 9346
spec 9332 1 9347
spec 9316 17 9348
mp 9309 9349 2123
mp 6988 9350 2123
mp 3457 2123 2123
intro 9352
intro 9353
mp 9305 9351 9354
intro 9355
dne 9356
subst 9303 5 17 9357 2123
intro 9358
mp 6988 9359 7122
mp 1343 2123 9360
intro 9361
gen 9362
mp 6981 2123 9363
intro 9364
dne 9365
intro 9366
mp 6982 9367 7136
intro 9368
mp 6385 9369 7144
intro 9370
mp 374 7157 2123
mp 6985 9371 9372
intro 9373
mp 1163 2123 2123
intro 9375
intro 9376
mp 1165 2123 9377
intro 9378
dne 9379
mp 1163 9374 9380
intro 9381
mp 1161 2123 2123
intro 9383
intro 9384
mp 1165 2123 9385
intro 9386
dne 9387
mp 1161 9382 9388
intro 9389
mp 1166 9390 2123
mp 9297 2123 9391
intro 9392
gen 9393
mp 1168 9293 9394
intro 9395
dne 9396
intro 9397
intro 9398
intro 9399
gen 9400
gen 9401
gen 9402
gen 9403
mp 1372 9286 9404
intro 9405
= 379 208
imp 9407 89
all 9408
spec 352 142 2123
spec 6511 142 6516
mp 6501 9411 6526
intro 7120
intro 9413
mp 1342 2123 9414
intro 9415
dne 9416
mp 1337 9412 9417
mp 1528 9410 9418
= 142 17
imp 1353 89
imp 9420 9421
imp 9422 89
= 577 6
imp 9424 89
all 9425
imp 9426 89
* 208 142
+ 9428 127
= 9429 527
imp 9430 89
imp 9427 9431
imp 9432 89
* 208 17
+ 9434 5
= 9435 527
imp 9436 89
imp 188 9437
imp 9438 89
= 128 379
imp 9440 89
all 9441
imp 9442 89
= 1936 127
imp 9444 89
all 9445
imp 9446 89
spec 2771 17 2772
= 680 183
imp 9449 89
all 9450
imp 9451 89
* 6 127
+ 9453 17
= 9454 534
+ 58 142
= 9456 534
imp 9457 378
imp 9455 9458
imp 9452 9459
= 577 298
imp 9461 89
all 9462
imp 9463 89
* 183 5
+ 9465 127
= 9466 705
* 183 1
+ 9468 379
= 9469 705
imp 9470 219
imp 9467 9471
imp 9464 9472
all 9473
= 7000 576
imp 9475 89
all 9476
imp 9477 89
+ 2231 142
= 9479 954
= 602 954
imp 9481 219
imp 9480 9482
imp 9478 9483
all 9484
all 9485
= 584 2359
= 587 2359
imp 9488 219
imp 9487 9489
imp 582 9490
all 9491
all 9492
all 9493
v n11
= 584 9495
= 587 9495
imp 9497 219
imp 9496 9498
imp 582 9499
all 9500
all 9501
all 9502
all 9503
spec 596 527 2123
spec 9504 1 9505
spec 9494 5 9506
spec 9486 127 9507
spec 9474 17 9508
spec 9460 142 9509
mp 188 9510 2123
mp 9436 9511 2123
mp 9430 9512 2123
mp 9447 9448 9513
= 7000 183
imp 9515 89
all 9516
imp 9517 89
* 6 379
+ 9519 142
= 9520 534
+ 58 17
= 9522 534
imp 9523 2769
imp 9521 9524
imp 9518 9525
= 1964 298
imp 9527 89
all 9528
imp 9529 89
+ 9465 379
= 9531 705
+ 9468 127
= 9533 705
imp 9534 219
imp 9532 9535
imp 9530 9536
all 9537
= 2498 576
imp 9539 89
all 9540
imp 9541 89
+ 2231 527
= 9543 954
imp 9544 9482
imp 9542 9545
all 9546
all 9547
spec 9494 127 9506
spec 9548 5 9549
spec 9538 142 9550
spec 9526 17 9551
mp 9427 9552 2123
mp 9430 9553 2123
mp 9436 9554 2123
mp 9443 9514 9555
mp 9420 2123 9556
+ 9428 5
= 9429 9558
= 4834 42
imp 9560 9420
= 4977 13
imp 9562 9327
all 9563
spec 46 127 2123
spec 9564 5 9565
spec 9561 9428 9566
= 9520 1
= 534 1
= 9454 9522
refl 142
law 9571
subst 5574 142 17 9556 9572
refl 9435
law 9574
subst 9570 17 142 9573 9575
= 1 9454
subst 9577 9435 527 2123 9575
subst 9569 9435 9558 9576 9578
subst 9568 527 9558 9579 2123
mp 9559 9567 9580
mp 1353 9557 9581
intro 9582
intro 9583
mp 9436 2123 2123
intro 9585
intro 9586
mp 9438 2123 9587
intro 9588
dne 9589
mp 9436 9584 9590
intro 9591
mp 188 2123 2123
intro 9593
intro 9594
mp 9438 2123 9595
intro 9596
dne 9597
mp 188 9592 9598
intro 9599
+ 906 17
= 9601 534
imp 9602 89
imp 5998 9603
imp 9604 89
subst 9605 379 208 2123 2123
mp 9439 9600 9606
intro 9607
mp 9430 2123 2123
intro 9609
intro 9610
mp 9432 2123 9611
intro 9612
dne 9613
mp 9430 9608 9614
intro 9615
mp 9427 2123 2123
intro 9617
intro 9618
mp 9432 2123 9619
intro 9620
dne 9621
mp 9427 9616 9622
intro 9623
= 7000 5
imp 9625 89
all 9626
imp 9627 89
+ 8795 142
= 9629 534
imp 9630 89
imp 9628 9631
imp 9632 89
subst 9633 379 208 2123 2123
mp 9433 9624 9634
mp 9423 2123 9635
intro 9636
gen 9637
mp 9409 9419 9638
intro 9639
dne 9640
intro 9641
intro 9642
gen 9643
gen 9644
gen 9645
gen 9646
gen 9647
gen 9648
mp 1365 9406 9649
intro 9650
= 1473 8238
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
= 4770 7287
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
all 9663
imp 9664 89
spec 9663 1 2123
= 1313 1311
spec 9653 5 2123
+ 142 5148
= 1 9669
refl 1311
law 9671
subst 9670 1311 1313 2123 9672
mp 9667 9668 9673
intro 9674
mp 9655 9666 9675
intro 9676
mp 9665 2123 9677
intro 9678
gen 9679
mp 1316 2123 9680
intro 9681
dne 9682
mp 9658 2123 9683
intro 9684
gen 9685
mp 1319 2123 9686
intro 9687
dne 9688
intro 9689
gen 9690
gen 9691
gen 9692
mp 1333 9651 9693
intro 9694
+ 127 161
= 1312 9696
imp 9697 89
all 9698
imp 9699 89
= 1312 161
imp 9701 89
all 9702
imp 9703 89
= 1399 8423
imp 9705 89
all 9706
imp 9707 89
= 1399 142
imp 9709 89
all 9710
imp 9711 89
imp 9708 9712
imp 5116 9713
= 1556 18
imp 9715 89
all 9716
imp 9717 89
= 1556 17
imp 9719 89
all 9720
imp 9721 89
imp 9718 9722
imp 8503 9723
all 9724
spec 1292 127 2123
spec 9725 17 9726
spec 9714 163 9727
= 163 163
spec 9702 5 2123
refl 163
law 9731
mp 9729 9730 9732
intro 9733
mp 9704 9728 9734
= 253 1294
spec 9698 1 2123
= 1310 1
= 1 9696
refl 1294
law 9740
subst 9739 1294 1295 2123 9741
+ 0 1310
= 1 9743
= 9743 1
+ 0 906
spec 3 906 2123
= 9743 2
* 1 142
= 1312 9749
spec 66 127 2123
spec 9750 1 9751
refl 1295
law 9753
subst 9748 253 906 9752 9754
subst 9745 9746 906 9747 9755
subst 9744 1295 906 9756 9754
subst 9738 906 1295 9757 9752
subst 9738 1295 1294 9742 9758
mp 9736 9737 9759
intro 9760
mp 9700 9735 9761
mp 1754 2123 9762
intro 9763
gen 9764
mp 1298 2123 9765
intro 9766
dne 9767
mp 257 2123 9768
intro 9769
gen 9770
mp 1301 2123 9771
intro 9772
dne 9773
intro 9774
gen 9775
gen 9776
mp 1309 9695 9777
intro 9778
= 253 8267
imp 9780 89
all 9781
imp 9782 89
= 1312 18
imp 9784 89
all 9785
imp 9786 89
imp 9787 6864
imp 5139 9788
= 1399 17
imp 9790 89
all 9791
imp 9792 89
= 1399 18
imp 9794 89
all 9795
imp 9796 89
imp 9797 5116
imp 9793 9798
all 9799
spec 1287 17 2123
spec 9800 1 9801
spec 9789 5 9802
mp 1283 9803 2123
subst 6864 8 13 3124 2123
mp 9783 9804 9805
intro 9806
intro 9807
gen 9808
gen 9809
gen 9810
mp 1293 9779 9811
intro 9812
= 1312 1430
imp 9814 89
all 9815
+ 8629 1
= 9817 142
imp 9818 89
all 9819
imp 9820 89
subst 1189 17 0 2123 4042
spec 102 142 2123
subst 8503 0 17 9822 9823
intro 9824
= 128 0
imp 9826 89
all 9827
imp 9828 89
spec 1274 17 2123
+ 0 142
= 8370 9831
imp 9832 89
all 9833
imp 9834 89
+ 0 5
= 8827 9836
imp 9837 89
all 9838
imp 9839 89
= 143 0
imp 9841 89
all 9842
imp 9843 89
imp 9840 9844
+ 490 1
= 9846 18
imp 9847 89
all 9848
imp 9849 89
imp 9850 9000
all 9851
spec 181 17 2123
spec 9852 0 9853
spec 9845 127 9854
= 9817 9831
imp 9856 89
all 9857
imp 9858 89
= 8370 8629
imp 9860 89
all 9861
imp 9862 89
+ 379 142
= 8384 9864
imp 9865 89
all 9866
imp 9867 89
+ 9864 1
= 9869 5
imp 9870 89
all 9871
imp 9872 89
imp 9873 8396
imp 9868 9874
+ 0 127
spec 8411 1430 8412
spec 9875 9876 9877
= 1398 1430
= 8369 1
imp 9880 8396
spec 125 1398 2123
spec 9881 1430 9882
= 1 8629
spec 4835 17 4836
refl 1430
law 9886
subst 9884 1430 1398 9885 9887
mp 9879 9883 9888
mp 9863 9878 9889
= 143 9831
imp 9891 89
all 9892
imp 9893 89
= 9869 379
imp 9895 89
all 9896
imp 9897 89
imp 2431 9873
imp 9898 9899
+ 527 379
+ 9901 1
= 9902 17
imp 9903 89
all 9904
imp 9905 89
= 9902 5
imp 9907 89
all 9908
imp 9909 89
imp 123 9910
imp 9906 9911
all 9912
spec 140 1430 2123
spec 9913 127 9914
spec 9900 9876 9915
mp 9821 9916 2123
= 127 9876
imp 2547 2431
spec 125 127 2123
spec 9919 9876 9920
= 1 9831
spec 3 127 2123
refl 9876
law 9924
subst 9922 9876 127 9923 9925
mp 9918 9921 9926
mp 9894 9917 9927
mp 9859 9890 9928
mp 9835 9855 9929
mp 9829 9830 9930
mp 1155 9825 9931
intro 9932
= 7010 142
imp 9934 89
all 9935
imp 9936 89
= 9817 1396
imp 9938 89
all 9939
imp 9940 89
= 9869 4811
imp 9942 89
all 9943
imp 9944 89
+ 4811 1
= 9946 5
imp 9947 89
all 9948
imp 9949 89
imp 9950 9873
imp 9945 9951
spec 9913 1312 9914
spec 9952 127 9953
= 1430 1312
= 8629 1
imp 9956 9873
spec 125 1430 2123
spec 9957 1312 9958
= 1 1396
refl 1312
law 9961
subst 9960 1312 1430 2123 9962
mp 9955 9959 9963
mp 9941 9954 9964
= 9125 142
imp 9966 89
all 9967
imp 9968 89
= 7010 5148
imp 9970 89
all 9971
imp 9972 89
= 9946 7024
imp 9974 89
all 9975
imp 9976 89
+ 7024 1
= 9978 5
imp 9979 89
all 9980
imp 9981 89
imp 9982 9950
imp 9977 9983
+ 4814 1
= 9985 17
imp 9986 89
all 9987
imp 9988 89
= 9985 5
imp 9990 89
all 9991
imp 9992 89
imp 123 9993
imp 9989 9994
all 9995
spec 140 1312 2123
spec 9996 1310 9997
spec 9984 127 9998
= 2761 527
imp 10000 89
all 10001
imp 10002 89
= 9946 1554
imp 10004 89
all 10005
imp 10006 89
imp 123 10007
imp 10003 10008
= 2827 534
imp 10010 89
all 10011
imp 10012 89
+ 5016 1
= 10014 2028
imp 10015 89
all 10016
imp 10017 89
imp 123 10018
imp 10013 10019
all 10020
= 8102 127
imp 10022 89
all 10023
imp 10024 89
+ 7762 1
= 10026 163
imp 10027 89
all 10028
imp 10029 89
imp 123 10030
imp 10025 10031
all 10032
all 10033
spec 172 142 2123
spec 10034 142 10035
spec 10021 1 10036
spec 10009 5 10037
spec 107 142 2123
mp 8433 10038 10039
imp 287 279
spec 221 5 2123
spec 10041 1 10042
mp 215 10043 2123
mp 219 10040 10044
mp 9973 9999 10045
= 1310 127
= 5148 1
imp 10048 9982
spec 125 1310 2123
spec 10049 127 10050
mp 10047 10051 2123
mp 9969 10046 10052
mp 9937 9965 10053
mp 9821 9933 10054
mp 5143 2123 10055
intro 10056
= 1556 142
imp 10058 89
all 10059
imp 10060 89
spec 10059 1 2123
= 8238 8629
+ 1 1554
= 10064 4834
= 1554 142
imp 10065 10066
+ 1 5016
= 10068 13
= 5016 5
imp 10069 10070
all 10071
spec 46 1399 2123
spec 10072 127 10073
spec 10067 142 10074
= 1555 1
+ 5148 1399
+ 7024 1554
= 10078 1
* 379 25
* 527 150
= 10081 1
= 10081 1556
refl 10080
law 10084
subst 10083 25 5 2123 10085
subst 10082 1396 8629 2123 10086
= 1 10081
* 527 128
+ 7024 1556
= 10089 10090
* 534 8
+ 2028 2030
= 10092 10093
all 10094
spec 74 379 2123
spec 10095 17 10096
spec 10091 1 10097
subst 10088 10080 10077 10098 10085
subst 10079 10080 8629 10087 10099
= 1555 10064
= 1 7024
refl 5148
law 10103
subst 10102 5148 142 2123 10104
refl 8238
law 10106
subst 10101 142 5148 10105 10107
subst 10076 10077 8629 10100 10108
mp 10063 10075 10109
mp 5140 10062 10110
intro 10111
mp 10061 2123 10112
intro 10113
gen 10114
mp 122 2123 10115
intro 10116
dne 10117
mp 5143 2123 10118
intro 10119
mp 215 10057 10120
intro 10121
dne 10122
mp 5143 2123 10123
intro 10124
gen 10125
mp 9816 2123 10126
intro 10127
dne 10128
mp 5139 2123 10129
intro 10130
gen 10131
mp 256 2123 10132
intro 10133
dne 10134
intro 10135
intro 10136
gen 10137
gen 10138
gen 10139
mp 1288 9813 10140
intro 10141
spec 228 0 3034
mp 1273 10143 2123
mp 112 10144 9015
intro 10145
gen 10146
mp 1275 10142 10147
intro 10148
spec 3548 1 2123
subst 1208 5 1255 2123 5242
subst 3222 1255 5 10151 3244
mp 1260 10150 10152
intro 10153
mp 3550 2123 10154
intro 10155
gen 10156
mp 1258 2123 10157
intro 10158
dne 10159
intro 10160
mp 1264 2123 10161
spec 5643 1 2123
subst 6111 1238 5 2123 3242
subst 1354 1238 1255 3244 10164
mp 1256 10163 10165
intro 10166
mp 5645 2123 10167
intro 10168
gen 10169
mp 1262 2123 10170
intro 10171
dne 10172
intro 10173
mp 1265 10162 10174
intro 10175
gen 10176
mp 1269 10149 10177
intro 10178
spec 267 1 2123
spec 266 51 10180
mp 1247 2123 2123
intro 10182
intro 10183
mp 1249 2123 10184
intro 10185
dne 10186
spec 235 51 2123
mp 1233 10187 10188
mp 1237 2123 2123
intro 10190
intro 10191
mp 1245 10189 10192
intro 10193
dne 10194
mp 1237 10181 10195
mp 2306 3035 10196
mp 244 10197 9020
intro 10198
intro 10199
gen 10200
gen 10201
mp 1254 10179 10202
intro 10203
= 1141 142
imp 10205 89
imp 438 10206
imp 10207 89
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
all 10212
imp 10213 89
imp 244 10214
spec 1153 5 2123
spec 10215 1 10216
mp 244 10217 9020
imp 1202 89
all 10219
imp 10220 89
imp 9121 89
all 10222
imp 10223 89
spec 10222 1 2123
imp 1166 9121
imp 1352 9148
all 10227
imp 9241 9175
all 10229
all 10230
spec 1206 127 2123
spec 10231 17 10232
spec 10228 5 10233
spec 10226 1 10234
mp 1145 10235 2123
mp 1202 10225 10236
intro 10237
mp 10224 2123 10238
intro 10239
gen 10240
mp 1147 2123 10241
intro 10242
dne 10243
mp 10221 2123 10244
intro 10245
gen 10246
mp 1150 10218 10247
intro 10248
dne 10249
mp 1224 2123 10250
intro 10251
= 5 5
imp 206 10253
+ 59 17
= 10255 17
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
imp 201 10260
imp 10261 89
imp 244 10262
imp 10263 89
imp 10254 10264
imp 10265 89
spec 1222 5 2123
intro 5242
mp 10254 2123 10268
spec 6221 1 6222
mp 244 10270 2123
mp 2933 10271 5406
intro 10272
dne 10273
intro 10274
mp 10263 10269 10275
intro 10276
mp 10266 10267 10277
intro 10278
mp 1224 2123 10279
intro 10280
mp 207 10252 10281
intro 10282
dne 10283
gen 10284
gen 10285
mp 1226 10204 10286
intro 10287
spec 6221 17 6222
= 231 183
imp 10290 89
all 10291
imp 10292 89
imp 201 244
imp 10293 10294
spec 6514 208 6515
spec 10295 17 10296
spec 6522 1 6523
mp 112 10298 9015
mp 235 10297 10299
mp 438 2123 2123
intro 10301
intro 10302
mp 1144 2123 10303
intro 10304
dne 10305
mp 438 10300 10306
mp 508 10289 10307
mp 7207 10308 9822
intro 10309
dne 10310
intro 10311
mp 1190 2123 10312
mp 438 2123 10306
spec 1193 5 2123
mp 1144 2123 9256
intro 10316
dne 10317
mp 1142 10315 10318
intro 10319
mp 1195 10314 10320
intro 10321
intro 10322
mp 1199 10313 10323
intro 10324
intro 10325
gen 10326
gen 10327
gen 10328
gen 10329
mp 1207 10288 10330
intro 10331
imp 9060 89
imp 1352 89
all 10334
imp 10335 89
imp 374 10336
imp 10337 89
imp 6645 10338
imp 10339 89
imp 10340 89
all 10341
imp 10342 89
spec 10341 5 2123
imp 1166 9231
imp 1352 9136
all 10346
imp 9241 9162
all 10348
all 10349
spec 1177 127 2123
spec 10350 17 10351
spec 10347 5 10352
spec 10345 1 10353
mp 1145 10354 2123
mp 1173 10344 10355
intro 10356
mp 10343 2123 10357
intro 10358
gen 10359
mp 1147 2123 10360
intro 10361
dne 10362
mp 10333 2123 10363
intro 10364
gen 10365
mp 1150 10218 10366
intro 10367
dne 10368
mp 1186 2123 10369
intro 10370
imp 206 6893
+ 6946 1
= 10373 17
imp 10374 89
imp 394 10375
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
imp 244 10380
imp 10381 89
imp 10372 10382
imp 10383 89
spec 1184 0 2123
mp 10372 2123 6943
mp 10381 10386 10275
intro 10387
mp 10384 10385 10388
intro 10389
mp 1186 2123 10390
intro 10391
mp 207 10371 10392
intro 10393
dne 10394
gen 10395
gen 10396
mp 1188 10332 10397
intro 10398
mp 1157 2123 10312
spec 1167 1 2123
mp 1145 10401 2123
intro 10402
intro 10403
mp 1170 10400 10404
intro 10405
intro 10406
gen 10407
gen 10408
gen 10409
gen 10410
mp 1178 10399 10411
intro 10412
spec 352 1 2123
mp 244 10414 2123
imp 9054 89
all 10416
imp 10417 89
imp 9066 89
all 10419
imp 10420 89
subst 1208 5 208 2123 5242
= 7 183
imp 10423 89
all 10424
imp 10425 89
+ 9468 5
= 10427 142
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
imp 10426 10432
imp 10433 89
imp 10434 89
all 10435
spec 315 1 2123
spec 314 17 10437
= 7 576
imp 10439 89
all 10440
imp 10441 89
+ 2231 1
= 10443 379
imp 10444 89
imp 10442 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
= 7 578
imp 10454 89
all 10455
imp 10456 89
+ 583 1
= 10458 527
imp 10459 89
imp 10457 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
spec 10466 1 2123
imp 601 10429
imp 10470 89
spec 10448 5 2123
mp 601 2123 2123
mp 10428 10473 2123
intro 10474
mp 10471 10472 10475
intro 10476
mp 10450 10469 10477
intro 10478
mp 10468 2123 10479
intro 10480
gen 10481
mp 10430 2123 10482
intro 10483
dne 10484
intro 10485
mp 10431 2123 2123
intro 10487
intro 10488
mp 10433 2123 10489
intro 10490
dne 10491
mp 10431 10486 10492
intro 10493
mp 10426 2123 2123
intro 10495
intro 10496
mp 10433 2123 10497
intro 10498
dne 10499
mp 10426 10494 10500
intro 10501
mp 10434 10502 2123
mp 10453 2123 10503
intro 10504
gen 10505
mp 10436 10438 10506
intro 10507
dne 10508
subst 10421 208 5 10422 10509
mp 10418 2123 10510
intro 10511
gen 10512
mp 211 10415 10513
intro 10514
dne 10515
intro 10516
gen 10517
gen 10518
mp 1154 10413 10519
intro 10520
s 1761
+ 10522 1
= 10523 1114
imp 10524 89
all 10525
imp 10526 89
+ 1119 1761
= 17 10528
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
imp 10527 10533
imp 10534 89
imp 10535 89
imp 3493 10536
imp 10537 89
imp 10538 89
imp 748 10539
imp 10540 89
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
all 10545
imp 10546 89
imp 3049 10547
spec 1033 1 2123
spec 1032 51 10549
spec 10548 1 10550
spec 1100 1 2123
mp 1100 10551 10552
gen 10553
mp 1140 10521 10554
intro 10555
= 10523 1075
imp 10557 89
all 10558
imp 10559 89
+ 1080 1761
= 17 10561
imp 10562 89
all 10563
imp 10564 89
imp 10565 89
imp 10560 10566
imp 10567 89
imp 10568 89
imp 3038 10569
imp 10570 89
imp 10571 89
imp 748 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
imp 799 10580
spec 1032 0 10549
spec 10581 51 10582
spec 1065 1 2123
mp 1065 10583 10584
subst 3049 55 1 3126 10585
gen 10586
mp 1101 10556 10587
intro 10588
= 51 741
imp 10590 89
all 10591
imp 10592 89
imp 10593 89
imp 739 10594
imp 10595 89
= 51 333
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
imp 322 10601
imp 10602 89
* 5 142
s 10604
+ 10605 1
= 10606 758
imp 10607 89
all 10608
imp 10609 89
+ 763 10604
= 51 10611
imp 10612 89
all 10613
imp 10614 89
imp 10615 89
imp 10610 10616
imp 10617 89
imp 10603 10618
imp 752 10619
all 10620
all 10621
imp 10596 89
imp 10622 10623
imp 10624 89
imp 10625 89
imp 10596 10626
imp 10627 89
imp 10628 89
all 10629
imp 10630 89
spec 1063 51 2123
s 2692
= 733 10633
imp 10634 89
all 10635
imp 10636 89
* 1 10633
+ 10638 51
= 51 10639
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
imp 10637 10644
imp 10645 89
* 183 51
s 10647
= 7 10648
imp 10649 89
all 10650
imp 10651 89
* 1 10648
+ 10653 5
= 51 10654
imp 10655 89
all 10656
imp 10657 89
imp 10658 89
imp 10652 10659
imp 10660 89
s 4842
+ 10662 1
* 756 51
s 10664
= 10663 10665
imp 10666 89
all 10667
imp 10668 89
* 1 10665
+ 10670 4842
= 51 10671
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
imp 10669 10676
imp 10677 89
imp 10661 10678
imp 752 10679
all 10680
all 10681
imp 10646 89
imp 10682 10683
imp 10684 89
imp 10685 89
imp 10646 10686
imp 10687 89
spec 10629 51 2123
= 5203 10633
spec 10635 0 2123
= 1 10633
= 10633 1
= 10633 208
refl 10633
law 10695
subst 10694 2692 51 2697 10696
subst 10693 732 2258 2327 10697
subst 10692 10633 2258 10698 10696
subst 5206 2258 10633 10699 5211
mp 10690 10691 10700
intro 10701
mp 10637 2123 10702
* 0 10633
+ 10704 51
= 51 10705
spec 10641 0 2123
= 1 10705
= 10705 1
+ 0 51
spec 3 51 2123
= 10705 3259
= 10704 1
* 0 2258
spec 49 2258 2123
= 10704 48
refl 10704
law 10717
subst 10716 10633 2258 10698 10718
subst 10713 10714 0 10715 10719
refl 10705
law 10721
subst 10712 10704 0 10720 10722
subst 10709 10710 51 10711 10723
subst 10708 10705 51 10724 10722
mp 10706 10707 10725
intro 10726
mp 10643 10703 10727
intro 10728
mp 10646 2123 10729
= 2 17
imp 10731 89
all 10732
imp 10733 89
= 680 0
imp 10735 89
all 10736
imp 10737 89
imp 112 5998
imp 10738 10739
spec 8215 0 8216
spec 10740 5 10741
mp 752 10742 2123
spec 112 5 2123
mp 10734 10743 10744
mp 8294 8295 10745
intro 10746
dne 10747
intro 10748
intro 10749
gen 10750
gen 10751
mp 10682 2123 10752
mp 10646 10753 10729
intro 10754
mp 10685 10730 10755
intro 10756
mp 10688 10689 10757
intro 10758
mp 10631 10632 10759
intro 10760
gen 10761
mp 1066 10589 10762
intro 10763
= 184 1965
imp 10765 89
all 10766
imp 10767 89
imp 10768 875
all 10769
all 10770
* 142 527
s 10772
+ 10773 1
s 578
* 10775 5
s 10776
= 10774 10777
imp 10778 89
all 10779
imp 10780 89
* 1 10777
+ 10782 10772
= 17 10783
imp 10784 89
all 10785
imp 10786 89
imp 10787 89
imp 10781 10788
imp 10789 89
imp 10790 89
imp 10771 10791
imp 10792 89
imp 10793 89
imp 748 10794
imp 10795 89
imp 10796 89
all 10797
imp 10798 89
imp 10799 89
all 10800
imp 10801 89
= 184 2367
imp 10803 89
all 10804
imp 10805 89
imp 10806 3396
all 10807
all 10808
* 379 534
s 10810
+ 10811 1
s 804
* 10813 5
s 10814
= 10812 10815
imp 10816 89
all 10817
imp 10818 89
* 1 10815
+ 10820 10810
= 17 10821
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
imp 10819 10826
imp 10827 89
imp 10828 89
imp 10809 10829
imp 10830 89
imp 10831 89
imp 748 10832
imp 10833 89
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
all 10838
imp 10839 89
= 7 396
imp 10841 89
all 10842
imp 10843 89
* 1 396
+ 10845 5
= 527 10846
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
imp 10844 10851
imp 10852 89
imp 10853 340
imp 10806 10854
all 10855
all 10856
imp 10857 89
imp 10828 10858
imp 10859 89
imp 10860 89
all 10861
imp 10862 89
imp 10863 89
all 10864
s 1965
* 10866 5
s 10867
= 680 10868
imp 10869 89
all 10870
imp 10871 89
* 1 10868
+ 10873 127
= 17 10874
imp 10875 89
all 10876
imp 10877 89
imp 10878 89
imp 10872 10879
imp 10880 89
s 954
= 184 10882
imp 10883 89
all 10884
imp 10885 89
imp 543 340
imp 10886 10887
all 10888
all 10889
imp 10890 89
imp 10881 10891
imp 10892 89
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
all 10897
imp 10898 89
* 17 142
= 954 707
imp 10901 89
all 10902
imp 10903 89
imp 10904 89
imp 704 10905
imp 10906 89
imp 10907 340
imp 698 10908
all 10909
all 10910
imp 10911 89
imp 694 10912
imp 10913 89
imp 10914 89
all 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
all 10920
all 10921
spec 730 5 2123
spec 10922 1 10923
spec 728 298 10924
spec 10899 10900 10925
* 5 2359
s 10927
+ 10928 1
= 10929 758
imp 10930 89
all 10931
imp 10932 89
+ 763 10927
= 142 10934
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
imp 10933 10939
imp 10940 89
imp 340 10941
imp 10886 10942
all 10943
all 10944
* 527 705
s 10946
+ 10947 1
= 10948 10868
imp 10949 89
all 10950
imp 10951 89
+ 10873 10946
= 17 10953
imp 10954 89
all 10955
imp 10956 89
imp 10957 89
imp 10952 10958
imp 10959 89
imp 10960 89
imp 10945 10961
imp 10962 89
imp 10963 89
imp 748 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
all 10970
imp 10971 89
s 2359
= 184 10973
imp 10974 89
all 10975
imp 10976 89
* 5 9495
s 10978
+ 10979 1
= 10980 758
imp 10981 89
all 10982
imp 10983 89
+ 763 10978
= 142 10985
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
imp 10984 10990
imp 10991 89
imp 340 10992
imp 10977 10993
all 10994
all 10995
* 534 954
s 10997
+ 10998 1
s 2367
* 11000 5
s 11001
= 10999 11002
imp 11003 89
all 11004
imp 11005 89
* 1 11002
+ 11007 10997
= 17 11008
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
imp 11006 11013
imp 11014 89
imp 11015 89
imp 10996 11016
imp 11017 89
imp 11018 89
imp 748 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
imp 11024 89
all 11025
imp 11026 89
= 127 741
imp 11028 89
all 11029
imp 11030 89
imp 11031 89
imp 739 11032
imp 11033 89
= 379 333
imp 11035 89
all 11036
imp 11037 89
imp 11038 89
imp 322 11039
imp 11040 89
= 379 10934
imp 11042 89
all 11043
imp 11044 89
imp 11045 89
imp 10933 11046
imp 11047 89
imp 11041 11048
imp 10886 11049
all 11050
all 11051
= 127 10953
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
imp 10952 11057
imp 11058 89
imp 11059 89
imp 11052 11060
imp 11061 89
imp 11062 89
imp 11034 11063
imp 11064 89
imp 11065 89
all 11066
imp 11067 89
spec 11025 5 2123
spec 11066 1 2123
* 51 127
s 11071
= 733 11072
imp 11073 89
all 11074
imp 11075 89
* 1 11072
+ 11077 51
= 142 11078
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
imp 11076 11083
imp 11084 89
= 231 804
imp 11086 89
all 11087
imp 11088 89
= 231 1965
imp 11090 89
all 11091
imp 11092 89
* 51 142
s 11094
= 7 11095
imp 11096 89
all 11097
imp 11098 89
* 1 11095
+ 11100 5
= 379 11101
imp 11102 89
all 11103
imp 11104 89
imp 11105 89
imp 11099 11106
imp 11107 89
s 3113
= 7 11109
imp 11110 89
all 11111
imp 11112 89
* 1 11109
+ 11114 5
= 127 11115
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
imp 11113 11120
imp 11121 89
imp 11108 11122
imp 11093 11123
spec 10856 0 2123
spec 11124 51 11125
spec 235 379 2123
mp 11089 11126 11127
mp 11085 11128 2123
mp 748 2123 11129
= 5 534
imp 11131 89
= 184 705
imp 11133 89
all 11134
imp 11135 89
* 756 379
s 11137
= 3383 11138
imp 11139 89
all 11140
imp 11141 89
* 1 11138
+ 11143 3381
= 527 11144
imp 11145 89
all 11146
imp 11147 89
imp 11148 89
imp 11142 11149
imp 11150 89
+ 756 1
= 11152 2367
imp 11153 89
all 11154
imp 11155 89
s 298
+ 11157 1
= 11158 10882
imp 11159 89
all 11160
imp 11161 89
* 11157 527
s 11163
= 7 11164
imp 11165 89
all 11166
imp 11167 89
* 1 11164
+ 11169 5
= 534 11170
imp 11171 89
all 11172
imp 11173 89
imp 11174 89
imp 11168 11175
imp 11176 89
* 11157 142
s 11178
= 7 11179
imp 11180 89
all 11181
imp 11182 89
* 1 11179
+ 11184 5
= 379 11185
imp 11186 89
all 11187
imp 11188 89
imp 11189 89
imp 11183 11190
imp 11191 89
imp 11177 11192
imp 11162 11193
imp 714 10853
imp 10977 11195
all 11196
spec 11197 6 2123
spec 11194 7821 11198
= 11158 6
imp 11200 89
all 11201
imp 11202 89
imp 5998 11203
spec 190 6 2123
spec 11204 534 11205
mp 11136 11206 2123
mp 11156 11199 11207
* 298 527
s 11209
= 7 11210
imp 11211 89
all 11212
imp 11213 89
* 1 11210
+ 11215 5
= 534 11216
imp 11217 89
all 11218
imp 11219 89
imp 11220 89
imp 11214 11221
imp 11222 89
= 10929 11164
imp 11224 89
all 11225
imp 11226 89
+ 11169 10927
= 534 11228
imp 11229 89
all 11230
imp 11231 89
imp 11232 89
imp 11227 11233
imp 11234 89
imp 11223 11235
imp 7070 11236
* 756 534
s 11238
= 10980 11239
imp 11240 89
all 11241
imp 11242 89
* 1 11239
+ 11244 10978
= 705 11245
imp 11246 89
all 11247
imp 11248 89
imp 11249 89
imp 11243 11250
imp 11251 89
imp 714 11252
imp 2363 11253
all 11254
spec 11255 5 2123
spec 11237 1 11256
mp 11136 11257 2123
all 11197
s 9495
= 184 11260
imp 11261 89
all 11262
imp 11263 89
imp 11264 964
all 11265
all 11266
= 680 10882
imp 11268 89
all 11269
imp 11270 89
imp 639 11223
imp 11271 11272
imp 11267 11273
v n12
s 11275
= 184 11276
imp 11277 89
all 11278
imp 11279 89
* 183 954
s 11281
= 7 11282
imp 11283 89
all 11284
imp 11285 89
* 1 11282
+ 11287 5
= 2359 11288
imp 11289 89
all 11290
imp 11291 89
imp 11292 89
imp 11286 11293
imp 11294 89
imp 11295 714
imp 11280 11296
all 11297
all 11298
imp 10853 714
imp 10977 11300
imp 11299 11301
all 11302
* 183 2359
s 11304
= 7 11305
imp 11306 89
all 11307
imp 11308 89
* 1 11305
+ 11310 5
= 9495 11311
imp 11312 89
all 11313
imp 11314 89
imp 11315 89
imp 11309 11316
imp 11317 89
imp 11318 963
imp 526 11319
all 11320
all 11321
imp 543 963
imp 971 11323
imp 11322 11324
all 11325
all 11326
* 183 9495
s 11328
= 7 11329
imp 11330 89
all 11331
imp 11332 89
* 1 11329
+ 11334 5
= 11275 11335
imp 11336 89
all 11337
imp 11338 89
imp 11339 89
imp 11333 11340
imp 11341 89
= 2359 536
imp 11343 89
all 11344
imp 11345 89
imp 11346 89
imp 533 11347
imp 11348 89
imp 11342 11349
imp 526 11350
all 11351
all 11352
= 705 658
imp 11354 89
all 11355
imp 11356 89
imp 11357 89
imp 656 11358
imp 11359 89
imp 11360 11295
imp 971 11361
imp 11353 11362
all 11363
all 11364
all 11365
* 183 11275
s 11367
= 7 11368
imp 11369 89
all 11370
imp 11371 89
v n13
* 1 11368
+ 11374 5
= 11373 11375
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
imp 11372 11380
imp 11381 89
imp 11382 543
imp 526 11383
all 11384
all 11385
imp 978 11318
imp 971 11387
imp 11386 11388
all 11389
all 11390
all 11391
all 11392
v n14
= 11394 956
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
imp 953 11399
imp 11400 89
imp 11401 543
imp 526 11402
all 11403
all 11404
= 11275 536
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
imp 533 11410
imp 11411 89
imp 978 11412
imp 971 11413
imp 11405 11414
all 11415
all 11416
all 11417
all 11418
all 11419
spec 987 379 2123
spec 11420 142 11421
spec 11393 127 11422
spec 11366 17 11423
spec 11327 1965 11424
spec 11303 5 11425
spec 11274 1 11426
mp 11259 11427 2123
mp 10806 11428 2123
mp 340 11429 2123
mp 10853 11258 11430
mp 11151 11208 11431
intro 11432
= 25 705
imp 11434 89
all 11435
imp 11436 89
imp 1355 5998
imp 136 11438
spec 225 5 2123
spec 11439 534 11440
= 680 6
imp 11442 89
all 11443
imp 11444 89
imp 11445 136
spec 267 5 2123
spec 11446 534 11447
mp 10806 11448 2123
mp 11437 11441 11449
mp 11132 11450 2123
mp 11136 11433 11451
mp 3395 2123 11452
intro 11453
* 17 2359
s 11455
+ 11456 1
s 6
* 11458 142
s 11459
= 11457 11460
imp 11461 89
all 11462
imp 11463 89
* 1 11460
+ 11465 11455
= 379 11466
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
imp 11464 11471
imp 11472 89
subst 1208 5 534 2123 5242
s 10882
* 11475 142
s 11476
= 10929 11477
imp 11478 89
all 11479
imp 11480 89
* 1 11477
+ 11482 10927
= 379 11483
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
imp 11481 11488
imp 11489 89
* 2367 127
s 11491
= 7 11492
imp 11493 89
all 11494
imp 11495 89
* 1 11492
+ 11497 5
= 142 11498
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
imp 11496 11503
imp 11504 89
= 2498 11492
imp 11506 89
all 11507
imp 11508 89
+ 11497 534
= 142 11510
imp 11511 89
all 11512
imp 11513 89
imp 11514 89
imp 11509 11515
imp 11516 89
+ 2367 1
* 10882 142
s 11519
= 11518 11520
imp 11521 89
all 11522
imp 11523 89
* 1 11520
+ 11525 705
= 379 11526
imp 11527 89
all 11528
imp 11529 89
imp 11530 89
imp 11524 11531
imp 11532 89
= 7 11520
imp 11534 89
all 11535
imp 11536 89
+ 11525 5
= 379 11538
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
imp 11537 11543
imp 11544 89
imp 11545 9569
imp 11533 11546
* 10973 379
s 11548
= 184 11549
imp 11550 89
all 11551
imp 11552 89
* 1 11549
+ 11554 17
= 527 11555
imp 11556 89
all 11557
imp 11558 89
imp 11559 89
imp 11553 11560
imp 11561 89
= 7 11549
imp 11563 89
all 11564
imp 11565 89
+ 11554 5
= 527 11567
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
imp 11566 11572
imp 11573 89
imp 11574 119
imp 11562 11575
all 11576
= 184 11210
imp 11578 89
all 11579
imp 11580 89
+ 11215 17
= 534 11582
imp 11583 89
all 11584
imp 11585 89
imp 11586 89
imp 11581 11587
imp 11588 89
imp 11223 119
imp 11589 11590
all 11591
all 11592
= 705 477
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
imp 475 11598
imp 11599 89
= 705 632
imp 11601 89
all 11602
imp 11603 89
imp 11604 89
imp 631 11605
imp 11606 89
imp 11607 119
imp 11600 11608
all 11609
all 11610
all 11611
spec 645 127 2123
spec 11612 17 11613
spec 11593 534 11614
spec 11577 527 11615
spec 11547 1 11616
* 2367 379
s 11618
= 2498 11619
imp 11620 89
all 11621
imp 11622 89
* 1 11619
+ 11624 534
= 527 11625
imp 11626 89
all 11627
imp 11628 89
imp 11629 89
imp 11623 11630
imp 11631 89
= 11518 2367
imp 11633 89
all 11634
imp 11635 89
+ 10882 1
= 11637 10882
imp 11638 89
all 11639
imp 11640 89
* 10882 527
s 11642
= 7 11643
imp 11644 89
all 11645
imp 11646 89
* 1 11643
+ 11648 5
= 534 11649
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
imp 11647 11654
imp 11655 89
imp 11656 11545
imp 11641 11657
spec 11197 534 2123
spec 11658 527 11659
spec 107 1965 2123
mp 11636 11660 11661
mp 11632 11662 2123
mp 11517 11617 11663
= 184 440
imp 11665 89
all 11666
imp 11667 89
* 1 440
+ 11669 17
= 379 11670
imp 11671 89
all 11672
imp 11673 89
imp 11674 89
imp 11668 11675
imp 11676 89
subst 11677 5 534 2123 2123
mp 11505 11664 11678
subst 11490 527 1 11679 2123
subst 11473 534 5 11474 11680
mp 3395 2123 11681
intro 11682
mp 11132 11454 11683
intro 11684
dne 11685
intro 11686
intro 11687
gen 11688
gen 11689
mp 10809 2123 11690
mp 10828 11691 2123
intro 11692
mp 10831 11130 11693
intro 11694
mp 10834 11070 11695
intro 11696
mp 11068 11069 11697
intro 11698
intro 11699
mp 10857 2123 2123
intro 11701
intro 11702
mp 10859 2123 11703
intro 11704
dne 11705
mp 10857 11700 11706
intro 11707
mp 10828 2123 2123
intro 11709
intro 11710
mp 10859 2123 11711
intro 11712
dne 11713
mp 10828 11708 11714
intro 11715
mp 10860 11716 2123
mp 11027 2123 11717
intro 11718
gen 11719
mp 10862 2123 11720
intro 11721
dne 11722
mp 10972 2123 11723
intro 11724
gen 11725
mp 10865 10926 11726
intro 11727
dne 11728
intro 11729
mp 694 2123 2123
intro 11731
intro 11732
mp 993 2123 11733
intro 11734
dne 11735
mp 694 11730 11736
intro 11737
mp 991 2123 2123
intro 11739
intro 11740
mp 993 2123 11741
intro 11742
dne 11743
mp 991 11738 11744
intro 11745
mp 994 2123 2123
intro 11747
intro 11748
mp 996 2123 11749
intro 11750
dne 11751
mp 994 11746 11752
intro 11753
mp 748 2123 2123
intro 11755
intro 11756
mp 996 2123 11757
intro 11758
dne 11759
mp 748 11754 11760
intro 11761
mp 997 11762 2123
mp 10840 2123 11763
intro 11764
gen 11765
mp 999 2123 11766
intro 11767
dne 11768
mp 10802 2123 11769
intro 11770
gen 11771
mp 1002 2123 11772
intro 11773
dne 11774
intro 11775
gen 11776
gen 11777
gen 11778
mp 1034 10764 11779
intro 11780
* 298 534
s 11782
= 7 11783
imp 11784 89
all 11785
imp 11786 89
* 1 11783
+ 11788 5
= 705 11789
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
imp 11787 11794
imp 11795 89
imp 11796 89
all 11797
imp 963 89
all 11799
imp 11800 89
= 2359 333
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
imp 322 11806
imp 11807 89
imp 11808 89
all 11809
imp 11810 89
all 11811
spec 350 527 2123
spec 11812 379 11813
spec 11801 5 11814
= 184 11783
imp 11816 89
all 11817
imp 11818 89
+ 11788 17
= 705 11820
imp 11821 89
all 11822
imp 11823 89
imp 11824 89
imp 11819 11825
imp 11826 89
* 576 705
s 11828
= 7 11829
imp 11830 89
all 11831
imp 11832 89
* 1 11829
+ 11834 5
= 954 11835
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
imp 11833 11840
imp 11841 89
= 184 399
imp 11843 89
all 11844
imp 11845 89
* 1 399
+ 11847 17
= 527 11848
imp 11849 89
all 11850
imp 11851 89
imp 11852 89
imp 11846 11853
imp 11854 89
= 7 399
imp 11856 89
all 11857
imp 11858 89
+ 11847 5
= 527 11860
imp 11861 89
all 11862
imp 11863 89
imp 11864 89
imp 11859 11865
imp 11866 89
* 576 527
s 11868
= 184 11869
imp 11870 89
all 11871
imp 11872 89
* 1 11869
+ 11874 17
= 534 11875
imp 11876 89
all 11877
imp 11878 89
imp 11879 89
imp 11873 11880
imp 11881 89
= 7 11869
imp 11883 89
all 11884
imp 11885 89
+ 11874 5
= 534 11887
imp 11888 89
all 11889
imp 11890 89
imp 11891 89
imp 11886 11892
imp 11893 89
imp 11894 119
imp 11882 11895
* 578 534
s 11897
= 184 11898
imp 11899 89
all 11900
imp 11901 89
* 1 11898
+ 11903 17
= 705 11904
imp 11905 89
all 11906
imp 11907 89
imp 11908 89
imp 11902 11909
imp 11910 89
= 7 11898
imp 11912 89
all 11913
imp 11914 89
+ 11903 5
= 705 11916
imp 11917 89
all 11918
imp 11919 89
imp 11920 89
imp 11915 11921
imp 11922 89
imp 11923 119
imp 11911 11924
all 11925
* 298 705
s 11927
= 184 11928
imp 11929 89
all 11930
imp 11931 89
* 1 11928
+ 11933 17
= 954 11934
imp 11935 89
all 11936
imp 11937 89
imp 11938 89
imp 11932 11939
imp 11940 89
= 7 11928
imp 11942 89
all 11943
imp 11944 89
+ 11933 5
= 954 11946
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
imp 11945 11951
imp 11952 89
imp 11953 119
imp 11941 11954
all 11955
all 11956
= 2359 477
imp 11958 89
all 11959
imp 11960 89
imp 11961 89
imp 475 11962
imp 11963 89
= 2359 632
imp 11965 89
all 11966
imp 11967 89
imp 11968 89
imp 631 11969
imp 11970 89
imp 11971 119
imp 11964 11972
all 11973
all 11974
all 11975
spec 645 379 2123
spec 11976 142 11977
spec 11957 17 11978
spec 11926 1 11979
spec 11896 5 11980
imp 11842 11894
imp 6994 11982
imp 698 11296
all 11984
spec 11985 17 2123
spec 11983 1 11986
mp 6678 11987 2123
mp 11796 11988 2123
mp 11867 11981 11989
mp 11855 11990 2123
subst 11842 1 5 11991 2123
mp 11827 2123 11992
intro 11993
gen 11994
mp 11798 11815 11995
intro 11996
dne 11997
intro 11998
intro 11999
intro 12000
gen 12001
gen 12002
gen 12003
gen 12004
gen 12005
gen 12006
gen 12007
mp 988 11781 12008
intro 12009
= 577 10777
imp 12011 89
all 12012
imp 12013 89
+ 10782 142
= 17 12015
imp 12016 89
all 12017
imp 12018 89
imp 12019 89
imp 12014 12020
imp 12021 89
imp 12022 89
imp 10771 12023
imp 12024 89
imp 12025 89
imp 748 12026
imp 12027 89
imp 12028 89
all 12029
imp 12030 89
imp 12031 89
all 12032
imp 12033 89
= 680 10777
imp 12035 89
all 12036
imp 12037 89
+ 10782 127
= 17 12039
imp 12040 89
all 12041
imp 12042 89
imp 12043 89
imp 12038 12044
imp 12045 89
imp 12046 89
imp 10771 12047
imp 12048 89
imp 12049 89
imp 748 12050
imp 12051 89
imp 12052 89
all 12053
imp 12054 89
imp 12055 89
all 12056
imp 12057 89
imp 12058 119
imp 12034 12059
all 12060
all 12061
imp 945 12062
all 12063
imp 752 824
all 12065
all 12066
= 577 735
imp 12068 89
all 12069
imp 12070 89
+ 740 142
= 17 12072
imp 12073 89
all 12074
imp 12075 89
imp 12076 89
imp 12071 12077
imp 12078 89
imp 12079 89
imp 12067 12080
imp 12081 89
imp 12082 89
imp 748 12083
imp 12084 89
imp 12085 89
all 12086
imp 12087 89
imp 12088 89
all 12089
imp 12090 89
imp 12067 788
imp 12092 89
imp 12093 89
imp 748 12094
imp 12095 89
imp 12096 89
all 12097
imp 12098 89
imp 12099 89
all 12100
imp 12101 89
imp 12102 119
imp 12091 12103
all 12104
all 12105
ind 945
imp 752 875
all 12108
all 12109
imp 12110 788
imp 12111 89
imp 12112 89
imp 748 12113
imp 12114 89
imp 12115 89
all 12116
imp 12117 89
imp 12118 89
all 12119
imp 12120 89
imp 12121 800
spec 802 17 2123
spec 12122 1 12123
mp 12102 12124 2123
subst 1228 1 51 12125 2336
spec 12122 5 12123
mp 12091 12127 2123
subst 1354 51 1 12126 12128
intro 12129
intro 12130
gen 12131
gen 12132
mp 12106 12107 12133
imp 11136 3396
all 12135
all 12136
* 804 5
s 12138
= 680 12139
imp 12140 89
all 12141
imp 12142 89
* 1 12139
+ 12144 127
= 17 12145
imp 12146 89
all 12147
imp 12148 89
imp 12149 89
imp 12143 12150
imp 12151 89
imp 12152 89
imp 12137 12153
imp 12154 89
imp 12155 89
imp 748 12156
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
all 12162
imp 12163 89
= 17 9749
imp 12165 89
imp 12164 12166
imp 12167 89
imp 12168 89
all 12169
= 680 10815
imp 12171 89
all 12172
imp 12173 89
+ 10820 127
= 17 12175
imp 12176 89
all 12177
imp 12178 89
imp 12179 89
imp 12174 12180
imp 12181 89
imp 12182 89
imp 10809 12183
imp 12184 89
imp 12185 89
imp 748 12186
imp 12187 89
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
all 12192
imp 12193 89
imp 1944 10942
all 12195
all 12196
imp 12197 2016
imp 12198 89
imp 12199 89
imp 748 12200
imp 12201 89
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
all 12206
imp 12207 89
= 5 8795
imp 12209 89
imp 12208 12210
imp 12211 89
imp 12212 89
all 12213
imp 12214 89
imp 12194 12215
imp 808 10942
all 12217
all 12218
imp 12219 844
imp 12220 89
imp 12221 89
imp 748 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
imp 12227 89
all 12228
imp 12229 89
imp 859 10993
all 12231
all 12232
imp 12233 894
imp 12234 89
imp 12235 89
imp 748 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
all 12242
imp 12243 89
= 5 4855
imp 12245 89
imp 12244 12246
imp 12247 89
imp 12248 89
all 12249
imp 12250 89
imp 12230 12251
all 12252
spec 916 127 2123
spec 12253 17 12254
spec 12216 5 12255
mp 12034 12256 2123
= 17 8795
imp 12258 89
imp 12208 12259
imp 12260 89
imp 12261 89
all 12262
= 577 10815
imp 12264 89
all 12265
imp 12266 89
+ 10820 142
= 17 12268
imp 12269 89
all 12270
imp 12271 89
imp 12272 89
imp 12267 12273
imp 12274 89
imp 12275 89
imp 10809 12276
imp 12277 89
imp 12278 89
imp 748 12279
imp 12280 89
imp 12281 89
all 12282
imp 12283 89
imp 12284 89
all 12285
imp 12286 89
imp 10881 89
imp 10945 12288
imp 12289 89
imp 12290 89
imp 748 12291
imp 12292 89
imp 12293 89
all 12294
imp 12295 89
imp 12296 89
all 12297
imp 12298 89
imp 2363 10993
all 12300
all 12301
imp 12302 2383
imp 12303 89
imp 12304 89
imp 748 12305
imp 12306 89
imp 12307 89
all 12308
imp 12309 89
imp 12310 89
all 12311
imp 12312 89
imp 12313 12246
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
imp 12299 12318
imp 808 10993
all 12320
all 12321
imp 12322 844
imp 12323 89
imp 12324 89
imp 748 12325
imp 12326 89
imp 12327 89
all 12328
imp 12329 89
imp 12330 89
all 12331
imp 12332 89
* 5 11275
s 12334
+ 12335 1
= 12336 758
imp 12337 89
all 12338
imp 12339 89
+ 763 12334
= 142 12341
imp 12342 89
all 12343
imp 12344 89
imp 12345 89
imp 12340 12346
imp 12347 89
imp 340 12348
imp 859 12349
all 12350
all 12351
imp 12352 894
imp 12353 89
imp 12354 89
imp 748 12355
imp 12356 89
imp 12357 89
all 12358
imp 12359 89
imp 12360 89
all 12361
imp 12362 89
= 5 4848
imp 12364 89
imp 12363 12365
imp 12366 89
imp 12367 89
all 12368
imp 12369 89
imp 12333 12370
all 12371
spec 916 142 2123
spec 12372 127 12373
spec 12319 5 12374
mp 12287 12375 2123
= 4826 1
mp 12258 2123 2123
intro 12378
intro 12379
mp 12260 2123 12380
intro 12381
dne 12382
subst 1189 17 8795 12383 4042
= 4826 4855
= 577 1967
imp 12386 89
all 12387
imp 12388 89
+ 1972 142
= 17 12390
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
imp 12389 12395
imp 12396 89
imp 12397 89
imp 12197 12398
imp 12399 89
imp 12400 89
imp 748 12401
imp 12402 89
imp 12403 89
all 12404
imp 12405 89
imp 12406 89
all 12407
imp 12408 89
= 7000 2369
imp 12410 89
all 12411
imp 12412 89
+ 2374 379
= 17 12414
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
imp 12413 12419
imp 12420 89
imp 12421 89
imp 12302 12422
imp 12423 89
imp 12424 89
imp 748 12425
imp 12426 89
imp 12427 89
all 12428
imp 12429 89
imp 12430 89
all 12431
imp 12432 89
imp 12313 1354
imp 12433 12434
= 184 9495
imp 12436 89
all 12437
imp 12438 89
imp 12439 12349
all 12440
all 12441
* 10882 5
s 12443
= 577 12444
imp 12445 89
all 12446
imp 12447 89
* 1 12444
+ 12449 142
= 17 12450
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
imp 12448 12455
imp 12456 89
imp 12457 89
imp 12442 12458
imp 12459 89
imp 12460 89
imp 748 12461
imp 12462 89
imp 12463 89
all 12464
imp 12465 89
imp 12466 89
all 12467
imp 12468 89
= 680 12444
imp 12470 89
all 12471
imp 12472 89
+ 12449 127
= 17 12474
imp 12475 89
all 12476
imp 12477 89
imp 12478 89
imp 12473 12479
imp 12480 89
imp 12481 89
imp 12442 12482
imp 12483 89
imp 12484 89
imp 748 12485
imp 12486 89
imp 12487 89
all 12488
imp 12489 89
imp 12490 89
all 12491
imp 12492 89
imp 12493 119
imp 12469 12494
all 12495
spec 12496 5 2123
spec 12435 1 12497
= 127 1035
imp 12499 89
imp 12409 12500
mp 12409 2123 2123
intro 12502
intro 12503
mp 12501 2123 12504
intro 12505
dne 12506
mp 12409 12498 12507
mp 12208 2123 2123
intro 12509
intro 12510
mp 12260 2123 12511
intro 12512
dne 12513
mp 12208 12508 12514
refl 1035
law 12516
subst 12385 5 1 12515 12517
subst 12377 8795 17 12384 12518
mp 12499 2123 2123
intro 12520
intro 12521
mp 12501 2123 12522
intro 12523
dne 12524
subst 2547 1035 17 12519 12525
mp 6986 2123 12526
intro 12527
gen 12528
mp 12263 12376 12529
intro 12530
dne 12531
mp 37 2123 12532
intro 12533
gen 12534
mp 12170 12257 12535
intro 12536
dne 12537
intro 12538
intro 12539
gen 12540
gen 12541
intro 12542
gen 12543
mp 12064 12134 12544
gen 12545
mp 947 12010 12546
intro 12547
imp 12170 89
= 127 8795
imp 12550 89
imp 12208 12551
imp 12552 89
imp 12553 89
all 12554
imp 12555 89
* 578 17
s 12557
= 7 12558
imp 12559 89
all 12560
imp 12561 89
* 1 12558
+ 12563 5
= 127 12564
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
imp 12562 12569
imp 12570 89
imp 12571 89
all 12572
imp 11041 89
all 12574
imp 12575 89
all 12576
spec 350 5 2123
spec 12577 1 12578
spec 348 127 12579
= 142 4855
imp 12581 89
imp 12313 12582
imp 12583 89
imp 12584 89
all 12585
imp 12586 89
spec 12585 1 2123
= 142 741
imp 12589 89
all 12590
imp 12591 89
imp 12592 89
imp 739 12593
imp 12594 89
= 527 333
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
imp 322 12600
imp 12601 89
= 527 3388
imp 12603 89
all 12604
imp 12605 89
imp 12606 89
imp 3387 12607
imp 12608 89
imp 12602 12609
imp 11136 12610
all 12611
all 12612
= 184 12139
imp 12614 89
all 12615
imp 12616 89
+ 12144 17
= 142 12618
imp 12619 89
all 12620
imp 12621 89
imp 12622 89
imp 12617 12623
imp 12624 89
imp 12625 89
imp 12613 12626
imp 12627 89
imp 12628 89
imp 12595 12629
imp 12630 89
imp 12631 89
all 12632
imp 12633 89
spec 12206 17 2123
= 733 11109
imp 12636 89
all 12637
imp 12638 89
+ 11114 51
= 127 12640
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
imp 12639 12645
imp 12646 89
* 756 142
s 12648
= 862 12649
imp 12650 89
all 12651
imp 12652 89
* 1 12649
+ 12654 860
= 379 12655
imp 12656 89
all 12657
imp 12658 89
imp 12659 89
imp 12653 12660
imp 12661 89
imp 978 12662
imp 859 12663
all 12664
all 12665
imp 12666 12572
imp 12667 89
imp 12668 89
imp 12647 12669
imp 12670 89
spec 12632 5 2123
mp 12647 2123 2123
= 680 2367
imp 12674 89
all 12675
imp 12676 89
* 11157 379
s 12678
= 3383 12679
imp 12680 89
all 12681
imp 12682 89
* 1 12679
+ 12684 3381
= 527 12685
imp 12686 89
all 12687
imp 12688 89
imp 12689 89
imp 12683 12690
imp 12691 89
imp 11867 12692
imp 12677 12693
* 756 527
s 12695
= 10929 12696
imp 12697 89
all 12698
imp 12699 89
* 1 12696
+ 12701 10927
= 534 12702
imp 12703 89
all 12704
imp 12705 89
imp 12706 89
imp 12700 12707
imp 12708 89
imp 543 12709
imp 10886 12710
all 12711
spec 12712 5 2123
spec 12694 1 12713
= 2827 1965
imp 12715 89
all 12716
imp 12717 89
= 8102 5
imp 12719 89
all 12720
imp 12721 89
imp 12722 5998
imp 7044 12723
spec 8215 527 8216
spec 12724 804 12725
mp 859 12726 2123
spec 117 527 2123
mp 12718 12727 12728
mp 10768 12714 12729
mp 978 12730 2123
intro 12731
intro 12732
gen 12733
gen 12734
mp 12666 2123 12735
mp 12571 12736 2123
intro 12737
mp 12668 12673 12738
intro 12739
mp 12671 12672 12740
intro 12741
mp 12634 12635 12742
intro 12743
mp 12208 2123 12744
* 10775 17
s 12746
= 755 12747
imp 12748 89
all 12749
imp 12750 89
* 1 12747
+ 12752 753
= 127 12753
imp 12754 89
all 12755
imp 12756 89
imp 12757 89
imp 12751 12758
imp 12759 89
= 577 12747
imp 12761 89
all 12762
imp 12763 89
+ 12752 142
= 127 12765
imp 12766 89
all 12767
imp 12768 89
imp 12769 89
imp 12764 12770
imp 12771 89
* 10813 127
s 12773
= 7000 12774
imp 12775 89
all 12776
imp 12777 89
* 1 12774
+ 12779 379
= 142 12780
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
imp 12778 12785
imp 12786 89
= 7 12774
imp 12788 89
all 12789
imp 12790 89
+ 12779 5
= 142 12792
imp 12793 89
all 12794
imp 12795 89
imp 12796 89
imp 12791 12797
imp 12798 89
imp 12799 2547
imp 12787 12800
* 10866 142
s 12802
= 184 12803
imp 12804 89
all 12805
imp 12806 89
* 1 12803
+ 12808 17
= 379 12809
imp 12810 89
all 12811
imp 12812 89
imp 12813 89
imp 12807 12814
imp 12815 89
= 7 12803
imp 12817 89
all 12818
imp 12819 89
+ 12808 5
= 379 12821
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
imp 12820 12826
imp 12827 89
imp 12828 119
imp 12816 12829
all 12830
imp 11867 119
imp 11855 12832
all 12833
all 12834
= 534 477
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
imp 475 12840
imp 12841 89
= 534 632
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
imp 631 12847
imp 12848 89
imp 12849 119
imp 12842 12850
all 12851
all 12852
all 12853
spec 645 17 2123
spec 12854 5 12855
spec 12835 576 12856
spec 12831 127 12857
spec 12801 8795 12858
mp 12772 12859 2123
= 7000 578
imp 12861 89
all 12862
imp 12863 89
= 1964 804
imp 12865 89
all 12866
imp 12867 89
* 804 127
s 12869
= 7 12870
imp 12871 89
all 12872
imp 12873 89
* 1 12870
+ 12875 5
= 142 12876
imp 12877 89
all 12878
imp 12879 89
imp 12880 89
imp 12874 12881
imp 12882 89
= 811 12774
imp 12884 89
all 12885
imp 12886 89
+ 12779 809
= 142 12888
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
imp 12887 12893
imp 12894 89
imp 12883 12895
imp 12868 12896
imp 10768 12663
all 12898
spec 12899 142 2123
spec 12897 1 12900
spec 107 576 2123
mp 12864 12901 12902
mp 12571 12903 2123
mp 12760 12860 12904
mp 12550 12745 12905
intro 12906
mp 12553 12588 12907
intro 12908
mp 12587 2123 12909
intro 12910
gen 12911
mp 12573 12580 12912
intro 12913
dne 12914
intro 12915
mp 843 2123 2123
intro 12917
intro 12918
mp 845 2123 12919
intro 12920
dne 12921
mp 843 12916 12922
intro 12923
mp 827 2123 2123
intro 12925
intro 12926
mp 845 2123 12927
intro 12928
dne 12929
mp 827 12924 12930
intro 12931
mp 846 2123 2123
intro 12933
intro 12934
mp 848 2123 12935
intro 12936
dne 12937
mp 846 12932 12938
intro 12939
mp 848 2123 11757
intro 12941
dne 12942
mp 748 12940 12943
intro 12944
mp 849 12945 2123
mp 12556 2123 12946
intro 12947
gen 12948
mp 851 2123 12949
intro 12950
dne 12951
mp 12549 2123 12952
intro 12953
gen 12954
mp 854 2123 12955
intro 12956
dne 12957
intro 12958
gen 12959
gen 12960
gen 12961
mp 917 12548 12962
intro 12963
= 5 51
= 17 51
= 577 11109
imp 12967 89
all 12968
imp 12969 89
+ 11114 142
= 127 12971
imp 12972 89
all 12973
imp 12974 89
imp 12975 89
imp 12970 12976
imp 12977 89
imp 11122 2128
imp 12978 12979
= 184 11072
imp 12981 89
all 12982
imp 12983 89
+ 11077 17
= 142 12985
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
imp 12984 12990
imp 12991 89
= 7 11072
imp 12993 89
all 12994
imp 12995 89
+ 11077 5
= 142 12997
imp 12998 89
all 12999
imp 13000 89
imp 13001 89
imp 12996 13002
imp 13003 89
imp 13004 119
imp 12992 13005
all 13006
= 527 477
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
imp 475 13012
imp 13013 89
= 527 632
imp 13015 89
all 13016
imp 13017 89
imp 13018 89
imp 631 13019
imp 13020 89
imp 13021 119
imp 13014 13022
all 13023
all 13024
all 13025
spec 645 5 2123
spec 13026 1 13027
spec 643 0 13028
spec 13007 17 13029
spec 12980 51 13030
mp 787 13031 2123
mp 748 13032 2123
intro 13033
mp 787 2123 2123
intro 13035
intro 13036
mp 789 2123 13037
intro 13038
dne 13039
mp 787 13034 13040
intro 13041
mp 775 2123 2123
intro 13043
intro 13044
mp 789 2123 13045
intro 13046
dne 13047
mp 775 13042 13048
intro 13049
mp 790 2123 2123
intro 13051
intro 13052
mp 792 2123 13053
intro 13054
dne 13055
mp 790 13050 13056
intro 13057
mp 792 2123 11757
intro 13059
dne 13060
mp 748 13058 13061
intro 13062
mp 793 13063 2123
mp 12966 2123 13064
intro 13065
gen 13066
mp 795 2123 13067
intro 13068
dne 13069
mp 12965 2123 13070
intro 13071
gen 13072
mp 798 2123 13073
intro 13074
dne 13075
intro 13076
gen 13077
gen 13078
mp 803 12964 13079
intro 13080
imp 378 283
imp 244 13082
all 13083
= 8435 5
imp 13085 89
all 13086
imp 13087 89
imp 13088 89
imp 13084 13089
imp 13090 89
imp 13091 89
imp 244 13092
imp 13093 89
imp 13094 89
all 13095
+ 527 127
+ 13097 1
= 13098 5
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
imp 286 13103
imp 13104 89
imp 13105 89
imp 244 13106
imp 13107 89
imp 13108 89
all 13109
imp 13110 89
spec 296 128 2123
spec 13111 5 13112
imp 963 340
imp 859 13114
all 13115
all 13116
imp 13117 89
imp 929 13118
imp 13119 89
imp 13120 89
all 13121
imp 13122 89
imp 13123 89
all 13124
imp 13125 89
imp 714 665
imp 698 13127
all 13128
all 13129
imp 13130 89
all 13131
= 8 379
imp 13133 89
all 13134
imp 13135 89
imp 13136 283
imp 244 13137
all 13138
imp 963 665
imp 859 13140
all 13141
all 13142
imp 13143 89
all 13144
imp 13145 89
imp 2765 13146
imp 13139 13147
imp 244 13148
= 2827 5
imp 13150 89
all 13151
imp 13152 89
imp 11295 665
imp 526 13154
all 13155
all 13156
imp 13157 89
all 13158
imp 13159 89
imp 13153 13160
imp 286 13161
imp 244 13162
all 13163
= 9495 536
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
imp 533 13169
imp 13170 89
imp 13171 665
imp 526 13172
all 13173
all 13174
imp 13175 89
all 13176
imp 13177 89
imp 12722 13178
imp 286 13179
imp 244 13180
all 13181
all 13182
spec 678 142 2123
spec 13183 127 13184
spec 13164 17 13185
spec 13149 1 13186
mp 244 13187 2123
mp 13084 13188 2123
= 1936 8434
imp 13190 89
all 13191
imp 13192 89
= 2761 13097
imp 13194 89
all 13195
imp 13196 89
imp 13102 2765
imp 13197 13198
imp 123 13153
imp 2831 13200
all 13201
spec 140 142 2123
spec 13202 8423 13203
spec 13199 1 13204
= 8423 8423
spec 13191 5 2123
refl 8423
law 13208
mp 13206 13207 13209
intro 13210
mp 13193 13205 13211
mp 13088 13212 2123
mp 2431 13189 13213
= 7000 12139
imp 13215 89
all 13216
imp 13217 89
+ 12144 379
= 17 13219
imp 13220 89
all 13221
imp 13222 89
imp 13223 89
imp 13218 13224
imp 13225 89
imp 11295 340
imp 11136 13227
all 13228
all 13229
imp 13230 89
imp 13226 13231
imp 13232 89
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
all 13237
imp 13238 89
* 578 127
s 13240
= 577 13241
imp 13242 89
all 13243
imp 13244 89
* 1 13241
+ 13246 142
= 5 13247
imp 13248 89
all 13249
imp 13250 89
imp 13251 89
imp 13245 13252
imp 13253 89
= 142 10846
imp 13255 89
all 13256
imp 13257 89
imp 13258 89
imp 10844 13259
imp 13260 89
= 127 10846
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
imp 10844 13266
imp 13267 89
imp 13261 13268
imp 859 13269
all 13270
all 13271
imp 13272 89
imp 13254 13273
imp 13274 89
imp 13275 89
all 13276
imp 13136 431
imp 244 13278
all 13279
imp 2769 512
imp 244 13281
all 13282
* 804 142
s 13284
= 184 13285
imp 13286 89
all 13287
imp 13288 89
* 1 13285
+ 13290 17
= 5 13291
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
imp 13289 13296
imp 13297 89
= 379 536
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
imp 533 13303
imp 13304 89
imp 13305 550
imp 11136 13306
all 13307
all 13308
imp 13309 89
imp 13298 13310
imp 13311 89
imp 13312 89
all 13313
imp 13314 89
imp 279 13315
imp 13283 13316
imp 508 13317
imp 279 383
imp 244 13319
all 13320
= 5 11848
imp 13322 89
all 13323
imp 13324 89
imp 13325 89
imp 11846 13326
imp 13327 89
= 527 707
imp 13329 89
all 13330
imp 13331 89
imp 13332 89
imp 704 13333
imp 13334 89
= 127 707
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
imp 704 13340
imp 13341 89
imp 13335 13342
imp 526 13343
all 13344
all 13345
imp 13346 89
imp 13328 13347
imp 13348 89
imp 13349 89
all 13350
imp 13351 89
imp 378 13352
imp 13321 13353
imp 374 13354
all 13355
spec 566 1 2123
spec 565 5 13357
spec 13356 127 13358
spec 13318 17 13359
mp 240 13360 2123
mp 13280 13361 2123
= 13098 17
imp 13363 89
all 13364
imp 13365 89
= 128 13097
imp 13367 89
all 13368
imp 13369 89
+ 534 142
= 143 13371
imp 13372 89
all 13373
imp 13374 89
+ 13371 1
= 13376 5
imp 13377 89
all 13378
imp 13379 89
imp 13380 650
imp 13375 13381
spec 9003 8434 9004
spec 13382 5 13383
= 8317 8434
spec 13368 379 2123
spec 7848 379 7849
mp 13385 13386 13387
intro 13388
mp 13370 13384 13389
mp 13366 13390 2123
mp 132 13362 13391
imp 11318 340
imp 1944 13393
all 13394
all 13395
imp 13396 89
imp 1980 13397
imp 13398 89
imp 13399 89
all 13400
imp 13401 89
imp 13402 89
all 13403
imp 13404 89
spec 13403 1 2123
imp 963 13268
imp 859 13407
all 13408
all 13409
imp 13410 89
imp 13254 13411
imp 13412 89
spec 13234 17 2123
mp 13254 2123 2123
= 379 11216
imp 13416 89
all 13417
imp 13418 89
imp 13419 89
imp 11214 13420
imp 13421 89
= 142 11216
imp 13423 89
all 13424
imp 13425 89
imp 13426 89
imp 11214 13427
imp 13428 89
imp 13422 13429
imp 7044 13430
= 379 707
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
imp 704 13436
imp 13437 89
imp 13335 13438
imp 1944 13439
all 13440
spec 13441 5 2123
spec 13431 1 13442
mp 859 13443 2123
* 298 954
s 13445
= 7 13446
imp 13447 89
all 13448
imp 13449 89
* 1 13446
+ 13451 5
= 2359 13452
imp 13453 89
all 13454
imp 13455 89
imp 13456 89
imp 13450 13457
imp 13458 89
imp 13459 13422
imp 7044 13460
imp 11318 13335
imp 1944 13462
all 13463
spec 13464 5 2123
spec 13461 1 13465
mp 859 13466 2123
mp 963 13467 2123
mp 13261 13444 13468
intro 13469
intro 13470
gen 13471
gen 13472
mp 13410 13415 13473
intro 13474
mp 13413 13414 13475
intro 13476
mp 13236 13406 13477
intro 13478
intro 13479
mp 13272 2123 2123
intro 13481
intro 13482
mp 13274 2123 13483
intro 13484
dne 13485
mp 13272 13480 13486
intro 13487
intro 13415
intro 13489
mp 13274 2123 13490
intro 13491
dne 13492
mp 13254 13488 13493
intro 13494
mp 13275 13495 2123
mp 13405 2123 13496
intro 13497
gen 13498
mp 13277 13392 13499
intro 13500
dne 13501
mp 13239 2123 13502
intro 13503
gen 13504
mp 13132 13214 13505
intro 13506
dne 13507
intro 13508
mp 13088 2123 2123
intro 13510
intro 13511
mp 13090 2123 13512
intro 13513
dne 13514
mp 13088 13509 13515
intro 13516
mp 13084 2123 2123
intro 13518
intro 13519
mp 13090 2123 13520
intro 13521
dne 13522
mp 13084 13517 13523
intro 13524
mp 13091 2123 2123
intro 13526
intro 13527
mp 13093 2123 13528
intro 13529
dne 13530
mp 13091 13525 13531
intro 13532
mp 13093 2123 3094
intro 13534
dne 13535
mp 244 13533 13536
intro 13537
mp 13094 13538 2123
mp 13126 2123 13539
intro 13540
gen 13541
mp 13096 13113 13542
intro 13543
dne 13544
gen 13545
gen 13546
gen 13547
gen 13548
mp 731 13081 13549
intro 13550
imp 714 13268
imp 6385 13552
all 13553
all 13554
imp 13555 89
all 13556
imp 13557 89
imp 279 13558
all 13559
= 25 17
imp 13561 89
all 13562
imp 13563 89
spec 13559 5 2123
spec 107 5 2123
mp 13564 13565 13566
intro 13567
= 184 576
imp 13569 89
all 13570
imp 13571 89
imp 13572 13552
all 13573
all 13574
imp 13575 89
all 13576
imp 13577 89
imp 438 13578
imp 13559 13579
all 13580
imp 752 666
all 13582
all 13583
imp 13584 89
all 13585
imp 13586 89
imp 10734 13587
ind 13559
= 0 333
imp 13590 89
all 13591
imp 13592 89
imp 13593 89
imp 322 13594
imp 13595 89
imp 10853 13596
imp 752 13597
all 13598
all 13599
spec 13585 0 2123
mp 13600 13601 10752
intro 13602
intro 13603
mp 13588 13589 13604
mp 279 2123 2123
= 184 578
imp 13607 89
all 13608
imp 13609 89
imp 963 550
imp 13610 13611
all 13612
all 13613
imp 13614 89
all 13615
imp 13616 89
imp 11223 89
all 13618
imp 714 89
all 13620
imp 13621 89
= 954 333
imp 13623 89
all 13624
imp 13625 89
imp 13626 89
imp 322 13627
imp 13628 89
imp 13629 89
all 13630
imp 13631 89
all 13632
spec 350 379 2123
spec 13633 142 13634
spec 13622 5 13635
imp 11295 13342
imp 808 13637
all 13638
all 13639
imp 13640 89
all 13641
imp 13642 89
* 576 379
s 13644
= 184 13645
imp 13646 89
all 13647
imp 13648 89
* 1 13645
+ 13650 17
= 5 13651
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
imp 13649 13656
imp 13657 89
imp 13438 13342
imp 698 13659
all 13660
all 13661
imp 13662 89
imp 13658 13663
imp 13664 89
imp 13665 89
all 13666
= 59 527
imp 13668 89
all 13669
imp 13670 89
imp 13136 13671
imp 244 13672
all 13673
* 578 527
s 13675
= 184 13676
imp 13677 89
all 13678
imp 13679 89
* 1 13676
+ 13681 17
= 5 13682
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
imp 13680 13687
imp 13688 89
= 527 956
imp 13690 89
all 13691
imp 13692 89
imp 13693 89
imp 953 13694
imp 13695 89
= 127 956
imp 13697 89
all 13698
imp 13699 89
imp 13700 89
imp 953 13701
imp 13702 89
imp 13696 13703
imp 859 13704
all 13705
all 13706
imp 13707 89
imp 13689 13708
imp 13709 89
imp 13710 89
all 13711
imp 13712 89
imp 13136 13713
imp 13674 13714
imp 1528 13715
imp 279 1998
imp 244 13717
all 13718
= 5 11820
imp 13720 89
all 13721
imp 13722 89
imp 13723 89
imp 11819 13724
imp 13725 89
= 534 11288
imp 13727 89
all 13728
imp 13729 89
imp 13730 89
imp 11286 13731
imp 13732 89
= 127 11288
imp 13734 89
all 13735
imp 13736 89
imp 13737 89
imp 11286 13738
imp 13739 89
imp 13733 13740
imp 526 13741
all 13742
all 13743
imp 13744 89
imp 13726 13745
imp 13746 89
imp 13747 89
all 13748
imp 13749 89
imp 2769 13750
imp 13719 13751
imp 2811 13752
all 13753
= 705 536
imp 13755 89
all 13756
imp 13757 89
imp 13758 89
imp 533 13759
imp 13760 89
imp 13761 550
imp 526 13762
all 13763
all 13764
imp 13765 89
imp 522 13766
imp 13767 89
imp 13768 89
all 13769
imp 13770 89
imp 279 13771
imp 515 13772
imp 508 13773
all 13774
all 13775
spec 566 5 2123
spec 13776 127 13777
spec 13754 17 13778
spec 13716 1 13779
mp 374 13780 2123
= 8 534
imp 13782 89
all 13783
imp 13784 89
imp 13785 13671
imp 244 13786
spec 13787 1 2123
mp 244 13788 2123
= 143 527
imp 13790 89
all 13791
imp 13792 89
= 25 379
imp 13794 89
all 13795
imp 13796 89
imp 2431 123
imp 13797 13798
spec 140 1 2123
spec 139 127 13800
spec 13799 379 13801
mp 378 13802 2123
mp 13793 13803 2123
mp 2769 13789 13804
intro 13805
intro 13806
gen 13807
mp 386 13781 13808
= 2827 142
imp 13810 89
all 13811
imp 13812 89
imp 12722 123
imp 11437 13814
spec 139 527 13800
spec 13815 127 13816
* 576 534
s 13818
= 7 13819
imp 13820 89
all 13821
imp 13822 89
* 1 13819
+ 13824 5
= 705 13825
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
imp 13823 13830
imp 13831 89
= 8 705
imp 13833 89
all 13834
imp 13835 89
imp 13832 13836
= 8 954
imp 13838 89
all 13839
imp 13840 89
imp 963 13841
all 13842
= 8 2359
imp 13844 89
all 13845
imp 13846 89
imp 11808 13847
all 13848
all 13849
spec 571 527 2123
spec 13850 379 13851
spec 13843 17 13852
spec 13837 1 13853
mp 11223 13854 2123
mp 13785 13817 13855
mp 13813 13856 2123
mp 378 13809 13857
imp 11318 13703
imp 10768 13859
all 13860
all 13861
imp 13862 89
all 13863
imp 13864 89
spec 13863 1 2123
imp 6707 89
= 680 534
imp 13868 89
all 13869
imp 13870 89
= 527 11946
imp 13872 89
all 13873
imp 13874 89
imp 13875 89
imp 11945 13876
imp 13877 89
= 142 11946
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
imp 11945 13883
imp 13884 89
imp 13878 13885
imp 13871 13886
= 379 11288
imp 13888 89
all 13889
imp 13890 89
imp 13891 89
imp 11286 13892
imp 13893 89
imp 13733 13894
imp 11136 13895
all 13896
spec 13897 5 2123
spec 13887 1 13898
mp 698 13899 2123
* 298 2359
s 13901
= 7 13902
imp 13903 89
all 13904
imp 13905 89
* 1 13902
+ 13907 5
= 9495 13908
imp 13909 89
all 13910
imp 13911 89
imp 13912 89
imp 13906 13913
imp 13914 89
imp 13915 13878
imp 13871 13916
imp 11342 13733
imp 11136 13918
all 13919
spec 13920 5 2123
spec 13917 1 13921
mp 698 13922 2123
mp 11295 13923 2123
mp 13438 13900 13924
intro 13925
= 25 527
imp 13927 89
all 13928
imp 13929 89
spec 11439 379 11440
spec 11446 379 11447
mp 808 13932 2123
mp 13930 13931 13933
mp 13867 13934 2123
mp 698 13926 13935
mp 13342 2123 13936
intro 13937
* 6 705
s 13939
= 184 13940
imp 13941 89
all 13942
imp 13943 89
* 1 13940
+ 13945 17
= 142 13946
imp 13947 89
all 13948
imp 13949 89
imp 13950 89
imp 13944 13951
imp 13952 89
subst 1208 5 379 2123 5242
* 804 954
s 13955
= 7 13956
imp 13957 89
all 13958
imp 13959 89
* 1 13956
+ 13961 5
= 2359 13962
imp 13963 89
all 13964
imp 13965 89
imp 13966 89
imp 13960 13967
imp 13968 89
* 1965 705
s 13970
= 7 13971
imp 13972 89
all 13973
imp 13974 89
* 1 13971
+ 13976 5
= 142 13977
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
imp 13975 13982
imp 13983 89
= 577 13956
imp 13985 89
all 13986
imp 13987 89
+ 13961 142
= 2359 13989
imp 13990 89
all 13991
imp 13992 89
imp 13993 89
imp 13988 13994
imp 13995 89
* 1965 2359
s 13997
= 7000 13998
imp 13999 89
all 14000
imp 14001 89
* 1 13998
+ 14003 379
= 9495 14004
imp 14005 89
all 14006
imp 14007 89
imp 14008 89
imp 14002 14009
imp 14010 89
= 7 13998
imp 14012 89
all 14013
imp 14014 89
+ 14003 5
= 9495 14016
imp 14017 89
all 14018
imp 14019 89
imp 14020 89
imp 14015 14021
imp 14022 89
imp 14023 2547
imp 14011 14024
* 2367 9495
s 14026
= 184 14027
imp 14028 89
all 14029
imp 14030 89
* 1 14027
+ 14032 17
= 11275 14033
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
imp 14031 14038
imp 14039 89
= 7 14027
imp 14041 89
all 14042
imp 14043 89
+ 14032 5
= 11275 14045
imp 14046 89
all 14047
imp 14048 89
imp 14049 89
imp 14044 14050
imp 14051 89
imp 14052 119
imp 14040 14053
all 14054
* 298 11275
s 14056
= 184 14057
imp 14058 89
all 14059
imp 14060 89
* 1 14057
+ 14062 17
= 11373 14063
imp 14064 89
all 14065
imp 14066 89
imp 14067 89
imp 14061 14068
imp 14069 89
= 7 14057
imp 14071 89
all 14072
imp 14073 89
+ 14062 5
= 11373 14075
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
imp 14074 14080
imp 14081 89
imp 14082 119
imp 14070 14083
all 14084
all 14085
= 11394 477
imp 14087 89
all 14088
imp 14089 89
imp 14090 89
imp 475 14091
imp 14092 89
= 11394 632
imp 14094 89
all 14095
imp 14096 89
imp 14097 89
imp 631 14098
imp 14099 89
imp 14100 119
imp 14093 14101
all 14102
all 14103
all 14104
spec 645 954 2123
spec 14105 705 14106
spec 14086 379 14107
spec 14055 127 14108
spec 14025 1 14109
mp 13996 14110 2123
mp 13969 14111 2123
subst 13984 127 1 14112 2123
intro 14113
* 6 2359
s 14115
= 184 14116
imp 14117 89
all 14118
imp 14119 89
* 1 14116
+ 14121 17
= 9495 14122
imp 14123 89
all 14124
imp 14125 89
imp 14126 89
imp 14120 14127
imp 14128 89
refl 379
law 14130
subst 9163 379 5 13954 14131
subst 14129 5 379 14132 2123
mp 13969 14114 14133
subst 13953 379 5 13954 14134
mp 13342 2123 14135
intro 14136
mp 13867 13938 14137
intro 14138
dne 14139
intro 14140
intro 14141
gen 14142
gen 14143
mp 13640 13866 14144
intro 14145
intro 14146
mp 13662 2123 2123
intro 14148
intro 14149
mp 13664 2123 14150
intro 14151
dne 14152
mp 13662 14147 14153
intro 14154
mp 13658 2123 2123
intro 14156
intro 14157
mp 13664 2123 14158
intro 14159
dne 14160
mp 13658 14155 14161
intro 14162
mp 13665 14163 2123
mp 13865 2123 14164
intro 14165
gen 14166
mp 13667 13858 14167
intro 14168
dne 14169
mp 13643 2123 14170
intro 14171
gen 14172
mp 13619 13636 14173
intro 14174
dne 14175
mp 13617 2123 14176
intro 14177
gen 14178
mp 13557 13606 14179
intro 14180
dne 14181
intro 14182
imp 201 123
imp 8349 14184
spec 139 208 13800
spec 14185 17 14186
spec 117 1 2123
mp 117 14187 14188
mp 438 14189 2123
mp 279 14183 14190
intro 14191
intro 14192
gen 14193
mp 13581 13605 14194
mp 13560 13568 14195
intro 14196
intro 14197
intro 14198
gen 14199
gen 14200
gen 14201
gen 14202
mp 679 13551 14203
intro 14204
+ 485 5
= 14206 379
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
imp 631 14211
imp 14212 89
+ 485 17
= 14214 379
imp 14215 89
all 14216
imp 14217 89
imp 14218 89
imp 475 14219
imp 14220 89
= 680 13645
imp 14222 89
all 14223
imp 14224 89
* 13645 1
+ 14226 127
= 14227 527
imp 14228 89
all 14229
imp 14230 89
imp 14231 89
imp 14225 14232
imp 14233 89
= 7 13645
imp 14235 89
all 14236
imp 14237 89
+ 14226 5
= 14239 527
imp 14240 89
all 14241
imp 14242 89
imp 14243 89
imp 14238 14244
imp 14245 89
imp 14246 1354
imp 14234 14247
* 13676 1
+ 14249 17
= 14250 534
imp 14251 89
all 14252
imp 14253 89
imp 14254 89
imp 13680 14255
imp 14256 89
= 7 13676
imp 14258 89
all 14259
imp 14260 89
+ 14249 5
= 14262 534
imp 14263 89
all 14264
imp 14265 89
imp 14266 89
imp 14261 14267
imp 14268 89
imp 14269 119
imp 14257 14270
all 14271
= 602 705
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
imp 601 14277
imp 14278 89
= 304 705
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
imp 302 14284
imp 14285 89
imp 14286 119
imp 14279 14287
all 14288
all 14289
spec 621 142 2123
spec 14290 317 14291
spec 14272 5 14292
spec 14248 1 14293
+ 13650 5
= 527 14295
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
imp 14238 14300
imp 14301 89
imp 14302 14246
* 529 1
+ 14304 5
= 14305 534
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
imp 533 14310
imp 14311 89
imp 543 14312
all 14313
= 705 333
imp 14315 89
all 14316
imp 14317 89
imp 14318 89
imp 322 14319
imp 14320 89
= 324 705
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
imp 322 14326
imp 14327 89
imp 14321 14328
all 14329
all 14330
spec 626 142 2123
spec 14331 127 14332
spec 14314 17 14333
spec 14303 5 14334
mp 484 14335 2123
mp 14221 14294 14336
spec 14303 1 14334
mp 639 14338 2123
mp 14213 14337 14339
intro 14340
intro 14341
gen 14342
gen 14343
gen 14344
gen 14345
gen 14346
mp 646 14205 14347
intro 14348
mp 322 2123 2123
intro 14350
intro 14351
mp 339 2123 14352
intro 14353
dne 14354
mp 322 2123 14355
mp 337 2123 2123
intro 14357
intro 14358
mp 339 2123 14359
intro 14360
dne 14361
spec 14216 1 2123
* 443 5
+ 14364 17
= 14365 1
subst 5574 142 333 2123 9572
= 14365 42
= 485 476
spec 66 318 2123
spec 14369 1 14370
refl 324
law 14372
subst 14368 323 332 14371 14373
subst 14366 333 142 14367 14374
mp 325 14363 14375
intro 14376
mp 14218 2123 14377
intro 14378
gen 14379
mp 336 14362 14380
intro 14381
dne 14382
mp 328 14356 14383
intro 14384
intro 14385
gen 14386
gen 14387
gen 14388
gen 14389
mp 627 14349 14390
intro 14391
imp 588 89
all 14393
+ 583 17
= 584 14395
= 4834 7847
= 142 127
imp 14397 14398
spec 9564 17 9565
spec 14399 583 14400
+ 12557 142
= 14402 1
= 527 1
* 578 1
+ 14405 127
+ 12557 127
= 14406 14407
= 680 578
imp 14409 89
all 14410
imp 14411 89
= 577 804
imp 14413 89
all 14414
imp 14415 89
+ 879 127
= 14417 527
+ 14405 142
= 14419 527
imp 14420 219
imp 14418 14421
imp 14416 14422
= 7000 1965
imp 14424 89
all 14425
imp 14426 89
+ 12138 142
= 14428 534
* 804 1
+ 14430 379
= 14431 534
imp 14432 219
imp 14429 14433
imp 14427 14434
all 14435
= 1964 2367
imp 14437 89
all 14438
imp 14439 89
+ 1966 379
= 14441 705
* 1965 1
+ 14443 17
= 14444 705
imp 14445 219
imp 14442 14446
imp 14440 14447
all 14448
all 14449
= 577 10882
imp 14451 89
all 14452
imp 14453 89
+ 2368 127
= 14455 954
* 2367 1
+ 14457 17
= 14458 954
imp 14459 219
imp 14456 14460
imp 14454 14461
all 14462
all 14463
all 14464
all 9494
spec 596 379 2123
spec 14466 142 14467
spec 14465 17 14468
spec 14450 127 14469
spec 14436 1 14470
spec 14423 5 14471
mp 14412 14472 2123
mp 588 14473 2123
mp 585 14474 2123
mp 123 5372 14475
= 7000 804
imp 14477 89
all 14478
imp 14479 89
= 14402 527
= 14406 527
imp 14482 279
imp 14481 14483
imp 14480 14484
= 1964 1965
imp 14486 89
all 14487
imp 14488 89
+ 12138 379
= 14490 534
+ 14430 142
= 14492 534
imp 14493 219
imp 14491 14494
imp 14489 14495
all 14496
= 2498 2367
imp 14498 89
all 14499
imp 14500 89
+ 1966 527
= 14502 705
imp 14503 14446
imp 14501 14504
all 14505
all 14506
spec 14465 127 14468
spec 14507 17 14508
spec 14497 5 14509
spec 14485 1 14510
mp 582 14511 2123
mp 585 14512 2123
mp 588 14513 2123
mp 219 14476 14514
subst 1208 5 1 14515 5242
subst 1228 1 5 14516 2336
refl 14395
law 14518
subst 14408 5 1 14517 14519
= 1 14417
refl 587
law 14522
subst 14521 587 379 2123 14523
subst 14404 587 14395 14520 14524
subst 14403 379 14395 14525 2123
mp 14396 14401 14526
mp 6986 2123 14527
intro 14528
gen 14529
mp 14394 2123 14530
intro 14531
dne 14532
mp 37 2123 14533
intro 14534
gen 14535
mp 605 2123 14536
intro 14537
dne 14538
intro 14539
mp 613 2123 2123
intro 14541
intro 14542
mp 615 2123 14543
intro 14544
dne 14545
mp 613 14540 14546
intro 14547
mp 302 2123 2123
intro 14549
intro 14550
mp 615 2123 14551
intro 14552
dne 14553
mp 302 14548 14554
intro 14555
mp 616 14556 2123
intro 14557
mp 606 2123 2123
intro 14559
intro 14560
mp 608 2123 14561
intro 14562
dne 14563
mp 606 14558 14564
intro 14565
intro 10473
intro 14567
mp 608 2123 14568
intro 14569
dne 14570
mp 601 14566 14571
intro 14572
mp 609 14573 2123
intro 14574
intro 14575
gen 14576
gen 14577
gen 14578
gen 14579
mp 622 14392 14580
intro 14581
s 14402
+ 14583 1
= 14584 14402
imp 14585 89
all 14586
imp 14587 89
spec 196 584 2123
+ 14417 1
= 14590 14402
imp 14591 89
all 14592
imp 14593 89
= 14584 14417
imp 14595 89
all 14596
imp 14597 89
+ 12869 379
s 14599
+ 14600 1
* 804 17
+ 14602 142
= 14601 14603
imp 14604 89
all 14605
imp 14606 89
+ 14603 1
= 14608 5
imp 14609 89
all 14610
imp 14611 89
= 14601 5
imp 14613 89
all 14614
imp 14615 89
imp 14612 14616
imp 14607 14617
* 1965 142
+ 14619 527
s 14620
+ 14621 1
= 14622 17
imp 14623 89
all 14624
imp 14625 89
= 14622 5
imp 14627 89
all 14628
imp 14629 89
imp 123 14630
imp 14626 14631
all 14632
s 584
spec 140 14634 2123
spec 14633 587 14635
spec 14618 584 14636
+ 12557 578
+ 14638 1
= 14639 14417
imp 14640 89
all 14641
imp 14642 89
= 14584 14638
imp 14644 89
all 14645
imp 14646 89
+ 12869 804
= 14601 14648
imp 14649 89
all 14650
imp 14651 89
+ 14648 1
= 14653 5
imp 14654 89
all 14655
imp 14656 89
imp 14657 14616
imp 14652 14658
+ 583 576
spec 14633 14660 14635
spec 14659 587 14661
+ 12557 576
+ 14663 1
= 14664 14638
imp 14665 89
all 14666
imp 14667 89
= 14584 14663
imp 14669 89
all 14670
imp 14671 89
+ 12869 578
= 14601 14673
imp 14674 89
all 14675
imp 14676 89
+ 14673 1
= 14678 5
imp 14679 89
all 14680
imp 14681 89
imp 14682 14616
imp 14677 14683
+ 583 298
spec 14633 14685 14635
spec 14684 14660 14686
= 14634 14685
= 14583 1
imp 14689 14616
spec 125 14634 2123
spec 14690 14685 14691
= 1 14663
addS 583 127
law 14694
refl 14685
law 14696
subst 14693 14685 14634 14695 14697
mp 14688 14692 14698
mp 14672 14687 14699
+ 12557 1
= 14701 12557
imp 14702 89
all 14703
imp 14704 89
+ 12869 1
= 14706 12869
imp 14707 89
all 14708
imp 14709 89
+ 12869 5
= 14678 14711
imp 14712 89
all 14713
imp 14714 89
imp 9628 14715
imp 14710 14716
+ 14619 1
= 14718 14619
imp 14719 89
all 14720
imp 14721 89
+ 14619 17
+ 14723 1
+ 14619 5
= 14724 14725
imp 14726 89
all 14727
imp 14728 89
imp 123 14729
imp 14722 14730
all 14731
+ 11618 1
= 14733 127
imp 14734 89
all 14735
imp 14736 89
+ 11618 17
+ 14738 1
= 14739 150
imp 14740 89
all 14741
imp 14742 89
imp 123 14743
imp 14737 14744
all 14745
all 14746
spec 159 583 2123
spec 14747 583 14748
spec 14732 298 14749
spec 14717 576 14750
spec 107 583 2123
mp 14705 14751 14752
mp 582 14753 2123
mp 14668 14700 14754
mp 14647 14662 14755
+ 879 1
= 14757 14417
imp 14758 89
all 14759
imp 14760 89
= 14639 879
imp 14762 89
all 14763
imp 14764 89
= 14653 14602
imp 14766 89
all 14767
imp 14768 89
+ 14602 1
= 14770 5
imp 14771 89
all 14772
imp 14773 89
imp 14774 14657
imp 14769 14775
+ 14619 1965
+ 14777 1
= 14778 17
imp 14779 89
all 14780
imp 14781 89
= 14778 5
imp 14783 89
all 14784
imp 14785 89
imp 123 14786
imp 14782 14787
all 14788
spec 140 14660 2123
spec 14789 586 14790
spec 14776 587 14791
* 578 183
+ 14793 1
= 14794 879
imp 14795 89
all 14796
imp 14797 89
= 14639 14793
imp 14799 89
all 14800
imp 14801 89
* 804 298
= 14653 14803
imp 14804 89
all 14805
imp 14806 89
+ 14803 1
= 14808 5
imp 14809 89
all 14810
imp 14811 89
imp 14812 14657
imp 14807 14813
* 576 6
spec 14789 14815 14790
spec 14814 586 14816
= 14660 14815
= 14638 1
imp 14819 14657
spec 125 14660 2123
spec 14820 14815 14821
= 1 14793
mulS 576 5
law 14824
refl 14815
law 14826
subst 14823 14815 14660 14825 14827
mp 14818 14822 14828
mp 14802 14817 14829
= 14808 12138
imp 14831 89
all 14832
imp 14833 89
imp 5998 14834
imp 12868 14835
= 2498 1965
imp 14837 89
all 14838
imp 14839 89
* 1965 17
+ 14841 1
= 14842 1966
imp 14843 89
all 14844
imp 14845 89
imp 123 14846
imp 14840 14847
all 14848
= 11518 127
imp 14850 89
all 14851
imp 14852 89
* 2367 17
+ 14854 1
= 14855 163
imp 14856 89
all 14857
imp 14858 89
imp 123 14859
imp 14853 14860
all 14861
all 14862
spec 172 576 2123
spec 14863 576 14864
spec 14849 6 14865
spec 14836 1 14866
mp 12864 14867 12902
mp 201 14868 2123
mp 14798 14830 14869
mp 14765 14792 14870
= 587 587
spec 14759 17 2123
mp 14872 14873 14523
intro 14874
mp 14761 14871 14875
mp 14643 14756 14876
mp 14598 14637 14877
= 587 584
= 14417 1
imp 14880 14612
spec 125 587 2123
spec 14881 584 14882
= 1 14402
refl 584
law 14885
subst 14884 584 379 2123 14886
subst 14880 379 584 14887 2123
mp 14879 14883 14888
mp 14594 14878 14889
mp 14588 14589 14890
intro 14891
mp 201 14892 6032
intro 14893
dne 14894
intro 14895
intro 14896
intro 14897
gen 14898
gen 14899
gen 14900
gen 14901
gen 14902
gen 14903
mp 597 14582 14904
intro 14905
imp 1228 89
spec 225 1 2123
spec 224 5 14908
mp 219 14909 10044
imp 1354 136
spec 125 5 2123
spec 14911 1 14912
subst 1228 1 5 2123 2336
mp 119 14913 14914
mp 123 2123 14915
intro 14916
mp 14907 14910 14917
intro 14918
gen 14919
gen 14920
mp 575 14906 14921
intro 14922
+ 5 332
= 14924 142
spec 13795 332 2123
* 5 443
+ 17 14927
= 14928 1
spec 3122 332 3123
subst 14929 333 142 14367 14930
mp 14925 14926 14931
intro 14932
mp 13797 2123 14933
intro 14934
gen 14935
mp 336 14362 14936
intro 14937
dne 14938
intro 14939
gen 14940
gen 14941
gen 14942
gen 14943
mp 572 14923 14944
intro 14945
s 9519
* 14947 1
* 13645 17
s 14949
= 14948 14950
imp 14951 89
all 14952
imp 14953 89
imp 1161 14954
all 14955
imp 14956 89
all 14957
imp 219 383
imp 244 14959
all 14960
* 6 527
s 14962
* 14963 1
* 11210 17
s 14965
= 14964 14966
imp 14967 89
all 14968
imp 14969 89
imp 438 14970
all 14971
imp 14972 89
all 14973
imp 14974 89
imp 14961 14975
imp 374 14976
spec 457 17 2123
spec 14977 5 14978
mp 508 14979 2123
mp 515 14980 2123
+ 13650 127
= 5 14982
imp 14983 89
all 14984
imp 14985 89
imp 14986 89
imp 14225 14987
imp 14988 89
imp 714 13342
imp 698 14990
all 14991
all 14992
imp 14993 89
imp 14989 14994
imp 14995 89
imp 14996 89
all 14997
imp 14998 89
s 14364
* 442 379
+ 15001 17
* 15000 15002
+ 379 15003
= 15004 477
imp 15005 89
all 15006
imp 15007 89
imp 15008 89
imp 475 15009
imp 15010 89
* 13676 127
s 15012
* 13675 534
+ 15014 142
* 15013 15015
+ 534 15016
= 15017 536
imp 15018 89
all 15019
imp 15020 89
imp 15021 89
imp 533 15022
imp 15023 89
imp 543 15024
imp 526 15025
all 15026
all 15027
imp 15028 89
imp 15011 15029
imp 15030 89
s 323
* 317 142
+ 15033 5
* 15032 15034
+ 142 15035
spec 14997 15036 2123
= 25 442
imp 15038 89
all 15039
imp 15040 89
imp 136 11445
spec 190 5 2123
spec 15042 317 15043
= 143 442
imp 15045 89
all 15046
imp 15047 89
= 25 142
imp 15049 89
all 15050
imp 15051 89
imp 2431 136
imp 9443 15053
spec 8362 127 8363
spec 15054 317 15055
mp 15052 15056 2123
+ 11094 1
= 15058 442
imp 15059 89
all 15060
imp 15061 89
= 143 11094
imp 15063 89
all 15064
imp 15065 89
* 51 379
= 1936 15067
imp 15068 89
all 15069
imp 15070 89
+ 15067 1
= 15072 5
imp 15073 89
all 15074
imp 15075 89
imp 15076 2431
imp 15071 15077
= 2761 17
imp 15079 89
all 15080
imp 15081 89
imp 123 2765
imp 15082 15083
all 15084
spec 140 127 2123
spec 15085 11071 15086
spec 15078 317 15087
= 127 11071
spec 9919 11071 9920
= 1 11094
spec 56 127 2123
refl 11071
law 15093
subst 15091 11071 127 15092 15094
mp 15089 15090 15095
mp 15066 15088 15096
= 15072 583
imp 15098 89
all 15099
imp 15100 89
imp 2431 15101
imp 6505 15102
= 231 578
imp 15104 89
all 15105
imp 15106 89
+ 3113 1
= 15108 879
imp 15109 89
all 15110
imp 15111 89
imp 123 15112
imp 15107 15113
all 15114
= 15108 163
imp 15116 89
all 15117
imp 15118 89
imp 123 15119
imp 508 15120
all 15121
all 15122
spec 172 51 2123
spec 15123 183 15124
spec 15115 127 15125
spec 15103 127 15126
spec 235 17 2123
mp 6501 15127 15128
spec 107 127 2123
mp 8422 15129 15130
mp 15062 15097 15131
mp 15048 15057 15132
mp 15041 15044 15133
mp 475 2123 15134
* 1 15034
+ 15136 142
* 15137 318
+ 15138 5
= 15036 15139
spec 15006 15137 2123
s 485
* 15142 15002
+ 379 15143
* 1 15002
+ 15145 379
* 15146 443
+ 15147 17
= 15144 15148
s 14226
* 13644 527
+ 15151 5
* 15150 15152
+ 527 15153
* 1 15152
+ 15155 527
* 15156 13645
+ 15157 5
= 15154 15158
all 15159
s 14249
* 13675 17
+ 15162 5
* 15161 15163
+ 17 15164
* 1 15163
+ 15166 17
* 15167 13676
+ 15168 5
= 15165 15169
all 15170
all 15171
spec 470 317 2123
spec 15172 142 15173
spec 15160 5 15174
spec 15149 1 15175
mp 15140 15141 15176
intro 15177
mp 15008 15135 15178
intro 15179
mp 15011 2123 15180
= 14304 15016
imp 15182 89
all 15183
imp 15184 89
* 11783 1
= 15186 5
imp 15187 89
all 15188
imp 15189 89
+ 705 5
= 15191 11820
imp 15192 89
all 15193
imp 15194 89
imp 15195 89
imp 11819 15196
imp 15197 89
imp 15190 15198
imp 11827 15199
+ 15151 127
* 14950 15201
= 184 11829
imp 15203 89
all 15204
imp 15205 89
+ 11834 17
= 954 15207
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
imp 15206 15212
imp 15213 89
* 11829 1
= 15215 5
imp 15216 89
all 15217
imp 15218 89
+ 954 5
= 15220 15207
imp 15221 89
all 15222
imp 15223 89
imp 15224 89
imp 15206 15225
imp 15226 89
imp 15219 15227
imp 15214 15228
all 15229
= 184 13446
imp 15231 89
all 15232
imp 15233 89
+ 13451 17
= 2359 15235
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
imp 15234 15240
imp 15241 89
* 13446 1
= 15243 5
imp 15244 89
all 15245
imp 15246 89
+ 2359 5
= 15248 15235
imp 15249 89
all 15250
imp 15251 89
imp 15252 89
imp 15234 15253
imp 15254 89
imp 15247 15255
imp 15242 15256
all 15257
all 15258
= 9495 477
imp 15260 89
all 15261
imp 15262 89
imp 15263 89
imp 475 15264
imp 15265 89
+ 9495 5
= 15267 477
imp 15268 89
all 15269
imp 15270 89
imp 15271 89
imp 475 15272
imp 15273 89
imp 489 15274
imp 15266 15275
all 15276
all 15277
all 15278
spec 503 527 2123
spec 15279 379 15280
spec 15259 5 15281
spec 15230 1 15282
spec 15200 15202 15283
mp 543 15284 2123
= 14304 15013
imp 15286 89
all 15287
imp 15288 89
* 804 534
s 15290
* 15291 142
s 15292
= 15186 15293
imp 15294 89
all 15295
imp 15296 89
* 15293 5
= 15186 15298
imp 15299 89
all 15300
imp 15301 89
imp 15297 15302
= 15215 17
imp 15304 89
all 15305
imp 15306 89
= 15215 69
imp 15308 89
all 15309
imp 15310 89
imp 15307 15311
all 15312
spec 264 14947 2123
spec 15313 14950 15314
spec 15303 15201 15315
* 6 534
s 15317
* 15318 1
= 15319 15293
imp 15320 89
all 15321
imp 15322 89
imp 2779 15323
spec 15324 5 2123
mp 526 15325 2123
mp 15289 15316 15326
mp 15185 15285 15327
intro 15328
intro 15329
gen 15330
gen 15331
mp 15028 15181 15332
intro 15333
mp 15031 15037 15334
intro 15335
mp 14999 2123 15336
intro 15337
gen 15338
mp 14958 14981 15339
intro 15340
dne 15341
intro 15342
intro 15343
intro 15344
gen 15345
gen 15346
gen 15347
gen 15348
mp 567 14946 15349
intro 15350
mp 475 2123 2123
intro 15352
intro 15353
mp 483 2123 15354
intro 15355
dne 15356
mp 475 2123 15357
mp 481 2123 2123
intro 15359
intro 15360
mp 483 2123 15361
intro 15362
dne 15363
= 8447 14982
imp 15365 89
all 15366
imp 15367 89
= 14226 17
imp 15369 89
all 15370
+ 534 127
+ 13681 142
= 15372 15373
imp 15374 89
all 15375
imp 15376 89
* 8 13645
+ 15378 127
= 8447 15379
spec 15375 8 2123
* 18 13676
+ 15382 142
= 7847 15383
* 5 13645
+ 15385 127
= 1 534
refl 527
law 15388
subst 15387 527 15386 2123 15389
* 17 13676
+ 15391 142
+ 15392 1
= 15393 15383
* 13676 5
= 1 15395
refl 14226
law 15397
subst 15396 14226 17 2123 15398
subst 1189 17 14226 15399 4042
+ 15392 15395
= 15401 1
* 1 4619
* 5 4619
+ 1035 127
+ 15404 15405
+ 5 15406
+ 8795 15407
+ 15403 15408
+ 1 15409
= 1 15383
= 15383 1
+ 15404 1035
+ 5 15413
+ 8795 15414
+ 15403 15415
+ 1 15416
+ 15417 127
* 5 4637
* 17 4637
+ 15420 4826
+ 17 15421
+ 753 15422
+ 15419 15423
+ 5 15424
+ 15425 142
= 15426 1
+ 15416 127
+ 1 15428
+ 15424 142
+ 5 15430
= 15431 8
= 15430 1
+ 15415 127
+ 15403 15434
+ 15423 142
+ 15419 15436
+ 15419 1
= 15437 15438
= 15436 1
+ 15414 127
+ 8795 15441
+ 15422 142
+ 753 15443
= 15444 8805
= 15443 1
+ 15413 127
+ 5 15447
+ 15421 142
+ 17 15449
= 15450 25
+ 15421 1
+ 15420 8862
= 15452 15453
* 527 534
* 127 15455
+ 15456 5
+ 15457 1
+ 15456 8
= 15458 15459
all 15460
spec 23 15404 2123
spec 15461 1035 15462
spec 15454 127 15463
refl 15448
law 15465
subst 15451 15447 15406 15464 15466
+ 15422 1
+ 17 15452
= 15468 15469
spec 5894 15413 5895
spec 15470 127 15471
subst 15446 15448 15407 15467 15472
refl 15442
law 15474
subst 15445 15441 15407 15473 15475
+ 15423 1
+ 753 15468
= 15477 15478
+ 4987 5
+ 15480 1
+ 4987 8
= 15481 15482
all 15483
spec 23 8795 2123
spec 15484 15414 15485
spec 15479 127 15486
subst 15440 15442 15408 15476 15487
refl 15435
law 15489
subst 15439 15434 15408 15488 15490
+ 15424 1
+ 15419 15477
= 15492 15493
* 17 15455
+ 15495 5
+ 15496 1
+ 15495 8
= 15497 15498
all 15499
spec 23 15403 2123
spec 15500 15415 15501
spec 15494 127 15502
subst 15433 15435 15409 15491 15503
refl 15429
law 15505
subst 15432 15428 15409 15504 15506
+ 15425 1
+ 5 15492
= 15508 15509
spec 22 15416 3272
spec 15510 127 15511
subst 15427 15429 15410 15507 15512
= 15383 4834
= 15382 1
+ 4619 379
+ 51 15516
* 13 15517
+ 4637 527
+ 51 15519
* 8267 15520
= 15521 1
+ 15403 8795
+ 1 15523
+ 15524 15414
+ 15419 753
+ 5 15526
+ 15527 15422
= 15528 1
+ 15523 15414
+ 1 15530
+ 15526 15422
+ 5 15532
= 15533 8
+ 15526 1
+ 15419 8805
= 15535 15536
spec 15500 8795 15501
spec 15537 15414 15538
refl 15531
law 15540
subst 15534 15530 15416 15539 15541
+ 15527 1
+ 5 15535
= 15543 15544
spec 22 15523 3272
spec 15545 15414 15546
subst 15529 15531 15417 15542 15547
* 1 15517
* 5 15517
+ 15549 15550
* 5 15520
* 17 15520
+ 15552 15553
= 15554 1
+ 15524 15550
+ 15527 15553
= 15557 15543
= 15553 1
* 5 15516
+ 3812 15560
* 17 51
* 17 15519
+ 15562 15563
= 15564 1
+ 5 15560
+ 17 15563
= 15567 25
+ 4637 1
* 17 15569
+ 15420 70
= 15570 15571
* 127 8
+ 163 253
= 15573 15574
all 15575
spec 74 5 2123
spec 15576 4619 15577
spec 15572 379 15578
refl 15566
law 15580
subst 15568 15560 15413 15579 15581
+ 1 15563
= 15564 15583
spec 53 5 2123
refl 15561
law 15586
subst 15584 3812 5 15585 15587
subst 15565 15566 15414 15582 15588
* 17 231
+ 15562 70
= 15590 15591
spec 15576 51 15577
spec 15592 15516 15593
subst 15559 15561 15414 15589 15594
refl 15556
law 15596
subst 15558 15550 15414 15595 15597
+ 1 15553
= 15554 15599
= 15552 1
* 1 15516
+ 52 15602
* 5 15519
+ 3812 15604
= 15605 1
+ 1 15602
+ 5 15604
= 15608 8
* 5 15569
+ 15419 59
= 15610 15611
spec 73 4619 3823
spec 15612 379 15613
refl 15607
law 15615
subst 15609 15602 15523 15614 15616
+ 1 15604
= 15605 15618
refl 15603
law 15620
subst 15619 52 1 3816 15621
subst 15606 15607 15524 15617 15622
spec 3822 15516 3824
subst 15601 15603 15524 15623 15624
refl 15551
law 15626
subst 15600 15549 15524 15625 15627
subst 15555 15556 15525 15598 15628
* 8267 1
+ 59 70
= 15630 15631
spec 79 5 3982
spec 15632 15517 15633
subst 15522 15551 15525 15629 15634
subst 15522 15525 15417 15548 15635
* 13 13645
* 8267 13676
= 15638 15630
= 13676 1
+ 15516 51
+ 15519 51
= 15642 1
+ 51 379
+ 4619 15644
+ 4637 231
+ 51 15569
= 15646 15647
+ 15455 8
+ 15455 1
+ 5 15650
= 15649 15651
all 15652
spec 34 4619 2123
spec 15653 51 15654
spec 15648 379 15655
+ 379 51
+ 4619 15657
+ 527 51
+ 4637 15659
= 15660 15569
spec 7919 51 7920
refl 15658
law 15663
subst 15661 15657 15644 15662 15664
+ 15519 1
+ 4637 2761
= 15666 15667
+ 15455 5
+ 15669 1
= 15670 15649
all 15671
spec 23 4619 2123
spec 15672 379 15673
spec 15668 51 15674
subst 15643 15658 15645 15665 15675
subst 15643 15645 15517 15656 15676
s 15516
= 1 15642
+ 15516 0
s 15680
+ 15519 0
s 15682
= 15683 208
add0 15516
law 15685
refl 15681
law 15687
subst 15684 15680 15516 15686 15688
addS 15516 0
law 15690
subst 15643 15681 15678 15689 15691
refl 15641
law 15693
subst 15679 15641 15678 15692 15694
= 13676 208
= 13675 1
+ 51 142
* 15698 379
* 15644 527
= 15700 1
+ 379 4619
spec 7919 4619 7920
+ 15067 4619
* 51 527
+ 15705 4637
+ 1 4637
= 15706 15707
spec 56 379 2123
refl 15704
law 15710
subst 15708 15067 379 15709 15711
* 15644 1
+ 55 1399
= 15713 15714
spec 2733 142 2734
spec 15715 379 15716
subst 15701 15704 15702 15712 15717
subst 15701 15702 15516 15703 15718
= 13675 4855
= 578 1
+ 142 51
spec 4978 51 4979
= 1 15657
= 15657 1
s 8670
+ 379 0
s 15727
= 15728 208
add0 142
law 15730
refl 15726
law 15732
subst 15729 8670 142 15731 15733
addS 142 0
law 15735
subst 15725 15726 576 15734 15736
refl 15722
law 15738
subst 15724 15722 576 15737 15739
subst 15721 15722 15698 15723 15740
refl 13644
law 15742
subst 15720 576 15698 15741 15743
subst 15697 15699 15516 15719 15744
refl 13645
law 15746
subst 15696 13644 15516 15745 15747
subst 15640 15678 15641 15695 15748
subst 15640 15641 15517 15677 15749
refl 15637
law 15751
subst 15639 13645 15517 15750 15752
= 15382 13681
refl 15378
law 15755
subst 15754 8 13 3124 15756
subst 15515 15637 15518 15753 15757
subst 15515 15518 15417 15636 15758
refl 15379
law 15760
subst 15514 15378 15417 15759 15761
subst 15412 15418 15410 15513 15762
subst 15411 15379 15410 15763 15761
+ 15407 15524
+ 4826 142
+ 15420 15766
+ 17 15767
+ 15768 15527
= 15769 1
+ 8795 15406
+ 15403 15771
+ 1 15772
+ 5 15773
+ 753 15767
+ 15419 15775
+ 5 15776
+ 17 15777
= 15778 1
+ 5 15772
+ 1 15780
+ 17 15776
+ 5 15782
= 15783 8
= 15782 1
+ 5 15771
+ 15403 15786
+ 17 15775
+ 15419 15788
= 15789 15438
+ 17 8805
+ 753 25
= 15791 15792
spec 5794 8795 5795
spec 15793 15406 15794
refl 15787
law 15796
subst 15790 15786 15408 15795 15797
+ 17 15438
+ 15419 25
= 15799 15800
spec 5794 15403 5795
spec 15801 15771 15802
subst 15785 15787 15409 15798 15803
refl 15781
law 15805
subst 15784 15780 15409 15804 15806
spec 5794 1 5795
spec 32 15772 15808
subst 15779 15781 15410 15807 15809
+ 15406 15524
+ 5 15811
+ 15767 15527
+ 17 15813
= 15814 25
= 15813 1
+ 8795 15405
+ 15403 15817
+ 1 15818
+ 15404 15819
+ 753 15766
+ 15419 15821
+ 5 15822
+ 15420 15823
= 15824 1
+ 15404 15818
+ 1 15826
+ 15420 15822
+ 5 15828
= 15829 8
= 15828 1
+ 15404 15817
+ 15403 15832
+ 15420 15821
+ 15419 15834
= 15835 15438
+ 15420 8805
+ 15420 1
+ 753 15838
= 15837 15839
+ 15456 1
+ 5 15841
= 15459 15842
all 15843
spec 34 15404 2123
spec 15844 8795 15845
spec 15840 15405 15846
refl 15833
law 15848
subst 15836 15832 15771 15847 15849
+ 15420 15438
+ 15419 15838
= 15851 15852
spec 15844 15403 15845
spec 15853 15817 15854
subst 15831 15833 15772 15850 15855
refl 15827
law 15857
subst 15830 15826 15772 15856 15858
+ 15420 8
+ 5 15838
= 15860 15861
spec 15844 1 15845
spec 15862 15818 15863
subst 15825 15827 15773 15859 15864
+ 15405 15524
+ 15404 15866
+ 15766 15527
+ 15420 15868
= 15869 15838
= 15868 1
+ 15403 8803
+ 1 15872
+ 1035 15873
+ 753 142
+ 15419 15875
+ 5 15876
+ 4826 15877
= 15878 1
+ 1035 15872
+ 1 15880
+ 4826 15876
+ 5 15882
= 15883 8
= 15882 1
+ 1035 8803
+ 15403 15886
+ 4826 15875
+ 15419 15888
= 15889 15438
+ 4826 8805
+ 753 8862
= 15891 15892
+ 4901 8
+ 4901 1
+ 5 15895
= 15894 15896
all 15897
spec 34 1035 2123
spec 15898 8795 15899
spec 15893 127 15900
refl 15887
law 15902
subst 15890 15886 15817 15901 15903
+ 4826 15438
+ 15419 8862
= 15905 15906
spec 15898 15403 15899
spec 15907 8803 15908
subst 15885 15887 15818 15904 15909
refl 15881
law 15911
subst 15884 15880 15818 15910 15912
+ 4826 8
+ 5 8862
= 15914 15915
spec 15898 1 15899
spec 15916 15872 15917
subst 15879 15881 15819 15913 15918
+ 127 15524
+ 1035 15920
+ 142 15527
+ 4826 15922
= 15923 8862
= 15922 1
+ 127 15523
+ 1 15926
+ 142 15526
+ 5 15928
= 15929 8
= 15928 1
+ 15403 8816
+ 15419 8818
= 15933 15438
refl 15932
law 15935
subst 15934 8816 8803 8821 15936
+ 142 15438
+ 15419 143
= 15938 15939
+ 379 8
+ 5 1936
= 15941 15942
all 15943
spec 34 127 2123
spec 15944 15403 15945
spec 15940 8795 15946
subst 15931 15932 15872 15937 15947
refl 15927
law 15949
subst 15930 15926 15872 15948 15950
spec 15944 1 15945
spec 8811 15523 15952
subst 15925 15927 15873 15951 15953
refl 15921
law 15955
subst 15924 15920 15873 15954 15956
+ 15766 1
+ 4826 143
= 15958 15959
+ 4901 5
+ 15961 1
= 15962 15894
all 15963
spec 23 1035 2123
spec 15964 127 15965
spec 15960 15524 15966
subst 15871 15921 15874 15957 15967
subst 15871 15874 15819 15919 15968
refl 15867
law 15970
subst 15870 15866 15819 15969 15971
+ 15767 1
+ 15420 15958
= 15973 15974
spec 15461 15405 15462
spec 15975 15524 15976
subst 15816 15867 15820 15972 15977
subst 15816 15820 15773 15865 15978
refl 15812
law 15980
subst 15815 15811 15773 15979 15981
+ 15768 1
+ 17 15973
= 15983 15984
spec 5894 15406 5895
spec 15985 15524 15986
subst 15770 15812 15774 15982 15987
subst 15770 15774 15410 15810 15988
+ 15407 14226
+ 15768 15395
= 15991 15983
= 15395 1
* 15517 1
* 15520 5
= 15995 1
* 15516 1
+ 55 15997
* 15519 5
+ 734 15999
= 16000 1
+ 1 15997
+ 5 15999
= 16003 8
= 15999 1
* 4619 1
+ 16006 1399
* 4637 5
+ 16008 1554
= 16009 1
+ 15403 1399
+ 15419 1554
= 16012 15438
refl 16011
law 16014
subst 16013 1399 8795 8838 16015
= 16009 10064
= 16008 1
* 142 8795
* 379 753
= 16020 1
* 9749 379
* 1035 1
* 5 1399
= 16023 16024
spec 85 142 4860
spec 16025 379 16026
* 1312 379
* 1396 527
= 16029 4855
= 1399 8795
spec 66 142 2123
spec 16031 1 16032
refl 16028
law 16034
subst 16030 1312 9749 16033 16035
= 1 16029
* 1396 1
* 379 59
= 16038 16039
spec 5163 1 5164
spec 16040 379 16041
subst 16037 16028 16019 16042 16035
subst 16021 16028 16022 16036 16043
subst 16021 16022 15403 16027 16044
* 142 1399
* 379 1554
= 16047 1399
refl 16046
law 16049
subst 16048 1399 8795 8838 16050
* 4637 1
* 379 1556
= 16052 16053
spec 5163 379 5164
spec 16054 1 16055
subst 16018 16046 16019 16051 16056
subst 16018 16019 15403 16045 16057
refl 16007
law 16059
subst 16017 16006 15403 16058 16060
subst 16010 16011 15523 16016 16061
* 15519 1
+ 16052 1556
= 16063 16064
* 15669 1
* 15455 1
+ 16067 59
= 16066 16068
all 16069
spec 80 4619 2123
spec 16070 379 16071
spec 16065 1 16072
subst 16005 16007 15523 16062 16073
refl 16002
law 16075
subst 16004 15997 15523 16074 16076
+ 1 15999
= 16000 16078
refl 15998
law 16080
subst 16079 55 1 3126 16081
subst 16001 16002 15524 16077 16082
* 15520 1
+ 55 16063
= 16084 16085
spec 2733 15516 2734
spec 16086 1 16087
subst 15996 15998 15524 16083 16088
= 15395 64
subst 16090 13645 15517 15750 15398
subst 15993 15994 15524 16089 16091
refl 15990
law 16093
subst 15992 14226 15524 16092 16094
+ 1 15395
= 15401 16096
= 15392 1
= 15392 4834
= 15391 1
= 15391 70
refl 15385
law 16102
subst 16101 13645 15517 15750 16103
subst 16100 15550 15414 15595 16104
refl 15386
law 16106
subst 16099 15385 15414 16105 16107
subst 16098 15441 15407 15473 16108
+ 15386 14226
refl 16110
law 16111
subst 16097 15386 15407 16109 16112
subst 15402 15990 15765 16095 16113
subst 15402 15765 15410 15989 16114
subst 15402 15410 15379 15764 16115
subst 15394 14226 17 15400 16116
subst 15384 15386 527 15390 16117
mp 15380 15381 16118
intro 16119
mp 15377 2123 16120
intro 16121
gen 16122
mp 15371 2123 16123
intro 16124
dne 16125
mp 15368 2123 16126
intro 16127
gen 16128
mp 480 15364 16129
intro 16130
dne 16131
mp 494 15358 16132
intro 16133
intro 16134
intro 16135
gen 16136
gen 16137
gen 16138
gen 16139
gen 16140
mp 504 15351 16141
intro 16142
* 681 1339
+ 127 16144
= 16145 1
* 1 4842
* 1 4681
* 17 1109
* 1 16149
+ 17 4681
+ 5 16151
+ 16150 16152
+ 16148 16153
+ 16147 16154
+ 64 16155
* 5 1339
+ 16157 127
* 16158 576
+ 16159 17
= 1 16160
= 16160 1
+ 16150 16151
+ 16148 16163
+ 16147 16164
+ 64 16165
+ 16166 5
* 5 10900
* 5 1761
* 127 4073
* 5 16170
+ 127 1761
+ 16171 16172
+ 16169 16173
+ 16168 16174
+ 4990 16175
+ 16176 17
= 16177 1
+ 16165 5
+ 64 16179
+ 16175 17
+ 4990 16181
+ 4990 1
= 16182 16183
= 16181 1
+ 16164 5
+ 16147 16186
+ 16174 17
+ 16168 16188
+ 16168 1
= 16189 16190
= 16188 1
+ 16163 5
+ 16148 16193
+ 16173 17
+ 16169 16195
+ 16169 1
= 16196 16197
= 16195 1
+ 16151 5
+ 16150 16200
+ 16172 17
+ 16171 16202
+ 16171 1
= 16203 16204
= 16202 1
+ 5 4681
+ 17 16207
+ 127 25
+ 17 128
= 16209 16210
spec 8812 5 8813
spec 16211 4681 16212
+ 4681 5
+ 17 16214
+ 1761 17
+ 127 16216
= 16217 128
+ 1761 1
+ 1 1761
= 16219 16220
spec 15 4681 2123
spec 16221 5 16222
refl 16215
law 16224
subst 16218 16214 16207 16223 16225
+ 16172 1
+ 127 16219
= 16227 16228
spec 8829 4681 8830
spec 16229 5 16230
subst 16206 16215 16208 16226 16231
subst 16206 16208 16152 16213 16232
refl 16201
law 16234
subst 16205 16200 16152 16233 16235
+ 16173 1
+ 16171 16227
= 16237 16238
* 379 379
* 142 16240
* 17 16241
+ 16242 5
+ 16243 1
+ 16242 8
= 16244 16245
all 16246
spec 23 16150 2123
spec 16247 16151 16248
spec 16239 5 16249
subst 16199 16201 16153 16236 16250
refl 16194
law 16252
subst 16198 16193 16153 16251 16253
+ 16174 1
+ 16169 16237
= 16255 16256
* 17 4619
+ 16258 5
+ 16259 1
+ 16258 8
= 16260 16261
all 16262
spec 23 16148 2123
spec 16263 16163 16264
spec 16257 5 16265
subst 16192 16194 16154 16254 16266
refl 16187
law 16268
subst 16191 16186 16154 16267 16269
+ 16175 1
+ 16168 16255
= 16271 16272
* 17 1004
+ 16274 5
+ 16275 1
+ 16274 8
= 16276 16277
all 16278
spec 23 16147 2123
spec 16279 16164 16280
spec 16273 5 16281
subst 16185 16187 16155 16270 16282
refl 16180
law 16284
subst 16184 16179 16155 16283 16285
+ 16176 1
+ 4990 16271
= 16287 16288
+ 16214 1
+ 4681 8
= 16290 16291
all 16292
spec 23 64 2123
spec 16293 16165 16294
spec 16289 5 16295
subst 16178 16180 16156 16286 16296
= 16160 42
= 16159 1
+ 16148 17
+ 64 16300
+ 51 127
* 16301 16302
+ 16169 127
+ 4990 16304
* 16305 15698
= 16306 1
+ 64 16147
+ 16308 16164
+ 4990 16168
+ 16310 1
+ 4990 16190
= 16311 16312
spec 16293 16147 16294
spec 16313 16164 16314
* 64 16302
* 16300 16302
+ 16316 16317
* 4990 15698
* 16304 15698
+ 16319 16320
= 16321 1
+ 16308 16317
+ 16310 16320
= 16324 16311
= 16320 1
+ 16148 16150
+ 16327 16151
+ 16169 16171
+ 16329 1
+ 16169 16204
= 16330 16331
spec 16263 16150 16264
spec 16332 16151 16333
* 16148 16302
* 17 16302
+ 16335 16336
* 16169 15698
* 127 15698
+ 16338 16339
= 16340 1
+ 16327 16336
+ 16329 16339
= 16343 16330
= 16339 1
+ 15562 4681
* 127 51
+ 16347 1761
= 16348 16220
spec 53 17 2123
refl 16346
law 16351
subst 16349 15562 17 16350 16352
* 127 231
+ 16347 253
= 16354 16355
* 142 8
+ 1310 1312
= 16357 16358
all 16359
spec 74 17 2123
spec 16360 51 16361
spec 16356 127 16362
subst 16345 16346 16151 16353 16363
refl 16342
law 16365
subst 16344 16336 16151 16364 16366
+ 1 16339
= 16340 16368
= 16338 1
* 16148 51
* 16148 127
+ 16371 16372
* 16169 51
* 16169 142
+ 16374 16375
= 16376 1
+ 16148 16372
+ 16169 16375
= 16379 16197
= 16375 1
* 4681 127
* 1 16382
* 1761 142
* 5 16384
= 16385 59
* 1761 1
* 127 1312
= 16387 16388
spec 4926 127 4927
spec 16389 127 16390
refl 16383
law 16392
subst 16386 16382 16149 16391 16393
* 16169 1
* 5 16387
= 16395 16396
spec 85 4681 4860
spec 16397 127 16398
subst 16381 16383 16150 16394 16399
refl 16378
law 16401
subst 16380 16372 16150 16400 16402
+ 1 16375
= 16376 16404
spec 53 16148 2123
refl 16373
law 16407
subst 16405 16371 16148 16406 16408
subst 16377 16378 16327 16403 16409
* 16169 231
+ 16374 16395
= 16411 16412
* 16258 8
* 16258 5
* 16258 1
+ 16415 16416
= 16414 16417
all 16418
spec 74 16148 2123
spec 16419 51 16420
spec 16413 127 16421
subst 16370 16373 16327 16410 16422
refl 16337
law 16424
subst 16369 16335 16327 16423 16425
subst 16341 16342 16328 16367 16426
* 16304 1
+ 16395 253
= 16428 16429
* 16259 1
+ 16416 59
= 16431 16432
all 16433
spec 80 16148 2123
spec 16434 17 16435
spec 16430 16302 16436
subst 16326 16337 16328 16427 16437
subst 16326 16328 16164 16334 16438
refl 16323
law 16440
subst 16325 16317 16164 16439 16441
+ 1 16320
= 16321 16443
= 16319 1
* 64 51
* 64 127
+ 16446 16447
* 4990 51
* 4990 142
+ 16449 16450
= 16451 1
+ 64 16447
+ 4990 16450
= 16454 16183
* 4990 1
* 5 70
= 16456 16457
spec 85 5 4860
spec 16458 127 16459
refl 16453
law 16461
subst 16455 16447 16147 16460 16462
+ 1 16450
= 16451 16464
spec 53 64 2123
refl 16448
law 16467
subst 16465 16446 64 16466 16468
subst 16452 16453 16308 16463 16469
* 4990 231
+ 16449 16456
= 16471 16472
* 4681 8
* 4681 5
+ 16475 4992
= 16474 16476
all 16477
spec 74 64 2123
spec 16478 51 16479
spec 16473 127 16480
subst 16445 16448 16308 16470 16481
refl 16318
law 16483
subst 16444 16316 16308 16482 16484
subst 16322 16323 16309 16442 16485
* 16305 1
+ 16456 16428
= 16487 16488
* 16214 1
+ 4992 59
= 16490 16491
all 16492
spec 80 64 2123
spec 16493 16300 16494
spec 16489 16302 16495
subst 16307 16318 16309 16486 16496
subst 16307 16309 16166 16315 16497
* 16301 298
* 16305 576
= 16500 16487
= 576 1
+ 127 51
spec 4835 51 4836
= 1 15722
= 15722 1
s 7657
= 15726 208
refl 16507
law 16509
subst 16508 7657 127 7659 16510
addS 127 0
law 16512
subst 16506 16507 298 16511 16513
refl 16503
law 16515
subst 16505 16503 298 16514 16516
subst 16502 16503 16302 16504 16517
refl 16499
law 16519
subst 16501 298 16302 16518 16520
* 1 576
= 16159 16522
= 16158 1
+ 64 16148
+ 16525 17
+ 4990 16169
+ 16527 1
+ 4990 16197
= 16528 16529
spec 16293 16148 16294
spec 16530 17 16531
= 16158 7847
= 16157 1
* 1 16207
* 5 25
+ 4990 59
= 16536 16537
spec 73 5 3823
spec 16538 4681 16539
= 16157 59
= 1339 1
= 1339 42
spec 9750 17 9751
refl 460
law 16545
subst 16543 363 4681 16544 16546
subst 16542 16214 16207 16223 16547
refl 463
law 16549
subst 16541 460 16207 16548 16550
subst 16534 16535 16525 16540 16551
refl 464
law 16553
subst 16533 463 16525 16552 16554
subst 16524 16526 16301 16532 16555
refl 465
law 16557
subst 16523 464 16301 16556 16558
subst 16299 16499 16303 16521 16559
subst 16299 16303 16166 16498 16560
refl 466
law 16562
subst 16298 465 16166 16561 16563
subst 16162 16167 16156 16297 16564
subst 16161 466 16156 16565 16563
+ 16150 16207
+ 16148 16567
+ 16147 16568
+ 64 16569
+ 17 16570
+ 17 1761
+ 16171 16572
+ 16169 16573
+ 16168 16574
+ 4990 16575
+ 127 16576
= 16577 1
+ 17 16569
+ 64 16579
+ 127 16575
+ 4990 16581
= 16582 16183
= 16581 1
+ 17 16568
+ 16147 16585
+ 127 16574
+ 16168 16587
= 16588 16190
= 16587 1
+ 17 16567
+ 16148 16591
+ 127 16573
+ 16169 16593
= 16594 16197
= 16593 1
+ 16150 16208
+ 127 16572
+ 16171 16598
= 16599 16204
refl 16597
law 16601
subst 16600 16208 16152 16213 16602
+ 127 16204
+ 16171 128
= 16604 16605
spec 8812 16150 8813
spec 16606 16207 16607
subst 16596 16597 16153 16603 16608
refl 16592
law 16610
subst 16595 16591 16153 16609 16611
+ 127 16197
+ 16169 128
= 16613 16614
spec 8812 16148 8813
spec 16615 16567 16616
subst 16590 16592 16154 16612 16617
refl 16586
law 16619
subst 16589 16585 16154 16618 16620
+ 127 16190
+ 16168 128
= 16622 16623
spec 8812 16147 8813
spec 16624 16568 16625
subst 16584 16586 16155 16621 16626
refl 16580
law 16628
subst 16583 16579 16155 16627 16629
+ 127 16183
+ 4990 128
= 16631 16632
spec 8812 64 8813
spec 16633 16569 16634
subst 16578 16580 16156 16630 16635
= 16145 128
= 16144 1
+ 1 906
+ 51 16639
* 16640 16207
+ 5 10604
+ 51 16642
* 16643 16572
= 16644 1
+ 16147 16327
+ 64 16646
+ 16207 16647
+ 16168 16329
+ 4990 16649
+ 16572 16650
= 16651 1
+ 16150 4681
+ 16148 16653
+ 16147 16654
+ 64 16655
+ 5 16656
+ 16171 1761
+ 16169 16658
+ 16168 16659
+ 4990 16660
+ 17 16661
= 16662 1
+ 5 16655
+ 64 16664
+ 17 16660
+ 4990 16666
= 16667 16183
= 16666 1
+ 5 16654
+ 16147 16670
+ 17 16659
+ 16168 16672
= 16673 16190
= 16672 1
+ 5 16653
+ 16148 16676
+ 17 16658
+ 16169 16678
= 16679 16197
+ 17 16204
+ 16171 25
= 16681 16682
spec 5794 16150 5795
spec 16683 4681 16684
refl 16677
law 16686
subst 16680 16676 16567 16685 16687
+ 17 16197
+ 16169 25
= 16689 16690
spec 5794 16148 5795
spec 16691 16653 16692
subst 16675 16677 16568 16688 16693
refl 16671
law 16695
subst 16674 16670 16568 16694 16696
+ 17 16190
+ 16168 25
= 16698 16699
spec 5794 16147 5795
spec 16700 16654 16701
subst 16669 16671 16569 16697 16702
refl 16665
law 16704
subst 16668 16664 16569 16703 16705
+ 17 16183
+ 4990 25
= 16707 16708
spec 5794 64 5795
spec 16709 16655 16710
subst 16663 16665 16570 16706 16711
+ 4681 16647
+ 5 16713
+ 1761 16650
+ 17 16715
= 16716 25
= 16715 1
+ 4681 16646
+ 64 16719
+ 1761 16649
+ 4990 16721
= 16722 16183
= 16721 1
+ 4681 16327
+ 16147 16725
+ 1761 16329
+ 16168 16727
= 16728 16190
= 16727 1
+ 4681 16150
+ 16148 16731
+ 1761 16171
+ 16169 16733
= 16734 16197
spec 16221 16150 16222
refl 16732
law 16737
subst 16735 16731 16653 16736 16738
+ 1761 16197
+ 16169 16219
= 16740 16741
+ 4619 8
+ 4619 1
+ 5 16744
= 16743 16745
all 16746
spec 34 4681 2123
spec 16747 16148 16748
spec 16742 16150 16749
subst 16730 16732 16654 16739 16750
refl 16726
law 16752
subst 16729 16725 16654 16751 16753
+ 1761 16190
+ 16168 16219
= 16755 16756
spec 16747 16147 16748
spec 16757 16327 16758
subst 16724 16726 16655 16754 16759
refl 16720
law 16761
subst 16723 16719 16655 16760 16762
+ 1761 16183
+ 4990 16219
= 16764 16765
spec 16747 64 16748
spec 16766 16646 16767
subst 16718 16720 16656 16763 16768
refl 16714
law 16770
subst 16717 16713 16656 16769 16771
+ 16572 1
+ 17 16219
= 16773 16774
spec 5894 4681 5895
spec 16775 16647 16776
subst 16652 16714 16657 16772 16777
subst 16652 16657 16570 16712 16778
* 51 16207
* 16639 16207
+ 16780 16781
* 51 16572
* 16642 16572
+ 16783 16784
= 16785 1
+ 16207 16781
+ 16572 16784
= 16788 16773
= 16784 1
+ 16147 16150
+ 16525 16791
+ 16168 16171
+ 16527 16793
= 16794 1
+ 16148 16791
+ 64 16796
+ 16169 16793
+ 4990 16798
= 16799 16183
+ 16169 16190
+ 16168 16197
= 16801 16802
+ 16258 1
+ 5 16804
= 16261 16805
all 16806
spec 34 16148 2123
spec 16807 16147 16808
spec 16803 16150 16809
refl 16797
law 16811
subst 16800 16796 16646 16810 16812
spec 16530 16791 16531
subst 16795 16797 16647 16813 16814
* 906 16207
+ 16535 16816
* 5 16572
* 10604 16572
+ 16818 16819
= 16820 1
+ 16525 16816
+ 16527 16819
= 16823 16528
= 16819 1
* 906 5
* 906 4681
+ 16826 16827
* 10604 17
* 10604 1761
+ 16829 16830
= 16831 1
+ 16147 16827
+ 16168 16830
= 16834 16190
= 16830 1
* 127 4681
* 1 16837
* 142 1761
* 5 16839
= 16840 59
= 16839 1
* 363 127
* 1338 142
= 16844 9749
refl 16843
law 16846
subst 16845 363 4681 16544 16847
= 1 16844
* 1338 1
* 142 253
= 16850 16851
all 16040
spec 86 127 2123
spec 16853 17 16854
spec 16852 127 16855
subst 16849 16843 16837 16856 16847
subst 16842 16843 16382 16848 16857
subst 16842 16382 16149 16391 16858
refl 16838
law 16860
subst 16841 16837 16149 16859 16861
* 10604 1
* 5 1312
= 16863 16864
spec 85 127 4860
spec 16865 4681 16866
subst 16836 16838 16150 16862 16867
refl 16833
law 16869
subst 16835 16827 16150 16868 16870
+ 1 16830
= 16831 16872
= 16829 1
* 1 163
* 5 161
= 16876 59
spec 9750 5 9751
refl 16875
law 16879
subst 16877 163 4842 16878 16880
spec 16865 5 16866
subst 16874 16875 16147 16881 16882
refl 16828
law 16884
subst 16873 16826 16147 16883 16885
subst 16832 16833 16791 16871 16886
* 10604 25
+ 16829 16863
= 16888 16889
* 17 379
* 16891 8
* 16891 5
* 16891 1
+ 16893 16894
= 16892 16895
all 16896
spec 74 906 2123
spec 16897 5 16898
spec 16890 4681 16899
subst 16825 16828 16791 16887 16900
refl 16822
law 16902
subst 16824 16816 16791 16901 16903
+ 1 16819
= 16820 16905
refl 16817
law 16907
subst 16906 16535 16525 16540 16908
subst 16821 16822 16792 16904 16909
* 16642 1
+ 59 16863
= 16911 16912
spec 79 906 3982
spec 16913 16207 16914
subst 16790 16817 16792 16910 16915
subst 16790 16792 16647 16815 16916
refl 16787
law 16918
subst 16789 16781 16647 16917 16919
+ 1 16784
= 16785 16921
= 16783 1
* 51 4681
+ 734 16924
* 51 1761
+ 3113 16926
= 16927 1
+ 5 16924
+ 17 16926
= 16930 25
spec 56 4681 2123
refl 16929
law 16933
subst 16931 16924 4681 16932 16934
+ 1 16926
= 16927 16936
refl 16925
law 16938
subst 16937 734 5 3117 16939
subst 16928 16929 16207 16935 16940
* 51 25
+ 3113 55
= 16942 16943
spec 2713 5 2714
spec 16944 4681 16945
subst 16923 16925 16207 16941 16946
refl 16782
law 16948
subst 16922 16780 16207 16947 16949
subst 16786 16787 16648 16920 16950
* 16643 1
+ 55 16911
= 16952 16953
spec 2733 16639 2734
spec 16954 16207 16955
subst 16645 16782 16648 16951 16956
subst 16645 16648 16570 16779 16957
* 16640 460
* 16643 1339
= 16960 16952
refl 16959
law 16962
subst 16961 460 16207 16548 16963
* 1 1339
= 16144 16965
= 681 1
+ 16639 51
+ 16642 51
= 16969 1
+ 51 906
+ 1 16971
spec 3255 906 3257
+ 906 51
+ 1 16974
+ 10604 51
+ 5 16976
= 16977 8
+ 10604 1
+ 1 10604
= 16979 16980
spec 15 906 2123
spec 16981 51 16982
refl 16975
law 16984
subst 16978 16974 16971 16983 16985
+ 16642 1
+ 5 16979
= 16987 16988
spec 22 906 3272
spec 16989 51 16990
subst 16970 16975 16972 16986 16991
subst 16970 16972 16640 16973 16992
s 16639
= 1 16969
+ 16639 0
s 16996
+ 16642 0
s 16998
= 16999 208
add0 16639
law 17001
refl 16997
law 17003
subst 17000 16996 16639 17002 17004
addS 16639 0
law 17006
subst 16970 16997 16994 17005 17007
refl 16968
law 17009
subst 16995 16968 16994 17008 17010
= 681 208
= 583 1
* 16302 1
* 15698 5
= 17015 1
+ 55 253
+ 734 1310
= 17018 1
+ 1 253
+ 5 1310
= 17021 8
refl 17020
law 17023
subst 17022 253 906 9752 17024
+ 1 1310
= 17018 17026
refl 17017
law 17028
subst 17027 55 1 3126 17029
subst 17019 17020 16639 17025 17030
* 15698 1
+ 55 1312
= 17032 17033
spec 2733 127 2734
spec 17034 1 17035
subst 17016 17017 16639 17031 17036
= 583 64
refl 303
law 17039
subst 17038 298 16302 16518 17040
subst 17013 17014 16639 17037 17041
refl 459
law 17043
subst 17012 303 16639 17042 17044
subst 16967 16994 16968 17011 17045
subst 16967 16968 16640 16993 17046
refl 461
law 17048
subst 16966 459 16640 17047 17049
subst 16638 16959 16641 16964 17050
subst 16638 16641 16570 16958 17051
refl 462
law 17053
subst 16637 461 16570 17052 17054
subst 16146 16571 16156 16636 17055
subst 16146 16156 466 16566 17056
gen 17057
gen 17058
gen 17059
gen 17060
mp 471 16143 17061
intro 17062
imp 438 14954
all 17064
imp 17065 89
all 17066
imp 17067 89
imp 219 17068
all 17069
spec 17069 1 2123
spec 107 1 2123
mp 107 17071 17072
intro 17073
imp 302 14954
all 17075
imp 17076 89
all 17077
imp 17078 89
imp 394 17079
imp 17069 17080
all 17081
= 7 0
imp 17083 89
all 17084
imp 17085 89
imp 17086 449
all 17087
imp 17088 89
all 17089
imp 17090 89
imp 112 17091
ind 17069
s 9453
* 17094 1
* 318 0
s 17096
= 17095 17097
imp 17098 89
all 17099
imp 17100 89
imp 17086 17101
all 17102
spec 17089 0 2123
spec 196 1 2123
imp 112 201
imp 752 17106
spec 8270 0 8271
spec 17107 1 17108
mp 17086 17109 2123
mp 112 17110 9015
mp 195 17105 17111
intro 17112
dne 17113
intro 17114
gen 17115
mp 17103 17104 17116
intro 17117
intro 17118
mp 17092 17093 17119
spec 14185 5 14186
mp 117 17121 14188
mp 394 17122 2123
mp 219 2123 17123
* 13676 17
s 17125
= 14964 17126
imp 17127 89
all 17128
imp 17129 89
imp 10442 17130
all 17131
imp 17132 89
all 17133
imp 17134 89
* 399 5
= 17136 15150
imp 17137 89
all 17138
imp 17139 89
imp 17140 89
all 17141
* 529 5
= 17143 15161
imp 17144 89
all 17145
imp 17146 89
imp 17147 89
all 17148
imp 17149 89
imp 1161 17150
imp 8422 17151
imp 13674 17152
imp 1528 17153
imp 2769 1998
imp 244 17155
all 17156
* 700 5
s 15186
= 17158 17159
imp 17160 89
all 17161
imp 17162 89
imp 17163 89
all 17164
imp 17165 89
imp 394 17166
imp 13797 17167
imp 17157 17168
imp 2811 17169
all 17170
imp 378 2049
imp 244 17172
all 17173
* 949 5
* 11928 1
s 17176
= 17175 17177
imp 17178 89
all 17179
imp 17180 89
imp 17181 89
all 17182
imp 17183 89
imp 394 17184
imp 390 17185
imp 17174 17186
imp 6799 17187
all 17188
all 17189
spec 415 127 2123
spec 17190 17 17191
spec 17171 17 17192
spec 17154 5 17193
mp 374 17194 2123
mp 386 17195 2123
mp 8418 17196 8461
mp 971 17197 2123
* 15291 17
s 17199
= 15319 17200
imp 17201 89
all 17202
imp 17203 89
imp 10457 17204
all 17205
imp 17206 89
all 17207
imp 17208 89
= 7 804
imp 17210 89
all 17211
imp 17212 89
* 13940 1
* 13971 17
s 17215
= 17214 17216
imp 17217 89
all 17218
imp 17219 89
imp 17213 17220
all 17221
imp 17222 89
all 17223
imp 17224 89
* 142 17200
+ 17226 17
* 15291 17227
s 17228
= 15319 17229
imp 17230 89
all 17231
imp 17232 89
imp 10457 17233
all 17234
* 17 15150
+ 17236 1
spec 17223 17237 2123
* 949 1
= 17239 5
imp 17240 89
all 17241
imp 17242 89
s 15395
* 15013 17244
* 127 17244
+ 17246 5
* 13676 17247
s 17248
= 1 17229
* 15291 1
s 17251
* 142 17252
+ 17253 1
* 15291 17254
s 17255
* 15293 17252
= 17256 17257
* 13971 1
s 17259
* 5 17260
+ 17261 1
* 13971 17262
s 17263
* 13971 5
s 17265
* 17266 17260
= 17264 17267
all 17268
spec 426 13676 2123
spec 17269 127 17270
spec 17258 5 17271
refl 17249
law 17273
subst 17250 17249 17245 17272 17274
imp 5546 89
* 15293 17200
= 15319 17277
imp 17278 89
all 17279
imp 17280 89
* 13971 379
s 17282
= 17239 17283
imp 17284 89
all 17285
imp 17286 89
* 17283 5
= 17239 17288
imp 17289 89
all 17290
imp 17291 89
imp 17287 17292
= 15243 17
imp 17294 89
all 17295
imp 17296 89
= 15243 69
imp 17298 89
all 17299
imp 17300 89
imp 17297 17301
all 17302
* 208 527
s 17304
spec 264 17305 2123
spec 17303 15013 17306
spec 17293 17244 17307
= 17214 17283
imp 17309 89
all 17310
imp 17311 89
imp 2779 17312
spec 17313 1 2123
spec 224 142 14908
spec 266 142 10180
mp 10457 17316 2123
mp 13136 17315 17317
mp 17276 17318 2123
mp 1347 17314 17319
mp 15323 17308 17320
mp 17281 2123 17321
intro 17322
* 13971 127
s 17324
* 17283 17325
= 17214 17326
imp 17327 89
all 17328
imp 17329 89
subst 1228 1 142 2123 2336
* 804 705
s 17332
* 17333 1
= 17334 5
imp 17335 89
all 17336
imp 17337 89
* 17244 15013
= 1 17277
* 15293 1
* 1 15293
= 17341 17342
spec 66 15013 2123
spec 17343 17244 17344
refl 17245
law 17346
subst 17340 17245 17339 17345 17347
* 11898 1
= 17349 17200
imp 17350 89
all 17351
imp 17352 89
= 17334 17325
imp 17354 89
all 17355
imp 17356 89
* 17325 5
= 17334 17358
imp 17359 89
all 17360
imp 17361 89
imp 17357 17362
* 1965 954
s 17364
* 17365 1
= 17366 17
imp 17367 89
all 17368
imp 17369 89
= 17366 69
imp 17371 89
all 17372
imp 17373 89
imp 17370 17374
all 17375
spec 264 11869 2123
spec 17376 17244 17377
spec 17363 15013 17378
* 11869 17
= 17380 17244
spec 17351 17 2123
mp 17381 17382 2123
intro 17383
mp 17353 17379 17384
subst 17338 17339 17245 17348 17385
subst 17330 142 1 17331 17386
mp 17281 2123 17387
intro 17388
mp 17276 17323 17389
intro 17390
dne 17391
subst 17243 17245 17249 17275 17392
intro 17393
gen 17394
mp 17235 17238 17395
intro 17396
mp 17225 2123 17397
intro 17398
gen 17399
mp 17139 2123 17400
intro 17401
dne 17402
mp 17209 2123 17403
intro 17404
gen 17405
mp 17142 17198 17406
intro 17407
dne 17408
mp 17135 2123 17409
intro 17410
gen 17411
mp 17067 17124 17412
intro 17413
dne 17414
intro 17415
intro 17416
gen 17417
mp 17082 17120 17418
mp 17070 17074 17419
intro 17420
intro 17421
gen 17422
gen 17423
mp 458 17063 17424
intro 17425
s 163
* 17 17427
+ 17428 5
* 127 17429
s 17430
= 17431 1
* 5 3586
* 1 17433
+ 4840 4990
+ 17434 17435
+ 51 17436
s 363
* 17438 17427
= 1 17439
= 17439 1
+ 51 4990
+ 51 4840
* 17442 17443
+ 51 4681
+ 51 4842
* 17445 17446
= 17447 1
+ 17434 4990
+ 17443 17449
* 5 16149
+ 17451 4681
+ 17446 17452
= 17453 1
+ 4840 17449
+ 51 17455
+ 4842 17452
+ 51 17457
= 17458 231
+ 17451 1
+ 4842 17460
+ 4842 1
+ 17451 17462
= 17461 17463
+ 10900 8
+ 10900 1
+ 5 17466
= 17465 17467
all 17468
spec 34 4840 2123
spec 17469 17434 17470
spec 17464 4990 17471
refl 17456
law 17473
subst 17459 17455 17436 17472 17474
+ 17446 1
+ 51 17462
= 17476 17477
spec 2622 4840 2623
spec 17478 17449 17479
subst 17454 17456 17437 17475 17480
* 51 17443
* 4990 17443
+ 17482 17483
* 51 17446
* 4681 17446
+ 17485 17486
= 17487 1
+ 17443 17483
+ 17446 17486
= 17490 17476
= 17486 1
+ 4990 17434
+ 4681 1
+ 1 4681
= 17494 17495
spec 15 4990 2123
spec 17496 17434 17497
* 4990 4840
+ 16449 17499
* 4681 51
* 4681 4842
+ 17501 17502
= 17503 1
+ 4990 17499
+ 4681 17502
= 17506 17494
= 17502 1
* 1 3586
* 5 17509
* 5 1109
* 17 17511
= 17512 1
* 64 3586
spec 16458 3586 16459
* 59 3586
* 69 1109
* 1 1109
= 17517 17518
= 70 4840
spec 66 5 2123
spec 17520 1 17521
refl 17516
law 17523
subst 17519 59 64 17522 17524
= 1 17517
spec 4995 1 4996
spec 84 3586 17527
subst 17526 17516 17510 17528 17524
subst 17513 17516 17514 17525 17529
subst 17513 17514 17434 17515 17530
* 17 4840
* 5 17532
* 127 4842
* 17 17534
= 17535 70
= 17534 1
* 4840 17
spec 4910 17 4911
* 70 17
* 163 127
= 17541 906
refl 17540
law 17543
subst 17542 70 4840 4888 17544
= 1 17541
spec 4922 17 4928
subst 17546 17540 17532 17547 17544
subst 17537 17540 17538 17545 17548
subst 17537 17538 17509 17539 17549
refl 17533
law 17551
subst 17536 17532 17509 17550 17552
spec 4994 4840 4997
subst 17508 17533 17510 17553 17554
subst 17508 17510 17434 17531 17555
refl 17505
law 17557
subst 17507 17499 17434 17556 17558
+ 1 17502
= 17503 17560
spec 53 4990 2123
refl 17500
law 17563
subst 17561 16449 4990 17562 17564
subst 17504 17505 17493 17559 17565
* 4681 231
+ 17501 4992
= 17567 17568
* 1761 8
* 1761 5
+ 17571 16387
= 17570 17572
all 17573
spec 74 4990 2123
spec 17574 51 17575
spec 17569 4840 17576
subst 17492 17500 17493 17566 17577
subst 17492 17493 17449 17498 17578
refl 17489
law 17580
subst 17491 17483 17449 17579 17581
+ 1 17486
= 17487 17583
= 17485 1
* 51 4840
+ 2692 17586
* 51 4842
+ 2692 17588
= 17589 1
+ 51 17586
+ 51 17588
= 17592 231
spec 56 4840 2123
refl 17591
law 17595
subst 17593 17586 4840 17594 17596
+ 1 17588
= 17589 17598
refl 17587
law 17600
subst 17599 2692 51 2697 17601
subst 17590 17591 17443 17597 17602
spec 2709 4840 2715
subst 17585 17587 17443 17603 17604
refl 17484
law 17606
subst 17584 17482 17443 17605 17607
subst 17488 17489 17450 17582 17608
* 17445 1
+ 55 4992
= 17610 17611
spec 2733 4990 2734
spec 17612 17443 17613
subst 17448 17484 17450 17609 17614
subst 17448 17450 17437 17481 17615
* 17442 417
* 17445 17427
= 17618 17610
= 17427 1
+ 4840 51
+ 1 4842
= 17462 17622
spec 15 4840 2123
spec 17623 51 17624
s 4840
+ 4842 51
= 1 17627
= 17627 1
+ 4840 0
s 17630
+ 4842 0
s 17632
= 17633 208
add0 4840
law 17635
refl 17631
law 17637
subst 17634 17630 4840 17636 17638
addS 4840 0
law 17640
subst 17629 17631 17626 17639 17641
refl 17621
law 17643
subst 17628 17621 17626 17642 17644
= 17427 208
refl 417
law 17647
subst 17646 70 4840 4888 17648
subst 17620 17626 17621 17645 17649
subst 17620 17621 17443 17625 17650
refl 17617
law 17652
subst 17619 417 17443 17651 17653
* 1 17427
= 17439 17655
= 17438 1
+ 4990 51
spec 17496 51 17497
s 4990
+ 4681 51
= 1 17661
= 17661 1
+ 4990 0
s 17664
+ 4681 0
s 17666
= 17667 208
add0 4990
law 17669
refl 17665
law 17671
subst 17668 17664 4990 17670 17672
addS 4990 0
law 17674
subst 17663 17665 17660 17673 17675
refl 17658
law 17677
subst 17662 17658 17660 17676 17678
= 17438 208
refl 422
law 17681
subst 17680 69 4990 5002 17682
subst 17657 17660 17658 17679 17683
subst 17657 17658 17442 17659 17684
refl 423
law 17686
subst 17656 422 17442 17685 17687
subst 17441 17617 17444 17654 17688
subst 17441 17444 17437 17616 17689
subst 17440 423 17437 17690 17687
+ 17436 51
+ 4842 4681
+ 17451 17693
+ 17694 51
= 17695 1
+ 51 17435
+ 17434 17697
+ 17451 231
+ 51 17460
= 17699 17700
* 17 16170
+ 17702 8
+ 17702 1
+ 5 17704
= 17703 17705
all 17706
spec 34 17434 2123
spec 17707 51 17708
spec 17701 17435 17709
+ 17435 51
+ 17434 17711
+ 17693 51
+ 17451 17713
= 17714 17460
= 17713 1
+ 4840 17442
+ 4842 231
= 17718 17477
spec 17469 51 17470
spec 17719 4990 17720
+ 4840 17658
+ 4842 17661
= 17723 17462
refl 17722
law 17725
subst 17724 17658 17442 17659 17726
+ 17693 1
+ 4842 17494
= 17728 17729
+ 10900 5
+ 17731 1
= 17732 17465
all 17733
spec 23 4840 2123
spec 17734 4990 17735
spec 17730 51 17736
subst 17716 17722 17717 17727 17737
subst 17716 17717 17697 17721 17738
refl 17712
law 17740
subst 17715 17711 17697 17739 17741
+ 17694 1
+ 17451 17728
= 17743 17744
+ 17702 5
+ 17746 1
= 17747 17703
all 17748
spec 23 17434 2123
spec 17749 17435 17750
spec 17745 51 17751
subst 17696 17712 17698 17742 17752
subst 17696 17698 17437 17710 17753
s 17436
= 1 17695
+ 17436 0
s 17757
+ 17694 0
s 17759
= 17760 208
add0 17436
law 17762
refl 17758
law 17764
subst 17761 17757 17436 17763 17765
addS 17436 0
law 17767
subst 17696 17758 17755 17766 17768
refl 17692
law 17770
subst 17756 17692 17755 17769 17771
= 17431 208
= 17430 1
* 1 4990
+ 17775 5
+ 1 17776
* 17 17777
* 5 4681
+ 17779 17
+ 5 17780
* 127 17781
= 17782 1
* 17 17776
+ 70 17784
* 127 17780
+ 163 17786
= 17787 1
+ 4840 17784
+ 4842 17786
= 17790 17462
= 17786 1
* 17 17775
+ 17793 69
* 127 17779
+ 17795 363
= 17796 1
+ 17434 69
+ 17451 363
= 17799 17460
refl 17798
law 17801
subst 17800 69 4990 5002 17802
+ 1 363
= 17796 17804
= 17795 1
* 17 4990
* 1 17807
* 5 16837
= 17809 59
= 16837 1
* 4990 17
spec 4994 17 4997
* 69 17
= 16843 906
refl 17814
law 17816
subst 17815 69 4990 5002 17817
= 1 16843
spec 5009 17 5010
subst 17819 17814 17807 17820 17817
subst 17811 17814 17812 17818 17821
subst 17811 17812 17433 17813 17822
refl 17808
law 17824
subst 17810 17807 17433 17823 17825
* 4840 4990
spec 4910 4990 4911
* 70 4990
* 163 4681
= 17830 16148
refl 17829
law 17832
subst 17831 70 4840 4888 17833
= 1 17830
spec 4922 4990 4928
subst 17835 17829 17793 17836 17833
subst 17806 17829 17827 17834 17837
subst 17806 17827 17808 17828 17838
subst 17806 17808 17434 17826 17839
refl 17794
law 17841
subst 17805 17793 17434 17840 17842
subst 17797 17798 17449 17803 17843
+ 17779 1
* 127 17845
+ 17795 253
= 17846 17847
spec 16360 17775 16361
spec 17848 5 17849
subst 17792 17794 17449 17844 17850
refl 17789
law 17852
subst 17791 17784 17449 17851 17853
+ 1 17786
= 17787 17855
refl 17785
law 17857
subst 17856 70 4840 4888 17858
subst 17788 17789 17455 17854 17859
spec 16360 1 16361
spec 15575 17776 17861
subst 17783 17785 17455 17860 17862
subst 17783 17455 17436 17472 17863
= 17430 253
= 17429 1
+ 17776 1
+ 17780 5
= 17868 1
+ 17775 13
+ 17779 8
+ 5 17845
= 17871 17872
* 17 1761
+ 17874 8
+ 17874 1
+ 5 17876
= 17875 17877
all 17878
spec 34 17775 2123
spec 17879 1 17880
spec 17873 5 17881
+ 17775 8
+ 17779 18
= 17884 17845
refl 17883
law 17886
subst 17885 8 13 3124 17887
+ 17780 1
+ 17779 25
= 17889 17890
+ 17874 5
+ 17892 1
= 17893 17875
all 17894
spec 23 17775 2123
spec 17895 5 17896
spec 17891 1 17897
subst 17869 17883 17870 17888 17898
subst 17869 17870 17777 17882 17899
= 17429 13
= 17428 1
* 5 17443
* 17 17446
= 17904 1
+ 5 17775
spec 3122 17775 3123
* 5 4840
+ 3812 17908
* 17 4842
+ 15562 17910
= 17911 1
+ 5 17908
+ 17 17910
= 17914 25
= 17910 1
* 64 17
spec 16458 17 16459
* 59 17
* 69 127
= 17920 906
refl 17919
law 17922
subst 17921 59 64 17522 17923
= 1 17920
spec 84 17 17527
subst 17925 17919 17908 17926 17923
subst 17916 17919 17917 17924 17927
subst 17916 17917 17775 17918 17928
refl 17913
law 17930
subst 17915 17908 17775 17929 17931
+ 1 17910
= 17911 17933
refl 17909
law 17935
subst 17934 3812 5 15585 17936
subst 17912 17913 17906 17932 17937
spec 15592 4840 15593
subst 17905 17909 17906 17938 17939
subst 17905 17906 17776 17907 17940
= 17428 70
refl 418
law 17943
subst 17942 417 17443 17651 17944
subst 17902 17903 17776 17941 17945
refl 419
law 17947
subst 17901 418 17776 17946 17948
subst 17866 17867 17777 17900 17949
refl 420
law 17951
subst 17865 419 17777 17950 17952
subst 17774 17778 17436 17864 17953
refl 421
law 17955
subst 17773 420 17436 17954 17956
subst 17432 17755 17692 17772 17957
subst 17432 17692 17437 17754 17958
subst 17432 17437 423 17691 17959
gen 17960
gen 17961
gen 17962
mp 427 17426 17963
intro 17964
* 11210 5
* 11869 1
s 17967
= 17966 17968
imp 17969 89
all 17970
imp 17971 89
imp 17972 89
all 17973
imp 17974 89
= 58 379
imp 17976 89
all 17977
spec 13673 208 2123
spec 235 1 2123
mp 235 17979 17980
= 128 142
imp 17982 89
all 17983
imp 17984 89
spec 8266 127 8272
+ 208 5
= 17987 17
spec 436 5 2123
+ 6 17
= 17990 1
+ 51 13
+ 183 5
= 1 17993
= 17993 1
+ 2280 5
= 17996 1
+ 51 18
= 17998 231
refl 2620
law 18000
subst 17999 8 13 3124 18001
spec 5801 1 5802
subst 17997 2620 17992 18002 18003
= 17993 13
refl 7
law 18006
subst 18005 6 2079 5863 18007
subst 17995 2619 17992 18004 18008
subst 17994 7 17992 18009 18007
+ 231 5
spec 2622 1 2623
spec 2621 5 18012
= 17990 42
refl 17987
law 18015
subst 18014 208 231 3846 18016
subst 17991 18011 17992 18013 18017
subst 17991 17992 7 18010 18018
subst 17991 7 17 2123 18019
mp 17988 17989 18020
intro 18021
mp 438 17986 18022
mp 17985 18023 2123
mp 1161 17981 18024
* 13819 5
s 17349
= 18026 18027
imp 18028 89
all 18029
imp 18030 89
imp 18031 89
all 18032
imp 18033 89
* 11210 1
* 11209 11209
* 11209 18036
s 18037
= 18035 18038
imp 18039 89
all 18040
= 231 11209
imp 18042 89
all 18043
imp 18044 89
spec 361 395 2123
= 231 583
imp 18047 89
all 18048
imp 18049 89
imp 244 18050
imp 6505 18051
spec 251 183 2123
spec 18052 379 18053
mp 6501 18054 15128
mp 2811 18055 2123
mp 18045 18046 18056
* 578 705
s 18058
* 18059 5
s 17334
= 18060 18061
imp 18062 89
all 18063
imp 18064 89
imp 18065 89
all 18066
imp 18067 89
* 576 17
* 576 13818
* 18069 18070
+ 18071 5
* 13819 18072
= 18073 18027
imp 18074 89
all 18075
imp 18076 89
* 298 11209
* 2231 18078
+ 18079 1
spec 18066 18080 2123
* 11210 18080
* 11869 18079
s 18083
= 18082 18084
spec 18075 18079 2123
= 18073 1
* 11210 18079
+ 18088 18035
* 13819 18071
+ 18090 18026
= 18091 1
+ 18088 18038
* 13818 13818
* 13818 18094
s 18095
+ 18090 18096
= 18097 1
* 528 18079
s 18099
+ 18088 18100
* 11782 18071
s 18102
+ 18090 18103
= 18104 1
+ 11210 528
* 18106 18079
s 18107
+ 13819 11782
* 18109 18071
s 18110
* 1 18071
s 18112
= 18111 18113
= 1 11898
= 11898 1
+ 298 183
* 18117 527
s 18118
+ 576 298
* 18120 534
s 18121
= 18122 1
+ 11209 528
s 18124
= 1 18109
+ 13819 1
+ 13818 1
s 18128
= 18127 18129
spec 11 11209 2123
spec 18130 528 18131
refl 18106
law 18133
subst 18126 18106 18125 18132 18134
= 18122 208
* 18120 1
+ 586 303
= 18137 18138
+ 578 5
* 18140 1
+ 14405 59
= 18141 18142
all 18143
spec 80 298 2123
spec 18144 183 18145
spec 18139 527 18146
refl 18119
law 18148
subst 18136 18118 18124 18147 18149
subst 18123 18125 18106 18135 18150
s 4848
= 11898 18152
+ 298 17
s 18154
= 1 18120
addS 298 17
law 18157
refl 18117
law 18159
subst 18156 18117 18155 18158 18160
= 578 208
+ 576 127
= 1 18163
refl 18154
law 18165
subst 18164 18154 142 2123 18166
refl 576
law 18168
subst 18162 142 18154 18167 18169
subst 15721 18155 18117 18161 18170
refl 11869
law 18172
subst 18153 576 18117 18171 18173
subst 18116 18119 18106 18151 18174
subst 18115 11869 18106 18175 18173
refl 18108
law 18177
subst 18114 18106 11869 18176 18178
+ 18088 18099
s 18180
+ 18090 18102
s 18182
= 18183 208
= 1 18110
* 18109 1
* 13819 1
* 11782 1
+ 18187 18188
= 18186 18189
+ 18059 5
* 18191 1
* 18059 1
+ 18193 59
= 18192 18194
all 18195
spec 80 11210 2123
spec 18196 528 18197
spec 18190 18079 18198
refl 18107
law 18200
subst 18185 18107 18180 18199 18201
refl 18181
law 18203
subst 18184 18180 18107 18202 18204
addS 18088 18099
law 18206
subst 18105 18181 18108 18205 18207
subst 18105 18108 18084 18179 18208
+ 18090 208
= 18097 18210
= 1 18102
= 18102 1
* 183 2231
* 527 18078
* 18214 18215
* 534 18070
* 1 18217
= 18218 18095
* 298 18069
= 1 18220
= 18220 1
* 298 9465
* 298 17
* 576 18224
= 18225 586
refl 18223
law 18227
subst 18226 9465 527 2123 18228
+ 17779 4842
+ 4990 18230
+ 5 18231
= 1 18225
= 18225 1
+ 5 4990
* 16302 18235
* 15698 16151
= 18237 1
+ 18235 18230
+ 16151 1
+ 17 17494
= 18240 18241
spec 5894 4990 5895
spec 18242 18230 18243
* 51 18235
* 127 18235
+ 18245 18246
* 51 16151
* 142 16151
+ 18248 18249
= 18250 1
+ 18235 18246
+ 16151 18249
= 18253 18240
= 18249 1
+ 4842 17779
+ 1 10900
= 17466 18257
spec 15 4842 2123
spec 18258 17779 18259
* 127 4990
+ 163 18261
* 142 4681
+ 161 18263
= 18264 1
+ 4842 18261
+ 10900 18263
= 18267 17466
= 18263 1
* 5 363
* 17 1338
= 18271 70
refl 18270
law 18273
subst 18272 363 4681 16544 18274
* 4842 17
* 10900 1
* 17 1312
= 18277 18278
spec 4995 127 4996
spec 18279 17 18280
* 163 17
* 161 127
= 18283 906
refl 18282
law 18285
subst 18284 163 4842 16878 18286
= 1 18283
* 161 1
* 142 70
= 18289 18290
spec 16853 5 16854
spec 18291 17 18292
subst 18288 18282 18261 18293 18286
subst 18269 18282 18276 18287 18294
subst 18269 18276 18270 18281 18295
subst 18269 18270 17779 18275 18296
refl 18266
law 18298
subst 18268 18261 17779 18297 18299
+ 1 18263
= 18264 18301
refl 18262
law 18303
subst 18302 163 4842 16878 18304
subst 18265 18266 18256 18300 18305
* 142 25
+ 161 1312
= 18307 18308
* 379 8
+ 1396 1399
= 18310 18311
all 18312
spec 74 127 2123
spec 18313 5 18314
spec 18309 4990 18315
subst 18255 18262 18256 18306 18316
subst 18255 18256 18230 18260 18317
refl 18252
law 18319
subst 18254 18246 18230 18318 18320
+ 1 18249
= 18250 18322
= 18248 1
* 51 4990
+ 734 18325
+ 3113 16924
= 18327 1
+ 5 18325
+ 17 16924
= 18330 25
spec 56 4990 2123
refl 18329
law 18333
subst 18331 18325 4990 18332 18334
+ 1 16924
= 18327 18336
refl 18326
law 18338
subst 18337 734 5 3117 18339
subst 18328 18329 18235 18335 18340
spec 16944 4990 16945
subst 18324 18326 18235 18341 18342
refl 18247
law 18344
subst 18323 18245 18235 18343 18345
subst 18251 18252 18239 18321 18346
spec 17034 18235 17035
subst 18238 18247 18239 18347 18348
subst 18238 18239 18232 18244 18349
* 16302 9465
* 15698 18224
= 18352 17032
= 18224 1
* 2280 5
* 16302 17
= 18356 1
+ 734 69
+ 3113 363
= 18359 1
+ 5 69
+ 17 363
= 18362 25
refl 18361
law 18364
subst 18363 69 4990 5002 18365
= 18359 17804
refl 18358
law 18368
subst 18367 734 5 3117 18369
subst 18360 18361 18235 18366 18370
= 17014 17017
spec 2733 17 2734
spec 18372 5 18373
subst 18357 18358 18235 18371 18374
= 18224 4840
= 298 1
spec 7848 51 7849
= 1 16503
= 16503 1
= 16507 208
refl 5852
law 18382
subst 18381 5851 17 7649 18383
addS 17 0
law 18385
subst 18380 5852 183 18384 18386
refl 5848
law 18388
subst 18379 5848 183 18387 18389
subst 18377 5848 2280 18378 18390
refl 9465
law 18392
subst 18376 183 2280 18391 18393
subst 18354 18355 18235 18375 18394
refl 18351
law 18396
subst 18353 9465 18235 18395 18397
* 1 18224
= 18225 18399
subst 18400 298 16302 16518 18228
subst 18234 18351 18236 18398 18401
subst 18234 18236 18232 18350 18402
subst 18233 18223 18232 18403 18228
+ 5 4842
* 2280 18405
+ 17 10900
* 16302 18407
= 18408 1
+ 4990 17779
+ 18405 18410
+ 4681 17874
+ 18407 18412
= 18413 1
+ 4842 18410
+ 5 18415
+ 10900 18412
+ 17 18417
= 18418 25
= 18417 1
+ 4990 18256
+ 10900 17874
+ 4681 18422
= 18423 17494
refl 18421
law 18425
subst 18424 18256 18230 18260 18426
+ 10900 17494
+ 4681 17466
= 18428 18429
+ 1004 8
+ 1004 1
+ 5 18432
= 18431 18433
all 18434
spec 34 4842 2123
spec 18435 4990 18436
spec 18430 17779 18437
subst 18420 18421 18231 18427 18438
refl 18416
law 18440
subst 18419 18415 18231 18439 18441
+ 18407 1
+ 17 17466
= 18443 18444
spec 5894 4842 5895
spec 18445 18410 18446
subst 18414 18416 18232 18442 18447
* 51 18405
* 17 18405
+ 18449 18450
* 51 18407
* 127 18407
+ 18452 18453
= 18454 1
+ 18405 18450
+ 18407 18453
= 18457 18443
= 18453 1
+ 69 17910
* 127 10900
+ 363 18461
= 18462 1
+ 4990 17910
+ 4681 18461
= 18465 17494
= 18461 1
* 4990 127
spec 4994 127 4997
* 363 142
= 18470 9749
refl 17920
law 18472
subst 18471 69 4990 5002 18473
= 1 18470
spec 5009 127 5010
subst 18475 17920 17910 18476 18473
subst 18467 17920 18468 18474 18477
subst 18467 18468 17779 18469 18478
refl 18464
law 18480
subst 18466 17910 17779 18479 18481
+ 1 18461
= 18462 18483
refl 18460
law 18485
subst 18484 69 4990 5002 18486
subst 18463 18464 18410 18482 18487
* 127 25
+ 363 253
= 18489 18490
spec 16360 5 16361
spec 18491 4842 18492
subst 18459 18460 18410 18488 18493
refl 18456
law 18495
subst 18458 18450 18410 18494 18496
+ 1 18453
= 18454 18498
= 18452 1
+ 734 17588
* 51 10900
+ 3113 18502
= 18503 1
+ 5 17588
+ 17 18502
= 18506 25
spec 56 4842 2123
refl 18505
law 18509
subst 18507 17588 4842 18508 18510
+ 1 18502
= 18503 18512
refl 18501
law 18514
subst 18513 734 5 3117 18515
subst 18504 18505 18405 18511 18516
spec 16944 4842 16945
subst 18500 18501 18405 18517 18518
refl 18451
law 18520
subst 18499 18449 18405 18519 18521
subst 18455 18456 18411 18497 18522
spec 18372 18405 18373
subst 18409 18451 18411 18523 18524
subst 18409 18411 18232 18448 18525
* 2280 2231
* 16302 18069
= 18528 17014
= 18069 1
* 16302 5
* 15698 17
= 18532 1
+ 734 163
+ 3113 161
= 18535 1
+ 5 163
+ 17 161
= 18538 25
refl 18537
law 18540
subst 18539 163 4842 16878 18541
+ 1 161
= 18535 18543
refl 18534
law 18545
subst 18544 734 5 3117 18546
subst 18536 18537 18405 18542 18547
spec 17034 5 17035
subst 18533 18534 18405 18548 18549
= 18069 4840
refl 2231
law 18552
subst 18551 298 16302 16518 18553
subst 18530 18531 18405 18550 18554
refl 18527
law 18556
subst 18529 2231 18405 18555 18557
* 1 18069
= 18220 18559
refl 18214
law 18561
subst 18560 183 2280 18391 18562
subst 18222 18527 18406 18558 18563
subst 18222 18406 18232 18526 18564
subst 18222 18232 18223 18404 18565
subst 18222 18223 11209 18229 18566
subst 18221 18214 11209 18567 18562
* 13818 1
= 18569 18095
= 1 18217
= 18217 1
* 527 298
* 18573 11209
* 534 576
* 18575 13818
* 1 13818
= 18576 18577
spec 4849 298 4850
refl 18574
law 18580
subst 18578 18573 11209 18579 18581
= 1 18576
* 18575 1
* 534 586
= 18584 18585
spec 4877 298 4878
spec 18586 11209 18587
subst 18583 18574 18215 18588 18581
subst 18572 18574 18036 18582 18589
refl 18215
law 18591
subst 18571 18215 18036 18590 18592
refl 18037
law 18594
subst 18570 18036 18215 18593 18595
subst 18219 11209 18214 18568 18596
* 18069 1
* 11782 18598
* 18220 2030
= 18599 18600
* 11828 59
* 583 2054
= 18602 18603
all 18604
* 12557 59
* 879 70
= 18606 18607
all 18608
all 18609
spec 369 183 2123
spec 18610 527 18611
spec 18605 2231 18612
spec 18601 18078 18613
subst 18213 18216 18037 18597 18614
refl 18099
law 18616
subst 18212 18099 18037 18615 18617
refl 18093
law 18619
subst 18211 18037 18099 18618 18620
subst 18098 18101 18084 18209 18621
+ 18090 1
= 18091 18623
refl 18089
law 18625
subst 18624 18035 18038 2123 18626
subst 18092 18093 18084 18622 18627
+ 18071 1
* 13819 18629
+ 18090 18187
= 18630 18631
* 18059 8
+ 18060 18193
= 18633 18634
all 18635
spec 74 11210 2123
spec 18636 18079 18637
spec 18632 1 18638
subst 18087 18089 18084 18628 18639
mp 18085 18086 18640
intro 18641
mp 18077 18081 18642
intro 18643
mp 18068 2123 18644
intro 18645
gen 18646
mp 18041 18057 18647
intro 18648
dne 18649
mp 18034 2123 18650
intro 18651
gen 18652
mp 17978 18025 18653
intro 18654
dne 18655
mp 17975 2123 18656
intro 18657
gen 18658
mp 393 2123 18659
intro 18660
dne 18661
intro 18662
intro 18663
intro 18664
intro 18665
gen 18666
gen 18667
gen 18668
gen 18669
mp 416 17965 18670
intro 18671
* 1338 69
= 18673 1
* 127 83
* 127 69
* 142 18676
= 18677 1
* 127 16457
* 161 163
= 1 18680
spec 18291 70 18292
refl 365
law 18683
subst 18681 365 18679 18682 18684
= 18677 1312
= 18676 1
* 17 163
= 1 18688
= 18688 1
= 18688 70
refl 16457
law 18692
subst 18691 70 4840 4888 18693
subst 18690 17908 17775 17929 18694
subst 18689 16457 17775 18695 18693
* 17 64
= 18261 1
* 1 69
= 18270 59
refl 18699
law 18701
subst 18700 69 4990 5002 18702
* 4840 5
spec 4910 5 4911
* 70 5
= 18282 4840
refl 18706
law 18708
subst 18707 70 4840 4888 18709
= 1 18282
spec 4922 5 4928
subst 18711 18706 18697 18712 18709
subst 18698 18706 18704 18710 18713
subst 18698 18704 18699 18705 18714
subst 18698 18699 17775 18703 18715
= 18676 253
refl 83
law 18718
subst 18717 59 64 17522 18719
subst 18687 18697 17775 18716 18720
subst 18687 17775 16457 18696 18721
refl 18675
law 18723
subst 18686 83 16457 18722 18724
subst 18678 18679 365 18685 18725
spec 16852 59 16855
subst 18674 18675 365 18726 18727
gen 18728
gen 18729
gen 18730
gen 18731
mp 370 18672 18732
intro 18733
* 17 3586
s 18735
= 9468 18736
imp 18737 89
all 18738
imp 18739 89
s 59
* 6 18741
= 18742 356
spec 18738 18741 2123
s 64
* 208 18745
* 1 3591
s 18747
= 18746 18748
* 6 5
s 18750
* 11458 18751
= 18752 1
+ 3591 18747
+ 3591 18754
+ 3591 18755
+ 1 18756
+ 1 18757
+ 1 18758
+ 51 18759
+ 51 18760
* 208 208
* 208 18762
s 18763
* 6 6
* 6 18765
s 18766
= 1 18767
= 18767 1
+ 18760 51
+ 354 355
+ 354 18771
+ 354 18772
+ 5 18773
+ 5 18774
+ 5 18775
+ 51 18776
+ 18777 51
= 18778 1
+ 18759 51
+ 51 18780
+ 18776 51
+ 51 18782
= 18783 231
= 18782 1
+ 51 18758
+ 1 18786
spec 3255 18758 3257
+ 18758 51
+ 1 18789
+ 18775 51
+ 5 18791
= 18792 8
= 18791 1
+ 51 18757
+ 1 18795
spec 3255 18757 3257
+ 18757 51
+ 1 18798
+ 18774 51
+ 5 18800
= 18801 8
= 18800 1
+ 51 18756
+ 1 18804
spec 3255 18756 3257
+ 18756 51
+ 1 18807
+ 18773 51
+ 5 18809
= 18810 8
= 18809 1
+ 51 18755
+ 3591 18813
+ 354 231
+ 51 3640
= 18815 18816
spec 3647 51 3648
spec 18817 18755 18818
+ 18755 51
+ 3591 18820
+ 18772 51
+ 354 18822
= 18823 3640
= 18822 1
+ 51 18754
+ 3591 18826
spec 18817 18754 18818
+ 18754 51
+ 3591 18829
+ 18771 51
+ 354 18831
= 18832 3640
= 18831 1
+ 51 18747
+ 3591 18835
spec 18817 18747 18818
+ 18747 51
+ 3591 18838
+ 355 51
+ 354 18840
= 18841 3640
+ 355 1
+ 1 355
= 18843 18844
spec 15 18747 2123
spec 18845 51 18846
refl 18839
law 18848
subst 18842 18838 18835 18847 18849
+ 18771 1
+ 354 18843
= 18851 18852
spec 3922 18747 3923
spec 18853 51 18854
subst 18834 18839 18836 18850 18855
subst 18834 18836 18826 18837 18856
refl 18830
law 18858
subst 18833 18829 18826 18857 18859
+ 18772 1
+ 354 18851
= 18861 18862
spec 3922 18754 3923
spec 18863 51 18864
subst 18825 18830 18827 18860 18865
subst 18825 18827 18813 18828 18866
refl 18821
law 18868
subst 18824 18820 18813 18867 18869
+ 18773 1
+ 354 18861
= 18871 18872
spec 3922 18755 3923
spec 18873 51 18874
subst 18812 18821 18814 18870 18875
subst 18812 18814 18804 18819 18876
refl 18808
law 18878
subst 18811 18807 18804 18877 18879
+ 18774 1
+ 5 18871
= 18881 18882
spec 22 18756 3272
spec 18883 51 18884
subst 18803 18808 18805 18880 18885
subst 18803 18805 18795 18806 18886
refl 18799
law 18888
subst 18802 18798 18795 18887 18889
+ 18775 1
+ 5 18881
= 18891 18892
spec 22 18757 3272
spec 18893 51 18894
subst 18794 18799 18796 18890 18895
subst 18794 18796 18786 18797 18896
refl 18790
law 18898
subst 18793 18789 18786 18897 18899
+ 18776 1
+ 5 18891
= 18901 18902
spec 22 18758 3272
spec 18903 51 18904
subst 18785 18790 18787 18900 18905
subst 18785 18787 18760 18788 18906
refl 18781
law 18908
subst 18784 18780 18760 18907 18909
+ 18777 1
+ 51 18901
= 18911 18912
spec 2622 18759 2623
spec 18913 51 18914
subst 18779 18781 18761 18910 18915
s 18760
= 1 18778
+ 18760 0
s 18919
+ 18777 0
s 18921
= 18922 208
add0 18760
law 18924
refl 18920
law 18926
subst 18923 18919 18760 18925 18927
addS 18760 0
law 18929
subst 18779 18920 18917 18928 18930
refl 18770
law 18932
subst 18918 18770 18917 18931 18933
= 18767 208
= 18766 1
+ 1 3606
+ 51 18937
* 231 18938
+ 5 3608
+ 51 18940
* 2079 18941
= 18942 1
+ 1 18755
+ 18938 18944
+ 5 18772
+ 18941 18946
= 18947 1
+ 18937 18944
+ 51 18949
+ 18940 18946
+ 51 18951
= 18952 231
= 18951 1
+ 3606 18944
+ 1 18955
+ 3608 18946
+ 5 18957
= 18958 8
= 18957 1
+ 3591 18944
+ 1 18961
+ 354 18946
+ 5 18963
= 18964 8
spec 3642 18755 3649
refl 18962
law 18967
subst 18965 18961 18757 18966 18968
spec 3665 18944 3666
subst 18960 18962 18758 18969 18970
refl 18956
law 18972
subst 18959 18955 18758 18971 18973
+ 18940 1
+ 5 3664
= 18975 18976
spec 22 3606 3272
spec 18977 18944 18978
subst 18954 18956 18759 18974 18979
refl 18950
law 18981
subst 18953 18949 18759 18980 18982
+ 18941 1
+ 51 18975
= 18984 18985
spec 2622 18937 2623
spec 18986 18944 18987
subst 18948 18950 18760 18983 18988
* 51 18938
* 1 18938
+ 18990 18991
* 51 18941
* 5 18941
+ 18993 18994
= 18995 1
+ 18938 18991
+ 18941 18994
= 18998 18984
= 18994 1
* 1 18937
+ 52 19001
* 5 18940
+ 3812 19003
= 19004 1
+ 1 19001
+ 5 19003
= 19007 8
= 19003 1
* 1 3606
+ 3591 19010
* 5 3608
+ 354 19012
= 19013 3640
spec 3956 3591 3957
refl 19011
law 19016
subst 19014 19010 18754 19015 19017
spec 3956 3606 3957
subst 19009 19011 18755 19018 19019
refl 19006
law 19021
subst 19008 19001 18755 19020 19022
+ 1 19003
= 19004 19024
refl 19002
law 19026
subst 19025 52 1 3816 19027
subst 19005 19006 18944 19023 19028
spec 3822 18937 3824
subst 19000 19002 18944 19029 19030
refl 18997
law 19032
subst 18999 18991 18944 19031 19033
+ 1 18994
= 18995 19035
= 18993 1
* 51 18937
+ 2692 19038
* 51 18940
+ 2692 19040
= 19041 1
+ 51 19038
+ 51 19040
= 19044 231
= 19040 1
+ 55 3669
+ 734 3672
= 19048 1
+ 1 3669
+ 5 3672
= 19051 8
refl 19050
law 19053
subst 19052 3669 3606 3759 19054
= 19048 3763
refl 19047
law 19057
subst 19056 55 1 3126 19058
subst 19049 19050 18937 19055 19059
spec 2712 3606 3757
subst 19046 19047 18937 19060 19061
refl 19043
law 19063
subst 19045 19038 18937 19062 19064
+ 1 19040
= 19041 19066
refl 19039
law 19068
subst 19067 2692 51 2697 19069
subst 19042 19043 18938 19065 19070
spec 2709 18937 2715
subst 19037 19039 18938 19071 19072
refl 18992
law 19074
subst 19036 18990 18938 19073 19075
subst 18996 18997 18945 19034 19076
spec 2733 1 2734
spec 2732 18938 19078
subst 18943 18992 18945 19077 19079
subst 18943 18945 18760 18989 19080
* 231 18762
* 2079 18765
= 19083 2730
= 18765 1
* 231 231
* 2079 2079
= 19087 1
+ 231 3606
spec 2621 3606 18012
+ 2707 3808
+ 5805 3809
= 19092 1
+ 231 3808
+ 2079 3809
= 19095 2619
refl 19094
law 19097
subst 19096 3808 3606 3826 19098
+ 1 3809
= 19092 19100
= 5805 1
= 5814 1
= 5817 231
refl 1910
law 19105
subst 19104 55 1 3126 19106
= 5814 3109
refl 2708
law 19109
subst 19108 2692 51 2697 19110
subst 19103 1910 231 19107 19111
spec 2709 1 2715
subst 19102 2708 231 19112 19113
refl 19091
law 19115
subst 19101 2707 231 19114 19116
subst 19093 19094 19089 19099 19117
spec 2732 231 19078
subst 19088 19091 19089 19118 19119
subst 19088 19089 18938 19090 19120
* 231 208
* 2079 6
= 19123 2730
refl 19122
law 19125
subst 19124 208 231 3846 19126
* 1 6
= 18765 19128
refl 18762
law 19130
subst 19129 208 231 3846 19131
subst 19085 19122 19086 19127 19132
subst 19085 19086 18938 19121 19133
refl 19082
law 19135
subst 19084 18762 18938 19134 19136
* 1 18765
= 18766 19138
refl 18763
law 19140
subst 19139 208 231 3846 19141
subst 18936 19082 18939 19137 19142
subst 18936 18939 18760 19081 19143
refl 18764
law 19145
subst 18935 18763 18760 19144 19146
subst 18769 18917 18770 18934 19147
subst 18769 18770 18761 18916 19148
subst 18768 18764 18761 19149 19146
+ 51 3606
* 2617 19151
+ 51 2079
+ 51 3608
* 19153 19154
= 19155 1
+ 1 18944
+ 51 19157
+ 19151 19158
+ 5 18946
+ 51 19160
+ 19154 19161
= 19162 1
+ 3606 19158
+ 51 19164
+ 3608 19161
+ 51 19166
= 19167 231
= 19166 1
+ 3591 19158
+ 1 19170
+ 354 19161
+ 5 19172
= 19173 8
= 19172 1
+ 3591 19157
+ 51 19176
+ 354 19160
+ 51 19178
= 19179 231
= 19178 1
spec 3642 18944 3649
subst 19181 18962 18758 18969 19182
refl 19177
law 19184
subst 19180 19176 18758 19183 19185
spec 18817 19157 18818
subst 19175 19177 18786 19186 19187
refl 19171
law 19189
subst 19174 19170 18786 19188 19190
spec 3665 19158 3666
subst 19169 19171 18787 19191 19192
subst 19169 18787 18760 18788 19193
refl 19165
law 19195
subst 19168 19164 18760 19194 19196
+ 19154 1
+ 51 3664
= 19198 19199
spec 2622 3606 2623
spec 19200 19158 19201
subst 19163 19165 18761 19197 19202
* 51 19151
* 231 19151
+ 19204 19205
* 51 19154
* 2079 19154
+ 19207 19208
= 19209 1
+ 19151 19205
+ 19154 19208
= 19212 19198
= 19208 1
+ 1 18754
+ 19151 19215
+ 5 18771
+ 19154 19217
= 19218 1
+ 3606 19215
+ 51 19220
+ 3608 19217
+ 51 19222
= 19223 231
= 19222 1
+ 3591 19215
+ 1 19226
+ 354 19217
+ 5 19228
= 19229 8
spec 3642 18754 3649
refl 19227
law 19232
subst 19230 19226 18944 19231 19233
spec 3665 19215 3666
subst 19225 19227 19157 19234 19235
refl 19221
law 19237
subst 19224 19220 19157 19236 19238
spec 19200 19215 19201
subst 19219 19221 19158 19239 19240
* 1 19151
+ 19204 19242
* 5 19154
+ 19207 19244
= 19245 1
+ 19151 19242
+ 19154 19244
= 19248 19198
= 19244 1
+ 52 19010
+ 3812 19012
= 19252 1
+ 1 19010
+ 5 19012
= 19255 8
refl 19254
law 19257
subst 19256 19010 18754 19015 19258
+ 1 19012
= 19252 19260
refl 19251
law 19262
subst 19261 52 1 3816 19263
subst 19253 19254 19215 19259 19264
spec 3822 3606 3824
subst 19250 19251 19215 19265 19266
refl 19247
law 19268
subst 19249 19242 19215 19267 19269
+ 1 19244
= 19245 19271
= 19207 1
+ 2692 3669
+ 2692 3672
= 19275 1
+ 51 3669
+ 51 3672
= 19278 231
refl 19277
law 19280
subst 19279 3669 3606 3759 19281
= 19275 3763
refl 19274
law 19284
subst 19283 2692 51 2697 19285
subst 19276 19277 19151 19282 19286
spec 2709 3606 2715
subst 19273 19274 19151 19287 19288
refl 19243
law 19290
subst 19272 19204 19151 19289 19291
subst 19246 19247 19216 19270 19292
spec 2732 19151 19078
subst 19214 19243 19216 19293 19294
subst 19214 19216 19158 19241 19295
refl 19211
law 19297
subst 19213 19205 19158 19296 19298
+ 1 19208
= 19209 19300
refl 19206
law 19302
subst 19301 19204 19151 19289 19303
subst 19210 19211 19159 19299 19304
* 19153 1
+ 55 2730
= 19306 19307
spec 2733 231 2734
spec 19308 19151 19309
subst 19156 19206 19159 19305 19310
subst 19156 19159 18761 19203 19311
* 208 1
s 19313
* 2617 19314
* 19153 18751
= 19316 19306
= 18751 1
+ 3606 51
+ 3608 51
= 19320 1
+ 51 3591
+ 1 19322
spec 3255 3591 3257
+ 3591 51
+ 1 19325
+ 354 51
+ 5 19327
= 19328 8
= 3640 3814
spec 15 3591 2123
spec 19330 51 19331
refl 19326
law 19333
subst 19329 19325 19322 19332 19334
spec 3665 51 3666
subst 19321 19326 19323 19335 19336
subst 19321 19323 19151 19324 19337
s 3606
= 1 19320
+ 3606 0
s 19341
+ 3608 0
s 19343
= 19344 208
add0 3606
law 19346
refl 19342
law 19348
subst 19345 19341 3606 19347 19349
addS 3606 0
law 19351
subst 19321 19342 19339 19350 19352
refl 19319
law 19354
subst 19340 19319 19339 19353 19355
= 18751 208
= 18750 1
* 231 1
* 2079 5
= 19360 1
+ 55 3591
+ 734 354
= 19363 3814
refl 19362
law 19365
subst 19364 55 1 3126 19366
spec 2732 1 19078
subst 19361 19362 3606 19367 19368
= 18750 64
refl 19313
law 19371
subst 19370 208 231 3846 19372
subst 19358 19359 3606 19369 19373
refl 19314
law 19375
subst 19357 19313 3606 19374 19376
subst 19318 19339 19319 19356 19377
subst 19318 19319 19151 19338 19378
refl 19315
law 19380
subst 19317 19314 19151 19379 19381
* 1 18751
= 18752 19383
s 208
= 11458 1
+ 231 51
+ 2079 51
= 19388 1
+ 51 3259
+ 51 3261
= 19391 231
refl 19390
law 19393
subst 19392 3259 231 3265 19394
spec 2621 51 18012
subst 19389 19390 2617 19395 19396
s 231
= 1 19388
+ 231 0
s 19400
+ 2079 0
s 19402
= 19403 208
add0 231
law 19405
refl 19401
law 19407
subst 19404 19400 231 19406 19408
addS 231 0
law 19410
subst 19389 19401 19398 19409 19411
refl 19387
law 19413
subst 19399 19387 19398 19412 19414
= 11458 208
refl 19385
law 19417
subst 19416 208 231 3846 19418
subst 19386 19398 19387 19415 19419
subst 19386 19387 2617 19397 19420
* 19385 19314
refl 19422
law 19423
subst 19384 19385 2617 19421 19424
subst 18753 19315 19152 19382 19425
subst 18753 19152 18761 19312 19426
subst 18753 18761 18764 19150 19427
subst 18749 208 5 10422 19428
mp 18743 18744 19429
intro 19430
mp 18740 2123 19431
intro 19432
gen 19433
mp 211 10415 19434
intro 19435
dne 19436
intro 19437
gen 19438
mp 362 18734 19439
intro 19440
spec 213 1 2123
mp 207 19442 10273
intro 19443
gen 19444
mp 353 19441 19445
intro 19446
imp 331 89
all 19448
= 14206 17
imp 19450 89
all 19451
imp 19452 89
imp 19453 89
imp 631 19454
imp 19455 89
imp 19456 89
all 19457
imp 19458 89
* 208 5
spec 315 19460 2123
spec 19459 17 19461
imp 639 89
all 19463
imp 19464 89
spec 19463 1 2123
imp 14213 639
* 396 1
+ 19468 5
= 19469 527
imp 19470 89
all 19471
imp 19472 89
imp 19473 89
imp 10844 19474
imp 19475 89
imp 19476 10853
all 19477
= 324 534
imp 19479 89
all 19480
imp 19481 89
imp 19482 89
imp 322 19483
imp 19484 89
= 534 333
imp 19486 89
all 19487
imp 19488 89
imp 19489 89
imp 322 19490
imp 19491 89
imp 19485 19492
all 19493
all 19494
spec 344 127 2123
spec 19495 17 19496
spec 19478 5 19497
spec 19467 1 19498
mp 331 19499 2123
mp 340 19466 19500
intro 19501
mp 19465 2123 19502
intro 19503
gen 19504
mp 19449 19462 19505
intro 19506
dne 19507
gen 19508
gen 19509
gen 19510
mp 351 19447 19511
intro 19512
mp 330 2123 14352
intro 19514
dne 19515
mp 322 2123 19516
mp 328 2123 2123
intro 19518
intro 19519
mp 330 2123 19520
intro 19521
dne 19522
spec 479 1 2123
= 1 14365
subst 19525 324 142 2123 14373
subst 2311 324 333 14374 19526
mp 334 19524 19527
intro 19528
mp 481 2123 19529
intro 19530
gen 19531
mp 327 19523 19532
intro 19533
dne 19534
mp 337 19517 19535
intro 19536
intro 19537
gen 19538
gen 19539
gen 19540
gen 19541
mp 345 19513 19542
intro 19543
= 304 183
imp 19545 89
all 19546
imp 19547 89
imp 19548 89
imp 302 19549
imp 19550 89
imp 19551 89
all 19552
imp 19553 89
imp 314 19554
all 19555
= 10427 0
imp 19557 89
all 19558
imp 19559 89
imp 19560 89
imp 10426 19561
imp 19562 89
imp 19563 89
all 19564
imp 19565 89
ind 314
+ 58 0
= 19568 0
imp 19569 89
all 19570
imp 19571 89
imp 19572 89
imp 235 19573
imp 19574 89
spec 19564 0 2123
mp 235 2123 17980
* 208 0
+ 19578 0
= 19579 0
spec 19570 0 2123
* 6 0
+ 19582 0
= 19583 1
mul0 208
law 19585
add0 19578
law 19587
subst 19584 19578 0 19586 19588
mp 19580 19581 19589
intro 19590
mp 19572 19577 19591
intro 19592
mp 19575 19576 19593
intro 19594
mp 19566 19567 19595
+ 586 5
= 19597 298
imp 19598 89
all 19599
imp 19600 89
imp 19601 89
imp 10442 19602
imp 19603 89
imp 19604 89
all 19605
imp 19606 89
mp 308 2123 2123
intro 19608
intro 19609
mp 310 2123 19610
intro 19611
dne 19612
+ 14405 5
= 19614 576
imp 19615 89
all 19616
imp 19617 89
imp 19618 89
imp 10457 19619
imp 19620 89
imp 19621 89
all 19622
imp 19623 89
= 6 298
imp 19625 89
= 11152 576
imp 19627 89
all 19628
imp 19629 89
+ 586 183
= 19631 298
imp 19632 89
all 19633
imp 19634 89
imp 19635 89
imp 19630 19636
imp 19637 89
spec 19622 6 2123
imp 5846 89
= 11158 5
imp 19641 89
all 19642
imp 19643 89
imp 19640 19644
imp 5998 19645
spec 225 6 2123
spec 19646 298 19647
mp 13572 19648 2123
mp 19626 19649 2123
mp 19630 2123 19650
+ 303 6
= 19652 183
spec 19633 1 2123
+ 583 183
= 19655 1
s 304
s 14395
= 19658 208
refl 19657
law 19660
subst 19659 304 17 2123 19661
addS 303 5
law 19663
subst 19656 19657 183 19662 19664
mp 19653 19654 19665
intro 19666
mp 19635 19651 19667
intro 19668
mp 19638 19639 19669
intro 19670
mp 19624 2123 19671
intro 19672
+ 586 0
= 19674 298
imp 19675 89
all 19676
imp 19677 89
imp 19678 89
imp 6505 19679
imp 19680 89
spec 19622 0 2123
spec 235 127 2123
mp 6505 2123 19683
* 298 208
+ 19685 0
= 19686 183
spec 19676 208 2123
+ 14815 0
= 19689 1
+ 303 298
= 14660 1
+ 64 1
+ 64 183
= 19693 19694
= 1 576
= 1 183
refl 6
law 19698
subst 19697 6 298 2123 19699
refl 298
law 19701
subst 19696 298 6 19700 19702
+ 58 6
refl 19704
law 19705
subst 19695 6 298 19703 19706
subst 19692 19652 183 19665 19707
mulS 298 1
law 19709
add0 19685
law 19711
subst 19690 19685 19691 19710 19712
subst 19690 19691 183 19708 19713
mp 19687 19688 19714
intro 19715
mp 19678 19684 19716
intro 19717
mp 19681 19682 19718
intro 19719
mp 19624 2123 19720
intro 19721
mp 19626 19673 19722
intro 19723
dne 19724
mp 19624 2123 19725
intro 19726
gen 19727
mp 307 19613 19728
intro 19729
dne 19730
intro 19731
mp 310 2123 14551
intro 19733
dne 19734
mp 302 19732 19735
mp 19607 2123 19736
intro 19737
gen 19738
mp 313 2123 19739
intro 19740
dne 19741
intro 19742
gen 19743
mp 19556 19596 19744
gen 19745
mp 316 19544 19746
intro 19747
= 8 298
imp 19749 89
all 19750
imp 19751 89
imp 19752 283
imp 244 19753
all 19754
imp 19755 287
imp 19756 89
imp 19757 89
imp 244 19758
imp 19759 89
imp 19760 89
all 19761
imp 19762 89
imp 295 19763
all 19764
imp 1273 283
imp 244 19766
all 19767
imp 19768 215
imp 19769 89
imp 19770 89
imp 244 19771
imp 19772 89
imp 19773 89
all 19774
imp 19775 89
ind 295
= 59 183
imp 19778 89
all 19779
imp 19780 89
imp 1273 19781
imp 244 19782
all 19783
imp 117 89
imp 19784 19785
imp 19786 89
imp 19787 89
imp 235 19788
imp 19789 89
spec 19774 208 2123
= 231 0
imp 19792 89
all 19793
imp 19794 89
spec 196 0 2123
spec 6514 1 6515
spec 6513 0 19797
mp 244 19798 2123
mp 1273 19799 2123
mp 19795 19796 19800
intro 19801
dne 19802
intro 19803
intro 19804
gen 19805
mp 19784 2123 19806
mp 117 19807 14188
intro 19808
mp 19787 19577 19809
intro 19810
mp 19790 19791 19811
intro 19812
mp 19776 19777 19813
= 8 576
imp 19815 89
all 19816
imp 19817 89
imp 19818 283
imp 244 19819
all 19820
imp 650 89
imp 19821 19822
imp 19823 89
imp 19824 89
imp 244 19825
imp 19826 89
imp 19827 89
all 19828
imp 19829 89
* 5 183
= 231 19831
imp 19832 89
all 19833
imp 19834 89
* 17 298
= 59 19836
imp 19837 89
all 19838
imp 19839 89
imp 19752 19840
imp 244 19841
all 19842
= 128 19831
imp 19844 89
all 19845
imp 19846 89
imp 19847 89
imp 19843 19848
imp 19849 89
imp 19850 89
imp 19835 19851
imp 19852 89
spec 19828 19128 2123
spec 251 1 2123
spec 250 6 19855
mp 244 19856 2123
spec 235 5 2123
mp 10293 19857 19858
mp 19835 2123 19859
imp 19697 89
spec 5344 183 5345
imp 378 431
imp 244 19863
spec 19864 1 2123
mp 244 19865 2123
spec 266 17 10180
spec 224 183 14908
mp 19752 19868 2123
mp 19861 19869 2123
mp 302 19867 19870
mp 279 19866 19871
mp 283 19862 19872
mp 19840 2123 19873
intro 19874
= 64 19831
spec 19838 5 2123
= 4840 19836
subst 1228 1 183 2123 2336
* 1 298
= 303 19880
spec 66 183 2123
spec 19881 5 19882
subst 19878 183 1 19879 19883
mp 19876 19877 19884
intro 19885
mp 19840 2123 19886
intro 19887
mp 19861 19875 19888
intro 19889
dne 19890
intro 19891
intro 19892
gen 19893
mp 19843 2123 19894
= 8 19831
imp 19896 89
all 19897
imp 19898 89
spec 9003 1 9004
spec 8361 19128 19900
mp 136 19901 2123
spec 274 1 2123
spec 273 6 19903
mp 10293 19904 19858
mp 19899 19902 19905
mp 19847 19895 19906
intro 19907
mp 19850 19860 19908
intro 19909
mp 19853 19854 19910
intro 19911
intro 19912
mp 136 2123 2123
intro 19914
intro 19915
mp 288 2123 19916
intro 19917
dne 19918
mp 136 19913 19919
intro 19920
mp 286 2123 2123
intro 19922
intro 19923
mp 288 2123 19924
intro 19925
dne 19926
mp 286 19921 19927
intro 19928
mp 289 2123 2123
intro 19930
intro 19931
mp 291 2123 19932
intro 19933
dne 19934
mp 289 19929 19935
intro 19936
mp 291 2123 3094
intro 19938
dne 19939
mp 244 19937 19940
intro 19941
mp 292 19942 2123
mp 19830 2123 19943
intro 19944
gen 19945
mp 294 2123 19946
intro 19947
dne 19948
intro 19949
gen 19950
mp 19765 19814 19951
gen 19952
mp 297 19748 19953
intro 19954
+ 15562 1
= 19956 69
imp 19957 89
all 19958
imp 19959 89
= 25 15562
imp 19961 89
all 19962
imp 19963 89
= 128 16347
imp 19965 89
all 19966
imp 19967 89
+ 16347 1
= 19969 5
imp 19970 89
all 19971
imp 19972 89
imp 19973 136
imp 19968 19974
spec 8362 3812 8363
spec 19975 59 19976
= 5 3812
spec 14911 3812 14912
= 1 15562
refl 3812
law 19981
subst 19980 3812 5 15585 19982
mp 19978 19979 19983
mp 19964 19977 19984
= 19969 163
imp 19986 89
all 19987
imp 19988 89
imp 244 19989
imp 8418 19990
= 162 1310
imp 19992 89
all 19993
imp 19994 89
imp 123 19995
imp 8422 19996
all 19997
= 9125 163
imp 19999 89
all 20000
imp 20001 89
imp 123 20002
imp 9447 20003
all 20004
all 20005
spec 172 5 2123
spec 20006 5 20007
spec 19998 51 20008
spec 19991 1 20009
mp 13564 20010 13566
mp 244 20011 2123
mp 19960 19985 20012
intro 20013
gen 20014
gen 20015
mp 275 19955 20016
intro 20017
+ 5848 1
= 20019 3261
imp 20020 89
all 20021
imp 20022 89
= 8827 18
imp 20024 89
all 20025
imp 20026 89
imp 20027 8359
all 20028
spec 181 5 2123
spec 20029 1 20030
spec 179 51 20031
= 184 3261
imp 20033 89
all 20034
imp 20035 89
= 20019 183
imp 20037 89
all 20038
imp 20039 89
+ 16503 1
= 20041 298
imp 20042 89
all 20043
imp 20044 89
= 20041 5
imp 20046 89
all 20047
imp 20048 89
imp 5998 20049
imp 20045 20050
+ 15722 1
= 20052 17
imp 20053 89
all 20054
imp 20055 89
= 20052 5
imp 20057 89
all 20058
imp 20059 89
imp 123 20060
imp 20056 20061
all 20062
spec 140 3261 2123
spec 20063 6 20064
spec 20051 3259 20065
= 3261 6
imp 5850 20049
spec 125 3261 2123
spec 20068 6 20069
subst 19697 6 2079 5863 19699
subst 5850 2079 6 20071 5847
mp 20067 20070 20072
mp 20040 20066 20073
= 7 3261
imp 20075 89
all 20076
imp 20077 89
imp 201 5998
imp 9452 20079
spec 8215 208 8216
spec 20080 3259 20081
mp 188 20082 2123
= 208 3259
imp 3828 201
spec 125 208 2123
spec 20085 3259 20086
subst 3829 3259 231 3265 3844
subst 3828 231 3259 20088 3846
mp 20084 20087 20089
mp 20078 20083 20090
mp 20036 20074 20091
mp 20023 20032 20092
intro 20093
gen 20094
gen 20095
mp 268 20018 20096
intro 20097
= 1312 363
imp 20099 89
all 20100
imp 20101 89
* 127 64
= 20103 69
spec 20100 64 2123
* 142 4990
= 20106 1
* 253 5
* 1310 17
= 20109 4840
refl 20108
law 20111
subst 20110 253 17 2123 20112
= 1 20109
spec 16853 1 16854
spec 4925 5 20115
subst 20114 20108 20103 20116 20112
subst 20107 20108 69 20113 20117
mp 20104 20105 20118
intro 20119
mp 20102 2123 20120
intro 20121
gen 20122
mp 256 2123 20123
intro 20124
dne 20125
intro 20126
gen 20127
gen 20128
gen 20129
mp 265 20098 20130
intro 20131
+ 2692 1
= 20133 69
imp 20134 89
all 20135
imp 20136 89
= 231 2692
imp 20138 89
all 20139
imp 20140 89
= 20133 5
imp 20142 89
all 20143
imp 20144 89
imp 20145 244
imp 20141 20146
spec 6514 2692 6515
spec 20147 59 20148
= 51 2692
imp 4170 244
spec 125 51 2123
spec 20151 2692 20152
= 1 2692
refl 2692
law 20155
subst 20154 2692 51 2697 20156
mp 20150 20153 20157
mp 20141 20149 20158
= 20133 163
imp 20160 89
all 20161
imp 20162 89
imp 244 20163
imp 508 20164
= 15108 1310
imp 20166 89
all 20167
imp 20168 89
imp 123 20169
imp 374 20170
all 20171
spec 15123 5 15124
spec 20172 51 20173
spec 20165 1 20174
mp 240 20175 2123
mp 244 20176 2123
mp 20137 20159 20177
intro 20178
intro 20179
gen 20180
gen 20181
mp 252 20132 20182
intro 20183
gen 10299
mp 236 20184 20185
intro 20186
spec 8215 1 8216
spec 8269 5 20188
spec 11439 1 11440
mp 123 20190 2123
mp 202 20191 2123
mp 201 20189 20192
mp 219 20193 2123
mp 8294 8295 20194
intro 20195
dne 20196
intro 20197
intro 20198
gen 20199
gen 20200
mp 230 20187 20201
intro 20202
mp 207 19442 2123
= 577 127
imp 20205 89
all 20206
imp 20207 89
spec 20206 1 2123
+ 576 5
= 20210 1
= 1 148
refl 150
law 20213
subst 20212 150 17 2123 20214
subst 1189 17 150 20215 4042
= 20210 143
+ 51 7847
+ 127 208
+ 142 6
= 1 20220
= 20220 1
+ 127 231
+ 142 2079
= 20224 1
+ 51 128
+ 51 8423
= 20227 231
spec 4835 1 4836
refl 20226
law 20230
subst 20228 128 7847 20229 20231
+ 142 231
+ 51 143
= 20233 20234
spec 15944 51 15945
spec 20235 1 20236
subst 20225 20226 20218 20232 20237
= 20220 143
refl 20219
law 20240
subst 20239 208 231 3846 20241
subst 20222 20223 20218 20238 20242
subst 20221 20219 20218 20243 20241
+ 16302 1
+ 15698 5
= 20246 1
+ 15698 1
= 20248 20234
spec 2622 127 2623
spec 20249 1 20250
subst 20247 20226 20218 20232 20251
= 20210 13
refl 680
law 20254
subst 20253 298 16302 16518 20255
subst 20211 20245 20218 20252 20256
subst 20211 20218 20219 20244 20257
subst 20217 208 5 10422 20258
subst 20211 150 17 20216 20259
mp 6378 20209 20260
intro 20261
mp 20208 2123 20262
intro 20263
gen 20264
mp 211 20204 20265
intro 20266
dne 20267
mp 6381 2123 20268
intro 20269
= 127 128
subst 20271 0 1 5406 8548
subst 2128 25 5 2123 20272
mp 37 2123 20273
intro 20274
dne 20275
mp 6381 2123 20276
intro 20277
mp 207 20270 20278
intro 20279
dne 20280
mp 6381 2123 20281
intro 20282
gen 20283
mp 122 2123 20284
intro 20285
dne 20286
intro 20287
intro 20288
gen 20289
gen 20290
mp 226 20203 20291
intro 20292
imp 201 89
= 8 183
imp 20295 89
all 20296
imp 20297 89
imp 20294 20298
all 20299
imp 221 20300
all 20301
imp 112 89
imp 20303 1273
all 20304
ind 221
mp 112 2123 9015
intro 20307
dne 20308
intro 20309
gen 20310
mp 20305 20306 20311
= 25 298
imp 20313 89
all 20314
imp 20315 89
spec 190 1 2123
spec 189 17 20317
imp 19822 378
spec 20319 1 2123
imp 650 9427
spec 190 17 2123
spec 20321 1 20322
mp 136 20323 2123
subst 6509 208 5 10422 20324
mp 6381 2123 20325
intro 20326
mp 287 20320 20327
mp 279 20318 20328
subst 19818 208 5 10422 20329
mp 20316 2123 20330
intro 20331
gen 20332
mp 211 20204 20333
intro 20334
dne 20335
mp 20298 2123 20336
intro 20337
spec 112 6 2123
subst 19752 0 1 5406 20339
mp 20298 2123 20340
intro 20341
mp 207 20338 20342
intro 20343
dne 20344
intro 20345
gen 20346
intro 20347
gen 20348
mp 20302 20312 20349
mp 222 20293 20350
intro 20351
= 208 0
imp 20353 89
= 6 208
imp 20355 89
all 20356
imp 20357 89
imp 20354 20358
imp 213 20359
all 20360
imp 6893 89
= 0 208
imp 20363 89
all 20364
imp 20365 89
imp 20362 20366
ind 213
mp 6893 2123 2942
intro 20369
dne 20370
intro 20371
mp 20367 20368 20372
= 208 208
spec 20356 1 2123
refl 208
law 20376
mp 20374 20375 20377
intro 20378
intro 20379
intro 20380
gen 20381
mp 20361 20373 20382
mp 214 20352 20383
intro 20384
mp 201 20189 2123
spec 125 1 2123
spec 124 5 20387
mp 1228 20388 7629
mp 219 20386 20389
mp 8294 8295 20390
intro 20391
intro 20392
gen 20393
gen 20394
mp 205 20385 20395
intro 20396
nz 1
law 20398
+ 5 208
= 20400 3285
+ 1 6
= 20402 3831
= 6 0
imp 20403 20404
+ 1 183
= 20406 13
= 183 5
imp 20407 20408
all 20409
spec 46 208 2123
spec 20410 0 20411
spec 20405 5 20412
+ 17 6
= 20414 1
subst 17995 5 3285 8641 2123
+ 17 2079
= 20417 1
spec 5790 1 5796
subst 20418 2620 17992 18002 20419
= 20414 25
refl 20400
law 20422
subst 20421 208 231 3846 20423
subst 20415 3254 17992 20420 20424
subst 20415 17992 7 18010 20425
subst 20415 7 3285 20416 20426
mp 20401 20413 20427
mp 20353 20399 20428
mp 89 2123 20429
intro 20430
gen 20431
mp 194 2123 20432
intro 20433
dne 20434
intro 20435
gen 20436
mp 197 20397 20437
intro 20438
spec 9450 1 2123
+ 298 5
= 20441 208
subst 1208 5 25 8522 5242
= 20441 1
+ 51 42
s 25
s 150
= 1 20447
= 20447 1
+ 42 51
+ 1457 51
= 20451 1
+ 1 2280
spec 3255 17 3257
+ 1 5848
+ 5 16503
= 20456 8
refl 20455
law 20458
subst 20457 5848 2280 18378 20459
= 8296 5792
spec 22 17 3272
spec 20461 51 20462
subst 20452 20455 20453 20460 20463
subst 20452 20453 20445 20454 20464
s 42
= 1 20451
+ 42 0
s 20468
+ 1457 0
s 20470
= 20471 208
add0 42
law 20473
refl 20469
law 20475
subst 20472 20468 42 20474 20476
addS 42 0
law 20478
subst 20452 20469 20466 20477 20479
refl 20450
law 20481
subst 20467 20450 20466 20480 20482
= 20447 208
refl 20446
law 20485
subst 20484 25 42 7850 20486
subst 20449 20466 20450 20483 20487
subst 20449 20450 20445 20465 20488
subst 20448 20446 20445 20489 20486
+ 16302 5
= 20491 1
+ 51 150
= 20493 231
refl 5789
law 20495
subst 20494 25 42 7850 20496
= 20245 20226
spec 2622 17 2623
spec 20498 1 20499
subst 20492 5789 20445 20497 20500
= 20441 13
refl 184
law 20503
subst 20502 183 2280 18391 20504
subst 20444 2287 20445 20501 20505
subst 20444 20445 20446 20490 20506
subst 20442 25 5 20443 20507
mp 185 20440 20508
intro 20509
mp 9452 2123 20510
intro 20511
gen 20512
mp 122 2123 20513
intro 20514
dne 20515
intro 20516
gen 20517
gen 20518
mp 191 20439 20519
intro 20520
spec 145 1 2123
+ 128 5
= 20523 18
= 8827 128
= 8423 127
imp 20525 20526
= 8435 8
= 8434 5
imp 20528 20529
all 20530
spec 40 128 2123
spec 20531 17 20532
spec 20527 5 20533
+ 8423 17
= 20535 1
+ 1 1457
+ 148 5
= 1 20538
= 20538 1
+ 1395 5
= 20541 1
+ 5 7847
spec 32 127 15808
+ 17 8423
= 20545 25
refl 5792
law 20547
subst 20546 128 7847 20229 20548
+ 17 143
= 8305 20550
spec 5894 127 5895
spec 20551 1 20552
subst 20542 5792 20543 20549 20553
subst 20542 20543 20537 20544 20554
= 20538 13
refl 174
law 20557
subst 20556 150 1457 8137 20558
subst 20540 8296 20537 20555 20559
subst 20539 174 20537 20560 20558
+ 7847 5
+ 8184 17
= 20563 1
+ 1 150
+ 5 148
= 20566 8
refl 20565
law 20568
subst 20567 150 1457 8137 20569
+ 8184 1
= 20571 8810
spec 22 127 3272
spec 20572 5 20573
subst 20564 20565 20537 20570 20574
= 20535 42
refl 20523
law 20577
subst 20576 128 7847 20229 20578
subst 20536 20562 20537 20575 20579
subst 20536 20537 174 20561 20580
subst 20536 174 18 2123 20581
mp 20524 20534 20582
mp 129 20522 20583
intro 20584
mp 147 2123 20585
intro 20586
gen 20587
mp 177 2123 20588
intro 20589
dne 20590
intro 20591
gen 20592
gen 20593
gen 20594
mp 182 20521 20595
intro 20596
* 379 127
+ 20598 1
= 20599 161
imp 20600 89
all 20601
imp 20602 89
* 527 142
+ 20604 1
= 20605 20598
imp 20606 89
all 20607
imp 20608 89
+ 4842 1312
+ 20598 20610
= 20611 161
spec 20607 20610 2123
+ 10900 64
+ 20604 20614
= 20615 906
= 1 8447
refl 490
law 20618
subst 20617 490 142 2123 20619
subst 5574 142 490 20620 9572
* 8447 5
+ 10900 20622
+ 20604 20623
* 8447 1
= 20624 20625
= 1 8423
refl 128
law 20628
subst 20627 128 17 2123 20629
subst 1189 17 128 20630 4042
= 20624 1
+ 4842 1004
+ 8795 20633
+ 64 20634
* 490 128
* 8447 8423
= 1 20637
= 20637 1
* 8191 7847
+ 17 527
* 20641 8184
= 20642 1
+ 64 4842
+ 8795 1004
+ 20644 20645
+ 4990 10900
+ 753 10772
+ 20647 20648
= 20649 1
+ 4842 20645
+ 64 20651
+ 10900 20648
+ 4990 20653
= 20654 16183
+ 10900 8805
+ 753 17466
= 20656 20657
spec 18435 8795 18436
spec 20658 1004 20659
refl 20652
law 20661
subst 20655 20651 20634 20660 20662
+ 20647 1
+ 4990 17466
= 20664 20665
spec 16293 4842 16294
spec 20666 20645 20667
subst 20650 20652 20635 20663 20668
* 5 7847
* 379 7847
+ 20670 20671
* 17 8184
* 527 8184
+ 20673 20674
= 20675 1
+ 20644 20671
+ 20647 20674
= 20678 20664
= 20674 1
+ 1399 20598
+ 1554 20604
= 20682 1
+ 8795 20598
+ 753 20604
= 20685 8805
spec 8836 127 8837
refl 20684
law 20688
subst 20686 20598 1004 20687 20689
+ 1 20604
= 20682 20691
refl 20681
law 20693
subst 20692 1399 8795 8838 20694
subst 20683 20684 20645 20690 20695
* 527 8
+ 1554 1556
= 20697 20698
spec 10095 1 10096
spec 20699 127 20700
subst 20680 20681 20645 20696 20701
refl 20677
law 20703
subst 20679 20671 20645 20702 20704
+ 1 20674
= 20675 20706
= 20673 1
+ 59 4842
+ 69 10900
= 20710 18257
refl 20709
law 20712
subst 20711 59 64 17522 20713
spec 15576 1 15577
spec 72 127 20715
subst 20708 20709 20644 20714 20716
refl 20672
law 20718
subst 20707 20670 20644 20717 20719
subst 20676 20677 20646 20705 20720
* 20641 1
+ 70 1556
= 20722 20723
* 150 1
+ 253 59
= 20725 20726
all 20727
spec 80 5 2123
spec 20728 379 20729
spec 20724 7847 20730
subst 20643 20672 20646 20721 20731
subst 20643 20646 20635 20669 20732
* 8191 128
* 20641 8423
= 20735 20722
refl 20734
law 20737
subst 20736 128 7847 20229 20738
* 1 8423
= 20637 20740
spec 7919 5 7920
refl 20636
law 20743
subst 20741 490 8191 20742 20744
subst 20639 20734 20640 20739 20745
subst 20639 20640 20635 20733 20746
subst 20638 20636 20635 20747 20744
+ 8795 4842
+ 64 20749
+ 1004 20750
+ 753 10900
+ 4990 20752
+ 10772 20753
= 20754 1
+ 1004 20749
+ 64 20756
+ 10772 20752
+ 4990 20758
= 20759 16183
= 20758 1
+ 1004 4842
+ 8795 20762
+ 10772 10900
+ 753 20764
= 20765 8805
+ 10772 1
+ 1 10772
= 20767 20768
spec 15 1004 2123
spec 20769 4842 20770
refl 20763
law 20772
subst 20766 20762 20633 20771 20773
+ 10772 8805
+ 753 20767
= 20775 20776
+ 10810 8
+ 10810 1
+ 5 20779
= 20778 20780
all 20781
spec 34 1004 2123
spec 20782 8795 20783
spec 20777 4842 20784
subst 20761 20763 20634 20774 20785
refl 20757
law 20787
subst 20760 20756 20634 20786 20788
+ 10772 16183
+ 4990 20767
= 20790 20791
spec 20782 64 20783
spec 20792 20749 20793
subst 20755 20757 20635 20789 20794
* 490 1
+ 4842 20796
+ 1004 20797
+ 10772 20623
= 20799 20767
= 20623 1
+ 64 8795
+ 4842 20802
+ 4990 753
+ 10900 20804
= 20805 1
+ 4842 8795
+ 64 20807
+ 10900 753
+ 4990 20809
= 20810 16183
spec 18258 8795 18259
refl 20808
law 20813
subst 20811 20807 20749 20812 20814
+ 10900 16183
= 20816 20665
spec 18435 64 18436
spec 20817 8795 20818
subst 20806 20808 20750 20815 20819
= 20623 17466
= 20622 1
* 8191 1
* 20641 5
= 20824 1
+ 59 1399
+ 69 1554
= 20827 1
+ 64 1399
+ 4990 1554
= 20830 16183
refl 20829
law 20832
subst 20831 1399 8795 8838 20833
= 20827 10064
refl 20826
law 20836
subst 20835 59 64 17522 20837
subst 20828 20829 20802 20834 20838
spec 20724 1 20730
subst 20825 20826 20802 20839 20840
= 20622 64
refl 20796
law 20843
subst 20842 490 8191 20742 20844
subst 20822 20823 20802 20841 20845
refl 20797
law 20847
subst 20821 20796 20802 20846 20848
subst 20801 20803 20750 20820 20849
refl 20798
law 20851
subst 20800 20797 20750 20850 20852
+ 1 20623
= 20624 20854
+ 20598 20797
refl 20856
law 20857
subst 20855 20598 1004 20687 20858
subst 20632 20798 20751 20853 20859
subst 20632 20751 20635 20795 20860
subst 20632 20635 20636 20748 20861
subst 20626 128 17 20631 20862
subst 20616 490 142 20621 20863
mp 20612 20613 20864
intro 20865
mp 20609 2123 20866
intro 20867
gen 20868
mp 131 2123 20869
intro 20870
dne 20871
mp 20603 2123 20872
intro 20873
gen 20874
mp 146 2123 20875
intro 20876
dne 20877
intro 20878
intro 20879
gen 20880
gen 20881
gen 20882
gen 20883
mp 173 20597 20884
intro 20885
+ 379 127
+ 20887 1
= 20888 148
imp 20889 89
all 20890
imp 20891 89
+ 527 142
+ 20893 1
= 20894 20887
imp 20895 89
all 20896
imp 20897 89
+ 20887 8
= 20899 148
spec 20896 8 2123
+ 20893 18
= 20902 7847
= 20902 8448
= 20902 1
+ 5 8761
+ 1 20906
+ 490 128
+ 8447 8423
= 1 20909
= 20909 1
+ 8191 7847
+ 20641 8184
= 20913 1
+ 1 8761
+ 5 20915
spec 32 8761 15808
+ 379 7847
+ 5 20918
+ 527 8184
+ 17 20920
= 20921 25
= 20920 1
+ 1 20887
+ 5 20893
= 20925 8
spec 7919 127 7920
refl 20924
law 20928
subst 20926 20887 8761 20927 20929
+ 534 8
+ 5 2827
= 20931 20932
all 20933
spec 34 379 2123
spec 20934 1 20935
spec 7804 127 20936
subst 20923 20924 20915 20930 20937
refl 20919
law 20939
subst 20922 20918 20915 20938 20940
+ 20641 1
+ 17 2761
= 20942 20943
spec 5894 379 5895
spec 20944 7847 20945
subst 20914 20919 20916 20941 20946
subst 20914 20916 20907 20917 20947
+ 8191 128
+ 20641 8423
= 20950 20942
refl 20949
law 20952
subst 20951 128 7847 20229 20953
+ 1 8423
= 20909 20955
refl 20908
law 20957
subst 20956 490 8191 20742 20958
subst 20911 20949 20912 20954 20959
subst 20911 20912 20907 20948 20960
subst 20910 20908 20907 20961 20958
+ 8761 13
+ 8771 8267
= 20964 1
+ 1 8191
+ 127 20966
+ 5 20641
+ 142 20968
= 20969 1
+ 127 8191
+ 1 20971
+ 142 20641
+ 5 20973
= 20974 8
+ 142 25
= 20976 20550
spec 15944 5 15945
spec 20977 379 20978
refl 20972
law 20980
subst 20975 20971 20906 20979 20981
spec 8811 8191 15952
subst 20970 20972 20907 20982 20983
+ 379 13
+ 127 20985
+ 527 8267
+ 142 20987
= 20988 143
= 20987 1
+ 1 490
+ 5 8447
= 20992 8
refl 20991
law 20994
subst 20993 490 8191 20742 20995
spec 7804 5 20936
subst 20990 20991 20966 20996 20997
refl 20986
law 20999
subst 20989 20985 20966 20998 21000
+ 8771 1
+ 142 2761
= 21002 21003
= 9846 15941
all 21005
spec 23 127 2123
spec 21006 379 21007
spec 21004 13 21008
subst 20965 20986 20967 21001 21009
subst 20965 20967 20907 20984 21010
+ 8761 8
+ 8771 18
= 21013 21002
refl 21012
law 21015
subst 21014 8 13 3124 21016
+ 1 18
= 20902 21018
refl 20899
law 21020
subst 21019 20887 8761 20927 21021
subst 20905 21012 20963 21017 21022
subst 20905 20963 20907 21011 21023
subst 20905 20907 20908 20962 21024
subst 20904 128 17 20631 21025
subst 20903 490 142 20621 21026
mp 20900 20901 21027
intro 21028
mp 20898 2123 21029
intro 21030
gen 21031
mp 131 2123 21032
intro 21033
dne 21034
mp 20892 2123 21035
intro 21036
gen 21037
mp 146 2123 21038
intro 21039
dne 21040
intro 21041
intro 21042
gen 21043
gen 21044
gen 21045
gen 21046
mp 160 20886 21047
intro 21048
= 8809 17
spec 9445 8 2123
+ 379 18
= 21052 1
= 21052 13
= 1 8434
subst 21055 8423 127 2123 13209
refl 127
law 21057
subst 5546 127 8423 21056 21058
+ 1 8184
+ 8434 5
= 1 21061
= 21061 1
+ 8317 5
= 21064 1
+ 5 4834
spec 32 142 15808
+ 17 490
= 21068 25
spec 4978 1 4979
refl 8810
law 21071
subst 21069 143 4834 21070 21072
+ 17 1936
= 8318 21074
spec 5894 142 5895
spec 21075 1 21076
subst 21065 8810 21066 21073 21077
subst 21065 21066 21060 21067 21078
= 21061 13
spec 4978 5 4979
refl 8827
law 21082
subst 21080 8423 8184 21081 21083
subst 21063 20571 21060 21079 21084
subst 21062 8827 21060 21085 21083
+ 142 13
+ 379 8267
= 21088 1
+ 5 8434
= 21090 8
refl 20955
law 21092
subst 21091 8423 8184 21081 21093
spec 7805 1 7806
spec 15943 5 21095
subst 21089 20955 21060 21094 21096
= 21052 1936
refl 8809
law 21099
subst 21098 8 13 3124 21100
subst 21053 21087 21060 21097 21101
subst 21053 21060 8827 21086 21102
subst 21054 8423 127 21059 21103
subst 21053 128 17 20631 21104
mp 21050 21051 21105
intro 21106
mp 9447 2123 21107
intro 21108
gen 21109
mp 131 2123 21110
intro 21111
dne 21112
mp 8359 2123 21113
intro 21114
gen 21115
mp 131 2123 21116
intro 21117
dne 21118
intro 21119
intro 21120
gen 21121
gen 21122
gen 21123
mp 141 21049 21124
intro 21125
= 3285 1
spec 121 0 2123
= 5851 1
subst 21129 5 1 2123 3287
mp 21127 21128 21130
intro 21131
intro 21132
gen 21133
gen 21134
mp 126 21126 21135
intro 21136
= 3259 208
spec 115 51 2123
= 1 6
subst 21140 208 231 3846 20377
subst 3830 231 208 21141 3265
mp 21138 21139 21142
intro 21143
gen 21144
mp 118 21137 21145
intro 21146
spec 110 1 2123
mp 3 21148 9263
intro 21149
gen 21150
mp 113 21147 21151
intro 21152
= 3831 1
spec 105 0 2123
mp 21154 21155 3836
intro 21156
gen 21157
mp 108 21153 21158
intro 21159
= 3293 0
spec 100 0 2123
mul0 1
law 21163
mp 21161 21162 21164
intro 21165
gen 21166
mp 103 21160 21167
intro 21168
spec 95 1 2123
mp 56 21170 3126
intro 21171
gen 21172
mp 98 21169 21173
intro 21174
spec 90 51 2123
mp 53 21176 3816
intro 21177
gen 21178
mp 93 21175 21179
intro 21180
* 69 208
* 5 208
* 17 21183
= 21182 21184
imp 84 21185
all 21186
* 59 0
* 5 3293
= 21188 21189
ind 84
* 69 0
= 21192 1
= 6950 70
= 1 6946
refl 3293
law 21196
subst 21195 3293 0 21164 21197
refl 6946
law 21199
subst 21194 0 3293 21198 21200
= 1 6950
subst 21202 6946 0 6958 21200
subst 2933 6946 21189 21201 21203
mul0 59
law 21205
subst 21193 0 21189 21204 21206
mp 21190 21191 21207
* 363 6
= 21209 1
+ 82 69
* 363 5
+ 21212 363
= 21213 1
+ 83 69
+ 18676 363
= 21216 1
+ 59 5
* 17 21218
+ 69 17
* 127 21220
= 21221 253
* 17 6
= 1 21223
mulS 5 1
law 21225
refl 21183
law 21227
subst 21224 21183 21218 21226 21228
refl 21219
law 21230
subst 21222 21218 21183 21229 21231
= 1 21221
* 127 1141
+ 18676 253
= 21234 21235
spec 16360 59 16361
spec 21236 5 21237
subst 21233 21219 21215 21238 21231
subst 21217 21219 21184 21232 21239
= 21213 17804
refl 21211
law 21242
subst 21241 82 83 2123 21243
subst 21214 21215 21184 21240 21244
mulS 69 1
law 21246
subst 21210 21211 21184 21245 21247
intro 21248
gen 21249
mp 21187 21208 21250
gen 21251
gen 21252
mp 87 21181 21253
intro 21254
* 1430 5
= 21256 1
* 1 18
* 5 1430
= 21259 1
+ 4840 64
+ 4842 4990
= 21262 1
+ 70 64
+ 163 4990
= 21265 8978
spec 66 1 2123
spec 65 5 21267
refl 21264
law 21269
subst 21266 64 59 21268 21270
+ 1 4990
= 21262 21272
spec 65 17 21267
refl 21261
law 21275
subst 21273 4840 70 21274 21276
subst 21263 21264 77 21271 21277
* 5 128
+ 4842 59
= 21279 21280
spec 73 17 3823
spec 21281 5 21282
subst 21260 21261 77 21278 21283
* 1430 1
* 1 1430
= 21285 21286
spec 66 18 2123
spec 21287 1 21288
subst 21257 21258 77 21284 21289
gen 21290
gen 21291
gen 21292
mp 81 21255 21293
intro 21294
* 17 20400
* 17 208
+ 69 21297
= 21296 21298
imp 72 21299
all 21300
* 5 3831
+ 59 6946
= 21302 21303
ind 72
* 17 3285
= 21306 1
= 69 1
+ 59 0
+ 69 0
= 21310 1141
refl 21309
law 21312
subst 21311 0 6946 21203 21313
= 1 21310
add0 59
law 21316
subst 21315 21309 59 21317 21313
subst 21308 21309 21303 21314 21318
= 21306 70
refl 21302
law 21321
subst 21320 3831 1 3836 21322
subst 21307 59 21303 21319 21323
mp 21304 21305 21324
* 127 20414
= 21326 1
* 17 9
s 18
* 127 21329
= 21330 1
+ 68 17
* 127 18
+ 21333 127
= 21334 1
+ 71 17
+ 363 163
+ 21337 127
= 21338 1
+ 70 17
+ 69 21340
+ 163 127
+ 363 21342
= 21343 1162
* 127 6
= 1 21345
mulS 17 1
law 21347
refl 21297
law 21349
subst 21346 21297 21340 21348 21350
refl 21341
law 21352
subst 21344 21340 21297 21351 21353
+ 21337 1
+ 363 8978
= 21355 21356
+ 5326 1
+ 1338 8
= 21358 21359
all 21360
spec 23 69 2123
spec 21361 70 21362
spec 21357 17 21363
subst 21339 21341 21298 21354 21364
= 21334 7847
refl 21332
law 21367
subst 21366 68 71 2123 21368
subst 21335 21336 21298 21365 21369
mulS 17 8
law 21371
subst 21331 21332 21298 21370 21372
= 21326 253
addS 5 1
law 21375
refl 21296
law 21377
subst 21374 20400 9 21376 21378
subst 21327 21328 21298 21373 21379
intro 21380
gen 21381
mp 21301 21325 21382
gen 21383
gen 21384
mp 75 21295 21385
intro 21386
= 21183 19460
imp 65 21388
all 21389
= 3293 48
ind 65
= 6946 1
subst 5425 48 0 5424 5427
subst 21393 0 48 21394 21164
mp 21391 21392 21395
= 21223 1
= 21220 1
+ 64 5
* 6 17
= 1 21400
spec 62 1 2123
spec 61 5 21402
refl 19460
law 21404
subst 21401 19460 21399 21403 21405
= 21220 42
refl 21218
law 21408
subst 21407 59 64 2123 21409
subst 21398 21399 19460 21406 21410
subst 21397 21218 19460 21411 21226
intro 21412
gen 21413
mp 21390 21396 21414
gen 21415
mp 67 21387 21416
intro 21417
* 6 208
+ 21183 208
= 21419 21420
imp 61 21421
all 21422
+ 3293 0
= 19578 21424
ind 61
= 19582 1
= 1 6947
add0 3293
law 21429
refl 21424
law 21431
subst 21428 21424 3293 21430 21432
subst 2933 3293 21424 21433 21198
subst 21427 0 21424 21434 19586
mp 21425 21426 21435
* 183 6
= 21437 1
+ 9465 183
= 21439 1
+ 60 6
+ 69 5
+ 21442 183
= 21443 1
+ 60 5
s 21445
+ 21442 17
s 21447
= 21448 1
+ 21218 1
s 21450
+ 21220 5
s 21452
= 21453 1
+ 21218 208
+ 21220 6
= 21456 20402
refl 21455
law 21458
subst 21457 21218 21183 21229 21459
= 1 21456
addS 21218 1
law 21462
subst 21461 21455 21451 21463 21459
subst 21454 21455 21420 21460 21464
= 21448 208
+ 21442 1
+ 1141 5
= 21467 21468
+ 460 1
+ 1162 5
= 21470 21471
all 21472
spec 29 59 2123
spec 21473 1 21474
spec 21469 5 21475
refl 21446
law 21477
subst 21466 21445 21450 21476 21478
subst 21449 21451 21420 21465 21479
addS 60 5
law 21481
subst 21444 21446 21420 21480 21482
= 21439 20406
subst 21484 58 60 2123 19706
subst 21440 21441 21420 21483 21485
mulS 6 1
law 21487
subst 21438 19704 21420 21486 21488
intro 21489
gen 21490
mp 21423 21436 21491
gen 21492
mp 63 21418 21493
intro 21494
* 51 208
= 21496 208
imp 56 21497
all 21498
* 51 0
= 21500 0
ind 56
mul0 51
law 21503
mp 21501 21502 21504
* 51 6
= 21506 1
+ 55 51
+ 734 51
= 21509 1
+ 55 0
s 21511
+ 734 0
s 21513
= 21514 1
s 55
= 735 208
refl 21516
law 21518
subst 21517 55 1 2123 21519
= 21514 208
add0 55
law 21522
refl 21512
law 21524
subst 21521 21511 55 21523 21525
subst 21515 21516 208 21520 21526
addS 55 0
law 21528
subst 21510 21512 208 21527 21529
mulS 51 1
law 21531
subst 21507 21508 208 21530 21532
intro 21533
gen 21534
mp 21499 21505 21535
mp 57 21495 21536
intro 21537
= 3812 1
+ 3293 1
+ 6946 5
= 21541 1
= 21541 13
refl 21540
law 21544
subst 21543 3293 0 21164 21545
subst 21542 2 1 9263 21546
mulS 1 0
law 21548
subst 21539 21540 1 21547 21549
gen 21550
mp 54 21538 21551
intro 21552
* 0 208
= 21554 0
imp 49 21555
all 21556
* 0 0
= 21558 0
ind 49
mul0 0
law 21561
mp 21559 21560 21562
* 0 6
= 21564 1
+ 48 0
+ 1505 0
= 21567 1
add0 48
law 21569
subst 21568 48 0 2123 21570
mulS 0 1
law 21572
subst 21565 21566 0 21571 21573
intro 21574
gen 21575
mp 21557 21563 21576
mp 50 21553 21577
intro 21578
= 128 25
imp 21580 6986
= 143 8
imp 21582 7060
all 21583
spec 40 17 2123
spec 21584 5 21585
spec 21581 1 21586
= 1457 1
spec 14 5 3264
subst 21588 13 8 21589 2123
subst 8529 42 8 21590 7850
mp 36 21587 21591
intro 21592
gen 21593
gen 21594
gen 21595
mp 47 21579 21596
intro 21597
+ 17 208
= 21599 20400
imp 21600 37
imp 38 21601
all 21602
= 3285 3831
imp 21604 119
ind 38
subst 21129 3831 1 3836 2123
subst 1354 3285 1 21607 8641
intro 21608
mp 21605 21606 21609
= 20446 9
inj 25 8
law 21612
+ 127 6
= 21614 1
subst 21615 20400 9 21376 2123
= 1 21614
addS 17 1
law 21618
refl 21599
law 21620
subst 21617 21599 20446 21619 21621
subst 20449 21599 9 21616 21622
mp 21611 21613 21623
mp 36 2123 21624
intro 21625
intro 21626
gen 21627
mp 21603 21610 21628
gen 21629
gen 21630
mp 41 21598 21631
intro 21632
+ 127 18
= 21634 1
+ 1430 5
= 21636 1
+ 8267 1
= 1447 16210
spec 5894 17 5895
spec 21639 1 21640
= 21636 13
refl 19
law 21643
subst 21642 18 8267 8277 21644
subst 21637 21638 31 21641 21645
= 1 21636
= 1838 16209
spec 8829 5 8830
spec 21648 1 21649
subst 21647 19 20 21650 21644
subst 21635 19 31 21646 21651
gen 21652
gen 21653
gen 21654
mp 35 21633 21655
intro 21656
+ 17 13
+ 150 17
= 1 21659
spec 8829 1 8830
spec 5893 5 21661
refl 26
law 21663
subst 21660 26 21658 21662 21664
= 21634 128
refl 20
law 21667
subst 21666 8 13 3124 21668
subst 21635 21658 26 21665 21669
subst 21637 20 26 21670 21650
gen 21671
gen 21672
gen 21673
mp 30 21657 21674
intro 21675
+ 18 208
+ 17 20400
= 21677 21678
imp 21 21679
all 21680
+ 8 0
+ 5 3831
= 21682 21683
ind 21
+ 18 0
= 21686 1
= 18 25
= 1 3285
refl 3831
law 21690
subst 21689 3831 1 3836 21691
subst 21688 1 3831 21692 8643
add0 8
law 21694
subst 21687 8 21683 21693 21695
mp 21684 21685 21696
+ 1430 6
= 21698 1
s 19
s 21636
= 21701 1
s 20
s 21634
= 21704 1
+ 17 9
+ 127 21329
= 21707 128
= 1 20414
subst 21709 20400 9 21376 20423
refl 21706
law 21711
subst 21708 9 20400 21710 21712
= 1 21707
addS 17 8
law 21715
subst 21714 21706 21703 21716 21712
subst 21705 21706 21678 21713 21717
= 21701 208
refl 21700
law 21720
subst 21719 19 20 2123 21721
subst 21702 21703 21678 21718 21722
addS 18 1
law 21724
subst 21699 21700 21678 21723 21725
intro 21726
gen 21727
mp 21681 21697 21728
gen 21729
gen 21730
mp 24 21676 21731
intro 21732
= 20400 17987
imp 14 21734
all 21735
= 3831 2
ind 14
= 1 9836
refl 2
law 21740
subst 21739 2 1 9263 21741
subst 21127 1 2 21742 3836
mp 21737 21738 21743
= 21329 1
s 13
= 1 17990
spec 11 1 2123
spec 10 5 21748
subst 21747 17987 21746 21749 18016
= 21329 208
refl 9
law 21752
subst 21751 8 13 2123 21753
subst 21745 21746 17987 21750 21754
subst 20415 9 17987 21755 21376
intro 21756
gen 21757
mp 21736 21744 21758
gen 21759
mp 16 21733 21760
intro 21761
+ 6 208
s 20400
= 21763 21764
imp 10 21765
all 21766
+ 208 0
= 21768 3832
ind 10
+ 6 0
= 21771 1
subst 20355 1 3831 21692 20377
add0 208
law 21774
subst 21772 208 3832 21773 21775
mp 21769 21770 21776
+ 183 6
= 21778 1
s 7
s 17993
= 21781 1
s 9
s 21329
= 21784 208
refl 21783
law 21786
subst 21785 9 20400 21710 21787
= 21781 208
refl 21780
law 21790
subst 21789 7 9 2123 21791
subst 21782 21783 21764 21788 21792
addS 6 1
law 21794
subst 21779 21780 21764 21793 21795
intro 21796
gen 21797
mp 21767 21777 21798
gen 21799
mp 12 21762 21800
intro 21801
+ 0 208
= 21803 208
imp 3 21804
all 21805
= 6953 0
ind 3
mp 21807 21808 6955
+ 0 6
= 21810 1
s 2
s 9836
= 21813 208
refl 21812
law 21815
subst 21814 2 1 2123 21816
addS 0 1
law 21818
subst 21811 21812 208 21817 21819
intro 21820
gen 21821
mp 21806 21809 21822
mp 4 21802 21823"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((n0 + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n1) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n5)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n1 * n7)) = ((Nat.succ 0) + (n1 * n8))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n5) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n6)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + (n1 * n8)) = ((Nat.succ 0) + (n1 * n9))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n6 : Nat, (((n2 + n6) = n5) → False)) → False))) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((Nat.succ 0) + n3) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n4))))))))))) → ((((∀ n0 : Nat, ((((((Nat.succ 0) = 0) → (n0 = 0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ 0)) → False)) → False) → ((((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (Nat.succ 0)) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n2 + ((Nat.succ 0) * n3)) = ((Nat.succ 0) + ((Nat.succ 0) * n4))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = (Nat.succ 0)) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + ((Nat.succ 0) * n4)) = ((Nat.succ 0) + ((Nat.succ 0) * n5))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False))) → False)) → False)) → False)) → False) → (n0 = (Nat.succ 0)))) → ((((∀ n0 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n0 = 0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n2 + ((Nat.succ (Nat.succ 0)) * n3)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + ((Nat.succ (Nat.succ 0)) * n4)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False))) → False)) → False)) → False)) → False) → (n0 = (Nat.succ 0)))) → ((∀ n0 : Nat, ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n0 = 0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n2 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False))) → False)) → False)) → False)) → False) → (n0 = (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((n0 + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n1) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n1)))))))) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) ∧ (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n1)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n5)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n5))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) → (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n1 * n7)) = ((Nat.succ 0) + (n1 * n8)))))))))) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = n5)) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n6)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n6))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + (n1 * n8)) = ((Nat.succ 0) + (n1 * n9)))))))))) → (∃ n6 : Nat, ((n2 + n6) = n5))))))) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (((Nat.succ 0) + n3) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (n2 = n4))))))))))) ∧ ((∀ n0 : Nat, (((((Nat.succ 0) = 0) → (n0 = 0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ 0))) → (((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) ∧ (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (Nat.succ 0))) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n2 + ((Nat.succ 0) * n3)) = ((Nat.succ 0) + ((Nat.succ 0) * n4)))))))))) ∧ (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = (Nat.succ 0))) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + ((Nat.succ 0) * n4)) = ((Nat.succ 0) + ((Nat.succ 0) * n5)))))))))) → (∃ n2 : Nat, ((n0 + n2) = n1))))))) → (n0 = (Nat.succ 0)))) ∧ ((∀ n0 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n0 = 0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) → (((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) ∧ (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n2 + ((Nat.succ (Nat.succ 0)) * n3)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ 0)) * n4)))))))))) ∧ (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + ((Nat.succ (Nat.succ 0)) * n4)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ 0)) * n5)))))))))) → (∃ n2 : Nat, ((n0 + n2) = n1))))))) → (n0 = (Nat.succ 0)))) ∧ (∀ n0 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) = 0) → (n0 = 0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) ∧ (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n2 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)))))))))) ∧ (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5)))))))))) → (∃ n2 : Nat, ((n0 + n2) = n1))))))) → (n0 = (Nat.succ (Nat.succ 0))))))))) :=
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
