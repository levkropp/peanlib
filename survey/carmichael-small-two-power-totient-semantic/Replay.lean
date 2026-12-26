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
+ 4 2
z
s 83
s 84
= 82 85
imp 86 10
all 87
imp 88 10
+ 85 2
* 84 6
s 91
= 90 92
imp 93 10
all 94
imp 95 10
* 2 92
+ 97 84
= 14 98
imp 99 10
all 100
imp 101 10
imp 102 10
imp 96 103
imp 104 10
= 25 40
imp 106 10
all 107
imp 108 10
* 6 85
s 110
+ 111 2
s 24
* 113 0
s 114
= 112 115
imp 116 10
all 117
imp 118 10
* 2 115
+ 120 110
= 4 121
imp 122 10
all 123
imp 124 10
imp 125 10
imp 119 126
imp 127 10
imp 64 128
imp 109 129
all 130
all 131
v n5
s 133
+ 134 2
s 26
* 136 6
s 137
= 135 138
imp 139 10
all 140
imp 141 10
* 2 138
+ 143 133
= 14 144
imp 145 10
all 146
imp 147 10
imp 148 10
imp 142 149
imp 150 10
imp 151 10
imp 132 152
imp 153 10
imp 154 10
imp 105 155
imp 156 10
imp 157 10
all 158
imp 159 10
imp 160 10
all 161
imp 162 10
= 14 83
= 6 83
imp 164 165
+ 84 2
= 167 0
imp 168 10
all 169
imp 170 10
= 167 14
imp 172 10
all 173
imp 174 10
* 6 2
= 176 26
imp 177 10
all 178
imp 179 10
= 176 0
imp 181 10
all 182
imp 183 10
= 2 84
imp 184 185
imp 180 186
all 187
* 6 26
s 189
+ 190 2
= 191 115
imp 192 10
all 193
imp 194 10
+ 120 189
= 4 196
imp 197 10
all 198
imp 199 10
imp 200 10
imp 195 201
imp 202 10
imp 64 203
imp 109 204
all 205
all 206
= 3 138
imp 208 10
all 209
imp 210 10
+ 143 0
= 14 212
imp 213 10
all 214
imp 215 10
imp 216 10
imp 211 217
imp 218 10
imp 219 10
imp 207 220
imp 221 10
imp 222 10
imp 105 223
imp 224 10
imp 225 10
all 226
imp 227 10
imp 228 10
all 229
imp 230 10
* 26 6
+ 14 232
* 26 2
+ 84 234
= 233 235
imp 236 10
all 237
imp 238 10
imp 239 10
all 240
imp 241 10
imp 231 242
imp 188 243
all 244
all 245
imp 246 10
imp 175 247
imp 248 10
= 167 6
imp 250 10
all 251
imp 252 10
= 176 33
imp 254 10
all 255
imp 256 10
imp 257 186
all 258
= 25 33
imp 260 10
all 261
imp 262 10
imp 263 204
all 264
all 265
* 134 6
s 267
= 3 268
imp 269 10
all 270
imp 271 10
* 2 268
+ 273 0
= 14 274
imp 275 10
all 276
imp 277 10
imp 278 10
imp 272 279
imp 280 10
imp 281 10
imp 266 282
imp 283 10
imp 284 10
imp 105 285
imp 286 10
imp 287 10
all 288
imp 289 10
imp 290 10
all 291
imp 292 10
* 33 6
+ 14 294
* 33 2
+ 84 296
= 295 297
imp 298 10
all 299
imp 300 10
imp 301 10
all 302
imp 303 10
imp 293 304
imp 259 305
all 306
all 307
imp 308 10
imp 253 309
imp 310 10
+ 0 2
= 312 6
imp 313 10
all 314
imp 315 10
imp 311 316
all 317
imp 318 10
imp 249 319
imp 320 10
imp 171 321
imp 322 10
imp 166 323
imp 324 10
= 167 92
imp 326 10
all 327
imp 328 10
+ 97 83
= 14 330
imp 331 10
all 332
imp 333 10
imp 334 10
imp 329 335
imp 336 10
= 176 40
imp 338 10
all 339
imp 340 10
imp 341 186
all 342
s 31
+ 344 2
= 345 115
imp 346 10
all 347
imp 348 10
+ 120 31
= 4 350
imp 351 10
all 352
imp 353 10
imp 354 10
imp 349 355
imp 356 10
imp 343 357
imp 343 10
= 32 115
imp 360 10
all 361
imp 362 10
+ 120 6
= 4 364
imp 365 10
all 366
imp 367 10
imp 368 10
imp 363 369
imp 370 10
imp 359 371
imp 372 10
imp 358 373
imp 374 10
imp 64 375
imp 263 376
all 377
all 378
imp 379 282
imp 380 10
imp 381 10
imp 337 382
imp 383 10
imp 384 10
all 385
imp 386 10
imp 387 10
all 388
imp 389 10
= 6 2
imp 390 391
imp 325 392
imp 163 393
imp 89 394
all 395
all 396
all 397
all 398
imp 399 10
imp 81 400
imp 401 10"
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
s 51
+ 747 1
* 51 5
s 749
= 748 750
imp 751 89
all 752
imp 753 89
* 1 750
+ 755 51
= 17 756
imp 757 89
all 758
imp 759 89
imp 760 89
imp 754 761
imp 762 89
= 184 0
imp 764 89
all 765
imp 766 89
* 5 542
s 768
+ 769 1
s 183
* 771 127
s 772
= 770 773
imp 774 89
all 775
imp 776 89
* 1 773
+ 778 768
= 142 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 777 784
imp 785 89
imp 355 786
imp 767 787
all 788
all 789
= 695 750
imp 791 89
all 792
imp 793 89
+ 755 127
= 17 795
imp 796 89
all 797
imp 798 89
imp 799 89
imp 794 800
imp 801 89
imp 802 89
imp 790 803
imp 804 89
imp 805 89
imp 763 806
imp 807 89
imp 808 89
all 809
imp 810 89
imp 811 89
all 812
imp 813 89
= 1 51
imp 814 815
all 816
all 817
s 542
= 184 819
imp 820 89
all 821
imp 822 89
* 5 549
s 824
+ 825 1
= 826 773
imp 827 89
all 828
imp 829 89
+ 778 824
= 142 831
imp 832 89
all 833
imp 834 89
imp 835 89
imp 830 836
imp 837 89
imp 355 838
imp 823 839
all 840
all 841
s 591
* 843 5
s 844
= 695 845
imp 846 89
all 847
imp 848 89
* 1 845
+ 850 127
= 17 851
imp 852 89
all 853
imp 854 89
imp 855 89
imp 849 856
imp 857 89
imp 858 89
imp 842 859
imp 860 89
imp 861 89
imp 763 862
imp 863 89
imp 864 89
all 865
imp 866 89
imp 867 89
all 868
imp 869 89
= 184 549
imp 871 89
all 872
imp 873 89
* 5 720
s 875
+ 876 1
= 877 773
imp 878 89
all 879
imp 880 89
+ 778 875
= 142 882
imp 883 89
all 884
imp 885 89
imp 886 89
imp 881 887
imp 888 89
imp 355 889
imp 874 890
all 891
all 892
* 593 5
s 894
= 695 895
imp 896 89
all 897
imp 898 89
* 1 895
+ 900 127
= 17 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 899 906
imp 907 89
imp 908 89
imp 893 909
imp 910 89
imp 911 89
imp 763 912
imp 913 89
imp 914 89
all 915
imp 916 89
imp 917 89
all 918
imp 919 89
* 1 127
= 5 921
imp 922 89
imp 920 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 870 928
all 929
all 930
all 931
= 592 895
imp 933 89
all 934
imp 935 89
+ 900 142
= 17 937
imp 938 89
all 939
imp 940 89
imp 941 89
imp 936 942
imp 943 89
imp 944 89
imp 893 945
imp 946 89
imp 947 89
imp 763 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 953 89
all 954
imp 955 89
imp 920 119
imp 956 957
all 958
all 959
all 960
all 961
* 183 720
s 963
= 7 964
imp 965 89
all 966
imp 967 89
v n9
* 1 964
+ 970 5
= 969 971
imp 972 89
all 973
imp 974 89
imp 975 89
imp 968 976
imp 977 89
imp 978 558
imp 541 979
all 980
all 981
= 184 127
imp 983 89
all 984
imp 985 89
= 394 673
imp 987 89
all 988
imp 989 89
imp 990 89
imp 671 991
imp 992 89
imp 993 558
imp 986 994
imp 982 995
all 996
all 997
all 998
all 999
all 1000
all 1001
all 1002
imp 713 839
all 1004
all 1005
imp 709 89
imp 1006 1007
imp 1008 89
imp 1009 89
imp 763 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
* 127 394
s 1019
+ 1020 1
= 1021 845
imp 1022 89
all 1023
imp 1024 89
+ 850 1019
= 17 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1025 1031
imp 1032 89
imp 1033 89
imp 842 1034
imp 1035 89
imp 1036 89
imp 763 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
imp 1018 1045
all 1046
all 1047
all 1048
* 5 394
s 1050
+ 1051 1
= 1052 773
imp 1053 89
all 1054
imp 1055 89
+ 778 1050
= 142 1057
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
imp 1056 1062
imp 1063 89
imp 355 1064
imp 767 1065
all 1066
all 1067
imp 763 89
imp 1068 1069
imp 1070 89
imp 1071 89
imp 763 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
all 1080
= 184 51
imp 1082 89
all 1083
imp 1084 89
imp 1085 1065
all 1086
all 1087
* 747 5
s 1089
= 695 1090
imp 1091 89
all 1092
imp 1093 89
* 1 1090
+ 1095 127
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
imp 763 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
all 1115
= 184 747
imp 1117 89
all 1118
imp 1119 89
imp 1120 1065
all 1121
all 1122
* 127 127
s 1124
+ 1125 1
s 747
* 1127 5
s 1128
= 1126 1129
imp 1130 89
all 1131
imp 1132 89
* 1 1129
+ 1134 1124
= 17 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1133 1140
imp 1141 89
imp 1142 89
imp 1123 1143
imp 1144 89
imp 1145 89
imp 763 1146
imp 1147 89
imp 1148 89
all 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
all 1154
+ 69 1
= 1156 127
imp 1157 89
imp 453 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 259 1166
all 1167
all 1168
= 17 0
= 5 0
imp 1170 1171
= 7 142
imp 1173 89
all 1174
imp 1175 89
+ 378 1
= 1177 142
imp 1178 89
imp 1176 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 523 1184
imp 1185 89
imp 1172 1186
imp 1187 89
imp 1160 1188
all 1189
all 1190
all 1191
all 1192
imp 1171 206
imp 255 1163
imp 1195 89
imp 1194 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
all 1201
all 1202
= 1 127
imp 1170 1204
+ 268 5
= 1206 142
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
imp 453 1211
imp 1212 89
imp 523 1213
imp 1214 89
imp 1205 1215
imp 1216 89
imp 1160 1217
all 1218
all 1219
all 1220
all 1221
= 1 17
imp 1171 1223
+ 70 5
= 1225 127
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
imp 409 1230
imp 1231 89
imp 255 1232
imp 1233 89
imp 1224 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
all 1239
all 1240
= 747 0
= 1 5
imp 1242 1243
= 246 747
imp 1245 89
all 1246
imp 1247 89
= 7 747
imp 1249 89
all 1250
imp 1251 89
* 747 1
+ 1253 5
= 1254 17
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
imp 1252 1259
imp 1260 89
imp 1248 1261
imp 1262 89
imp 1244 1263
imp 1264 89
imp 207 815
imp 1265 1266
all 1267
all 1268
+ 1 1
= 5 1270
imp 1271 89
all 1272
imp 1273 89
= 1253 5
imp 1275 89
all 1276
imp 1277 89
imp 1274 1278
imp 1278 1274
imp 1280 89
imp 1279 1281
imp 1282 89
all 1283
imp 231 89
all 1285
imp 1286 89
imp 1287 206
all 1288
= 268 18
imp 1290 89
all 1291
imp 1292 89
= 268 5
imp 1294 89
all 1295
imp 1296 89
imp 1293 1297
imp 272 1298
all 1299
all 1300
all 1301
imp 1293 272
imp 1297 1303
all 1304
all 1305
all 1306
+ 17 163
+ 0 268
= 1308 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
= 70 5
imp 1317 89
all 1318
imp 1319 89
imp 1316 1320
all 1321
all 1322
* 142 5
+ 127 1324
* 142 1
+ 17 1326
= 1325 1327
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
all 1332
imp 1333 89
+ 17 1324
+ 127 1326
= 1335 1336
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 1334 1343
all 1344
all 1345
all 1346
= 695 394
imp 1348 89
all 1349
imp 1350 89
* 142 127
+ 1352 17
= 1353 394
imp 1354 89
imp 1351 1355
imp 1356 89
= 7 394
imp 1358 89
all 1359
imp 1360 89
+ 1324 1
= 1362 394
imp 1363 89
imp 1361 1364
imp 1365 89
= 127 5
= 17 1
imp 1368 89
imp 1367 1369
imp 1370 89
imp 1366 1371
imp 1357 1372
all 1373
all 1374
all 1375
all 1376
all 1377
all 1378
imp 1217 1160
imp 1188 1380
imp 523 1381
all 1382
all 1383
all 1384
all 1385
imp 1217 1157
imp 1188 1387
all 1388
all 1389
all 1390
all 1391
+ 142 268
= 1308 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1236 1400
all 1401
all 1402
all 1403
imp 207 123
imp 1320 1405
all 1406
all 1407
+ 17 142
* 394 5
+ 1409 1410
+ 17 127
* 394 1
+ 1412 1413
= 1411 1414
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
+ 142 1410
+ 127 1413
= 1422 1423
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1421 1430
all 1431
all 1432
all 1433
all 1434
imp 1430 1421
all 1436
all 1437
all 1438
all 1439
imp 1320 1316
all 1441
all 1442
+ 127 17
+ 1444 1326
= 1325 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1452 1297
imp 1297 1452
imp 1454 89
imp 1453 1455
imp 1456 89
all 1457
all 1458
all 1459
+ 1412 1
= 1461 5
imp 1462 89
all 1463
imp 1464 89
imp 201 1465
imp 1334 1466
all 1467
all 1468
all 1469
+ 5 127
= 184 1471
imp 1472 89
all 1473
imp 1474 89
imp 1475 123
imp 1334 1476
all 1477
all 1478
all 1479
imp 453 119
imp 986 1481
imp 1334 1482
all 1483
all 1484
all 1485
+ 127 1410
+ 17 1413
= 1487 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
= 1422 1488
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1495 1502
imp 1430 1503
all 1504
all 1505
all 1506
all 1507
+ 17 268
= 1308 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
all 1516
all 1517
* 0 5
+ 127 1519
+ 17 48
= 1520 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 119
imp 119 1528
imp 1530 89
imp 1529 1531
imp 1532 89
all 1533
all 1534
= 142 0
= 5 127
imp 1536 1537
= 246 394
imp 1539 89
all 1540
imp 1541 89
+ 1413 17
= 1543 142
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
imp 541 1548
imp 1549 89
imp 1542 1550
imp 1551 89
imp 1538 1552
imp 1553 89
imp 1536 1223
+ 1413 5
= 1556 127
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 1361 1561
imp 1562 89
imp 1542 1563
imp 1564 89
imp 1555 1565
imp 1566 89
* 542 5
+ 394 1568
* 542 1
+ 142 1570
= 1569 1571
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1578 119
imp 119 1578
imp 1580 89
imp 1579 1581
imp 1582 89
imp 1567 1583
imp 1554 1584
all 1585
all 1586
all 1587
all 1588
all 1589
imp 1170 1537
+ 268 17
= 1592 142
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
imp 986 1597
imp 1598 89
imp 523 1599
imp 1600 89
imp 1591 1601
imp 1602 89
imp 1217 119
imp 1603 1604
all 1605
all 1606
all 1607
all 1608
= 1225 0
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
imp 409 1614
imp 1615 89
imp 255 1616
imp 1617 89
imp 1194 1618
imp 1619 89
imp 1620 206
all 1621
all 1622
= 70 127
imp 1624 89
all 1625
imp 1626 89
imp 206 1627
imp 1627 206
imp 1629 89
imp 1628 1630
imp 1631 89
imp 1236 1632
all 1633
all 1634
all 1635
+ 142 69
+ 127 70
= 1637 1638
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1171 1204
= 1225 142
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 409 1651
imp 1652 89
imp 255 1653
imp 1654 89
imp 1646 1655
imp 1656 89
imp 1657 1223
all 1658
imp 201 1659
imp 1645 1660
all 1661
all 1662
all 1663
imp 1265 206
all 1665
imp 1274 1666
imp 1666 1274
imp 1668 89
imp 1667 1669
imp 1670 89
all 1671
imp 1274 89
imp 1265 815
all 1674
imp 1673 1675
imp 1675 1673
imp 1677 89
imp 1676 1678
imp 1679 89
all 1680
+ 1089 51
= 1253 1682
imp 1683 89
all 1684
all 1685
imp 1685 89
imp 1687 89
all 1688
= 1682 1270
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
all 1694
+ 1253 51
= 5 1696
imp 1697 89
all 1698
imp 1699 89
imp 1673 1700
imp 1700 1673
imp 1702 89
imp 1701 1703
imp 1704 89
all 1705
imp 298 815
imp 446 1707
all 1708
imp 446 815
imp 298 1710
all 1711
imp 1709 1712
all 1713
all 1714
= 48 5
imp 1716 89
all 1717
imp 1718 89
imp 1719 206
all 1720
imp 298 119
imp 1320 1722
all 1723
all 1724
= 59 51
imp 1726 89
all 1727
imp 1728 89
imp 1729 815
all 1730
+ 378 51
= 59 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 1707
all 1737
all 1738
all 1739
= 59 747
imp 1741 89
all 1742
imp 1743 89
imp 1744 1707
all 1745
imp 1746 1700
imp 1700 1746
imp 1748 89
imp 1747 1749
imp 1750 89
all 1751
imp 1320 1297
imp 272 1753
all 1754
all 1755
all 1756
imp 527 1707
all 1758
imp 1709 1759
imp 272 1760
all 1761
all 1762
all 1763
= 1326 127
imp 1765 89
all 1766
imp 1767 89
imp 1334 1495
imp 1768 1769
all 1770
all 1771
all 1772
all 1773
* 127 142
+ 1775 69
+ 51 70
= 1776 1777
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 1709
all 1785
all 1786
all 1787
s 1127
= 1789 0
imp 1790 206
= 246 1789
imp 1792 89
all 1793
imp 1794 89
= 59 1789
imp 1796 89
all 1797
imp 1798 89
imp 1799 1710
all 1800
imp 874 787
all 1802
all 1803
imp 1804 909
imp 1805 89
imp 1806 89
imp 763 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
* 1789 5
+ 17 1816
* 1789 1
+ 51 1818
= 1817 1819
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1815 1826
imp 1801 1827
all 1828
all 1829
imp 1830 89
imp 259 1831
imp 1832 89
imp 1833 123
all 1834
imp 1835 89
imp 1833 1836
imp 1837 89
imp 1795 1838
imp 1839 89
imp 1791 1840
imp 1841 89
= 1 747
imp 1842 1843
all 1844
= 246 750
imp 1846 89
all 1847
imp 1848 89
+ 755 0
= 17 1850
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
imp 1849 1855
imp 1856 89
= 59 549
imp 1858 89
all 1859
imp 1860 89
imp 1861 1710
all 1862
s 6
+ 1864 1
= 1865 773
imp 1866 89
all 1867
imp 1868 89
+ 778 6
= 142 1870
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
imp 1869 1875
imp 1876 89
imp 1863 1877
imp 1863 89
= 7 773
imp 1880 89
all 1881
imp 1882 89
+ 778 5
= 142 1884
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
imp 1883 1889
imp 1890 89
imp 1879 1891
imp 1892 89
imp 1878 1893
imp 1894 89
imp 355 1895
imp 767 1896
all 1897
all 1898
imp 1899 803
imp 1900 89
imp 1901 89
imp 1857 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1910 206
all 1911
all 1912
= 59 720
imp 1914 89
all 1915
imp 1916 89
imp 1917 1710
all 1918
imp 1919 1877
imp 1919 89
imp 1921 1891
imp 1922 89
imp 1920 1923
imp 1924 89
imp 355 1925
imp 823 1926
all 1927
all 1928
imp 1929 859
imp 1930 89
imp 1931 89
imp 1857 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
= 59 969
imp 1941 89
all 1942
imp 1943 89
imp 1944 1710
all 1945
imp 1946 1877
imp 1946 89
imp 1948 1891
imp 1949 89
imp 1947 1950
imp 1951 89
imp 355 1952
imp 874 1953
all 1954
all 1955
imp 1956 909
imp 1957 89
imp 1958 89
imp 1857 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 527 815
imp 398 1968
all 1969
imp 1970 209
imp 1970 89
imp 1972 119
imp 1973 89
imp 1971 1974
imp 1975 89
imp 1976 89
imp 1967 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1940 1982
all 1983
all 1984
all 1985
imp 1956 945
imp 1987 89
imp 1988 89
imp 1857 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1967 119
imp 1997 1998
all 1999
all 2000
all 2001
all 2002
imp 874 1926
all 2004
all 2005
imp 2006 945
imp 2007 89
imp 2008 89
imp 1857 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 2006 909
imp 2018 89
imp 2019 89
imp 1857 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 119
imp 2017 2029
all 2030
all 2031
all 2032
= 59 542
imp 2034 89
all 2035
imp 2036 89
imp 2037 1710
all 2038
imp 2039 1877
imp 2039 89
imp 2041 1891
imp 2042 89
imp 2040 2043
imp 2044 89
imp 355 2045
imp 767 2046
all 2047
all 2048
imp 1857 89
imp 2049 2050
imp 2051 89
imp 2052 89
imp 1857 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
all 2061
imp 713 1926
all 2063
all 2064
imp 2065 1007
imp 2066 89
imp 2067 89
imp 1857 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 527 1710
all 2077
imp 2078 89
imp 2079 1940
imp 2076 2080
all 2081
all 2082
all 2083
s 313
+ 2085 1
= 2086 845
imp 2087 89
all 2088
imp 2089 89
+ 850 313
= 17 2091
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
imp 2090 2096
imp 2097 89
imp 2098 89
imp 1929 2099
imp 2100 89
imp 2101 89
imp 1857 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2078 2110
imp 2076 2111
all 2112
all 2113
all 2114
imp 2076 89
all 2116
imp 2117 89
all 2118
all 2119
s 549
= 184 2121
imp 2122 89
all 2123
imp 2124 89
imp 2125 1953
all 2126
all 2127
s 593
* 2129 5
s 2130
= 695 2131
imp 2132 89
all 2133
imp 2134 89
* 1 2131
+ 2136 127
= 17 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 2135 2142
imp 2143 89
imp 2144 89
imp 2128 2145
imp 2146 89
imp 2147 89
imp 1857 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
= 1 6
imp 1970 2157
imp 1972 1243
imp 2159 89
imp 2158 2160
imp 2161 89
imp 2156 2162
imp 1997 2163
all 2164
all 2165
all 2166
all 2167
imp 298 298
imp 102 2169
all 2170
imp 2171 89
imp 92 2172
imp 2173 89
imp 2174 89
imp 102 2175
imp 2176 89
all 2177
imp 446 298
imp 527 2179
all 2180
imp 2181 89
imp 298 2182
imp 2183 89
imp 2184 89
imp 446 2185
imp 2186 89
imp 527 298
imp 446 2188
all 2189
imp 2190 89
imp 446 2191
imp 2192 89
imp 2193 89
imp 298 2194
imp 2195 89
imp 2187 2196
all 2197
all 2198
all 2199
imp 398 298
imp 527 2201
all 2202
imp 2203 89
imp 527 2204
imp 2205 89
imp 2206 89
imp 446 2207
imp 2208 89
imp 446 2201
all 2210
imp 2211 89
imp 527 2212
imp 2213 89
imp 2214 89
imp 298 2215
imp 2216 89
imp 2209 2217
imp 1430 2218
all 2219
all 2220
all 2221
all 2222
= 127 0
= 5 17
imp 2224 2225
= 184 142
imp 2227 89
all 2228
imp 2229 89
+ 1326 17
= 2231 127
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2230 2236
imp 2237 89
imp 389 2238
imp 2239 89
imp 2226 2240
imp 2241 89
imp 398 2188
all 2243
imp 2244 89
imp 446 2245
imp 2246 89
imp 2247 89
imp 527 2248
imp 2249 89
imp 2217 2250
imp 2242 2251
all 2252
all 2253
all 2254
all 2255
imp 2187 89
all 2257
imp 2258 89
imp 405 2259
all 2260
all 2261
all 2262
all 2259
all 2264
* 378 1
= 2266 163
imp 2267 89
all 2268
imp 2269 89
imp 1320 2270
all 2271
all 2272
all 2273
imp 1170 89
imp 2270 1320
imp 2275 2276
all 2277
all 2278
all 2279
= 268 394
imp 2281 89
all 2282
imp 2283 89
= 268 142
imp 2285 89
all 2286
imp 2287 89
imp 398 527
imp 2037 2289
all 2290
imp 2291 89
imp 2288 2292
imp 2293 89
imp 2294 89
imp 2284 2295
imp 2296 89
* 17 394
= 59 2298
imp 2299 89
all 2300
imp 2301 89
* 17 142
= 59 2303
imp 2304 89
all 2305
imp 2306 89
* 17 127
= 59 2308
imp 2309 89
all 2310
imp 2311 89
imp 2307 2312
imp 2302 2313
imp 2297 2314
all 2315
all 2316
all 2317
all 2318
all 2319
imp 119 1320
all 2321
all 2322
= 55 17
imp 2324 89
all 2325
imp 2326 89
imp 298 1729
imp 446 2328
all 2329
imp 2330 89
imp 97 2331
imp 2332 89
imp 2333 89
imp 2327 2334
imp 2335 89
imp 1709 2336
all 2337
all 2338
= 59 378
imp 2340 89
all 2341
imp 2342 89
imp 2343 446
imp 446 2343
imp 2345 89
imp 2344 2346
imp 2347 89
imp 1712 2348
all 2349
all 2350
all 2351
imp 298 1968
all 2353
imp 2343 298
imp 298 2343
imp 2356 89
imp 2355 2357
imp 2358 89
imp 2354 2359
all 2360
all 2361
all 2362
= 59 1352
imp 2364 89
all 2365
imp 2366 89
imp 2367 1707
all 2368
imp 1709 89
imp 1759 2370
imp 2371 89
imp 2369 2372
imp 2372 2369
imp 2374 89
imp 2373 2375
imp 2376 89
all 2377
all 2378
all 2379
* 969 720
= 59 2381
imp 2382 89
all 2383
imp 2384 89
imp 2385 1710
all 2386
imp 2387 1877
imp 2387 89
imp 2389 1891
imp 2390 89
imp 2388 2391
imp 2392 89
imp 355 2393
imp 713 2394
all 2395
all 2396
imp 2397 1007
imp 2398 89
imp 2399 89
imp 1857 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2076 2408
all 2409
all 2410
imp 1320 2411
all 2412
all 2413
imp 1297 1293
imp 272 2415
all 2416
all 2417
all 2418
= 59 1444
imp 2420 89
all 2421
imp 2422 89
imp 2423 815
imp 446 2424
all 2425
imp 2426 1709
imp 1709 2426
imp 2428 89
imp 2427 2429
imp 2430 89
all 2431
all 2432
imp 713 1896
all 2434
all 2435
imp 2436 1007
imp 2437 89
imp 2438 89
imp 1857 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 713 1953
all 2448
all 2449
imp 2450 1007
imp 2451 89
imp 2452 89
imp 1857 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
+ 720 542
= 184 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 1953
all 2467
all 2468
+ 394 127
s 2470
+ 2471 1
+ 542 142
s 2473
* 2474 5
s 2475
= 2472 2476
imp 2477 89
all 2478
imp 2479 89
* 1 2476
+ 2481 2470
= 17 2482
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 2480 2487
imp 2488 89
imp 2489 89
imp 2469 2490
imp 2491 89
imp 2492 89
imp 1857 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2461 2501
all 2502
all 2503
imp 2447 2504
all 2505
all 2506
* 394 549
= 184 2508
imp 2509 89
all 2510
imp 2511 89
imp 2512 1926
all 2513
all 2514
s 1775
+ 2516 1
* 1020 5
s 2518
= 2517 2519
imp 2520 89
all 2521
imp 2522 89
* 1 2519
+ 2524 1775
= 17 2525
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
imp 2523 2530
imp 2531 89
imp 2532 89
imp 2515 2533
imp 2534 89
imp 2535 89
imp 1857 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
all 2544
imp 2447 2545
all 2546
all 2547
imp 298 1730
all 2549
imp 89 89
imp 2550 2551
imp 2551 2550
imp 2553 89
imp 2552 2554
imp 2555 89
all 2556
imp 1242 206
imp 1744 1710
all 2559
+ 17 1089
+ 51 1253
= 2561 2562
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 1815 2569
imp 2560 2570
all 2571
all 2572
imp 2573 89
imp 259 2574
imp 2575 89
imp 2576 123
all 2577
imp 2578 89
imp 2576 2579
imp 2580 89
imp 1248 2581
imp 2582 89
imp 2558 2583
imp 2584 89
imp 2585 815
all 2586
imp 2560 1877
imp 2560 89
imp 2589 1891
imp 2590 89
imp 2588 2591
imp 2592 89
imp 355 2593
imp 1120 2594
all 2595
all 2596
= 695 1129
imp 2598 89
all 2599
imp 2600 89
+ 1134 127
= 17 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 2601 2607
imp 2608 89
imp 2609 89
imp 2597 2610
imp 2611 89
imp 2612 89
imp 1857 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 815
all 2622
+ 127 749
+ 17 55
= 2624 2625
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
all 2632
all 2633
= 51 0
imp 2635 206
= 246 51
imp 2637 89
all 2638
imp 2639 89
imp 1729 1710
all 2641
+ 17 749
+ 51 55
= 2643 2644
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 1815 2651
imp 2642 2652
all 2653
all 2654
imp 2655 89
imp 259 2656
imp 2657 89
imp 2658 123
all 2659
imp 2660 89
imp 2658 2661
imp 2662 89
imp 2640 2663
imp 2664 89
imp 2636 2665
imp 2666 89
imp 2667 815
all 2668
imp 1729 1707
all 2670
imp 2671 2551
imp 2551 2671
imp 2673 89
imp 2672 2674
imp 2675 89
all 2676
imp 2642 1877
imp 2642 89
imp 2679 1891
imp 2680 89
imp 2678 2681
imp 2682 89
imp 355 2683
imp 1085 2684
all 2685
all 2686
imp 2687 1104
imp 2688 89
imp 2689 89
imp 1857 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 815
all 2699
= 143 747
imp 2701 89
all 2702
imp 2703 89
= 184 720
imp 2705 89
all 2706
imp 2707 89
* 5 747
s 2709
+ 2710 1
= 2711 773
imp 2712 89
all 2713
imp 2714 89
+ 778 2709
= 142 2716
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
imp 2715 2721
imp 2722 89
imp 355 2723
imp 2708 2724
all 2725
all 2726
+ 593 1
* 819 5
s 2729
= 2728 2730
imp 2731 89
all 2732
imp 2733 89
* 1 2730
+ 2735 394
= 17 2736
imp 2737 89
all 2738
imp 2739 89
imp 2740 89
imp 2734 2741
imp 2742 89
imp 2743 89
imp 2727 2744
imp 2745 89
imp 2746 89
imp 763 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2708 787
all 2756
all 2757
= 695 2730
imp 2759 89
all 2760
imp 2761 89
+ 2735 127
= 17 2763
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
imp 2762 2768
imp 2769 89
imp 2770 89
imp 2758 2771
imp 2772 89
imp 2773 89
imp 763 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
+ 17 1568
+ 51 1570
= 2783 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2782 2791
imp 2039 2792
all 2793
all 2794
imp 2795 89
imp 255 2796
imp 2797 89
* 549 5
+ 17 2799
* 549 1
+ 51 2801
= 2800 2802
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 1815 2809
imp 1863 2810
all 2811
all 2812
imp 2813 89
imp 259 2814
imp 2815 89
imp 2816 136
all 2817
imp 2818 89
imp 2798 2819
imp 2820 89
imp 523 2821
imp 2822 89
imp 1172 2823
imp 2824 89
imp 2825 2029
imp 2755 2826
imp 2704 2827
all 2828
all 2829
all 2830
all 2831
hyp
mp 746 2833 2833
= 143 51
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
= 127 747
= 17 1789
+ 1127 1
= 2842 895
imp 2843 89
all 2844
imp 2845 89
+ 900 747
= 17 2847
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
imp 2846 2852
imp 2853 89
imp 2854 89
imp 2006 2855
imp 2856 89
imp 2857 89
imp 1857 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2708 1953
all 2867
all 2868
= 592 2730
imp 2870 89
all 2871
imp 2872 89
+ 2735 142
= 17 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2873 2879
imp 2880 89
imp 2881 89
imp 2869 2882
imp 2883 89
imp 2884 89
imp 1857 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2869 2771
imp 2894 89
imp 2895 89
imp 1857 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 119
imp 2893 2905
= 184 969
imp 2907 89
all 2908
imp 2909 89
v n10
= 59 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 1710
all 2916
imp 2917 1877
imp 2917 89
imp 2919 1891
imp 2920 89
imp 2918 2921
imp 2922 89
imp 355 2923
imp 2910 2924
all 2925
all 2926
* 2121 5
s 2928
= 592 2929
imp 2930 89
all 2931
imp 2932 89
* 1 2929
+ 2934 142
= 17 2935
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 2933 2940
imp 2941 89
imp 2942 89
imp 2927 2943
imp 2944 89
imp 2945 89
imp 1857 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
= 695 2929
imp 2955 89
all 2956
imp 2957 89
+ 2934 127
= 17 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 2958 2964
imp 2965 89
imp 2966 89
imp 2927 2967
imp 2968 89
imp 2969 89
imp 1857 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 119
imp 2954 2979
all 2980
spec 2032 17 2833
spec 2981 1 2982
spec 2906 747 2983
mp 2028 2984 2833
imp 541 2046
all 2986
all 2987
* 313 5
s 2989
= 2842 2990
imp 2991 89
all 2992
imp 2993 89
* 1 2990
+ 2995 747
= 17 2996
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 2994 3001
imp 3002 89
imp 3003 89
imp 2988 3004
imp 3005 89
imp 3006 89
imp 1857 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
refl 17
law 3016
subst 1204 17 1789 2833 3017
* 747 747
= 3019 1
+ 51 51
+ 51 3021
+ 51 3022
= 1 1789
= 1789 1
+ 3022 51
= 3026 1
+ 3021 51
+ 51 3028
= 3029 246
+ 3021 1
+ 51 246
= 3031 3032
+ 51 5
+ 3034 1
+ 51 8
= 3035 3036
all 3037
spec 23 51 2833
spec 3038 51 3039
spec 3033 51 3040
refl 3029
law 3042
subst 3030 3028 3022 3041 3043
+ 3022 1
+ 51 3031
= 3045 3046
spec 3038 3021 3039
spec 3047 51 3048
subst 3027 3029 3023 3044 3049
s 3022
= 1 3026
+ 3022 0
s 3053
= 3054 208
add0 3022
law 3056
refl 3054
law 3058
subst 3055 3053 3022 3057 3059
addS 3022 0
law 3061
subst 3027 3054 3051 3060 3062
refl 3026
law 3064
subst 3052 3026 3051 3063 3065
= 1789 208
= 1127 1
s 3021
= 1 3028
= 3028 1
+ 3021 0
s 3072
= 3073 208
add0 3021
law 3075
refl 3073
law 3077
subst 3074 3072 3021 3076 3078
addS 3021 0
law 3080
subst 3071 3073 3069 3079 3081
refl 3028
law 3083
subst 3070 3028 3069 3082 3084
= 1127 208
= 1 3021
= 3021 1
+ 51 0
s 3089
= 3090 208
add0 51
law 3092
refl 3090
law 3094
subst 3091 3089 51 3093 3095
addS 51 0
law 3097
subst 3088 3090 747 3096 3098
refl 3021
law 3100
subst 3087 3021 747 3099 3101
refl 1127
law 3103
subst 3086 747 3021 3102 3104
subst 3068 3069 3028 3085 3105
subst 3068 3028 3022 3041 3106
refl 1789
law 3108
subst 3067 1127 3022 3107 3109
subst 3025 3051 3026 3066 3110
subst 3025 3026 3023 3050 3111
subst 3024 1789 3023 3112 3109
* 3021 3021
= 3114 1
+ 3021 3021
spec 3033 3021 3040
* 51 3021
+ 3118 3118
= 3119 1
+ 3021 3118
= 3121 3031
= 3118 1
* 51 51
+ 3124 3124
= 3125 1
+ 51 3124
= 3127 246
spec 56 51 2833
refl 3127
law 3130
subst 3128 3124 51 3129 3131
+ 1 3124
= 3125 3133
refl 3125
law 3135
subst 3134 3124 51 3129 3136
subst 3126 3127 3021 3132 3137
* 51 246
+ 3124 55
= 3139 3140
* 51 8
+ 749 55
= 3142 3143
all 3144
spec 74 51 2833
spec 3145 51 3146
spec 3141 51 3147
subst 3123 3125 3021 3138 3148
refl 3121
law 3150
subst 3122 3118 3021 3149 3151
+ 1 3118
= 3119 3153
refl 3119
law 3155
subst 3154 3118 3021 3149 3156
subst 3120 3121 3116 3152 3157
* 3021 1
+ 55 55
= 3159 3160
* 3034 1
+ 55 59
= 3162 3163
all 3164
spec 80 51 2833
spec 3165 51 3166
spec 3161 3021 3167
subst 3115 3119 3116 3158 3168
subst 3115 3116 3023 3117 3169
* 3021 747
= 3171 3159
refl 3171
law 3173
subst 3172 747 3021 3102 3174
* 1 747
= 3019 3176
refl 3019
law 3178
subst 3177 747 3021 3102 3179
subst 3020 3171 3114 3175 3180
subst 3020 3114 3023 3170 3181
subst 3020 3023 1789 3113 3182
= 184 3019
imp 3184 89
all 3185
imp 3186 89
= 59 3019
imp 3188 89
all 3189
imp 3190 89
imp 3191 1710
all 3192
imp 3193 1877
imp 3193 89
imp 3195 1891
imp 3196 89
imp 3194 3197
imp 3198 89
imp 355 3199
imp 3187 3200
all 3201
all 3202
s 3019
* 3204 5
s 3205
= 695 3206
imp 3207 89
all 3208
imp 3209 89
* 1 3206
+ 3211 127
= 17 3212
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
imp 3210 3217
imp 3218 89
imp 3219 89
imp 3203 3220
imp 3221 89
imp 3222 89
imp 1857 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
* 747 51
= 3232 1
refl 747
law 3234
subst 1843 747 3021 3102 3235
* 3021 51
= 3237 1
spec 3161 51 3167
subst 3238 3125 3021 3138 3239
= 3232 52
refl 3232
law 3242
subst 3241 747 3021 3102 3243
subst 3233 3237 3021 3240 3244
subst 3233 3021 747 3236 3245
imp 3187 2594
all 3247
all 3248
s 3232
+ 3250 1
= 3251 3206
imp 3252 89
all 3253
imp 3254 89
+ 3211 3232
= 17 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3255 3261
imp 3262 89
imp 3263 89
imp 3249 3264
imp 3265 89
imp 3266 89
imp 1857 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3249 3220
imp 3276 89
imp 3277 89
imp 1857 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 3286 3231
imp 713 2594
all 3288
all 3289
imp 3290 1007
imp 3291 89
imp 3292 89
imp 1857 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 713 3200
all 3302
all 3303
imp 3304 1007
imp 3305 89
imp 3306 89
imp 1857 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3301 3315
all 3316
= 1253 747
imp 3318 89
all 3319
imp 3320 89
* 747 720
= 59 3322
imp 3323 89
all 3324
imp 3325 89
imp 3326 1710
all 3327
imp 3328 1877
imp 3328 89
imp 3330 1891
imp 3331 89
imp 3329 3332
imp 3333 89
imp 355 3334
imp 713 3335
all 3336
all 3337
imp 3338 1007
imp 3339 89
imp 3340 89
imp 1857 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 2076 3349
all 3350
all 3351
imp 1278 3352
spec 2413 747 2833
spec 3353 747 3354
spec 92 747 2833
mp 3321 3355 3356
spec 3317 3019 3357
spec 3287 3232 3358
* 394 747
= 184 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 2594
all 3365
all 3366
* 127 51
s 3368
+ 3369 1
* 127 747
s 3371
* 3372 5
s 3373
= 3370 3374
imp 3375 89
all 3376
imp 3377 89
* 1 3374
+ 3379 3368
= 17 3380
imp 3381 89
all 3382
imp 3383 89
imp 3384 89
imp 3378 3385
imp 3386 89
imp 3387 89
imp 3367 3388
imp 3389 89
imp 3390 89
imp 1857 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
= 748 1129
imp 3400 89
all 3401
imp 3402 89
+ 1134 51
= 17 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
imp 3403 3409
imp 3410 89
imp 3411 89
imp 2597 3412
imp 3413 89
imp 3414 89
imp 1857 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
= 2517 3374
imp 3424 89
all 3425
imp 3426 89
+ 3379 1775
= 17 3428
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 3427 3433
imp 3434 89
imp 3435 89
imp 3367 3436
imp 3437 89
imp 3438 89
imp 1857 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
all 3447
imp 2621 3448
spec 2547 747 2833
spec 3449 51 3450
imp 1744 1730
all 3452
imp 1085 2594
all 3454
all 3455
= 246 1090
imp 3457 89
all 3458
imp 3459 89
+ 1095 0
= 17 3461
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
imp 3460 3466
imp 3467 89
imp 3468 89
imp 3456 3469
imp 3470 89
imp 3471 89
imp 1857 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3456 1104
imp 3481 89
imp 3482 89
imp 1857 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
= 2086 1129
imp 3492 89
all 3493
imp 3494 89
+ 1134 313
= 17 3496
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
imp 3495 3501
imp 3502 89
imp 3503 89
imp 2597 3504
imp 3505 89
imp 3506 89
imp 1857 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3453 3515
imp 3491 3516
imp 823 2594
all 3518
all 3519
imp 3520 2099
imp 3521 89
imp 3522 89
imp 1857 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 2560 3531
imp 3301 3532
all 3533
spec 2114 747 2833
spec 3534 51 3535
spec 3517 0 3536
imp 102 815
imp 1744 3538
all 3539
imp 3540 89
imp 767 2594
all 3542
all 3543
imp 3544 2050
imp 3545 89
imp 3546 89
imp 1857 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3544 803
imp 3556 89
imp 3557 89
imp 1857 3558
imp 3559 89
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3541 3491
imp 3566 3567
imp 3520 859
imp 3569 89
imp 3570 89
imp 1857 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 2589 3579
imp 3301 3580
all 3581
spec 2083 747 2833
spec 3582 0 3583
spec 3568 0 3584
spec 2061 747 2833
mp 3555 3585 3586
= 747 51
= 51 747
= 748 747
imp 3590 89
all 3591
imp 3592 89
= 748 5
imp 3594 89
all 3595
imp 3596 89
= 51 1
imp 3598 89
imp 3597 3599
spec 204 51 2833
spec 3600 747 3601
spec 107 747 2833
mp 3593 3602 3603
subst 1843 747 51 2833 3235
mp 3589 3604 3605
intro 3606
= 1253 0
imp 3608 89
all 3609
imp 3610 89
spec 3539 747 2833
mp 3321 3612 3356
spec 102 747 2833
mp 3611 3613 3614
mp 3588 3607 3615
intro 3616
mp 3541 3587 3617
mp 3480 3537 3618
imp 3453 2551
imp 2551 3453
imp 3621 89
imp 3620 3622
spec 2556 747 2833
mp 3621 2833 2833
intro 3625
intro 3626
mp 3623 3624 3627
intro 3628
dne 3629
intro 2833
mp 2551 3630 3631
mp 3453 3619 3632
mp 3423 3451 3633
spec 3399 747 3634
mp 3275 3359 3635
subst 3231 3232 747 3246 3636
subst 3015 3019 1789 3183 3637
subst 3015 1789 17 3018 3638
mp 2866 2985 3639
refl 1
law 3641
subst 1243 1 747 3640 3642
imp 1790 1171
imp 2782 1826
imp 1801 3645
all 3646
all 3647
imp 3648 89
imp 255 3649
imp 3650 89
imp 1833 136
all 3652
imp 3653 89
imp 3651 3654
imp 3655 89
imp 1795 3656
imp 3657 89
imp 3644 3658
imp 3659 89
spec 1844 5 2833
imp 206 1170
imp 2910 787
all 3663
all 3664
imp 3665 2967
imp 3666 89
imp 3667 89
imp 763 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
+ 51 1326
= 1335 3677
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3676 3684
imp 2078 3685
all 3686
all 3687
imp 3688 89
imp 523 3689
imp 3690 89
imp 398 1710
all 3692
+ 17 1410
+ 51 1413
= 3694 3695
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 1815 3702
imp 3693 3703
all 3704
all 3705
imp 3706 89
imp 259 3707
imp 3708 89
imp 3709 665
all 3710
imp 3711 89
imp 3691 3712
imp 3713 89
imp 259 3714
imp 3715 89
imp 3662 3716
imp 3717 89
subst 3718 17 1789 2833 2833
mp 3660 3661 3719
subst 1368 747 1 3643 3720
intro 3721
imp 1120 2724
all 3723
all 3724
s 1789
+ 3726 1
= 3727 1129
imp 3728 89
all 3729
imp 3730 89
+ 1134 1789
= 17 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3731 3737
imp 3738 89
imp 3739 89
imp 3725 3740
imp 3741 89
imp 3742 89
imp 763 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
= 2728 1129
imp 3752 89
all 3753
imp 3754 89
+ 1134 394
= 17 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 3755 3761
imp 3762 89
imp 3763 89
imp 3725 3764
imp 3765 89
imp 3766 89
imp 763 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
+ 819 1
= 3776 1129
imp 3777 89
all 3778
imp 3779 89
+ 1134 542
= 17 3781
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
imp 3780 3786
imp 3787 89
imp 3788 89
imp 3725 3789
imp 3790 89
imp 3791 89
imp 763 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3725 2610
imp 3801 89
imp 3802 89
imp 763 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
= 127 1
imp 3811 3812
imp 3800 3813
= 592 1129
imp 3815 89
all 3816
imp 3817 89
+ 1134 142
= 17 3819
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
imp 3818 3824
imp 3825 89
imp 3826 89
imp 3725 3827
imp 3828 89
imp 3829 89
imp 763 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3811 119
imp 3838 3839
all 3840
imp 874 2724
all 3842
all 3843
imp 3844 945
imp 3845 89
imp 3846 89
imp 763 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3844 909
imp 3856 89
imp 3857 89
imp 763 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 119
imp 3855 3867
all 3868
all 3869
spec 961 747 2833
spec 3870 747 3871
spec 3841 17 3872
spec 3814 1789 3873
imp 541 2724
all 3875
all 3876
= 3776 2990
imp 3878 89
all 3879
imp 3880 89
+ 2995 542
= 17 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3881 3887
imp 3888 89
imp 3889 89
imp 3877 3890
imp 3891 89
imp 3892 89
imp 763 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
subst 3901 127 747 2833 2833
mp 3775 3874 3902
spec 1154 747 2833
subst 3811 3019 1789 3183 3904
mp 3751 3903 3905
mp 2841 3722 3906
intro 3907
= 748 142
imp 3909 89
all 3910
imp 3911 89
+ 394 1
= 3913 5
imp 3914 89
all 3915
imp 3916 89
= 8 394
imp 3918 89
all 3919
imp 3920 89
= 142 1
imp 3921 3922
imp 3917 3923
spec 229 127 2833
spec 3924 747 3925
mp 2704 3926 2833
imp 3917 89
imp 3928 1361
spec 589 127 2833
spec 3929 51 3930
mp 2839 3931 2833
mp 3912 3927 3932
mp 2840 3908 3933
mp 119 2833 3934
intro 3935
imp 2224 89
= 127 51
= 17 747
spec 2622 1 2833
= 592 2990
imp 3941 89
all 3942
imp 3943 89
+ 2995 142
= 17 3945
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
imp 3944 3950
imp 3951 89
imp 3952 89
imp 2988 3953
imp 3954 89
imp 3955 89
imp 1857 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
subst 3964 17 747 2833 2833
mp 2621 3940 3965
subst 1243 1 51 3966 3642
imp 1242 1171
imp 2782 2569
imp 2560 3969
all 3970
all 3971
imp 3972 89
imp 255 3973
imp 3974 89
imp 2576 136
all 3976
imp 3977 89
imp 3975 3978
imp 3979 89
imp 1248 3980
imp 3981 89
imp 3968 3982
imp 3983 89
spec 2586 5 2833
subst 3718 17 747 2833 2833
mp 3984 3985 3986
subst 1368 51 1 3967 3987
intro 3988
imp 1085 2724
all 3990
all 3991
= 2842 1090
imp 3993 89
all 3994
imp 3995 89
+ 1095 747
= 17 3997
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
imp 3996 4002
imp 4003 89
imp 4004 89
imp 3992 4005
imp 4006 89
imp 4007 89
imp 763 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
= 2728 1090
imp 4017 89
all 4018
imp 4019 89
+ 1095 394
= 17 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4020 4026
imp 4027 89
imp 4028 89
imp 3992 4029
imp 4030 89
imp 4031 89
imp 763 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
= 3776 1090
imp 4041 89
all 4042
imp 4043 89
+ 1095 542
= 17 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4044 4050
imp 4051 89
imp 4052 89
imp 3992 4053
imp 4054 89
imp 4055 89
imp 763 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 3992 1104
imp 4065 89
imp 4066 89
imp 763 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4075 3812
imp 4064 4076
= 592 1090
imp 4078 89
all 4079
imp 4080 89
+ 1095 142
= 17 4082
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
imp 4081 4087
imp 4088 89
imp 4089 89
imp 3992 4090
imp 4091 89
imp 4092 89
imp 763 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4075 119
imp 4101 4102
all 4103
spec 3870 51 3871
spec 4104 17 4105
spec 4077 747 4106
subst 3901 127 51 2833 2833
mp 4040 4107 4108
spec 1115 747 2833
mp 4016 4109 4110
mp 3939 3989 4111
intro 4112
spec 3924 51 3925
mp 2838 4114 2833
= 0 127
imp 4116 89
= 2 142
imp 4118 89
all 4119
imp 4120 89
= 0 1
imp 4122 89
imp 4123 259
imp 112 4124
spec 225 0 2833
spec 4125 127 4126
spec 112 127 2833
mp 4121 4127 4128
refl 0
law 4130
subst 206 0 127 2833 4131
mp 2224 2833 4132
intro 4133
mp 4117 4129 4134
mp 389 4115 4135
mp 3938 4113 4136
mp 119 2833 4137
intro 4138
= 17 51
spec 2699 1 2833
subst 3964 17 51 2833 2833
mp 2698 4141 4142
subst 1243 1 51 4143 3642
imp 2635 1171
imp 2782 2651
imp 2642 4146
all 4147
all 4148
imp 4149 89
imp 255 4150
imp 4151 89
imp 2658 136
all 4153
imp 4154 89
imp 4152 4155
imp 4156 89
imp 2640 4157
imp 4158 89
imp 4145 4159
imp 4160 89
spec 2668 5 2833
subst 3718 17 51 2833 2833
mp 4161 4162 4163
subst 1368 51 1 4144 4164
intro 4165
imp 767 2724
all 4167
all 4168
= 2728 750
imp 4170 89
all 4171
imp 4172 89
+ 755 394
= 17 4174
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
imp 4173 4179
imp 4180 89
imp 4181 89
imp 4169 4182
imp 4183 89
imp 4184 89
imp 763 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4169 803
imp 4194 89
imp 4195 89
imp 763 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 815
spec 817 747 2833
spec 4205 17 4206
subst 3901 127 0 2833 2833
mp 4193 4207 4208
mp 4140 4166 4209
mp 119 2833 4210
intro 4211
mp 3937 4139 4212
intro 4213
dne 4214
mp 119 2833 4215
intro 4216
mp 2839 3936 4217
intro 4218
dne 4219
intro 4220
intro 4221
intro 4222
intro 4223
gen 4224
gen 4225
gen 4226
gen 4227
mp 2832 2834 4228
intro 4229
intro 4230
= 748 1090
imp 4232 89
all 4233
imp 4234 89
+ 1095 51
= 17 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
imp 4235 4241
imp 4242 89
imp 4243 89
imp 2687 4244
imp 4245 89
imp 4246 89
imp 1857 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 2687 4090
imp 4256 89
imp 4257 89
imp 1857 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 2698 119
imp 4266 4267
all 4268
imp 874 2684
all 4270
all 4271
imp 4272 945
imp 4273 89
imp 4274 89
imp 1857 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4272 909
imp 4284 89
imp 4285 89
imp 1857 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 119
imp 4283 4295
all 4296
all 4297
spec 2002 51 2833
spec 4298 51 4299
spec 4269 1 4300
spec 4268 51 4301
mp 2698 4302 2833
imp 1729 3538
all 4304
imp 767 2684
all 4306
all 4307
imp 4308 2050
imp 4309 89
imp 4310 89
imp 1857 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4308 803
imp 4320 89
imp 4321 89
imp 1857 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
= 2086 1090
imp 4331 89
all 4332
imp 4333 89
+ 1095 313
= 17 4335
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
imp 4334 4340
imp 4341 89
imp 4342 89
imp 2687 4343
imp 4344 89
imp 4345 89
imp 1857 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
imp 4305 4354
imp 4330 4355
imp 713 2684
all 4357
all 4358
imp 4359 1007
imp 4360 89
imp 4361 89
imp 1857 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 823 2684
all 4371
all 4372
imp 4373 2099
imp 4374 89
imp 4375 89
imp 1857 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 2642 4384
imp 4370 4385
all 4386
spec 2114 51 2833
spec 4387 0 4388
spec 4356 0 4389
spec 2061 51 2833
mp 4319 4390 4391
imp 4305 2551
imp 2551 4305
imp 4394 89
imp 4393 4395
spec 2676 0 2833
mp 4394 2833 2833
intro 4398
intro 4399
mp 4396 4397 4400
intro 4401
dne 4402
mp 2551 4403 3631
mp 4305 4392 4404
mp 4255 4303 4405
intro 4406
gen 4407
mp 2700 4231 4408
intro 4409
intro 3631
mp 2672 2833 4411
spec 1730 1 2833
mp 1729 4413 2833
intro 4414
intro 4415
gen 4416
intro 4417
mp 2673 4412 4418
intro 4419
gen 4420
mp 2677 4410 4421
intro 4422
= 8 51
imp 4424 89
all 4425
imp 4426 89
spec 229 1 2833
spec 228 51 4428
imp 1085 787
all 4430
all 4431
imp 4432 1104
imp 4433 89
imp 4434 89
imp 763 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 2651
imp 2642 4444
all 4445
all 4446
imp 4447 89
imp 2640 4448
imp 4449 89
mp 2664 2833 2833
intro 4451
intro 4452
mp 2666 2833 4453
intro 4454
dne 4455
= 3089 51
spec 2638 0 2833
mp 4457 4458 3093
intro 4459
mp 2640 4456 4460
mp 2660 2833 2833
intro 4462
intro 4463
mp 2662 4461 4464
intro 4465
dne 4466
spec 2659 51 4467
mp 2640 2833 4460
spec 2633 1 2833
spec 2632 51 4470
intro 4471
intro 4472
gen 4473
gen 4474
mp 4447 4469 4475
intro 4476
mp 4450 4468 4477
mp 4427 4429 4478
mp 2658 2833 2833
intro 4480
intro 4481
mp 2662 4461 4482
intro 4483
dne 4484
mp 259 2833 2833
intro 4486
intro 4487
mp 2657 4485 4488
intro 4489
dne 4490
mp 259 4479 4491
intro 4492
gen 4493
mp 2669 4423 4494
intro 4495
+ 5 55
= 2643 4497
imp 4498 89
all 4499
imp 4500 89
spec 2630 1 2833
+ 1 749
= 4497 4503
spec 4499 5 2833
= 2643 1
* 51 17
+ 5 4507
= 1 4508
= 4508 8
spec 56 5 2833
refl 4503
law 4512
subst 4510 749 5 4511 4513
subst 4509 4503 13 4514 4513
= 25 42
spec 15 5 2833
spec 4516 1 4517
= 2643 25
spec 56 1 2833
refl 4497
law 4521
subst 4519 55 1 4520 4522
subst 4506 8 13 4518 4523
subst 4506 13 4503 4515 4524
mp 4504 4505 4525
intro 4526
mp 4501 4502 4527
intro 4528
gen 4529
gen 4530
mp 2634 4496 4531
intro 4532
imp 2597 3827
imp 4534 89
imp 4535 89
imp 1857 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 2621 119
imp 4544 4545
all 4546
imp 874 2594
all 4548
all 4549
imp 4550 945
imp 4551 89
imp 4552 89
imp 1857 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4550 909
imp 4562 89
imp 4563 89
imp 1857 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4572 119
imp 4561 4573
all 4574
all 4575
spec 2002 747 2833
spec 4576 747 4577
spec 4547 1 4578
spec 4546 51 4579
mp 2621 4580 2833
mp 3423 4581 3633
intro 4582
gen 4583
mp 2623 4533 4584
intro 4585
imp 4443 2569
imp 2560 4587
all 4588
all 4589
imp 4590 89
imp 2640 4591
imp 4592 89
mp 2582 2833 2833
intro 4594
intro 4595
mp 2584 2833 4596
intro 4597
dne 4598
= 3021 747
spec 1246 51 2833
mp 4600 4601 3236
intro 4602
mp 1248 4599 4603
mp 2578 2833 2833
intro 4605
intro 4606
mp 2580 4604 4607
intro 4608
dne 4609
spec 2577 51 4610
= 17 1696
imp 4612 89
all 4613
imp 4614 89
imp 2560 4615
imp 4615 2560
imp 4617 89
imp 4616 4618
spec 1751 5 2833
mp 4616 2833 2833
intro 4621
intro 4622
mp 4619 4620 4623
intro 4624
dne 4625
mp 2560 4626 2833
+ 127 1089
= 4628 2562
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
* 747 0
+ 17 4636
= 4637 2562
imp 4638 89
all 4639
imp 4640 89
spec 4633 0 2833
+ 5 4636
= 4643 2562
spec 4639 1 2833
= 4637 1
= 1682 1
+ 51 1270
+ 51 1089
= 1 4649
= 4649 246
= 1089 1
* 3021 5
= 4653 1
+ 749 749
= 4655 1
+ 1 55
+ 5 749
= 4658 8
refl 4657
law 4660
subst 4659 55 1 4520 4661
= 4655 4503
refl 3160
law 4664
subst 4663 55 1 4520 4665
subst 4656 4657 1270 4662 4666
spec 3161 1 3167
subst 4654 3160 1270 4667 4668
= 1089 64
refl 1253
law 4671
subst 4670 747 3021 3102 4672
subst 4652 3159 1270 4669 4673
refl 2562
law 4675
subst 4651 1253 1270 4674 4676
subst 4650 2562 4648 4677 4676
+ 1270 51
+ 5 5
+ 4680 51
= 4681 1
+ 1 246
+ 5 246
= 4684 3036
spec 34 1 2833
spec 33 51 4686
spec 4685 1 4687
+ 1 51
+ 1 4689
+ 5 51
+ 5 4691
= 4692 8
spec 15 1 2833
spec 14 51 4694
refl 4690
law 4696
subst 4693 4689 246 4695 4697
+ 4680 1
+ 5 8
= 4699 4700
spec 23 1 2833
spec 22 1 4702
spec 4701 51 4703
subst 4682 4690 4683 4698 4704
subst 4682 4683 4648 4688 4705
= 1682 4689
refl 1696
law 4708
subst 4707 1253 1270 4674 4709
subst 4647 4679 4648 4706 4710
subst 4647 4648 2562 4678 4711
subst 3812 1696 2562 4712 2833
subst 1368 17 2562 4713 2833
+ 5 0
add0 5
law 4716
= 4637 25
= 4636 1
* 3021 0
mul0 3021
law 4721
* 1 0
= 4636 4723
refl 4636
law 4725
subst 4724 747 3021 3102 4726
subst 4719 4720 0 4722 4727
refl 4643
law 4729
subst 4718 4636 0 4728 4730
subst 4646 4715 5 4717 4731
subst 4646 5 2562 4714 4732
mp 4644 4645 4733
intro 4734
mp 4641 4642 4735
intro 4736
mp 4635 2833 4737
intro 4738
gen 4739
mp 4614 4627 4740
intro 4741
dne 4742
intro 4743
imp 4432 4090
imp 4745 89
imp 4746 89
imp 763 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 1085 839
all 4756
all 4757
imp 4758 4090
imp 4759 89
imp 4760 89
imp 763 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4758 1104
imp 4770 89
imp 4771 89
imp 763 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 4780 119
imp 4769 4781
imp 1085 890
all 4783
all 4784
imp 4785 4090
imp 4786 89
imp 4787 89
imp 763 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4785 1104
imp 4797 89
imp 4798 89
imp 763 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 4807 119
imp 4796 4808
all 4809
* 5 969
s 4811
+ 4812 1
= 4813 773
imp 4814 89
all 4815
imp 4816 89
+ 778 4811
= 142 4818
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
imp 4817 4823
imp 4824 89
imp 355 4825
imp 874 4826
all 4827
all 4828
imp 4829 945
imp 4830 89
imp 4831 89
imp 763 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4829 909
imp 4841 89
imp 4842 89
imp 763 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 119
imp 4840 4852
all 4853
all 4854
spec 961 5 2833
spec 4855 51 4856
spec 4810 1 4857
spec 4782 5 4858
mp 4443 4859 2833
spec 1115 5 2833
mp 4755 4860 4861
mp 1243 4744 4862
intro 4863
intro 4864
gen 4865
gen 4866
mp 4590 4469 4867
intro 4868
mp 4593 4611 4869
mp 4427 4429 4870
mp 2576 2833 2833
intro 4872
intro 4873
mp 2580 4604 4874
intro 4875
dne 4876
mp 2575 4877 4488
intro 4878
dne 4879
mp 259 4871 4880
intro 4881
gen 4882
mp 2587 4586 4883
intro 4884
mp 2552 2833 4411
mp 2553 4886 4418
intro 4887
gen 4888
mp 2557 4885 4889
intro 4890
* 593 549
= 184 4892
imp 4893 89
all 4894
imp 4895 89
imp 4896 1926
all 4897
all 4898
+ 458 1
* 414 5
s 4901
= 4900 4902
imp 4903 89
all 4904
imp 4905 89
* 1 4902
+ 4907 457
= 17 4908
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
imp 4906 4913
imp 4914 89
imp 4915 89
imp 4899 4916
imp 4917 89
imp 4918 89
imp 1857 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 2544 4927
all 4928
* 0 542
= 184 4930
imp 4931 89
all 4932
imp 4933 89
imp 4934 1896
all 4935
all 4936
* 0 127
s 4938
+ 4939 1
* 0 142
s 4941
* 4942 5
s 4943
= 4940 4944
imp 4945 89
all 4946
imp 4947 89
* 1 4944
+ 4949 4938
= 17 4950
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
imp 4948 4955
imp 4956 89
imp 4957 89
imp 4937 4958
imp 4959 89
imp 4960 89
imp 1857 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
ind 2544
imp 541 1926
all 4971
all 4972
+ 4942 1
= 4974 2990
imp 4975 89
all 4976
imp 4977 89
+ 2995 4941
= 17 4979
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
imp 4978 4984
imp 4985 89
imp 4986 89
imp 4973 4987
imp 4988 89
imp 4989 89
imp 1857 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
* 0 17
= 1 4999
spec 49 5 2833
refl 1519
law 5002
subst 5000 1519 0 5001 5003
imp 767 1926
all 5005
all 5006
imp 5007 803
imp 5008 89
imp 5009 89
imp 1857 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
= 1 1519
spec 49 1 2833
refl 48
law 5021
subst 5019 48 0 5020 5022
spec 2061 5 2833
subst 5018 0 48 5023 5024
subst 4998 0 1519 5004 5025
mp 4969 4970 5026
imp 541 1953
all 5028
all 5029
* 591 394
s 5031
+ 5032 1
= 5033 2990
imp 5034 89
all 5035
imp 5036 89
+ 2995 5031
= 17 5038
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
imp 5037 5043
imp 5044 89
imp 5045 89
imp 5030 5046
imp 5047 89
imp 5048 89
imp 1857 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
* 1 17
+ 17 5058
* 208 17
* 5 127
+ 127 5061
= 5062 1
+ 5058 17
* 6 127
= 1 5065
= 5065 1
* 246 17
* 3034 127
= 5069 1
+ 1 127
= 128 5071
spec 15 17 2833
spec 5072 5058 5073
+ 4507 5058
* 51 127
+ 5076 5061
+ 1 5061
= 5077 5078
spec 56 17 2833
refl 5075
law 5081
subst 5079 4507 17 5080 5082
spec 3165 1 3166
spec 3164 17 5084
subst 5070 5075 5059 5083 5085
subst 5070 5059 5064 5074 5086
= 5065 921
= 6 1
= 1 4691
= 4691 1
+ 1 0
s 5092
s 4715
= 5094 208
add0 1
law 5096
refl 5093
law 5098
subst 5095 5092 1 5097 5099
addS 1 0
law 5101
subst 5091 5093 208 5100 5102
refl 4689
law 5104
subst 5090 4689 208 5103 5105
subst 5089 4689 246 4695 5106
refl 5060
law 5108
subst 5088 208 246 5107 5109
subst 5067 5068 5064 5087 5110
subst 5066 5060 5064 5111 5109
subst 5063 5064 5060 5112 5074
* 542 720
+ 720 5114
= 184 5115
imp 5116 89
all 5117
imp 5118 89
imp 5119 1953
all 5120
all 5121
* 142 542
+ 542 5123
s 5124
* 5125 5
s 5126
= 695 5127
imp 5128 89
all 5129
imp 5130 89
* 1 5127
+ 5132 127
= 17 5133
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 5131 5138
imp 5139 89
imp 5140 89
imp 5122 5141
imp 5142 89
imp 5143 89
imp 1857 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
+ 5 64
* 208 5
* 5 17
+ 17 5155
= 5156 1
+ 64 5
* 6 17
= 1 5159
= 5159 1
* 246 5
* 3034 17
= 5163 1
spec 4516 64 4517
+ 749 64
+ 4507 5155
+ 1 5155
= 5167 5168
refl 5166
law 5170
subst 5169 749 5 4511 5171
spec 3164 5 5084
subst 5164 5166 5153 5172 5173
subst 5164 5153 5158 5165 5174
= 5159 5058
refl 5154
law 5177
subst 5176 208 246 5107 5178
subst 5161 5162 5158 5175 5179
subst 5160 5154 5158 5180 5178
subst 5157 5158 5154 5181 5165
= 184 5114
imp 5183 89
all 5184
imp 5185 89
imp 5186 1953
all 5187
all 5188
s 5123
* 5190 5
s 5191
= 695 5192
imp 5193 89
all 5194
imp 5195 89
* 1 5192
+ 5197 127
= 17 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 5196 5203
imp 5204 89
imp 5205 89
imp 5189 5206
imp 5207 89
imp 5208 89
imp 1857 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
= 2472 5127
imp 5218 89
all 5219
imp 5220 89
+ 5132 2470
= 17 5222
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
imp 5221 5227
imp 5228 89
imp 5229 89
imp 5122 5230
imp 5231 89
imp 5232 89
imp 1857 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5217 5241
imp 713 2924
all 5243
all 5244
imp 5245 1007
imp 5246 89
imp 5247 89
imp 1857 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
+ 969 542
= 184 5257
imp 5258 89
all 5259
imp 5260 89
imp 5261 2924
all 5262
all 5263
+ 542 127
s 5265
+ 5266 1
+ 549 142
s 5268
* 5269 5
s 5270
= 5267 5271
imp 5272 89
all 5273
imp 5274 89
* 1 5271
+ 5276 5265
= 17 5277
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 5275 5282
imp 5283 89
imp 5284 89
imp 5264 5285
imp 5286 89
imp 5287 89
imp 1857 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5256 5296
all 5297
v n11
= 59 5299
imp 5300 89
all 5301
imp 5302 89
imp 5303 1710
all 5304
imp 5305 1877
imp 5305 89
imp 5307 1891
imp 5308 89
imp 5306 5309
imp 5310 89
imp 355 5311
imp 713 5312
all 5313
all 5314
imp 5315 1007
imp 5316 89
imp 5317 89
imp 1857 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
+ 2911 542
= 184 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 5312
all 5332
all 5333
+ 720 142
s 5335
* 5336 5
s 5337
= 2472 5338
imp 5339 89
all 5340
imp 5341 89
* 1 5338
+ 5343 2470
= 17 5344
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
imp 5342 5349
imp 5350 89
imp 5351 89
imp 5334 5352
imp 5353 89
imp 5354 89
imp 1857 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5326 5363
all 5364
all 5365
imp 2904 5366
spec 2506 17 2833
spec 5367 5 5368
mp 2017 5369 2833
spec 5298 5058 5370
spec 5242 64 5371
mp 2544 5372 2833
subst 5152 5153 5154 5182 5373
subst 5057 5059 5060 5113 5374
intro 5375
gen 5376
mp 4929 5027 5377
intro 5378
gen 5379
gen 5380
mp 2548 4891 5381
intro 5382
imp 823 1953
all 5384
all 5385
imp 5386 859
imp 5387 89
imp 5388 89
imp 1857 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
+ 720 819
= 184 5398
imp 5399 89
all 5400
imp 5401 89
imp 5402 1953
all 5403
all 5404
+ 542 591
s 5406
* 5407 5
s 5408
= 2472 5409
imp 5410 89
all 5411
imp 5412 89
* 1 5409
+ 5414 2470
= 17 5415
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
imp 5413 5420
imp 5421 89
imp 5422 89
imp 5405 5423
imp 5424 89
imp 5425 89
imp 1857 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 5397 5434
all 5435
imp 2503 5436
all 5437
+ 549 0
= 184 5439
imp 5440 89
all 5441
imp 5442 89
imp 5443 1926
all 5444
all 5445
+ 142 127
s 5447
+ 5448 1
+ 394 0
s 5450
* 5451 5
s 5452
= 5449 5453
imp 5454 89
all 5455
imp 5456 89
* 1 5453
+ 5458 5447
= 17 5459
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
imp 5457 5464
imp 5465 89
imp 5466 89
imp 5446 5467
imp 5468 89
imp 5469 89
imp 1857 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 5018 5478
all 5479
ind 2503
+ 720 0
= 184 5482
imp 5483 89
all 5484
imp 5485 89
imp 5486 1953
all 5487
all 5488
+ 542 0
s 5490
* 5491 5
s 5492
= 2472 5493
imp 5494 89
all 5495
imp 5496 89
* 1 5493
+ 5498 2470
= 17 5499
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
imp 5497 5504
imp 5505 89
imp 5506 89
imp 5489 5507
imp 5508 89
imp 5509 89
imp 1857 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5007 2050
imp 5519 89
imp 5520 89
imp 1857 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 767 1953
all 5530
all 5531
imp 5532 2050
imp 5533 89
imp 5534 89
imp 1857 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5532 803
imp 5544 89
imp 5545 89
imp 1857 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 5554 4122
imp 5543 5555
imp 767 2924
all 5557
all 5558
= 592 750
imp 5560 89
all 5561
imp 5562 89
+ 755 142
= 17 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 5563 5569
imp 5570 89
imp 5571 89
imp 5559 5572
imp 5573 89
imp 5574 89
imp 1857 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
imp 5580 89
all 5581
imp 5582 89
imp 5559 803
imp 5584 89
imp 5585 89
imp 1857 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 119
imp 5583 5595
all 5596
imp 874 5312
all 5598
all 5599
imp 5600 945
imp 5601 89
imp 5602 89
imp 1857 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
imp 5600 909
imp 5612 89
imp 5613 89
imp 1857 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5622 119
imp 5611 5623
all 5624
all 5625
spec 2002 17 2833
spec 5626 0 5627
spec 5597 0 5628
spec 5556 1 5629
spec 2061 17 2833
mp 5529 5630 5631
mp 5018 5632 2833
+ 5451 1
= 5634 2990
imp 5635 89
all 5636
imp 5637 89
+ 2995 5450
= 17 5639
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
imp 5638 5644
imp 5645 89
imp 5646 89
imp 5030 5647
imp 5648 89
imp 5649 89
imp 1857 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
+ 17 0
+ 127 0
= 1 5660
add0 17
law 5662
refl 5659
law 5664
subst 5661 5659 17 5663 5665
= 1 5659
refl 4715
law 5668
subst 5667 4715 5 4717 5669
subst 2904 5 4715 5670 2833
subst 5658 17 5659 5666 5671
subst 5518 0 1 5633 5672
intro 5673
gen 5674
mp 5480 5481 5675
imp 874 2924
all 5677
all 5678
imp 5679 909
imp 5680 89
imp 5681 89
imp 1857 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
all 5691
imp 5326 89
all 5693
imp 5694 89
spec 2119 127 2833
spec 5695 5 5696
+ 969 2121
= 184 5698
imp 5699 89
all 5700
imp 5701 89
imp 5702 2924
all 5703
all 5704
+ 2474 1
+ 549 593
s 5707
* 5708 5
s 5709
= 5706 5710
imp 5711 89
all 5712
imp 5713 89
* 1 5710
+ 5715 2473
= 17 5716
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
imp 5714 5721
imp 5722 89
imp 5723 89
imp 5705 5724
imp 5725 89
imp 5726 89
imp 1857 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
+ 969 549
= 184 5736
imp 5737 89
all 5738
imp 5739 89
imp 5740 2924
all 5741
all 5742
+ 549 394
s 5744
* 5745 5
s 5746
= 5267 5747
imp 5748 89
all 5749
imp 5750 89
* 1 5747
+ 5752 5265
= 17 5753
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
imp 5751 5758
imp 5759 89
imp 5760 89
imp 5743 5761
imp 5762 89
imp 5763 89
imp 1857 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 2037 1968
all 5773
imp 5774 89
s 720
+ 2911 5776
= 184 5777
imp 5778 89
all 5779
imp 5780 89
imp 5781 5312
all 5782
all 5783
+ 549 127
s 5785
+ 5786 1
s 5398
* 5788 5
s 5789
= 5787 5790
imp 5791 89
all 5792
imp 5793 89
* 1 5790
+ 5795 5785
= 17 5796
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
imp 5794 5801
imp 5802 89
imp 5803 89
imp 5784 5804
imp 5805 89
imp 5806 89
imp 1857 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5774 209
imp 5775 119
imp 5817 89
imp 5816 5818
imp 2125 2924
all 5820
all 5821
= 592 2131
imp 5823 89
all 5824
imp 5825 89
+ 2136 142
= 17 5827
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
imp 5826 5832
imp 5833 89
imp 5834 89
imp 5822 5835
imp 5836 89
imp 5837 89
imp 1857 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 2708 5312
all 5847
all 5848
imp 5849 2882
imp 5850 89
imp 5851 89
imp 1857 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
= 184 5776
imp 5861 89
all 5862
imp 5863 89
imp 5864 5312
all 5865
all 5866
s 819
* 5868 5
s 5869
= 695 5870
imp 5871 89
all 5872
imp 5873 89
* 1 5870
+ 5875 127
= 17 5876
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
imp 5874 5881
imp 5882 89
imp 5883 89
imp 5867 5884
imp 5885 89
imp 5886 89
imp 1857 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 398 815
imp 1861 5896
all 5897
imp 5898 2157
imp 5898 89
imp 5900 1243
imp 5901 89
imp 5899 5902
imp 5903 89
imp 5895 5904
imp 5860 5905
v n12
= 59 5907
imp 5908 89
all 5909
imp 5910 89
imp 5911 1710
all 5912
imp 5913 1877
imp 5913 89
imp 5915 1891
imp 5916 89
imp 5914 5917
imp 5918 89
imp 355 5919
imp 2910 5920
all 5921
all 5922
imp 5923 2943
imp 5924 89
imp 5925 89
imp 1857 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
all 5932
imp 5933 89
s 969
= 184 5935
imp 5936 89
all 5937
imp 5938 89
imp 5939 5920
all 5940
all 5941
s 2121
* 5943 5
s 5944
= 695 5945
imp 5946 89
all 5947
imp 5948 89
* 1 5945
+ 5950 127
= 17 5951
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 5949 5956
imp 5957 89
imp 5958 89
imp 5942 5959
imp 5960 89
imp 5961 89
imp 1857 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 2037 815
imp 1917 5971
all 5972
imp 5973 2157
imp 5973 89
imp 5975 1243
imp 5976 89
imp 5974 5977
imp 5978 89
imp 5970 5979
imp 5934 5980
all 5981
v n13
= 59 5983
imp 5984 89
all 5985
imp 5986 89
imp 5987 1710
all 5988
imp 5989 1877
imp 5989 89
imp 5991 1891
imp 5992 89
imp 5990 5993
imp 5994 89
imp 355 5995
imp 874 5996
all 5997
all 5998
imp 5999 945
imp 6000 89
imp 6001 89
imp 1857 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
all 6008
imp 6009 89
imp 2125 5996
all 6011
all 6012
imp 6013 2145
imp 6014 89
imp 6015 89
imp 1857 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6021 89
all 6022
imp 6023 89
imp 1944 1968
all 6025
imp 6026 2157
imp 6026 89
imp 6028 1243
imp 6029 89
imp 6027 6030
imp 6031 89
imp 6024 6032
imp 6010 6033
all 6034
all 6035
spec 2167 142 2833
spec 6036 17 6037
spec 5982 1 6038
spec 5906 5 6039
mp 5690 6040 2833
mp 5846 6041 2833
mp 5817 2833 2833
intro 6043
intro 6044
mp 5819 6042 6045
intro 6046
dne 6047
mp 5775 6048 2833
refl 5
law 6050
subst 1223 5 1 6049 6051
imp 541 5312
all 6053
all 6054
+ 5269 1
= 6056 2990
imp 6057 89
all 6058
imp 6059 89
+ 2995 5268
= 17 6061
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
imp 6060 6066
imp 6067 89
imp 6068 89
imp 6055 6069
imp 6070 89
imp 6071 89
imp 1857 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
s 148
+ 142 183
= 2471 1
+ 51 1409
+ 394 313
= 1 6085
= 6085 1
+ 51 17
+ 142 6088
+ 51 127
+ 394 6090
= 6091 1
+ 51 148
+ 51 2470
= 6094 246
+ 1 394
= 3913 6096
spec 15 142 2833
spec 6097 17 6098
refl 6093
law 6100
subst 6095 148 1409 6099 6101
+ 394 246
+ 51 3913
= 6103 6104
+ 542 8
+ 542 1
+ 5 6107
= 6106 6108
all 6109
spec 34 142 2833
spec 6110 51 6111
spec 6105 17 6112
subst 6092 6093 6084 6102 6113
= 6085 3913
= 313 1
+ 17 51
spec 5072 51 5073
+ 127 51
= 1 6119
= 6119 1
s 5659
s 5660
= 6123 208
refl 6122
law 6125
subst 6124 5659 17 5663 6126
addS 17 0
law 6128
subst 6121 6122 183 6127 6129
refl 6117
law 6131
subst 6120 6117 183 6130 6132
subst 6116 6117 6088 6118 6133
refl 6082
law 6135
subst 6115 183 6088 6134 6136
subst 6087 6089 6084 6114 6137
subst 6086 6082 6084 6138 6136
+ 1409 51
+ 127 394
+ 6141 51
= 6142 1
+ 51 142
+ 17 6144
+ 127 246
+ 51 128
= 6146 6147
+ 142 8
+ 5 143
= 6149 6150
all 6151
spec 34 17 2833
spec 6152 51 6153
spec 6148 142 6154
+ 142 51
+ 17 6156
+ 394 51
+ 127 6158
= 6159 128
spec 6097 51 6098
refl 6157
law 6162
subst 6160 6156 6144 6161 6163
+ 6141 1
+ 127 3913
= 6165 6166
+ 142 5
+ 6168 1
= 6169 6149
all 6170
spec 23 17 2833
spec 6171 142 6172
spec 6167 51 6173
subst 6143 6157 6145 6164 6174
subst 6143 6145 6084 6155 6175
s 1409
= 1 6142
+ 1409 0
s 6179
+ 6141 0
s 6181
= 6182 208
add0 1409
law 6184
refl 6180
law 6186
subst 6183 6179 1409 6185 6187
addS 1409 0
law 6189
subst 6143 6180 6177 6188 6190
refl 6140
law 6192
subst 6178 6140 6177 6191 6193
= 2471 208
refl 6081
law 6196
subst 6195 148 1409 6099 6197
subst 6083 6177 6140 6194 6198
subst 6083 6140 6084 6176 6199
subst 6083 6084 6082 6139 6200
+ 2911 720
s 6202
= 184 6203
imp 6204 89
all 6205
imp 6206 89
imp 6207 5312
all 6208
all 6209
s 2462
s 6211
* 6212 5
s 6213
= 695 6214
imp 6215 89
all 6216
imp 6217 89
* 1 6214
+ 6219 127
= 17 6220
imp 6221 89
all 6222
imp 6223 89
imp 6224 89
imp 6218 6225
imp 6226 89
imp 6227 89
imp 6210 6228
imp 6229 89
imp 6230 89
imp 1857 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
refl 128
law 6240
= 59 2473
imp 6242 89
all 6243
imp 6244 89
imp 6245 815
imp 2037 6246
all 6247
imp 6248 89
= 184 6202
imp 6250 89
all 6251
imp 6252 89
imp 6253 5312
all 6254
all 6255
* 6211 5
s 6257
= 695 6258
imp 6259 89
all 6260
imp 6261 89
* 1 6258
+ 6263 127
= 17 6264
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
imp 6262 6269
imp 6270 89
imp 6271 89
imp 6256 6272
imp 6273 89
imp 6274 89
imp 1857 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
= 59 5744
imp 6284 89
all 6285
imp 6286 89
imp 6287 815
imp 1861 6288
all 6289
imp 6290 89
imp 6291 6239
imp 6283 6292
imp 713 5920
all 6294
all 6295
imp 6296 1007
imp 6297 89
imp 6298 89
imp 1857 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 823 5920
all 6308
all 6309
imp 6310 859
imp 6311 89
imp 6312 89
imp 1857 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 1921 6321
imp 6307 6322
all 6323
spec 2083 142 2833
spec 6324 148 6325
spec 6293 128 6326
mp 5772 6327 2833
imp 6248 5774
imp 5774 6248
imp 6330 89
imp 6329 6331
+ 549 17
= 59 6333
imp 6334 89
all 6335
imp 6336 89
imp 6337 815
imp 1861 6338
all 6339
imp 1861 1707
all 6341
imp 6340 6342
imp 6342 6340
imp 6344 89
imp 6343 6345
imp 6346 89
spec 2432 142 2833
spec 6347 17 6348
mp 6329 2833 2833
intro 6350
intro 6351
mp 6332 6349 6352
intro 6353
dne 6354
mp 6248 6355 2833
mp 5774 2833 6356
intro 6357
mp 6249 6328 6358
subst 6239 128 128 6241 6359
subst 6080 6081 6082 6201 6360
subst 5815 1 5 6052 6361
mp 5735 2833 6362
intro 6363
mp 5816 2833 2833
intro 6365
intro 6366
mp 5819 6042 6367
intro 6368
dne 6369
mp 5774 6370 2833
subst 1223 5 208 6371 6051
+ 549 591
s 6373
+ 6374 1
= 6375 2990
imp 6376 89
all 6377
imp 6378 89
+ 2995 6373
= 17 6380
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
imp 6379 6385
imp 6386 89
imp 6387 89
imp 6055 6388
imp 6389 89
imp 6390 89
imp 1857 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
s 128
+ 127 208
s 6168
= 6402 1
+ 51 5071
+ 142 6
= 1 6405
= 6405 1
+ 142 3034
= 6408 1
+ 51 6168
= 6410 246
+ 1 142
= 143 6412
spec 15 127 2833
spec 6413 1 6414
refl 6147
law 6416
subst 6411 128 5071 6415 6417
+ 142 246
+ 51 143
= 6419 6420
+ 394 8
+ 5 3913
= 6422 6423
all 6424
spec 34 127 2833
spec 6425 51 6426
spec 6421 1 6427
subst 6409 6147 6404 6418 6428
= 6405 143
refl 6401
law 6431
subst 6430 208 246 5107 6432
subst 6407 6146 6404 6429 6433
subst 6406 6401 6404 6434 6432
+ 5071 51
+ 5 142
+ 6437 51
= 6438 1
+ 1 6090
spec 4685 127 4687
+ 1 6119
+ 5 6156
= 6443 8
spec 6413 51 6414
refl 6442
law 6446
subst 6444 6119 6090 6445 6447
+ 6437 1
= 6449 6150
spec 22 127 4702
spec 6450 51 6451
subst 6439 6442 6440 6448 6452
subst 6439 6440 6404 6441 6453
s 5071
= 1 6438
+ 5071 0
s 6457
+ 6437 0
s 6459
= 6460 208
add0 5071
law 6462
refl 6458
law 6464
subst 6461 6457 5071 6463 6465
addS 5071 0
law 6467
subst 6439 6458 6455 6466 6468
refl 6436
law 6470
subst 6456 6436 6455 6469 6471
= 6402 208
refl 6400
law 6474
subst 6473 128 5071 6415 6475
subst 6403 6455 6436 6472 6476
subst 6403 6436 6404 6454 6477
subst 6403 6404 6401 6435 6478
= 2086 6214
imp 6480 89
all 6481
imp 6482 89
+ 6219 313
= 17 6484
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
imp 6483 6489
imp 6490 89
imp 6491 89
imp 6210 6492
imp 6493 89
imp 6494 89
imp 1857 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 6290 6503
imp 6283 6504
imp 6310 2099
imp 6506 89
imp 6507 89
imp 1857 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 1919 6516
imp 6307 6517
all 6518
spec 2114 142 2833
spec 6519 148 6520
spec 6505 128 6521
mp 5772 6522 2833
mp 6330 2833 2833
intro 6524
intro 6525
mp 6332 6349 6526
intro 6527
dne 6528
mp 5774 6529 2833
mp 6248 6523 6530
subst 6239 6400 6401 6479 6531
subst 6399 6081 6082 6201 6532
subst 5815 208 5 6372 6533
mp 5735 2833 6534
intro 6535
mp 5775 6364 6536
intro 6537
dne 6538
intro 6539
imp 5849 2771
imp 6541 89
imp 6542 89
imp 1857 6543
imp 6544 89
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
= 5787 6258
imp 6552 89
all 6553
imp 6554 89
+ 6263 5785
= 17 6556
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
imp 6555 6561
imp 6562 89
imp 6563 89
imp 6256 6564
imp 6565 89
imp 6566 89
imp 1857 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6551 6575
spec 6576 1 2833
mp 5690 6577 2833
mp 5772 6540 6578
mp 5735 2833 6579
intro 6580
gen 6581
mp 5692 5697 6582
intro 6583
dne 6584
intro 6585
gen 6586
intro 6587
gen 6588
mp 5438 5676 6589
intro 6590
gen 6591
gen 6592
mp 2507 5383 6593
intro 6594
= 59 5447
imp 6596 89
all 6597
imp 6598 89
imp 6599 815
imp 527 6600
spec 6601 1 2833
mp 446 6602 2833
= 70 142
imp 6604 89
all 6605
imp 6606 89
= 70 6168
imp 6608 89
all 6609
imp 6610 89
imp 1320 6611
imp 6607 6612
spec 2418 1 2833
spec 2417 17 6614
spec 6613 5 6615
mp 446 6616 2833
mp 298 6617 2833
mp 2423 6603 6618
intro 6619
intro 6620
gen 6621
intro 6622
mp 2427 2833 6623
spec 2077 1 2833
mp 446 6625 2833
imp 6611 1320
imp 6607 6627
spec 1301 1 2833
spec 1300 17 6629
spec 6628 5 6630
mp 446 6631 2833
mp 2423 6632 2833
mp 298 6626 6633
intro 6634
intro 6635
gen 6636
intro 6637
mp 2428 6624 6638
intro 6639
gen 6640
gen 6641
mp 2433 6595 6642
intro 6643
= 1326 1444
imp 6645 89
all 6646
imp 6647 89
= 1326 17
imp 6649 89
all 6650
= 1413 5447
imp 6652 89
all 6653
imp 6654 89
* 142 8
= 6656 1444
spec 6653 8 2833
* 394 18
= 6659 1
+ 1324 1326
* 394 17
+ 6662 1410
= 6663 1
= 1422 143
refl 1336
law 6666
subst 6665 1326 17 2833 6667
+ 1 1410
= 6663 6669
refl 6661
law 6671
subst 6670 1324 127 2833 6672
subst 6664 1336 1444 6668 6673
* 394 25
+ 6662 1413
= 6675 6676
* 542 8
+ 1568 1570
= 6678 6679
all 6680
spec 74 142 2833
spec 6681 5 6682
spec 6677 1 6683
subst 6660 6661 1444 6674 6684
mp 6657 6658 6685
intro 6686
mp 6655 2833 6687
intro 6688
gen 6689
mp 6651 2833 6690
intro 6691
dne 6692
mp 6648 2833 6693
intro 6694
gen 6695
mp 271 2833 6696
intro 6697
dne 6698
intro 6699
intro 6700
gen 6701
gen 6702
gen 6703
mp 2419 6644 6704
intro 6705
imp 823 2394
all 6707
all 6708
imp 6709 859
imp 6710 89
imp 6711 89
imp 1857 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
imp 1940 6720
all 6721
imp 2410 6722
all 6723
* 720 549
= 59 6725
imp 6726 89
all 6727
imp 6728 89
imp 6729 1710
all 6730
imp 6731 1877
imp 6731 89
imp 6733 1891
imp 6734 89
imp 6732 6735
imp 6736 89
imp 355 6737
imp 767 6738
all 6739
all 6740
imp 6741 803
imp 6742 89
imp 6743 89
imp 1857 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
imp 1910 6752
all 6753
ind 2410
imp 767 2394
all 6756
all 6757
imp 6758 803
imp 6759 89
imp 6760 89
imp 1857 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
imp 1899 2050
imp 6770 89
imp 6771 89
imp 1857 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 5018 4122
imp 5529 6781
imp 5532 5572
imp 6783 89
imp 6784 89
imp 1857 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 5554 119
imp 6793 6794
all 6795
imp 5679 945
imp 6797 89
imp 6798 89
imp 1857 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 5690 119
imp 6807 6808
all 6809
all 6810
spec 2002 5 2833
spec 6811 0 6812
spec 6796 0 6813
spec 6782 1 6814
mp 6780 6815 5024
mp 1910 6816 2833
spec 2061 69 2833
subst 6769 0 1 6817 6818
intro 6819
gen 6820
mp 6754 6755 6821
imp 1967 89
all 6823
imp 5256 89
all 6825
imp 6826 89
spec 2119 17 2833
spec 6827 5 6828
* 2911 969
= 59 6830
imp 6831 89
all 6832
imp 6833 89
imp 6834 1710
all 6835
imp 6836 1877
imp 6836 89
imp 6838 1891
imp 6839 89
imp 6837 6840
imp 6841 89
imp 355 6842
imp 2125 6843
all 6844
all 6845
imp 6846 5835
imp 6847 89
imp 6848 89
imp 1857 6849
imp 6850 89
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 874 6843
all 6858
all 6859
imp 6860 909
imp 6861 89
imp 6862 89
imp 1857 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
* 5299 2911
= 59 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 1710
all 6877
imp 6878 1877
imp 6878 89
imp 6880 1891
imp 6881 89
imp 6879 6882
imp 6883 89
imp 355 6884
imp 5864 6885
all 6886
all 6887
imp 6888 5884
imp 6889 89
imp 6890 89
imp 1857 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 2128 5835
imp 6900 89
imp 6901 89
imp 1857 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 2708 2924
all 6911
all 6912
imp 6913 2882
imp 6914 89
imp 6915 89
imp 1857 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 5864 2924
all 6925
all 6926
imp 6927 5884
imp 6928 89
imp 6929 89
imp 1857 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
imp 6935 89
all 6936
imp 6937 89
imp 2037 5896
all 6939
imp 6940 2157
imp 6940 89
imp 6942 1243
imp 6943 89
imp 6941 6944
imp 6945 89
imp 6938 6946
imp 6924 6947
imp 2910 5312
all 6949
all 6950
imp 6951 2943
imp 6952 89
imp 6953 89
imp 1857 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
imp 5939 5312
all 6963
all 6964
imp 6965 5959
imp 6966 89
imp 6967 89
imp 1857 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
imp 1861 5971
all 6977
imp 6978 2157
imp 6978 89
imp 6980 1243
imp 6981 89
imp 6979 6982
imp 6983 89
imp 6976 6984
imp 6962 6985
all 6986
imp 874 5920
all 6988
all 6989
imp 6990 945
imp 6991 89
imp 6992 89
imp 1857 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
imp 2125 5920
all 7002
all 7003
imp 7004 2145
imp 7005 89
imp 7006 89
imp 1857 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 1917 1968
all 7016
imp 7017 2157
imp 7017 89
imp 7019 1243
imp 7020 89
imp 7018 7021
imp 7022 89
imp 7015 7023
imp 7001 7024
all 7025
all 7026
spec 2167 127 2833
spec 7027 17 7028
spec 6987 1 7029
spec 6948 5 7030
mp 1967 7031 2833
mp 6910 7032 2833
mp 1973 2833 2833
intro 7034
intro 7035
mp 1975 7033 7036
intro 7037
dne 7038
mp 1972 7039 2833
subst 1223 5 1 7040 6051
* 542 394
= 59 7042
imp 7043 89
all 7044
imp 7045 89
imp 7046 1968
all 7047
imp 7048 89
imp 2708 6885
all 7050
all 7051
imp 7052 2771
imp 7053 89
imp 7054 89
imp 1857 7055
imp 7056 89
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
all 7061
imp 7062 89
* 549 542
= 59 7064
imp 7065 89
all 7066
imp 7067 89
imp 7068 5896
all 7069
imp 7070 89
imp 7071 6899
imp 7063 7072
* 5907 5299
= 59 7074
imp 7075 89
all 7076
imp 7077 89
imp 7078 1710
all 7079
imp 7080 1877
imp 7080 89
imp 7082 1891
imp 7083 89
imp 7081 7084
imp 7085 89
imp 355 7086
imp 713 7087
all 7088
all 7089
imp 7090 1007
imp 7091 89
imp 7092 89
imp 1857 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
imp 823 7087
all 7102
all 7103
imp 7104 859
imp 7105 89
imp 7106 89
imp 1857 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 6733 7115
imp 7101 7116
all 7117
spec 2083 1352 2833
spec 7118 17 7119
spec 7073 1 7120
mp 6871 7121 2833
* 394 142
= 1326 7123
imp 7124 89
all 7125
imp 7126 89
= 1413 7042
imp 7128 89
all 7129
imp 7130 89
imp 7068 1707
all 7132
imp 2037 1707
all 7134
imp 7133 7135
imp 7131 7136
= 1570 17
imp 7138 89
all 7139
imp 7140 89
imp 1709 6342
imp 7141 7142
all 7143
spec 1763 127 2833
spec 7144 1352 7145
spec 7137 17 7146
= 1775 1352
spec 7125 142 2833
= 1 7123
* 1 394
= 1413 7151
spec 66 142 2833
spec 7152 127 7153
refl 1352
law 7155
subst 7150 1352 1775 7154 7156
mp 7148 7149 7157
intro 7158
mp 7127 7147 7159
mp 7048 7160 2833
mp 1970 2833 7161
intro 7162
mp 7049 7122 7163
subst 6899 1 5 7041 7164
mp 6857 2833 7165
intro 7166
mp 1971 2833 2833
intro 7168
intro 7169
mp 1975 7033 7170
intro 7171
dne 7172
mp 1970 7173 2833
subst 1223 5 208 7174 6051
= 2086 5870
imp 7176 89
all 7177
imp 7178 89
+ 5875 313
= 17 7180
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
imp 7179 7185
imp 7186 89
imp 7187 89
imp 6888 7188
imp 7189 89
imp 7190 89
imp 1857 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7070 7199
imp 7063 7200
imp 7104 2099
imp 7202 89
imp 7203 89
imp 1857 7204
imp 7205 89
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
imp 6731 7212
imp 7101 7213
all 7214
spec 2114 1352 2833
spec 7215 17 7216
spec 7201 1 7217
mp 6871 7218 2833
imp 5774 1972
imp 7220 89
imp 7048 7221
imp 7221 7048
imp 7223 89
imp 7222 7224
imp 7135 89
imp 6342 7226
imp 7227 89
imp 7133 7228
imp 7228 7133
imp 7230 89
imp 7229 7231
imp 7232 89
* 720 127
= 59 7234
imp 7235 89
all 7236
imp 7237 89
imp 7238 1707
all 7239
imp 1917 1707
all 7241
imp 7242 2370
imp 7243 89
imp 7240 7244
imp 7244 7240
imp 7246 89
imp 7245 7247
imp 7248 89
all 7249
spec 2379 142 2833
spec 7250 127 7251
spec 7233 17 7252
mp 7223 2833 2833
intro 7254
intro 7255
mp 7225 7253 7256
intro 7257
dne 7258
= 1413 142
imp 7260 89
all 7261
imp 7262 89
= 1570 394
imp 7264 89
all 7265
imp 7266 89
imp 7135 6342
imp 7267 7268
= 2801 17
imp 7270 89
all 7271
imp 7272 89
imp 1709 7242
imp 7273 7274
all 7275
spec 1763 142 2833
spec 7276 127 7277
spec 7269 17 7278
mp 7263 7279 2833
mp 1970 7280 2833
mp 5774 2833 7281
mp 1970 7282 2833
intro 7283
mp 7221 7259 7284
mp 7048 7219 7285
subst 6899 208 5 7175 7286
mp 6857 2833 7287
intro 7288
mp 1972 7167 7289
intro 7290
dne 7291
intro 7292
imp 6913 2771
imp 7294 89
imp 7295 89
imp 1857 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
imp 7304 7063
spec 7305 1 2833
mp 1967 7306 2833
mp 6871 7293 7307
mp 6857 2833 7308
intro 7309
gen 7310
mp 6824 6829 7311
intro 7312
dne 7313
intro 7314
gen 7315
intro 7316
gen 7317
mp 6724 6822 7318
intro 7319
gen 7320
gen 7321
mp 2414 6706 7322
intro 7323
= 268 378
imp 7325 89
all 7326
imp 7327 89
= 1326 1352
imp 7329 89
all 7330
imp 7331 89
= 59 7123
imp 7333 89
all 7334
imp 7335 89
imp 7336 1707
all 7337
imp 398 1707
all 7339
imp 7338 7340
imp 7332 7341
= 1413 17
imp 7343 89
all 7344
imp 7345 89
imp 1709 7135
imp 7346 7347
all 7348
spec 1763 17 2833
spec 7349 69 7350
spec 7342 1 7351
= 69 69
spec 7326 5 2833
refl 69
law 7355
mp 7353 7354 7356
intro 7357
mp 7328 7352 7358
mp 2369 7359 2833
mp 1759 2833 7360
= 70 378
imp 7362 89
all 7363
imp 7364 89
= 268 1352
imp 7366 89
all 7367
imp 7368 89
imp 7338 1759
imp 7369 7370
imp 6651 89
imp 1709 7340
imp 7372 7373
all 7374
spec 1763 5 2833
spec 7375 69 7376
spec 7371 1 7377
= 5155 69
spec 7363 17 2833
= 1 378
= 268 921
spec 66 17 2833
spec 7382 5 7383
subst 7381 69 5155 7384 7356
mp 7379 7380 7385
intro 7386
mp 7365 7378 7387
mp 2369 7388 2833
mp 1709 7361 7389
intro 7390
intro 7391
mp 2373 2833 7392
imp 2367 446
imp 446 2367
imp 7395 89
imp 7394 7396
imp 298 5896
all 7398
imp 298 5971
all 7400
imp 7336 527
imp 527 7336
imp 7403 89
imp 7402 7404
imp 7405 89
imp 7401 7406
imp 1861 815
imp 298 7408
all 7409
* 542 17
= 59 7411
imp 7412 89
all 7413
imp 7414 89
imp 7415 298
imp 298 7415
imp 7417 89
imp 7416 7418
imp 7419 89
imp 7410 7420
all 7421
spec 2362 127 2833
spec 7422 17 7423
spec 7407 1 7424
imp 446 5896
all 7426
imp 1759 1709
imp 1627 7428
spec 1763 1 2833
spec 1762 5 7430
spec 7429 127 7431
mp 298 7432 2833
imp 7135 7401
spec 1714 127 2833
spec 7434 5 7435
mp 3693 7436 2833
mp 7427 7433 7437
mp 7399 7425 7438
mp 7394 2833 2833
intro 7440
intro 7441
mp 7397 7439 7442
intro 7443
dne 7444
mp 2367 7445 2833
mp 446 6625 7446
mp 298 7447 2833
intro 7448
intro 7449
gen 7450
intro 7451
mp 1709 2833 2833
intro 7453
intro 7454
mp 2371 2833 7455
intro 7456
dne 7457
mp 1709 7452 7458
intro 7459
mp 1759 2833 2833
intro 7461
intro 7462
mp 2371 2833 7463
intro 7464
dne 7465
mp 1759 7460 7466
intro 7467
mp 2372 7468 2833
intro 7469
mp 2374 7393 7470
intro 7471
gen 7472
gen 7473
gen 7474
mp 2380 7324 7475
intro 7476
imp 2312 298
imp 298 2312
imp 7479 89
imp 7478 7480
= 59 1775
imp 7482 89
all 7483
imp 7484 89
imp 7485 446
imp 446 7485
imp 7487 89
imp 7486 7488
imp 7489 89
imp 7399 7490
= 59 161
imp 7492 89
all 7493
imp 7494 89
imp 7495 527
imp 527 7495
imp 7497 89
imp 7496 7498
imp 7499 89
imp 1712 7500
all 7501
spec 2351 5 2833
spec 7502 17 7503
spec 7491 1 7504
mp 2354 7505 2833
mp 7478 2833 2833
intro 7507
intro 7508
mp 7481 7506 7509
intro 7510
dne 7511
subst 1320 69 5155 7384 2833
mp 2312 7512 7513
intro 7514
mp 2355 2833 7515
= 70 163
imp 7517 89
all 7518
imp 7519 89
imp 1627 7520
spec 279 1 2833
spec 278 5 7522
spec 7521 17 7523
mp 298 7524 2833
subst 1320 5155 69 7385 7525
intro 7526
mp 2356 7516 7527
intro 7528
intro 7529
gen 7530
gen 7531
gen 7532
mp 2363 7477 7533
intro 7534
* 17 51
spec 53 17 2833
= 59 163
imp 7538 89
all 7539
imp 7540 89
imp 446 1729
imp 298 7542
all 7543
imp 7544 89
imp 2327 7545
imp 7546 89
imp 7547 89
imp 97 7548
imp 7549 89
= 55 127
imp 7551 89
all 7552
imp 7553 89
imp 527 1729
imp 446 7555
all 7556
imp 7557 89
imp 7554 7558
imp 7559 89
imp 7560 89
imp 2327 7561
imp 7562 89
* 142 51
= 59 7564
imp 7565 89
all 7566
imp 7567 89
imp 2367 7568
imp 7495 7569
imp 7563 7570
= 55 142
imp 7572 89
all 7573
imp 7574 89
imp 398 1729
imp 527 7576
all 7577
imp 7578 89
imp 7575 7579
imp 7580 89
imp 7581 89
imp 7554 7582
imp 7583 89
= 59 7536
imp 7585 89
all 7586
imp 7587 89
imp 2307 7588
imp 2312 7589
imp 7584 7590
all 7591
imp 2037 527
imp 398 7593
all 7594
imp 7595 89
imp 2284 7596
imp 7597 89
imp 7598 89
imp 2288 7599
imp 7600 89
imp 2302 2312
imp 2307 7602
imp 7601 7603
all 7604
all 7605
spec 2319 1 2833
spec 2318 5 7607
spec 7606 51 7608
spec 7592 17 7609
spec 7571 1 7610
spec 2338 1 2833
spec 2337 5 7612
mp 1712 7613 2833
mp 7550 7611 7614
= 5058 70
spec 7539 17 2833
= 1 163
spec 7382 1 7383
refl 70
law 7620
subst 7618 70 5058 7619 7621
mp 7616 7617 7622
intro 7623
mp 7541 7615 7624
mp 2343 7625 2833
subst 1320 7536 17 7537 7626
intro 7627
mp 2344 2833 7628
= 70 1324
imp 7630 89
all 7631
imp 7632 89
imp 6607 7633
spec 278 17 7522
spec 7634 5 7635
mp 446 7636 2833
intro 7637
mp 2345 7629 7638
intro 7639
intro 7640
gen 7641
gen 7642
gen 7643
mp 2352 7535 7644
intro 7645
spec 97 5 2833
mp 2327 2833 7647
spec 97 1 2833
mp 97 2833 7649
spec 2322 1 2833
spec 2321 51 7651
mp 298 6626 2833
mp 815 7652 7653
intro 7654
intro 7655
gen 7656
mp 2330 7650 7657
intro 7658
mp 2333 7648 7659
intro 7660
intro 7661
gen 7662
gen 7663
mp 2339 7646 7664
intro 7665
spec 92 5 2833
subst 1297 5 1 2833 7667
intro 7668
gen 7669
gen 7670
mp 2323 7666 7671
intro 7672
imp 1171 89
* 127 542
= 59 7675
imp 7676 89
all 7677
imp 7678 89
= 59 1019
imp 7680 89
all 7681
imp 7682 89
* 142 549
= 59 7684
imp 7685 89
all 7686
imp 7687 89
= 59 5123
imp 7689 89
all 7690
imp 7691 89
imp 7692 298
imp 7688 7693
all 7694
imp 7695 89
imp 7683 7696
imp 7697 89
imp 7698 89
imp 7679 7699
imp 7700 89
imp 7701 89
all 7702
* 394 720
= 59 7704
imp 7705 89
all 7706
imp 7707 89
imp 7708 2179
all 7709
imp 7710 89
imp 298 7711
imp 7712 89
imp 7713 89
imp 7688 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
* 5 142
spec 2264 7720 2833
spec 7719 5061 7721
= 70 1775
imp 7723 89
all 7724
imp 7725 89
= 268 1019
imp 7727 89
all 7728
imp 7729 89
= 268 7675
imp 7731 89
all 7732
imp 7733 89
mp 7698 2833 2833
intro 7735
intro 7736
mp 7700 2833 7737
intro 7738
dne 7739
mp 7695 2833 2833
intro 7741
intro 7742
mp 7697 7740 7743
intro 7744
dne 7745
spec 7694 17 7746
= 2298 2298
spec 7732 394 2833
refl 2298
law 7750
mp 7748 7749 7751
intro 7752
mp 7734 7747 7753
= 2303 2303
spec 7728 142 2833
refl 2303
law 7757
mp 7755 7756 7758
intro 7759
mp 7730 7754 7760
* 142 394
= 268 7762
imp 7763 89
all 7764
imp 7765 89
= 70 7762
imp 7767 89
all 7768
imp 7769 89
= 1326 5
imp 7771 89
all 7772
imp 7773 89
imp 1297 7774
imp 1768 7775
= 1413 5
imp 7777 89
all 7778
imp 7779 89
imp 1320 7780
imp 7346 7781
all 7782
spec 1756 17 2833
spec 7783 5 7784
spec 7776 1775 7785
= 268 5123
imp 7787 89
all 7788
imp 7789 89
= 268 7684
imp 7791 89
all 7792
imp 7793 89
= 59 2508
imp 7795 89
all 7796
imp 7797 89
imp 7798 446
imp 7708 7799
= 70 5123
imp 7801 89
all 7802
imp 7803 89
all 7800
imp 7805 89
imp 7804 7806
= 70 7684
imp 7808 89
all 7809
imp 7810 89
imp 7807 89
imp 7812 89
imp 7811 7813
mp 7812 2833 2833
intro 7815
intro 7816
mp 7814 2833 7817
intro 7818
dne 7819
mp 7805 2833 2833
intro 7821
intro 7822
mp 7807 7820 7823
intro 7824
dne 7825
spec 7800 17 7826
mp 7794 7827 2833
mp 7790 7828 2833
mp 272 7786 7829
* 394 542
= 59 7831
imp 7832 89
all 7833
imp 7834 89
* 6662 1
= 7836 1410
imp 7837 89
all 7838
imp 7839 89
imp 1320 7840
* 7411 1
= 7842 1568
imp 7843 89
all 7844
imp 7845 89
imp 1320 7846
all 7847
spec 2273 127 2833
spec 7848 1 7849
spec 7841 142 7850
imp 1861 2037
imp 1917 7852
= 1413 542
imp 7854 89
all 7855
imp 7856 89
all 7853
imp 7858 89
imp 7857 7859
= 1413 549
imp 7861 89
all 7862
imp 7863 89
imp 7860 89
imp 7865 89
imp 7864 7866
mp 7865 2833 2833
intro 7868
intro 7869
mp 7867 2833 7870
intro 7871
dne 7872
mp 7858 2833 2833
intro 7874
intro 7875
mp 7860 7873 7876
intro 7877
dne 7878
spec 7853 1 7879
* 1324 1
= 7881 7684
imp 7882 89
all 7883
imp 7884 89
imp 1536 89
imp 7840 1320
imp 7886 7887
= 394 0
imp 7889 89
imp 7846 1320
imp 7890 7891
all 7892
spec 2279 127 2833
spec 7893 1 7894
spec 7888 542 7895
mp 3937 7896 2833
= 1 1324
refl 268
law 7899
subst 7898 268 5 2833 7900
mp 7811 2833 2833
intro 7902
intro 7903
mp 7814 2833 7904
intro 7905
dne 7906
subst 7708 5 268 7901 7907
mp 7885 7897 7908
mp 1861 7880 7909
= 7881 5123
imp 7911 89
all 7912
imp 7913 89
spec 7888 394 7895
mp 3937 7915 2833
mp 7804 2833 2833
intro 7917
intro 7918
mp 7807 7820 7919
intro 7920
dne 7921
subst 7798 5 268 7901 7922
mp 7914 7916 7923
mp 2037 7910 7924
mp 398 7851 7925
subst 7835 268 5 2833 7926
mp 7770 7830 7927
mp 7766 2833 7928
intro 7929
gen 7930
mp 1296 7761 7931
intro 7932
dne 7933
mp 7726 2833 7934
intro 7935
gen 7936
mp 7703 7722 7937
intro 7938
dne 7939
mp 2312 2833 7940
intro 7941
= 1 2308
= 921 0
subst 1223 5 0 2833 6051
spec 49 17 2833
subst 7944 0 5 7945 7946
refl 5155
law 7948
subst 7943 5155 0 7947 7949
spec 102 1 2833
subst 1320 0 5155 7950 7951
mp 2312 2833 7952
intro 7953
mp 7674 7942 7954
intro 7955
dne 7956
intro 7957
intro 7958
intro 7959
gen 7960
gen 7961
gen 7962
gen 7963
gen 7964
mp 2320 7673 7965
intro 7966
spec 270 1 2833
= 142 208
imp 7969 89
all 7970
spec 213 127 2833
mp 3937 7972 2833
= 163 17
* 163 208
= 7975 235
* 161 208
* 127 208
= 7977 7978
= 161 127
imp 7979 7980
* 394 127
* 7982 208
= 7983 236
= 7982 5
imp 7984 7985
all 7986
spec 244 163 2833
spec 7987 17 7988
spec 7981 1 7989
* 161 1
= 7991 268
* 161 394
= 7993 1
* 1352 5
* 7123 17
= 7996 1
spec 7152 17 7153
subst 7997 161 2303 7998 2833
* 5 1775
= 1 7996
* 1775 5
* 7762 17
= 8003 1
* 127 7720
* 142 2298
= 8006 1
* 5061 142
* 2303 1
* 17 1326
= 8009 8010
* 163 1
* 127 59
= 8012 8013
all 8014
spec 86 5 2833
spec 8015 127 8016
spec 8011 142 8017
* 163 142
= 7993 7151
* 1 142
= 1326 8021
spec 66 127 2833
spec 8022 5 8023
refl 8019
law 8025
subst 8020 163 5061 8024 8026
= 1 7993
* 142 70
= 7991 8029
* 1410 1
* 394 59
= 8031 8032
all 8033
spec 86 127 2833
spec 8034 5 8035
spec 8030 142 8036
subst 8028 8019 8005 8037 8026
subst 8007 8019 8008 8027 8038
subst 8007 8008 8000 8018 8039
* 127 1324
* 142 6662
= 8042 1326
spec 7152 5 7153
refl 8041
law 8045
subst 8043 1324 7720 8044 8046
* 7762 1
* 142 1413
= 8048 8049
spec 8034 142 8035
spec 8050 5 8051
subst 8004 8041 8005 8047 8052
subst 8004 8005 8000 8040 8053
= 7996 5058
refl 7995
law 8056
subst 8055 1352 1775 7154 8057
subst 7997 8002 8000 8054 8058
subst 8001 7995 8000 8059 8057
subst 7994 8008 8000 8018 8027
subst 7994 8000 7995 8060 8061
subst 7994 7995 2303 7999 8062
subst 7992 142 208 2833 8063
mp 7976 7990 8064
mp 7974 2833 8065
intro 8066
gen 8067
mp 7971 7973 8068
intro 8069
dne 8070
mp 1317 7968 8071
intro 8072
mp 272 2833 8073
intro 8074
gen 8075
mp 2269 2833 8076
intro 8077
dne 8078
intro 8079
intro 8080
gen 8081
gen 8082
gen 8083
mp 2280 7967 8084
intro 8085
* 1352 1
= 8087 161
imp 8088 89
all 8089
imp 8090 89
spec 8089 1 2833
= 7995 1
* 127 70
* 142 163
= 8095 1326
refl 8094
law 8097
subst 8096 70 5 2833 8098
* 1 2308
= 1 8095
= 8095 1
* 127 5058
* 142 5061
= 8104 1
* 1 378
* 5 1352
= 8107 59
spec 8022 17 8023
refl 8106
law 8110
subst 8108 378 2308 8109 8111
* 921 17
* 7720 1
* 5 1326
= 8114 8115
spec 86 1 2833
spec 85 127 8117
spec 8116 17 8118
* 268 17
* 1324 127
= 8121 921
spec 8022 1 8023
refl 8120
law 8124
subst 8122 268 921 8123 8125
= 1 8121
* 142 59
= 7881 8128
spec 8034 1 8035
spec 8129 17 8130
subst 8127 8120 8103 8131 8125
subst 8105 8120 8113 8126 8132
subst 8105 8113 8106 8119 8133
subst 8105 8106 8100 8112 8134
subst 8096 70 5058 7619 8098
subst 8102 8103 8100 8135 8136
subst 8101 8094 8100 8137 8098
* 2308 1
= 8002 1
* 17 921
= 8005 1
* 5058 127
* 5061 1
* 5 268
= 8144 8145
spec 85 17 8117
spec 8146 127 8147
* 70 127
= 8019 8021
refl 8149
law 8151
subst 8150 70 5058 7619 8152
= 1 8019
all 8129
spec 86 17 2833
spec 8155 1 8156
spec 8014 127 8157
subst 8154 8149 8141 8158 8152
subst 8142 8149 8143 8153 8159
subst 8142 8143 8100 8148 8160
* 17 268
= 8041 268
refl 8162
law 8164
subst 8163 268 921 8123 8165
* 1775 1
* 127 1326
= 8167 8168
spec 8155 127 8156
spec 8169 1 8170
subst 8140 8162 8141 8166 8171
subst 8140 8141 8100 8161 8172
= 7995 64
refl 2266
law 8175
subst 8174 378 2308 8109 8176
subst 8093 8139 8100 8173 8177
subst 8093 8100 8094 8138 8178
subst 8093 8094 163 8099 8179
mp 2267 8092 8180
intro 8181
mp 8091 2833 8182
intro 8183
gen 8184
mp 1319 2833 8185
intro 8186
dne 8187
intro 8188
gen 8189
gen 8190
gen 8191
mp 2274 8086 8192
intro 8193
= 25 17
imp 8195 89
all 8196
imp 8197 89
= 128 127
imp 8199 89
all 8200
imp 8201 89
imp 398 2179
all 8203
imp 8204 89
imp 298 8205
imp 8206 89
imp 8207 89
imp 527 8208
imp 8209 89
imp 8210 89
all 8211
imp 8212 89
imp 8202 8213
= 25 142
imp 8215 89
all 8216
imp 8217 89
imp 8218 2259
all 8219
spec 2262 5 2833
spec 8220 5 8221
spec 8214 1 8222
spec 107 5 2833
mp 8198 8223 8224
gen 8225
gen 8226
mp 2265 8194 8227
intro 8228
= 25 313
imp 8230 89
all 8231
imp 8232 89
imp 8233 2259
all 8234
all 8235
imp 2262 8236
all 8237
= 25 0
imp 8239 89
all 8240
imp 8241 89
imp 8242 2259
all 8243
all 8244
ind 2262
imp 446 2169
all 8247
imp 8248 89
imp 92 8249
imp 8250 89
imp 8251 89
imp 298 8252
imp 8253 89
spec 2257 1 2833
= 70 17
imp 8256 89
all 8257
imp 8258 89
imp 446 446
imp 298 8260
all 8261
imp 8262 89
imp 8259 8263
imp 8264 89
imp 8265 89
imp 1320 8266
imp 8267 89
spec 1288 5 2833
mp 8242 8269 2833
subst 1223 5 0 8270 6051
spec 2177 1 2833
subst 8268 0 5 8271 8272
mp 8254 8255 8273
intro 8274
intro 8275
gen 8276
gen 8277
mp 8245 8246 8278
imp 1170 1243
= 1206 17
imp 8281 89
all 8282
imp 8283 89
imp 8284 89
imp 453 8285
imp 8286 89
imp 523 8287
imp 8288 89
imp 8280 8289
imp 8290 89
imp 8291 89
all 8292
spec 1240 1 2833
spec 1239 5 8294
imp 2250 89
all 8296
imp 8297 89
imp 2217 89
all 8299
= 25 394
imp 8301 89
all 8302
imp 8303 89
imp 8304 2259
= 25 542
imp 8306 89
all 8307
imp 8308 89
imp 8309 2259
all 8310
spec 8311 1 2833
spec 8305 17 8312
= 7 591
imp 8314 89
all 8315
imp 8316 89
spec 282 1 2833
spec 281 127 8318
= 128 591
imp 8320 89
all 8321
imp 8322 89
imp 665 201
imp 2230 8324
= 695 17
imp 8326 89
all 8327
imp 8328 89
= 695 5
imp 8330 89
all 8331
imp 8332 89
imp 123 8333
imp 8329 8334
all 8335
spec 140 208 2833
spec 8336 17 8337
spec 8325 313 8338
mp 8288 2833 2833
intro 8340
intro 8341
mp 8290 2833 8342
intro 8343
dne 8344
= 0 17
imp 8346 89
= 2 127
imp 8348 89
all 8349
imp 8350 89
spec 4125 17 4126
spec 112 17 2833
mp 8351 8352 8353
subst 206 0 17 2833 4131
mp 1170 2833 8355
intro 8356
mp 8347 8354 8357
mp 523 8345 8358
mp 453 2833 2833
intro 8360
intro 8361
mp 8286 8359 8362
intro 8363
dne 8364
mp 453 8339 8365
mp 8323 8366 2833
mp 8317 8319 8367
mp 393 8313 8368
imp 2037 2201
all 8370
imp 8371 89
imp 527 8372
imp 8373 89
imp 8374 89
imp 398 8375
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
spec 8378 1 2833
= 17 127
imp 1536 8382
+ 1413 127
= 8384 142
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
imp 1351 8389
imp 8390 89
imp 1542 8391
imp 8392 89
imp 8383 8393
imp 8394 89
imp 2037 298
imp 527 8396
all 8397
imp 8398 89
imp 398 8399
imp 8400 89
imp 8401 89
imp 446 8402
imp 8403 89
imp 8404 8377
imp 8395 8405
= 5 142
imp 7889 8407
= 246 542
imp 8409 89
all 8410
imp 8411 89
+ 1570 17
= 8413 394
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 713 8418
imp 8419 89
imp 8412 8420
imp 8421 89
imp 8408 8422
imp 8423 89
imp 1861 298
imp 446 8425
all 8426
imp 8427 89
imp 2037 8428
imp 8429 89
imp 8430 89
imp 298 8431
imp 8432 89
imp 1861 8396
all 8434
imp 8435 89
imp 398 8436
imp 8437 89
imp 8438 89
imp 2037 8439
imp 8440 89
imp 8433 8441
imp 8424 8442
all 8443
= 542 0
imp 8445 2225
= 246 549
imp 8447 89
all 8448
imp 8449 89
+ 2801 17
= 8451 127
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
imp 874 8456
imp 8457 89
imp 8450 8458
imp 8459 89
imp 8446 8460
imp 8461 89
imp 1917 298
imp 446 8463
all 8464
imp 8465 89
imp 1861 8466
imp 8467 89
imp 8468 89
imp 298 8469
imp 8470 89
imp 1917 2188
all 8472
imp 8473 89
imp 446 8474
imp 8475 89
imp 8476 89
imp 1861 8477
imp 8478 89
imp 8471 8479
imp 8462 8480
all 8481
all 8482
spec 2255 127 2833
spec 8483 17 8484
spec 8444 5 8485
spec 8406 1 8486
mp 2242 8487 2833
mp 2217 8488 2833
mp 2250 8381 8489
intro 8490
mp 8380 2833 8491
intro 8492
gen 8493
mp 8300 8369 8494
intro 8495
dne 8496
mp 8298 2833 8497
intro 8498
gen 8499
mp 8293 8295 8500
intro 8501
dne 8502
mp 2259 2833 8503
intro 8504
subst 8268 0 5 7945 8272
mp 8254 8255 8506
intro 8507
mp 2259 2833 8508
intro 8509
mp 7674 8505 8510
intro 8511
dne 8512
intro 8513
gen 8514
gen 8515
intro 8516
gen 8517
mp 8238 8279 8518
mp 2263 8229 8519
intro 8520
imp 398 8396
all 8522
imp 8523 89
imp 398 8524
imp 8525 89
imp 8526 89
imp 527 8527
imp 8528 89
imp 8529 8377
imp 2037 2179
all 8531
imp 8532 89
imp 298 8533
imp 8534 89
imp 8535 89
imp 398 8536
imp 8537 89
imp 446 8396
all 8539
imp 8540 89
imp 398 8541
imp 8542 89
imp 8543 89
imp 298 8544
imp 8545 89
imp 8538 8546
all 8547
spec 2199 17 2833
spec 8548 127 8549
spec 8530 1 8550
+ 142 1413
= 1487 8552
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
all 8557
imp 8558 89
+ 142 1568
+ 394 1570
= 8560 8561
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
imp 8404 8529
imp 8568 8569
+ 394 2799
+ 127 2801
= 8571 8572
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
imp 398 8425
all 8580
imp 8581 89
imp 2037 8582
imp 8583 89
imp 8584 89
imp 527 8585
imp 8586 89
imp 8587 8433
imp 8579 8588
all 8589
* 720 5
+ 142 8591
* 720 1
+ 127 8593
= 8592 8594
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
all 8599
imp 8600 89
imp 527 8463
all 8602
imp 8603 89
imp 1861 8604
imp 8605 89
imp 8606 89
imp 446 8607
imp 8608 89
imp 8609 8471
imp 8601 8610
all 8611
all 8612
spec 2222 127 2833
spec 8613 5 8614
spec 8590 17 8615
spec 8570 1 8616
imp 1536 1204
= 1556 142
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
imp 1361 8623
imp 8624 89
imp 1542 8625
imp 8626 89
imp 8618 8627
imp 8628 89
= 2783 8561
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
imp 8629 8636
= 1 142
imp 1171 8638
= 1225 394
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
imp 409 8644
imp 8645 89
imp 255 8646
imp 8647 89
imp 8639 8648
imp 8649 89
+ 542 268
= 1308 8651
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 8650 8658
all 8659
spec 1403 17 2833
spec 8660 127 8661
spec 8637 5 8662
mp 2242 8663 2833
mp 8559 8617 8664
mp 2217 8665 2833
mp 2209 8551 8666
intro 8667
intro 8668
gen 8669
gen 8670
gen 8671
gen 8672
mp 2256 8521 8673
intro 8674
+ 127 69
+ 0 70
= 8676 8677
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
spec 1322 1 2833
spec 1321 5 8685
= 1637 8677
imp 8687 89
all 8688
imp 8689 89
imp 8690 89
all 8691
imp 8692 89
+ 142 70
= 8676 8694
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
+ 142 163
+ 394 268
= 8702 8703
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
all 8708
imp 8709 89
+ 394 163
= 8711 1509
imp 8712 89
all 8713
imp 8714 89
imp 8715 89
all 8716
imp 8717 89
= 8702 1509
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
imp 8718 8725
imp 8710 8726
+ 394 1324
= 8728 1336
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
= 8728 1327
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
imp 1334 8742
imp 8735 8743
all 8744
spec 1507 1 2833
spec 1506 5 8746
spec 8745 17 8747
spec 8727 0 8748
= 1308 8703
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
all 8754
imp 8755 89
imp 8718 8756
spec 1346 1 2833
spec 1345 17 8758
spec 8757 5 8759
= 70 394
imp 8761 89
all 8762
imp 8763 89
+ 17 1570
= 1569 8765
imp 8766 89
all 8767
imp 8768 89
imp 8769 89
all 8770
imp 8771 89
imp 8772 8718
imp 8764 8773
= 268 542
imp 8775 89
all 8776
imp 8777 89
+ 127 2799
+ 17 2801
= 8779 8780
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8787 1334
imp 8778 8788
all 8789
spec 1773 1 2833
spec 1772 127 8791
spec 8790 17 8792
spec 8774 5 8793
mp 2206 2833 2833
intro 8795
intro 8796
mp 2208 2833 8797
intro 8798
dne 8799
mp 527 2833 2833
intro 8801
intro 8802
mp 2205 8800 8803
intro 8804
dne 8805
mp 527 8794 8806
mp 1430 8807 2833
mp 1645 8760 8808
mp 8701 8749 8809
spec 1442 1 2833
spec 1441 17 8811
mp 446 2833 2833
intro 8813
intro 8814
mp 2208 2833 8815
intro 8816
dne 8817
mp 446 8812 8818
mp 8693 8810 8819
mp 8684 8686 8820
mp 298 2833 8821
mp 527 2833 8806
imp 2037 446
imp 398 8824
all 8825
imp 8826 89
imp 8764 8827
imp 8828 89
imp 8829 89
imp 6607 8830
mp 8829 2833 2833
intro 8832
intro 8833
mp 8831 2833 8834
intro 8835
dne 8836
mp 8826 2833 2833
intro 8838
intro 8839
mp 8828 8837 8840
intro 8841
dne 8842
spec 8825 1 8843
+ 394 69
= 8845 8677
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
all 8850
imp 8851 89
spec 1321 127 8685
= 8845 8694
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
all 8858
imp 8859 89
+ 542 163
= 8861 8703
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
= 8861 1509
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
all 8873
imp 8874 89
imp 8718 8875
imp 8868 8876
+ 549 1324
= 8878 1336
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
= 8878 1327
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
all 8890
imp 8891 89
imp 1334 8892
imp 8885 8893
all 8894
spec 1506 127 8746
spec 8895 17 8896
spec 8877 0 8897
+ 394 70
= 1637 8899
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
all 8904
imp 8905 89
spec 8757 127 8759
= 70 542
imp 8908 89
all 8909
imp 8910 89
= 8571 8780
imp 8912 89
all 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
imp 8918 8718
imp 8911 8919
= 268 549
imp 8921 89
all 8922
imp 8923 89
+ 127 8591
+ 17 8593
= 8925 8926
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
all 8931
imp 8932 89
imp 8933 1334
imp 8924 8934
all 8935
spec 1772 142 8791
spec 8936 17 8937
spec 8920 127 8938
mp 398 8939 2833
+ 542 2799
= 8941 8780
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
all 8946
imp 8947 89
+ 542 2801
= 2800 8949
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 8948 8956
+ 17 8591
= 8958 8594
imp 8959 89
all 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 8933 8965
all 8966
spec 1346 142 2833
spec 8967 127 8968
spec 8957 17 8969
mp 1578 8970 2833
mp 8568 8940 8971
mp 8906 8907 8972
mp 8860 8898 8973
mp 446 8812 2833
mp 8693 8974 8975
mp 8852 8853 8976
mp 527 8844 8977
mp 398 8978 2833
intro 8979
intro 8980
gen 8981
mp 2211 8823 8982
intro 8983
mp 2214 8822 8984
intro 8985
intro 8986
intro 8987
gen 8988
gen 8989
gen 8990
gen 8991
mp 2223 8675 8992
intro 8993
mp 2184 2833 2833
intro 8995
intro 8996
mp 2186 2833 8997
intro 8998
dne 8999
mp 298 2833 2833
intro 9001
intro 9002
mp 2183 9000 9003
intro 9004
dne 9005
mp 298 2833 9006
mp 2186 2833 8815
intro 9008
dne 9009
mp 446 2833 9010
imp 527 446
imp 398 9012
all 9013
imp 9014 89
imp 1627 9015
imp 9016 89
imp 9017 89
imp 6607 9018
mp 9017 2833 2833
intro 9020
intro 9021
mp 9019 2833 9022
intro 9023
dne 9024
mp 9014 2833 2833
intro 9026
intro 9027
mp 9016 9025 9028
intro 9029
dne 9030
spec 9013 1 9031
mp 527 9032 2833
mp 446 9033 2833
intro 9034
intro 9035
gen 9036
mp 2190 9011 9037
intro 9038
mp 2193 9007 9039
intro 9040
intro 9041
gen 9042
gen 9043
gen 9044
mp 2200 8994 9045
intro 9046
mp 102 2833 7951
spec 92 1 2833
mp 92 2833 9049
gen 4411
mp 2171 9050 9051
intro 9052
mp 2174 9048 9053
intro 9054
gen 9055
mp 2178 9047 9056
intro 9057
+ 843 1
= 9059 2131
imp 9060 89
all 9061
imp 9062 89
+ 2136 591
= 17 9064
imp 9065 89
all 9066
imp 9067 89
imp 9068 89
imp 9063 9069
imp 9070 89
imp 9071 89
imp 2128 9072
imp 9073 89
imp 9074 89
imp 1857 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
= 592 5870
imp 9084 89
all 9085
imp 9086 89
+ 5875 142
= 17 9088
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
imp 9087 9093
imp 9094 89
imp 9095 89
imp 6927 9096
imp 9097 89
imp 9098 89
imp 1857 9099
imp 9100 89
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
all 9105
imp 9106 89
imp 6938 119
imp 9107 9108
= 592 5945
imp 9110 89
all 9111
imp 9112 89
+ 5950 142
= 17 9114
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
imp 9113 9119
imp 9120 89
imp 9121 89
imp 6965 9122
imp 9123 89
imp 9124 89
imp 1857 9125
imp 9126 89
imp 9127 89
all 9128
imp 9129 89
imp 9130 89
all 9131
imp 9132 89
imp 6976 119
imp 9133 9134
all 9135
imp 6990 909
imp 9137 89
imp 9138 89
imp 1857 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 9147 119
imp 7001 9148
all 9149
all 9150
spec 2002 127 2833
spec 9151 183 9152
spec 9136 1 9153
spec 9109 6 9154
mp 2156 9155 2833
imp 6927 7188
imp 9157 89
imp 9158 89
imp 1857 9159
imp 9160 89
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 6940 9167
imp 7304 9168
imp 823 5312
all 9170
all 9171
imp 9172 2099
imp 9173 89
imp 9174 89
imp 1857 9175
imp 9176 89
imp 9177 89
all 9178
imp 9179 89
imp 9180 89
all 9181
imp 9182 89
imp 1863 9183
imp 5326 9184
all 9185
spec 2114 127 2833
spec 9186 17 9187
spec 9169 5 9188
mp 1997 9189 2833
mp 1970 9190 2833
mp 9083 9156 9191
intro 9192
mp 2158 2833 9193
spec 9109 5 9154
mp 2156 9195 2833
imp 6942 6938
imp 7304 9197
imp 9172 859
imp 9199 89
imp 9200 89
imp 1857 9201
imp 9202 89
imp 9203 89
all 9204
imp 9205 89
imp 9206 89
all 9207
imp 9208 89
imp 1879 9209
imp 5326 9210
all 9211
spec 2083 127 2833
spec 9212 17 9213
spec 9198 5 9214
mp 1997 9215 2833
mp 1972 9216 2833
mp 6910 9196 9217
intro 9218
mp 2159 9194 9219
intro 9220
intro 9221
intro 9222
gen 9223
gen 9224
gen 9225
gen 9226
mp 2168 9058 9227
intro 9228
imp 1940 89
all 9230
imp 9231 89
imp 2118 9232
all 9233
imp 1910 89
all 9235
imp 9236 89
ind 2118
spec 9235 0 2833
spec 2061 1 2833
mp 2061 9239 9240
intro 9241
mp 9237 9238 9242
imp 2156 89
all 9244
imp 9245 89
spec 9244 1 2833
imp 1972 2156
imp 1967 9248
imp 823 2924
all 9250
all 9251
imp 9252 859
imp 9253 89
imp 9254 89
imp 1857 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 2041 9263
imp 5256 9264
all 9265
spec 2083 17 2833
spec 9266 5 9267
spec 9249 1 9268
mp 2076 9269 2833
mp 2079 9270 2833
mp 1940 9247 9271
intro 9272
mp 9246 2833 9273
intro 9274
spec 9244 208 2833
= 2086 2131
imp 9277 89
all 9278
imp 9279 89
+ 2136 313
= 17 9281
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
imp 9280 9286
imp 9287 89
imp 9288 89
imp 2128 9289
imp 9290 89
imp 9291 89
imp 1857 9292
imp 9293 89
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
imp 1970 9300
imp 1967 9301
imp 9252 2099
imp 9303 89
imp 9304 89
imp 1857 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
imp 2039 9313
imp 5256 9314
all 9315
spec 2114 17 2833
spec 9316 5 9317
spec 9302 1 9318
mp 2076 9319 2833
mp 2078 9320 2833
mp 2110 9276 9321
intro 9322
mp 9246 2833 9323
intro 9324
mp 2079 9275 9325
intro 9326
dne 9327
mp 9246 2833 9328
intro 9329
gen 9330
mp 2117 2833 9331
intro 9332
dne 9333
intro 9334
gen 9335
mp 9234 9243 9336
gen 9337
mp 2120 9229 9338
intro 9339
+ 2129 1
= 9341 5870
imp 9342 89
all 9343
imp 9344 89
+ 5875 593
= 17 9346
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
imp 9345 9351
imp 9352 89
imp 9353 89
imp 6927 9354
imp 9355 89
imp 9356 89
imp 1857 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
all 9363
imp 9364 89
= 7 411
imp 9366 89
all 9367
imp 9368 89
* 1 411
+ 9370 5
= 542 9371
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
imp 9369 9376
imp 9377 89
imp 9378 355
imp 5864 9379
all 9380
all 9381
imp 9382 89
imp 9353 9383
imp 9384 89
imp 9385 89
all 9386
imp 9387 89
imp 9388 89
all 9389
imp 558 355
imp 5939 9391
all 9392
all 9393
imp 9394 89
imp 5958 9395
imp 9396 89
imp 9397 89
all 9398
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
= 969 722
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
imp 719 9408
imp 9409 89
imp 9410 355
imp 713 9411
all 9412
all 9413
imp 9414 89
imp 709 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
all 9423
all 9424
spec 745 5 2833
spec 9425 1 9426
spec 743 313 9427
spec 9403 183 9428
+ 5868 1
= 9430 5945
imp 9431 89
all 9432
imp 9433 89
+ 5950 819
= 17 9435
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
imp 9434 9440
imp 9441 89
imp 9442 89
imp 6965 9443
imp 9444 89
imp 9445 89
imp 1857 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
s 2911
= 184 9455
imp 9456 89
all 9457
imp 9458 89
imp 9459 5920
all 9460
all 9461
+ 5943 1
s 5776
* 9464 5
s 9465
= 9463 9466
imp 9467 89
all 9468
imp 9469 89
* 1 9466
+ 9471 2121
= 17 9472
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
imp 9470 9477
imp 9478 89
imp 9479 89
imp 9462 9480
imp 9481 89
imp 9482 89
imp 1857 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 9488 89
all 9489
imp 9490 89
imp 1917 7408
all 9492
imp 9493 9353
imp 9493 89
= 2728 5870
imp 9496 89
all 9497
imp 9498 89
+ 5875 394
= 17 9500
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
imp 9499 9505
imp 9506 89
imp 9495 9507
imp 9508 89
imp 9494 9509
imp 9510 89
= 127 1850
imp 9512 89
all 9513
imp 9514 89
imp 9515 89
imp 1849 9516
imp 9517 89
= 394 348
imp 9519 89
all 9520
imp 9521 89
imp 9522 89
imp 337 9523
imp 9524 89
= 394 1870
imp 9526 89
all 9527
imp 9528 89
imp 9529 89
imp 1869 9530
imp 9531 89
imp 5305 9532
= 394 1884
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
imp 1883 9538
imp 9539 89
imp 5307 9540
imp 9541 89
imp 9533 9542
imp 9543 89
imp 9525 9544
imp 5939 9545
all 9546
all 9547
= 127 9435
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
imp 9434 9553
imp 9554 89
imp 9555 89
imp 9548 9556
imp 9557 89
imp 9558 89
imp 9518 9559
imp 9560 89
imp 9561 89
all 9562
imp 9563 89
spec 9489 5 2833
spec 9562 1 2833
s 5076
= 246 9567
imp 9568 89
all 9569
imp 9570 89
* 1 9567
+ 9572 0
= 142 9573
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
imp 9571 9578
imp 9579 89
= 246 819
imp 9581 89
all 9582
imp 9583 89
= 246 2121
imp 9585 89
all 9586
imp 9587 89
* 51 142
s 9589
= 7 9590
imp 9591 89
all 9592
imp 9593 89
* 1 9590
+ 9595 5
= 394 9596
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
imp 9594 9601
imp 9602 89
s 4507
= 7 9604
imp 9605 89
all 9606
imp 9607 89
* 1 9604
+ 9609 5
= 127 9610
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
imp 9608 9615
imp 9616 89
imp 9603 9617
imp 9588 9618
spec 9381 0 2833
spec 9619 0 9620
spec 250 394 2833
mp 9584 9621 9622
mp 9580 9623 2833
mp 1857 2833 9624
= 5 549
imp 9626 89
* 771 394
s 9628
= 1865 9629
imp 9630 89
all 9631
imp 9632 89
* 1 9629
+ 9634 6
= 542 9635
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
imp 9633 9640
imp 9641 89
+ 771 1
= 9643 5776
imp 9644 89
all 9645
imp 9646 89
= 2086 5935
imp 9648 89
all 9649
imp 9650 89
* 2085 542
s 9652
= 7 9653
imp 9654 89
all 9655
imp 9656 89
* 1 9653
+ 9658 5
= 549 9659
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
imp 9657 9664
imp 9665 89
* 2085 142
s 9667
= 7 9668
imp 9669 89
all 9670
imp 9671 89
* 1 9668
+ 9673 5
= 394 9674
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
imp 9672 9679
imp 9680 89
imp 9666 9681
imp 9651 9682
imp 729 9378
imp 9459 9684
all 9685
spec 9686 6 2833
spec 9683 208 9687
= 2086 6
imp 9689 89
all 9690
imp 9691 89
imp 8333 9692
spec 190 6 2833
spec 9693 549 9694
mp 2708 9695 2833
mp 9647 9688 9696
imp 2917 9642
= 7 9629
imp 9699 89
all 9700
imp 9701 89
+ 9634 5
= 542 9703
imp 9704 89
all 9705
imp 9706 89
imp 9707 89
imp 9702 9708
imp 9709 89
imp 2919 9710
imp 9711 89
imp 9698 9712
= 695 969
imp 9714 89
all 9715
imp 9716 89
* 313 542
s 9718
= 7 9719
imp 9720 89
all 9721
imp 9722 89
* 1 9719
+ 9724 5
= 549 9725
imp 9726 89
all 9727
imp 9728 89
imp 9729 89
imp 9723 9730
imp 9731 89
imp 5303 1968
all 9733
= 1865 9653
imp 9735 89
all 9736
imp 9737 89
+ 9658 6
= 549 9739
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
imp 9738 9744
imp 9745 89
imp 9734 9746
imp 9734 89
imp 9748 9666
imp 9749 89
imp 9747 9750
imp 9751 89
imp 9732 9752
imp 9717 9753
= 184 2911
imp 9755 89
all 9756
imp 9757 89
* 771 549
s 9759
= 1865 9760
imp 9761 89
all 9762
imp 9763 89
* 1 9760
+ 9765 6
= 720 9766
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
imp 9764 9771
imp 9772 89
imp 5913 9773
= 7 9760
imp 9775 89
all 9776
imp 9777 89
+ 9765 5
= 720 9779
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
imp 9778 9784
imp 9785 89
imp 5915 9786
imp 9787 89
imp 9774 9788
imp 9789 89
imp 729 9790
imp 9758 9791
all 9792
spec 9793 5 2833
spec 9754 1 9794
mp 2708 9795 2833
all 9686
s 5299
= 184 9798
imp 9799 89
all 9800
imp 9801 89
imp 9802 979
all 9803
all 9804
= 695 5935
imp 9806 89
all 9807
imp 9808 89
imp 654 9732
imp 9809 9810
imp 9805 9811
s 5907
= 184 9813
imp 9814 89
all 9815
imp 9816 89
* 183 969
s 9818
= 7 9819
imp 9820 89
all 9821
imp 9822 89
* 1 9819
+ 9824 5
= 2911 9825
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
imp 9823 9830
imp 9831 89
imp 9832 729
imp 9817 9833
all 9834
all 9835
imp 9378 729
imp 9459 9837
imp 9836 9838
all 9839
* 183 2911
s 9841
= 7 9842
imp 9843 89
all 9844
imp 9845 89
* 1 9842
+ 9847 5
= 5299 9848
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
imp 9846 9853
imp 9854 89
imp 9855 978
imp 541 9856
all 9857
all 9858
imp 558 978
imp 986 9860
imp 9859 9861
all 9862
all 9863
* 183 5299
s 9865
= 7 9866
imp 9867 89
all 9868
imp 9869 89
* 1 9866
+ 9871 5
= 5907 9872
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
imp 9870 9877
imp 9878 89
= 2911 551
imp 9880 89
all 9881
imp 9882 89
imp 9883 89
imp 548 9884
imp 9885 89
imp 9879 9886
imp 541 9887
all 9888
all 9889
= 720 673
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
imp 671 9895
imp 9896 89
imp 9897 9832
imp 986 9898
imp 9890 9899
all 9900
all 9901
all 9902
* 183 5907
s 9904
= 7 9905
imp 9906 89
all 9907
imp 9908 89
* 1 9905
+ 9910 5
= 5983 9911
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
imp 9909 9916
imp 9917 89
imp 9918 558
imp 541 9919
all 9920
all 9921
imp 993 9855
imp 986 9923
imp 9922 9924
all 9925
all 9926
all 9927
all 9928
v n14
= 9930 971
imp 9931 89
all 9932
imp 9933 89
imp 9934 89
imp 968 9935
imp 9936 89
imp 9937 558
imp 541 9938
all 9939
all 9940
= 5907 551
imp 9942 89
all 9943
imp 9944 89
imp 9945 89
imp 548 9946
imp 9947 89
imp 993 9948
imp 986 9949
imp 9941 9950
all 9951
all 9952
all 9953
all 9954
all 9955
spec 1002 394 2833
spec 9956 142 9957
spec 9929 127 9958
spec 9903 17 9959
spec 9864 2121 9960
spec 9840 5 9961
spec 9812 1 9962
mp 9797 9963 2833
mp 5864 9964 2833
mp 355 9965 2833
mp 9378 9796 9966
mp 9698 2833 2833
intro 9968
intro 9969
mp 9713 9967 9970
intro 9971
dne 9972
mp 2917 9973 2833
mp 9642 9697 9974
intro 9975
mp 2918 2833 9976
spec 9683 1 9687
mp 9647 9978 9696
mp 9711 2833 2833
intro 9980
intro 9981
mp 9713 9967 9982
intro 9983
dne 9984
mp 2919 9985 2833
mp 9710 9979 9986
intro 9987
mp 2920 9977 9988
intro 9989
intro 9990
= 25 720
imp 9992 89
all 9993
imp 9994 89
imp 1369 8333
imp 136 9996
spec 225 5 2833
spec 9997 549 9998
= 695 6
imp 10000 89
all 10001
imp 10002 89
imp 10003 136
spec 282 5 2833
spec 10004 549 10005
mp 5864 10006 2833
mp 9995 9999 10007
mp 9627 10008 2833
mp 2708 9991 10009
mp 2923 2833 10010
intro 10011
imp 5303 1707
all 10013
* 1864 142
s 10015
= 9643 10016
imp 10017 89
all 10018
imp 10019 89
* 1 10016
+ 10021 183
= 394 10022
imp 10023 89
all 10024
imp 10025 89
imp 10026 89
imp 10020 10027
imp 10028 89
imp 10014 10029
imp 10014 89
= 184 10016
imp 10032 89
all 10033
imp 10034 89
+ 10021 17
= 394 10036
imp 10037 89
all 10038
imp 10039 89
imp 10040 89
imp 10035 10041
imp 10042 89
imp 10031 10043
imp 10044 89
imp 10030 10045
imp 10046 89
subst 1223 5 549 2833 6051
imp 2915 815
imp 5303 10049
all 10050
s 5935
* 10052 142
s 10053
= 1865 10054
imp 10055 89
all 10056
imp 10057 89
* 1 10054
+ 10059 6
= 394 10060
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
imp 10058 10065
imp 10066 89
imp 10051 10067
imp 10051 89
= 7 10054
imp 10070 89
all 10071
imp 10072 89
+ 10059 5
= 394 10074
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
imp 10073 10079
imp 10080 89
imp 10069 10081
imp 10082 89
imp 10068 10083
imp 10084 89
* 5776 127
s 10086
= 7 10087
imp 10088 89
all 10089
imp 10090 89
* 1 10087
+ 10092 5
= 142 10093
imp 10094 89
all 10095
imp 10096 89
imp 10097 89
imp 10091 10098
imp 10099 89
+ 2121 1
= 10101 10087
imp 10102 89
all 10103
imp 10104 89
+ 10092 549
= 142 10106
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
imp 10105 10111
imp 10112 89
+ 5776 1
* 5935 142
s 10115
= 10114 10116
imp 10117 89
all 10118
imp 10119 89
* 1 10116
+ 10121 720
= 394 10122
imp 10123 89
all 10124
imp 10125 89
imp 10126 89
imp 10120 10127
imp 10128 89
= 7 10116
imp 10130 89
all 10131
imp 10132 89
+ 10121 5
= 394 10134
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
imp 10133 10139
imp 10140 89
= 549 1
imp 10141 10142
imp 10129 10143
* 9455 394
s 10145
= 184 10146
imp 10147 89
all 10148
imp 10149 89
* 1 10146
+ 10151 17
= 542 10152
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
imp 10150 10157
imp 10158 89
= 7 10146
imp 10160 89
all 10161
imp 10162 89
+ 10151 5
= 542 10164
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
imp 10163 10169
imp 10170 89
imp 10171 119
imp 10159 10172
all 10173
= 184 9719
imp 10175 89
all 10176
imp 10177 89
+ 9724 17
= 549 10179
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
imp 10178 10184
imp 10185 89
imp 9732 119
imp 10186 10187
all 10188
all 10189
= 720 492
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
imp 490 10195
imp 10196 89
= 720 647
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
imp 646 10202
imp 10203 89
imp 10204 119
imp 10197 10205
all 10206
all 10207
all 10208
spec 660 127 2833
spec 10209 17 10210
spec 10190 549 10211
spec 10174 542 10212
spec 10144 1 10213
* 5776 394
s 10215
= 10101 10216
imp 10217 89
all 10218
imp 10219 89
* 1 10216
+ 10221 549
= 542 10222
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
imp 10220 10227
imp 10228 89
= 10114 5776
imp 10230 89
all 10231
imp 10232 89
+ 5935 1
= 10234 5935
imp 10235 89
all 10236
imp 10237 89
* 5935 542
s 10239
= 7 10240
imp 10241 89
all 10242
imp 10243 89
* 1 10240
+ 10245 5
= 549 10246
imp 10247 89
all 10248
imp 10249 89
imp 10250 89
imp 10244 10251
imp 10252 89
imp 10253 10141
imp 10238 10254
spec 9686 549 2833
spec 10255 542 10256
spec 107 2121 2833
mp 10233 10257 10258
mp 10229 10259 2833
mp 10113 10214 10260
= 184 455
imp 10262 89
all 10263
imp 10264 89
* 1 455
+ 10266 17
= 394 10267
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
imp 10265 10272
imp 10273 89
subst 10274 5 549 2833 2833
mp 10100 10261 10275
subst 10085 542 1 10276 2833
subst 10047 549 5 10048 10277
mp 2923 2833 10278
intro 10279
mp 9627 10012 10280
intro 10281
dne 10282
intro 10283
intro 10284
gen 10285
gen 10286
mp 6927 2833 10287
mp 9353 10288 2833
intro 10289
mp 9356 9625 10290
intro 10291
mp 9359 9566 10292
intro 10293
mp 9564 9565 10294
intro 10295
intro 10296
mp 9494 2833 3631
mp 9493 2833 2833
intro 10299
dne 10300
intro 10301
mp 9508 10298 10302
intro 10303
mp 9511 10297 10304
intro 10305
mp 9382 2833 2833
intro 10307
intro 10308
mp 9384 2833 10309
intro 10310
dne 10311
mp 9382 10306 10312
intro 10313
mp 9353 2833 2833
intro 10315
intro 10316
mp 9384 2833 10317
intro 10318
dne 10319
mp 9353 10314 10320
intro 10321
mp 9385 10322 2833
mp 9491 2833 10323
intro 10324
gen 10325
mp 9387 2833 10326
intro 10327
dne 10328
mp 9454 2833 10329
intro 10330
gen 10331
mp 9390 9429 10332
intro 10333
dne 10334
intro 10335
mp 709 2833 2833
intro 10337
intro 10338
mp 2066 2833 10339
intro 10340
dne 10341
mp 709 10336 10342
intro 10343
mp 2065 2833 2833
intro 10345
intro 10346
mp 2066 2833 10347
intro 10348
dne 10349
mp 2065 10344 10350
intro 10351
mp 2067 2833 2833
intro 10353
intro 10354
mp 2069 2833 10355
intro 10356
dne 10357
mp 2067 10352 10358
intro 10359
mp 1857 2833 2833
intro 10361
intro 10362
mp 2069 2833 10363
intro 10364
dne 10365
mp 1857 10360 10366
intro 10367
mp 2070 10368 2833
mp 9365 2833 10369
intro 10370
gen 10371
mp 2072 2833 10372
intro 10373
dne 10374
mp 9083 2833 10375
intro 10376
gen 10377
mp 2075 2833 10378
intro 10379
dne 10380
intro 10381
intro 10382
gen 10383
gen 10384
gen 10385
mp 2115 9340 10386
intro 10387
imp 9507 89
imp 6927 10389
imp 10390 89
imp 10391 89
imp 1857 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
imp 9507 9383
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
all 10406
spec 9403 17 9428
= 3776 5945
imp 10409 89
all 10410
imp 10411 89
+ 5950 542
= 17 10413
imp 10414 89
all 10415
imp 10416 89
imp 10417 89
imp 10412 10418
imp 10419 89
imp 10420 89
imp 6965 10421
imp 10422 89
imp 10423 89
imp 1857 10424
imp 10425 89
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
all 10430
imp 10431 89
= 10101 9466
imp 10433 89
all 10434
imp 10435 89
+ 9471 549
= 17 10437
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
imp 10436 10442
imp 10443 89
imp 10444 89
imp 9462 10445
imp 10446 89
imp 10447 89
imp 1857 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
all 10454
imp 10455 89
= 127 10413
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
imp 10412 10461
imp 10462 89
imp 10463 89
imp 9548 10464
imp 10465 89
imp 10466 89
imp 9518 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
spec 10454 5 2833
spec 10470 1 2833
mp 9507 10288 2833
intro 10475
mp 10391 9625 10476
intro 10477
mp 10394 10474 10478
intro 10479
mp 10472 10473 10480
intro 10481
intro 10482
mp 9494 2833 10302
mp 9508 10484 3631
intro 10485
mp 9511 10483 10486
intro 10487
mp 10401 2833 10309
intro 10489
dne 10490
mp 9382 10488 10491
intro 10492
mp 9507 2833 2833
intro 10494
intro 10495
mp 10401 2833 10496
intro 10497
dne 10498
mp 9507 10493 10499
intro 10500
mp 10402 10501 2833
mp 10456 2833 10502
intro 10503
gen 10504
mp 10404 2833 10505
intro 10506
dne 10507
mp 10432 2833 10508
intro 10509
gen 10510
mp 10407 10408 10511
intro 10512
dne 10513
intro 10514
mp 709 10515 10342
intro 10516
mp 2065 10517 10350
intro 10518
mp 2067 10519 10358
intro 10520
mp 1857 10521 10366
intro 10522
mp 2070 10523 2833
mp 10400 2833 10524
intro 10525
gen 10526
mp 2072 2833 10527
intro 10528
dne 10529
mp 6910 2833 10530
intro 10531
gen 10532
mp 2075 2833 10533
intro 10534
dne 10535
intro 10536
intro 10537
gen 10538
gen 10539
gen 10540
mp 2084 10388 10541
intro 10542
= 0 1850
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
imp 1849 10548
imp 10549 89
= 0 348
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
imp 337 10555
imp 10556 89
= 0 1870
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
imp 1869 10562
imp 10563 89
imp 3693 10564
imp 3693 89
= 0 1884
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
imp 1883 10571
imp 10572 89
imp 10566 10573
imp 10574 89
imp 10565 10575
imp 10576 89
imp 10557 10577
imp 767 10578
all 10579
all 10580
imp 10550 89
imp 10581 10582
imp 10583 89
imp 10584 89
imp 10550 10585
imp 10586 89
imp 10587 89
all 10588
imp 10589 89
spec 2059 0 2833
* 51 0
s 10592
= 246 10593
imp 10594 89
all 10595
imp 10596 89
* 1 10593
+ 10598 0
= 0 10599
imp 10600 89
all 10601
imp 10602 89
imp 10603 89
imp 10597 10604
imp 10605 89
* 183 0
s 10607
= 7 10608
imp 10609 89
all 10610
imp 10611 89
* 1 10608
+ 10613 5
= 0 10614
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
imp 10612 10619
imp 10620 89
* 771 0
s 10622
= 1865 10623
imp 10624 89
all 10625
imp 10626 89
* 1 10623
+ 10628 6
= 0 10629
imp 10630 89
all 10631
imp 10632 89
imp 10633 89
imp 10627 10634
imp 10635 89
imp 2078 10636
= 7 10623
imp 10638 89
all 10639
imp 10640 89
+ 10628 5
= 0 10642
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
imp 10641 10647
imp 10648 89
imp 2079 10649
imp 10650 89
imp 10637 10651
imp 10652 89
imp 10621 10653
imp 767 10654
all 10655
all 10656
imp 10606 89
imp 10657 10658
imp 10659 89
imp 10660 89
imp 10606 10661
imp 10662 89
spec 10588 0 2833
= 3089 10593
spec 10595 0 2833
= 3089 1
= 1 10593
= 10593 208
mul0 51
law 10670
refl 10593
law 10672
subst 10669 10592 0 10671 10673
subst 10668 10593 51 10674 10673
subst 10667 51 10593 10675 3093
mp 10665 10666 10676
intro 10677
mp 10597 2833 10678
* 0 10593
+ 10680 0
= 0 10681
spec 10601 0 2833
= 1 10681
= 10681 1
+ 0 0
add0 0
law 10687
= 10681 5092
= 10680 1
* 0 51
spec 49 51 2833
= 10680 48
refl 10680
law 10694
subst 10693 10593 51 10674 10695
subst 10690 10691 0 10692 10696
refl 10681
law 10698
subst 10689 10680 0 10697 10699
subst 10685 10686 0 10688 10700
subst 10684 10681 0 10701 10699
mp 10682 10683 10702
intro 10703
mp 10603 10679 10704
intro 10705
mp 10606 2833 10706
= 184 17
imp 10708 89
all 10709
imp 10710 89
spec 196 5 2833
= 2 17
imp 10713 89
all 10714
imp 10715 89
= 695 0
imp 10717 89
all 10718
imp 10719 89
imp 112 8333
imp 10720 10721
= 592 17
imp 10723 89
all 10724
imp 10725 89
= 592 5
imp 10727 89
all 10728
imp 10729 89
imp 123 10730
imp 10726 10731
all 10732
spec 140 6 2833
spec 10733 0 10734
spec 10722 5 10735
mp 767 10736 2833
spec 112 5 2833
mp 10716 10737 10738
mp 10711 10712 10739
intro 10740
dne 10741
intro 10742
intro 10743
gen 10744
gen 10745
mp 10657 2833 10746
mp 10606 10747 10706
intro 10748
mp 10660 10707 10749
intro 10750
mp 10663 10664 10751
intro 10752
mp 10590 10591 10753
intro 10754
gen 10755
mp 2062 10543 10756
intro 10757
imp 2869 2744
imp 10759 89
imp 10760 89
imp 1857 10761
imp 10762 89
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
all 10767
imp 10768 89
imp 2904 1368
imp 10769 10770
spec 5626 17 5627
spec 2981 5 10772
spec 10771 1 10773
mp 2017 10774 2833
mp 2028 10775 2833
intro 10776
intro 10777
gen 10778
gen 10779
gen 10780
mp 2033 10758 10781
intro 10782
imp 2156 119
imp 6910 10784
all 10785
all 10786
imp 2001 10787
all 10788
imp 5007 5572
imp 10790 89
imp 10791 89
imp 1857 10792
imp 10793 89
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
all 10798
imp 10799 89
imp 5018 119
imp 10800 10801
all 10802
all 10803
ind 2001
imp 5554 206
spec 1912 17 2833
spec 10806 1 10807
mp 5018 10808 2833
subst 1243 1 0 10809 3642
spec 10806 5 10807
mp 10800 10811 2833
subst 1368 0 1 10810 10812
intro 10813
intro 10814
gen 10815
gen 10816
mp 10804 10805 10817
= 17 208
imp 6940 10819
imp 6942 1368
imp 10821 89
imp 10820 10822
imp 10823 89
imp 10824 89
imp 7304 10825
imp 10826 89
imp 10827 89
all 10828
imp 6951 2967
imp 10830 89
imp 10831 89
imp 1857 10832
imp 10833 89
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
all 10838
imp 10839 89
imp 6978 209
imp 6980 119
imp 10842 89
imp 10841 10843
imp 10844 89
imp 10845 89
imp 10840 10846
imp 10847 89
imp 10848 89
all 10849
imp 10850 89
imp 6938 10851
imp 7017 209
imp 7019 119
imp 10854 89
imp 10853 10855
imp 10856 89
imp 10857 89
imp 9147 10858
imp 10859 89
imp 10860 89
all 10861
imp 10862 89
imp 9209 10863
all 10864
spec 1985 127 2833
spec 10865 17 10866
spec 10852 5 10867
mp 6910 10868 2833
imp 6978 10819
imp 6980 1368
imp 10871 89
imp 10870 10872
imp 10873 89
imp 10874 89
imp 10840 10875
imp 10876 89
imp 10877 89
all 10878
imp 9758 5920
all 10880
all 10881
* 5776 5
s 10883
= 695 10884
imp 10885 89
all 10886
imp 10887 89
* 1 10884
+ 10889 127
= 17 10890
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
imp 10888 10895
imp 10896 89
imp 10897 89
imp 10882 10898
imp 10899 89
imp 10900 89
imp 1857 10901
imp 10902 89
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
all 10907
imp 10908 89
imp 9493 209
imp 9495 119
imp 10911 89
imp 10910 10912
imp 10913 89
imp 10914 89
imp 10909 10915
imp 10916 89
imp 10917 89
all 10918
imp 10919 89
imp 6976 10920
imp 5999 909
imp 10922 89
imp 10923 89
imp 1857 10924
imp 10925 89
imp 10926 89
all 10927
imp 10928 89
imp 10929 89
all 10930
imp 10931 89
imp 6026 209
imp 6028 119
imp 10934 89
imp 10933 10935
imp 10936 89
imp 10937 89
imp 10932 10938
imp 10939 89
imp 10940 89
all 10941
imp 10942 89
imp 6321 10943
all 10944
spec 1985 142 2833
spec 10945 127 10946
spec 10921 5 10947
mp 9107 10948 2833
= 127 17
mp 10871 2833 2833
intro 10951
intro 10952
mp 10873 2833 10953
intro 10954
dne 10955
mp 6980 10956 2833
subst 1204 17 1 10957 3017
= 2728 10884
imp 10959 89
all 10960
imp 10961 89
+ 10889 394
= 17 10963
imp 10964 89
all 10965
imp 10966 89
imp 10967 89
imp 10962 10968
imp 10969 89
imp 10970 89
imp 10882 10971
imp 10972 89
imp 10973 89
imp 1857 10974
imp 10975 89
imp 10976 89
all 10977
imp 10978 89
imp 10979 89
all 10980
imp 10981 89
imp 10909 1368
imp 10982 10983
= 184 5299
imp 10985 89
all 10986
imp 10987 89
imp 10988 5996
all 10989
all 10990
* 5935 5
s 10992
= 592 10993
imp 10994 89
all 10995
imp 10996 89
* 1 10993
+ 10998 142
= 17 10999
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
imp 10997 11004
imp 11005 89
imp 11006 89
imp 10991 11007
imp 11008 89
imp 11009 89
imp 1857 11010
imp 11011 89
imp 11012 89
all 11013
imp 11014 89
imp 11015 89
all 11016
imp 11017 89
= 695 10993
imp 11019 89
all 11020
imp 11021 89
+ 10998 127
= 17 11023
imp 11024 89
all 11025
imp 11026 89
imp 11027 89
imp 11022 11028
imp 11029 89
imp 11030 89
imp 10991 11031
imp 11032 89
imp 11033 89
imp 1857 11034
imp 11035 89
imp 11036 89
all 11037
imp 11038 89
imp 11039 89
all 11040
imp 11041 89
imp 11042 119
imp 11018 11043
all 11044
spec 11045 5 2833
spec 10984 1 11046
mp 6962 11047 2833
mp 10840 11048 2833
subst 1368 1 17 10958 11049
= 127 6
imp 6978 11051
imp 6980 1367
imp 11053 89
imp 11052 11054
mp 11053 2833 2833
intro 11056
intro 11057
mp 11055 2833 11058
intro 11059
dne 11060
mp 6980 11061 2833
subst 3922 5 17 11050 11062
mp 10950 2833 11063
intro 11064
= 183 1
mp 10870 2833 2833
intro 11067
intro 11068
mp 10873 2833 11069
intro 11070
dne 11071
mp 6978 11072 2833
subst 1204 17 208 11073 3017
= 183 208
refl 6
law 11076
subst 11075 5 1 11049 11077
subst 11066 208 17 11074 11078
mp 11052 2833 2833
intro 11080
intro 11081
mp 11055 2833 11082
intro 11083
dne 11084
mp 6978 11085 2833
subst 3922 6 17 11079 11086
mp 10950 2833 11087
intro 11088
mp 6980 11065 11089
intro 11090
dne 11091
intro 11092
mp 10874 2833 2833
intro 11094
intro 11095
mp 10876 2833 11096
intro 11097
dne 11098
mp 10874 11093 11099
intro 11100
mp 10840 2833 2833
intro 11102
intro 11103
mp 10876 2833 11104
intro 11105
dne 11106
mp 10840 11101 11107
intro 11108
mp 10877 11109 2833
mp 10950 2833 11110
intro 11111
gen 11112
mp 10879 10949 11113
intro 11114
dne 11115
intro 11116
mp 10824 2833 2833
intro 11118
intro 11119
mp 10826 2833 11120
intro 11121
dne 11122
mp 10824 11117 11123
intro 11124
mp 7304 2833 2833
intro 11126
intro 11127
mp 10826 2833 11128
intro 11129
dne 11130
mp 7304 11125 11131
intro 11132
mp 10827 11133 2833
mp 37 2833 11134
intro 11135
gen 11136
mp 10829 10869 11137
intro 11138
dne 11139
intro 11140
intro 11141
gen 11142
gen 11143
intro 11144
gen 11145
mp 10789 10818 11146
gen 11147
mp 2003 10783 11148
intro 11149
imp 10829 89
= 127 208
imp 6978 11152
imp 6980 3812
imp 11154 89
imp 11153 11155
imp 11156 89
imp 11157 89
imp 10840 11158
imp 11159 89
imp 11160 89
all 11161
imp 11162 89
* 593 17
s 11164
= 7 11165
imp 11166 89
all 11167
imp 11168 89
* 1 11165
+ 11170 5
= 127 11171
imp 11172 89
all 11173
imp 11174 89
imp 11175 89
imp 11169 11176
imp 11177 89
imp 11178 89
all 11179
imp 9525 89
all 11181
imp 11182 89
all 11183
spec 365 5 2833
spec 11184 1 11185
spec 363 127 11186
imp 9493 7969
imp 9495 3922
imp 11189 89
imp 11188 11190
imp 11191 89
imp 11192 89
imp 10909 11193
imp 11194 89
imp 11195 89
all 11196
imp 11197 89
spec 11196 1 2833
= 142 1850
imp 11200 89
all 11201
imp 11202 89
imp 11203 89
imp 1849 11204
imp 11205 89
= 542 348
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
imp 337 11211
imp 11212 89
= 542 1870
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
imp 1869 11218
imp 11219 89
imp 2917 11220
= 542 1884
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
imp 1883 11226
imp 11227 89
imp 2919 11228
imp 11229 89
imp 11221 11230
imp 11231 89
imp 11213 11232
imp 2708 11233
all 11234
all 11235
= 184 2730
imp 11237 89
all 11238
imp 11239 89
+ 2735 17
= 142 11241
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
imp 11240 11246
imp 11247 89
imp 11248 89
imp 11236 11249
imp 11250 89
imp 11251 89
imp 11206 11252
imp 11253 89
imp 11254 89
all 11255
imp 11256 89
spec 10838 17 2833
= 246 9604
imp 11259 89
all 11260
imp 11261 89
+ 9609 0
= 127 11263
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
imp 11262 11268
imp 11269 89
* 771 142
s 11271
= 1865 11272
imp 11273 89
all 11274
imp 11275 89
* 1 11272
+ 11277 6
= 394 11278
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
imp 11276 11283
imp 11284 89
imp 1946 11285
= 7 11272
imp 11287 89
all 11288
imp 11289 89
+ 11277 5
= 394 11291
imp 11292 89
all 11293
imp 11294 89
imp 11295 89
imp 11290 11296
imp 11297 89
imp 1948 11298
imp 11299 89
imp 11286 11300
imp 11301 89
imp 993 11302
imp 874 11303
all 11304
all 11305
imp 11306 11179
imp 11307 89
imp 11308 89
imp 11270 11309
imp 11310 89
spec 11255 5 2833
mp 11270 2833 2833
= 695 5776
imp 11314 89
all 11315
imp 11316 89
= 7 414
imp 11318 89
all 11319
imp 11320 89
* 1 414
+ 11322 5
= 542 11323
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
imp 11321 11328
imp 11329 89
imp 2915 1968
all 11331
* 2085 394
s 11333
= 1865 11334
imp 11335 89
all 11336
imp 11337 89
* 1 11334
+ 11339 6
= 542 11340
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
imp 11338 11345
imp 11346 89
imp 11332 11347
imp 11332 89
= 7 11334
imp 11350 89
all 11351
imp 11352 89
+ 11339 5
= 542 11354
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
imp 11353 11359
imp 11360 89
imp 11349 11361
imp 11362 89
imp 11348 11363
imp 11364 89
imp 11330 11365
imp 11317 11366
* 771 542
s 11368
= 1865 11369
imp 11370 89
all 11371
imp 11372 89
* 1 11369
+ 11374 6
= 549 11375
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
imp 11373 11380
imp 11381 89
imp 5305 11382
= 7 11369
imp 11384 89
all 11385
imp 11386 89
+ 11374 5
= 549 11388
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
imp 11387 11393
imp 11394 89
imp 5307 11395
imp 11396 89
imp 11383 11397
imp 11398 89
imp 558 11399
imp 5939 11400
all 11401
spec 11402 5 2833
spec 11367 1 11403
+ 549 1
= 11405 2121
imp 11406 89
all 11407
imp 11408 89
= 695 720
imp 11410 89
all 11411
imp 11412 89
+ 720 1
= 11414 5
imp 11415 89
all 11416
imp 11417 89
imp 11418 8333
imp 11413 11419
spec 10733 542 10734
spec 11420 819 11421
mp 874 11422 2833
spec 117 542 2833
mp 11409 11423 11424
mp 2125 11404 11425
mp 993 11426 2833
intro 11427
intro 11428
gen 11429
gen 11430
mp 11306 2833 11431
mp 11178 11432 2833
intro 11433
mp 11308 11313 11434
intro 11435
mp 11311 11312 11436
intro 11437
mp 11257 11258 11438
intro 11439
mp 10840 2833 11440
* 2129 17
s 11442
= 1865 11443
imp 11444 89
all 11445
imp 11446 89
* 1 11443
+ 11448 6
= 127 11449
imp 11450 89
all 11451
imp 11452 89
imp 11453 89
imp 11447 11454
imp 11455 89
= 592 11443
imp 11457 89
all 11458
imp 11459 89
+ 11448 142
= 127 11461
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 11460 11466
imp 11467 89
* 5868 127
s 11469
= 2728 11470
imp 11471 89
all 11472
imp 11473 89
* 1 11470
+ 11475 394
= 142 11476
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
imp 11474 11481
imp 11482 89
= 7 11470
imp 11484 89
all 11485
imp 11486 89
+ 11475 5
= 142 11488
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
imp 11487 11493
imp 11494 89
imp 11495 3922
imp 11483 11496
* 5943 142
s 11498
= 184 11499
imp 11500 89
all 11501
imp 11502 89
* 1 11499
+ 11504 17
= 394 11505
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
imp 11503 11510
imp 11511 89
= 7 11499
imp 11513 89
all 11514
imp 11515 89
+ 11504 5
= 394 11517
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
imp 11516 11522
imp 11523 89
imp 11524 119
imp 11512 11525
all 11526
= 184 414
imp 11528 89
all 11529
imp 11530 89
+ 11322 17
= 542 11532
imp 11533 89
all 11534
imp 11535 89
imp 11536 89
imp 11531 11537
imp 11538 89
imp 11330 119
imp 11539 11540
all 11541
all 11542
= 549 492
imp 11544 89
all 11545
imp 11546 89
imp 11547 89
imp 490 11548
imp 11549 89
= 549 647
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
imp 646 11555
imp 11556 89
imp 11557 119
imp 11550 11558
all 11559
all 11560
all 11561
spec 660 17 2833
spec 11562 5 11563
spec 11543 591 11564
spec 11527 127 11565
spec 11497 208 11566
mp 11468 11567 2833
imp 6978 11456
= 7 11443
imp 11570 89
all 11571
imp 11572 89
+ 11448 5
= 127 11574
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
imp 11573 11579
imp 11580 89
imp 6980 11581
imp 11582 89
imp 11569 11583
= 2728 593
imp 11585 89
all 11586
imp 11587 89
= 3776 819
imp 11589 89
all 11590
imp 11591 89
* 819 127
s 11593
= 7 11594
imp 11595 89
all 11596
imp 11597 89
* 1 11594
+ 11599 5
= 142 11600
imp 11601 89
all 11602
imp 11603 89
imp 11604 89
imp 11598 11605
imp 11606 89
= 1865 11470
imp 11608 89
all 11609
imp 11610 89
+ 11475 6
= 142 11612
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
imp 11611 11617
imp 11618 89
imp 9493 11619
imp 9495 11495
imp 11621 89
imp 11620 11622
imp 11623 89
imp 11607 11624
imp 11592 11625
imp 2125 11303
all 11627
spec 11628 142 2833
spec 11626 1 11629
spec 107 591 2833
mp 11588 11630 11631
mp 11178 11632 2833
mp 11569 2833 2833
intro 11634
intro 11635
mp 11584 11633 11636
intro 11637
dne 11638
mp 6978 11639 2833
mp 11456 11568 11640
intro 11641
mp 11153 2833 11642
spec 11497 1 11566
mp 11468 11644 2833
mp 11582 2833 2833
intro 11646
intro 11647
mp 11584 11633 11648
intro 11649
dne 11650
mp 6980 11651 2833
mp 11581 11645 11652
intro 11653
mp 11154 11643 11654
intro 11655
mp 11157 11441 11656
intro 11657
mp 11160 11199 11658
intro 11659
mp 11198 2833 11660
intro 11661
gen 11662
mp 11180 11187 11663
intro 11664
dne 11665
intro 11666
mp 858 2833 2833
intro 11668
intro 11669
mp 1930 2833 11670
intro 11671
dne 11672
mp 858 11667 11673
intro 11674
mp 1929 2833 2833
intro 11676
intro 11677
mp 1930 2833 11678
intro 11679
dne 11680
mp 1929 11675 11681
intro 11682
mp 1931 2833 2833
intro 11684
intro 11685
mp 1933 2833 11686
intro 11687
dne 11688
mp 1931 11683 11689
intro 11690
mp 1933 2833 10363
intro 11692
dne 11693
mp 1857 11691 11694
intro 11695
mp 1934 11696 2833
mp 11163 2833 11697
intro 11698
gen 11699
mp 1936 2833 11700
intro 11701
dne 11702
mp 11151 2833 11703
intro 11704
gen 11705
mp 1939 2833 11706
intro 11707
dne 11708
intro 11709
gen 11710
gen 11711
gen 11712
mp 1986 11150 11713
intro 11714
= 592 9604
imp 11716 89
all 11717
imp 11718 89
+ 9609 142
= 127 11720
imp 11721 89
all 11722
imp 11723 89
imp 11724 89
imp 11719 11725
imp 11726 89
imp 9617 3812
imp 11727 11728
= 184 9567
imp 11730 89
all 11731
imp 11732 89
+ 9572 17
= 142 11734
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
imp 11733 11739
imp 11740 89
= 7 9567
imp 11742 89
all 11743
imp 11744 89
+ 9572 5
= 142 11746
imp 11747 89
all 11748
imp 11749 89
imp 11750 89
imp 11745 11751
imp 11752 89
imp 11753 119
imp 11741 11754
all 11755
= 542 492
imp 11757 89
all 11758
imp 11759 89
imp 11760 89
imp 490 11761
imp 11762 89
= 542 647
imp 11764 89
all 11765
imp 11766 89
imp 11767 89
imp 646 11768
imp 11769 89
imp 11770 119
imp 11763 11771
all 11772
all 11773
all 11774
spec 660 5 2833
spec 11775 1 11776
spec 658 0 11777
spec 11756 17 11778
spec 11729 0 11779
mp 802 11780 2833
mp 1857 11781 2833
intro 11782
mp 802 2833 2833
intro 11784
intro 11785
mp 1900 2833 11786
intro 11787
dne 11788
mp 802 11783 11789
intro 11790
mp 1899 2833 2833
intro 11792
intro 11793
mp 1900 2833 11794
intro 11795
dne 11796
mp 1899 11791 11797
intro 11798
mp 1901 2833 2833
intro 11800
intro 11801
mp 1903 2833 11802
intro 11803
dne 11804
mp 1901 11799 11805
intro 11806
mp 1903 2833 10363
intro 11808
dne 11809
mp 1857 11807 11810
intro 11811
mp 1904 11812 2833
mp 1170 2833 11813
intro 11814
gen 11815
mp 1906 2833 11816
intro 11817
dne 11818
mp 1171 2833 11819
intro 11820
gen 11821
mp 1909 2833 11822
intro 11823
dne 11824
intro 11825
gen 11826
gen 11827
mp 1913 11715 11828
intro 11829
= 8 747
imp 11831 89
all 11832
imp 11833 89
spec 228 747 4428
imp 1120 787
all 11836
all 11837
imp 11838 2610
imp 11839 89
imp 11840 89
imp 763 11841
imp 11842 89
imp 11843 89
all 11844
imp 11845 89
imp 11846 89
all 11847
imp 11848 89
imp 11849 1826
imp 1801 11850
all 11851
all 11852
imp 11853 89
imp 1248 11854
imp 11855 89
mp 1839 2833 2833
intro 11857
intro 11858
mp 1841 2833 11859
intro 11860
dne 11861
+ 51 1127
= 11863 1789
spec 1793 1127 2833
= 11863 1
= 11863 246
refl 11863
law 11868
subst 11867 1127 3022 3107 11869
subst 11866 3023 1789 3113 11870
mp 11864 11865 11871
intro 11872
mp 1795 11862 11873
mp 1835 2833 2833
intro 11875
intro 11876
mp 1837 11874 11877
intro 11878
dne 11879
spec 1834 747 11880
mp 1248 2833 4603
= 1 369
= 1253 1789
imp 11884 89
all 11885
imp 11886 89
imp 1799 1707
all 11888
imp 11889 1746
imp 11887 11890
= 1253 17
imp 11892 89
all 11893
imp 11894 89
imp 1709 1746
imp 11895 11896
all 11897
spec 1763 747 2833
spec 11898 1789 11899
spec 11891 5 11900
= 3019 1789
spec 11885 747 2833
mp 11902 11903 3183
intro 11904
mp 11887 11901 11905
mp 1801 11906 2833
mp 2560 4626 11907
+ 127 1816
= 11909 1819
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
all 11914
imp 11915 89
* 1789 0
+ 17 11917
= 11918 1819
imp 11919 89
all 11920
imp 11921 89
spec 11914 0 2833
+ 5 11917
* 1 208
* 1789 11925
+ 51 11926
= 11924 11927
spec 11920 11925 2833
= 11918 1
* 17 17
= 1124 1
* 1696 1696
* 1682 1682
= 11934 1
* 1 1
+ 11936 11936
+ 11936 11937
+ 11936 11938
+ 1 11939
+ 1 11940
+ 1 11941
+ 1 11942
+ 51 11943
* 5 6
* 1789 11945
+ 51 11946
= 1 11947
= 11947 246
= 11946 1
+ 1 11936
* 3023 11951
+ 5 369
* 3023 11953
= 11954 1
+ 1 11938
+ 1 11956
+ 1 11957
+ 11951 11958
+ 369 369
+ 369 11960
+ 5 11961
+ 5 11962
+ 5 11963
+ 11953 11964
= 11965 1
+ 11936 11958
+ 1 11967
+ 369 11964
+ 5 11969
= 11970 8
= 11969 1
+ 11936 11957
+ 1 11973
+ 369 11963
+ 5 11975
= 11976 8
= 11975 1
+ 11936 11956
+ 1 11979
+ 369 11962
+ 5 11981
= 11982 8
+ 369 8
+ 369 1
+ 5 11985
= 11984 11986
+ 11931 8
+ 11931 1
+ 5 11989
= 11988 11990
all 11991
spec 34 11936 2833
spec 11992 1 11993
spec 11987 11938 11994
refl 11980
law 11996
subst 11983 11979 11940 11995 11997
spec 11987 11956 11994
subst 11978 11980 11941 11998 11999
refl 11974
law 12001
subst 11977 11973 11941 12000 12002
spec 11987 11957 11994
subst 11972 11974 11942 12003 12004
refl 11968
law 12006
subst 11971 11967 11942 12005 12007
+ 11953 1
= 12009 11986
spec 22 11936 4702
spec 12010 11958 12011
subst 11966 11968 11943 12008 12012
* 51 11951
* 3022 11951
+ 12014 12015
* 51 11953
* 3022 11953
+ 12017 12018
= 12019 1
+ 11951 12015
+ 11953 12018
= 12022 12009
= 12018 1
+ 1 11937
+ 1 12025
+ 11951 12026
+ 5 11960
+ 5 12028
+ 11953 12029
= 12030 1
+ 11936 12026
+ 1 12032
+ 369 12029
+ 5 12034
= 12035 8
= 12034 1
+ 11936 12025
+ 1 12038
+ 369 12028
+ 5 12040
= 12041 8
spec 11987 11937 11994
refl 12039
law 12044
subst 12042 12038 11956 12043 12045
spec 11987 12025 11994
subst 12037 12039 11957 12046 12047
refl 12033
law 12049
subst 12036 12032 11957 12048 12050
spec 12010 12026 12011
subst 12031 12033 11958 12051 12052
* 3021 11951
+ 12014 12054
* 3021 11953
+ 12017 12056
= 12057 1
+ 11951 12054
+ 11953 12056
= 12060 12009
= 12056 1
+ 11951 11951
+ 11953 11953
= 12064 1
+ 11936 11951
+ 1 12066
+ 369 11953
+ 5 12068
= 12069 8
spec 11987 11936 11994
refl 12067
law 12072
subst 12070 12066 12025 12071 12073
spec 12010 11951 12011
subst 12065 12067 12026 12074 12075
+ 12014 12014
+ 12017 12017
= 12078 1
+ 11951 12014
+ 11953 12017
= 12081 12009
= 12017 1
* 51 11936
+ 55 12084
* 51 369
+ 749 12086
= 12087 1
+ 1 12084
+ 5 12086
= 12090 8
spec 56 11936 2833
refl 12089
law 12093
subst 12091 12084 11936 12092 12094
+ 1 12086
= 12087 12096
refl 12085
law 12098
subst 12097 55 1 4520 12099
subst 12088 12089 11951 12095 12100
spec 3145 1 3146
spec 3144 11936 12102
subst 12083 12085 11951 12101 12103
refl 12080
law 12105
subst 12082 12014 11951 12104 12106
+ 1 12017
= 12078 12108
refl 12077
law 12110
subst 12109 12014 11951 12104 12111
subst 12079 12080 12063 12107 12112
spec 3161 11951 3167
subst 12062 12077 12063 12113 12114
subst 12062 12063 12026 12076 12115
refl 12059
law 12117
subst 12061 12054 12026 12116 12118
+ 1 12056
= 12057 12120
refl 12055
law 12122
subst 12121 12014 11951 12104 12123
subst 12058 12059 12027 12119 12124
* 3022 1
+ 55 3159
= 12126 12127
spec 3165 3021 3166
spec 12128 11951 12129
subst 12024 12055 12027 12125 12130
subst 12024 12027 11958 12053 12131
refl 12021
law 12133
subst 12023 12015 11958 12132 12134
+ 1 12018
= 12019 12136
refl 12016
law 12138
subst 12137 12014 11951 12104 12139
subst 12020 12021 11959 12135 12140
* 3023 1
+ 55 12126
= 12142 12143
spec 3165 3022 3166
spec 12144 11951 12145
subst 11955 12016 11959 12141 12146
subst 11955 11959 11943 12013 12147
* 3023 11925
* 3023 11945
= 12150 12142
= 11945 1
* 1 246
* 5 3034
= 12154 1
+ 52 11936
* 5 51
+ 12157 369
+ 1 369
= 12158 12159
spec 53 1 2833
refl 12156
law 12162
subst 12160 52 1 12161 12163
* 5 246
+ 12157 59
= 12165 12166
spec 74 1 2833
spec 73 51 12168
spec 12167 1 12169
subst 12155 12156 11951 12164 12170
= 11945 59
refl 11925
law 12173
subst 12172 208 246 5107 12174
subst 12152 12153 11951 12171 12175
refl 12149
law 12177
subst 12151 11925 11951 12176 12178
* 1 11945
= 11946 12180
refl 11926
law 12182
subst 12181 1789 3023 3112 12183
subst 11950 12149 11952 12179 12184
subst 11950 11952 11943 12148 12185
refl 11927
law 12187
subst 11949 11926 11943 12186 12188
subst 11948 11927 11944 12189 12188
* 4648 4648
+ 51 4680
* 12192 12192
= 12193 1
+ 4648 11941
+ 369 11961
+ 5 12196
+ 5 12197
+ 12192 12198
= 12199 1
+ 1270 11941
+ 51 12201
+ 4680 12198
+ 51 12203
= 12204 246
spec 4701 11941 4703
refl 12202
law 12207
subst 12205 12201 11943 12206 12208
+ 12192 1
+ 51 4699
= 12210 12211
spec 3038 1270 3039
spec 12212 11941 12213
subst 12200 12202 11944 12209 12214
* 51 4648
* 1270 4648
+ 12216 12217
* 51 12192
* 4680 12192
+ 12219 12220
= 12221 1
+ 4648 12217
+ 12192 12220
= 12224 12210
= 12220 1
+ 12025 12025
+ 12028 12028
= 12228 1
+ 11937 12025
+ 1 12230
+ 11960 12028
+ 5 12232
= 12233 8
= 12232 1
+ 11936 12038
+ 369 12040
= 12237 11985
refl 12236
law 12239
subst 12238 12038 11956 12043 12240
+ 11960 1
+ 369 11985
= 12242 12243
+ 11931 5
+ 12245 1
= 12246 11988
all 12247
spec 23 11936 2833
spec 12248 11936 12249
spec 12244 12025 12250
subst 12235 12236 11979 12241 12251
subst 12235 11979 11940 11995 12252
refl 12231
law 12254
subst 12234 12230 11940 12253 12255
+ 12028 1
+ 5 12242
= 12257 12258
spec 22 11937 4702
spec 12259 12025 12260
subst 12229 12231 11941 12256 12261
* 1 4648
+ 12263 12263
* 5 12192
+ 12265 12265
= 12266 1
+ 12025 12263
+ 12028 12265
= 12269 12257
= 12265 1
* 1 1270
+ 52 12272
* 5 4680
+ 12157 12274
= 12275 1
+ 1 12272
+ 5 12274
= 12278 8
* 5 8
+ 369 59
= 12280 12281
spec 73 1 12168
spec 12282 1 12283
refl 12277
law 12285
subst 12279 12272 11937 12284 12286
+ 1 12274
= 12275 12288
refl 12273
law 12290
subst 12289 52 1 12161 12291
subst 12276 12277 12025 12287 12292
spec 12167 1270 12169
subst 12271 12273 12025 12293 12294
refl 12268
law 12296
subst 12270 12263 12025 12295 12297
+ 1 12265
= 12266 12299
refl 12264
law 12301
subst 12300 12263 12025 12295 12302
subst 12267 12268 12227 12298 12303
* 4680 1
+ 59 59
= 12305 12306
spec 80 1 2833
spec 79 1 12308
spec 12307 4648 12309
subst 12226 12264 12227 12304 12310
subst 12226 12227 11941 12262 12311
refl 12223
law 12313
subst 12225 12217 11941 12312 12314
+ 1 12220
= 12221 12316
= 12219 1
* 51 1270
+ 3124 12319
* 51 4680
+ 3124 12321
= 12322 1
+ 51 12319
+ 51 12321
= 12325 246
= 12321 1
spec 3144 1 12102
subst 12327 3160 1270 4667 12328
refl 12324
law 12330
subst 12326 12319 1270 12329 12331
+ 1 12321
= 12322 12333
refl 12320
law 12335
subst 12334 3124 51 3129 12336
subst 12323 12324 4648 12332 12337
spec 3141 1270 3147
subst 12318 12320 4648 12338 12339
refl 12218
law 12341
subst 12317 12216 4648 12340 12342
subst 12222 12223 12195 12315 12343
* 12192 1
+ 55 12305
= 12345 12346
spec 3165 1270 3166
spec 12347 4648 12348
subst 12194 12218 12195 12344 12349
subst 12194 12195 11944 12215 12350
* 4648 1696
* 12192 1682
= 12353 12345
refl 12352
law 12355
subst 12354 1696 4648 4711 12356
* 1 1682
= 11934 12358
refl 11933
law 12360
subst 12359 1696 4648 4711 12361
subst 11935 12352 12191 12357 12362
subst 11935 12191 11944 12351 12363
subst 11935 11944 11927 12190 12364
= 11936 11934
subst 1204 17 1696 2833 3017
subst 12366 1696 17 12367 12361
subst 11932 11933 11927 12365 12368
subst 1368 11931 11927 12369 2833
= 11918 25
= 11917 1
* 3023 0
mul0 3023
law 12374
= 11917 4723
refl 11917
law 12377
subst 12376 1789 3023 3112 12378
subst 12372 12373 0 12375 12379
refl 11924
law 12381
subst 12371 11917 0 12380 12382
subst 11930 4715 5 4717 12383
subst 11930 5 11927 12370 12384
mp 11928 11929 12385
intro 12386
mp 11922 11923 12387
intro 12388
mp 11916 2833 12389
intro 12390
gen 12391
mp 4614 11908 12392
intro 12393
dne 12394
intro 12395
* 142 142
s 12397
+ 12398 1
= 12399 1129
imp 12400 89
all 12401
imp 12402 89
+ 1134 12397
= 17 12404
imp 12405 89
all 12406
imp 12407 89
imp 12408 89
imp 12403 12409
imp 12410 89
imp 12411 89
imp 11838 12412
imp 12413 89
imp 12414 89
imp 763 12415
imp 12416 89
imp 12417 89
all 12418
imp 12419 89
imp 12420 89
all 12421
imp 12422 89
imp 1120 839
all 12424
all 12425
imp 12426 3827
imp 12427 89
imp 12428 89
imp 763 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
imp 12434 89
all 12435
imp 12436 89
imp 12426 2610
imp 12438 89
imp 12439 89
imp 763 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
imp 12445 89
all 12446
imp 12447 89
imp 12448 119
imp 12437 12449
imp 1120 890
all 12451
all 12452
imp 12453 3827
imp 12454 89
imp 12455 89
imp 763 12456
imp 12457 89
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
all 12462
imp 12463 89
imp 12453 2610
imp 12465 89
imp 12466 89
imp 763 12467
imp 12468 89
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
all 12473
imp 12474 89
imp 12475 119
imp 12464 12476
all 12477
spec 4855 747 4856
spec 12478 1 12479
spec 12450 369 12480
mp 11849 12481 2833
spec 1154 5 2833
mp 12423 12482 12483
mp 11883 12396 12484
intro 12485
intro 12486
gen 12487
gen 12488
mp 11853 11882 12489
intro 12490
mp 11856 11881 12491
mp 11834 11835 12492
imp 3599 3597
imp 259 12494
spec 225 51 2833
spec 12495 1 12496
mp 1833 2833 2833
intro 12498
intro 12499
mp 1837 11874 12500
intro 12501
dne 12502
mp 1832 12503 4488
intro 12504
dne 12505
mp 259 12497 12506
= 51 1127
= 748 1127
imp 12509 89
all 12510
imp 12511 89
spec 3600 1127 3601
+ 747 51
= 12514 1127
spec 12510 51 2833
= 12514 1
= 1 1127
subst 12518 1127 3022 3107 3104
= 12514 4689
refl 12514
law 12521
subst 12520 747 3021 3102 12522
subst 12517 3028 3022 3041 12523
subst 12517 3022 1127 12519 12524
mp 12515 12516 12525
intro 12526
mp 12512 12513 12527
= 748 1789
imp 12529 89
all 12530
imp 12531 89
+ 1789 1
= 12533 1789
imp 12534 89
all 12535
imp 12536 89
+ 1127 1816
= 12538 1819
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
all 12543
imp 12544 89
+ 17 1818
= 12538 12546
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
all 12551
imp 12552 89
= 7 1789
imp 12554 89
all 12555
imp 12556 89
imp 12557 3068
imp 12537 12558
imp 12553 12559
= 11909 12546
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
all 12565
imp 12566 89
= 184 1789
imp 12568 89
all 12569
imp 12570 89
imp 12557 119
imp 12571 12572
imp 12567 12573
all 12574
spec 1485 1789 2833
spec 12575 1127 12576
spec 12560 51 12577
* 5 1127
s 12579
+ 12580 1
= 12581 773
imp 12582 89
all 12583
imp 12584 89
+ 778 12579
= 142 12586
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
imp 12585 12591
imp 12592 89
imp 355 12593
imp 541 12594
all 12595
all 12596
= 12533 2990
imp 12598 89
all 12599
imp 12600 89
+ 2995 1127
= 17 12602
imp 12603 89
all 12604
imp 12605 89
imp 12606 89
imp 12601 12607
imp 12608 89
imp 12609 89
imp 12597 12610
imp 12611 89
imp 12612 89
imp 763 12613
imp 12614 89
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
all 12619
imp 12620 89
= 59 1127
imp 12622 89
all 12623
imp 12624 89
imp 12625 815
imp 1799 12626
all 12627
imp 713 12594
all 12629
all 12630
imp 12631 1007
imp 12632 89
imp 12633 89
imp 763 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
imp 12642 1826
imp 12628 12643
mp 1830 2833 2833
intro 12645
intro 12646
mp 1832 12503 12647
intro 12648
dne 12649
spec 1829 1127 12650
spec 12644 1127 12651
imp 1799 815
imp 12625 12653
all 12654
imp 12625 1707
all 12656
imp 298 12626
all 12658
imp 12657 12659
spec 1714 1127 2833
spec 12660 1789 12661
* 1127 1127
+ 12663 1816
= 12664 1819
imp 12665 89
all 12666
imp 12667 89
imp 12668 89
all 12669
imp 12670 89
+ 12663 69
= 12672 1777
imp 12673 89
all 12674
imp 12675 89
imp 12676 89
all 12677
imp 12678 89
imp 12679 12657
* 127 1127
+ 12681 69
= 12682 1777
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
all 12687
imp 12688 89
imp 12689 1709
all 12690
spec 1787 1127 2833
spec 12691 1127 12692
spec 12680 1789 12693
+ 12663 11917
= 12695 1819
imp 12696 89
all 12697
imp 12698 89
spec 12669 0 2833
* 1789 747
+ 51 12701
= 12695 12702
spec 12697 747 2833
= 12695 1
+ 51 3023
+ 51 12706
+ 51 12707
+ 51 12708
+ 51 12709
= 1 12702
= 12702 246
= 12701 1
* 3023 3021
= 12714 1
+ 3021 12707
spec 3033 12707 3040
* 3022 3021
+ 3118 12718
= 12719 1
+ 3021 12718
= 12721 3031
= 12718 1
+ 3021 3023
spec 3033 3023 3040
+ 3118 3114
= 12726 1
+ 3021 3114
= 12728 3031
refl 12728
law 12730
subst 12729 3114 3023 3170 12731
+ 1 3114
= 12726 12733
refl 12726
law 12735
subst 12734 3118 3021 3149 12736
subst 12727 12728 12724 12732 12737
spec 12128 3021 12129
subst 12723 12726 12724 12738 12739
subst 12723 12724 12707 12725 12740
refl 12721
law 12742
subst 12722 12718 12707 12741 12743
+ 1 12718
= 12719 12745
refl 12719
law 12747
subst 12746 3118 3021 3149 12748
subst 12720 12721 12716 12744 12749
spec 12144 3021 12145
subst 12715 12719 12716 12750 12751
subst 12715 12716 12709 12717 12752
* 3023 747
= 12754 12142
refl 12754
law 12756
subst 12755 747 3021 3102 12757
= 12701 3176
refl 12701
law 12760
subst 12759 1789 3023 3112 12761
subst 12713 12754 12714 12758 12762
subst 12713 12714 12709 12753 12763
refl 12702
law 12765
subst 12712 12701 12709 12764 12766
subst 12711 12702 12710 12767 12766
+ 12710 0
add0 12710
law 12770
+ 12710 11917
+ 12710 1
= 12772 12773
refl 12772
law 12775
subst 12774 11917 0 12380 12776
+ 1 11917
= 12695 12778
= 12663 1
* 3022 3022
= 12781 1
+ 3022 12707
= 12783 1
+ 51 12716
= 12785 246
refl 12785
law 12787
subst 12786 12716 12709 12717 12788
spec 3047 12707 3048
subst 12784 12785 12710 12789 12790
* 51 3022
* 3021 3022
+ 12792 12793
= 12794 1
+ 3022 12793
= 12796 3045
= 12793 1
+ 3022 3022
= 12799 1
+ 3021 3022
+ 51 12801
= 12802 246
spec 3033 3022 3040
refl 12802
law 12805
subst 12803 12801 12706 12804 12806
spec 3047 3022 3048
subst 12800 12802 12707 12807 12808
+ 12792 12792
= 12810 1
+ 3022 12792
= 12812 3045
= 12792 1
+ 3124 3118
= 12815 1
+ 51 3118
= 12817 246
refl 12817
law 12819
subst 12818 3118 3021 3149 12820
= 12815 3153
refl 12815
law 12823
subst 12822 3124 51 3129 12824
subst 12816 12817 3022 12821 12825
spec 3141 3021 3147
subst 12814 12815 3022 12826 12827
refl 12812
law 12829
subst 12813 12792 3022 12828 12830
+ 1 12792
= 12810 12832
refl 12810
law 12834
subst 12833 12792 3022 12828 12835
subst 12811 12812 12799 12831 12836
spec 3161 3022 3167
subst 12798 12810 12799 12837 12838
subst 12798 12799 12707 12809 12839
refl 12796
law 12841
subst 12797 12793 12707 12840 12842
+ 1 12793
= 12794 12844
refl 12794
law 12846
subst 12845 12792 3022 12828 12847
subst 12795 12796 12783 12843 12848
spec 12128 3022 12129
subst 12782 12794 12783 12849 12850
subst 12782 12783 12710 12791 12851
* 3022 1127
= 12853 12126
refl 12853
law 12855
subst 12854 1127 3022 3107 12856
* 1 1127
= 12663 12858
refl 12663
law 12860
subst 12859 1127 3022 3107 12861
subst 12780 12853 12781 12857 12862
subst 12780 12781 12710 12852 12863
refl 12695
law 12865
subst 12779 12663 12710 12864 12866
subst 12705 12772 12769 12777 12867
subst 12705 12769 12710 12771 12868
subst 12705 12710 12702 12768 12869
mp 12703 12704 12870
intro 12871
mp 12699 12700 12872
intro 12873
mp 12671 12694 12874
mp 12655 12662 12875
mp 12628 12652 12876
spec 1115 1127 2833
subst 12621 51 1 2833 12878
mp 12621 12877 12879
mp 12545 12578 12880
+ 1789 0
= 12882 1789
spec 12535 0 2833
= 12882 1
+ 3023 0
add0 3023
law 12887
= 12882 5092
refl 12882
law 12890
subst 12889 1789 3023 3112 12891
subst 12885 12886 3023 12888 12892
subst 12885 3023 1789 3113 12893
mp 12883 12884 12894
intro 12895
mp 12537 12881 12896
+ 747 747
= 12898 1789
spec 12530 747 2833
= 12898 1
+ 3021 747
= 12902 3031
refl 12902
law 12904
subst 12903 747 3021 3102 12905
+ 1 747
= 12898 12907
refl 12898
law 12909
subst 12908 747 3021 3102 12910
subst 12901 12902 3116 12906 12911
subst 12901 3116 3023 3117 12912
subst 12901 3023 1789 3113 12913
mp 12899 12900 12914
intro 12915
mp 12532 12897 12916
subst 12518 1127 51 12917 3104
mp 12508 12528 12918
intro 12919
mp 3599 12507 12920
mp 3597 12493 12921
intro 12922
gen 12923
mp 1845 11830 12924
intro 12925
+ 51 69
= 12927 8677
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
spec 1321 51 8685
+ 7762 69
= 12936 8677
imp 12937 89
all 12938
imp 12939 89
imp 12940 89
all 12941
imp 12942 89
+ 7762 70
= 12927 12944
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
all 12949
imp 12950 89
+ 51 163
+ 7831 268
= 12952 12953
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
all 12958
imp 12959 89
+ 7831 163
= 12961 1509
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
all 12966
imp 12967 89
= 12952 1509
imp 12969 89
all 12970
imp 12971 89
imp 12972 89
all 12973
imp 12974 89
imp 12968 12975
imp 12960 12976
+ 51 1324
= 12978 1336
imp 12979 89
all 12980
imp 12981 89
imp 12982 89
all 12983
imp 12984 89
= 12978 1327
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
imp 1334 12992
imp 12985 12993
all 12994
spec 1506 51 8746
spec 12995 2308 12996
spec 12977 0 12997
= 12936 1777
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
all 13003
imp 13004 89
= 1308 12953
imp 13006 89
all 13007
imp 13008 89
imp 13009 89
all 13010
imp 13011 89
imp 12968 13012
spec 1345 2308 8758
spec 13013 51 13014
+ 7762 163
+ 51 268
= 13016 13017
imp 13018 89
all 13019
imp 13020 89
imp 13021 89
all 13022
imp 13023 89
+ 7831 1324
= 13025 1327
imp 13026 89
all 13027
imp 13028 89
imp 13029 89
all 13030
imp 13031 89
imp 13032 12968
imp 1627 13033
imp 1495 1334
imp 2288 13035
all 13036
spec 1772 5 8791
spec 13037 2308 13038
spec 13034 51 13039
mp 298 13040 2833
mp 13024 13041 2833
mp 13005 13015 13042
mp 12951 12998 13043
spec 1441 2308 8811
spec 7634 127 7635
mp 446 13046 2833
mp 7485 13045 13047
mp 12943 13044 13048
mp 12934 12935 13049
mp 1729 4413 13050
intro 13051
intro 13052
gen 13053
intro 13054
gen 13055
gen 13056
gen 13057
mp 1788 12926 13058
intro 13059
+ 127 1570
= 8560 13061
imp 13062 89
all 13063
imp 13064 89
imp 13065 89
all 13066
imp 13067 89
+ 142 2801
= 8571 13069
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
all 13074
imp 13075 89
+ 542 8591
+ 394 8593
= 13077 13078
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
all 13083
imp 13084 89
* 549 378
+ 394 13086
= 13087 13069
imp 13088 89
all 13089
imp 13090 89
spec 13083 69 2833
* 542 69
+ 142 13093
* 542 70
+ 127 13095
= 13094 13096
spec 13089 70 2833
= 13087 1
* 7411 5
+ 142 13100
* 549 127
* 13102 17
+ 394 13103
= 13104 1
+ 394 7411
= 13106 1
= 8560 1
+ 127 7842
* 13102 5
+ 142 13110
= 13111 1
* 17 542
* 1 13113
+ 13114 127
* 549 163
+ 142 13116
= 1 13117
= 13117 1
+ 127 13114
spec 6413 13114 6414
= 13117 143
= 13116 1
* 542 5058
* 549 5061
= 13125 1
* 1 7411
* 5 13102
= 13128 59
* 1 549
= 2801 13130
spec 66 542 2833
spec 13131 17 13132
refl 13127
law 13134
subst 13129 7411 13113 13133 13135
* 1 542
* 13137 17
* 824 1
* 5 2801
= 13139 13140
spec 85 542 8117
spec 13141 17 13142
* 1570 17
* 2799 127
= 13145 921
spec 13131 1 13132
refl 13144
law 13148
subst 13146 1570 13137 13147 13149
= 1 13145
* 2799 1
* 549 59
= 13152 13153
* 8591 1
* 720 59
= 13155 13156
all 13157
spec 86 542 2833
spec 13158 1 13159
spec 13154 17 13160
subst 13151 13144 13124 13161 13149
subst 13126 13144 13138 13150 13162
subst 13126 13138 13127 13143 13163
subst 13126 13127 13114 13136 13164
= 13116 2801
refl 13095
law 13167
subst 13166 70 5058 7619 13168
subst 13123 13124 13114 13165 13169
refl 13096
law 13171
subst 13122 13095 13114 13170 13172
subst 13119 13120 13115 13121 13173
subst 13118 13096 13115 13174 13172
= 13111 143
= 13110 1
* 13113 1
* 127 549
* 13179 5
= 13180 1
* 17 13137
* 127 824
= 13183 1
* 5058 542
spec 8146 542 8147
* 70 542
* 163 549
= 13188 13130
refl 13187
law 13190
subst 13189 70 5058 7619 13191
= 1 13188
spec 8014 542 8157
subst 13193 13187 13182 13194 13191
subst 13184 13187 13185 13192 13195
subst 13184 13185 13114 13186 13196
* 17 1570
* 127 2799
= 13199 268
refl 13198
law 13201
subst 13200 1570 13137 13147 13202
* 13179 1
* 127 2801
= 13204 13205
spec 8155 542 8156
spec 13206 1 13207
subst 13181 13198 13182 13203 13208
subst 13181 13182 13114 13197 13209
= 13110 64
refl 7842
law 13212
subst 13211 7411 13113 13133 13213
subst 13177 13178 13114 13210 13214
refl 13109
law 13216
subst 13176 7842 13114 13215 13217
subst 13112 13120 13115 13121 13218
subst 13112 13115 13096 13175 13219
+ 142 64
= 8560 13221
= 1 13102
refl 7411
law 13224
subst 13223 7411 394 2833 13225
refl 1423
law 13227
subst 13222 394 7411 13226 13228
subst 13108 13109 13096 13220 13229
subst 13107 1423 13096 13230 2833
+ 394 5058
= 13104 13232
refl 13101
law 13234
subst 13233 7411 394 2833 13235
subst 13105 1422 13096 13231 13236
* 5 13113
+ 13238 142
= 1 13104
+ 142 13238
spec 6097 13238 6098
= 13104 3913
= 13103 1
* 13113 5
* 13179 17
= 13246 1
* 17 768
* 17 549
* 127 13249
= 13250 1
* 5155 542
= 8139 8162
spec 8015 17 8016
spec 13253 542 13254
* 69 542
* 378 549
= 13257 13130
refl 13256
law 13259
subst 13258 69 5155 7384 13260
= 1 13257
= 2266 8094
spec 8155 5 8156
spec 13263 542 13264
subst 13262 13256 13248 13265 13260
subst 13251 13256 13252 13261 13266
subst 13251 13252 13238 13255 13267
* 17 1568
* 549 17
* 127 13270
= 13271 268
spec 13131 5 13132
refl 13269
law 13274
subst 13272 1568 768 13273 13275
spec 13206 5 13207
subst 13247 13269 13248 13276 13277
subst 13247 13248 13238 13268 13278
= 13103 5058
refl 13100
law 13281
subst 13280 7411 13113 13133 13282
subst 13244 13245 13238 13279 13283
subst 13243 13100 13238 13284 13235
subst 13105 13241 13239 13242 13285
subst 13240 13101 13239 13286 13235
= 13087 3913
= 13086 1
* 542 5155
* 549 2308
= 13291 1
* 5 7411
* 17 13102
= 13294 70
refl 13293
law 13296
subst 13295 7411 13113 13133 13297
* 768 17
* 13249 1
* 17 2801
= 13300 13301
spec 8015 542 8016
spec 13302 17 13303
* 1568 17
* 13270 127
= 13306 921
refl 13305
law 13308
subst 13307 1568 768 13273 13309
= 1 13306
* 13270 1
* 549 70
= 13312 13313
spec 13158 5 13159
spec 13314 17 13315
subst 13311 13305 13290 13316 13309
subst 13292 13305 13299 13310 13317
subst 13292 13299 13293 13304 13318
subst 13292 13293 13238 13298 13319
= 13086 2801
refl 13093
law 13322
subst 13321 69 5155 7384 13323
subst 13289 13290 13238 13320 13324
refl 13094
law 13326
subst 13288 13093 13238 13325 13327
subst 13099 13241 13239 13242 13328
subst 13099 13239 13101 13287 13329
subst 13099 13101 13096 13237 13330
mp 13097 13098 13331
intro 13332
mp 13091 13092 13333
intro 13334
mp 13085 2833 13335
intro 13336
gen 13337
mp 1426 2833 13338
intro 13339
dne 13340
mp 13076 2833 13341
intro 13342
gen 13343
mp 1429 2833 13344
intro 13345
dne 13346
mp 13068 2833 13347
intro 13348
gen 13349
mp 1767 2833 13350
intro 13351
dne 13352
intro 13353
intro 13354
gen 13355
gen 13356
gen 13357
gen 13358
mp 1774 13060 13359
intro 13360
imp 7780 1320
imp 8764 13362
spec 1756 1 2833
spec 1755 127 13364
spec 13363 17 13365
mp 527 13366 2833
mp 1768 13367 2833
mp 446 6625 13368
mp 298 13369 2833
intro 13370
intro 13371
gen 13372
intro 13373
intro 13374
gen 13375
gen 13376
gen 13377
mp 1764 13361 13378
intro 13379
= 1413 127
imp 13381 89
all 13382
imp 13383 89
= 8128 17
spec 13382 59 2833
* 394 69
= 13387 1
* 6662 5
= 13389 1
= 13389 64
refl 7881
law 13392
subst 13391 1324 127 2833 13393
subst 13390 268 17 2833 13394
= 1 13389
* 394 70
= 7836 13397
* 1568 1
* 542 59
= 13399 13400
all 13401
spec 86 142 2833
spec 13402 5 13403
spec 13398 1 13404
subst 13396 7881 8128 13405 13393
subst 13388 7881 17 13395 13406
mp 13385 13386 13407
intro 13408
mp 13384 2833 13409
intro 13410
gen 13411
mp 271 2833 13412
intro 13413
dne 13414
mp 7372 2833 13415
intro 13416
gen 13417
mp 271 2833 13418
intro 13419
dne 13420
intro 13421
intro 13422
gen 13423
gen 13424
gen 13425
mp 1757 13380 13426
intro 13427
spec 1705 1 2833
mp 1701 2833 2833
intro 13430
intro 13431
mp 1704 13429 13432
intro 13433
dne 13434
+ 747 0
= 13436 747
spec 3591 0 2833
= 13436 1
= 13436 5092
refl 13436
law 13441
subst 13440 747 3021 3102 13442
subst 13439 3072 3021 3076 13443
subst 13439 3021 747 3236 13444
mp 13437 13438 13445
intro 13446
mp 3593 3602 13447
spec 1745 747 2833
mp 3321 13449 3356
spec 1283 1 2833
mp 1279 2833 2833
intro 13452
intro 13453
mp 1282 13451 13454
intro 13455
dne 13456
mp 1274 13457 2833
mp 1278 13450 13458
subst 1843 747 51 13459 3235
mp 3589 13448 13460
intro 13461
mp 1673 13435 13462
intro 13463
mp 1747 2833 13464
+ 3176 51
+ 2709 51
= 13467 1
subst 1223 5 1696 2833 6051
= 1 1682
subst 13470 1696 4648 4711 4709
= 13467 4689
= 2709 1
* 1 3021
* 5 3021
= 13475 1
+ 52 52
+ 12157 12157
= 13478 1
+ 1 52
+ 5 12157
= 13481 8
refl 13480
law 13483
subst 13482 52 1 12161 13484
+ 1 12157
= 13478 13486
refl 13477
law 13488
subst 13487 52 1 12161 13489
subst 13479 13480 1270 13485 13490
spec 12167 51 12169
subst 13476 13477 1270 13491 13492
= 2709 59
refl 3176
law 13495
subst 13494 747 3021 3102 13496
subst 13473 13474 1270 13493 13497
refl 13466
law 13499
subst 13472 3176 1270 13498 13500
subst 13468 4679 4648 4706 13501
subst 13468 4648 1696 13471 13502
subst 13468 1696 5 13469 13503
* 17 747
+ 13505 51
= 59 13506
imp 13507 89
all 13508
imp 13509 89
imp 1744 815
imp 13510 13511
all 13512
+ 3371 51
= 59 13514
imp 13515 89
all 13516
imp 13517 89
imp 13518 1707
all 13519
imp 13518 815
imp 298 13521
all 13522
imp 13520 13523
spec 1714 13466 2833
spec 13524 747 13525
spec 1739 1 2833
spec 1738 747 13527
mp 13513 13526 13528
subst 1746 13466 5 13504 13529
mp 2560 2833 13530
intro 13531
gen 13532
mp 1699 2833 13533
intro 13534
dne 13535
intro 13536
mp 1748 13465 13537
intro 13538
gen 13539
mp 1752 13428 13540
intro 13541
= 70 1352
imp 13543 89
all 13544
imp 13545 89
+ 1352 5
= 70 13547
imp 13548 89
all 13549
imp 13550 89
imp 13551 1320
imp 13546 13552
spec 1300 69 6629
spec 13553 51 13554
mp 2343 13555 7526
mp 1736 13556 2833
mp 1729 4413 13557
intro 13558
intro 13559
gen 13560
gen 13561
gen 13562
mp 1740 13542 13563
intro 13564
spec 1724 1 2833
spec 1723 51 13566
mp 1729 13567 2833
mp 97 13568 7649
intro 13569
gen 13570
mp 1731 13565 13571
intro 13572
imp 294 1368
imp 136 13574
spec 229 5 2833
spec 13575 1 13576
imp 207 136
imp 1297 13578
spec 1407 5 2833
spec 13579 1 13580
mp 1320 13581 2833
mp 207 13582 2833
mp 123 13577 13583
spec 1407 1 2833
spec 1406 5 13585
mp 298 13586 2833
mp 7674 13587 2833
mp 219 13584 13588
mp 119 2833 13589
intro 13590
subst 119 0 5 7945 2833
intro 13592
= 48 17
imp 13594 89
all 13595
imp 13596 89
spec 1720 5 2833
subst 446 1 0 2833 2833
mp 13597 13598 13599
mp 1171 13593 13600
subst 1243 1 5 13601 3642
mp 119 2833 13602
intro 13603
mp 207 13591 13604
intro 13605
dne 13606
mp 119 2833 13607
intro 13608
subst 1243 1 0 2833 3642
subst 1368 0 1 13610 2833
intro 13611
spec 1720 1 2833
subst 298 5 0 2833 2833
mp 1719 13613 13614
mp 206 13612 13615
mp 119 2833 13616
intro 13617
mp 7674 13609 13618
intro 13619
dne 13620
intro 13621
intro 13622
gen 13623
gen 13624
mp 1725 13573 13625
intro 13626
subst 5019 48 5 2833 5022
subst 1368 48 0 5020 13628
mp 1171 2833 13629
intro 13630
gen 13631
mp 1718 2833 13632
intro 13633
dne 13634
intro 13635
gen 13636
mp 1721 13627 13637
intro 13638
intro 7653
intro 13640
gen 13641
intro 13642
gen 13643
gen 13644
mp 1715 13639 13645
intro 13646
+ 1089 1
= 13648 17
imp 13649 89
imp 1252 13650
imp 13651 89
imp 13652 89
all 13653
imp 13654 89
imp 1248 13655
imp 13656 89
imp 2558 13657
imp 13658 89
imp 13659 89
all 13660
spec 1202 1 2833
spec 1201 747 13662
imp 1242 1223
= 1254 127
imp 13665 89
all 13666
imp 13667 89
imp 13668 89
imp 1252 13669
imp 13670 89
imp 1248 13671
imp 13672 89
imp 13664 13673
imp 13674 89
imp 13675 89
all 13676
imp 1657 89
all 13678
imp 13679 89
spec 1240 5 2833
spec 13680 747 13681
= 127 1696
imp 13683 89
all 13684
imp 13685 89
= 17 1682
spec 13684 5 2833
* 747 17
+ 13689 51
= 1 13690
= 13690 1
+ 13689 1
= 13693 127
imp 13694 89
imp 1252 13695
imp 13696 89
imp 13697 89
all 13698
imp 13699 89
imp 1248 13700
imp 13701 89
imp 3968 13702
imp 13703 89
imp 1242 1170
* 747 127
+ 13706 1
= 13707 142
imp 13708 89
imp 1252 13709
imp 13710 89
imp 13711 89
all 13712
imp 13713 89
imp 1248 13714
imp 13715 89
imp 13705 13716
imp 13717 89
imp 1242 1204
= 1254 142
imp 13720 89
all 13721
imp 13722 89
imp 13723 89
imp 1252 13724
imp 13725 89
imp 1248 13726
imp 13727 89
imp 13719 13728
imp 13729 89
imp 13730 13694
imp 13718 13731
= 13693 394
imp 13733 89
imp 1252 13734
imp 13735 89
imp 13736 89
all 13737
imp 13738 89
imp 1248 13739
imp 13740 89
imp 3968 13741
imp 13742 89
imp 1242 8638
= 1254 394
imp 13745 89
all 13746
imp 13747 89
imp 13748 89
imp 1252 13749
imp 13750 89
imp 1248 13751
imp 13752 89
imp 13744 13753
imp 13754 89
= 13648 142
imp 13755 13756
imp 13743 13757
all 13758
= 1177 542
imp 13760 89
imp 1176 13761
imp 13762 89
imp 13763 89
all 13764
imp 13765 89
imp 523 13766
imp 13767 89
imp 1172 13768
imp 13769 89
= 1 394
imp 1170 13771
= 1206 542
imp 13773 89
all 13774
imp 13775 89
imp 13776 89
imp 453 13777
imp 13778 89
imp 523 13779
imp 13780 89
imp 13772 13781
imp 13782 89
= 1156 394
imp 13783 13784
imp 13770 13785
all 13786
all 13787
spec 1391 17 2833
spec 13788 747 13789
spec 13759 5 13790
spec 13732 1 13791
mp 13704 13792 2833
mp 13675 13793 2833
= 13690 13693
imp 13730 815
= 127 1270
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
all 13796
imp 13801 13802
imp 13802 13801
imp 13804 89
imp 13803 13805
spec 1680 17 2833
mp 13803 2833 2833
intro 13808
intro 13809
mp 13806 13807 13810
intro 13811
dne 13812
mp 13801 13813 2833
spec 13796 1 13814
mp 13675 13815 2833
subst 1243 1 51 13816 3642
refl 1682
law 13818
subst 13795 51 1 13817 13819
subst 13692 13648 17 13794 13820
subst 13691 1682 17 13821 13819
mp 13687 13688 13822
intro 13823
mp 13686 2833 13824
intro 13825
gen 13826
mp 13677 13682 13827
intro 13828
dne 13829
mp 4615 2833 13830
intro 13831
gen 13832
mp 13661 13663 13833
intro 13834
dne 13835
intro 13836
mp 1701 2833 13837
= 17 1270
imp 13839 89
all 13840
imp 13841 89
imp 13842 89
spec 1694 1 2833
subst 1673 1696 5 13469 13844
mp 13843 2833 13845
intro 13846
gen 13847
mp 1699 2833 13848
intro 13849
dne 13850
intro 13851
mp 1702 13838 13852
intro 13853
gen 13854
mp 1706 13647 13855
intro 13856
spec 1688 1 2833
imp 1693 1687
imp 1687 1693
imp 13860 89
imp 13859 13861
spec 1283 1696 2833
mp 13859 2833 2833
intro 13864
intro 13865
mp 13862 13863 13866
intro 13867
dne 13868
mp 1693 13869 2833
mp 1687 13858 13870
intro 13871
gen 13872
mp 1695 13857 13873
intro 13874
= 1253 13690
imp 13876 89
spec 1685 5 2833
spec 13877 1 13878
mp 1683 13879 2833
mp 89 2833 13880
intro 13881
gen 13882
mp 1685 2833 13883
intro 13884
dne 13885
intro 13886
gen 13887
mp 1689 13875 13888
intro 13889
imp 219 89
s 13690
+ 13892 1
= 13893 13690
imp 13894 89
all 13895
imp 13896 89
spec 196 1682 2833
+ 13690 1
= 13899 13690
imp 13900 89
all 13901
imp 13902 89
+ 13706 51
s 13904
+ 13905 1
= 13906 13904
imp 13907 89
all 13908
imp 13909 89
+ 13904 1
= 13911 5
imp 13912 89
all 13913
imp 13914 89
= 13906 5
imp 13916 89
all 13917
imp 13918 89
imp 13915 13919
imp 13910 13920
* 747 142
+ 13922 51
s 13923
+ 13924 1
= 13925 17
imp 13926 89
all 13927
imp 13928 89
= 13925 5
imp 13930 89
all 13931
imp 13932 89
imp 123 13933
imp 13929 13934
all 13935
s 1682
spec 140 13937 2833
spec 13936 1682 13938
spec 13921 1682 13939
* 747 183
+ 13941 1
= 13942 13690
imp 13943 89
all 13944
imp 13945 89
= 13893 13941
imp 13947 89
all 13948
imp 13949 89
* 747 313
= 13906 13951
imp 13952 89
all 13953
imp 13954 89
+ 13951 1
= 13956 5
imp 13957 89
all 13958
imp 13959 89
imp 13960 13919
imp 13955 13961
* 747 6
spec 13936 13963 13938
spec 13962 1682 13964
= 13937 13963
= 13892 1
imp 13967 13919
spec 125 13937 2833
spec 13968 13963 13969
+ 51 12192
= 1 13941
= 13941 1
* 3021 3034
* 3021 6088
= 13975 1
+ 3034 3034
+ 6088 6088
= 13978 1
+ 5 3034
+ 51 13980
+ 17 6088
+ 51 13982
= 13983 246
+ 17 246
+ 51 25
= 13985 13986
+ 127 8
+ 5 128
= 13988 13989
all 13990
spec 34 5 2833
spec 13991 51 13992
spec 13987 5 13993
refl 13981
law 13995
subst 13984 13980 12192 13994 13996
+ 6088 1
= 13998 13986
spec 3038 5 3039
spec 13999 3034 14000
subst 13979 13981 13971 13997 14001
* 51 3034
+ 14003 14003
* 51 6088
+ 14005 14005
= 14006 1
+ 3034 14003
+ 6088 14005
= 14009 13998
= 14005 1
+ 3124 749
+ 3124 4507
= 14013 1
+ 51 749
+ 51 4507
= 14016 246
refl 14015
law 14018
subst 14017 749 5 4511 14019
+ 1 4507
= 14013 14021
refl 14012
law 14023
subst 14022 3124 51 3129 14024
subst 14014 14015 3034 14020 14025
spec 3141 5 3147
subst 14011 14012 3034 14026 14027
refl 14008
law 14029
subst 14010 14003 3034 14028 14030
+ 1 14005
= 14006 14032
refl 14004
law 14034
subst 14033 14003 3034 14028 14035
subst 14007 14008 13977 14031 14036
spec 3161 3034 3167
subst 13976 14004 13977 14037 14038
subst 13976 13977 13971 14002 14039
* 3021 6
* 3021 183
= 14042 3159
spec 4516 51 4517
= 1 6117
= 6117 1
= 6122 208
refl 5094
law 14048
subst 14047 4715 5 4717 14049
addS 5 0
law 14051
subst 14046 5094 6 14050 14052
refl 4691
law 14054
subst 14045 4691 6 14053 14055
subst 11066 4691 3034 14044 14056
refl 14041
law 14058
subst 14043 6 3034 14057 14059
* 1 183
= 13941 14061
refl 13963
law 14063
subst 14062 747 3021 3102 14064
subst 13973 14041 13974 14060 14065
subst 13973 13974 13971 14040 14066
subst 13972 13963 13971 14067 14064
+ 12192 51
+ 17 17
+ 51 14070
+ 14071 51
= 14072 1
+ 51 4681
+ 14070 51
+ 51 14075
= 14076 246
= 14075 1
+ 17 6117
= 14079 25
refl 4692
law 14081
subst 14080 4691 3034 14044 14082
+ 14070 1
+ 17 25
= 14084 14085
= 174 13988
all 14087
spec 23 5 2833
spec 14088 5 14089
spec 14086 51 14090
subst 14078 4692 13980 14083 14091
subst 14078 13980 12192 13994 14092
refl 14074
law 14094
subst 14077 4681 12192 14093 14095
+ 14071 1
+ 51 14084
= 14097 14098
spec 3038 4680 3039
spec 14099 51 14100
subst 14073 14074 13971 14096 14101
s 12192
= 1 14072
+ 12192 0
s 14105
+ 14071 0
s 14107
= 14108 208
add0 12192
law 14110
refl 14106
law 14112
subst 14109 14105 12192 14111 14113
addS 12192 0
law 14115
subst 14073 14106 14103 14114 14116
refl 14069
law 14118
subst 14104 14069 14103 14117 14119
= 13892 208
= 13690 4689
= 13689 1
* 3021 17
= 14124 1
+ 4507 4507
= 14126 1
+ 17 4507
= 14128 25
refl 4658
law 14130
subst 14129 749 5 4511 14131
= 14126 14021
refl 4655
law 14134
subst 14133 749 5 4511 14135
subst 14127 4658 4680 14132 14136
spec 3161 5 3167
subst 14125 4655 4680 14137 14138
= 13689 5058
refl 1089
law 14141
subst 14140 747 3021 3102 14142
subst 14123 4653 4680 14139 14143
subst 14122 1089 4680 14144 13819
subst 13692 4681 12192 14093 14145
refl 13937
law 14147
subst 14121 1682 12192 14146 14148
subst 13967 14103 14069 14120 14149
subst 13967 14069 13971 14102 14150
subst 13967 13971 13963 14068 14151
mp 13966 13970 14152
mp 13950 13965 14153
= 13648 13690
imp 14155 89
all 14156
imp 14157 89
= 13942 1089
imp 14159 89
all 14160
imp 14161 89
= 13956 13689
imp 14163 89
all 14164
imp 14165 89
= 13693 5
imp 14167 89
all 14168
imp 14169 89
imp 14170 13960
imp 14166 14171
* 747 591
+ 14173 1
= 14174 17
imp 14175 89
all 14176
imp 14177 89
= 14174 5
imp 14179 89
all 14180
imp 14181 89
imp 123 14182
imp 14178 14183
all 14184
spec 140 13963 2833
spec 14185 1253 14186
spec 14172 1682 14187
= 13956 1089
imp 14189 89
all 14190
imp 14191 89
imp 8333 14192
imp 3593 14193
= 13693 1089
imp 14195 89
all 14196
imp 14197 89
imp 123 14198
imp 3593 14199
all 14200
= 748 127
imp 14202 89
all 14203
imp 14204 89
= 13693 163
imp 14206 89
all 14207
imp 14208 89
imp 123 14209
imp 14205 14210
all 14211
all 14212
spec 172 747 2833
spec 14213 747 14214
spec 14201 6 14215
spec 14194 1 14216
mp 3593 14217 3603
spec 589 1 2833
spec 588 5 14219
mp 13891 14220 2833
mp 201 14218 14221
mp 14162 14188 14222
imp 4652 14170
spec 125 1253 2833
spec 14224 1682 14225
mp 1683 14226 2833
mp 14158 14223 14227
mp 13946 14154 14228
mp 13897 13940 14229
spec 107 1682 2833
mp 13903 14230 14231
mp 13897 13898 14232
mp 89 2833 14233
intro 14234
s 13689
+ 14236 1
= 14237 13689
imp 14238 89
all 14239
imp 14240 89
spec 196 1089 2833
= 13693 13689
imp 14243 89
all 14244
imp 14245 89
s 13706
+ 14247 1
= 14248 13706
imp 14249 89
all 14250
imp 14251 89
= 13707 5
imp 14253 89
all 14254
imp 14255 89
= 14248 5
imp 14257 89
all 14258
imp 14259 89
imp 14256 14260
imp 14252 14261
s 13922
+ 14263 1
= 14264 17
imp 14265 89
all 14266
imp 14267 89
= 14264 5
imp 14269 89
all 14270
imp 14271 89
imp 123 14272
imp 14268 14273
all 14274
spec 140 1090 2833
spec 14275 1089 14276
spec 14262 1089 14277
= 13648 13689
imp 14279 89
all 14280
imp 14281 89
= 14237 1089
imp 14283 89
all 14284
imp 14285 89
= 14248 13689
imp 14287 89
all 14288
imp 14289 89
imp 14170 14260
imp 14290 14291
spec 14275 1253 14276
spec 14292 1089 14293
= 1090 1253
= 14236 1
imp 14296 14260
spec 125 1090 2833
spec 14297 1253 14298
= 1 1089
subst 14300 1253 1682 2833 4672
subst 13691 1682 12192 14146 13819
s 4680
= 1 14075
+ 4680 0
s 14305
+ 14070 0
s 14307
= 14308 208
add0 4680
law 14310
refl 14306
law 14312
subst 14309 14305 4680 14311 14313
addS 4680 0
law 14315
subst 14078 14306 14303 14314 14316
refl 4681
law 14318
subst 14304 4681 14303 14317 14319
= 14236 208
refl 1090
law 14322
subst 14321 1089 4680 14144 14323
subst 14296 14303 4681 14320 14324
subst 14296 4681 12192 14093 14325
subst 14296 12192 1682 14302 14326
subst 14296 1682 1253 14301 14327
mp 14295 14299 14328
mp 14286 14294 14329
spec 14201 1 14215
spec 14200 5 14331
mp 3593 14332 3603
mp 219 14333 2833
mp 14282 14330 14334
mp 14241 14278 14335
spec 107 1089 2833
mp 14246 14336 14337
mp 14241 14242 14338
mp 89 2833 14339
intro 14340
mp 13891 14235 14341
intro 14342
dne 14343
intro 14344
gen 14345
gen 14346
mp 1686 13890 14347
intro 14348
imp 13675 1266
spec 1268 5 2833
spec 14350 1 14351
mp 1265 14352 2833
imp 13842 11895
imp 11895 13842
imp 14355 89
imp 14354 14356
spec 1283 5 2833
mp 14355 2833 2833
intro 14359
intro 14360
mp 14357 14358 14361
intro 14362
dne 14363
imp 206 11895
imp 11895 206
imp 14366 89
imp 14365 14367
= 1253 127
imp 14369 89
all 14370
imp 14371 89
imp 206 14372
imp 14372 206
imp 14374 89
imp 14373 14375
imp 14376 89
imp 13675 14377
imp 206 6607
imp 6607 206
imp 14380 89
imp 14379 14381
imp 14382 89
imp 1657 14383
all 14384
spec 1635 5 2833
spec 14385 747 14386
spec 14378 1 14387
mp 1265 14388 2833
mp 14365 2833 2833
intro 14390
intro 14391
mp 14368 14389 14392
intro 14393
dne 14394
mp 206 14395 2833
mp 11895 14364 14396
mp 13842 2833 14397
intro 14398
mp 207 14353 14399
intro 14400
gen 14401
intro 14402
mp 1676 2833 14403
imp 1265 89
all 14405
spec 1239 747 8294
= 0 51
imp 259 4123
spec 204 0 2833
spec 14409 51 14410
spec 250 0 2833
mp 2640 14411 14412
imp 13675 815
spec 14414 1 2833
mp 1265 14415 2833
imp 13675 206
all 14417
imp 13842 14418
imp 14418 13842
imp 14420 89
imp 14419 14421
spec 1671 5 2833
mp 14419 2833 2833
intro 14424
intro 14425
mp 14422 14423 14426
intro 14427
dne 14428
mp 13842 14429 2833
spec 14417 1 14430
mp 1265 14431 2833
subst 1243 1 0 14432 3642
subst 4122 1 51 14416 14433
mp 14408 14413 14434
mp 89 2833 14435
intro 14436
gen 14437
mp 14406 14407 14438
intro 14439
dne 14440
intro 14441
intro 14442
mp 1677 14404 14443
intro 14444
gen 14445
mp 1681 14349 14446
intro 14447
+ 0 1253
= 2561 14449
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
all 14454
imp 14455 89
imp 1236 206
all 14457
imp 259 14458
imp 8684 14459
spec 1663 1 2833
spec 1662 0 14461
spec 14460 747 14462
imp 1278 14456
spec 1442 747 2833
spec 14464 1 14465
mp 1278 14466 13458
mp 14456 14463 14467
mp 1248 14468 4603
intro 14469
mp 1667 2833 14470
mp 1280 2833 2833
intro 14472
intro 14473
mp 1282 13451 14474
intro 14475
dne 14476
imp 14456 1278
spec 1322 747 2833
spec 14478 1 14479
= 4628 14449
imp 14481 89
all 14482
imp 14483 89
imp 14484 89
all 14485
imp 14486 89
+ 142 1089
+ 17 1253
= 14488 14489
imp 14490 89
all 14491
imp 14492 89
imp 14493 89
all 14494
imp 14495 89
spec 14417 1 2833
mp 1265 14497 2833
+ 127 1253
= 2561 14499
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
all 14504
imp 14505 89
= 4628 14489
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
imp 14513 14506
all 14514
spec 1346 747 2833
spec 14515 1 14516
spec 14514 5 14517
+ 142 1253
= 2561 14519
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
all 14524
imp 14525 89
imp 13675 14526
imp 1657 8756
all 14528
spec 1403 5 2833
spec 14529 747 14530
spec 14527 1 14531
mp 1265 14532 2833
mp 14506 14518 14533
subst 14496 1 0 14498 14534
mp 14487 2833 14535
intro 14536
gen 14537
mp 14406 14407 14538
intro 14539
dne 14540
mp 14456 14480 14541
mp 1278 14477 14542
intro 14543
mp 1668 14471 14544
intro 14545
gen 14546
mp 1672 14448 14547
intro 14548
imp 1176 119
imp 2230 14550
imp 1495 14551
all 14552
spec 1485 5 2833
spec 14553 1 14554
spec 1483 17 14555
= 8711 1393
imp 14557 89
all 14558
imp 14559 89
imp 14560 89
all 14561
imp 14562 89
+ 542 1326
= 1325 14564
imp 14565 89
all 14566
imp 14567 89
imp 14568 89
all 14569
imp 14570 89
+ 542 1324
= 14572 1327
imp 14573 89
all 14574
imp 14575 89
imp 14576 89
all 14577
imp 14578 89
imp 14579 1334
imp 14571 14580
+ 127 1568
= 14582 8765
imp 14583 89
all 14584
imp 14585 89
imp 14586 89
all 14587
imp 14588 89
= 8560 8765
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
all 14594
imp 14595 89
imp 14589 14596
imp 13068 14597
all 14598
all 14599
spec 1507 5 2833
spec 14600 1 14601
spec 1505 127 14602
spec 14581 17 14603
imp 1170 8638
= 1206 394
imp 14606 89
all 14607
imp 14608 89
imp 14609 89
imp 453 14610
imp 14611 89
imp 523 14612
imp 14613 89
imp 14605 14614
imp 14615 89
= 1335 14564
imp 14617 89
all 14618
imp 14619 89
imp 14620 89
all 14621
imp 14622 89
imp 14616 14623
imp 1171 13771
= 1225 542
imp 14626 89
all 14627
imp 14628 89
imp 14629 89
imp 409 14630
imp 14631 89
imp 255 14632
imp 14633 89
imp 14625 14634
imp 14635 89
+ 549 268
= 1308 14637
imp 14638 89
all 14639
imp 14640 89
imp 14641 89
all 14642
imp 14643 89
imp 14636 14644
all 14645
spec 1403 127 2833
spec 14646 5 14647
spec 14624 1 14648
mp 1657 14649 2833
mp 8756 14604 14650
mp 14563 14651 2833
mp 1400 14556 14652
mp 1654 2833 2833
intro 14654
intro 14655
mp 1656 2833 14656
intro 14657
dne 14658
= 246 313
imp 14660 89
all 14661
imp 14662 89
= 246 591
imp 14664 89
all 14665
imp 14666 89
imp 10730 259
imp 14667 14668
imp 123 259
imp 255 14670
all 14671
spec 140 51 2833
spec 14672 183 14673
spec 14669 5 14674
imp 112 250
spec 190 0 2833
spec 14676 17 14677
mp 8351 14678 8353
mp 14663 14675 14679
mp 8329 14680 2833
mp 255 14659 14681
mp 409 2833 2833
intro 14683
intro 14684
mp 1652 14682 14685
intro 14686
dne 14687
mp 409 14653 14688
mp 8329 14689 2833
intro 14690
gen 14691
intro 14692
intro 14693
gen 14694
gen 14695
gen 14696
mp 1664 14549 14697
intro 14698
= 8702 1309
imp 14700 89
all 14701
imp 14702 89
imp 14703 89
all 14704
imp 14705 89
+ 0 1326
= 1335 14707
imp 14708 89
all 14709
imp 14710 89
imp 14711 89
all 14712
imp 14713 89
imp 14714 1297
spec 1322 5 2833
spec 14715 17 14716
= 3694 1423
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
all 14722
imp 14723 89
imp 1495 14724
all 14725
spec 1346 5 2833
spec 14726 1 14727
spec 1344 17 14728
+ 394 1326
= 1335 14730
imp 14731 89
all 14732
imp 14733 89
imp 14734 89
all 14735
imp 14736 89
imp 1217 14737
spec 8660 5 8661
spec 14738 1 14739
mp 1236 14740 2833
mp 1400 14729 14741
subst 8742 1 0 2833 14742
mp 14706 14717 14743
intro 14744
mp 1628 2833 14745
imp 1170 206
= 1206 0
imp 14748 89
all 14749
imp 14750 89
imp 14751 89
imp 453 14752
imp 14753 89
imp 523 14754
imp 14755 89
imp 14747 14756
imp 14757 89
imp 14758 89
all 14759
imp 1620 89
all 14761
imp 14762 89
spec 1240 0 2833
spec 14763 5 14764
imp 2224 206
+ 1326 5
= 14767 0
imp 14768 89
all 14769
imp 14770 89
imp 14771 89
imp 1176 14772
imp 14773 89
imp 389 14774
imp 14775 89
imp 14766 14776
imp 14777 89
imp 14778 206
spec 1622 17 2833
spec 14779 1 14780
mp 14758 14781 2833
= 8728 14707
imp 14783 89
all 14784
imp 14785 89
imp 14786 89
all 14787
imp 14788 89
imp 14789 119
imp 119 14789
imp 14791 89
imp 14790 14792
= 17 142
imp 2224 14794
= 695 142
imp 14796 89
all 14797
imp 14798 89
+ 1326 127
= 14800 394
imp 14801 89
all 14802
imp 14803 89
imp 14804 89
imp 14799 14805
imp 14806 89
imp 389 14807
imp 14808 89
imp 14795 14809
imp 14810 89
+ 542 1410
+ 0 1413
= 14812 14813
imp 14814 89
all 14815
imp 14816 89
imp 14817 89
all 14818
imp 14819 89
imp 14820 1368
imp 1368 14820
imp 14822 89
imp 14821 14823
imp 14824 89
imp 14778 14825
imp 14811 14826
= 5 394
imp 1536 14828
= 1543 542
imp 14830 89
all 14831
imp 14832 89
imp 14833 89
imp 541 14834
imp 14835 89
imp 1542 14836
imp 14837 89
imp 14829 14838
imp 14839 89
imp 1536 206
= 1556 0
imp 14842 89
all 14843
imp 14844 89
imp 14845 89
imp 1361 14846
imp 14847 89
imp 1542 14848
imp 14849 89
imp 14841 14850
imp 14851 89
+ 549 1568
+ 0 1570
= 14853 14854
imp 14855 89
all 14856
imp 14857 89
imp 14858 89
all 14859
imp 14860 89
imp 14861 119
imp 119 14861
imp 14863 89
imp 14862 14864
imp 14865 89
imp 14852 14866
imp 14840 14867
all 14868
= 5 542
imp 7889 14870
= 8413 549
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
imp 713 14876
imp 14877 89
imp 8412 14878
imp 14879 89
imp 14871 14880
imp 14881 89
imp 7889 1223
= 7 542
imp 14884 89
all 14885
imp 14886 89
+ 1570 5
= 14888 127
imp 14889 89
all 14890
imp 14891 89
imp 14892 89
imp 14887 14893
imp 14894 89
imp 8412 14895
imp 14896 89
imp 14883 14897
imp 14898 89
+ 720 2799
= 14900 13069
imp 14901 89
all 14902
imp 14903 89
imp 14904 89
all 14905
imp 14906 89
imp 14907 119
imp 119 14907
imp 14909 89
imp 14908 14910
imp 14911 89
imp 14899 14912
imp 14882 14913
all 14914
all 14915
imp 8445 1537
= 8451 142
imp 14918 89
all 14919
imp 14920 89
imp 14921 89
imp 874 14922
imp 14923 89
imp 8450 14924
imp 14925 89
imp 14917 14926
imp 14927 89
imp 8445 1223
= 7 549
imp 14930 89
all 14931
imp 14932 89
+ 2801 5
= 14934 127
imp 14935 89
all 14936
imp 14937 89
imp 14938 89
imp 14933 14939
imp 14940 89
imp 8450 14941
imp 14942 89
imp 14929 14943
imp 14944 89
+ 394 8591
+ 142 8593
= 14946 14947
imp 14948 89
all 14949
imp 14950 89
imp 14951 89
all 14952
imp 14953 89
imp 14954 119
imp 119 14954
imp 14956 89
imp 14955 14957
imp 14958 89
imp 14945 14959
imp 14928 14960
all 14961
all 14962
all 14963
spec 1589 17 2833
spec 14964 127 14965
spec 14916 0 14966
spec 14869 5 14967
spec 14827 1 14968
mp 1603 14969 2833
mp 14758 14970 2833
mp 14790 2833 2833
intro 14972
intro 14973
mp 14793 14971 14974
intro 14975
dne 14976
= 3694 14813
imp 14978 89
all 14979
imp 14980 89
imp 14981 89
all 14982
imp 14983 89
imp 7774 14984
spec 1442 17 2833
spec 14985 127 14986
mp 2288 14987 2833
mp 14789 14977 14988
subst 1368 1 0 14782 14989
mp 1171 2833 14990
intro 14991
gen 14992
mp 14760 14765 14993
intro 14994
dne 14995
intro 14996
mp 1629 14746 14997
intro 14998
intro 14999
gen 15000
gen 15001
gen 15002
mp 1636 14699 15003
intro 15004
= 0 0
imp 1171 15006
+ 70 0
= 15008 0
imp 15009 89
all 15010
imp 15011 89
imp 15012 89
imp 255 15013
imp 15014 89
imp 255 15015
imp 15016 89
imp 15007 15017
imp 15018 89
= 1592 0
imp 15020 89
all 15021
imp 15022 89
imp 15023 89
imp 986 15024
imp 15025 89
imp 523 15026
imp 15027 89
imp 1172 15028
imp 15029 89
imp 14758 119
imp 15030 15031
imp 2224 1171
= 2231 0
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
imp 2230 15038
imp 15039 89
imp 389 15040
imp 15041 89
imp 15033 15042
imp 15043 89
imp 14778 119
imp 15044 15045
all 15046
all 15032
all 15048
spec 1608 0 2833
spec 15049 5 15050
spec 15047 1 15051
spec 15032 0 15052
mp 1620 15053 2833
intro 4131
mp 15007 2833 15055
mp 255 2833 2833
* 5 0
+ 15058 0
= 15059 0
spec 15010 0 2833
* 17 0
+ 15062 0
= 15063 1
= 15063 5092
mul0 5
law 15066
refl 15059
law 15068
subst 15065 15058 0 15067 15069
subst 15064 10686 0 10688 15070
mp 15060 15061 15071
intro 15072
mp 15012 15057 15073
intro 15074
intro 15075
mp 15016 15056 15076
intro 15077
mp 15019 15054 15078
intro 15079
gen 15080
gen 15081
mp 1623 15005 15082
intro 15083
imp 14799 1594
imp 15085 89
= 2231 394
imp 15087 89
all 15088
imp 15089 89
imp 15090 89
imp 2230 15091
imp 15092 89
imp 1351 15088
imp 15094 89
imp 10950 89
imp 119 15096
= 592 394
imp 15098 89
all 15099
imp 15100 89
+ 1324 127
= 15102 394
imp 15103 89
imp 15101 15104
imp 15105 89
= 2728 542
imp 15107 89
all 15108
imp 15109 89
+ 6662 142
= 15111 542
imp 15112 89
imp 15110 15113
imp 15114 89
+ 1410 1
= 15116 542
imp 15117 89
imp 14887 15118
imp 15119 89
imp 3922 89
imp 37 15121
imp 15122 89
imp 15120 15123
imp 15115 15124
= 3776 549
imp 15126 89
all 15127
imp 15128 89
* 542 127
+ 15130 394
= 15131 549
imp 15132 89
imp 15129 15133
imp 15134 89
+ 1568 1
= 15136 549
imp 15137 89
imp 14933 15138
imp 15139 89
= 394 1
imp 15141 89
imp 1367 15142
imp 15143 89
imp 15140 15144
imp 15135 15145
all 15146
* 549 142
+ 15148 17
= 15149 720
imp 15150 89
imp 11413 15151
imp 15152 89
= 7 720
imp 15154 89
all 15155
imp 15156 89
+ 2799 1
= 15158 720
imp 15159 89
imp 15157 15160
imp 15161 89
= 142 5
imp 15163 1369
imp 15164 89
imp 15162 15165
imp 15153 15166
all 15167
all 15168
+ 7234 17
= 15170 969
imp 15171 89
imp 9717 15172
imp 15173 89
= 7 969
imp 15175 89
all 15176
imp 15177 89
+ 8591 1
= 15179 969
imp 15180 89
imp 15178 15181
imp 15182 89
imp 15183 1371
imp 15174 15184
all 15185
all 15186
all 15187
= 1353 2911
imp 15189 89
imp 1351 15190
imp 15191 89
= 1362 2911
imp 15193 89
imp 1361 15194
imp 15195 89
imp 15196 1371
imp 15192 15197
all 15198
all 15199
all 15200
all 15201
spec 1378 394 2833
spec 15202 142 15203
spec 15188 5 15204
spec 15169 127 15205
spec 15147 1 15206
spec 15125 17 15207
mp 15106 15208 2833
mp 15095 15209 2833
mp 10950 2833 2833
intro 15211
intro 15212
mp 15097 15210 15213
intro 15214
dne 15215
intro 15216
mp 1351 2833 2833
mp 15087 15218 2833
intro 15219
mp 15095 15217 15220
mp 10950 2833 15221
intro 15222
gen 15223
mp 15089 2833 15224
intro 15225
dne 15226
intro 15227
mp 15090 2833 2833
intro 15229
intro 15230
mp 15092 2833 15231
intro 15232
dne 15233
mp 15090 15228 15234
intro 15235
mp 2230 2833 2833
intro 15237
intro 15238
mp 15092 2833 15239
intro 15240
dne 15241
mp 2230 15236 15242
intro 15243
imp 2224 8407
imp 389 15093
imp 15246 89
imp 15245 15247
mp 15246 2833 2833
intro 15249
intro 15250
mp 15248 2833 15251
intro 15252
dne 15253
mp 389 15254 4135
mp 15093 15244 15255
intro 15256
mp 14799 2833 2833
mp 1593 15258 2833
intro 15259
mp 15086 15257 15260
mp 37 2833 15261
intro 15262
gen 15263
mp 1595 2833 15264
intro 15265
dne 15266
intro 15267
mp 1596 2833 2833
intro 15269
intro 15270
mp 1598 2833 15271
intro 15272
dne 15273
mp 1596 15268 15274
intro 15275
mp 986 2833 2833
intro 15277
intro 15278
mp 1598 2833 15279
intro 15280
dne 15281
mp 986 15276 15282
intro 15283
mp 1600 2833 2833
intro 15285
intro 15286
mp 1602 2833 15287
intro 15288
dne 15289
mp 523 15290 8358
mp 1599 15284 15291
mp 119 2833 15292
intro 15293
mp 1205 2833 2833
intro 15295
intro 15296
mp 1216 2833 15297
intro 15298
dne 15299
mp 1170 15300 2833
subst 1243 1 127 15301 3642
mp 1591 2833 2833
intro 15303
intro 15304
mp 1602 2833 15305
intro 15306
dne 15307
mp 1170 15308 2833
subst 1368 127 1 15302 15309
mp 119 2833 15310
intro 15311
mp 2275 15294 15312
intro 15313
dne 15314
intro 15315
intro 15316
gen 15317
gen 15318
gen 15319
gen 15320
mp 1609 15084 15321
intro 15322
+ 142 2799
= 15324 8780
imp 15325 89
all 15326
imp 15327 89
imp 15328 89
all 15329
imp 15330 89
= 695 542
imp 15332 89
all 15333
imp 15334 89
imp 14887 1368
imp 15335 15336
imp 15331 15337
imp 14933 119
imp 874 15339
imp 8933 15340
all 15341
spec 1485 142 2833
spec 15342 5 15343
spec 15338 1 15344
= 14582 8561
imp 15346 89
all 15347
imp 15348 89
imp 15349 89
all 15350
imp 15351 89
= 15324 8949
imp 15353 89
all 15354
imp 15355 89
imp 15356 89
all 15357
imp 15358 89
imp 8948 15331
imp 15359 15360
= 14946 8594
imp 15362 89
all 15363
imp 15364 89
imp 15365 89
all 15366
imp 15367 89
= 14946 8926
imp 15369 89
all 15370
imp 15371 89
imp 15372 89
all 15373
imp 15374 89
imp 8933 15375
imp 15368 15376
all 15377
* 969 5
+ 142 15379
* 969 1
+ 127 15381
= 15380 15382
imp 15383 89
all 15384
imp 15385 89
imp 15386 89
all 15387
imp 15388 89
+ 127 15379
+ 17 15381
= 15390 15391
imp 15392 89
all 15393
imp 15394 89
imp 15395 89
all 15396
imp 15397 89
= 15380 15391
imp 15399 89
all 15400
imp 15401 89
imp 15402 89
all 15403
imp 15404 89
imp 15398 15405
imp 15389 15406
all 15407
all 15408
spec 1507 142 2833
spec 15409 5 15410
spec 15378 127 15411
spec 15361 1 15412
imp 7889 8638
= 14888 394
imp 15415 89
all 15416
imp 15417 89
imp 15418 89
imp 14887 15419
imp 15420 89
imp 8412 15421
imp 15422 89
imp 15414 15423
imp 15424 89
imp 15425 8956
spec 14646 142 14647
spec 15426 5 15427
mp 1554 15428 2833
mp 15352 15413 15429
+ 394 2801
= 8941 15431
imp 15432 89
all 15433
imp 15434 89
imp 15435 89
all 15436
imp 15437 89
imp 8918 8948
imp 15438 15439
+ 549 8591
= 15441 8594
imp 15442 89
all 15443
imp 15444 89
imp 15445 89
all 15446
imp 15447 89
= 15441 8926
imp 15449 89
all 15450
imp 15451 89
imp 15452 89
all 15453
imp 15454 89
imp 8933 15455
imp 15448 15456
all 15457
spec 15409 127 15410
spec 15458 17 15459
spec 15440 1 15460
mp 1578 15461 2833
= 2783 1571
imp 15463 89
all 15464
imp 15465 89
imp 15466 89
all 15467
imp 15468 89
= 2800 8572
imp 15470 89
all 15471
imp 15472 89
imp 15473 89
all 15474
imp 15475 89
imp 8787 15476
spec 8967 1 8968
spec 15477 17 15478
imp 7889 1204
= 14888 142
imp 15481 89
all 15482
imp 15483 89
imp 15484 89
imp 14887 15485
imp 15486 89
imp 8412 15487
imp 15488 89
imp 15480 15489
imp 15490 89
= 2800 15431
imp 15492 89
all 15493
imp 15494 89
imp 15495 89
all 15496
imp 15497 89
imp 15491 15498
spec 8660 142 8661
spec 15499 1 15500
mp 1567 15501 2833
mp 15469 15479 15502
mp 14596 15462 15503
mp 8772 15430 15504
mp 14589 15345 15505
mp 1551 2833 2833
intro 15507
intro 15508
mp 1553 2833 15509
intro 15510
dne 15511
= 0 142
imp 15513 89
= 2 394
imp 15515 89
all 15516
imp 15517 89
spec 4125 142 4126
spec 112 142 2833
mp 15518 15519 15520
subst 206 0 142 2833 4131
mp 1536 2833 15522
intro 15523
mp 15514 15521 15524
mp 1542 15512 15525
mp 541 2833 2833
intro 15527
intro 15528
mp 1549 15526 15529
intro 15530
dne 15531
mp 541 15506 15532
mp 1564 2833 2833
intro 15534
intro 15535
mp 1566 2833 15536
intro 15537
dne 15538
mp 1542 15539 15525
mp 1361 2833 2833
intro 15541
intro 15542
mp 1562 15540 15543
intro 15544
dne 15545
mp 1361 15533 15546
mp 119 2833 15547
intro 15548
mp 1555 2833 2833
intro 15550
intro 15551
mp 1566 2833 15552
intro 15553
dne 15554
mp 1536 15555 2833
subst 1243 1 17 15556 3642
+ 394 1519
+ 142 48
= 15558 15559
imp 15560 89
all 15561
imp 15562 89
imp 15563 89
all 15564
imp 15565 89
imp 15566 10950
imp 10950 15566
imp 15568 89
imp 15567 15569
+ 542 1519
= 15571 1521
imp 15572 89
all 15573
imp 15574 89
imp 15575 89
all 15576
imp 15577 89
imp 15578 3922
imp 3922 15578
imp 15580 89
imp 15579 15581
imp 15582 89
spec 1534 127 2833
spec 15583 17 15584
mp 15567 2833 2833
intro 15586
intro 15587
mp 15570 15585 15588
intro 15589
dne 15590
+ 542 69
= 15592 8899
imp 15593 89
all 15594
imp 15595 89
imp 15596 89
all 15597
imp 15598 89
subst 15599 142 0 2833 2833
mp 15566 15591 15600
subst 3922 17 1 15557 15601
mp 1538 2833 2833
intro 15603
intro 15604
mp 1553 2833 15605
intro 15606
dne 15607
mp 1536 15608 2833
subst 1368 127 1 15602 15609
mp 119 2833 15610
intro 15611
mp 7886 15549 15612
intro 15613
dne 15614
intro 15615
mp 1579 2833 15616
= 14582 1571
imp 15618 89
all 15619
imp 15620 89
imp 15621 89
all 15622
imp 15623 89
= 1569 13061
imp 15625 89
all 15626
imp 15627 89
imp 15628 89
all 15629
imp 15630 89
= 8941 13069
imp 15632 89
all 15633
imp 15634 89
imp 15635 89
all 15636
imp 15637 89
imp 15331 8948
imp 15638 15639
spec 15458 5 15459
spec 15640 17 15641
= 2800 13069
imp 15643 89
all 15644
imp 15645 89
imp 15646 89
all 15647
imp 15648 89
imp 15331 15649
spec 8967 5 8968
spec 15650 127 15651
mp 15352 15652 15429
mp 15631 15642 15653
subst 1223 5 1 2833 6051
subst 15498 1 5 15655 15502
mp 15624 15654 15656
intro 15657
mp 1580 15617 15658
intro 15659
intro 15660
intro 15661
gen 15662
gen 15663
gen 15664
gen 15665
gen 15666
mp 1590 15323 15667
intro 15668
+ 142 4999
= 15670 1
= 1520 1
= 1520 128
refl 1521
law 15674
subst 15673 48 0 5020 15675
subst 15672 5659 17 5663 15676
subst 15671 1521 17 15677 2833
= 1 15670
add0 127
law 15680
= 15670 143
refl 1520
law 15683
subst 15682 1519 0 5001 15684
subst 15671 5660 127 15681 15685
subst 15679 1520 127 15686 15684
subst 3922 1520 17 15678 15687
mp 10950 2833 15688
intro 15689
gen 15690
mp 1524 2833 15691
intro 15692
dne 15693
mp 37 2833 15694
intro 15695
gen 15696
mp 1527 2833 15697
intro 15698
dne 15699
intro 15700
mp 1529 2833 15701
+ 142 1519
= 15703 1521
imp 15704 89
all 15705
imp 15706 89
imp 15707 89
all 15708
imp 15709 89
+ 17 1519
= 15711 1521
imp 15712 89
all 15713
imp 15714 89
imp 15715 89
all 15716
imp 15717 89
spec 1517 0 2833
spec 15718 5 15719
subst 15710 5 1 2833 15720
intro 15721
mp 1530 15702 15722
intro 15723
gen 15724
gen 15725
mp 1535 15669 15726
intro 15727
+ 5 15062
+ 5 70
= 15729 15730
imp 15731 89
all 15732
imp 15733 89
spec 1514 0 2833
+ 1 15058
= 15736 15736
spec 15732 0 2833
refl 15736
law 15739
mp 15737 15738 15740
intro 15741
mp 15734 15735 15742
intro 15743
gen 15744
gen 15745
mp 1518 15728 15746
intro 15747
= 15441 13078
imp 15749 89
all 15750
imp 15751 89
imp 15752 89
all 15753
imp 15754 89
+ 720 15379
+ 542 15381
= 15756 15757
imp 15758 89
all 15759
imp 15760 89
imp 15761 89
all 15762
imp 15763 89
* 720 148
+ 549 15765
= 15766 13078
imp 15767 89
all 15768
imp 15769 89
spec 15762 150 2833
* 549 150
+ 542 15772
* 549 25
+ 142 15774
= 15773 15775
spec 15768 25 2833
= 15766 1
+ 542 13102
+ 15779 2799
* 720 142
+ 549 15781
* 720 17
+ 15782 15783
= 15784 1
+ 394 13270
+ 15786 2799
+ 542 7234
+ 15788 15783
= 15789 1
+ 8571 13270
+ 542 15783
+ 15792 7234
= 15793 1
+ 13069 13270
+ 14946 7234
= 15796 1
+ 13249 142
+ 13130 15798
* 720 150
+ 394 15800
= 1 15801
= 15801 1
+ 13130 13249
+ 142 15804
* 127 720
+ 875 15806
+ 394 15807
= 15808 1
+ 142 13249
+ 13130 15810
+ 394 15806
+ 875 15812
+ 875 1
= 15813 15814
spec 6097 13249 6098
refl 15811
law 15817
subst 15815 15810 15798 15816 15818
+ 394 15814
+ 875 3913
= 15820 15821
spec 6110 13130 6111
spec 15822 13249 15823
subst 15809 15811 15799 15819 15824
= 15801 3913
= 15800 1
* 549 42
* 720 1471
= 15829 1
+ 2801 13270
+ 8591 7234
= 15832 1
+ 13130 13270
+ 875 7234
= 15835 15814
* 1 720
= 8593 15837
spec 66 549 2833
spec 15838 17 15839
refl 15834
law 15841
subst 15836 13270 13249 15840 15842
+ 1 7234
= 15832 15844
spec 15838 1 15839
refl 15831
law 15847
subst 15845 2801 13130 15846 15848
subst 15833 15834 15804 15843 15849
* 720 8
+ 8591 8593
= 15851 15852
* 969 8
+ 15379 15381
= 15854 15855
all 15856
spec 74 549 2833
spec 15857 1 15858
spec 15853 17 15859
subst 15830 15831 15804 15850 15860
= 15800 8593
spec 5072 1 5073
refl 15774
law 15864
subst 15862 25 42 15863 15865
subst 15827 15828 15804 15861 15866
refl 15775
law 15868
subst 15826 15774 15804 15867 15869
subst 15803 15805 15799 15825 15870
subst 15802 15775 15799 15871 15869
+ 13130 142
+ 15873 13249
+ 875 394
+ 15875 15806
= 15876 1
+ 15875 1
= 15878 15821
* 17 969
+ 15880 5
+ 15881 1
+ 15880 8
= 15882 15883
all 15884
spec 23 13130 2833
spec 15885 142 15886
spec 15879 13249 15887
subst 15877 15811 15799 15819 15888
+ 15873 13270
+ 15875 7234
= 15891 15878
refl 15890
law 15893
subst 15892 13270 13249 15840 15894
= 15796 15844
= 14946 1
+ 142 13130
spec 6097 13130 6098
= 14946 3913
refl 13069
law 15901
subst 15900 2801 13130 15846 15902
subst 15897 15898 15873 15899 15903
refl 15795
law 15905
subst 15896 13069 15873 15904 15906
subst 15797 15890 15874 15895 15907
subst 15797 15874 15799 15889 15908
subst 15797 15799 15775 15872 15909
= 15793 15844
refl 15791
law 15912
subst 15911 8571 13069 2833 15913
subst 15794 15795 15775 15910 15914
+ 13249 394
+ 824 15916
= 1 15793
+ 824 394
+ 15919 13249
* 17 720
+ 15921 542
+ 15922 15806
= 15923 1
+ 394 13249
+ 824 15925
+ 542 15806
+ 15921 15927
+ 15921 1
= 15928 15929
+ 1 542
= 6107 15931
spec 15 394 2833
spec 15932 13249 15933
refl 15926
law 15935
subst 15930 15925 15916 15934 15936
+ 15922 1
+ 15921 6107
= 15938 15939
* 127 969
+ 15941 5
+ 15942 1
+ 15941 8
= 15943 15944
all 15945
spec 23 824 2833
spec 15946 394 15947
spec 15940 13249 15948
subst 15924 15926 15917 15937 15949
+ 15919 13270
+ 15922 7234
= 15952 15938
refl 15951
law 15954
subst 15953 13270 13249 15840 15955
= 15792 1
+ 394 824
spec 15932 824 15933
= 15792 6107
spec 15838 5 15839
refl 8571
law 15962
subst 15960 2799 824 15961 15963
subst 15957 15958 15919 15959 15964
subst 15911 8571 15919 15965 15913
subst 15794 15951 15920 15956 15966
subst 15794 15920 15917 15950 15967
subst 15918 15791 15917 15968 15913
+ 15916 824
+ 15806 542
+ 15971 15921
= 15972 1
+ 13249 15919
+ 15806 15929
+ 15806 1
+ 15921 15976
= 15975 15977
* 142 969
+ 15979 8
+ 15979 1
+ 5 15981
= 15980 15982
all 15983
spec 34 13249 2833
spec 15984 824 15985
spec 15978 394 15986
+ 13249 15958
+ 542 15921
+ 15806 15989
= 15990 15976
refl 15988
law 15992
subst 15991 15958 15919 15959 15993
+ 15971 1
+ 15806 6107
= 15995 15996
+ 15979 5
+ 15998 1
= 15999 15980
all 16000
spec 23 13249 2833
spec 16001 394 16002
spec 15997 824 16003
subst 15973 15988 15974 15994 16004
subst 15973 15974 15917 15987 16005
+ 15916 2799
+ 15971 15783
= 16008 15995
refl 16007
law 16010
subst 16009 2799 824 15961 16011
+ 1 15783
= 15789 16013
= 15788 1
= 15788 6107
refl 15786
law 16017
subst 16016 13270 13249 15840 16018
subst 16015 15925 15916 15934 16019
refl 15787
law 16021
subst 16014 15786 15916 16020 16022
subst 15790 16007 15970 16012 16023
subst 15790 15970 15917 16006 16024
subst 15790 15917 15791 15969 16025
subst 15790 15791 15775 15915 16026
= 15784 16013
refl 15780
law 16029
subst 16028 15779 15786 2833 16030
subst 15785 15787 15775 16027 16031
+ 13179 542
+ 824 16033
= 1 15784
+ 16033 824
* 142 720
+ 16037 549
+ 16038 15921
= 16039 1
+ 824 542
+ 13179 16041
+ 16037 15929
+ 16037 1
+ 15921 16044
= 16043 16045
* 394 969
+ 16047 8
+ 16047 1
+ 5 16049
= 16048 16050
all 16051
spec 34 13179 2833
spec 16052 824 16053
spec 16046 542 16054
+ 542 824
+ 13179 16056
+ 549 15921
+ 16037 16058
= 16059 16044
+ 1 549
= 11405 16061
spec 15 542 2833
spec 16062 824 16063
refl 16057
law 16065
subst 16060 16056 16041 16064 16066
+ 16038 1
+ 16037 11405
= 16068 16069
+ 16047 5
+ 16071 1
= 16072 16048
all 16073
spec 23 13179 2833
spec 16074 542 16075
spec 16070 824 16076
subst 16040 16057 16042 16067 16077
subst 16040 16042 16034 16055 16078
+ 16033 2799
+ 16038 15783
= 16081 16068
refl 16080
law 16083
subst 16082 2799 824 15961 16084
= 15782 1
+ 542 13179
spec 16062 13179 16063
= 15782 11405
spec 15838 127 15839
refl 15779
law 16091
subst 16089 13102 13179 16090 16092
subst 16086 16087 16033 16088 16093
subst 16028 15779 16033 16094 16030
subst 15785 16080 16036 16085 16095
subst 15785 16036 16034 16079 16096
subst 16035 15780 16034 16097 16030
+ 824 13179
+ 542 16099
+ 15921 16037
+ 549 16101
= 16102 1
+ 824 16087
+ 549 16037
+ 15921 16105
= 16106 15929
refl 16104
law 16108
subst 16107 16087 16033 16088 16109
+ 549 15929
+ 15921 11405
= 16111 16112
+ 720 8
+ 5 11414
= 16114 16115
all 16116
spec 34 542 2833
spec 16117 824 16118
spec 16113 13179 16119
subst 16103 16104 16034 16110 16120
= 15766 11405
= 15765 1
* 549 1471
* 720 1409
= 16125 1
+ 2799 13102
+ 15783 15781
= 16128 1
+ 824 13102
+ 15921 15781
= 16131 15929
refl 16130
law 16133
subst 16132 13102 13179 16090 16134
+ 1 15781
= 16128 16136
refl 16127
law 16138
subst 16137 2799 824 15961 16139
subst 16129 16130 16099 16135 16140
* 720 25
+ 15783 8593
= 16142 16143
spec 15857 5 15858
spec 16144 127 16145
subst 16126 16127 16099 16141 16146
= 15765 8593
spec 6413 5 6414
refl 15772
law 16150
subst 16148 150 1471 16149 16151
subst 16123 16124 16099 16147 16152
refl 15773
law 16154
subst 16122 15772 16099 16153 16155
subst 15778 16100 16034 16121 16156
subst 15778 16034 15780 16098 16157
subst 15778 15780 15775 16032 16158
mp 15776 15777 16159
intro 16160
mp 15770 15771 16161
intro 16162
mp 15764 2833 16163
intro 16164
gen 16165
mp 13072 2833 16166
intro 16167
dne 16168
mp 15755 2833 16169
intro 16170
gen 16171
mp 13075 2833 16172
intro 16173
dne 16174
mp 15638 2833 16175
intro 16176
gen 16177
mp 1426 2833 16178
intro 16179
dne 16180
mp 15631 2833 16181
intro 16182
gen 16183
mp 1429 2833 16184
intro 16185
dne 16186
intro 16187
intro 16188
gen 16189
gen 16190
gen 16191
gen 16192
mp 1508 15748 16193
intro 16194
= 695 6437
imp 16196 89
all 16197
imp 16198 89
imp 16199 136
imp 1502 16200
+ 5 394
= 184 16202
imp 16203 89
all 16204
imp 16205 89
imp 16206 123
imp 14589 16207
all 16208
spec 1479 17 2833
spec 16209 5 16210
spec 16201 1 16211
mp 1334 16212 2833
= 128 1471
imp 16214 89
all 16215
imp 16216 89
imp 665 8333
imp 14799 16218
spec 10733 17 10734
spec 16219 42 16220
mp 986 16221 2833
spec 16215 1 2833
mp 4516 16223 15863
intro 16224
mp 16217 16222 16225
mp 1475 16213 16226
mp 123 13577 16227
= 7 1412
imp 16229 89
all 16230
imp 16231 89
= 184 6437
imp 16233 89
all 16234
imp 16235 89
imp 16236 123
imp 1495 16237
spec 16209 1 16210
spec 16238 5 16239
= 3694 8552
imp 16241 89
all 16242
imp 16243 89
imp 16244 89
all 16245
imp 16246 89
imp 1502 16247
= 2783 13061
imp 16249 89
all 16250
imp 16251 89
imp 16252 89
all 16253
imp 16254 89
imp 14589 16255
all 16256
spec 1346 17 2833
spec 16257 5 16258
spec 16248 1 16259
mp 1334 16260 2833
mp 1343 16240 16261
= 128 1412
imp 16263 89
all 16264
imp 16265 89
+ 5 17
spec 8325 16267 8338
mp 453 16268 2833
= 18 16267
spec 16264 5 2833
spec 5072 5 5073
mp 16270 16271 16272
intro 16273
mp 16266 16269 16274
mp 16232 16262 16275
mp 219 16228 16276
intro 16277
intro 16278
intro 16279
gen 16280
gen 16281
gen 16282
mp 1486 16195 16283
intro 16284
+ 1471 1
= 16286 17
imp 16287 89
all 16288
imp 16289 89
= 695 1409
imp 16291 89
all 16292
imp 16293 89
+ 1409 1
= 16295 5
imp 16296 89
all 16297
imp 16298 89
imp 16299 8333
imp 16294 16300
spec 10733 42 10734
spec 16301 5 16302
mp 1475 16303 2833
imp 201 16299
imp 1495 16305
+ 17 394
+ 16307 1
= 16308 5
imp 16309 89
all 16310
imp 16311 89
imp 201 16312
imp 14589 16313
all 16314
spec 1469 17 2833
spec 16315 1 16316
spec 16306 5 16317
mp 1343 16318 16261
imp 302 453
spec 589 5 2833
spec 16320 1 16321
mp 215 16322 2833
mp 409 16319 16323
mp 16290 16304 16324
mp 10711 10712 16325
intro 16326
dne 16327
intro 16328
intro 16329
gen 16330
gen 16331
gen 16332
mp 1480 16285 16333
intro 16334
= 25 183
imp 16336 89
all 16337
imp 16338 89
= 128 313
imp 16340 89
all 16341
imp 16342 89
imp 8333 136
imp 16343 16344
= 143 17
imp 16346 89
all 16347
imp 16348 89
imp 123 665
imp 16349 16350
all 16351
spec 140 5 2833
spec 16352 6 16353
spec 16345 1 16354
spec 117 5 2833
mp 16339 16355 16356
mp 201 16357 2833
+ 127 142
+ 16359 1
= 16360 17
imp 16361 89
all 16362
imp 16363 89
= 174 17
imp 16365 89
all 16366
imp 16367 89
= 16360 150
imp 16369 89
all 16370
imp 16371 89
+ 142 394
+ 16373 1
= 16374 148
imp 16375 89
all 16376
imp 16377 89
= 149 5
imp 16379 89
all 16380
imp 16381 89
= 16374 5
imp 16383 89
all 16384
imp 16385 89
imp 16382 16386
imp 16378 16387
+ 394 542
+ 16389 1
= 16390 17
imp 16391 89
all 16392
imp 16393 89
= 16390 5
imp 16395 89
all 16396
imp 16397 89
imp 123 16398
imp 16394 16399
all 16400
spec 140 1412 2833
spec 16401 25 16402
spec 16388 5 16403
= 143 142
imp 16405 89
all 16406
imp 16407 89
= 16374 6168
imp 16409 89
all 16410
imp 16411 89
imp 3917 16412
imp 16408 16413
= 3913 394
imp 16415 89
all 16416
imp 16417 89
+ 394 17
+ 16419 1
= 16420 505
imp 16421 89
all 16422
imp 16423 89
imp 123 16424
imp 16418 16425
all 16426
= 6107 127
imp 16428 89
all 16429
imp 16430 89
+ 542 17
+ 16432 1
= 16433 150
imp 16434 89
all 16435
imp 16436 89
imp 123 16437
imp 16431 16438
all 16439
all 16440
spec 159 17 2833
spec 16441 17 16442
spec 16427 127 16443
spec 16414 1 16444
spec 107 17 2833
mp 8202 16445 16446
imp 207 3917
imp 7780 16448
spec 1407 127 2833
spec 16449 1 16450
+ 148 1413
= 1422 16452
imp 16453 89
all 16454
imp 16455 89
imp 16456 89
all 16457
imp 16458 89
imp 16459 7774
imp 7774 16459
imp 16461 89
imp 16460 16462
+ 16419 1570
= 1569 16464
imp 16465 89
all 16466
imp 16467 89
imp 16468 89
all 16469
imp 16470 89
imp 16471 7780
imp 7780 16471
imp 16473 89
imp 16472 16474
imp 16475 89
+ 1444 2801
= 8779 16477
imp 16478 89
all 16479
imp 16480 89
imp 16481 89
all 16482
imp 16483 89
= 1570 5
imp 16485 89
all 16486
imp 16487 89
imp 16484 16488
imp 16488 16484
imp 16490 89
imp 16489 16491
imp 16492 89
all 16493
spec 1459 127 2833
spec 16494 17 16495
spec 16476 1 16496
mp 16460 2833 2833
intro 16498
intro 16499
mp 16463 16497 16500
intro 16501
dne 16502
= 1 150
refl 25
law 16505
subst 16504 25 5 2833 16506
subst 8772 5 25 16507 2833
mp 16459 16503 16508
mp 7774 16451 16509
mp 207 16510 2833
mp 665 16447 16511
mp 16372 16404 16512
= 150 1
imp 16514 16382
spec 125 25 2833
spec 16515 5 16516
mp 120 16517 2833
mp 16368 16513 16518
intro 16519
imp 3812 89
imp 10730 16521
spec 204 17 2833
spec 16522 5 16523
mp 8329 16524 2833
= 5660 1
= 5660 128
subst 16527 0 1 13610 5665
subst 16526 25 5 2833 16528
subst 3812 5659 5 16529 5666
mp 37 16525 16530
intro 16531
mp 207 16520 16532
mp 16364 2833 16533
intro 16534
gen 16535
mp 122 16358 16536
intro 16537
dne 16538
intro 16539
intro 16540
gen 16541
gen 16542
gen 16543
mp 1470 16335 16544
intro 16545
imp 14984 7774
spec 1322 17 2833
spec 16547 1 16548
+ 1444 1324
+ 5660 1326
= 16550 16551
imp 16552 89
all 16553
imp 16554 89
imp 16555 89
all 16556
imp 16557 89
+ 1412 1410
+ 5659 1413
= 16559 16560
imp 16561 89
all 16562
imp 16563 89
imp 16564 89
all 16565
imp 16566 89
= 1487 14813
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
all 16572
imp 16573 89
imp 16567 16574
+ 1409 1568
+ 1412 1570
= 16576 16577
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
imp 16584 13068
all 16585
+ 1409 2799
+ 1412 2801
= 16587 16588
imp 16589 89
all 16590
imp 16591 89
imp 16592 89
all 16593
imp 16594 89
= 15324 8572
imp 16596 89
all 16597
imp 16598 89
imp 16599 89
all 16600
imp 16601 89
imp 16595 16602
all 16603
all 16604
spec 1434 17 2833
spec 16605 1 16606
spec 16586 0 16607
spec 16575 5 16608
+ 5447 1410
= 16610 1488
imp 16611 89
all 16612
imp 16613 89
imp 16614 89
all 16615
imp 16616 89
refl 8
law 16618
spec 16248 8 16259
mp 1452 16620 2833
subst 16247 8 8 16619 16621
subst 16617 5 4715 5670 16622
mp 16558 16609 16623
mp 14714 16549 16624
intro 16625
mp 1453 2833 16626
= 16550 1336
imp 16628 89
all 16629
imp 16630 89
imp 16631 89
all 16632
imp 16633 89
+ 5447 1413
= 3694 16635
imp 16636 89
all 16637
imp 16638 89
imp 16639 89
all 16640
imp 16641 89
imp 16617 16642
spec 16257 8 16258
spec 16643 5 16644
+ 142 0
+ 16646 1413
= 3694 16647
imp 16648 89
all 16649
imp 16650 89
imp 16651 89
all 16652
imp 16653 89
imp 16574 16567
imp 13068 16584
all 16656
imp 16602 16595
all 16658
all 16659
spec 1439 17 2833
spec 16660 1 16661
spec 16657 0 16662
spec 16655 5 16663
spec 14985 1 14986
mp 1297 16665 2833
mp 14714 16664 16666
subst 16654 8 8 16619 16667
subst 16617 4715 5 4717 16668
mp 16634 16645 16669
intro 16670
mp 1454 16627 16671
intro 16672
gen 16673
gen 16674
gen 16675
mp 1460 16546 16676
intro 16677
= 1325 14707
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
all 16683
imp 16684 89
* 127 0
+ 17 16686
= 16687 1309
imp 16688 89
all 16689
imp 16690 89
spec 16683 0 2833
= 15729 8677
spec 16689 1 2833
= 16687 1
= 163 1
+ 0 163
= 1 16697
= 16697 1
+ 0 5058
spec 3 5058 2833
= 16697 2
refl 8677
law 16703
subst 16702 70 5058 7619 16704
subst 16699 16700 5058 16701 16705
subst 16698 8677 5058 16706 16704
subst 16696 5058 8677 16707 7619
subst 7618 70 5 2833 7621
subst 1368 70 8677 16708 16709
= 16687 25
mul0 17
law 16712
refl 15729
law 16714
subst 16711 15062 0 16713 16715
subst 16695 4715 5 4717 16716
subst 16695 5 8677 16710 16717
mp 16693 16694 16718
intro 16719
mp 16691 16692 16720
intro 16721
mp 16685 2833 16722
intro 16723
gen 16724
mp 1319 2833 16725
intro 16726
dne 16727
intro 16728
gen 16729
gen 16730
mp 1443 16678 16731
intro 16732
+ 6141 1568
+ 16359 1570
= 16734 16735
imp 16736 89
all 16737
imp 16738 89
imp 16739 89
all 16740
imp 16741 89
+ 142 542
+ 16743 2799
+ 16373 2801
= 16744 16745
imp 16746 89
all 16747
imp 16748 89
imp 16749 89
all 16750
imp 16751 89
+ 6141 7411
= 16753 16735
imp 16754 89
all 16755
imp 16756 89
spec 16750 5 2833
spec 16755 1 2833
= 16753 1
+ 17 1422
+ 127 13106
= 16762 1
+ 17 1423
+ 127 8560
= 16765 1
+ 7151 1412
+ 16359 1568
= 1 16768
= 16768 1
+ 1412 7151
+ 16359 768
= 16772 1
+ 7151 127
+ 17 16774
+ 768 1
+ 127 16776
+ 768 128
= 16777 16778
spec 6152 7151 6153
spec 16779 127 16780
+ 127 7151
+ 17 16782
+ 142 768
+ 127 16784
= 16785 128
spec 6413 7151 6414
refl 16783
law 16788
subst 16786 16782 16774 16787 16789
+ 127 143
= 16360 16791
spec 6171 127 6172
spec 16792 7151 16793
subst 16773 16783 16775 16790 16794
subst 16773 16775 16767 16781 16795
= 16768 16360
= 1570 13137
spec 66 394 2833
spec 16798 1 16799
refl 1414
law 16801
subst 16797 1413 7151 16800 16802
subst 16770 16771 16767 16796 16803
subst 16769 1414 16767 16804 16802
= 16765 128
= 8560 143
subst 16807 1413 7151 16800 13228
subst 13108 16782 16774 16787 16808
refl 16764
law 16810
subst 16806 1423 16774 16809 16811
subst 16766 16775 16767 16781 16812
subst 16766 16767 1414 16805 16813
= 16762 128
refl 16761
law 16816
subst 16815 1422 1423 2833 16817
subst 16763 16764 1414 16814 16818
+ 1050 1409
= 1 16762
+ 1050 142
+ 17 16822
+ 13113 1
+ 127 16824
+ 13113 128
= 16825 16826
spec 6152 1050 6153
spec 16827 142 16828
+ 142 1050
spec 6097 1050 6098
= 13106 3913
spec 16798 5 16799
refl 1422
law 16834
subst 16832 1410 1050 16833 16835
subst 13107 16830 16822 16831 16836
subst 16815 1422 16822 16837 16817
subst 16763 16823 16820 16829 16838
subst 16821 16761 16820 16839 16817
+ 1409 1050
+ 6141 13113
= 16842 1
+ 17 16830
+ 394 13113
+ 127 16845
= 16846 128
refl 16844
law 16848
subst 16847 16830 16822 16831 16849
spec 6167 1050 6173
subst 16843 16844 16823 16850 16851
subst 16843 16823 16820 16829 16852
= 16753 6165
refl 1411
law 16855
subst 16854 1410 1050 16833 16856
subst 16760 16841 16820 16853 16857
subst 16760 16820 16761 16840 16858
subst 16760 16761 1414 16819 16859
mp 1415 16759 16860
intro 16861
mp 16757 16758 16862
intro 16863
mp 16752 2833 16864
intro 16865
gen 16866
mp 1426 2833 16867
intro 16868
dne 16869
mp 16742 2833 16870
intro 16871
gen 16872
mp 1429 2833 16873
intro 16874
dne 16875
intro 16876
gen 16877
gen 16878
gen 16879
gen 16880
mp 1440 16733 16881
intro 16882
= 13106 1571
imp 16884 89
all 16885
imp 16886 89
spec 15436 5 2833
spec 16885 1 2833
= 16761 16764
+ 1 13106
+ 1 8560
= 16891 16892
= 13106 8560
imp 16893 16894
+ 1 15779
= 16896 13
= 15779 5
imp 16897 16898
all 16899
spec 46 1422 2833
spec 16900 1423 16901
spec 16895 17 16902
= 1 16765
subst 16904 16764 16767 16813 16811
subst 16770 16767 16764 16905 16804
subst 16760 1414 16764 16906 2833
= 1 16753
subst 16908 1411 16820 16858 16856
subst 16763 16820 1411 16909 16839
subst 16763 1411 16764 16907 16910
mp 16890 16903 16911
mp 1424 16889 16912
intro 16913
mp 16887 16888 16914
intro 16915
mp 15438 2833 16916
intro 16917
gen 16918
mp 1417 2833 16919
intro 16920
dne 16921
mp 1578 2833 16922
intro 16923
gen 16924
mp 1420 2833 16925
intro 16926
dne 16927
intro 16928
gen 16929
gen 16930
gen 16931
gen 16932
mp 1435 16883 16933
intro 16934
+ 163 1
= 16936 17
imp 16937 89
all 16938
imp 16939 89
= 128 163
imp 16941 89
all 16942
imp 16943 89
= 143 161
imp 16945 89
all 16946
imp 16947 89
= 162 5
imp 16949 89
all 16950
imp 16951 89
imp 16952 665
imp 16948 16953
= 3913 17
imp 16955 89
all 16956
imp 16957 89
imp 123 3917
imp 16958 16959
all 16960
spec 140 17 2833
spec 16961 70 16962
spec 16954 5 16963
= 143 1324
imp 16965 89
all 16966
imp 16967 89
imp 259 16968
spec 289 17 2833
spec 16969 1 16970
spec 4125 1 4126
spec 112 1 2833
mp 112 16972 16973
subst 206 0 1 2833 4131
mp 206 2833 16975
intro 16976
mp 4123 16974 16977
mp 259 16971 16978
mp 16944 16964 16979
imp 16696 16952
spec 125 70 2833
spec 16981 5 16982
mp 1317 16983 2833
mp 16940 16980 16984
intro 16985
= 163 268
subst 16987 1 0 2833 7621
subst 16696 15062 0 16713 16988
subst 1368 70 0 16989 16709
mp 1171 2833 16990
intro 16991
mp 207 16986 16992
mp 132 2833 16993
intro 16994
gen 16995
mp 1319 2833 16996
intro 16997
dne 16998
intro 16999
intro 17000
gen 17001
gen 17002
mp 1408 16935 17003
intro 17004
= 16936 142
imp 17006 89
imp 1176 17007
imp 17008 89
imp 17009 89
all 17010
imp 17011 89
imp 523 17012
imp 17013 89
imp 14747 17014
imp 17015 89
imp 17016 89
all 17017
imp 13784 89
imp 453 17019
imp 17020 89
imp 17021 89
all 17022
imp 17023 89
imp 255 17024
imp 17025 89
imp 1194 17026
imp 17027 89
imp 17028 89
all 17029
imp 17030 89
spec 1202 17 2833
spec 17031 5 17032
= 1325 14730
imp 17034 89
all 17035
imp 17036 89
imp 17037 89
all 17038
imp 17039 89
spec 17038 1 2833
+ 127 15062
= 15730 17042
spec 1395 0 2833
= 1308 1
+ 163 17
= 17046 1
+ 142 16686
= 1 17048
= 17048 1
= 17048 143
refl 17042
law 17052
subst 17051 15062 0 16713 17053
subst 17050 5660 127 15681 17054
subst 17049 17042 127 17055 17053
= 162 394
imp 17057 89
imp 1361 17058
imp 17059 89
imp 17060 89
all 17061
imp 17062 89
imp 389 17063
imp 17064 89
imp 15033 17065
imp 17066 89
imp 2224 8638
= 14767 394
imp 17069 89
all 17070
imp 17071 89
imp 17072 89
imp 1176 17073
imp 17074 89
imp 389 17075
imp 17076 89
imp 17068 17077
imp 17078 89
imp 17079 17006
imp 17067 17080
imp 1536 1171
+ 6662 1
= 17083 542
imp 17084 89
imp 14887 17085
imp 17086 89
imp 17087 89
all 17088
imp 17089 89
imp 1542 17090
imp 17091 89
imp 17082 17092
imp 17093 89
imp 1536 13771
= 1556 542
imp 17096 89
all 17097
imp 17098 89
imp 17099 89
imp 1361 17100
imp 17101 89
imp 1542 17102
imp 17103 89
imp 17095 17104
imp 17105 89
imp 17106 1363
imp 17094 17107
all 17108
= 1177 549
imp 17110 89
imp 1176 17111
imp 17112 89
imp 17113 89
all 17114
imp 17115 89
imp 523 17116
imp 17117 89
imp 1172 17118
imp 17119 89
= 1 542
imp 1170 17121
= 1206 549
imp 17123 89
all 17124
imp 17125 89
imp 17126 89
imp 453 17127
imp 17128 89
imp 523 17129
imp 17130 89
imp 17122 17131
imp 17132 89
= 1156 542
imp 17133 17134
imp 17120 17135
all 17136
all 17137
spec 1391 127 2833
spec 17138 17 17139
spec 17109 1 17140
spec 17081 5 17141
mp 17016 17142 2833
mp 1603 17143 2833
subst 17047 127 17042 17056 17144
+ 5058 5
= 1 17046
= 17046 42
refl 1225
law 17149
subst 17148 70 5058 7619 17150
subst 17147 1225 17146 17151 17150
+ 5 5058
spec 4516 5058 4517
= 1308 25
refl 15730
law 17156
subst 17155 70 5058 7619 17157
subst 17045 17153 17146 17154 17158
subst 17045 17146 1225 17152 17159
subst 17045 1225 17042 17145 17160
mp 17043 17044 17161
intro 17162
mp 1397 17041 17163
intro 17164
mp 17040 2833 17165
intro 17166
gen 17167
mp 17018 17033 17168
intro 17169
dne 17170
intro 17171
gen 17172
gen 17173
gen 17174
mp 1404 17005 17175
intro 17176
imp 2224 1170
+ 1352 1
= 17179 394
imp 17180 89
imp 1361 17181
imp 17182 89
imp 17183 89
all 17184
imp 17185 89
imp 389 17186
imp 17187 89
imp 17178 17188
imp 17189 89
imp 17079 1181
imp 17190 17191
imp 389 17192
imp 17106 1366
imp 17094 17194
imp 1542 17195
all 17196
imp 17134 89
imp 453 17198
imp 17199 89
imp 17133 17200
imp 17120 17201
imp 523 17202
all 17203
all 17204
spec 1385 127 2833
spec 17205 17 17206
spec 17197 5 17207
spec 17193 1 17208
mp 523 17209 8358
mp 1188 17210 2833
mp 1217 17211 2833
mp 1157 2833 2833
intro 17213
intro 17214
mp 1159 17212 17215
intro 17216
dne 17217
mp 1157 2833 17218
intro 17219
= 475 1
spec 3 1 2833
= 475 13
= 378 1
= 378 5058
subst 17225 17 0 2833 7356
subst 17224 1519 0 5001 17226
refl 1156
law 17228
subst 17223 69 0 17227 17229
subst 17221 2 1 17222 17230
subst 17221 1 127 15301 17231
mp 1157 2833 17232
intro 17233
mp 2275 17220 17234
intro 17235
dne 17236
intro 17237
intro 17238
gen 17239
gen 17240
gen 17241
gen 17242
mp 1392 17177 17243
intro 17244
mp 1185 2833 2833
intro 17246
intro 17247
mp 1187 2833 17248
intro 17249
dne 17250
mp 523 17251 2833
= 475 142
imp 17253 89
imp 2230 17254
imp 17255 89
+ 7123 1
= 17257 542
imp 17258 89
imp 14887 17259
imp 17260 89
imp 2225 89
imp 3812 17262
= 13547 394
imp 17264 89
imp 541 17265
imp 17266 89
+ 7123 17
= 17268 542
imp 17269 89
imp 15335 17270
imp 17271 89
imp 15120 15165
imp 17272 17273
= 592 549
imp 17275 89
all 17276
imp 17277 89
+ 7042 127
= 17279 549
imp 17280 89
imp 17278 17281
imp 17282 89
= 394 5
imp 17284 16521
imp 17285 89
imp 15140 17286
imp 17283 17287
all 17288
+ 7064 17
= 17290 720
imp 17291 89
imp 11413 17292
imp 17293 89
= 542 5
imp 17295 1369
imp 17296 89
imp 15162 17297
imp 17294 17298
all 17299
all 17300
spec 15188 127 15204
spec 17301 5 17302
spec 17289 1 17303
spec 17274 17 17304
mp 17267 17305 2833
mp 15095 17306 2833
mp 2225 2833 2833
intro 17308
intro 17309
mp 17263 17307 17310
intro 17311
dne 17312
subst 17261 5 17 17313 2833
intro 17314
mp 15095 17315 15220
mp 1357 2833 17316
intro 17317
gen 17318
mp 15089 2833 17319
intro 17320
dne 17321
intro 17322
mp 15090 17323 15234
intro 17324
mp 2230 17325 15242
intro 17326
mp 389 15254 2833
mp 15093 17327 17328
intro 17329
mp 1178 2833 2833
intro 17331
intro 17332
mp 1180 2833 17333
intro 17334
dne 17335
mp 1178 17330 17336
intro 17337
mp 1176 2833 2833
intro 17339
intro 17340
mp 1180 2833 17341
intro 17342
dne 17343
mp 1176 17338 17344
intro 17345
mp 1181 17346 2833
mp 17256 2833 17347
intro 17348
gen 17349
mp 1183 17252 17350
intro 17351
dne 17352
intro 17353
intro 17354
intro 17355
gen 17356
gen 17357
gen 17358
gen 17359
mp 1386 17245 17360
intro 17361
= 394 208
imp 17363 89
all 17364
spec 367 142 2833
spec 14669 142 14674
mp 14663 17367 14679
intro 15218
intro 17369
mp 1356 2833 17370
intro 17371
dne 17372
mp 1351 17368 17373
mp 1542 17366 17374
= 142 17
imp 1367 89
imp 17376 17377
imp 17378 89
= 592 6
imp 17380 89
all 17381
imp 17382 89
* 208 142
+ 17384 127
= 17385 542
imp 17386 89
imp 17383 17387
imp 17388 89
+ 5060 5
= 17390 542
imp 17391 89
imp 188 17392
imp 17393 89
= 128 394
imp 17395 89
all 17396
imp 17397 89
= 3913 127
imp 17399 89
all 17400
imp 17401 89
= 6107 5
imp 17403 89
all 17404
imp 17405 89
= 8 542
imp 17407 89
all 17408
imp 17409 89
imp 17410 15141
imp 17406 17411
spec 229 142 2833
spec 17412 17 17413
= 695 183
imp 17415 89
all 17416
imp 17417 89
+ 5065 17
= 17419 549
+ 58 142
= 17421 549
imp 17422 393
imp 17420 17423
imp 17418 17424
= 592 313
imp 17426 89
all 17427
imp 17428 89
* 183 5
+ 17430 127
= 17431 720
* 183 1
+ 17433 394
= 17434 720
imp 17435 219
imp 17432 17436
imp 17429 17437
all 17438
= 2728 591
imp 17440 89
all 17441
imp 17442 89
+ 2989 142
= 17444 969
= 617 969
imp 17446 219
imp 17445 17447
imp 17443 17448
all 17449
all 17450
= 599 2911
= 602 2911
imp 17453 219
imp 17452 17454
imp 597 17455
all 17456
all 17457
all 17458
= 599 5299
= 602 5299
imp 17461 219
imp 17460 17462
imp 597 17463
all 17464
all 17465
all 17466
all 17467
spec 611 542 2833
spec 17468 1 17469
spec 17459 5 17470
spec 17451 127 17471
spec 17439 17 17472
spec 17425 142 17473
mp 188 17474 2833
mp 17391 17475 2833
mp 17386 17476 2833
mp 17402 17414 17477
= 2728 183
imp 17479 89
all 17480
imp 17481 89
* 6 394
+ 17483 142
= 17484 549
+ 58 17
= 17486 549
imp 17487 17410
imp 17485 17488
imp 17482 17489
= 3776 313
imp 17491 89
all 17492
imp 17493 89
+ 17430 394
= 17495 720
+ 17433 127
= 17497 720
imp 17498 219
imp 17496 17499
imp 17494 17500
all 17501
= 10101 591
imp 17503 89
all 17504
imp 17505 89
+ 2989 542
= 17507 969
imp 17508 17447
imp 17506 17509
all 17510
all 17511
spec 17459 127 17470
spec 17512 5 17513
spec 17502 142 17514
spec 17490 17 17515
mp 17383 17516 2833
mp 17386 17517 2833
mp 17391 17518 2833
mp 17398 17478 17519
mp 17376 2833 17520
+ 17384 5
= 17385 17522
= 6412 42
imp 17524 17376
= 6096 13
imp 17526 17284
all 17527
spec 46 127 2833
spec 17528 5 17529
spec 17525 17384 17530
= 17484 1
= 17419 17486
refl 142
law 17534
subst 13771 142 17 17520 17535
refl 17390
law 17537
subst 17533 17 142 17536 17538
= 1 17419
subst 17540 17390 542 2833 17538
subst 10142 17390 17522 17539 17541
subst 17532 542 17522 17542 2833
mp 17523 17531 17543
mp 1367 17521 17544
intro 17545
intro 17546
mp 17391 2833 2833
intro 17548
intro 17549
mp 17393 2833 17550
intro 17551
dne 17552
mp 17391 17547 17553
intro 17554
mp 188 2833 2833
intro 17556
intro 17557
mp 17393 2833 17558
intro 17559
dne 17560
mp 188 17555 17561
intro 17562
+ 921 17
= 17564 549
imp 17565 89
imp 8333 17566
imp 17567 89
subst 17568 394 208 2833 2833
mp 17394 17563 17569
intro 17570
mp 17386 2833 2833
intro 17572
intro 17573
mp 17388 2833 17574
intro 17575
dne 17576
mp 17386 17571 17577
intro 17578
mp 17383 2833 2833
intro 17580
intro 17581
mp 17388 2833 17582
intro 17583
dne 17584
mp 17383 17579 17585
intro 17586
= 2728 5
imp 17588 89
all 17589
imp 17590 89
+ 7151 142
= 17592 549
imp 17593 89
imp 17591 17594
imp 17595 89
subst 17596 394 208 2833 2833
mp 17389 17587 17597
mp 17379 2833 17598
intro 17599
gen 17600
mp 17365 17375 17601
intro 17602
dne 17603
intro 17604
intro 17605
gen 17606
gen 17607
gen 17608
gen 17609
gen 17610
gen 17611
mp 1379 17362 17612
intro 17613
spec 8566 1 2833
= 1327 1325
spec 8554 5 2833
+ 142 6662
= 1 17618
refl 1325
law 17620
subst 17619 1325 1327 2833 17621
mp 17616 17617 17622
intro 17623
mp 8556 17615 17624
intro 17625
mp 8568 2833 17626
intro 17627
gen 17628
mp 1330 2833 17629
intro 17630
dne 17631
mp 8559 2833 17632
intro 17633
gen 17634
mp 1333 2833 17635
intro 17636
dne 17637
intro 17638
gen 17639
gen 17640
gen 17641
mp 1347 17614 17642
intro 17643
+ 127 161
= 1326 17645
imp 17646 89
all 17647
imp 17648 89
= 1326 161
imp 17650 89
all 17651
imp 17652 89
= 1413 6168
imp 17654 89
all 17655
imp 17656 89
imp 17657 7263
imp 7780 17658
= 1570 18
imp 17660 89
all 17661
imp 17662 89
imp 17663 7141
imp 16488 17664
all 17665
spec 1306 127 2833
spec 17666 17 17667
spec 17659 163 17668
= 163 163
spec 17651 5 2833
refl 163
law 17672
mp 17670 17671 17673
intro 17674
mp 17653 17669 17675
= 268 1308
spec 17647 1 2833
= 1324 1
= 1 17645
refl 1308
law 17681
subst 17680 1308 1309 2833 17682
+ 0 1324
= 1 17684
= 17684 1
+ 0 921
spec 3 921 2833
= 17684 2
refl 1309
law 17690
subst 17689 268 921 8123 17691
subst 17686 17687 921 17688 17692
subst 17685 1309 921 17693 17691
subst 17679 921 1309 17694 8123
subst 17679 1309 1308 17683 17695
mp 17677 17678 17696
intro 17697
mp 17649 17676 17698
mp 1768 2833 17699
intro 17700
gen 17701
mp 1312 2833 17702
intro 17703
dne 17704
mp 272 2833 17705
intro 17706
gen 17707
mp 1315 2833 17708
intro 17709
dne 17710
intro 17711
gen 17712
gen 17713
mp 1323 17644 17714
intro 17715
= 268 16267
imp 17717 89
all 17718
imp 17719 89
= 1326 18
imp 17721 89
all 17722
imp 17723 89
imp 17724 7774
imp 7372 17725
= 1413 18
imp 17727 89
all 17728
imp 17729 89
imp 17730 7780
imp 7346 17731
all 17732
spec 1301 17 2833
spec 17733 1 17734
spec 17726 5 17735
mp 1297 17736 2833
subst 7774 8 13 4518 2833
mp 17720 17737 17738
intro 17739
intro 17740
gen 17741
gen 17742
gen 17743
mp 1307 17716 17744
intro 17745
+ 5447 1
= 17747 142
imp 17748 89
all 17749
imp 17750 89
subst 1204 17 0 2833 3017
spec 102 142 2833
subst 16488 0 17 17752 17753
intro 17754
= 128 0
imp 17756 89
all 17757
imp 17758 89
spec 1288 17 2833
+ 0 142
= 16360 17761
imp 17762 89
all 17763
imp 17764 89
+ 0 5
= 6169 17766
imp 17767 89
all 17768
imp 17769 89
= 143 0
imp 17771 89
all 17772
imp 17773 89
imp 17770 17774
+ 505 1
= 17776 18
imp 17777 89
all 17778
imp 17779 89
imp 17780 16958
all 17781
spec 181 17 2833
spec 17782 0 17783
spec 17775 127 17784
= 17747 17761
imp 17786 89
all 17787
imp 17788 89
= 16360 5447
imp 17790 89
all 17791
imp 17792 89
+ 394 142
= 16374 17794
imp 17795 89
all 17796
imp 17797 89
+ 17794 1
= 17799 5
imp 17800 89
all 17801
imp 17802 89
imp 17803 16386
imp 17798 17804
+ 0 127
spec 16401 1444 16402
spec 17805 17806 17807
= 1412 1444
= 16359 1
imp 17810 16386
spec 125 1412 2833
spec 17811 1444 17812
= 1 5447
spec 6413 17 6414
refl 1444
law 17816
subst 17814 1444 1412 17815 17817
mp 17809 17813 17818
mp 17793 17808 17819
= 143 17761
imp 17821 89
all 17822
imp 17823 89
= 17799 394
imp 17825 89
all 17826
imp 17827 89
imp 3917 17803
imp 17828 17829
+ 542 394
+ 17831 1
= 17832 17
imp 17833 89
all 17834
imp 17835 89
= 17832 5
imp 17837 89
all 17838
imp 17839 89
imp 123 17840
imp 17836 17841
all 17842
spec 140 1444 2833
spec 17843 127 17844
spec 17830 17806 17845
mp 17751 17846 2833
= 127 17806
imp 3922 3917
spec 125 127 2833
spec 17849 17806 17850
= 1 17761
spec 3 127 2833
refl 17806
law 17854
subst 17852 17806 127 17853 17855
mp 17848 17851 17856
mp 17824 17847 17857
mp 17789 17820 17858
mp 17765 17785 17859
mp 17759 17760 17860
mp 1170 17755 17861
intro 17862
= 15116 142
imp 17864 89
all 17865
imp 17866 89
= 17747 1410
imp 17868 89
all 17869
imp 17870 89
= 17799 7411
imp 17872 89
all 17873
imp 17874 89
+ 7411 1
= 17876 5
imp 17877 89
all 17878
imp 17879 89
imp 17880 17803
imp 17875 17881
spec 17843 1326 17844
spec 17882 127 17883
= 1444 1326
= 5447 1
imp 17886 17803
spec 125 1444 2833
spec 17887 1326 17888
= 1 1410
refl 1326
law 17891
subst 17890 1326 1444 2833 17892
mp 17885 17889 17893
mp 17871 17884 17894
= 17083 142
imp 17896 89
all 17897
imp 17898 89
= 15116 6662
imp 17900 89
all 17901
imp 17902 89
= 17876 15130
imp 17904 89
all 17905
imp 17906 89
+ 15130 1
= 17908 5
imp 17909 89
all 17910
imp 17911 89
imp 17912 17880
imp 17907 17913
+ 13102 1
= 17915 17
imp 17916 89
all 17917
imp 17918 89
= 17915 5
imp 17920 89
all 17921
imp 17922 89
imp 123 17923
imp 17919 17924
all 17925
spec 140 1326 2833
spec 17926 1324 17927
spec 17914 127 17928
= 6107 542
imp 17930 89
all 17931
imp 17932 89
= 17876 1568
imp 17934 89
all 17935
imp 17936 89
imp 123 17937
imp 17933 17938
= 11405 549
imp 17940 89
all 17941
imp 17942 89
+ 13270 1
= 17944 2799
imp 17945 89
all 17946
imp 17947 89
imp 123 17948
imp 17943 17949
all 17950
= 11414 127
imp 17952 89
all 17953
imp 17954 89
+ 15783 1
= 17956 163
imp 17957 89
all 17958
imp 17959 89
imp 123 17960
imp 17955 17961
all 17962
all 17963
spec 172 142 2833
spec 17964 142 17965
spec 17951 1 17966
spec 17939 5 17967
spec 107 142 2833
mp 16418 17968 17969
imp 302 294
spec 221 5 2833
spec 17971 1 17972
mp 215 17973 2833
mp 219 17970 17974
mp 17903 17929 17975
= 1324 127
= 6662 1
imp 17978 17912
spec 125 1324 2833
spec 17979 127 17980
mp 17977 17981 2833
mp 17899 17976 17982
mp 17867 17895 17983
mp 17751 17863 17984
mp 13384 2833 17985
intro 17986
= 1570 142
imp 17988 89
all 17989
imp 17990 89
spec 17989 1 2833
= 8552 5447
+ 1 1568
= 17994 6412
= 1568 142
imp 17995 17996
+ 1 13270
= 17998 13
= 13270 5
imp 17999 18000
all 18001
spec 46 1413 2833
spec 18002 127 18003
spec 17997 142 18004
= 1569 1
+ 15130 1568
= 18007 1
* 542 150
= 18009 1
= 18009 1570
refl 6675
law 18012
subst 18011 25 5 2833 18013
subst 18010 1410 5447 2833 18014
= 1 18009
* 542 128
+ 15130 1570
= 18017 18018
* 549 8
+ 2799 2801
= 18020 18021
all 18022
spec 74 394 2833
spec 18023 17 18024
spec 18019 1 18025
subst 18016 6675 6676 18026 18013
subst 18008 6675 5447 18015 18027
= 1569 17994
= 1 15130
refl 6662
law 18031
subst 18030 6662 142 2833 18032
refl 8552
law 18034
subst 18029 142 6662 18033 18035
subst 18006 6676 5447 18028 18036
mp 17993 18005 18037
mp 13381 17992 18038
intro 18039
mp 17991 2833 18040
intro 18041
gen 18042
mp 122 2833 18043
intro 18044
dne 18045
mp 13384 2833 18046
intro 18047
mp 215 17987 18048
intro 18049
dne 18050
mp 13384 2833 18051
intro 18052
gen 18053
mp 6647 2833 18054
intro 18055
dne 18056
mp 7372 2833 18057
intro 18058
gen 18059
mp 271 2833 18060
intro 18061
dne 18062
intro 18063
intro 18064
gen 18065
gen 18066
gen 18067
mp 1302 17746 18068
intro 18069
spec 228 0 4428
mp 1287 18071 2833
mp 112 18072 16973
intro 18073
gen 18074
mp 1289 18070 18075
intro 18076
spec 11893 1 2833
subst 1223 5 1270 2833 6051
subst 4652 1270 5 18079 4674
mp 1275 18078 18080
intro 18081
mp 11895 2833 18082
intro 18083
gen 18084
mp 1273 2833 18085
intro 18086
dne 18087
intro 18088
mp 1279 2833 18089
spec 13840 1 2833
subst 14300 1253 5 2833 4672
subst 1368 1253 1270 4674 18092
mp 1271 18091 18093
intro 18094
mp 13842 2833 18095
intro 18096
gen 18097
mp 1277 2833 18098
intro 18099
dne 18100
intro 18101
mp 1280 18090 18102
intro 18103
gen 18104
mp 1284 18077 18105
intro 18106
spec 281 51 8318
mp 1262 2833 2833
intro 18109
intro 18110
mp 1264 2833 18111
intro 18112
dne 18113
spec 250 51 2833
mp 1248 18114 18115
mp 1252 2833 2833
intro 18117
intro 18118
mp 1260 18116 18119
intro 18120
dne 18121
mp 1252 18108 18122
mp 4427 4429 18123
mp 259 18124 16978
intro 18125
intro 18126
gen 18127
gen 18128
mp 1269 18107 18129
intro 18130
= 1156 142
imp 18132 89
imp 453 18133
imp 18134 89
imp 18135 89
all 18136
imp 18137 89
imp 18138 89
all 18139
imp 18140 89
imp 259 18141
spec 1168 5 2833
spec 18142 1 18143
mp 259 18144 16978
imp 1217 89
all 18146
imp 18147 89
imp 17079 89
all 18149
imp 18150 89
spec 18149 1 2833
imp 1181 17079
imp 1366 17106
all 18154
imp 17200 17133
all 18156
all 18157
spec 1221 127 2833
spec 18158 17 18159
spec 18155 5 18160
spec 18153 1 18161
mp 1160 18162 2833
mp 1217 18152 18163
intro 18164
mp 18151 2833 18165
intro 18166
gen 18167
mp 1162 2833 18168
intro 18169
dne 18170
mp 18148 2833 18171
intro 18172
gen 18173
mp 1165 18145 18174
intro 18175
dne 18176
mp 1239 2833 18177
intro 18178
= 5 5
imp 206 18180
+ 59 17
= 18182 17
imp 18183 89
all 18184
imp 18185 89
imp 18186 89
imp 201 18187
imp 18188 89
imp 259 18189
imp 18190 89
imp 18181 18191
imp 18192 89
spec 1237 5 2833
intro 6051
mp 18181 2833 18195
spec 14409 1 14410
mp 259 18197 2833
mp 4122 18198 13610
intro 18199
dne 18200
intro 18201
mp 18190 18196 18202
intro 18203
mp 18193 18194 18204
intro 18205
mp 1239 2833 18206
intro 18207
mp 207 18179 18208
intro 18209
dne 18210
gen 18211
gen 18212
mp 1241 18131 18213
intro 18214
spec 14409 17 14410
= 246 183
imp 18217 89
all 18218
imp 18219 89
imp 201 259
imp 18220 18221
spec 14672 208 14673
spec 18222 17 18223
spec 14676 1 14677
mp 112 18225 16973
mp 250 18224 18226
mp 1159 2833 8362
intro 18228
dne 18229
mp 453 18227 18230
mp 523 18216 18231
mp 8346 18232 17752
intro 18233
dne 18234
intro 18235
mp 1205 2833 18236
mp 453 2833 18230
spec 1208 5 2833
mp 1159 2833 17215
intro 18240
dne 18241
mp 1157 18239 18242
intro 18243
mp 1210 18238 18244
intro 18245
intro 18246
mp 1214 18237 18247
intro 18248
intro 18249
gen 18250
gen 18251
gen 18252
gen 18253
mp 1222 18215 18254
intro 18255
imp 17018 89
imp 1366 89
all 18258
imp 18259 89
imp 389 18260
imp 18261 89
imp 14766 18262
imp 18263 89
imp 18264 89
all 18265
imp 18266 89
spec 18265 5 2833
imp 1181 17190
imp 1366 17094
all 18270
imp 17200 17120
all 18272
all 18273
spec 1192 127 2833
spec 18274 17 18275
spec 18271 5 18276
spec 18269 1 18277
mp 1160 18278 2833
mp 1188 18268 18279
intro 18280
mp 18267 2833 18281
intro 18282
gen 18283
mp 1162 2833 18284
intro 18285
dne 18286
mp 18257 2833 18287
intro 18288
gen 18289
mp 1165 18145 18290
intro 18291
dne 18292
mp 1201 2833 18293
intro 18294
imp 206 15006
+ 15058 1
= 18297 17
imp 18298 89
imp 409 18299
imp 18300 89
imp 18301 89
all 18302
imp 18303 89
imp 259 18304
imp 18305 89
imp 18296 18306
imp 18307 89
spec 1199 0 2833
mp 18296 2833 15055
mp 18305 18310 18202
intro 18311
mp 18308 18309 18312
intro 18313
mp 1201 2833 18314
intro 18315
mp 207 18295 18316
intro 18317
dne 18318
gen 18319
gen 18320
mp 1203 18256 18321
intro 18322
mp 1172 2833 18236
spec 1182 1 2833
mp 1160 18325 2833
intro 18326
intro 18327
mp 1185 18324 18328
intro 18329
intro 18330
gen 18331
gen 18332
gen 18333
gen 18334
mp 1193 18323 18335
intro 18336
spec 367 1 2833
mp 259 18338 2833
imp 17012 89
all 18340
imp 18341 89
imp 17024 89
all 18343
imp 18344 89
subst 1223 5 208 2833 6051
= 7 183
imp 18347 89
all 18348
imp 18349 89
+ 17433 5
= 18351 142
imp 18352 89
all 18353
imp 18354 89
imp 18355 89
imp 18350 18356
imp 18357 89
imp 18358 89
all 18359
spec 330 1 2833
spec 329 17 18361
+ 2989 1
= 18363 394
imp 18364 89
imp 8317 18365
imp 18366 89
imp 18367 89
all 18368
imp 18369 89
imp 18370 89
all 18371
imp 18372 89
= 7 593
imp 18374 89
all 18375
imp 18376 89
+ 598 1
= 18378 542
imp 18379 89
imp 18377 18380
imp 18381 89
imp 18382 89
all 18383
imp 18384 89
imp 18385 89
all 18386
imp 18387 89
spec 18386 1 2833
imp 616 18353
imp 18390 89
spec 18368 5 2833
mp 616 2833 2833
mp 18352 18393 2833
intro 18394
mp 18391 18392 18395
intro 18396
mp 18370 18389 18397
intro 18398
mp 18388 2833 18399
intro 18400
gen 18401
mp 18354 2833 18402
intro 18403
dne 18404
intro 18405
mp 18355 2833 2833
intro 18407
intro 18408
mp 18357 2833 18409
intro 18410
dne 18411
mp 18355 18406 18412
intro 18413
mp 18350 2833 2833
intro 18415
intro 18416
mp 18357 2833 18417
intro 18418
dne 18419
mp 18350 18414 18420
intro 18421
mp 18358 18422 2833
mp 18373 2833 18423
intro 18424
gen 18425
mp 18360 18362 18426
intro 18427
dne 18428
subst 18345 208 5 18346 18429
mp 18342 2833 18430
intro 18431
gen 18432
mp 211 18339 18433
intro 18434
dne 18435
intro 18436
gen 18437
gen 18438
mp 1169 18337 18439
intro 18440
= 2517 1129
imp 18442 89
all 18443
imp 18444 89
+ 1134 1775
= 17 18446
imp 18447 89
all 18448
imp 18449 89
imp 18450 89
imp 18445 18451
imp 18452 89
imp 18453 89
imp 11838 18454
imp 18455 89
imp 18456 89
imp 763 18457
imp 18458 89
imp 18459 89
all 18460
imp 18461 89
imp 18462 89
all 18463
imp 18464 89
imp 4443 18465
spec 1048 1 2833
spec 1047 51 18467
spec 18466 1 18468
spec 1115 1 2833
mp 1115 18469 18470
gen 18471
mp 1155 18441 18472
intro 18473
= 2517 1090
imp 18475 89
all 18476
imp 18477 89
+ 1095 1775
= 17 18479
imp 18480 89
all 18481
imp 18482 89
imp 18483 89
imp 18478 18484
imp 18485 89
imp 18486 89
imp 4432 18487
imp 18488 89
imp 18489 89
imp 763 18490
imp 18491 89
imp 18492 89
all 18493
imp 18494 89
imp 18495 89
all 18496
imp 18497 89
imp 814 18498
spec 1047 0 18467
spec 18499 51 18500
spec 1080 1 2833
mp 1080 18501 18502
subst 4443 55 1 4520 18503
gen 18504
mp 1116 18474 18505
intro 18506
= 51 756
imp 18508 89
all 18509
imp 18510 89
imp 18511 89
imp 754 18512
imp 18513 89
= 51 348
imp 18515 89
all 18516
imp 18517 89
imp 18518 89
imp 337 18519
imp 18520 89
s 7720
+ 18522 1
= 18523 773
imp 18524 89
all 18525
imp 18526 89
+ 778 7720
= 51 18528
imp 18529 89
all 18530
imp 18531 89
imp 18532 89
imp 18527 18533
imp 18534 89
imp 18521 18535
imp 767 18536
all 18537
all 18538
imp 18514 89
imp 18539 18540
imp 18541 89
imp 18542 89
imp 18514 18543
imp 18544 89
imp 18545 89
all 18546
imp 18547 89
spec 1078 51 2833
s 3124
= 748 18550
imp 18551 89
all 18552
imp 18553 89
* 1 18550
+ 18555 51
= 51 18556
imp 18557 89
all 18558
imp 18559 89
imp 18560 89
imp 18554 18561
imp 18562 89
* 183 51
s 18564
= 7 18565
imp 18566 89
all 18567
imp 18568 89
* 1 18565
+ 18570 5
= 51 18571
imp 18572 89
all 18573
imp 18574 89
imp 18575 89
imp 18569 18576
imp 18577 89
s 5061
+ 18579 1
* 771 51
s 18581
= 18580 18582
imp 18583 89
all 18584
imp 18585 89
* 1 18582
+ 18587 5061
= 51 18588
imp 18589 89
all 18590
imp 18591 89
imp 18592 89
imp 18586 18593
imp 18594 89
imp 18578 18595
imp 767 18596
all 18597
all 18598
imp 18563 89
imp 18599 18600
imp 18601 89
imp 18602 89
imp 18563 18603
imp 18604 89
spec 18546 51 2833
= 13436 18550
spec 18552 0 2833
= 1 18550
= 18550 1
= 18550 208
refl 18550
law 18612
subst 18611 3124 51 3129 18613
subst 18610 747 3021 3102 18614
subst 18609 18550 3021 18615 18613
subst 13439 3021 18550 18616 13444
mp 18607 18608 18617
intro 18618
mp 18554 2833 18619
* 0 18550
+ 18621 51
= 51 18622
spec 18558 0 2833
= 1 18622
= 18622 1
+ 0 51
spec 3 51 2833
= 18622 4689
= 18621 1
* 0 3021
spec 49 3021 2833
= 18621 48
refl 18621
law 18634
subst 18633 18550 3021 18615 18635
subst 18630 18631 0 18632 18636
refl 18622
law 18638
subst 18629 18621 0 18637 18639
subst 18626 18627 51 18628 18640
subst 18625 18622 51 18641 18639
mp 18623 18624 18642
intro 18643
mp 18560 18620 18644
intro 18645
mp 18563 2833 18646
mp 18599 2833 10746
mp 18563 18648 18646
intro 18649
mp 18602 18647 18650
intro 18651
mp 18605 18606 18652
intro 18653
mp 18548 18549 18654
intro 18655
gen 18656
mp 1081 18507 18657
intro 18658
imp 2125 890
all 18660
all 18661
+ 5190 1
= 18663 2131
imp 18664 89
all 18665
imp 18666 89
+ 2136 5123
= 17 18668
imp 18669 89
all 18670
imp 18671 89
imp 18672 89
imp 18667 18673
imp 18674 89
imp 18675 89
imp 18662 18676
imp 18677 89
imp 18678 89
imp 763 18679
imp 18680 89
imp 18681 89
all 18682
imp 18683 89
imp 18684 89
all 18685
imp 18686 89
imp 5864 4826
all 18688
all 18689
s 2508
+ 18691 1
= 18692 5870
imp 18693 89
all 18694
imp 18695 89
+ 5875 2508
= 17 18697
imp 18698 89
all 18699
imp 18700 89
imp 18701 89
imp 18696 18702
imp 18703 89
imp 18704 89
imp 18690 18705
imp 18706 89
imp 18707 89
imp 763 18708
imp 18709 89
imp 18710 89
all 18711
imp 18712 89
imp 18713 89
all 18714
imp 18715 89
imp 18704 9383
imp 18717 89
imp 18718 89
all 18719
imp 18720 89
imp 18721 89
all 18722
spec 9403 2303 9428
* 5 2911
s 18725
+ 18726 1
= 18727 773
imp 18728 89
all 18729
imp 18730 89
+ 778 18725
= 142 18732
imp 18733 89
all 18734
imp 18735 89
imp 18736 89
imp 18731 18737
imp 18738 89
imp 355 18739
imp 5939 18740
all 18741
all 18742
s 5114
+ 18744 1
= 18745 5945
imp 18746 89
all 18747
imp 18748 89
+ 5950 5114
= 17 18750
imp 18751 89
all 18752
imp 18753 89
imp 18754 89
imp 18749 18755
imp 18756 89
imp 18757 89
imp 18743 18758
imp 18759 89
imp 18760 89
imp 763 18761
imp 18762 89
imp 18763 89
all 18764
imp 18765 89
imp 18766 89
all 18767
imp 18768 89
* 5 5299
s 18770
+ 18771 1
= 18772 773
imp 18773 89
all 18774
imp 18775 89
+ 778 18770
= 142 18777
imp 18778 89
all 18779
imp 18780 89
imp 18781 89
imp 18776 18782
imp 18783 89
imp 355 18784
imp 9459 18785
all 18786
all 18787
* 549 969
s 18789
+ 18790 1
= 18791 9466
imp 18792 89
all 18793
imp 18794 89
+ 9471 18789
= 17 18796
imp 18797 89
all 18798
imp 18799 89
imp 18800 89
imp 18795 18801
imp 18802 89
imp 18803 89
imp 18788 18804
imp 18805 89
imp 18806 89
imp 763 18807
imp 18808 89
imp 18809 89
all 18810
imp 18811 89
imp 18812 89
all 18813
imp 18814 89
= 127 756
imp 18816 89
all 18817
imp 18818 89
imp 18819 89
imp 754 18820
imp 18821 89
= 394 18732
imp 18823 89
all 18824
imp 18825 89
imp 18826 89
imp 18731 18827
imp 18828 89
imp 9525 18829
imp 5939 18830
all 18831
all 18832
= 127 18750
imp 18834 89
all 18835
imp 18836 89
imp 18837 89
imp 18749 18838
imp 18839 89
imp 18840 89
imp 18833 18841
imp 18842 89
imp 18843 89
imp 18822 18844
imp 18845 89
imp 18846 89
all 18847
imp 18848 89
spec 18813 5 2833
spec 18847 1 2833
= 748 9567
imp 18852 89
all 18853
imp 18854 89
+ 9572 51
= 142 18856
imp 18857 89
all 18858
imp 18859 89
imp 18860 89
imp 18855 18861
imp 18862 89
spec 9619 51 9620
mp 9584 18864 9622
mp 18863 18865 2833
mp 763 2833 18866
= 4813 9629
imp 18868 89
all 18869
imp 18870 89
+ 9634 4811
= 542 18872
imp 18873 89
all 18874
imp 18875 89
imp 18876 89
imp 18871 18877
imp 18878 89
spec 9683 15837 9687
mp 9647 18880 9696
= 18727 9653
imp 18882 89
all 18883
imp 18884 89
+ 9658 18725
= 549 18886
imp 18887 89
all 18888
imp 18889 89
imp 18890 89
imp 18885 18891
imp 18892 89
imp 9732 18893
imp 9717 18894
= 18772 9760
imp 18896 89
all 18897
imp 18898 89
+ 9765 18770
= 720 18900
imp 18901 89
all 18902
imp 18903 89
imp 18904 89
imp 18899 18905
imp 18906 89
imp 729 18907
imp 9758 18908
all 18909
spec 18910 5 2833
spec 18895 1 18911
mp 2708 18912 2833
mp 9378 18913 9966
mp 18879 18881 18914
intro 18915
mp 2708 18916 10009
mp 4825 2833 18917
intro 18918
* 17 2911
s 18920
+ 18921 1
= 18922 10016
imp 18923 89
all 18924
imp 18925 89
+ 10021 18920
= 394 18927
imp 18928 89
all 18929
imp 18930 89
imp 18931 89
imp 18926 18932
imp 18933 89
= 18727 10054
imp 18935 89
all 18936
imp 18937 89
+ 10059 18725
= 394 18939
imp 18940 89
all 18941
imp 18942 89
imp 18943 89
imp 18938 18944
imp 18945 89
subst 18946 542 1 10276 2833
subst 18934 549 5 10048 18947
mp 4825 2833 18948
intro 18949
mp 9627 18919 18950
intro 18951
dne 18952
intro 18953
intro 18954
gen 18955
gen 18956
mp 18690 2833 18957
mp 18704 18958 2833
intro 18959
mp 18707 18867 18960
intro 18961
mp 18710 18851 18962
intro 18963
mp 18849 18850 18964
intro 18965
intro 18966
mp 18717 2833 10309
intro 18968
dne 18969
mp 9382 18967 18970
intro 18971
mp 18704 2833 2833
intro 18973
intro 18974
mp 18717 2833 18975
intro 18976
dne 18977
mp 18704 18972 18978
intro 18979
mp 18718 18980 2833
mp 18815 2833 18981
intro 18982
gen 18983
mp 18720 2833 18984
intro 18985
dne 18986
mp 18769 2833 18987
intro 18988
gen 18989
mp 18723 18724 18990
intro 18991
dne 18992
intro 18993
mp 1008 2833 10339
intro 18995
dne 18996
mp 709 18994 18997
intro 18998
mp 1006 2833 2833
intro 19000
intro 19001
mp 1008 2833 19002
intro 19003
dne 19004
mp 1006 18999 19005
intro 19006
mp 1009 2833 2833
intro 19008
intro 19009
mp 1011 2833 19010
intro 19011
dne 19012
mp 1009 19007 19013
intro 19014
mp 763 2833 2833
intro 19016
intro 19017
mp 1011 2833 19018
intro 19019
dne 19020
mp 763 19015 19021
intro 19022
mp 1012 19023 2833
mp 18716 2833 19024
intro 19025
gen 19026
mp 1014 2833 19027
intro 19028
dne 19029
mp 18687 2833 19030
intro 19031
gen 19032
mp 1017 2833 19033
intro 19034
dne 19035
intro 19036
gen 19037
gen 19038
gen 19039
mp 1049 18659 19040
intro 19041
* 313 549
s 19043
= 7 19044
imp 19045 89
all 19046
imp 19047 89
* 1 19044
+ 19049 5
= 720 19050
imp 19051 89
all 19052
imp 19053 89
imp 19054 89
imp 19048 19055
imp 19056 89
imp 19057 89
all 19058
imp 978 89
all 19060
imp 19061 89
= 2911 348
imp 19063 89
all 19064
imp 19065 89
imp 19066 89
imp 337 19067
imp 19068 89
imp 19069 89
all 19070
imp 19071 89
all 19072
spec 365 542 2833
spec 19073 394 19074
spec 19062 5 19075
= 184 19044
imp 19077 89
all 19078
imp 19079 89
+ 19049 17
= 720 19081
imp 19082 89
all 19083
imp 19084 89
imp 19085 89
imp 19080 19086
imp 19087 89
* 591 720
s 19089
= 7 19090
imp 19091 89
all 19092
imp 19093 89
* 1 19090
+ 19095 5
= 969 19096
imp 19097 89
all 19098
imp 19099 89
imp 19100 89
imp 19094 19101
imp 19102 89
* 591 542
s 19104
= 184 19105
imp 19106 89
all 19107
imp 19108 89
* 1 19105
+ 19110 17
= 549 19111
imp 19112 89
all 19113
imp 19114 89
imp 19115 89
imp 19109 19116
imp 19117 89
= 7 19105
imp 19119 89
all 19120
imp 19121 89
+ 19110 5
= 549 19123
imp 19124 89
all 19125
imp 19126 89
imp 19127 89
imp 19122 19128
imp 19129 89
imp 19130 119
imp 19118 19131
s 4892
= 184 19133
imp 19134 89
all 19135
imp 19136 89
* 1 19133
+ 19138 17
= 720 19139
imp 19140 89
all 19141
imp 19142 89
imp 19143 89
imp 19137 19144
imp 19145 89
= 7 19133
imp 19147 89
all 19148
imp 19149 89
+ 19138 5
= 720 19151
imp 19152 89
all 19153
imp 19154 89
imp 19155 89
imp 19150 19156
imp 19157 89
imp 19158 119
imp 19146 19159
all 19160
* 313 720
s 19162
= 184 19163
imp 19164 89
all 19165
imp 19166 89
* 1 19163
+ 19168 17
= 969 19169
imp 19170 89
all 19171
imp 19172 89
imp 19173 89
imp 19167 19174
imp 19175 89
= 7 19163
imp 19177 89
all 19178
imp 19179 89
+ 19168 5
= 969 19181
imp 19182 89
all 19183
imp 19184 89
imp 19185 89
imp 19180 19186
imp 19187 89
imp 19188 119
imp 19176 19189
all 19190
all 19191
= 2911 492
imp 19193 89
all 19194
imp 19195 89
imp 19196 89
imp 490 19197
imp 19198 89
= 2911 647
imp 19200 89
all 19201
imp 19202 89
imp 19203 89
imp 646 19204
imp 19205 89
imp 19206 119
imp 19199 19207
all 19208
all 19209
all 19210
spec 660 394 2833
spec 19211 142 19212
spec 19192 17 19213
spec 19161 1 19214
spec 19132 5 19215
imp 19103 19130
imp 15101 19217
imp 713 9833
all 19219
spec 19220 17 2833
spec 19218 1 19221
mp 14799 19222 2833
mp 19057 19223 2833
mp 11330 19216 19224
mp 11539 19225 2833
subst 19103 1 5 19226 2833
mp 19088 2833 19227
intro 19228
gen 19229
mp 19059 19076 19230
intro 19231
dne 19232
intro 19233
intro 19234
intro 19235
gen 19236
gen 19237
gen 19238
gen 19239
gen 19240
gen 19241
gen 19242
mp 1003 19042 19243
intro 19244
imp 18662 5835
imp 19246 89
imp 19247 89
imp 763 19248
imp 19249 89
imp 19250 89
all 19251
imp 19252 89
imp 19253 89
all 19254
imp 19255 89
imp 18662 2145
imp 19257 89
imp 19258 89
imp 763 19259
imp 19260 89
imp 19261 89
all 19262
imp 19263 89
imp 19264 89
all 19265
imp 19266 89
imp 19267 119
imp 19256 19268
all 19269
all 19270
imp 960 19271
all 19272
imp 767 839
all 19274
all 19275
imp 19276 5572
imp 19277 89
imp 19278 89
imp 763 19279
imp 19280 89
imp 19281 89
all 19282
imp 19283 89
imp 19284 89
all 19285
imp 19286 89
imp 19276 803
imp 19288 89
imp 19289 89
imp 763 19290
imp 19291 89
imp 19292 89
all 19293
imp 19294 89
imp 19295 89
all 19296
imp 19297 89
imp 19298 119
imp 19287 19299
all 19300
all 19301
ind 960
imp 767 890
all 19304
all 19305
imp 19306 803
imp 19307 89
imp 19308 89
imp 763 19309
imp 19310 89
imp 19311 89
all 19312
imp 19313 89
imp 19314 89
all 19315
imp 19316 89
imp 19317 815
spec 817 17 2833
spec 19318 1 19319
mp 19298 19320 2833
subst 1243 1 51 19321 3642
spec 19318 5 19319
mp 19287 19323 2833
subst 1368 51 1 19322 19324
intro 19325
intro 19326
gen 19327
gen 19328
mp 19302 19303 19329
imp 2708 4826
all 19331
all 19332
imp 19333 2771
imp 19334 89
imp 19335 89
imp 763 19336
imp 19337 89
imp 19338 89
all 19339
imp 19340 89
imp 19341 89
all 19342
imp 19343 89
= 17 8021
imp 19345 89
imp 19344 19346
imp 19347 89
imp 19348 89
all 19349
imp 18690 5884
imp 19351 89
imp 19352 89
imp 763 19353
imp 19354 89
imp 19355 89
all 19356
imp 19357 89
imp 19358 89
all 19359
imp 19360 89
imp 2910 18740
all 19362
all 19363
imp 19364 2967
imp 19365 89
imp 19366 89
imp 763 19367
imp 19368 89
imp 19369 89
all 19370
imp 19371 89
imp 19372 89
all 19373
imp 19374 89
= 5 7151
imp 19376 89
imp 19375 19377
imp 19378 89
imp 19379 89
all 19380
imp 19381 89
imp 19361 19382
imp 823 18740
all 19384
all 19385
imp 19386 859
imp 19387 89
imp 19388 89
imp 763 19389
imp 19390 89
imp 19391 89
all 19392
imp 19393 89
imp 19394 89
all 19395
imp 19396 89
imp 874 18785
all 19398
all 19399
imp 19400 909
imp 19401 89
imp 19402 89
imp 763 19403
imp 19404 89
imp 19405 89
all 19406
imp 19407 89
imp 19408 89
all 19409
imp 19410 89
= 5 13137
imp 19412 89
imp 19411 19413
imp 19414 89
imp 19415 89
all 19416
imp 19417 89
imp 19397 19418
all 19419
spec 931 127 2833
spec 19420 17 19421
spec 19383 5 19422
mp 19256 19423 2833
= 17 7151
imp 19425 89
imp 19375 19426
imp 19427 89
imp 19428 89
all 19429
imp 18690 9096
imp 19431 89
imp 19432 89
imp 763 19433
imp 19434 89
imp 19435 89
all 19436
imp 19437 89
imp 19438 89
all 19439
imp 19440 89
imp 18743 5959
imp 19442 89
imp 19443 89
imp 763 19444
imp 19445 89
imp 19446 89
all 19447
imp 19448 89
imp 19449 89
all 19450
imp 19451 89
imp 9758 18785
all 19453
all 19454
imp 19455 10898
imp 19456 89
imp 19457 89
imp 763 19458
imp 19459 89
imp 19460 89
all 19461
imp 19462 89
imp 19463 89
all 19464
imp 19465 89
imp 19466 19413
imp 19467 89
imp 19468 89
all 19469
imp 19470 89
imp 19452 19471
imp 823 18785
all 19473
all 19474
imp 19475 859
imp 19476 89
imp 19477 89
imp 763 19478
imp 19479 89
imp 19480 89
all 19481
imp 19482 89
imp 19483 89
all 19484
imp 19485 89
* 5 5907
s 19487
+ 19488 1
= 19489 773
imp 19490 89
all 19491
imp 19492 89
+ 778 19487
= 142 19494
imp 19495 89
all 19496
imp 19497 89
imp 19498 89
imp 19493 19499
imp 19500 89
imp 355 19501
imp 874 19502
all 19503
all 19504
imp 19505 909
imp 19506 89
imp 19507 89
imp 763 19508
imp 19509 89
imp 19510 89
all 19511
imp 19512 89
imp 19513 89
all 19514
imp 19515 89
= 5 13130
imp 19517 89
imp 19516 19518
imp 19519 89
imp 19520 89
all 19521
imp 19522 89
imp 19486 19523
all 19524
spec 931 142 2833
spec 19525 127 19526
spec 19472 5 19527
mp 19441 19528 2833
= 13113 1
mp 19425 2833 2833
intro 19531
intro 19532
mp 19427 2833 19533
intro 19534
dne 19535
subst 1204 17 7151 19536 3017
= 13113 13137
imp 19364 2943
imp 19539 89
imp 19540 89
imp 763 19541
imp 19542 89
imp 19543 89
all 19544
imp 19545 89
imp 19546 89
all 19547
imp 19548 89
imp 19455 10971
imp 19550 89
imp 19551 89
imp 763 19552
imp 19553 89
imp 19554 89
all 19555
imp 19556 89
imp 19557 89
all 19558
imp 19559 89
imp 19466 1368
imp 19560 19561
imp 10988 19502
all 19563
all 19564
imp 19565 11007
imp 19566 89
imp 19567 89
imp 763 19568
imp 19569 89
imp 19570 89
all 19571
imp 19572 89
imp 19573 89
all 19574
imp 19575 89
imp 19565 11031
imp 19577 89
imp 19578 89
imp 763 19579
imp 19580 89
imp 19581 89
all 19582
imp 19583 89
imp 19584 89
all 19585
imp 19586 89
imp 19587 119
imp 19576 19588
all 19589
spec 19590 5 2833
spec 19562 1 19591
= 127 1050
imp 19593 89
imp 19549 19594
mp 19549 2833 2833
intro 19596
intro 19597
mp 19595 2833 19598
intro 19599
dne 19600
mp 19549 19592 19601
mp 19375 2833 2833
intro 19603
intro 19604
mp 19427 2833 19605
intro 19606
dne 19607
mp 19375 19602 19608
refl 1050
law 19610
subst 19538 5 1 19609 19611
subst 19530 7151 17 19537 19612
mp 19593 2833 2833
intro 19614
intro 19615
mp 19595 2833 19616
intro 19617
dne 19618
subst 3922 1050 17 19613 19619
mp 10950 2833 19620
intro 19621
gen 19622
mp 19430 19529 19623
intro 19624
dne 19625
mp 37 2833 19626
intro 19627
gen 19628
mp 19350 19424 19629
intro 19630
dne 19631
intro 19632
intro 19633
gen 19634
gen 19635
intro 19636
gen 19637
mp 19273 19330 19638
gen 19639
mp 962 19245 19640
intro 19641
imp 19350 89
= 127 7151
imp 19644 89
imp 19375 19645
imp 19646 89
imp 19647 89
all 19648
imp 19649 89
= 142 13137
imp 19651 89
imp 19466 19652
imp 19653 89
imp 19654 89
all 19655
imp 19656 89
spec 19655 1 2833
= 142 756
imp 19659 89
all 19660
imp 19661 89
imp 19662 89
imp 754 19663
imp 19664 89
= 542 4818
imp 19666 89
all 19667
imp 19668 89
imp 19669 89
imp 4817 19670
imp 19671 89
imp 11213 19672
imp 2708 19673
all 19674
all 19675
imp 19676 11249
imp 19677 89
imp 19678 89
imp 19665 19679
imp 19680 89
imp 19681 89
all 19682
imp 19683 89
spec 19373 17 2833
= 748 9604
imp 19686 89
all 19687
imp 19688 89
+ 9609 51
= 127 19690
imp 19691 89
all 19692
imp 19693 89
imp 19694 89
imp 19689 19695
imp 19696 89
= 877 11272
imp 19698 89
all 19699
imp 19700 89
+ 11277 875
= 394 19702
imp 19703 89
all 19704
imp 19705 89
imp 19706 89
imp 19701 19707
imp 19708 89
imp 993 19709
imp 874 19710
all 19711
all 19712
imp 19713 11179
imp 19714 89
imp 19715 89
imp 19697 19716
imp 19717 89
spec 19682 5 2833
mp 19697 2833 2833
= 4813 11334
imp 19721 89
all 19722
imp 19723 89
+ 11339 4811
= 542 19725
imp 19726 89
all 19727
imp 19728 89
imp 19729 89
imp 19724 19730
imp 19731 89
imp 11330 19732
imp 11317 19733
= 18727 11369
imp 19735 89
all 19736
imp 19737 89
+ 11374 18725
= 549 19739
imp 19740 89
all 19741
imp 19742 89
imp 19743 89
imp 19738 19744
imp 19745 89
imp 558 19746
imp 5939 19747
all 19748
spec 19749 5 2833
spec 19734 1 19750
mp 2125 19751 11425
mp 993 19752 2833
intro 19753
intro 19754
gen 19755
gen 19756
mp 19713 2833 19757
mp 11178 19758 2833
intro 19759
mp 19715 19720 19760
intro 19761
mp 19718 19719 19762
intro 19763
mp 19684 19685 19764
intro 19765
mp 19375 2833 19766
= 770 11443
imp 19768 89
all 19769
imp 19770 89
+ 11448 768
= 127 19772
imp 19773 89
all 19774
imp 19775 89
imp 19776 89
imp 19771 19777
imp 19778 89
spec 11497 7151 11566
mp 11468 19780 2833
= 826 11470
imp 19782 89
all 19783
imp 19784 89
+ 11475 824
= 142 19786
imp 19787 89
all 19788
imp 19789 89
imp 19790 89
imp 19785 19791
imp 19792 89
imp 11607 19793
imp 11592 19794
imp 2125 19710
all 19796
spec 19797 142 2833
spec 19795 1 19798
mp 11588 19799 11631
mp 11178 19800 2833
mp 19779 19781 19801
mp 19644 19767 19802
intro 19803
mp 19647 19658 19804
intro 19805
mp 19657 2833 19806
intro 19807
gen 19808
mp 11180 11187 19809
intro 19810
dne 19811
intro 19812
mp 860 2833 11670
intro 19814
dne 19815
mp 858 19813 19816
intro 19817
mp 842 2833 2833
intro 19819
intro 19820
mp 860 2833 19821
intro 19822
dne 19823
mp 842 19818 19824
intro 19825
mp 861 2833 2833
intro 19827
intro 19828
mp 863 2833 19829
intro 19830
dne 19831
mp 861 19826 19832
intro 19833
mp 863 2833 19018
intro 19835
dne 19836
mp 763 19834 19837
intro 19838
mp 864 19839 2833
mp 19650 2833 19840
intro 19841
gen 19842
mp 866 2833 19843
intro 19844
dne 19845
mp 19643 2833 19846
intro 19847
gen 19848
mp 869 2833 19849
intro 19850
dne 19851
intro 19852
gen 19853
gen 19854
gen 19855
mp 932 19642 19856
intro 19857
= 5 51
spec 11729 51 11779
mp 802 19860 2833
mp 763 19861 2833
intro 19862
mp 804 2833 11786
intro 19864
dne 19865
mp 802 19863 19866
intro 19867
mp 790 2833 2833
intro 19869
intro 19870
mp 804 2833 19871
intro 19872
dne 19873
mp 790 19868 19874
intro 19875
mp 805 2833 2833
intro 19877
intro 19878
mp 807 2833 19879
intro 19880
dne 19881
mp 805 19876 19882
intro 19883
mp 807 2833 19018
intro 19885
dne 19886
mp 763 19884 19887
intro 19888
mp 808 19889 2833
mp 4140 2833 19890
intro 19891
gen 19892
mp 810 2833 19893
intro 19894
dne 19895
mp 19859 2833 19896
intro 19897
gen 19898
mp 813 2833 19899
intro 19900
dne 19901
intro 19902
gen 19903
gen 19904
mp 818 19858 19905
intro 19906
imp 393 298
imp 259 19908
all 19909
= 16420 5
imp 19911 89
all 19912
imp 19913 89
imp 19914 89
imp 19910 19915
imp 19916 89
imp 19917 89
imp 259 19918
imp 19919 89
imp 19920 89
all 19921
+ 5265 1
= 19923 5
imp 19924 89
all 19925
imp 19926 89
imp 19927 89
imp 301 19928
imp 19929 89
imp 19930 89
imp 259 19931
imp 19932 89
imp 19933 89
all 19934
imp 19935 89
spec 311 128 2833
spec 19936 5 19937
imp 978 355
imp 874 19939
all 19940
all 19941
imp 19942 89
imp 944 19943
imp 19944 89
imp 19945 89
all 19946
imp 19947 89
imp 19948 89
all 19949
imp 19950 89
imp 729 680
imp 713 19952
all 19953
all 19954
imp 19955 89
all 19956
imp 3921 298
imp 259 19958
all 19959
imp 978 680
imp 874 19961
all 19962
all 19963
imp 19964 89
all 19965
imp 19966 89
imp 17406 19967
imp 19960 19968
imp 259 19969
= 11405 5
imp 19971 89
all 19972
imp 19973 89
imp 9832 680
imp 541 19975
all 19976
all 19977
imp 19978 89
all 19979
imp 19980 89
imp 19974 19981
imp 301 19982
imp 259 19983
all 19984
= 5299 551
imp 19986 89
all 19987
imp 19988 89
imp 19989 89
imp 548 19990
imp 19991 89
imp 19992 680
imp 541 19993
all 19994
all 19995
imp 19996 89
all 19997
imp 19998 89
imp 11418 19999
imp 301 20000
imp 259 20001
all 20002
all 20003
spec 693 142 2833
spec 20004 127 20005
spec 19985 17 20006
spec 19970 1 20007
mp 259 20008 2833
mp 19910 20009 2833
= 3913 16419
imp 20011 89
all 20012
imp 20013 89
= 6107 5265
imp 20015 89
all 20016
imp 20017 89
imp 19927 17406
imp 20018 20019
= 11405 17
imp 20021 89
all 20022
imp 20023 89
imp 123 19974
imp 20024 20025
all 20026
spec 140 142 2833
spec 20027 6168 20028
spec 20020 1 20029
= 6168 6168
spec 20012 5 2833
refl 6168
law 20033
mp 20031 20032 20034
intro 20035
mp 20014 20030 20036
mp 19914 20037 2833
mp 3917 20010 20038
imp 9832 355
imp 2708 20040
all 20041
all 20042
imp 20043 89
imp 2743 20044
imp 20045 89
imp 20046 89
all 20047
imp 20048 89
imp 20049 89
all 20050
imp 20051 89
* 593 127
s 20053
= 592 20054
imp 20055 89
all 20056
imp 20057 89
* 1 20054
+ 20059 142
= 5 20060
imp 20061 89
all 20062
imp 20063 89
imp 20064 89
imp 20058 20065
imp 20066 89
= 142 9371
imp 20068 89
all 20069
imp 20070 89
imp 20071 89
imp 9369 20072
imp 20073 89
= 127 9371
imp 20075 89
all 20076
imp 20077 89
imp 20078 89
imp 9369 20079
imp 20080 89
imp 20074 20081
imp 874 20082
all 20083
all 20084
imp 20085 89
imp 20067 20086
imp 20087 89
imp 20088 89
all 20089
imp 3921 446
imp 259 20091
all 20092
imp 17410 527
imp 259 20094
all 20095
* 819 142
s 20097
= 184 20098
imp 20099 89
all 20100
imp 20101 89
* 1 20098
+ 20103 17
= 5 20104
imp 20105 89
all 20106
imp 20107 89
imp 20108 89
imp 20102 20109
imp 20110 89
= 394 551
imp 20112 89
all 20113
imp 20114 89
imp 20115 89
imp 548 20116
imp 20117 89
imp 20118 565
imp 2708 20119
all 20120
all 20121
imp 20122 89
imp 20111 20123
imp 20124 89
imp 20125 89
all 20126
imp 20127 89
imp 294 20128
imp 20096 20129
imp 523 20130
imp 294 398
imp 259 20132
all 20133
= 5 11532
imp 20135 89
all 20136
imp 20137 89
imp 20138 89
imp 11531 20139
imp 20140 89
= 542 722
imp 20142 89
all 20143
imp 20144 89
imp 20145 89
imp 719 20146
imp 20147 89
= 127 722
imp 20149 89
all 20150
imp 20151 89
imp 20152 89
imp 719 20153
imp 20154 89
imp 20148 20155
imp 541 20156
all 20157
all 20158
imp 20159 89
imp 20141 20160
imp 20161 89
imp 20162 89
all 20163
imp 20164 89
imp 393 20165
imp 20134 20166
imp 389 20167
all 20168
spec 581 1 2833
spec 580 5 20170
spec 20169 127 20171
spec 20131 17 20172
mp 255 20173 2833
mp 20093 20174 2833
= 19923 17
imp 20176 89
all 20177
imp 20178 89
= 128 5265
imp 20180 89
all 20181
imp 20182 89
= 143 5268
imp 20184 89
all 20185
imp 20186 89
+ 5268 1
= 20188 5
imp 20189 89
all 20190
imp 20191 89
imp 20192 665
imp 20187 20193
spec 16961 16419 16962
spec 20194 5 20195
= 16307 16419
spec 20181 394 2833
spec 5072 394 5073
mp 20197 20198 20199
intro 20200
mp 20183 20196 20201
mp 20179 20202 2833
mp 132 20175 20203
= 3776 2929
imp 20205 89
all 20206
imp 20207 89
+ 2934 542
= 17 20209
imp 20210 89
all 20211
imp 20212 89
imp 20213 89
imp 20208 20214
imp 20215 89
imp 9855 355
imp 2910 20217
all 20218
all 20219
imp 20220 89
imp 20216 20221
imp 20222 89
imp 20223 89
all 20224
imp 20225 89
imp 20226 89
all 20227
imp 20228 89
spec 20227 1 2833
imp 978 20081
imp 874 20231
all 20232
all 20233
imp 20234 89
imp 20067 20235
imp 20236 89
spec 20047 17 2833
mp 20067 2833 2833
= 394 9725
imp 20240 89
all 20241
imp 20242 89
imp 20243 89
imp 9723 20244
imp 20245 89
= 142 9725
imp 20247 89
all 20248
imp 20249 89
imp 20250 89
imp 9723 20251
imp 20252 89
imp 20246 20253
imp 11413 20254
= 394 722
imp 20256 89
all 20257
imp 20258 89
imp 20259 89
imp 719 20260
imp 20261 89
imp 20148 20262
imp 2910 20263
all 20264
spec 20265 5 2833
spec 20255 1 20266
mp 874 20267 2833
* 313 969
s 20269
= 7 20270
imp 20271 89
all 20272
imp 20273 89
* 1 20270
+ 20275 5
= 2911 20276
imp 20277 89
all 20278
imp 20279 89
imp 20280 89
imp 20274 20281
imp 20282 89
imp 20283 20246
imp 11413 20284
imp 9855 20148
imp 2910 20286
all 20287
spec 20288 5 2833
spec 20285 1 20289
mp 874 20290 2833
mp 978 20291 2833
mp 20074 20268 20292
intro 20293
intro 20294
gen 20295
gen 20296
mp 20234 20239 20297
intro 20298
mp 20237 20238 20299
intro 20300
mp 20049 20230 20301
intro 20302
intro 20303
mp 20085 2833 2833
intro 20305
intro 20306
mp 20087 2833 20307
intro 20308
dne 20309
mp 20085 20304 20310
intro 20311
intro 20239
intro 20313
mp 20087 2833 20314
intro 20315
dne 20316
mp 20067 20312 20317
intro 20318
mp 20088 20319 2833
mp 20229 2833 20320
intro 20321
gen 20322
mp 20090 20204 20323
intro 20324
dne 20325
mp 20052 2833 20326
intro 20327
gen 20328
mp 19957 20039 20329
intro 20330
dne 20331
intro 20332
mp 19914 2833 2833
intro 20334
intro 20335
mp 19916 2833 20336
intro 20337
dne 20338
mp 19914 20333 20339
intro 20340
mp 19910 2833 2833
intro 20342
intro 20343
mp 19916 2833 20344
intro 20345
dne 20346
mp 19910 20341 20347
intro 20348
mp 19917 2833 2833
intro 20350
intro 20351
mp 19919 2833 20352
intro 20353
dne 20354
mp 19917 20349 20355
intro 20356
mp 19919 2833 4488
intro 20358
dne 20359
mp 259 20357 20360
intro 20361
mp 19920 20362 2833
mp 19951 2833 20363
intro 20364
gen 20365
mp 19922 19938 20366
intro 20367
dne 20368
gen 20369
gen 20370
gen 20371
gen 20372
mp 746 19907 20373
intro 20374
imp 729 20081
imp 2230 20376
all 20377
all 20378
imp 20379 89
all 20380
imp 20381 89
imp 294 20382
all 20383
spec 20383 5 2833
mp 8198 20385 8224
intro 20386
= 184 591
imp 20388 89
all 20389
imp 20390 89
imp 20391 20376
all 20392
all 20393
imp 20394 89
all 20395
imp 20396 89
imp 453 20397
imp 20383 20398
all 20399
imp 767 681
all 20401
all 20402
imp 20403 89
all 20404
imp 20405 89
imp 10716 20406
ind 20383
imp 9378 10557
imp 767 20409
all 20410
all 20411
spec 20404 0 2833
mp 20412 20413 10746
intro 20414
intro 20415
mp 20407 20408 20416
mp 294 2833 2833
= 184 593
imp 20419 89
all 20420
imp 20421 89
imp 978 565
imp 20422 20423
all 20424
all 20425
imp 20426 89
all 20427
imp 20428 89
imp 9732 89
all 20430
imp 729 89
all 20432
imp 20433 89
= 969 348
imp 20435 89
all 20436
imp 20437 89
imp 20438 89
imp 337 20439
imp 20440 89
imp 20441 89
all 20442
imp 20443 89
all 20444
spec 365 394 2833
spec 20445 142 20446
spec 20434 5 20447
imp 9832 20155
imp 823 20449
all 20450
all 20451
imp 20452 89
all 20453
imp 20454 89
= 184 5032
imp 20456 89
all 20457
imp 20458 89
* 1 5032
+ 20460 17
= 5 20461
imp 20462 89
all 20463
imp 20464 89
imp 20465 89
imp 20459 20466
imp 20467 89
imp 20262 20155
imp 713 20469
all 20470
all 20471
imp 20472 89
imp 20468 20473
imp 20474 89
imp 20475 89
all 20476
imp 3921 2037
imp 259 20478
all 20479
* 593 542
s 20481
= 184 20482
imp 20483 89
all 20484
imp 20485 89
* 1 20482
+ 20487 17
= 5 20488
imp 20489 89
all 20490
imp 20491 89
imp 20492 89
imp 20486 20493
imp 20494 89
= 542 971
imp 20496 89
all 20497
imp 20498 89
imp 20499 89
imp 968 20500
imp 20501 89
= 127 971
imp 20503 89
all 20504
imp 20505 89
imp 20506 89
imp 968 20507
imp 20508 89
imp 20502 20509
imp 874 20510
all 20511
all 20512
imp 20513 89
imp 20495 20514
imp 20515 89
imp 20516 89
all 20517
imp 20518 89
imp 3921 20519
imp 20480 20520
imp 1542 20521
imp 294 1861
imp 259 20523
all 20524
= 5 19081
imp 20526 89
all 20527
imp 20528 89
imp 20529 89
imp 19080 20530
imp 20531 89
= 549 9825
imp 20533 89
all 20534
imp 20535 89
imp 20536 89
imp 9823 20537
imp 20538 89
= 127 9825
imp 20540 89
all 20541
imp 20542 89
imp 20543 89
imp 9823 20544
imp 20545 89
imp 20539 20546
imp 541 20547
all 20548
all 20549
imp 20550 89
imp 20532 20551
imp 20552 89
imp 20553 89
all 20554
imp 20555 89
imp 17410 20556
imp 20525 20557
imp 8412 20558
all 20559
= 720 551
imp 20561 89
all 20562
imp 20563 89
imp 20564 89
imp 548 20565
imp 20566 89
imp 20567 565
imp 541 20568
all 20569
all 20570
imp 20571 89
imp 537 20572
imp 20573 89
imp 20574 89
all 20575
imp 20576 89
imp 294 20577
imp 530 20578
imp 523 20579
all 20580
all 20581
spec 581 5 2833
spec 20582 127 20583
spec 20560 17 20584
spec 20522 1 20585
mp 389 20586 2833
= 8 549
imp 20588 89
all 20589
imp 20590 89
imp 20591 2037
imp 259 20592
spec 20593 1 2833
mp 259 20594 2833
= 143 542
imp 20596 89
all 20597
imp 20598 89
imp 3917 123
imp 8304 20600
spec 140 1 2833
spec 139 127 20602
spec 20601 394 20603
mp 393 20604 2833
mp 20599 20605 2833
mp 17410 20595 20606
intro 20607
intro 20608
gen 20609
mp 401 20587 20610
= 11405 142
imp 20612 89
all 20613
imp 20614 89
imp 11418 123
imp 9995 20616
spec 139 542 20602
spec 20617 127 20618
* 591 549
s 20620
= 7 20621
imp 20622 89
all 20623
imp 20624 89
* 1 20621
+ 20626 5
= 720 20627
imp 20628 89
all 20629
imp 20630 89
imp 20631 89
imp 20625 20632
imp 20633 89
= 8 720
imp 20635 89
all 20636
imp 20637 89
imp 20634 20638
= 8 969
imp 20640 89
all 20641
imp 20642 89
imp 978 20643
all 20644
= 8 2911
imp 20646 89
all 20647
imp 20648 89
imp 19069 20649
all 20650
all 20651
spec 586 542 2833
spec 20652 394 20653
spec 20645 17 20654
spec 20639 1 20655
mp 9732 20656 2833
mp 20591 20619 20657
mp 20615 20658 2833
mp 393 20611 20659
imp 9855 20509
imp 2125 20661
all 20662
all 20663
imp 20664 89
all 20665
imp 20666 89
spec 20665 1 2833
imp 14828 89
= 695 549
imp 20670 89
all 20671
imp 20672 89
= 542 19181
imp 20674 89
all 20675
imp 20676 89
imp 20677 89
imp 19180 20678
imp 20679 89
= 142 19181
imp 20681 89
all 20682
imp 20683 89
imp 20684 89
imp 19180 20685
imp 20686 89
imp 20680 20687
imp 20673 20688
= 394 9825
imp 20690 89
all 20691
imp 20692 89
imp 20693 89
imp 9823 20694
imp 20695 89
imp 20539 20696
imp 2708 20697
all 20698
spec 20699 5 2833
spec 20689 1 20700
mp 713 20701 2833
* 313 2911
s 20703
= 7 20704
imp 20705 89
all 20706
imp 20707 89
* 1 20704
+ 20709 5
= 5299 20710
imp 20711 89
all 20712
imp 20713 89
imp 20714 89
imp 20708 20715
imp 20716 89
imp 20717 20680
imp 20673 20718
imp 9879 20539
imp 2708 20720
all 20721
spec 20722 5 2833
spec 20719 1 20723
mp 713 20724 2833
mp 9832 20725 2833
mp 20262 20702 20726
intro 20727
spec 9997 394 9998
spec 10004 394 10005
mp 823 20730 2833
mp 8309 20729 20731
mp 20669 20732 2833
mp 713 20728 20733
mp 20155 2833 20734
intro 20735
* 6 720
s 20737
= 184 20738
imp 20739 89
all 20740
imp 20741 89
* 1 20738
+ 20743 17
= 142 20744
imp 20745 89
all 20746
imp 20747 89
imp 20748 89
imp 20742 20749
imp 20750 89
subst 1223 5 394 2833 6051
* 819 969
s 20753
= 7 20754
imp 20755 89
all 20756
imp 20757 89
* 1 20754
+ 20759 5
= 2911 20760
imp 20761 89
all 20762
imp 20763 89
imp 20764 89
imp 20758 20765
imp 20766 89
* 2121 720
s 20768
= 7 20769
imp 20770 89
all 20771
imp 20772 89
* 1 20769
+ 20774 5
= 142 20775
imp 20776 89
all 20777
imp 20778 89
imp 20779 89
imp 20773 20780
imp 20781 89
= 592 20754
imp 20783 89
all 20784
imp 20785 89
+ 20759 142
= 2911 20787
imp 20788 89
all 20789
imp 20790 89
imp 20791 89
imp 20786 20792
imp 20793 89
* 2121 2911
s 20795
= 2728 20796
imp 20797 89
all 20798
imp 20799 89
* 1 20796
+ 20801 394
= 5299 20802
imp 20803 89
all 20804
imp 20805 89
imp 20806 89
imp 20800 20807
imp 20808 89
= 7 20796
imp 20810 89
all 20811
imp 20812 89
+ 20801 5
= 5299 20814
imp 20815 89
all 20816
imp 20817 89
imp 20818 89
imp 20813 20819
imp 20820 89
imp 20821 3922
imp 20809 20822
* 5776 5299
s 20824
= 184 20825
imp 20826 89
all 20827
imp 20828 89
* 1 20825
+ 20830 17
= 5907 20831
imp 20832 89
all 20833
imp 20834 89
imp 20835 89
imp 20829 20836
imp 20837 89
= 7 20825
imp 20839 89
all 20840
imp 20841 89
+ 20830 5
= 5907 20843
imp 20844 89
all 20845
imp 20846 89
imp 20847 89
imp 20842 20848
imp 20849 89
imp 20850 119
imp 20838 20851
all 20852
* 313 5907
s 20854
= 184 20855
imp 20856 89
all 20857
imp 20858 89
* 1 20855
+ 20860 17
= 5983 20861
imp 20862 89
all 20863
imp 20864 89
imp 20865 89
imp 20859 20866
imp 20867 89
= 7 20855
imp 20869 89
all 20870
imp 20871 89
+ 20860 5
= 5983 20873
imp 20874 89
all 20875
imp 20876 89
imp 20877 89
imp 20872 20878
imp 20879 89
imp 20880 119
imp 20868 20881
all 20882
all 20883
= 9930 492
imp 20885 89
all 20886
imp 20887 89
imp 20888 89
imp 490 20889
imp 20890 89
= 9930 647
imp 20892 89
all 20893
imp 20894 89
imp 20895 89
imp 646 20896
imp 20897 89
imp 20898 119
imp 20891 20899
all 20900
all 20901
all 20902
spec 660 969 2833
spec 20903 720 20904
spec 20884 394 20905
spec 20853 127 20906
spec 20823 1 20907
mp 20794 20908 2833
mp 20767 20909 2833
subst 20782 127 1 20910 2833
intro 20911
* 6 2911
s 20913
= 184 20914
imp 20915 89
all 20916
imp 20917 89
* 1 20914
+ 20919 17
= 5299 20920
imp 20921 89
all 20922
imp 20923 89
imp 20924 89
imp 20918 20925
imp 20926 89
refl 394
law 20928
subst 17121 394 5 20752 20929
subst 20927 5 394 20930 2833
mp 20767 20912 20931
subst 20751 394 5 20752 20932
mp 20155 2833 20933
intro 20934
mp 20669 20736 20935
intro 20936
dne 20937
intro 20938
intro 20939
gen 20940
gen 20941
mp 20452 20668 20942
intro 20943
intro 20944
mp 20472 2833 2833
intro 20946
intro 20947
mp 20474 2833 20948
intro 20949
dne 20950
mp 20472 20945 20951
intro 20952
mp 20468 2833 2833
intro 20954
intro 20955
mp 20474 2833 20956
intro 20957
dne 20958
mp 20468 20953 20959
intro 20960
mp 20475 20961 2833
mp 20667 2833 20962
intro 20963
gen 20964
mp 20477 20660 20965
intro 20966
dne 20967
mp 20455 2833 20968
intro 20969
gen 20970
mp 20431 20448 20971
intro 20972
dne 20973
mp 20429 2833 20974
intro 20975
gen 20976
mp 20381 20418 20977
intro 20978
dne 20979
intro 20980
imp 201 123
imp 16339 20982
spec 139 208 20602
spec 20983 17 20984
spec 117 1 2833
mp 117 20985 20986
mp 453 20987 2833
mp 294 20981 20988
intro 20989
intro 20990
gen 20991
mp 20400 20417 20992
mp 20384 20387 20993
intro 20994
intro 20995
intro 20996
gen 20997
gen 20998
gen 20999
gen 21000
mp 694 20375 21001
intro 21002
+ 500 5
= 21004 394
imp 21005 89
all 21006
imp 21007 89
imp 21008 89
imp 646 21009
imp 21010 89
+ 500 17
= 21012 394
imp 21013 89
all 21014
imp 21015 89
imp 21016 89
imp 490 21017
imp 21018 89
= 695 5032
imp 21020 89
all 21021
imp 21022 89
* 5032 1
+ 21024 127
= 21025 542
imp 21026 89
all 21027
imp 21028 89
imp 21029 89
imp 21023 21030
imp 21031 89
= 7 5032
imp 21033 89
all 21034
imp 21035 89
+ 21024 5
= 21037 542
imp 21038 89
all 21039
imp 21040 89
imp 21041 89
imp 21036 21042
imp 21043 89
imp 21044 1368
imp 21032 21045
* 20482 1
+ 21047 17
= 21048 549
imp 21049 89
all 21050
imp 21051 89
imp 21052 89
imp 20486 21053
imp 21054 89
= 7 20482
imp 21056 89
all 21057
imp 21058 89
+ 21047 5
= 21060 549
imp 21061 89
all 21062
imp 21063 89
imp 21064 89
imp 21059 21065
imp 21066 89
imp 21067 119
imp 21055 21068
all 21069
= 617 720
imp 21071 89
all 21072
imp 21073 89
imp 21074 89
imp 616 21075
imp 21076 89
= 319 720
imp 21078 89
all 21079
imp 21080 89
imp 21081 89
imp 317 21082
imp 21083 89
imp 21084 119
imp 21077 21085
all 21086
all 21087
spec 636 142 2833
spec 21088 332 21089
spec 21070 5 21090
spec 21046 1 21091
+ 20460 5
= 542 21093
imp 21094 89
all 21095
imp 21096 89
imp 21097 89
imp 21036 21098
imp 21099 89
imp 21100 21044
* 544 1
+ 21102 5
= 21103 549
imp 21104 89
all 21105
imp 21106 89
imp 21107 89
imp 548 21108
imp 21109 89
imp 558 21110
all 21111
= 720 348
imp 21113 89
all 21114
imp 21115 89
imp 21116 89
imp 337 21117
imp 21118 89
= 339 720
imp 21120 89
all 21121
imp 21122 89
imp 21123 89
imp 337 21124
imp 21125 89
imp 21119 21126
all 21127
all 21128
spec 641 142 2833
spec 21129 127 21130
spec 21112 17 21131
spec 21101 5 21132
mp 499 21133 2833
mp 21019 21092 21134
spec 21101 1 21132
mp 654 21136 2833
mp 21011 21135 21137
intro 21138
intro 21139
gen 21140
gen 21141
gen 21142
gen 21143
gen 21144
mp 661 21003 21145
intro 21146
mp 337 2833 2833
intro 21148
intro 21149
mp 354 2833 21150
intro 21151
dne 21152
mp 337 2833 21153
mp 352 2833 2833
intro 21155
intro 21156
mp 354 2833 21157
intro 21158
dne 21159
spec 21014 1 2833
* 458 5
+ 21162 17
= 21163 1
subst 13771 142 348 2833 17535
= 21163 42
= 500 491
spec 66 333 2833
spec 21167 1 21168
refl 339
law 21170
subst 21166 338 347 21169 21171
subst 21164 348 142 21165 21172
mp 340 21161 21173
intro 21174
mp 21016 2833 21175
intro 21176
gen 21177
mp 351 21160 21178
intro 21179
dne 21180
mp 343 21154 21181
intro 21182
intro 21183
gen 21184
gen 21185
gen 21186
gen 21187
mp 642 21147 21188
intro 21189
imp 603 89
all 21191
+ 598 17
= 599 21193
= 6412 5071
= 142 127
imp 21195 21196
spec 17528 17 17529
spec 21197 598 21198
+ 11164 142
= 21200 1
= 542 1
* 593 1
+ 21203 127
+ 11164 127
= 21204 21205
= 695 593
imp 21207 89
all 21208
imp 21209 89
= 592 819
imp 21211 89
all 21212
imp 21213 89
+ 894 127
= 21215 542
+ 21203 142
= 21217 542
imp 21218 219
imp 21216 21219
imp 21214 21220
= 2728 2121
imp 21222 89
all 21223
imp 21224 89
+ 2729 142
= 21226 549
* 819 1
+ 21228 394
= 21229 549
imp 21230 219
imp 21227 21231
imp 21225 21232
all 21233
= 3776 5776
imp 21235 89
all 21236
imp 21237 89
+ 2928 394
= 21239 720
* 2121 1
+ 21241 17
= 21242 720
imp 21243 219
imp 21240 21244
imp 21238 21245
all 21246
all 21247
= 592 5935
imp 21249 89
all 21250
imp 21251 89
+ 10883 127
= 21253 969
* 5776 1
+ 21255 17
= 21256 969
imp 21257 219
imp 21254 21258
imp 21252 21259
all 21260
all 21261
all 21262
all 17459
spec 611 394 2833
spec 21264 142 21265
spec 21263 17 21266
spec 21248 127 21267
spec 21234 1 21268
spec 21221 5 21269
mp 21210 21270 2833
mp 603 21271 2833
mp 600 21272 2833
mp 123 13577 21273
= 2728 819
imp 21275 89
all 21276
imp 21277 89
= 21200 542
= 21204 542
imp 21280 294
imp 21279 21281
imp 21278 21282
= 3776 2121
imp 21284 89
all 21285
imp 21286 89
+ 2729 394
= 21288 549
+ 21228 142
= 21290 549
imp 21291 219
imp 21289 21292
imp 21287 21293
all 21294
= 10101 5776
imp 21296 89
all 21297
imp 21298 89
+ 2928 542
= 21300 720
imp 21301 21244
imp 21299 21302
all 21303
all 21304
spec 21263 127 21266
spec 21305 17 21306
spec 21295 5 21307
spec 21283 1 21308
mp 597 21309 2833
mp 600 21310 2833
mp 603 21311 2833
mp 219 21274 21312
subst 1223 5 1 21313 6051
subst 1243 1 5 21314 3642
refl 21193
law 21316
subst 21206 5 1 21315 21317
= 1 21215
refl 602
law 21320
subst 21319 602 394 2833 21321
subst 21202 602 21193 21318 21322
subst 21201 394 21193 21323 2833
mp 21194 21199 21324
mp 10950 2833 21325
intro 21326
gen 21327
mp 21192 2833 21328
intro 21329
dne 21330
mp 37 2833 21331
intro 21332
gen 21333
mp 620 2833 21334
intro 21335
dne 21336
intro 21337
mp 628 2833 2833
intro 21339
intro 21340
mp 630 2833 21341
intro 21342
dne 21343
mp 628 21338 21344
intro 21345
mp 317 2833 2833
intro 21347
intro 21348
mp 630 2833 21349
intro 21350
dne 21351
mp 317 21346 21352
intro 21353
mp 631 21354 2833
intro 21355
mp 621 2833 2833
intro 21357
intro 21358
mp 623 2833 21359
intro 21360
dne 21361
mp 621 21356 21362
intro 21363
intro 18393
intro 21365
mp 623 2833 21366
intro 21367
dne 21368
mp 616 21364 21369
intro 21370
mp 624 21371 2833
intro 21372
intro 21373
gen 21374
gen 21375
gen 21376
gen 21377
mp 637 21190 21378
intro 21379
s 21200
+ 21381 1
= 21382 21200
imp 21383 89
all 21384
imp 21385 89
spec 196 599 2833
+ 21215 1
= 21388 21200
imp 21389 89
all 21390
imp 21391 89
= 21382 21215
imp 21393 89
all 21394
imp 21395 89
+ 11593 394
s 21397
+ 21398 1
* 819 17
+ 21400 142
= 21399 21401
imp 21402 89
all 21403
imp 21404 89
+ 21401 1
= 21406 5
imp 21407 89
all 21408
imp 21409 89
= 21399 5
imp 21411 89
all 21412
imp 21413 89
imp 21410 21414
imp 21405 21415
* 2121 142
+ 21417 542
s 21418
+ 21419 1
= 21420 17
imp 21421 89
all 21422
imp 21423 89
= 21420 5
imp 21425 89
all 21426
imp 21427 89
imp 123 21428
imp 21424 21429
all 21430
s 599
spec 140 21432 2833
spec 21431 602 21433
spec 21416 599 21434
+ 11164 593
+ 21436 1
= 21437 21215
imp 21438 89
all 21439
imp 21440 89
= 21382 21436
imp 21442 89
all 21443
imp 21444 89
+ 11593 819
= 21399 21446
imp 21447 89
all 21448
imp 21449 89
+ 21446 1
= 21451 5
imp 21452 89
all 21453
imp 21454 89
imp 21455 21414
imp 21450 21456
+ 598 591
spec 21431 21458 21433
spec 21457 602 21459
+ 11164 591
+ 21461 1
= 21462 21436
imp 21463 89
all 21464
imp 21465 89
= 21382 21461
imp 21467 89
all 21468
imp 21469 89
+ 11593 593
= 21399 21471
imp 21472 89
all 21473
imp 21474 89
+ 21471 1
= 21476 5
imp 21477 89
all 21478
imp 21479 89
imp 21480 21414
imp 21475 21481
+ 598 313
spec 21431 21483 21433
spec 21482 21458 21484
= 21432 21483
= 21381 1
imp 21487 21414
spec 125 21432 2833
spec 21488 21483 21489
= 1 21461
addS 598 127
law 21492
refl 21483
law 21494
subst 21491 21483 21432 21493 21495
mp 21486 21490 21496
mp 21470 21485 21497
+ 11164 1
= 21499 11164
imp 21500 89
all 21501
imp 21502 89
+ 11593 1
= 21504 11593
imp 21505 89
all 21506
imp 21507 89
+ 11593 5
= 21476 21509
imp 21510 89
all 21511
imp 21512 89
imp 17591 21513
imp 21508 21514
+ 21417 1
= 21516 21417
imp 21517 89
all 21518
imp 21519 89
+ 21417 17
+ 21521 1
+ 21417 5
= 21522 21523
imp 21524 89
all 21525
imp 21526 89
imp 123 21527
imp 21520 21528
all 21529
+ 10215 1
= 21531 127
imp 21532 89
all 21533
imp 21534 89
+ 10215 17
+ 21536 1
= 21537 150
imp 21538 89
all 21539
imp 21540 89
imp 123 21541
imp 21535 21542
all 21543
all 21544
spec 159 598 2833
spec 21545 598 21546
spec 21530 313 21547
spec 21515 591 21548
spec 107 598 2833
mp 21503 21549 21550
mp 597 21551 2833
mp 21466 21498 21552
mp 21445 21460 21553
+ 894 1
= 21555 21215
imp 21556 89
all 21557
imp 21558 89
= 21437 894
imp 21560 89
all 21561
imp 21562 89
= 21451 21400
imp 21564 89
all 21565
imp 21566 89
+ 21400 1
= 21568 5
imp 21569 89
all 21570
imp 21571 89
imp 21572 21455
imp 21567 21573
+ 21417 2121
+ 21575 1
= 21576 17
imp 21577 89
all 21578
imp 21579 89
= 21576 5
imp 21581 89
all 21582
imp 21583 89
imp 123 21584
imp 21580 21585
all 21586
spec 140 21458 2833
spec 21587 601 21588
spec 21574 602 21589
* 593 183
+ 21591 1
= 21592 894
imp 21593 89
all 21594
imp 21595 89
= 21437 21591
imp 21597 89
all 21598
imp 21599 89
* 819 313
= 21451 21601
imp 21602 89
all 21603
imp 21604 89
+ 21601 1
= 21606 5
imp 21607 89
all 21608
imp 21609 89
imp 21610 21455
imp 21605 21611
* 591 6
spec 21587 21613 21588
spec 21612 601 21614
= 21458 21613
= 21436 1
imp 21617 21455
spec 125 21458 2833
spec 21618 21613 21619
= 1 21591
mulS 591 5
law 21622
refl 21613
law 21624
subst 21621 21613 21458 21623 21625
mp 21616 21620 21626
mp 21600 21615 21627
= 21606 2729
imp 21629 89
all 21630
imp 21631 89
imp 8333 21632
imp 11592 21633
= 10101 2121
imp 21635 89
all 21636
imp 21637 89
* 2121 17
+ 21639 1
= 21640 2928
imp 21641 89
all 21642
imp 21643 89
imp 123 21644
imp 21638 21645
all 21646
= 10114 127
imp 21648 89
all 21649
imp 21650 89
* 5776 17
+ 21652 1
= 21653 163
imp 21654 89
all 21655
imp 21656 89
imp 123 21657
imp 21651 21658
all 21659
all 21660
spec 172 591 2833
spec 21661 591 21662
spec 21647 6 21663
spec 21634 1 21664
mp 11588 21665 11631
mp 201 21666 2833
mp 21596 21628 21667
mp 21563 21590 21668
= 602 602
spec 21557 17 2833
mp 21670 21671 21321
intro 21672
mp 21559 21669 21673
mp 21441 21554 21674
mp 21396 21435 21675
= 602 599
= 21215 1
imp 21678 21410
spec 125 602 2833
spec 21679 599 21680
= 1 21200
refl 599
law 21683
subst 21682 599 394 2833 21684
subst 21678 394 599 21685 2833
mp 21677 21681 21686
mp 21392 21676 21687
mp 21386 21387 21688
intro 21689
mp 201 21690 14221
intro 21691
dne 21692
intro 21693
intro 21694
intro 21695
gen 21696
gen 21697
gen 21698
gen 21699
gen 21700
gen 21701
mp 612 21380 21702
intro 21703
imp 1243 89
spec 225 1 2833
spec 224 5 21706
mp 219 21707 17974
imp 1368 136
spec 125 5 2833
spec 21709 1 21710
subst 1243 1 5 2833 3642
mp 119 21711 21712
mp 123 2833 21713
intro 21714
mp 21705 21708 21715
intro 21716
gen 21717
gen 21718
mp 590 21704 21719
intro 21720
+ 5 347
= 21722 142
spec 8302 347 2833
* 5 458
+ 17 21725
= 21726 1
spec 4516 347 4517
subst 21727 348 142 21165 21728
mp 21723 21724 21729
intro 21730
mp 8304 2833 21731
intro 21732
gen 21733
mp 351 21160 21734
intro 21735
dne 21736
intro 21737
gen 21738
gen 21739
gen 21740
gen 21741
mp 587 21721 21742
intro 21743
s 17483
* 21745 1
* 5032 17
s 21747
= 21746 21748
imp 21749 89
all 21750
imp 21751 89
imp 1176 21752
all 21753
imp 21754 89
all 21755
imp 219 398
imp 259 21757
all 21758
* 6 542
s 21760
* 21761 1
* 9719 17
s 21763
= 21762 21764
imp 21765 89
all 21766
imp 21767 89
imp 453 21768
all 21769
imp 21770 89
all 21771
imp 21772 89
imp 21759 21773
imp 389 21774
spec 472 17 2833
spec 21775 5 21776
mp 523 21777 2833
mp 530 21778 2833
+ 20460 127
= 5 21780
imp 21781 89
all 21782
imp 21783 89
imp 21784 89
imp 21023 21785
imp 21786 89
imp 729 20155
imp 713 21788
all 21789
all 21790
imp 21791 89
imp 21787 21792
imp 21793 89
imp 21794 89
all 21795
imp 21796 89
s 21162
* 457 394
+ 21799 17
* 21798 21800
+ 394 21801
= 21802 492
imp 21803 89
all 21804
imp 21805 89
imp 21806 89
imp 490 21807
imp 21808 89
* 20482 127
s 21810
* 20481 549
+ 21812 142
* 21811 21813
+ 549 21814
= 21815 551
imp 21816 89
all 21817
imp 21818 89
imp 21819 89
imp 548 21820
imp 21821 89
imp 558 21822
imp 541 21823
all 21824
all 21825
imp 21826 89
imp 21809 21827
imp 21828 89
s 338
* 332 142
+ 21831 5
* 21830 21832
+ 142 21833
spec 21795 21834 2833
= 25 457
imp 21836 89
all 21837
imp 21838 89
imp 136 10003
spec 190 5 2833
spec 21840 332 21841
= 143 457
imp 21843 89
all 21844
imp 21845 89
imp 3917 136
imp 17398 21847
spec 16352 127 16353
spec 21848 332 21849
mp 8218 21850 2833
+ 9589 1
= 21852 457
imp 21853 89
all 21854
imp 21855 89
= 143 9589
imp 21857 89
all 21858
imp 21859 89
* 51 394
= 3913 21861
imp 21862 89
all 21863
imp 21864 89
+ 21861 1
= 21866 5
imp 21867 89
all 21868
imp 21869 89
imp 21870 3917
imp 21865 21871
= 6107 17
imp 21873 89
all 21874
imp 21875 89
imp 123 17406
imp 21876 21877
all 21878
spec 140 127 2833
spec 21879 5076 21880
spec 21872 332 21881
= 127 5076
spec 17849 5076 17850
= 1 9589
spec 56 127 2833
refl 5076
law 21887
subst 21885 5076 127 21886 21888
mp 21883 21884 21889
mp 21860 21882 21890
= 21866 598
imp 21892 89
all 21893
imp 21894 89
imp 3917 21895
imp 14667 21896
= 246 593
imp 21898 89
all 21899
imp 21900 89
+ 4507 1
= 21902 894
imp 21903 89
all 21904
imp 21905 89
imp 123 21906
imp 21901 21907
all 21908
= 21902 163
imp 21910 89
all 21911
imp 21912 89
imp 123 21913
imp 523 21914
all 21915
all 21916
spec 172 51 2833
spec 21917 183 21918
spec 21909 127 21919
spec 21897 127 21920
spec 250 17 2833
mp 14663 21921 21922
spec 107 127 2833
mp 16408 21923 21924
mp 21856 21891 21925
mp 21846 21851 21926
mp 21839 21842 21927
mp 490 2833 21928
* 1 21832
+ 21930 142
* 21931 333
+ 21932 5
= 21834 21933
spec 21804 21931 2833
s 500
* 21936 21800
+ 394 21937
* 1 21800
+ 21939 394
* 21940 458
+ 21941 17
= 21938 21942
s 21024
* 5031 542
+ 21945 5
* 21944 21946
+ 542 21947
* 1 21946
+ 21949 542
* 21950 5032
+ 21951 5
= 21948 21952
all 21953
s 21047
* 20481 17
+ 21956 5
* 21955 21957
+ 17 21958
* 1 21957
+ 21960 17
* 21961 20482
+ 21962 5
= 21959 21963
all 21964
all 21965
spec 485 332 2833
spec 21966 142 21967
spec 21954 5 21968
spec 21943 1 21969
mp 21934 21935 21970
intro 21971
mp 21806 21929 21972
intro 21973
mp 21809 2833 21974
= 21102 21814
imp 21976 89
all 21977
imp 21978 89
* 19044 1
= 21980 5
imp 21981 89
all 21982
imp 21983 89
+ 720 5
= 21985 19081
imp 21986 89
all 21987
imp 21988 89
imp 21989 89
imp 19080 21990
imp 21991 89
imp 21984 21992
imp 19088 21993
+ 21945 127
* 21748 21995
= 184 19090
imp 21997 89
all 21998
imp 21999 89
+ 19095 17
= 969 22001
imp 22002 89
all 22003
imp 22004 89
imp 22005 89
imp 22000 22006
imp 22007 89
* 19090 1
= 22009 5
imp 22010 89
all 22011
imp 22012 89
+ 969 5
= 22014 22001
imp 22015 89
all 22016
imp 22017 89
imp 22018 89
imp 22000 22019
imp 22020 89
imp 22013 22021
imp 22008 22022
all 22023
= 184 20270
imp 22025 89
all 22026
imp 22027 89
+ 20275 17
= 2911 22029
imp 22030 89
all 22031
imp 22032 89
imp 22033 89
imp 22028 22034
imp 22035 89
* 20270 1
= 22037 5
imp 22038 89
all 22039
imp 22040 89
+ 2911 5
= 22042 22029
imp 22043 89
all 22044
imp 22045 89
imp 22046 89
imp 22028 22047
imp 22048 89
imp 22041 22049
imp 22036 22050
all 22051
all 22052
= 5299 492
imp 22054 89
all 22055
imp 22056 89
imp 22057 89
imp 490 22058
imp 22059 89
+ 5299 5
= 22061 492
imp 22062 89
all 22063
imp 22064 89
imp 22065 89
imp 490 22066
imp 22067 89
imp 504 22068
imp 22060 22069
all 22070
all 22071
all 22072
spec 518 542 2833
spec 22073 394 22074
spec 22053 5 22075
spec 22024 1 22076
spec 21994 21996 22077
mp 558 22078 2833
= 21102 21811
imp 22080 89
all 22081
imp 22082 89
* 819 549
s 22084
* 22085 142
s 22086
= 21980 22087
imp 22088 89
all 22089
imp 22090 89
* 22087 5
= 21980 22092
imp 22093 89
all 22094
imp 22095 89
imp 22091 22096
= 22009 17
imp 22098 89
all 22099
imp 22100 89
= 22009 69
imp 22102 89
all 22103
imp 22104 89
imp 22101 22105
all 22106
spec 279 21745 2833
spec 22107 21748 22108
spec 22097 21995 22109
* 6 549
s 22111
* 22112 1
= 22113 22087
imp 22114 89
all 22115
imp 22116 89
imp 14887 22117
spec 22118 5 2833
mp 541 22119 2833
mp 22083 22110 22120
mp 21979 22079 22121
intro 22122
intro 22123
gen 22124
gen 22125
mp 21826 21975 22126
intro 22127
mp 21829 21835 22128
intro 22129
mp 21797 2833 22130
intro 22131
gen 22132
mp 21756 21779 22133
intro 22134
dne 22135
intro 22136
intro 22137
intro 22138
gen 22139
gen 22140
gen 22141
gen 22142
mp 582 21744 22143
intro 22144
mp 490 2833 2833
intro 22146
intro 22147
mp 498 2833 22148
intro 22149
dne 22150
mp 490 2833 22151
mp 496 2833 2833
intro 22153
intro 22154
mp 498 2833 22155
intro 22156
dne 22157
= 16432 21780
imp 22159 89
all 22160
imp 22161 89
= 21024 17
imp 22163 89
all 22164
+ 20487 142
= 5785 22166
imp 22167 89
all 22168
imp 22169 89
* 8 5032
+ 22171 127
= 16432 22172
spec 22168 8 2833
* 18 20482
+ 22175 142
= 5071 22176
* 5 5032
+ 22178 127
= 1 549
refl 542
law 22181
subst 22180 542 22179 2833 22182
* 17 20482
+ 22184 142
+ 22185 1
= 22186 22176
* 20482 5
= 1 22188
refl 21024
law 22190
subst 22189 21024 17 2833 22191
subst 1204 17 21024 22192 3017
+ 22185 22188
= 22194 1
* 1 7762
* 5 7762
+ 1050 127
+ 22197 22198
+ 5 22199
+ 7151 22200
+ 22196 22201
+ 1 22202
= 1 22176
= 22176 1
+ 22197 1050
+ 5 22206
+ 7151 22207
+ 22196 22208
+ 1 22209
+ 22210 127
* 5 7831
* 17 7831
+ 22213 13113
+ 17 22214
+ 768 22215
+ 22212 22216
+ 5 22217
+ 22218 142
= 22219 1
+ 22209 127
+ 1 22221
+ 22217 142
+ 5 22223
= 22224 8
= 22223 1
+ 22208 127
+ 22196 22227
+ 22216 142
+ 22212 22229
+ 22212 1
= 22230 22231
= 22229 1
+ 22207 127
+ 7151 22234
+ 22215 142
+ 768 22236
= 22237 16776
= 22236 1
+ 22206 127
+ 5 22240
+ 22214 142
+ 17 22242
= 22243 25
+ 22214 1
+ 22213 16824
= 22245 22246
* 542 549
* 127 22248
+ 22249 5
+ 22250 1
+ 22249 8
= 22251 22252
all 22253
spec 23 22197 2833
spec 22254 1050 22255
spec 22247 127 22256
refl 22241
law 22258
subst 22244 22240 22199 22257 22259
+ 22215 1
+ 17 22245
= 22261 22262
spec 14088 22206 14089
spec 22263 127 22264
subst 22239 22241 22200 22260 22265
refl 22235
law 22267
subst 22238 22234 22200 22266 22268
+ 22216 1
+ 768 22261
= 22270 22271
+ 13249 5
+ 22273 1
+ 13249 8
= 22274 22275
all 22276
spec 23 7151 2833
spec 22277 22207 22278
spec 22272 127 22279
subst 22233 22235 22201 22269 22280
refl 22228
law 22282
subst 22232 22227 22201 22281 22283
+ 22217 1
+ 22212 22270
= 22285 22286
* 17 22248
+ 22288 5
+ 22289 1
+ 22288 8
= 22290 22291
all 22292
spec 23 22196 2833
spec 22293 22208 22294
spec 22287 127 22295
subst 22226 22228 22202 22284 22296
refl 22222
law 22298
subst 22225 22221 22202 22297 22299
+ 22218 1
+ 5 22285
= 22301 22302
spec 22 22209 4702
spec 22303 127 22304
subst 22220 22222 22203 22300 22305
= 22176 6412
= 22175 1
+ 7762 394
+ 51 22309
* 13 22310
+ 7831 542
+ 51 22312
* 16267 22313
= 22314 1
+ 22196 7151
+ 1 22316
+ 22317 22207
+ 22212 768
+ 5 22319
+ 22320 22215
= 22321 1
+ 22316 22207
+ 1 22323
+ 22319 22215
+ 5 22325
= 22326 8
+ 22319 1
+ 22212 16776
= 22328 22329
spec 22293 7151 22294
spec 22330 22207 22331
refl 22324
law 22333
subst 22327 22323 22209 22332 22334
+ 22320 1
+ 5 22328
= 22336 22337
spec 22 22316 4702
spec 22338 22207 22339
subst 22322 22324 22210 22335 22340
* 1 22310
* 5 22310
+ 22342 22343
* 5 22313
* 17 22313
+ 22345 22346
= 22347 1
+ 22317 22343
+ 22320 22346
= 22350 22336
= 22346 1
* 5 22309
+ 12157 22353
* 17 22312
+ 7536 22355
= 22356 1
+ 5 22353
+ 17 22355
= 22359 25
+ 7831 1
* 17 22361
+ 22213 70
= 22362 22363
* 127 8
+ 163 268
= 22365 22366
all 22367
spec 74 5 2833
spec 22368 7762 22369
spec 22364 394 22370
refl 22358
law 22372
subst 22360 22353 22206 22371 22373
+ 1 22355
= 22356 22375
spec 53 5 2833
refl 22354
law 22378
subst 22376 12157 5 22377 22379
subst 22357 22358 22207 22374 22380
* 17 246
+ 7536 70
= 22382 22383
spec 22368 51 22369
spec 22384 22309 22385
subst 22352 22354 22207 22381 22386
refl 22349
law 22388
subst 22351 22343 22207 22387 22389
+ 1 22346
= 22347 22391
= 22345 1
* 1 22309
+ 52 22394
* 5 22312
+ 12157 22396
= 22397 1
+ 1 22394
+ 5 22396
= 22400 8
* 5 22361
+ 22212 59
= 22402 22403
spec 73 7762 12168
spec 22404 394 22405
refl 22399
law 22407
subst 22401 22394 22316 22406 22408
+ 1 22396
= 22397 22410
refl 22395
law 22412
subst 22411 52 1 12161 22413
subst 22398 22399 22317 22409 22414
spec 12167 22309 12169
subst 22393 22395 22317 22415 22416
refl 22344
law 22418
subst 22392 22342 22317 22417 22419
subst 22348 22349 22318 22390 22420
* 16267 1
+ 59 70
= 22422 22423
spec 79 5 12308
spec 22424 22310 22425
subst 22315 22344 22318 22421 22426
subst 22315 22318 22210 22341 22427
* 13 5032
* 16267 20482
= 22430 22422
= 20482 1
+ 22309 51
+ 22312 51
= 22434 1
+ 51 394
+ 7762 22436
+ 7831 246
+ 51 22361
= 22438 22439
+ 22248 8
+ 22248 1
+ 5 22442
= 22441 22443
all 22444
spec 34 7762 2833
spec 22445 51 22446
spec 22440 394 22447
+ 7762 6158
+ 542 51
+ 7831 22450
= 22451 22361
spec 15932 51 15933
refl 22449
law 22454
subst 22452 6158 22436 22453 22455
+ 22312 1
+ 7831 6107
= 22457 22458
+ 22248 5
+ 22460 1
= 22461 22441
all 22462
spec 23 7762 2833
spec 22463 394 22464
spec 22459 51 22465
subst 22435 22449 22437 22456 22466
subst 22435 22437 22310 22448 22467
s 22309
= 1 22434
+ 22309 0
s 22471
+ 22312 0
s 22473
= 22474 208
add0 22309
law 22476
refl 22472
law 22478
subst 22475 22471 22309 22477 22479
addS 22309 0
law 22481
subst 22435 22472 22469 22480 22482
refl 22433
law 22484
subst 22470 22433 22469 22483 22485
= 20482 208
= 20481 1
* 6144 394
* 22436 542
= 22490 1
+ 394 7762
spec 15932 7762 15933
+ 21861 7762
* 51 542
+ 22495 7831
+ 1 7831
= 22496 22497
spec 56 394 2833
refl 22494
law 22500
subst 22498 21861 394 22499 22501
* 22436 1
+ 55 1413
= 22503 22504
spec 3165 142 3166
spec 22505 394 22506
subst 22491 22494 22492 22502 22507
subst 22491 22492 22309 22493 22508
= 20481 13137
= 593 1
= 1 6158
= 6158 1
s 16646
= 5451 208
add0 142
law 22516
refl 22514
law 22518
subst 22515 16646 142 22517 22519
addS 142 0
law 22521
subst 22513 22514 591 22520 22522
refl 6156
law 22524
subst 22512 6156 591 22523 22525
subst 22511 6156 6144 6161 22526
refl 5031
law 22528
subst 22510 591 6144 22527 22529
subst 22488 22489 22309 22509 22530
refl 5032
law 22532
subst 22487 5031 22309 22531 22533
subst 22432 22469 22433 22486 22534
subst 22432 22433 22310 22468 22535
refl 22429
law 22537
subst 22431 5032 22310 22536 22538
= 22175 20487
refl 22171
law 22541
subst 22540 8 13 4518 22542
subst 22308 22429 22311 22539 22543
subst 22308 22311 22210 22428 22544
refl 22172
law 22546
subst 22307 22171 22210 22545 22547
subst 22205 22211 22203 22306 22548
subst 22204 22172 22203 22549 22547
+ 22200 22317
+ 13113 142
+ 22213 22552
+ 17 22553
+ 22554 22320
= 22555 1
+ 7151 22199
+ 22196 22557
+ 1 22558
+ 5 22559
+ 768 22553
+ 22212 22561
+ 5 22562
+ 17 22563
= 22564 1
+ 5 22558
+ 1 22566
+ 17 22562
+ 5 22568
= 22569 8
= 22568 1
+ 5 22557
+ 22196 22572
+ 17 22561
+ 22212 22574
= 22575 22231
+ 17 16776
+ 768 25
= 22577 22578
spec 13991 7151 13992
spec 22579 22199 22580
refl 22573
law 22582
subst 22576 22572 22201 22581 22583
+ 17 22231
+ 22212 25
= 22585 22586
spec 13991 22196 13992
spec 22587 22557 22588
subst 22571 22573 22202 22584 22589
refl 22567
law 22591
subst 22570 22566 22202 22590 22592
spec 13991 1 13992
spec 32 22558 22594
subst 22565 22567 22203 22593 22595
+ 22199 22317
+ 5 22597
+ 22553 22320
+ 17 22599
= 22600 25
= 22599 1
+ 7151 22198
+ 22196 22603
+ 1 22604
+ 22197 22605
+ 768 22552
+ 22212 22607
+ 5 22608
+ 22213 22609
= 22610 1
+ 22197 22604
+ 1 22612
+ 22213 22608
+ 5 22614
= 22615 8
= 22614 1
+ 22197 22603
+ 22196 22618
+ 22213 22607
+ 22212 22620
= 22621 22231
+ 22213 16776
+ 22213 1
+ 768 22624
= 22623 22625
+ 22249 1
+ 5 22627
= 22252 22628
all 22629
spec 34 22197 2833
spec 22630 7151 22631
spec 22626 22198 22632
refl 22619
law 22634
subst 22622 22618 22557 22633 22635
+ 22213 22231
+ 22212 22624
= 22637 22638
spec 22630 22196 22631
spec 22639 22603 22640
subst 22617 22619 22558 22636 22641
refl 22613
law 22643
subst 22616 22612 22558 22642 22644
+ 22213 8
+ 5 22624
= 22646 22647
spec 22630 1 22631
spec 22648 22604 22649
subst 22611 22613 22559 22645 22650
+ 22198 22317
+ 22197 22652
+ 22552 22320
+ 22213 22654
= 22655 22624
= 22654 1
+ 22196 16774
+ 1 22658
+ 1050 22659
+ 768 142
+ 22212 22661
+ 5 22662
+ 13113 22663
= 22664 1
+ 1050 22658
+ 1 22666
+ 13113 22662
+ 5 22668
= 22669 8
= 22668 1
+ 1050 16774
+ 22196 22672
+ 13113 22661
+ 22212 22674
= 22675 22231
+ 13113 16776
+ 768 16824
= 22677 22678
+ 13179 8
+ 13179 1
+ 5 22681
= 22680 22682
all 22683
spec 34 1050 2833
spec 22684 7151 22685
spec 22679 127 22686
refl 22673
law 22688
subst 22676 22672 22603 22687 22689
+ 13113 22231
+ 22212 16824
= 22691 22692
spec 22684 22196 22685
spec 22693 16774 22694
subst 22671 22673 22604 22690 22695
refl 22667
law 22697
subst 22670 22666 22604 22696 22698
+ 13113 8
+ 5 16824
= 22700 22701
spec 22684 1 22685
spec 22702 22658 22703
subst 22665 22667 22605 22699 22704
+ 127 22317
+ 1050 22706
+ 142 22320
+ 13113 22708
= 22709 16824
= 22708 1
+ 127 22316
+ 1 22712
+ 142 22319
+ 5 22714
= 22715 8
= 22714 1
+ 22196 16782
+ 22212 16784
= 22719 22231
refl 22718
law 22721
subst 22720 16782 16774 16787 22722
+ 142 22231
+ 22212 143
= 22724 22725
spec 6425 22196 6426
spec 22726 7151 22727
subst 22717 22718 22658 22723 22728
refl 22713
law 22730
subst 22716 22712 22658 22729 22731
spec 6425 1 6426
spec 6151 22316 22733
subst 22711 22713 22659 22732 22734
refl 22707
law 22736
subst 22710 22706 22659 22735 22737
+ 22552 1
+ 13113 143
= 22739 22740
+ 13179 5
+ 22742 1
= 22743 22680
all 22744
spec 23 1050 2833
spec 22745 127 22746
spec 22741 22317 22747
subst 22657 22707 22660 22738 22748
subst 22657 22660 22605 22705 22749
refl 22653
law 22751
subst 22656 22652 22605 22750 22752
+ 22553 1
+ 22213 22739
= 22754 22755
spec 22254 22198 22255
spec 22756 22317 22757
subst 22602 22653 22606 22753 22758
subst 22602 22606 22559 22651 22759
refl 22598
law 22761
subst 22601 22597 22559 22760 22762
+ 22554 1
+ 17 22754
= 22764 22765
spec 14088 22199 14089
spec 22766 22317 22767
subst 22556 22598 22560 22763 22768
subst 22556 22560 22203 22596 22769
+ 22200 21024
+ 22554 22188
= 22772 22764
= 22188 1
* 22310 1
* 22313 5
= 22776 1
* 22309 1
+ 55 22778
* 22312 5
+ 749 22780
= 22781 1
+ 1 22778
+ 5 22780
= 22784 8
= 22780 1
+ 8048 1413
* 7831 5
+ 22788 1568
= 22789 1
+ 22196 1413
+ 22212 1568
= 22792 22231
refl 22791
law 22794
subst 22793 1413 7151 16800 22795
= 22789 17994
= 22788 1
* 142 7151
* 394 768
= 22800 1
* 8021 394
* 1050 1
* 5 1413
= 22803 22804
spec 85 142 8117
spec 22805 394 22806
* 1326 394
* 1410 542
= 22809 13137
spec 7152 1 7153
refl 22808
law 22812
subst 22810 1326 8021 22811 22813
= 1 22809
spec 13402 1 13403
spec 8033 394 22816
subst 22815 22808 22799 22817 22813
subst 22801 22808 22802 22814 22818
subst 22801 22802 22196 22807 22819
* 394 1568
= 22821 1413
refl 8049
law 22823
subst 22822 1413 7151 16800 22824
* 7831 1
* 394 1570
= 22826 22827
spec 13402 394 13403
spec 22828 1 22829
subst 22798 8049 22799 22825 22830
subst 22798 22799 22196 22820 22831
refl 22787
law 22833
subst 22797 8048 22196 22832 22834
subst 22790 22791 22316 22796 22835
* 22312 1
+ 22826 1570
= 22837 22838
* 22460 1
* 22248 1
+ 22841 59
= 22840 22842
all 22843
spec 80 7762 2833
spec 22844 394 22845
spec 22839 1 22846
subst 22786 22787 22316 22836 22847
refl 22783
law 22849
subst 22785 22778 22316 22848 22850
+ 1 22780
= 22781 22852
refl 22779
law 22854
subst 22853 55 1 4520 22855
subst 22782 22783 22317 22851 22856
* 22313 1
+ 55 22837
= 22858 22859
spec 3165 22309 3166
spec 22860 1 22861
subst 22777 22779 22317 22857 22862
= 22188 64
subst 22864 5032 22310 22536 22191
subst 22774 22775 22317 22863 22865
refl 22771
law 22867
subst 22773 21024 22317 22866 22868
+ 1 22188
= 22194 22870
= 22185 1
= 22185 6412
= 22184 1
= 22184 70
refl 22178
law 22876
subst 22875 5032 22310 22536 22877
subst 22874 22343 22207 22387 22878
refl 22179
law 22880
subst 22873 22178 22207 22879 22881
subst 22872 22234 22200 22266 22882
+ 22179 21024
refl 22884
law 22885
subst 22871 22179 22200 22883 22886
subst 22195 22771 22551 22869 22887
subst 22195 22551 22203 22770 22888
subst 22195 22203 22172 22550 22889
subst 22187 21024 17 22193 22890
subst 22177 22179 542 22183 22891
mp 22173 22174 22892
intro 22893
mp 22170 2833 22894
intro 22895
gen 22896
mp 22165 2833 22897
intro 22898
dne 22899
mp 22162 2833 22900
intro 22901
gen 22902
mp 495 22158 22903
intro 22904
dne 22905
mp 509 22152 22906
intro 22907
intro 22908
intro 22909
gen 22910
gen 22911
gen 22912
gen 22913
gen 22914
mp 519 22145 22915
intro 22916
* 696 1353
+ 127 22918
= 22919 1
* 1 5061
* 17 1124
* 1 22922
+ 17 2308
+ 5 22924
+ 22923 22925
+ 8100 22926
+ 22921 22927
+ 64 22928
* 5 1353
+ 22930 127
* 22931 591
+ 22932 17
= 1 22933
= 22933 1
+ 22923 22924
+ 8100 22936
+ 22921 22937
+ 64 22938
+ 22939 5
* 5 2303
* 127 12397
* 5 22942
+ 127 1775
+ 22943 22944
+ 8000 22945
+ 22941 22946
+ 5155 22947
+ 22948 17
= 22949 1
+ 22938 5
+ 64 22951
+ 22947 17
+ 5155 22953
+ 5155 1
= 22954 22955
= 22953 1
+ 22937 5
+ 22921 22958
+ 22946 17
+ 22941 22960
+ 22941 1
= 22961 22962
= 22960 1
+ 22936 5
+ 8100 22965
+ 22945 17
+ 8000 22967
+ 8000 1
= 22968 22969
= 22967 1
+ 22924 5
+ 22923 22972
+ 22944 17
+ 22943 22974
+ 22943 1
= 22975 22976
= 22974 1
+ 5 2308
+ 17 22979
+ 127 25
+ 17 128
= 22981 22982
spec 6152 5 6153
spec 22983 2308 22984
+ 2308 5
+ 17 22986
+ 1775 17
+ 127 22988
= 22989 128
+ 1775 1
+ 1 1775
= 22991 22992
spec 15 2308 2833
spec 22993 5 22994
refl 22987
law 22996
subst 22990 22986 22979 22995 22997
+ 22944 1
+ 127 22991
= 22999 23000
spec 6171 2308 6172
spec 23001 5 23002
subst 22978 22987 22980 22998 23003
subst 22978 22980 22925 22985 23004
refl 22973
law 23006
subst 22977 22972 22925 23005 23007
+ 22945 1
+ 22943 22999
= 23009 23010
* 394 394
* 142 23012
* 17 23013
+ 23014 5
+ 23015 1
+ 23014 8
= 23016 23017
all 23018
spec 23 22923 2833
spec 23019 22924 23020
spec 23011 5 23021
subst 22971 22973 22926 23008 23022
refl 22966
law 23024
subst 22970 22965 22926 23023 23025
+ 22946 1
+ 8000 23009
= 23027 23028
* 17 7762
+ 23030 5
+ 23031 1
+ 23030 8
= 23032 23033
all 23034
spec 23 8100 2833
spec 23035 22936 23036
spec 23029 5 23037
subst 22964 22966 22927 23026 23038
refl 22959
law 23040
subst 22963 22958 22927 23039 23041
+ 22947 1
+ 22941 23027
= 23043 23044
* 17 1019
+ 23046 5
+ 23047 1
+ 23046 8
= 23048 23049
all 23050
spec 23 22921 2833
spec 23051 22937 23052
spec 23045 5 23053
subst 22957 22959 22928 23042 23054
refl 22952
law 23056
subst 22956 22951 22928 23055 23057
+ 22948 1
+ 5155 23043
= 23059 23060
+ 22986 1
+ 2308 8
= 23062 23063
all 23064
spec 23 64 2833
spec 23065 22938 23066
spec 23061 5 23067
subst 22950 22952 22929 23058 23068
= 22933 42
= 22932 1
+ 8100 17
+ 64 23072
* 23073 6090
+ 8000 127
+ 5155 23075
* 23076 6144
= 23077 1
+ 64 22921
+ 23079 22937
+ 5155 22941
+ 23081 1
+ 5155 22962
= 23082 23083
spec 23065 22921 23066
spec 23084 22937 23085
* 64 6090
* 23072 6090
+ 23087 23088
* 5155 6144
* 23075 6144
+ 23090 23091
= 23092 1
+ 23079 23088
+ 23081 23091
= 23095 23082
= 23091 1
+ 8100 22923
+ 23098 22924
+ 8000 22943
+ 23100 1
+ 8000 22976
= 23101 23102
spec 23035 22923 23036
spec 23103 22924 23104
* 8100 6090
* 17 6090
+ 23106 23107
* 8000 6144
* 127 6144
+ 23109 23110
= 23111 1
+ 23098 23107
+ 23100 23110
= 23114 23101
= 23110 1
+ 7536 2308
+ 3368 1775
= 23118 22992
refl 23117
law 23120
subst 23119 7536 17 7537 23121
* 127 246
+ 3368 268
= 23123 23124
= 6656 6661
all 23126
spec 74 17 2833
spec 23127 51 23128
spec 23125 127 23129
subst 23116 23117 22924 23122 23130
refl 23113
law 23132
subst 23115 23107 22924 23131 23133
+ 1 23110
= 23111 23135
= 23109 1
* 8100 51
* 8100 127
+ 23138 23139
* 8000 51
* 8000 142
+ 23141 23142
= 23143 1
+ 8100 23139
+ 8000 23142
= 23146 22969
= 23142 1
* 2308 127
* 1 23149
* 1775 142
* 5 23151
= 23152 59
spec 8169 127 8170
refl 23150
law 23155
subst 23153 23149 22922 23154 23156
* 8000 1
* 5 8167
= 23158 23159
spec 85 2308 8117
spec 23160 127 23161
subst 23148 23150 22923 23157 23162
refl 23145
law 23164
subst 23147 23139 22923 23163 23165
+ 1 23142
= 23143 23167
spec 53 8100 2833
refl 23140
law 23170
subst 23168 23138 8100 23169 23171
subst 23144 23145 23098 23166 23172
* 8000 246
+ 23141 23158
= 23174 23175
* 23030 8
* 23030 5
* 23030 1
+ 23178 23179
= 23177 23180
all 23181
spec 74 8100 2833
spec 23182 51 23183
spec 23176 127 23184
subst 23137 23140 23098 23173 23185
refl 23108
law 23187
subst 23136 23106 23098 23186 23188
subst 23112 23113 23099 23134 23189
* 23075 1
+ 23158 268
= 23191 23192
* 23031 1
+ 23179 59
= 23194 23195
all 23196
spec 80 8100 2833
spec 23197 17 23198
spec 23193 6090 23199
subst 23097 23108 23099 23190 23200
subst 23097 23099 22937 23105 23201
refl 23094
law 23203
subst 23096 23088 22937 23202 23204
+ 1 23091
= 23092 23206
= 23090 1
* 64 51
* 64 127
+ 23209 23210
* 5155 51
* 5155 142
+ 23212 23213
= 23214 1
+ 64 23210
+ 5155 23213
= 23217 22955
* 5155 1
* 5 70
= 23219 23220
spec 85 5 8117
spec 23221 127 23222
refl 23216
law 23224
subst 23218 23210 22921 23223 23225
+ 1 23213
= 23214 23227
spec 53 64 2833
refl 23211
law 23230
subst 23228 23209 64 23229 23231
subst 23215 23216 23079 23226 23232
* 5155 246
+ 23212 23219
= 23234 23235
* 2308 8
* 2308 5
+ 23238 8139
= 23237 23239
all 23240
spec 74 64 2833
spec 23241 51 23242
spec 23236 127 23243
subst 23208 23211 23079 23233 23244
refl 23089
law 23246
subst 23207 23087 23079 23245 23247
subst 23093 23094 23080 23205 23248
* 23076 1
+ 23219 23191
= 23250 23251
* 22986 1
+ 8139 59
= 23253 23254
all 23255
spec 80 64 2833
spec 23256 23072 23257
spec 23252 6090 23258
subst 23078 23089 23080 23249 23259
subst 23078 23080 22939 23086 23260
* 23073 313
* 23076 591
= 23263 23250
= 591 1
= 1 6156
= 6156 1
= 22514 208
refl 6123
law 23269
subst 23268 5660 127 15681 23270
addS 127 0
law 23272
subst 23267 6123 313 23271 23273
refl 6119
law 23275
subst 23266 6119 313 23274 23276
subst 23265 6119 6090 6445 23277
refl 23262
law 23279
subst 23264 313 6090 23278 23280
* 1 591
= 22932 23282
= 22931 1
+ 64 8100
+ 23285 17
+ 5155 8000
+ 23287 1
+ 5155 22969
= 23288 23289
spec 23065 8100 23066
spec 23290 17 23291
= 22931 5071
= 22930 1
* 1 22979
* 5 25
+ 5155 59
= 23296 23297
spec 73 5 12168
spec 23298 2308 23299
= 22930 59
= 1353 1
= 1353 42
refl 475
law 23304
subst 23303 378 2308 8109 23305
subst 23302 22986 22979 22995 23306
refl 478
law 23308
subst 23301 475 22979 23307 23309
subst 23294 23295 23285 23300 23310
refl 479
law 23312
subst 23293 478 23285 23311 23313
subst 23284 23286 23073 23292 23314
refl 480
law 23316
subst 23283 479 23073 23315 23317
subst 23071 23262 23074 23281 23318
subst 23071 23074 22939 23261 23319
refl 481
law 23321
subst 23070 480 22939 23320 23322
subst 22935 22940 22929 23069 23323
subst 22934 481 22929 23324 23322
+ 22923 22979
+ 8100 23326
+ 22921 23327
+ 64 23328
+ 17 23329
+ 17 1775
+ 22943 23331
+ 8000 23332
+ 22941 23333
+ 5155 23334
+ 127 23335
= 23336 1
+ 17 23328
+ 64 23338
+ 127 23334
+ 5155 23340
= 23341 22955
= 23340 1
+ 17 23327
+ 22921 23344
+ 127 23333
+ 22941 23346
= 23347 22962
= 23346 1
+ 17 23326
+ 8100 23350
+ 127 23332
+ 8000 23352
= 23353 22969
= 23352 1
+ 22923 22980
+ 127 23331
+ 22943 23357
= 23358 22976
refl 23356
law 23360
subst 23359 22980 22925 22985 23361
+ 127 22976
+ 22943 128
= 23363 23364
spec 6152 22923 6153
spec 23365 22979 23366
subst 23355 23356 22926 23362 23367
refl 23351
law 23369
subst 23354 23350 22926 23368 23370
+ 127 22969
+ 8000 128
= 23372 23373
spec 6152 8100 6153
spec 23374 23326 23375
subst 23349 23351 22927 23371 23376
refl 23345
law 23378
subst 23348 23344 22927 23377 23379
+ 127 22962
+ 22941 128
= 23381 23382
spec 6152 22921 6153
spec 23383 23327 23384
subst 23343 23345 22928 23380 23385
refl 23339
law 23387
subst 23342 23338 22928 23386 23388
+ 127 22955
+ 5155 128
= 23390 23391
spec 6152 64 6153
spec 23392 23328 23393
subst 23337 23339 22929 23389 23394
= 22919 128
= 22918 1
+ 1 921
+ 51 23398
* 23399 22979
+ 5 7720
+ 51 23401
* 23402 23331
= 23403 1
+ 22921 23098
+ 64 23405
+ 22979 23406
+ 22941 23100
+ 5155 23408
+ 23331 23409
= 23410 1
+ 22923 2308
+ 8100 23412
+ 22921 23413
+ 64 23414
+ 5 23415
+ 22943 1775
+ 8000 23417
+ 22941 23418
+ 5155 23419
+ 17 23420
= 23421 1
+ 5 23414
+ 64 23423
+ 17 23419
+ 5155 23425
= 23426 22955
= 23425 1
+ 5 23413
+ 22921 23429
+ 17 23418
+ 22941 23431
= 23432 22962
= 23431 1
+ 5 23412
+ 8100 23435
+ 17 23417
+ 8000 23437
= 23438 22969
+ 17 22976
+ 22943 25
= 23440 23441
spec 13991 22923 13992
spec 23442 2308 23443
refl 23436
law 23445
subst 23439 23435 23326 23444 23446
+ 17 22969
+ 8000 25
= 23448 23449
spec 13991 8100 13992
spec 23450 23412 23451
subst 23434 23436 23327 23447 23452
refl 23430
law 23454
subst 23433 23429 23327 23453 23455
+ 17 22962
+ 22941 25
= 23457 23458
spec 13991 22921 13992
spec 23459 23413 23460
subst 23428 23430 23328 23456 23461
refl 23424
law 23463
subst 23427 23423 23328 23462 23464
+ 17 22955
+ 5155 25
= 23466 23467
spec 13991 64 13992
spec 23468 23414 23469
subst 23422 23424 23329 23465 23470
+ 2308 23406
+ 5 23472
+ 1775 23409
+ 17 23474
= 23475 25
= 23474 1
+ 2308 23405
+ 64 23478
+ 1775 23408
+ 5155 23480
= 23481 22955
= 23480 1
+ 2308 23098
+ 22921 23484
+ 1775 23100
+ 22941 23486
= 23487 22962
= 23486 1
+ 2308 22923
+ 8100 23490
+ 1775 22943
+ 8000 23492
= 23493 22969
spec 22993 22923 22994
refl 23491
law 23496
subst 23494 23490 23412 23495 23497
+ 1775 22969
+ 8000 22991
= 23499 23500
+ 7762 8
+ 7762 1
+ 5 23503
= 23502 23504
all 23505
spec 34 2308 2833
spec 23506 8100 23507
spec 23501 22923 23508
subst 23489 23491 23413 23498 23509
refl 23485
law 23511
subst 23488 23484 23413 23510 23512
+ 1775 22962
+ 22941 22991
= 23514 23515
spec 23506 22921 23507
spec 23516 23098 23517
subst 23483 23485 23414 23513 23518
refl 23479
law 23520
subst 23482 23478 23414 23519 23521
+ 1775 22955
+ 5155 22991
= 23523 23524
spec 23506 64 23507
spec 23525 23405 23526
subst 23477 23479 23415 23522 23527
refl 23473
law 23529
subst 23476 23472 23415 23528 23530
+ 23331 1
+ 17 22991
= 23532 23533
spec 14088 2308 14089
spec 23534 23406 23535
subst 23411 23473 23416 23531 23536
subst 23411 23416 23329 23471 23537
* 51 22979
* 23398 22979
+ 23539 23540
* 51 23331
* 23401 23331
+ 23542 23543
= 23544 1
+ 22979 23540
+ 23331 23543
= 23547 23532
= 23543 1
+ 22921 22923
+ 23285 23550
+ 22941 22943
+ 23287 23552
= 23553 1
+ 8100 23550
+ 64 23555
+ 8000 23552
+ 5155 23557
= 23558 22955
+ 8000 22962
+ 22941 22969
= 23560 23561
+ 23030 1
+ 5 23563
= 23033 23564
all 23565
spec 34 8100 2833
spec 23566 22921 23567
spec 23562 22923 23568
refl 23556
law 23570
subst 23559 23555 23405 23569 23571
spec 23290 23550 23291
subst 23554 23556 23406 23572 23573
* 921 22979
+ 23295 23575
* 5 23331
* 7720 23331
+ 23577 23578
= 23579 1
+ 23285 23575
+ 23287 23578
= 23582 23288
= 23578 1
* 921 5
* 921 2308
+ 23585 23586
* 7720 17
* 7720 1775
+ 23588 23589
= 23590 1
+ 22921 23586
+ 22941 23589
= 23593 22962
= 23589 1
* 127 2308
* 1 23596
* 142 1775
* 5 23598
= 23599 59
= 23598 1
* 378 127
* 1352 142
= 23603 8021
refl 23602
law 23605
subst 23604 378 2308 8109 23606
= 1 23603
* 142 268
= 8087 23609
spec 8034 17 8035
spec 23610 127 23611
subst 23608 23602 23596 23612 23606
subst 23601 23602 23149 23607 23613
subst 23601 23149 22922 23154 23614
refl 23597
law 23616
subst 23600 23596 22922 23615 23617
spec 8116 2308 8118
subst 23595 23597 22923 23618 23619
refl 23592
law 23621
subst 23594 23586 22923 23620 23622
+ 1 23589
= 23590 23624
= 23588 1
* 1 163
* 5 161
= 23628 59
refl 23627
law 23630
subst 23629 163 5061 8024 23631
spec 8116 5 8118
subst 23626 23627 22921 23632 23633
refl 23587
law 23635
subst 23625 23585 22921 23634 23636
subst 23591 23592 23550 23623 23637
* 7720 25
+ 23588 8114
= 23639 23640
* 2298 8
* 2298 5
* 2298 1
+ 23643 23644
= 23642 23645
all 23646
spec 74 921 2833
spec 23647 5 23648
spec 23641 2308 23649
subst 23584 23587 23550 23638 23650
refl 23581
law 23652
subst 23583 23575 23550 23651 23653
+ 1 23578
= 23579 23655
refl 23576
law 23657
subst 23656 23295 23285 23300 23658
subst 23580 23581 23551 23654 23659
* 23401 1
+ 59 8114
= 23661 23662
spec 79 921 12308
spec 23663 22979 23664
subst 23549 23576 23551 23660 23665
subst 23549 23551 23406 23574 23666
refl 23546
law 23668
subst 23548 23540 23406 23667 23669
+ 1 23543
= 23544 23671
= 23542 1
* 51 2308
+ 749 23674
* 51 1775
+ 4507 23676
= 23677 1
+ 5 23674
+ 17 23676
= 23680 25
spec 56 2308 2833
refl 23679
law 23683
subst 23681 23674 2308 23682 23684
+ 1 23676
= 23677 23686
refl 23675
law 23688
subst 23687 749 5 4511 23689
subst 23678 23679 22979 23685 23690
* 51 25
+ 4507 55
= 23692 23693
spec 3145 5 3146
spec 23694 2308 23695
subst 23673 23675 22979 23691 23696
refl 23541
law 23698
subst 23672 23539 22979 23697 23699
subst 23545 23546 23407 23670 23700
* 23402 1
+ 55 23661
= 23702 23703
spec 3165 23398 3166
spec 23704 22979 23705
subst 23404 23541 23407 23701 23706
subst 23404 23407 23329 23538 23707
* 23399 475
* 23402 1353
= 23710 23702
refl 23709
law 23712
subst 23711 475 22979 23307 23713
* 1 1353
= 22918 23715
= 696 1
+ 23398 51
+ 23401 51
= 23719 1
+ 51 921
+ 1 23721
spec 4685 921 4687
+ 921 51
+ 1 23724
+ 7720 51
+ 5 23726
= 23727 8
+ 7720 1
+ 1 7720
= 23729 23730
spec 15 921 2833
spec 23731 51 23732
refl 23725
law 23734
subst 23728 23724 23721 23733 23735
+ 23401 1
+ 5 23729
= 23737 23738
spec 22 921 4702
spec 23739 51 23740
subst 23720 23725 23722 23736 23741
subst 23720 23722 23399 23723 23742
s 23398
= 1 23719
+ 23398 0
s 23746
+ 23401 0
s 23748
= 23749 208
add0 23398
law 23751
refl 23747
law 23753
subst 23750 23746 23398 23752 23754
addS 23398 0
law 23756
subst 23720 23747 23744 23755 23757
refl 23718
law 23759
subst 23745 23718 23744 23758 23760
= 696 208
= 598 1
* 6090 1
* 6144 5
= 23765 1
+ 55 268
+ 749 1324
= 23768 1
+ 1 268
+ 5 1324
= 23771 8
refl 23770
law 23773
subst 23772 268 921 8123 23774
+ 1 1324
= 23768 23776
refl 23767
law 23778
subst 23777 55 1 4520 23779
subst 23769 23770 23398 23775 23780
* 6144 1
+ 55 1326
= 23782 23783
spec 3165 127 3166
spec 23784 1 23785
subst 23766 23767 23398 23781 23786
= 598 64
refl 318
law 23789
subst 23788 313 6090 23278 23790
subst 23763 23764 23398 23787 23791
refl 474
law 23793
subst 23762 318 23398 23792 23794
subst 23717 23744 23718 23761 23795
subst 23717 23718 23399 23743 23796
refl 476
law 23798
subst 23716 474 23399 23797 23799
subst 23397 23709 23400 23714 23800
subst 23397 23400 23329 23708 23801
refl 477
law 23803
subst 23396 476 23329 23802 23804
subst 22920 23330 22929 23395 23805
subst 22920 22929 481 23325 23806
gen 23807
gen 23808
gen 23809
gen 23810
mp 486 22917 23811
intro 23812
imp 453 21752
all 23814
imp 23815 89
all 23816
imp 23817 89
imp 219 23818
all 23819
spec 23819 1 2833
spec 107 1 2833
mp 107 23821 23822
intro 23823
imp 317 21752
all 23825
imp 23826 89
all 23827
imp 23828 89
imp 409 23829
imp 23819 23830
all 23831
= 7 0
imp 23833 89
all 23834
imp 23835 89
imp 23836 464
all 23837
imp 23838 89
all 23839
imp 23840 89
imp 112 23841
ind 23819
s 5065
* 23844 1
* 333 0
s 23846
= 23845 23847
imp 23848 89
all 23849
imp 23850 89
imp 23836 23851
all 23852
spec 23839 0 2833
spec 196 1 2833
imp 112 201
imp 767 23856
spec 8336 0 8337
spec 23857 1 23858
mp 23836 23859 2833
mp 112 23860 16973
mp 195 23855 23861
intro 23862
dne 23863
intro 23864
gen 23865
mp 23853 23854 23866
intro 23867
intro 23868
mp 23842 23843 23869
spec 20983 5 20984
mp 117 23871 20986
mp 409 23872 2833
mp 219 2833 23873
* 20482 17
s 23875
= 21762 23876
imp 23877 89
all 23878
imp 23879 89
imp 8317 23880
all 23881
imp 23882 89
all 23883
imp 23884 89
= 4901 21944
imp 23886 89
all 23887
imp 23888 89
imp 23889 89
all 23890
* 544 5
= 23892 21955
imp 23893 89
all 23894
imp 23895 89
imp 23896 89
all 23897
imp 23898 89
imp 1176 23899
imp 16408 23900
imp 20480 23901
imp 1542 23902
imp 17410 1861
imp 259 23904
all 23905
* 715 5
s 21980
= 23907 23908
imp 23909 89
all 23910
imp 23911 89
imp 23912 89
all 23913
imp 23914 89
imp 409 23915
imp 8304 23916
imp 23906 23917
imp 8412 23918
all 23919
imp 393 1917
imp 259 23921
all 23922
* 964 5
* 19163 1
s 23925
= 23924 23926
imp 23927 89
all 23928
imp 23929 89
imp 23930 89
all 23931
imp 23932 89
imp 409 23933
imp 405 23934
imp 23923 23935
imp 8450 23936
all 23937
all 23938
spec 430 127 2833
spec 23939 17 23940
spec 23920 17 23941
spec 23903 5 23942
mp 389 23943 2833
mp 401 23944 2833
mp 8202 23945 16446
mp 986 23946 2833
* 22085 17
s 23948
= 22113 23949
imp 23950 89
all 23951
imp 23952 89
imp 18377 23953
all 23954
imp 23955 89
all 23956
imp 23957 89
= 7 819
imp 23959 89
all 23960
imp 23961 89
* 20738 1
* 20769 17
s 23964
= 23963 23965
imp 23966 89
all 23967
imp 23968 89
imp 23962 23969
all 23970
imp 23971 89
all 23972
imp 23973 89
* 142 23949
+ 23975 17
* 22085 23976
s 23977
= 22113 23978
imp 23979 89
all 23980
imp 23981 89
imp 18377 23982
all 23983
* 17 21944
+ 23985 1
spec 23972 23986 2833
* 964 1
= 23988 5
imp 23989 89
all 23990
imp 23991 89
s 22188
* 21811 23993
* 127 23993
+ 23995 5
* 20482 23996
s 23997
= 1 23978
* 22085 1
s 24000
* 142 24001
+ 24002 1
* 22085 24003
s 24004
* 22087 24001
= 24005 24006
* 20769 1
s 24008
* 5 24009
+ 24010 1
* 20769 24011
s 24012
* 20769 5
s 24014
* 24015 24009
= 24013 24016
all 24017
spec 441 20482 2833
spec 24018 127 24019
spec 24007 5 24020
refl 23998
law 24022
subst 23999 23998 23994 24021 24023
imp 8638 89
* 22087 23949
= 22113 24026
imp 24027 89
all 24028
imp 24029 89
* 20769 394
s 24031
= 23988 24032
imp 24033 89
all 24034
imp 24035 89
* 24032 5
= 23988 24037
imp 24038 89
all 24039
imp 24040 89
imp 24036 24041
= 22037 17
imp 24043 89
all 24044
imp 24045 89
= 22037 69
imp 24047 89
all 24048
imp 24049 89
imp 24046 24050
all 24051
* 208 542
s 24053
spec 279 24054 2833
spec 24052 21811 24055
spec 24042 23993 24056
= 23963 24032
imp 24058 89
all 24059
imp 24060 89
imp 14887 24061
spec 24062 1 2833
spec 224 142 21706
spec 281 142 8318
mp 18377 24065 2833
mp 3921 24064 24066
mp 24025 24067 2833
mp 1361 24063 24068
mp 22117 24057 24069
mp 24030 2833 24070
intro 24071
* 20769 127
s 24073
* 24032 24074
= 23963 24075
imp 24076 89
all 24077
imp 24078 89
subst 1243 1 142 2833 3642
* 819 720
s 24081
* 24082 1
= 24083 5
imp 24084 89
all 24085
imp 24086 89
* 23993 21811
= 1 24026
* 22087 1
* 1 22087
= 24090 24091
spec 66 21811 2833
spec 24092 23993 24093
refl 23994
law 24095
subst 24089 23994 24088 24094 24096
* 19133 1
= 24098 23949
imp 24099 89
all 24100
imp 24101 89
= 24083 24074
imp 24103 89
all 24104
imp 24105 89
* 24074 5
= 24083 24107
imp 24108 89
all 24109
imp 24110 89
imp 24106 24111
* 2121 969
s 24113
* 24114 1
= 24115 17
imp 24116 89
all 24117
imp 24118 89
= 24115 69
imp 24120 89
all 24121
imp 24122 89
imp 24119 24123
all 24124
spec 279 19105 2833
spec 24125 23993 24126
spec 24112 21811 24127
* 19105 17
= 24129 23993
spec 24100 17 2833
mp 24130 24131 2833
intro 24132
mp 24102 24128 24133
subst 24087 24088 23994 24097 24134
subst 24079 142 1 24080 24135
mp 24030 2833 24136
intro 24137
mp 24025 24072 24138
intro 24139
dne 24140
subst 23992 23994 23998 24024 24141
intro 24142
gen 24143
mp 23984 23987 24144
intro 24145
mp 23974 2833 24146
intro 24147
gen 24148
mp 23888 2833 24149
intro 24150
dne 24151
mp 23958 2833 24152
intro 24153
gen 24154
mp 23891 23947 24155
intro 24156
dne 24157
mp 23885 2833 24158
intro 24159
gen 24160
mp 23817 23874 24161
intro 24162
dne 24163
intro 24164
intro 24165
gen 24166
mp 23832 23870 24167
mp 23820 23824 24168
intro 24169
intro 24170
gen 24171
gen 24172
mp 473 23813 24173
intro 24174
s 163
* 17 24176
+ 24177 5
* 127 24178
s 24179
= 24180 1
* 5 11931
* 1 24182
+ 5058 5155
+ 24183 24184
+ 51 24185
s 378
* 24187 24176
= 1 24188
= 24188 1
+ 51 5155
+ 51 5058
* 24191 24192
+ 51 2308
+ 51 5061
* 24194 24195
= 24196 1
+ 24183 5155
+ 24192 24198
* 5 22922
+ 24200 2308
+ 24195 24201
= 24202 1
+ 5058 24198
+ 51 24204
+ 5061 24201
+ 51 24206
= 24207 246
+ 24200 1
+ 5061 24209
+ 5061 1
+ 24200 24211
= 24210 24212
+ 2303 8
+ 2303 1
+ 5 24215
= 24214 24216
all 24217
spec 34 5058 2833
spec 24218 24183 24219
spec 24213 5155 24220
refl 24205
law 24222
subst 24208 24204 24185 24221 24223
+ 24195 1
+ 51 24211
= 24225 24226
spec 3038 5058 3039
spec 24227 24198 24228
subst 24203 24205 24186 24224 24229
* 51 24192
* 5155 24192
+ 24231 24232
* 51 24195
* 2308 24195
+ 24234 24235
= 24236 1
+ 24192 24232
+ 24195 24235
= 24239 24225
= 24235 1
+ 5155 24183
+ 2308 1
+ 1 2308
= 24243 24244
spec 15 5155 2833
spec 24245 24183 24246
* 5155 5058
+ 23212 24248
* 2308 51
* 2308 5061
+ 24250 24251
= 24252 1
+ 5155 24248
+ 2308 24251
= 24255 24243
= 24251 1
* 1 11931
* 5 24258
* 5 1124
* 17 24260
= 24261 1
* 64 11931
spec 23221 11931 23222
* 59 11931
* 69 1124
* 1 1124
= 24266 24267
= 70 5058
spec 66 5 2833
spec 24269 1 24270
refl 24265
law 24272
subst 24268 59 64 24271 24273
= 1 24266
spec 8015 1 8016
spec 84 11931 24276
subst 24275 24265 24259 24277 24273
subst 24262 24265 24263 24274 24278
subst 24262 24263 24183 24264 24279
* 17 5058
* 5 24281
* 127 5061
* 17 24283
= 24284 70
= 24283 1
* 5058 17
spec 8146 17 8147
* 70 17
* 163 127
= 24290 921
refl 24289
law 24292
subst 24291 70 5058 7619 24293
= 1 24290
spec 8014 17 8157
subst 24295 24289 24281 24296 24293
subst 24286 24289 24287 24294 24297
subst 24286 24287 24258 24288 24298
refl 24282
law 24300
subst 24285 24281 24258 24299 24301
spec 13253 5058 13254
subst 24257 24282 24259 24302 24303
subst 24257 24259 24183 24280 24304
refl 24254
law 24306
subst 24256 24248 24183 24305 24307
+ 1 24251
= 24252 24309
spec 53 5155 2833
refl 24249
law 24312
subst 24310 23212 5155 24311 24313
subst 24253 24254 24242 24308 24314
* 2308 246
+ 24250 8139
= 24316 24317
* 1775 8
+ 8002 8167
= 24319 24320
all 24321
spec 74 5155 2833
spec 24322 51 24323
spec 24318 5058 24324
subst 24241 24249 24242 24315 24325
subst 24241 24242 24198 24247 24326
refl 24238
law 24328
subst 24240 24232 24198 24327 24329
+ 1 24235
= 24236 24331
= 24234 1
* 51 5058
+ 3124 24334
* 51 5061
+ 3124 24336
= 24337 1
+ 51 24334
+ 51 24336
= 24340 246
spec 56 5058 2833
refl 24339
law 24343
subst 24341 24334 5058 24342 24344
+ 1 24336
= 24337 24346
refl 24335
law 24348
subst 24347 3124 51 3129 24349
subst 24338 24339 24192 24345 24350
spec 3141 5058 3147
subst 24333 24335 24192 24351 24352
refl 24233
law 24354
subst 24332 24231 24192 24353 24355
subst 24237 24238 24199 24330 24356
* 24194 1
+ 55 8139
= 24358 24359
spec 3165 5155 3166
spec 24360 24192 24361
subst 24197 24233 24199 24357 24362
subst 24197 24199 24186 24230 24363
* 24191 432
* 24194 24176
= 24366 24358
= 24176 1
+ 5058 51
= 24211 5078
spec 15 5058 2833
spec 24370 51 24371
s 5058
+ 5061 51
= 1 24374
= 24374 1
+ 5058 0
s 24377
+ 5061 0
s 24379
= 24380 208
add0 5058
law 24382
refl 24378
law 24384
subst 24381 24377 5058 24383 24385
addS 5058 0
law 24387
subst 24376 24378 24373 24386 24388
refl 24369
law 24390
subst 24375 24369 24373 24389 24391
= 24176 208
refl 432
law 24394
subst 24393 70 5058 7619 24395
subst 24368 24373 24369 24392 24396
subst 24368 24369 24192 24372 24397
refl 24365
law 24399
subst 24367 432 24192 24398 24400
* 1 24176
= 24188 24402
= 24187 1
+ 5155 51
spec 24245 51 24246
s 5155
+ 2308 51
= 1 24408
= 24408 1
+ 5155 0
s 24411
+ 2308 0
s 24413
= 24414 208
add0 5155
law 24416
refl 24412
law 24418
subst 24415 24411 5155 24417 24419
addS 5155 0
law 24421
subst 24410 24412 24407 24420 24422
refl 24405
law 24424
subst 24409 24405 24407 24423 24425
= 24187 208
refl 437
law 24428
subst 24427 69 5155 7384 24429
subst 24404 24407 24405 24426 24430
subst 24404 24405 24191 24406 24431
refl 438
law 24433
subst 24403 437 24191 24432 24434
subst 24190 24365 24193 24401 24435
subst 24190 24193 24186 24364 24436
subst 24189 438 24186 24437 24434
+ 24185 51
+ 5061 2308
+ 24200 24440
+ 24441 51
= 24442 1
+ 51 24184
+ 24183 24444
+ 24200 246
+ 51 24209
= 24446 24447
* 17 22942
+ 24449 8
+ 24449 1
+ 5 24451
= 24450 24452
all 24453
spec 34 24183 2833
spec 24454 51 24455
spec 24448 24184 24456
+ 24184 51
+ 24183 24458
+ 24440 51
+ 24200 24460
= 24461 24209
= 24460 1
+ 5058 24191
+ 5061 246
= 24465 24226
spec 24218 51 24219
spec 24466 5155 24467
+ 5058 24405
+ 5061 24408
= 24470 24211
refl 24469
law 24472
subst 24471 24405 24191 24406 24473
+ 24440 1
+ 5061 24243
= 24475 24476
+ 2303 5
+ 24478 1
= 24479 24214
all 24480
spec 23 5058 2833
spec 24481 5155 24482
spec 24477 51 24483
subst 24463 24469 24464 24474 24484
subst 24463 24464 24444 24468 24485
refl 24459
law 24487
subst 24462 24458 24444 24486 24488
+ 24441 1
+ 24200 24475
= 24490 24491
+ 24449 5
+ 24493 1
= 24494 24450
all 24495
spec 23 24183 2833
spec 24496 24184 24497
spec 24492 51 24498
subst 24443 24459 24445 24489 24499
subst 24443 24445 24186 24457 24500
s 24185
= 1 24442
+ 24185 0
s 24504
+ 24441 0
s 24506
= 24507 208
add0 24185
law 24509
refl 24505
law 24511
subst 24508 24504 24185 24510 24512
addS 24185 0
law 24514
subst 24443 24505 24502 24513 24515
refl 24439
law 24517
subst 24503 24439 24502 24516 24518
= 24180 208
= 24179 1
* 1 5155
+ 24522 5
+ 1 24523
* 17 24524
* 5 2308
+ 24526 17
+ 5 24527
* 127 24528
= 24529 1
* 17 24523
+ 70 24531
* 127 24527
+ 163 24533
= 24534 1
+ 5058 24531
+ 5061 24533
= 24537 24211
= 24533 1
* 17 24522
+ 24540 69
* 127 24526
+ 24542 378
= 24543 1
+ 24183 69
+ 24200 378
= 24546 24209
refl 24545
law 24548
subst 24547 69 5155 7384 24549
+ 1 378
= 24543 24551
= 24542 1
* 17 5155
* 1 24554
* 5 23596
= 24556 59
= 23596 1
* 5155 17
spec 13253 17 13254
* 69 17
= 23602 921
refl 24561
law 24563
subst 24562 69 5155 7384 24564
= 1 23602
spec 13263 17 13264
subst 24566 24561 24554 24567 24564
subst 24558 24561 24559 24565 24568
subst 24558 24559 24182 24560 24569
refl 24555
law 24571
subst 24557 24554 24182 24570 24572
* 5058 5155
spec 8146 5155 8147
* 70 5155
* 163 2308
= 24577 8100
refl 24576
law 24579
subst 24578 70 5058 7619 24580
= 1 24577
spec 8014 5155 8157
subst 24582 24576 24540 24583 24580
subst 24553 24576 24574 24581 24584
subst 24553 24574 24555 24575 24585
subst 24553 24555 24183 24573 24586
refl 24541
law 24588
subst 24552 24540 24183 24587 24589
subst 24544 24545 24198 24550 24590
+ 24526 1
* 127 24592
+ 24542 268
= 24593 24594
spec 23127 24522 23128
spec 24595 5 24596
subst 24539 24541 24198 24591 24597
refl 24536
law 24599
subst 24538 24531 24198 24598 24600
+ 1 24533
= 24534 24602
refl 24532
law 24604
subst 24603 70 5058 7619 24605
subst 24535 24536 24204 24601 24606
spec 23127 1 23128
spec 22367 24523 24608
subst 24530 24532 24204 24607 24609
subst 24530 24204 24185 24221 24610
= 24179 268
= 24178 1
+ 24523 1
+ 24527 5
= 24615 1
+ 24522 13
+ 24526 8
+ 5 24592
= 24618 24619
* 17 1775
+ 24621 8
+ 24621 1
+ 5 24623
= 24622 24624
all 24625
spec 34 24522 2833
spec 24626 1 24627
spec 24620 5 24628
+ 24522 8
+ 24526 18
= 24631 24592
refl 24630
law 24633
subst 24632 8 13 4518 24634
+ 24527 1
+ 24526 25
= 24636 24637
+ 24621 5
+ 24639 1
= 24640 24622
all 24641
spec 23 24522 2833
spec 24642 5 24643
spec 24638 1 24644
subst 24616 24630 24617 24635 24645
subst 24616 24617 24524 24629 24646
= 24178 13
= 24177 1
* 5 24192
* 17 24195
= 24651 1
+ 5 24522
spec 4516 24522 4517
* 5 5058
+ 12157 24655
* 17 5061
+ 7536 24657
= 24658 1
+ 5 24655
+ 17 24657
= 24661 25
= 24657 1
* 64 17
spec 23221 17 23222
* 59 17
* 69 127
= 24667 921
refl 24666
law 24669
subst 24668 59 64 24271 24670
= 1 24667
spec 84 17 24276
subst 24672 24666 24655 24673 24670
subst 24663 24666 24664 24671 24674
subst 24663 24664 24522 24665 24675
refl 24660
law 24677
subst 24662 24655 24522 24676 24678
+ 1 24657
= 24658 24680
refl 24656
law 24682
subst 24681 12157 5 22377 24683
subst 24659 24660 24653 24679 24684
spec 22384 5058 22385
subst 24652 24656 24653 24685 24686
subst 24652 24653 24523 24654 24687
= 24177 70
refl 433
law 24690
subst 24689 432 24192 24398 24691
subst 24649 24650 24523 24688 24692
refl 434
law 24694
subst 24648 433 24523 24693 24695
subst 24613 24614 24524 24647 24696
refl 435
law 24698
subst 24612 434 24524 24697 24699
subst 24521 24525 24185 24611 24700
refl 436
law 24702
subst 24520 435 24185 24701 24703
subst 24181 24502 24439 24519 24704
subst 24181 24439 24186 24501 24705
subst 24181 24186 438 24438 24706
gen 24707
gen 24708
gen 24709
mp 442 24175 24710
intro 24711
* 9719 5
* 19105 1
s 24714
= 24713 24715
imp 24716 89
all 24717
imp 24718 89
imp 24719 89
all 24720
imp 24721 89
= 58 394
imp 24723 89
all 24724
spec 20479 208 2833
spec 250 1 2833
mp 250 24726 24727
= 128 142
imp 24729 89
all 24730
imp 24731 89
spec 8325 127 8338
+ 208 5
= 24734 17
spec 451 5 2833
+ 6 17
= 24737 1
+ 51 13
+ 183 5
= 1 24740
= 24740 1
+ 6088 5
= 24743 1
+ 51 18
= 24745 246
refl 3036
law 24747
subst 24746 8 13 4518 24748
spec 13999 1 14000
subst 24744 3036 24739 24749 24750
= 24740 13
refl 7
law 24753
subst 24752 6 3034 14057 24754
subst 24742 3035 24739 24751 24755
subst 24741 7 24739 24756 24754
+ 246 5
spec 3038 1 3039
spec 3037 5 24759
= 24737 42
refl 24734
law 24762
subst 24761 208 246 5107 24763
subst 24738 24758 24739 24760 24764
subst 24738 24739 7 24757 24765
subst 24738 7 17 2833 24766
mp 24735 24736 24767
intro 24768
mp 453 24733 24769
mp 24732 24770 2833
mp 1176 24728 24771
* 20621 5
s 24098
= 24773 24774
imp 24775 89
all 24776
imp 24777 89
imp 24778 89
all 24779
imp 24780 89
* 9719 1
* 9718 9718
* 9718 24783
s 24784
= 24782 24785
imp 24786 89
all 24787
= 246 9718
imp 24789 89
all 24790
imp 24791 89
spec 376 410 2833
= 246 598
imp 24794 89
all 24795
imp 24796 89
imp 259 24797
imp 14667 24798
spec 266 183 2833
spec 24799 394 24800
mp 14663 24801 21922
mp 8412 24802 2833
mp 24792 24793 24803
* 593 720
s 24805
* 24806 5
s 24083
= 24807 24808
imp 24809 89
all 24810
imp 24811 89
imp 24812 89
all 24813
imp 24814 89
* 591 17
* 591 20620
* 24816 24817
+ 24818 5
* 20621 24819
= 24820 24774
imp 24821 89
all 24822
imp 24823 89
* 313 9718
* 2989 24825
+ 24826 1
spec 24813 24827 2833
* 9719 24827
* 19105 24826
s 24830
= 24829 24831
spec 24822 24826 2833
= 24820 1
* 9719 24826
+ 24835 24782
* 20621 24818
+ 24837 24773
= 24838 1
+ 24835 24785
* 20620 20620
* 20620 24841
s 24842
+ 24837 24843
= 24844 1
* 543 24826
s 24846
+ 24835 24847
* 19043 24818
s 24849
+ 24837 24850
= 24851 1
+ 9719 543
* 24853 24826
s 24854
+ 20621 19043
* 24856 24818
s 24857
* 1 24818
s 24859
= 24858 24860
= 1 19133
= 19133 1
+ 313 183
* 24864 542
s 24865
+ 591 313
* 24867 549
s 24868
= 24869 1
+ 9718 543
s 24871
= 1 24856
+ 20621 1
+ 20620 1
s 24875
= 24874 24876
spec 11 9718 2833
spec 24877 543 24878
refl 24853
law 24880
subst 24873 24853 24872 24879 24881
= 24869 208
* 24867 1
+ 601 318
= 24884 24885
+ 593 5
* 24887 1
+ 21203 59
= 24888 24889
all 24890
spec 80 313 2833
spec 24891 183 24892
spec 24886 542 24893
refl 24866
law 24895
subst 24883 24865 24871 24894 24896
subst 24870 24872 24853 24882 24897
s 13130
= 19133 24899
+ 313 17
s 24901
= 1 24867
addS 313 17
law 24904
refl 24864
law 24906
subst 24903 24864 24902 24905 24907
= 593 208
+ 591 127
= 1 24910
refl 24901
law 24912
subst 24911 24901 142 2833 24913
refl 591
law 24915
subst 24909 142 24901 24914 24916
subst 22511 24902 24864 24908 24917
refl 19105
law 24919
subst 24900 591 24864 24918 24920
subst 24863 24866 24853 24898 24921
subst 24862 19105 24853 24922 24920
refl 24855
law 24924
subst 24861 24853 19105 24923 24925
+ 24835 24846
s 24927
+ 24837 24849
s 24929
= 24930 208
= 1 24857
* 24856 1
* 20621 1
* 19043 1
+ 24934 24935
= 24933 24936
+ 24806 5
* 24938 1
* 24806 1
+ 24940 59
= 24939 24941
all 24942
spec 80 9719 2833
spec 24943 543 24944
spec 24937 24826 24945
refl 24854
law 24947
subst 24932 24854 24927 24946 24948
refl 24928
law 24950
subst 24931 24927 24854 24949 24951
addS 24835 24846
law 24953
subst 24852 24928 24855 24952 24954
subst 24852 24855 24831 24926 24955
+ 24837 208
= 24844 24957
= 1 24849
= 24849 1
* 183 2989
* 542 24825
* 24961 24962
* 549 24817
* 1 24964
= 24965 24842
* 313 24816
= 1 24967
= 24967 1
* 313 17430
* 313 17
* 591 24971
= 24972 601
refl 24970
law 24974
subst 24973 17430 542 2833 24975
+ 24526 5061
+ 5155 24977
+ 5 24978
= 1 24972
= 24972 1
+ 5 5155
* 6090 24982
* 6144 22924
= 24984 1
+ 24982 24977
+ 22924 1
+ 17 24243
= 24987 24988
spec 14088 5155 14089
spec 24989 24977 24990
* 51 24982
* 127 24982
+ 24992 24993
* 51 22924
* 142 22924
+ 24995 24996
= 24997 1
+ 24982 24993
+ 22924 24996
= 25000 24987
= 24996 1
+ 5061 24526
+ 1 2303
= 24215 25004
spec 15 5061 2833
spec 25005 24526 25006
* 127 5155
+ 163 25008
* 142 2308
+ 161 25010
= 25011 1
+ 5061 25008
+ 2303 25010
= 25014 24215
= 25010 1
* 5 378
* 17 1352
= 25018 70
refl 25017
law 25020
subst 25019 378 2308 8109 25021
* 5061 17
spec 8011 17 8017
* 163 17
* 161 127
= 25026 921
refl 25025
law 25028
subst 25027 163 5061 8024 25029
= 1 25026
spec 8030 17 8036
subst 25031 25025 25008 25032 25029
subst 25016 25025 25023 25030 25033
subst 25016 25023 25017 25024 25034
subst 25016 25017 24526 25022 25035
refl 25013
law 25037
subst 25015 25008 24526 25036 25038
+ 1 25010
= 25011 25040
refl 25009
law 25042
subst 25041 163 5061 8024 25043
subst 25012 25013 25003 25039 25044
* 142 25
+ 161 1326
= 25046 25047
* 394 8
+ 1410 1413
= 25049 25050
all 25051
spec 74 127 2833
spec 25052 5 25053
spec 25048 5155 25054
subst 25002 25009 25003 25045 25055
subst 25002 25003 24977 25007 25056
refl 24999
law 25058
subst 25001 24993 24977 25057 25059
+ 1 24996
= 24997 25061
= 24995 1
* 51 5155
+ 749 25064
+ 4507 23674
= 25066 1
+ 5 25064
+ 17 23674
= 25069 25
spec 56 5155 2833
refl 25068
law 25072
subst 25070 25064 5155 25071 25073
+ 1 23674
= 25066 25075
refl 25065
law 25077
subst 25076 749 5 4511 25078
subst 25067 25068 24982 25074 25079
spec 23694 5155 23695
subst 25063 25065 24982 25080 25081
refl 24994
law 25083
subst 25062 24992 24982 25082 25084
subst 24998 24999 24986 25060 25085
spec 23784 24982 23785
subst 24985 24994 24986 25086 25087
subst 24985 24986 24979 24991 25088
* 6090 17430
* 6144 24971
= 25091 23782
= 24971 1
* 6088 5
* 6090 17
= 25095 1
+ 749 69
+ 4507 378
= 25098 1
+ 5 69
+ 17 378
= 25101 25
refl 25100
law 25103
subst 25102 69 5155 7384 25104
= 25098 24551
refl 25097
law 25107
subst 25106 749 5 4511 25108
subst 25099 25100 24982 25105 25109
= 23764 23767
spec 3165 17 3166
spec 25111 5 25112
subst 25096 25097 24982 25110 25113
= 24971 5058
refl 17430
law 25116
subst 25115 183 6088 6134 25117
subst 25093 25094 24982 25114 25118
refl 25090
law 25120
subst 25092 17430 24982 25119 25121
* 1 24971
= 24972 25123
subst 25124 313 6090 23278 24975
subst 24981 25090 24983 25122 25125
subst 24981 24983 24979 25089 25126
subst 24980 24970 24979 25127 24975
+ 5 5061
* 6088 25129
+ 17 2303
* 6090 25131
= 25132 1
+ 5155 24526
+ 25129 25134
+ 2308 24621
+ 25131 25136
= 25137 1
+ 5061 25134
+ 5 25139
+ 2303 25136
+ 17 25141
= 25142 25
= 25141 1
+ 5155 25003
+ 2303 24621
+ 2308 25146
= 25147 24243
refl 25145
law 25149
subst 25148 25003 24977 25007 25150
+ 2303 24243
+ 2308 24215
= 25152 25153
+ 1019 8
+ 1019 1
+ 5 25156
= 25155 25157
all 25158
spec 34 5061 2833
spec 25159 5155 25160
spec 25154 24526 25161
subst 25144 25145 24978 25151 25162
refl 25140
law 25164
subst 25143 25139 24978 25163 25165
+ 25131 1
+ 17 24215
= 25167 25168
spec 14088 5061 14089
spec 25169 25134 25170
subst 25138 25140 24979 25166 25171
* 51 25129
* 17 25129
+ 25173 25174
* 51 25131
* 127 25131
+ 25176 25177
= 25178 1
+ 25129 25174
+ 25131 25177
= 25181 25167
= 25177 1
+ 69 24657
* 127 2303
+ 378 25185
= 25186 1
+ 5155 24657
+ 2308 25185
= 25189 24243
= 25185 1
* 5155 127
spec 13253 127 13254
* 378 142
= 25194 8021
refl 24667
law 25196
subst 25195 69 5155 7384 25197
= 1 25194
spec 13263 127 13264
subst 25199 24667 24657 25200 25197
subst 25191 24667 25192 25198 25201
subst 25191 25192 24526 25193 25202
refl 25188
law 25204
subst 25190 24657 24526 25203 25205
+ 1 25185
= 25186 25207
refl 25184
law 25209
subst 25208 69 5155 7384 25210
subst 25187 25188 25134 25206 25211
* 127 25
+ 378 268
= 25213 25214
spec 23127 5 23128
spec 25215 5061 25216
subst 25183 25184 25134 25212 25217
refl 25180
law 25219
subst 25182 25174 25134 25218 25220
+ 1 25177
= 25178 25222
= 25176 1
+ 749 24336
* 51 2303
+ 4507 25226
= 25227 1
+ 5 24336
+ 17 25226
= 25230 25
spec 56 5061 2833
refl 25229
law 25233
subst 25231 24336 5061 25232 25234
+ 1 25226
= 25227 25236
refl 25225
law 25238
subst 25237 749 5 4511 25239
subst 25228 25229 25129 25235 25240
spec 23694 5061 23695
subst 25224 25225 25129 25241 25242
refl 25175
law 25244
subst 25223 25173 25129 25243 25245
subst 25179 25180 25135 25221 25246
spec 25111 25129 25112
subst 25133 25175 25135 25247 25248
subst 25133 25135 24979 25172 25249
* 6088 2989
* 6090 24816
= 25252 23764
= 24816 1
* 6090 5
* 6144 17
= 25256 1
+ 749 163
+ 4507 161
= 25259 1
+ 5 163
+ 17 161
= 25262 25
refl 25261
law 25264
subst 25263 163 5061 8024 25265
+ 1 161
= 25259 25267
refl 25258
law 25269
subst 25268 749 5 4511 25270
subst 25260 25261 25129 25266 25271
spec 23784 5 23785
subst 25257 25258 25129 25272 25273
= 24816 5058
refl 2989
law 25276
subst 25275 313 6090 23278 25277
subst 25254 25255 25129 25274 25278
refl 25251
law 25280
subst 25253 2989 25129 25279 25281
* 1 24816
= 24967 25283
refl 24961
law 25285
subst 25284 183 6088 6134 25286
subst 24969 25251 25130 25282 25287
subst 24969 25130 24979 25250 25288
subst 24969 24979 24970 25128 25289
subst 24969 24970 9718 24976 25290
subst 24968 24961 9718 25291 25286
* 20620 1
= 25293 24842
= 1 24964
= 24964 1
* 542 313
* 25297 9718
* 549 591
* 25299 20620
* 1 20620
= 25300 25301
spec 13131 313 13132
refl 25298
law 25304
subst 25302 25297 9718 25303 25305
= 1 25300
* 25299 1
* 549 601
= 25308 25309
spec 13158 313 13159
spec 25310 9718 25311
subst 25307 25298 24962 25312 25305
subst 25296 25298 24783 25306 25313
refl 24962
law 25315
subst 25295 24962 24783 25314 25316
refl 24784
law 25318
subst 25294 24783 24962 25317 25319
subst 24966 9718 24961 25292 25320
* 24816 1
* 19043 25322
* 24967 2801
= 25323 25324
* 19089 59
* 598 8593
= 25326 25327
all 25328
* 11164 59
* 894 70
= 25330 25331
all 25332
all 25333
spec 384 183 2833
spec 25334 542 25335
spec 25329 2989 25336
spec 25325 24825 25337
subst 24960 24963 24784 25321 25338
refl 24846
law 25340
subst 24959 24846 24784 25339 25341
refl 24840
law 25343
subst 24958 24784 24846 25342 25344
subst 24845 24848 24831 24956 25345
+ 24837 1
= 24838 25347
refl 24836
law 25349
subst 25348 24782 24785 2833 25350
subst 24839 24840 24831 25346 25351
+ 24818 1
* 20621 25353
+ 24837 24934
= 25354 25355
* 24806 8
+ 24807 24940
= 25357 25358
all 25359
spec 74 9719 2833
spec 25360 24826 25361
spec 25356 1 25362
subst 24834 24836 24831 25352 25363
mp 24832 24833 25364
intro 25365
mp 24824 24828 25366
intro 25367
mp 24815 2833 25368
intro 25369
gen 25370
mp 24788 24804 25371
intro 25372
dne 25373
mp 24781 2833 25374
intro 25375
gen 25376
mp 24725 24772 25377
intro 25378
dne 25379
mp 24722 2833 25380
intro 25381
gen 25382
mp 408 2833 25383
intro 25384
dne 25385
intro 25386
intro 25387
intro 25388
intro 25389
gen 25390
gen 25391
gen 25392
gen 25393
mp 431 24712 25394
intro 25395
* 1352 69
= 25397 1
* 127 83
* 127 69
* 142 25400
= 25401 1
* 127 23220
* 161 163
= 1 25404
spec 8030 70 8036
refl 380
law 25407
subst 25405 380 25403 25406 25408
= 25401 1326
= 25400 1
* 17 163
= 1 25412
= 25412 1
= 25412 70
refl 23220
law 25416
subst 25415 70 5058 7619 25417
subst 25414 24655 24522 24676 25418
subst 25413 23220 24522 25419 25417
* 17 64
= 25008 1
* 1 69
= 25017 59
refl 25423
law 25425
subst 25424 69 5155 7384 25426
* 5058 5
spec 8146 5 8147
* 70 5
= 25025 5058
refl 25430
law 25432
subst 25431 70 5058 7619 25433
= 1 25025
spec 8014 5 8157
subst 25435 25430 25421 25436 25433
subst 25422 25430 25428 25434 25437
subst 25422 25428 25423 25429 25438
subst 25422 25423 24522 25427 25439
= 25400 268
refl 83
law 25442
subst 25441 59 64 24271 25443
subst 25411 25421 24522 25440 25444
subst 25411 24522 23220 25420 25445
refl 25399
law 25447
subst 25410 83 23220 25446 25448
subst 25402 25403 380 25409 25449
spec 23610 59 23611
subst 25398 25399 380 25450 25451
gen 25452
gen 25453
gen 25454
gen 25455
mp 385 25396 25456
intro 25457
* 17 11931
s 25459
= 17433 25460
imp 25461 89
all 25462
imp 25463 89
s 59
* 6 25465
= 25466 371
spec 25462 25465 2833
s 64
* 208 25469
* 1 11936
s 25471
= 25470 25472
* 6 5
s 25474
* 1864 25475
= 25476 1
+ 11936 25471
+ 11936 25478
+ 11936 25479
+ 1 25480
+ 1 25481
+ 1 25482
+ 51 25483
+ 51 25484
* 208 208
* 208 25486
s 25487
* 6 6
* 6 25489
s 25490
= 1 25491
= 25491 1
+ 25484 51
+ 369 370
+ 369 25495
+ 369 25496
+ 5 25497
+ 5 25498
+ 5 25499
+ 51 25500
+ 25501 51
= 25502 1
+ 25483 51
+ 51 25504
+ 25500 51
+ 51 25506
= 25507 246
= 25506 1
+ 51 25482
+ 1 25510
spec 4685 25482 4687
+ 25482 51
+ 1 25513
+ 25499 51
+ 5 25515
= 25516 8
= 25515 1
+ 51 25481
+ 1 25519
spec 4685 25481 4687
+ 25481 51
+ 1 25522
+ 25498 51
+ 5 25524
= 25525 8
= 25524 1
+ 51 25480
+ 1 25528
spec 4685 25480 4687
+ 25480 51
+ 1 25531
+ 25497 51
+ 5 25533
= 25534 8
= 25533 1
+ 51 25479
+ 11936 25537
+ 369 246
+ 51 11985
= 25539 25540
spec 11992 51 11993
spec 25541 25479 25542
+ 25479 51
+ 11936 25544
+ 25496 51
+ 369 25546
= 25547 11985
= 25546 1
+ 51 25478
+ 11936 25550
spec 25541 25478 25542
+ 25478 51
+ 11936 25553
+ 25495 51
+ 369 25555
= 25556 11985
= 25555 1
+ 51 25471
+ 11936 25559
spec 25541 25471 25542
+ 25471 51
+ 11936 25562
+ 370 51
+ 369 25564
= 25565 11985
+ 370 1
+ 1 370
= 25567 25568
spec 15 25471 2833
spec 25569 51 25570
refl 25563
law 25572
subst 25566 25562 25559 25571 25573
+ 25495 1
+ 369 25567
= 25575 25576
spec 12248 25471 12249
spec 25577 51 25578
subst 25558 25563 25560 25574 25579
subst 25558 25560 25550 25561 25580
refl 25554
law 25582
subst 25557 25553 25550 25581 25583
+ 25496 1
+ 369 25575
= 25585 25586
spec 12248 25478 12249
spec 25587 51 25588
subst 25549 25554 25551 25584 25589
subst 25549 25551 25537 25552 25590
refl 25545
law 25592
subst 25548 25544 25537 25591 25593
+ 25497 1
+ 369 25585
= 25595 25596
spec 12248 25479 12249
spec 25597 51 25598
subst 25536 25545 25538 25594 25599
subst 25536 25538 25528 25543 25600
refl 25532
law 25602
subst 25535 25531 25528 25601 25603
+ 25498 1
+ 5 25595
= 25605 25606
spec 22 25480 4702
spec 25607 51 25608
subst 25527 25532 25529 25604 25609
subst 25527 25529 25519 25530 25610
refl 25523
law 25612
subst 25526 25522 25519 25611 25613
+ 25499 1
+ 5 25605
= 25615 25616
spec 22 25481 4702
spec 25617 51 25618
subst 25518 25523 25520 25614 25619
subst 25518 25520 25510 25521 25620
refl 25514
law 25622
subst 25517 25513 25510 25621 25623
+ 25500 1
+ 5 25615
= 25625 25626
spec 22 25482 4702
spec 25627 51 25628
subst 25509 25514 25511 25624 25629
subst 25509 25511 25484 25512 25630
refl 25505
law 25632
subst 25508 25504 25484 25631 25633
+ 25501 1
+ 51 25625
= 25635 25636
spec 3038 25483 3039
spec 25637 51 25638
subst 25503 25505 25485 25634 25639
s 25484
= 1 25502
+ 25484 0
s 25643
+ 25501 0
s 25645
= 25646 208
add0 25484
law 25648
refl 25644
law 25650
subst 25647 25643 25484 25649 25651
addS 25484 0
law 25653
subst 25503 25644 25641 25652 25654
refl 25494
law 25656
subst 25642 25494 25641 25655 25657
= 25491 208
= 25490 1
+ 1 11951
+ 51 25661
* 246 25662
+ 5 11953
+ 51 25664
* 3034 25665
= 25666 1
+ 1 25479
+ 25662 25668
+ 5 25496
+ 25665 25670
= 25671 1
+ 25661 25668
+ 51 25673
+ 25664 25670
+ 51 25675
= 25676 246
= 25675 1
+ 11951 25668
+ 1 25679
+ 11953 25670
+ 5 25681
= 25682 8
= 25681 1
+ 11936 25668
+ 1 25685
+ 369 25670
+ 5 25687
= 25688 8
spec 11987 25479 11994
refl 25686
law 25691
subst 25689 25685 25481 25690 25692
spec 12010 25668 12011
subst 25684 25686 25482 25693 25694
refl 25680
law 25696
subst 25683 25679 25482 25695 25697
+ 25664 1
+ 5 12009
= 25699 25700
spec 22 11951 4702
spec 25701 25668 25702
subst 25678 25680 25483 25698 25703
refl 25674
law 25705
subst 25677 25673 25483 25704 25706
+ 25665 1
+ 51 25699
= 25708 25709
spec 3038 25661 3039
spec 25710 25668 25711
subst 25672 25674 25484 25707 25712
* 51 25662
* 1 25662
+ 25714 25715
* 51 25665
* 5 25665
+ 25717 25718
= 25719 1
+ 25662 25715
+ 25665 25718
= 25722 25708
= 25718 1
* 1 25661
+ 52 25725
* 5 25664
+ 12157 25727
= 25728 1
+ 1 25725
+ 5 25727
= 25731 8
= 25727 1
* 1 11951
+ 11936 25734
* 5 11953
+ 369 25736
= 25737 11985
spec 12282 11936 12283
refl 25735
law 25740
subst 25738 25734 25478 25739 25741
spec 12282 11951 12283
subst 25733 25735 25479 25742 25743
refl 25730
law 25745
subst 25732 25725 25479 25744 25746
+ 1 25727
= 25728 25748
refl 25726
law 25750
subst 25749 52 1 12161 25751
subst 25729 25730 25668 25747 25752
spec 12167 25661 12169
subst 25724 25726 25668 25753 25754
refl 25721
law 25756
subst 25723 25715 25668 25755 25757
+ 1 25718
= 25719 25759
= 25717 1
* 51 25661
+ 3124 25762
* 51 25664
+ 3124 25764
= 25765 1
+ 51 25762
+ 51 25764
= 25768 246
= 25764 1
+ 55 12014
+ 749 12017
= 25772 1
+ 1 12014
+ 5 12017
= 25775 8
refl 25774
law 25777
subst 25776 12014 11951 12104 25778
= 25772 12108
refl 25771
law 25781
subst 25780 55 1 4520 25782
subst 25773 25774 25661 25779 25783
spec 3144 11951 12102
subst 25770 25771 25661 25784 25785
refl 25767
law 25787
subst 25769 25762 25661 25786 25788
+ 1 25764
= 25765 25790
refl 25763
law 25792
subst 25791 3124 51 3129 25793
subst 25766 25767 25662 25789 25794
spec 3141 25661 3147
subst 25761 25763 25662 25795 25796
refl 25716
law 25798
subst 25760 25714 25662 25797 25799
subst 25720 25721 25669 25758 25800
spec 3164 25662 5084
subst 25667 25716 25669 25801 25802
subst 25667 25669 25484 25713 25803
* 246 25486
* 3034 25489
= 25806 3162
= 25489 1
* 246 246
* 3034 3034
= 25810 1
+ 246 11951
spec 3037 11951 24759
+ 3139 12153
+ 14003 12154
= 25815 1
+ 246 12153
+ 3034 12154
= 25818 3035
refl 25817
law 25820
subst 25819 12153 11951 12171 25821
+ 1 12154
= 25815 25823
= 14003 1
= 14012 1
= 14015 246
refl 2644
law 25828
subst 25827 55 1 4520 25829
= 14012 4503
refl 3140
law 25832
subst 25831 3124 51 3129 25833
subst 25826 2644 246 25830 25834
spec 3141 1 3147
subst 25825 3140 246 25835 25836
refl 25814
law 25838
subst 25824 3139 246 25837 25839
subst 25816 25817 25812 25822 25840
spec 3164 246 5084
subst 25811 25814 25812 25841 25842
subst 25811 25812 25662 25813 25843
* 246 208
* 3034 6
= 25846 3162
refl 25845
law 25848
subst 25847 208 246 5107 25849
* 1 6
= 25489 25851
refl 25486
law 25853
subst 25852 208 246 5107 25854
subst 25808 25845 25809 25850 25855
subst 25808 25809 25662 25844 25856
refl 25805
law 25858
subst 25807 25486 25662 25857 25859
* 1 25489
= 25490 25861
refl 25487
law 25863
subst 25862 208 246 5107 25864
subst 25660 25805 25663 25860 25865
subst 25660 25663 25484 25804 25866
refl 25488
law 25868
subst 25659 25487 25484 25867 25869
subst 25493 25641 25494 25658 25870
subst 25493 25494 25485 25640 25871
subst 25492 25488 25485 25872 25869
+ 51 11951
* 3032 25874
+ 51 3034
+ 51 11953
* 25876 25877
= 25878 1
+ 1 25668
+ 51 25880
+ 25874 25881
+ 5 25670
+ 51 25883
+ 25877 25884
= 25885 1
+ 11951 25881
+ 51 25887
+ 11953 25884
+ 51 25889
= 25890 246
= 25889 1
+ 11936 25881
+ 1 25893
+ 369 25884
+ 5 25895
= 25896 8
= 25895 1
+ 11936 25880
+ 51 25899
+ 369 25883
+ 51 25901
= 25902 246
= 25901 1
spec 11987 25668 11994
subst 25904 25686 25482 25693 25905
refl 25900
law 25907
subst 25903 25899 25482 25906 25908
spec 25541 25880 25542
subst 25898 25900 25510 25909 25910
refl 25894
law 25912
subst 25897 25893 25510 25911 25913
spec 12010 25881 12011
subst 25892 25894 25511 25914 25915
subst 25892 25511 25484 25512 25916
refl 25888
law 25918
subst 25891 25887 25484 25917 25919
+ 25877 1
+ 51 12009
= 25921 25922
spec 3038 11951 3039
spec 25923 25881 25924
subst 25886 25888 25485 25920 25925
* 51 25874
* 246 25874
+ 25927 25928
* 51 25877
* 3034 25877
+ 25930 25931
= 25932 1
+ 25874 25928
+ 25877 25931
= 25935 25921
= 25931 1
+ 1 25478
+ 25874 25938
+ 5 25495
+ 25877 25940
= 25941 1
+ 11951 25938
+ 51 25943
+ 11953 25940
+ 51 25945
= 25946 246
= 25945 1
+ 11936 25938
+ 1 25949
+ 369 25940
+ 5 25951
= 25952 8
spec 11987 25478 11994
refl 25950
law 25955
subst 25953 25949 25668 25954 25956
spec 12010 25938 12011
subst 25948 25950 25880 25957 25958
refl 25944
law 25960
subst 25947 25943 25880 25959 25961
spec 25923 25938 25924
subst 25942 25944 25881 25962 25963
* 1 25874
+ 25927 25965
* 5 25877
+ 25930 25967
= 25968 1
+ 25874 25965
+ 25877 25967
= 25971 25921
= 25967 1
+ 52 25734
+ 12157 25736
= 25975 1
+ 1 25734
+ 5 25736
= 25978 8
refl 25977
law 25980
subst 25979 25734 25478 25739 25981
+ 1 25736
= 25975 25983
refl 25974
law 25985
subst 25984 52 1 12161 25986
subst 25976 25977 25938 25982 25987
spec 12167 11951 12169
subst 25973 25974 25938 25988 25989
refl 25970
law 25991
subst 25972 25965 25938 25990 25992
+ 1 25967
= 25968 25994
= 25930 1
+ 3124 12014
+ 3124 12017
= 25998 1
+ 51 12014
+ 51 12017
= 26001 246
refl 26000
law 26003
subst 26002 12014 11951 12104 26004
= 25998 12108
refl 25997
law 26007
subst 26006 3124 51 3129 26008
subst 25999 26000 25874 26005 26009
spec 3141 11951 3147
subst 25996 25997 25874 26010 26011
refl 25966
law 26013
subst 25995 25927 25874 26012 26014
subst 25969 25970 25939 25993 26015
spec 3164 25874 5084
subst 25937 25966 25939 26016 26017
subst 25937 25939 25881 25964 26018
refl 25934
law 26020
subst 25936 25928 25881 26019 26021
+ 1 25931
= 25932 26023
refl 25929
law 26025
subst 26024 25927 25874 26012 26026
subst 25933 25934 25882 26022 26027
* 25876 1
+ 55 3162
= 26029 26030
spec 3165 246 3166
spec 26031 25874 26032
subst 25879 25929 25882 26028 26033
subst 25879 25882 25485 25926 26034
* 208 1
s 26036
* 3032 26037
* 25876 25475
= 26039 26029
= 25475 1
+ 11951 51
+ 11953 51
= 26043 1
+ 51 11936
+ 1 26045
spec 4685 11936 4687
+ 11936 51
+ 1 26048
+ 369 51
+ 5 26050
= 26051 8
= 11985 12159
spec 15 11936 2833
spec 26053 51 26054
refl 26049
law 26056
subst 26052 26048 26045 26055 26057
spec 12010 51 12011
subst 26044 26049 26046 26058 26059
subst 26044 26046 25874 26047 26060
s 11951
= 1 26043
+ 11951 0
s 26064
+ 11953 0
s 26066
= 26067 208
add0 11951
law 26069
refl 26065
law 26071
subst 26068 26064 11951 26070 26072
addS 11951 0
law 26074
subst 26044 26065 26062 26073 26075
refl 26042
law 26077
subst 26063 26042 26062 26076 26078
= 25475 208
= 25474 1
* 246 1
* 3034 5
= 26083 1
+ 55 11936
+ 749 369
= 26086 12159
refl 26085
law 26088
subst 26087 55 1 4520 26089
spec 3164 1 5084
subst 26084 26085 11951 26090 26091
= 25474 64
refl 26036
law 26094
subst 26093 208 246 5107 26095
subst 26081 26082 11951 26092 26096
refl 26037
law 26098
subst 26080 26036 11951 26097 26099
subst 26041 26062 26042 26079 26100
subst 26041 26042 25874 26061 26101
refl 26038
law 26103
subst 26040 26037 25874 26102 26104
* 1 25475
= 25476 26106
s 208
= 1864 1
+ 246 51
+ 3034 51
= 26111 1
+ 51 4689
+ 51 4691
= 26114 246
refl 26113
law 26116
subst 26115 4689 246 4695 26117
spec 3037 51 24759
subst 26112 26113 3032 26118 26119
s 246
= 1 26111
+ 246 0
s 26123
+ 3034 0
s 26125
= 26126 208
add0 246
law 26128
refl 26124
law 26130
subst 26127 26123 246 26129 26131
addS 246 0
law 26133
subst 26112 26124 26121 26132 26134
refl 26110
law 26136
subst 26122 26110 26121 26135 26137
= 1864 208
refl 26108
law 26140
subst 26139 208 246 5107 26141
subst 26109 26121 26110 26138 26142
subst 26109 26110 3032 26120 26143
* 26108 26037
refl 26145
law 26146
subst 26107 26108 3032 26144 26147
subst 25477 26038 25875 26105 26148
subst 25477 25875 25485 26035 26149
subst 25477 25485 25488 25873 26150
subst 25473 208 5 18346 26151
mp 25467 25468 26152
intro 26153
mp 25464 2833 26154
intro 26155
gen 26156
mp 211 18339 26157
intro 26158
dne 26159
intro 26160
gen 26161
mp 377 25458 26162
intro 26163
spec 213 1 2833
mp 207 26165 18200
intro 26166
gen 26167
mp 368 26164 26168
intro 26169
imp 346 89
all 26171
= 21004 17
imp 26173 89
all 26174
imp 26175 89
imp 26176 89
imp 646 26177
imp 26178 89
imp 26179 89
all 26180
imp 26181 89
spec 330 5154 2833
spec 26182 17 26183
imp 654 89
all 26185
imp 26186 89
spec 26185 1 2833
imp 21011 654
* 411 1
+ 26190 5
= 26191 542
imp 26192 89
all 26193
imp 26194 89
imp 26195 89
imp 9369 26196
imp 26197 89
imp 26198 9378
all 26199
= 339 549
imp 26201 89
all 26202
imp 26203 89
imp 26204 89
imp 337 26205
imp 26206 89
= 549 348
imp 26208 89
all 26209
imp 26210 89
imp 26211 89
imp 337 26212
imp 26213 89
imp 26207 26214
all 26215
all 26216
spec 359 127 2833
spec 26217 17 26218
spec 26200 5 26219
spec 26189 1 26220
mp 346 26221 2833
mp 355 26188 26222
intro 26223
mp 26187 2833 26224
intro 26225
gen 26226
mp 26172 26184 26227
intro 26228
dne 26229
gen 26230
gen 26231
gen 26232
mp 366 26170 26233
intro 26234
mp 345 2833 21150
intro 26236
dne 26237
mp 337 2833 26238
mp 343 2833 2833
intro 26240
intro 26241
mp 345 2833 26242
intro 26243
dne 26244
spec 494 1 2833
= 1 21163
subst 26247 339 142 2833 21171
subst 15141 339 348 21172 26248
mp 349 26246 26249
intro 26250
mp 496 2833 26251
intro 26252
gen 26253
mp 342 26245 26254
intro 26255
dne 26256
mp 352 26239 26257
intro 26258
intro 26259
gen 26260
gen 26261
gen 26262
gen 26263
mp 360 26235 26264
intro 26265
= 319 183
imp 26267 89
all 26268
imp 26269 89
imp 26270 89
imp 317 26271
imp 26272 89
imp 26273 89
all 26274
imp 26275 89
imp 329 26276
all 26277
= 18351 0
imp 26279 89
all 26280
imp 26281 89
imp 26282 89
imp 18350 26283
imp 26284 89
imp 26285 89
all 26286
imp 26287 89
ind 329
+ 58 0
= 26290 0
imp 26291 89
all 26292
imp 26293 89
imp 26294 89
imp 250 26295
imp 26296 89
spec 26286 0 2833
mp 250 2833 24727
* 208 0
+ 26300 0
= 26301 0
spec 26292 0 2833
* 6 0
+ 26304 0
= 26305 1
mul0 208
law 26307
add0 26300
law 26309
subst 26306 26300 0 26308 26310
mp 26302 26303 26311
intro 26312
mp 26294 26299 26313
intro 26314
mp 26297 26298 26315
intro 26316
mp 26288 26289 26317
+ 601 5
= 26319 313
imp 26320 89
all 26321
imp 26322 89
imp 26323 89
imp 8317 26324
imp 26325 89
imp 26326 89
all 26327
imp 26328 89
mp 323 2833 2833
intro 26330
intro 26331
mp 325 2833 26332
intro 26333
dne 26334
+ 21203 5
= 26336 591
imp 26337 89
all 26338
imp 26339 89
imp 26340 89
imp 18377 26341
imp 26342 89
imp 26343 89
all 26344
imp 26345 89
= 6 313
imp 26347 89
= 9643 591
imp 26349 89
all 26350
imp 26351 89
+ 601 183
= 26353 313
imp 26354 89
all 26355
imp 26356 89
imp 26357 89
imp 26352 26358
imp 26359 89
spec 26344 6 2833
imp 11066 89
= 2086 5
imp 26363 89
all 26364
imp 26365 89
imp 26362 26366
imp 8333 26367
spec 225 6 2833
spec 26368 313 26369
mp 20391 26370 2833
mp 26348 26371 2833
mp 26352 2833 26372
+ 318 6
= 26374 183
spec 26355 1 2833
+ 598 183
= 26377 1
s 319
s 21193
= 26380 208
refl 26379
law 26382
subst 26381 319 17 2833 26383
addS 318 5
law 26385
subst 26378 26379 183 26384 26386
mp 26375 26376 26387
intro 26388
mp 26357 26373 26389
intro 26390
mp 26360 26361 26391
intro 26392
mp 26346 2833 26393
intro 26394
+ 601 0
= 26396 313
imp 26397 89
all 26398
imp 26399 89
imp 26400 89
imp 14667 26401
imp 26402 89
spec 26344 0 2833
spec 250 127 2833
mp 14667 2833 26405
* 313 208
+ 26407 0
= 26408 183
spec 26398 208 2833
+ 21613 0
= 26411 1
+ 318 313
= 21458 1
+ 64 1
+ 64 183
= 26415 26416
= 1 591
= 1 183
subst 26419 6 313 2833 11077
refl 313
law 26421
subst 26418 313 6 26420 26422
+ 58 6
refl 26424
law 26425
subst 26417 6 313 26423 26426
subst 26414 26374 183 26387 26427
mulS 313 1
law 26429
add0 26407
law 26431
subst 26412 26407 26413 26430 26432
subst 26412 26413 183 26428 26433
mp 26409 26410 26434
intro 26435
mp 26400 26406 26436
intro 26437
mp 26403 26404 26438
intro 26439
mp 26346 2833 26440
intro 26441
mp 26348 26395 26442
intro 26443
dne 26444
mp 26346 2833 26445
intro 26446
gen 26447
mp 322 26335 26448
intro 26449
dne 26450
intro 26451
mp 325 2833 21349
intro 26453
dne 26454
mp 317 26452 26455
mp 26329 2833 26456
intro 26457
gen 26458
mp 328 2833 26459
intro 26460
dne 26461
intro 26462
gen 26463
mp 26278 26318 26464
gen 26465
mp 331 26266 26466
intro 26467
= 8 313
imp 26469 89
all 26470
imp 26471 89
imp 26472 298
imp 259 26473
all 26474
imp 26475 302
imp 26476 89
imp 26477 89
imp 259 26478
imp 26479 89
imp 26480 89
all 26481
imp 26482 89
imp 310 26483
all 26484
imp 1287 298
imp 259 26486
all 26487
imp 26488 215
imp 26489 89
imp 26490 89
imp 259 26491
imp 26492 89
imp 26493 89
all 26494
imp 26495 89
ind 310
= 59 183
imp 26498 89
all 26499
imp 26500 89
imp 1287 26501
imp 259 26502
all 26503
imp 117 89
imp 26504 26505
imp 26506 89
imp 26507 89
imp 250 26508
imp 26509 89
spec 26494 208 2833
= 246 0
imp 26512 89
all 26513
imp 26514 89
spec 196 0 2833
spec 14672 1 14673
spec 14671 0 26517
mp 259 26518 2833
mp 1287 26519 2833
mp 26515 26516 26520
intro 26521
dne 26522
intro 26523
intro 26524
gen 26525
mp 26504 2833 26526
mp 117 26527 20986
intro 26528
mp 26507 26299 26529
intro 26530
mp 26510 26511 26531
intro 26532
mp 26496 26497 26533
= 8 591
imp 26535 89
all 26536
imp 26537 89
imp 26538 298
imp 259 26539
all 26540
imp 665 89
imp 26541 26542
imp 26543 89
imp 26544 89
imp 259 26545
imp 26546 89
imp 26547 89
all 26548
imp 26549 89
* 5 183
= 246 26551
imp 26552 89
all 26553
imp 26554 89
* 17 313
= 59 26556
imp 26557 89
all 26558
imp 26559 89
imp 26472 26560
imp 259 26561
all 26562
= 128 26551
imp 26564 89
all 26565
imp 26566 89
imp 26567 89
imp 26563 26568
imp 26569 89
imp 26570 89
imp 26555 26571
imp 26572 89
spec 26548 25851 2833
spec 266 1 2833
spec 265 6 26575
mp 259 26576 2833
spec 250 5 2833
mp 18220 26577 26578
mp 26555 2833 26579
imp 26419 89
spec 7521 183 7523
imp 393 446
imp 259 26583
spec 26584 1 2833
mp 259 26585 2833
spec 281 17 8318
spec 224 183 21706
mp 26472 26588 2833
mp 26581 26589 2833
mp 317 26587 26590
mp 294 26586 26591
mp 298 26582 26592
mp 26560 2833 26593
intro 26594
= 64 26551
spec 26558 5 2833
= 5058 26556
subst 1243 1 183 2833 3642
* 1 313
= 318 26600
spec 66 183 2833
spec 26601 5 26602
subst 26598 183 1 26599 26603
mp 26596 26597 26604
intro 26605
mp 26560 2833 26606
intro 26607
mp 26581 26595 26608
intro 26609
dne 26610
intro 26611
intro 26612
gen 26613
mp 26563 2833 26614
= 8 26551
imp 26616 89
all 26617
imp 26618 89
spec 16961 1 16962
spec 16351 25851 26620
mp 136 26621 2833
spec 289 1 2833
spec 288 6 26623
mp 18220 26624 26578
mp 26619 26622 26625
mp 26567 26615 26626
intro 26627
mp 26570 26580 26628
intro 26629
mp 26573 26574 26630
intro 26631
intro 26632
mp 136 2833 2833
intro 26634
intro 26635
mp 303 2833 26636
intro 26637
dne 26638
mp 136 26633 26639
intro 26640
mp 301 2833 2833
intro 26642
intro 26643
mp 303 2833 26644
intro 26645
dne 26646
mp 301 26641 26647
intro 26648
mp 304 2833 2833
intro 26650
intro 26651
mp 306 2833 26652
intro 26653
dne 26654
mp 304 26649 26655
intro 26656
mp 306 2833 4488
intro 26658
dne 26659
mp 259 26657 26660
intro 26661
mp 307 26662 2833
mp 26550 2833 26663
intro 26664
gen 26665
mp 309 2833 26666
intro 26667
dne 26668
intro 26669
gen 26670
mp 26485 26534 26671
gen 26672
mp 312 26468 26673
intro 26674
+ 7536 1
= 26676 69
imp 26677 89
all 26678
imp 26679 89
= 25 7536
imp 26681 89
all 26682
imp 26683 89
= 128 3368
imp 26685 89
all 26686
imp 26687 89
+ 3368 1
= 26689 5
imp 26690 89
all 26691
imp 26692 89
imp 26693 136
imp 26688 26694
spec 16352 12157 16353
spec 26695 59 26696
= 5 12157
spec 21709 12157 21710
= 1 7536
refl 12157
law 26701
subst 26700 12157 5 22377 26702
mp 26698 26699 26703
mp 26684 26697 26704
= 26689 163
imp 26706 89
all 26707
imp 26708 89
imp 259 26709
imp 8202 26710
= 162 1324
imp 26712 89
all 26713
imp 26714 89
imp 123 26715
imp 16408 26716
all 26717
= 17083 163
imp 26719 89
all 26720
imp 26721 89
imp 123 26722
imp 17402 26723
all 26724
all 26725
spec 172 5 2833
spec 26726 5 26727
spec 26718 51 26728
spec 26711 1 26729
mp 8198 26730 8224
mp 259 26731 2833
mp 26680 26705 26732
intro 26733
gen 26734
gen 26735
mp 290 26675 26736
intro 26737
+ 6117 1
= 26739 4691
imp 26740 89
all 26741
imp 26742 89
= 6169 18
imp 26744 89
all 26745
imp 26746 89
imp 26747 16349
all 26748
spec 181 5 2833
spec 26749 1 26750
spec 179 51 26751
= 184 4691
imp 26753 89
all 26754
imp 26755 89
= 26739 183
imp 26757 89
all 26758
imp 26759 89
+ 6119 1
= 26761 313
imp 26762 89
all 26763
imp 26764 89
= 26761 5
imp 26766 89
all 26767
imp 26768 89
imp 8333 26769
imp 26765 26770
+ 6156 1
= 26772 17
imp 26773 89
all 26774
imp 26775 89
= 26772 5
imp 26777 89
all 26778
imp 26779 89
imp 123 26780
imp 26776 26781
all 26782
spec 140 4691 2833
spec 26783 6 26784
spec 26771 4689 26785
= 4691 6
imp 14046 26769
spec 125 4691 2833
spec 26788 6 26789
subst 26419 6 3034 14057 11077
subst 14046 3034 6 26791 14044
mp 26787 26790 26792
mp 26760 26786 26793
= 7 4691
imp 26795 89
all 26796
imp 26797 89
imp 201 8333
imp 17418 26799
spec 10733 208 10734
spec 26800 4689 26801
mp 188 26802 2833
= 208 4689
imp 5089 201
spec 125 208 2833
spec 26805 4689 26806
subst 5090 4689 246 4695 5105
subst 5089 246 4689 26808 5107
mp 26804 26807 26809
mp 26798 26803 26810
mp 26756 26794 26811
mp 26743 26752 26812
intro 26813
gen 26814
gen 26815
mp 283 26738 26816
intro 26817
= 1326 378
imp 26819 89
all 26820
imp 26821 89
* 127 64
= 26823 69
spec 26820 64 2833
* 142 5155
= 26826 1
* 268 5
* 1324 17
= 26829 5058
refl 26828
law 26831
subst 26830 268 17 2833 26832
= 1 26829
spec 8129 5 8130
subst 26834 26828 26823 26835 26832
subst 26827 26828 69 26833 26836
mp 26824 26825 26837
intro 26838
mp 26822 2833 26839
intro 26840
gen 26841
mp 271 2833 26842
intro 26843
dne 26844
intro 26845
gen 26846
gen 26847
gen 26848
mp 280 26818 26849
intro 26850
+ 3124 1
= 26852 69
imp 26853 89
all 26854
imp 26855 89
= 246 3124
imp 26857 89
all 26858
imp 26859 89
= 26852 5
imp 26861 89
all 26862
imp 26863 89
imp 26864 259
imp 26860 26865
spec 14672 3124 14673
spec 26866 59 26867
= 51 3124
imp 3598 259
spec 125 51 2833
spec 26870 3124 26871
= 1 3124
refl 3124
law 26874
subst 26873 3124 51 3129 26875
mp 26869 26872 26876
mp 26860 26868 26877
= 26852 163
imp 26879 89
all 26880
imp 26881 89
imp 259 26882
imp 523 26883
= 21902 1324
imp 26885 89
all 26886
imp 26887 89
imp 123 26888
imp 389 26889
all 26890
spec 21917 5 21918
spec 26891 51 26892
spec 26884 1 26893
mp 255 26894 2833
mp 259 26895 2833
mp 26856 26878 26896
intro 26897
intro 26898
gen 26899
gen 26900
mp 267 26851 26901
intro 26902
gen 18226
mp 251 26903 26904
intro 26905
imp 132 89
= 236 235
= 235 7978
imp 26909 8382
imp 24732 26910
= 7978 236
imp 26912 1367
imp 16349 26913
all 26914
spec 241 5 2833
spec 26915 17 26916
spec 26911 1 26917
imp 26542 393
spec 221 17 2833
spec 26919 5 26920
mp 26907 26921 2833
mp 405 26918 26922
* 127 6
= 1 26924
refl 235
law 26926
subst 26925 235 236 2833 26927
mp 26908 26923 26928
subst 1223 5 17 26929 6051
mp 37 2833 26930
intro 26931
= 7978 235
imp 26933 10950
imp 147 26934
* 142 208
= 26936 236
imp 26937 15163
imp 16958 26938
all 26939
spec 241 17 2833
spec 26940 5 26941
spec 26935 1 26942
mp 132 26943 2833
mp 237 26944 2833
mp 37 2833 26945
intro 26946
mp 26907 26932 26947
intro 26948
dne 26949
intro 26950
gen 26951
gen 26952
gen 26953
mp 245 26906 26954
intro 26955
= 25851 0
= 142 143
= 1 16646
refl 5660
law 26960
subst 26959 5660 127 15681 26961
subst 26958 0 1 13610 26962
subst 3922 128 17 2833 26963
intro 26964
= 26415 0
= 22955 0
imp 26967 206
spec 233 64 2833
spec 26968 1 26969
+ 5155 5
= 26971 1
= 1 26551
mulS 1 5
law 26974
refl 25851
law 26976
subst 26973 25851 26415 26975 26977
subst 26972 25851 0 2833 26978
mp 26966 26970 26979
mp 206 26965 26980
intro 26981
+ 26924 25851
+ 26924 0
= 26983 26984
+ 1 26551
= 26986 5092
= 26551 0
imp 26987 26988
+ 1 26556
= 26990 13
= 26556 5
imp 26991 26992
all 26993
spec 46 25851 2833
spec 26994 0 26995
spec 26989 26924 26996
* 142 183
+ 26998 26551
= 26999 1
* 128 6
* 6168 183
= 27002 1
* 17 6
* 127 183
= 27005 1
+ 26998 0
= 1 27007
add0 26924
law 27009
refl 26984
law 27011
subst 27008 26984 26924 27010 27012
= 1 26998
refl 26924
law 27015
subst 27014 26924 27004 2833 27016
subst 27006 26924 26984 27013 27017
= 27002 14061
refl 27001
law 27020
subst 27019 128 17 2833 27021
subst 27003 27004 26984 27018 27022
+ 5061 127
+ 64 27024
+ 1 27025
= 1 27002
* 5071 3034
* 6437 6088
= 27029 1
+ 1 64
+ 27031 27024
+ 24982 1
+ 5 22955
= 27033 27034
spec 22 64 4702
spec 27035 27024 27036
* 1 3034
* 127 3034
+ 27038 27039
* 5 6088
* 142 6088
+ 27041 27042
= 27043 1
+ 27031 27039
+ 24982 27042
= 27046 27033
= 27042 1
spec 6413 5061 6414
+ 3368 163
+ 7564 161
= 27051 1
+ 127 163
+ 142 161
= 27054 143
refl 27053
law 27056
subst 27055 163 5061 8024 27057
= 27051 25267
spec 53 127 2833
refl 27050
law 27061
subst 27059 3368 127 27060 27062
subst 27052 27053 5062 27058 27063
* 142 246
+ 7564 1326
= 27065 27066
spec 25052 51 25053
spec 27067 5 27068
subst 27048 27050 5062 27064 27069
subst 27048 5062 27024 27049 27070
refl 27045
law 27072
subst 27047 27039 27024 27071 27073
+ 1 27042
= 27043 27075
= 27041 1
+ 52 64
+ 12157 5155
= 27079 5168
refl 27078
law 27081
subst 27080 52 1 12161 27082
spec 12167 5 12169
subst 27077 27078 27031 27083 27084
refl 27040
law 27086
subst 27076 27038 27031 27085 27087
subst 27044 27045 27032 27074 27088
* 6437 1
+ 59 1326
= 27090 27091
spec 79 127 12308
spec 27092 3034 27093
subst 27030 27040 27032 27089 27094
subst 27030 27032 27026 27037 27095
* 5071 6
* 6437 183
= 27098 27090
refl 27097
law 27100
subst 27099 6 3034 14057 27101
subst 27019 128 5071 6415 27021
subst 27003 27097 27028 27102 27103
subst 27003 27028 27026 27096 27104
subst 27027 27001 27026 27105 27021
+ 27024 27031
+ 2303 142
+ 27108 24982
= 27109 1
+ 64 127
+ 1 27111
+ 5061 27112
+ 5155 142
+ 5 27114
+ 2303 27115
= 27116 1
+ 5061 27111
+ 1 27118
+ 2303 27114
+ 5 27120
= 27121 8
+ 2303 22955
+ 5155 24215
= 27123 27124
spec 25159 64 25160
spec 27125 127 27126
refl 27119
law 27128
subst 27122 27118 27025 27127 27129
spec 25159 1 25160
spec 24217 27111 27131
subst 27117 27119 27026 27130 27132
+ 127 27031
+ 5061 27134
+ 142 24982
+ 2303 27136
= 27137 24215
= 27136 1
+ 127 64
+ 1 27140
+ 142 5155
+ 5 27142
= 27143 8
spec 6413 64 6414
refl 27141
law 27146
subst 27144 27140 27111 27145 27147
spec 6151 64 22733
subst 27139 27141 27112 27148 27149
refl 27135
law 27151
subst 27138 27134 27112 27150 27152
+ 27108 1
+ 2303 143
= 27154 27155
+ 1019 5
+ 27157 1
= 27158 25155
all 27159
spec 23 5061 2833
spec 27160 127 27161
spec 27156 27031 27162
subst 27110 27135 27113 27153 27163
subst 27110 27113 27026 27133 27164
+ 27024 25851
+ 27108 26551
= 27167 27154
= 26551 1
= 26551 59
subst 27170 6 3034 14057 26977
subst 27169 27038 27031 27085 27171
refl 27166
law 27173
subst 27168 25851 27031 27172 27174
= 26999 26986
= 26998 1
= 26998 1326
subst 27178 6 3034 14057 27016
subst 27177 27039 27024 27071 27179
refl 26983
law 27181
subst 27176 26924 27024 27180 27182
subst 27000 27166 27107 27175 27183
subst 27000 27107 27026 27165 27184
subst 27000 27026 27001 27106 27185
subst 27000 27001 26984 27023 27186
mp 26985 26997 27187
mp 26957 26982 27188
mp 10950 2833 27189
intro 27190
gen 27191
mp 131 2833 27192
intro 27193
dne 27194
intro 27195
intro 27196
gen 27197
gen 27198
gen 27199
mp 242 26956 27200
intro 27201
+ 5 208
= 27203 0
= 208 0
imp 27204 27205
imp 232 27206
all 27207
= 5092 0
imp 27209 15006
ind 232
mp 27210 27211 15055
= 9 0
nz 8
law 27214
s 18
= 27216 1
+ 17 6
= 1 27218
addS 5 1
law 27220
refl 27203
law 27222
subst 27219 27203 9 27221 27223
subst 27217 27203 0 2833 27224
mp 27213 27215 27225
intro 27226
dne 27227
intro 27228
intro 27229
gen 27230
mp 27208 27212 27231
gen 27232
mp 234 27202 27233
intro 27234
spec 10733 1 10734
spec 8335 5 27236
spec 9997 1 9998
mp 123 27238 2833
mp 202 27239 2833
mp 201 27237 27240
mp 219 27241 2833
mp 10711 10712 27242
intro 27243
dne 27244
intro 27245
intro 27246
gen 27247
gen 27248
mp 230 27235 27249
intro 27250
mp 207 26165 2833
= 592 127
imp 27253 89
all 27254
imp 27255 89
spec 27254 1 2833
+ 591 5
= 27258 1
= 1 148
refl 150
law 27261
subst 27260 150 17 2833 27262
subst 1204 17 150 27263 3017
= 27258 143
+ 6090 1
+ 6144 5
= 27267 1
+ 6144 1
= 27269 6420
spec 3038 127 3039
spec 27270 1 27271
subst 27268 6147 6404 6418 27272
= 27258 13
refl 695
law 27275
subst 27274 313 6090 23278 27276
subst 27259 27266 6404 27273 27277
subst 27259 6404 6401 6435 27278
subst 27265 208 5 18346 27279
subst 27259 150 17 27264 27280
mp 8326 27257 27281
intro 27282
mp 27256 2833 27283
intro 27284
gen 27285
mp 211 27252 27286
intro 27287
dne 27288
mp 8329 2833 27289
intro 27290
= 127 128
subst 27292 0 1 13610 5666
subst 3812 25 5 2833 27293
mp 37 2833 27294
intro 27295
dne 27296
mp 8329 2833 27297
intro 27298
mp 207 27291 27299
intro 27300
dne 27301
mp 8329 2833 27302
intro 27303
gen 27304
mp 122 2833 27305
intro 27306
dne 27307
intro 27308
intro 27309
gen 27310
gen 27311
mp 226 27251 27312
intro 27313
imp 201 89
= 8 183
imp 27316 89
all 27317
imp 27318 89
imp 27315 27319
all 27320
imp 221 27321
all 27322
imp 112 89
imp 27324 1287
all 27325
ind 221
mp 112 2833 16973
intro 27328
dne 27329
intro 27330
gen 27331
mp 27326 27327 27332
spec 190 1 2833
spec 189 17 27334
spec 26919 1 2833
imp 665 17383
spec 190 17 2833
spec 27337 1 27338
mp 136 27339 2833
subst 10730 208 5 18346 27340
mp 8329 2833 27341
intro 27342
mp 302 27336 27343
mp 294 27335 27344
subst 26538 208 5 18346 27345
mp 8233 2833 27346
intro 27347
gen 27348
mp 211 27252 27349
intro 27350
dne 27351
mp 27319 2833 27352
intro 27353
spec 112 6 2833
subst 26472 0 1 13610 27355
mp 27319 2833 27356
intro 27357
mp 207 27354 27358
intro 27359
dne 27360
intro 27361
gen 27362
intro 27363
gen 27364
mp 27323 27333 27365
mp 222 27314 27366
intro 27367
imp 27205 89
= 6 208
imp 27370 89
all 27371
imp 27372 89
imp 27369 27373
imp 213 27374
all 27375
imp 15006 89
= 0 208
imp 27378 89
all 27379
imp 27380 89
imp 27377 27381
ind 213
mp 15006 2833 4131
intro 27384
dne 27385
intro 27386
mp 27382 27383 27387
= 208 208
spec 27371 1 2833
refl 208
law 27391
mp 27389 27390 27392
intro 27393
intro 27394
intro 27395
gen 27396
mp 27376 27388 27397
mp 214 27368 27398
intro 27399
mp 201 27237 2833
spec 125 1 2833
spec 124 5 27402
mp 1243 27403 15655
mp 219 27401 27404
mp 10711 10712 27405
intro 27406
intro 27407
gen 27408
gen 27409
mp 205 27400 27410
intro 27411
nz 1
law 27413
= 27203 4715
+ 1 6
= 27416 5092
= 6 0
imp 27417 27418
+ 1 183
= 27420 13
= 183 5
imp 27421 27422
all 27423
spec 46 208 2833
spec 27424 0 27425
spec 27419 5 27426
= 27218 1
subst 24742 5 4715 5670 2833
+ 17 3034
= 27430 1
spec 13987 1 13993
subst 27431 3036 24739 24749 27432
= 27218 25
subst 27434 208 246 5107 27223
subst 27428 4684 24739 27433 27435
subst 27428 24739 7 24757 27436
subst 27428 7 4715 27429 27437
mp 27415 27427 27438
mp 27205 27414 27439
mp 89 2833 27440
intro 27441
gen 27442
mp 194 2833 27443
intro 27444
dne 27445
intro 27446
gen 27447
mp 197 27412 27448
intro 27449
spec 17416 1 2833
+ 313 5
= 27452 208
subst 1223 5 25 16507 6051
= 27452 1
+ 51 42
s 25
s 150
= 1 27458
= 27458 1
+ 42 51
+ 1471 51
= 27462 1
+ 1 6088
spec 4685 17 4687
+ 1 6117
+ 5 6119
= 27467 8
refl 27466
law 27469
subst 27468 6117 6088 6118 27470
= 16286 13989
spec 22 17 4702
spec 27472 51 27473
subst 27463 27466 27464 27471 27474
subst 27463 27464 27456 27465 27475
s 42
= 1 27462
+ 42 0
s 27479
+ 1471 0
s 27481
= 27482 208
add0 42
law 27484
refl 27480
law 27486
subst 27483 27479 42 27485 27487
addS 42 0
law 27489
subst 27463 27480 27477 27488 27490
refl 27461
law 27492
subst 27478 27461 27477 27491 27493
= 27458 208
refl 27457
law 27496
subst 27495 25 42 15863 27497
subst 27460 27477 27461 27494 27498
subst 27460 27461 27456 27476 27499
subst 27459 27457 27456 27500 27497
+ 6090 5
= 27502 1
+ 51 150
= 27504 246
refl 13986
law 27506
subst 27505 25 42 15863 27507
= 27266 6147
spec 3038 17 3039
spec 27509 1 27510
subst 27503 13986 27456 27508 27511
= 27452 13
refl 184
law 27514
subst 27513 183 6088 6134 27515
subst 27455 13998 27456 27512 27516
subst 27455 27456 27457 27501 27517
subst 27453 25 5 27454 27518
mp 185 27451 27519
intro 27520
mp 17418 2833 27521
intro 27522
gen 27523
mp 122 2833 27524
intro 27525
dne 27526
intro 27527
gen 27528
gen 27529
mp 191 27450 27530
intro 27531
spec 145 1 2833
+ 128 5
= 27534 18
= 6169 128
= 6168 127
imp 27536 27537
= 16420 8
= 16419 5
imp 27539 27540
all 27541
spec 40 128 2833
spec 27542 17 27543
spec 27538 5 27544
+ 6168 17
= 27546 1
+ 1 1471
+ 148 5
= 1 27549
= 27549 1
+ 1409 5
= 27552 1
+ 5 5071
spec 32 127 22594
+ 17 6168
= 27556 25
refl 13989
law 27558
subst 27557 128 5071 6415 27559
+ 17 143
= 16295 27561
spec 14088 127 14089
spec 27562 1 27563
subst 27553 13989 27554 27560 27564
subst 27553 27554 27548 27555 27565
= 27549 13
refl 174
law 27568
subst 27567 150 1471 16149 27569
subst 27551 16286 27548 27566 27570
subst 27550 174 27548 27571 27569
+ 5071 5
+ 6437 17
= 27574 1
+ 1 150
+ 5 148
= 27577 8
refl 27576
law 27579
subst 27578 150 1471 16149 27580
spec 6450 5 6451
subst 27575 27576 27548 27581 27582
= 27546 42
refl 27534
law 27585
subst 27584 128 5071 6415 27586
subst 27547 27573 27548 27583 27587
subst 27547 27548 174 27572 27588
subst 27547 174 18 2833 27589
mp 27535 27545 27590
mp 129 27533 27591
intro 27592
mp 147 2833 27593
intro 27594
gen 27595
mp 177 2833 27596
intro 27597
dne 27598
intro 27599
gen 27600
gen 27601
gen 27602
mp 182 27532 27603
intro 27604
+ 7982 1
= 27606 161
imp 27607 89
all 27608
imp 27609 89
* 542 142
+ 27611 1
= 27612 7982
imp 27613 89
all 27614
imp 27615 89
+ 5061 1326
+ 7982 27617
= 27618 161
spec 27614 27617 2833
+ 2303 64
+ 27611 27621
= 27622 921
= 1 16432
refl 505
law 27625
subst 27624 505 142 2833 27626
subst 13771 142 505 27627 17535
* 16432 5
+ 2303 27629
+ 27611 27630
* 16432 1
= 27631 27632
= 1 6168
subst 27634 128 17 2833 6241
subst 1204 17 128 27635 3017
= 27631 1
+ 5061 1019
+ 7151 27638
+ 64 27639
* 505 128
* 16432 6168
= 1 27642
= 27642 1
* 16202 5071
+ 17 542
* 27646 6437
= 27647 1
+ 64 5061
+ 7151 1019
+ 27649 27650
+ 5155 2303
+ 768 5123
+ 27652 27653
= 27654 1
+ 5061 27650
+ 64 27656
+ 2303 27653
+ 5155 27658
= 27659 22955
+ 2303 16776
+ 768 24215
= 27661 27662
spec 25159 7151 25160
spec 27663 1019 27664
refl 27657
law 27666
subst 27660 27656 27639 27665 27667
+ 27652 1
= 27669 27124
spec 23065 5061 23066
spec 27670 27650 27671
subst 27655 27657 27640 27668 27672
* 5 5071
* 394 5071
+ 27674 27675
* 17 6437
* 542 6437
+ 27677 27678
= 27679 1
+ 27649 27675
+ 27652 27678
= 27682 27669
= 27678 1
+ 1413 7982
+ 1568 27611
= 27686 1
+ 7151 7982
+ 768 27611
= 27689 16776
spec 16798 127 16799
refl 27688
law 27692
subst 27690 7982 1019 27691 27693
+ 1 27611
= 27686 27695
refl 27685
law 27697
subst 27696 1413 7151 16800 27698
subst 27687 27688 27650 27694 27699
spec 18023 1 18024
spec 6680 127 27701
subst 27684 27685 27650 27700 27702
refl 27681
law 27704
subst 27683 27675 27650 27703 27705
+ 1 27678
= 27679 27707
= 27677 1
+ 59 5061
+ 69 2303
= 27711 25004
refl 27710
law 27713
subst 27712 59 64 24271 27714
spec 22368 1 22369
spec 72 127 27716
subst 27709 27710 27649 27715 27717
refl 27676
law 27719
subst 27708 27674 27649 27718 27720
subst 27680 27681 27651 27706 27721
* 27646 1
+ 70 1570
= 27723 27724
* 150 1
+ 268 59
= 27726 27727
all 27728
spec 80 5 2833
spec 27729 394 27730
spec 27725 5071 27731
subst 27648 27676 27651 27722 27732
subst 27648 27651 27640 27673 27733
* 16202 128
* 27646 6168
= 27736 27723
refl 27735
law 27738
subst 27737 128 5071 6415 27739
* 1 6168
= 27642 27741
spec 15932 5 15933
refl 27641
law 27744
subst 27742 505 16202 27743 27745
subst 27644 27735 27645 27740 27746
subst 27644 27645 27640 27734 27747
subst 27643 27641 27640 27748 27745
+ 7151 5061
+ 64 27750
+ 1019 27751
+ 768 2303
+ 5155 27753
+ 5123 27754
= 27755 1
+ 1019 27750
+ 64 27757
+ 5123 27753
+ 5155 27759
= 27760 22955
= 27759 1
+ 1019 5061
+ 7151 27763
+ 5123 2303
+ 768 27765
= 27766 16776
+ 5123 1
+ 1 5123
= 27768 27769
spec 15 1019 2833
spec 27770 5061 27771
refl 27764
law 27773
subst 27767 27763 27638 27772 27774
+ 5123 16776
+ 768 27768
= 27776 27777
+ 2508 8
+ 2508 1
+ 5 27780
= 27779 27781
all 27782
spec 34 1019 2833
spec 27783 7151 27784
spec 27778 5061 27785
subst 27762 27764 27639 27775 27786
refl 27758
law 27788
subst 27761 27757 27639 27787 27789
+ 5123 22955
+ 5155 27768
= 27791 27792
spec 27783 64 27784
spec 27793 27750 27794
subst 27756 27758 27640 27790 27795
* 505 1
+ 5061 27797
+ 1019 27798
+ 5123 27630
= 27800 27768
= 27630 1
+ 64 7151
+ 5061 27803
+ 5155 768
+ 2303 27805
= 27806 1
+ 5061 7151
+ 64 27808
+ 2303 768
+ 5155 27810
= 27811 22955
spec 25005 7151 25006
refl 27809
law 27814
subst 27812 27808 27750 27813 27815
spec 27125 7151 27126
subst 27807 27809 27751 27816 27817
= 27630 24215
= 27629 1
* 16202 1
* 27646 5
= 27822 1
+ 59 1413
+ 69 1568
= 27825 1
+ 64 1413
+ 5155 1568
= 27828 22955
refl 27827
law 27830
subst 27829 1413 7151 16800 27831
= 27825 17994
refl 27824
law 27834
subst 27833 59 64 24271 27835
subst 27826 27827 27803 27832 27836
spec 27725 1 27731
subst 27823 27824 27803 27837 27838
= 27629 64
refl 27797
law 27841
subst 27840 505 16202 27743 27842
subst 27820 27821 27803 27839 27843
refl 27798
law 27845
subst 27819 27797 27803 27844 27846
subst 27802 27804 27751 27818 27847
refl 27799
law 27849
subst 27801 27798 27751 27848 27850
+ 1 27630
= 27631 27852
+ 7982 27798
refl 27854
law 27855
subst 27853 7982 1019 27691 27856
subst 27637 27799 27752 27851 27857
subst 27637 27752 27640 27796 27858
subst 27637 27640 27641 27749 27859
subst 27633 128 17 27636 27860
subst 27623 505 142 27628 27861
mp 27619 27620 27862
intro 27863
mp 27616 2833 27864
intro 27865
gen 27866
mp 131 2833 27867
intro 27868
dne 27869
mp 27610 2833 27870
intro 27871
gen 27872
mp 146 2833 27873
intro 27874
dne 27875
intro 27876
intro 27877
gen 27878
gen 27879
gen 27880
gen 27881
mp 173 27605 27882
intro 27883
+ 2470 1
= 27885 148
imp 27886 89
all 27887
imp 27888 89
+ 2473 1
= 27890 2470
imp 27891 89
all 27892
imp 27893 89
+ 2470 8
= 27895 148
spec 27892 8 2833
+ 2473 18
= 27898 5071
= 27898 16433
= 27898 1
+ 5 6141
+ 1 27902
+ 505 128
+ 16432 6168
= 1 27905
= 27905 1
+ 16202 5071
+ 27646 6437
= 27909 1
+ 1 6141
+ 5 27911
spec 32 6141 22594
+ 394 5071
+ 5 27914
+ 542 6437
+ 17 27916
= 27917 25
= 27916 1
+ 1 2470
+ 5 2473
= 27921 8
spec 15932 127 15933
refl 27920
law 27924
subst 27922 2470 6141 27923 27925
+ 549 8
+ 5 11405
= 27927 27928
all 27929
spec 34 394 2833
spec 27930 1 27931
spec 6109 127 27932
subst 27919 27920 27911 27926 27933
refl 27915
law 27935
subst 27918 27914 27911 27934 27936
+ 27646 1
+ 17 6107
= 27938 27939
spec 14088 394 14089
spec 27940 5071 27941
subst 27910 27915 27912 27937 27942
subst 27910 27912 27903 27913 27943
+ 16202 128
+ 27646 6168
= 27946 27938
refl 27945
law 27948
subst 27947 128 5071 6415 27949
+ 1 6168
= 27905 27951
refl 27904
law 27953
subst 27952 505 16202 27743 27954
subst 27907 27945 27908 27950 27955
subst 27907 27908 27903 27944 27956
subst 27906 27904 27903 27957 27954
+ 6141 13
+ 16743 16267
= 27960 1
+ 1 16202
+ 127 27962
+ 5 27646
+ 142 27964
= 27965 1
+ 127 16202
+ 1 27967
+ 142 27646
+ 5 27969
= 27970 8
+ 142 25
= 27972 27561
spec 6425 5 6426
spec 27973 394 27974
refl 27968
law 27976
subst 27971 27967 27902 27975 27977
spec 6151 16202 22733
subst 27966 27968 27903 27978 27979
+ 394 13
+ 127 27981
+ 542 16267
+ 142 27983
= 27984 143
= 27983 1
+ 1 505
+ 5 16432
= 27988 8
refl 27987
law 27990
subst 27989 505 16202 27743 27991
spec 6109 5 27932
subst 27986 27987 27962 27992 27993
refl 27982
law 27995
subst 27985 27981 27962 27994 27996
+ 16743 1
+ 142 6107
= 27998 27999
= 17776 6422
all 28001
spec 23 127 2833
spec 28002 394 28003
spec 28000 13 28004
subst 27961 27982 27963 27997 28005
subst 27961 27963 27903 27980 28006
+ 6141 8
+ 16743 18
= 28009 27998
refl 28008
law 28011
subst 28010 8 13 4518 28012
+ 1 18
= 27898 28014
refl 27895
law 28016
subst 28015 2470 6141 27923 28017
subst 27901 28008 27959 28013 28018
subst 27901 27959 27903 28007 28019
subst 27901 27903 27904 27958 28020
subst 27900 128 17 27636 28021
subst 27899 505 142 27628 28022
mp 27896 27897 28023
intro 28024
mp 27894 2833 28025
intro 28026
gen 28027
mp 131 2833 28028
intro 28029
dne 28030
mp 27889 2833 28031
intro 28032
gen 28033
mp 146 2833 28034
intro 28035
dne 28036
intro 28037
intro 28038
gen 28039
gen 28040
gen 28041
gen 28042
mp 160 27884 28043
intro 28044
= 6149 17
spec 17400 8 2833
+ 394 18
= 28048 1
= 28048 13
= 1 16419
subst 28051 6168 127 2833 20034
refl 127
law 28053
subst 8638 127 6168 28052 28054
+ 1 6437
+ 16419 5
= 1 28057
= 28057 1
+ 16307 5
= 28060 1
+ 5 6412
spec 32 142 22594
+ 17 505
= 28064 25
spec 6097 1 6098
refl 6150
law 28067
subst 28065 143 6412 28066 28068
+ 17 3913
= 16308 28070
spec 14088 142 14089
spec 28071 1 28072
subst 28061 6150 28062 28069 28073
subst 28061 28062 28056 28063 28074
= 28057 13
spec 6097 5 6098
refl 6169
law 28078
subst 28076 6168 6437 28077 28079
subst 28059 6449 28056 28075 28080
subst 28058 6169 28056 28081 28079
+ 142 13
+ 394 16267
= 28084 1
+ 5 16419
= 28086 8
refl 27951
law 28088
subst 28087 6168 6437 28077 28089
spec 6110 1 6111
spec 6424 5 28091
subst 28085 27951 28056 28090 28092
= 28048 3913
refl 6149
law 28095
subst 28094 8 13 4518 28096
subst 28049 28083 28056 28093 28097
subst 28049 28056 6169 28082 28098
subst 28050 6168 127 28055 28099
subst 28049 128 17 27636 28100
mp 28046 28047 28101
intro 28102
mp 17402 2833 28103
intro 28104
gen 28105
mp 131 2833 28106
intro 28107
dne 28108
mp 16349 2833 28109
intro 28110
gen 28111
mp 131 2833 28112
intro 28113
dne 28114
intro 28115
intro 28116
gen 28117
gen 28118
gen 28119
mp 141 28045 28120
intro 28121
= 4715 1
spec 121 0 2833
= 5659 1
subst 28125 5 1 2833 4717
mp 28123 28124 28126
intro 28127
intro 28128
gen 28129
gen 28130
mp 126 28122 28131
intro 28132
= 4689 208
spec 115 51 2833
subst 2157 208 246 5107 27392
subst 5091 246 208 28136 4695
mp 28134 28135 28137
intro 28138
gen 28139
mp 118 28133 28140
intro 28141
spec 110 1 2833
mp 3 28143 17222
intro 28144
gen 28145
mp 113 28142 28146
intro 28147
= 5092 1
spec 105 0 2833
mp 28149 28150 5097
intro 28151
gen 28152
mp 108 28148 28153
intro 28154
= 4723 0
spec 100 0 2833
mul0 1
law 28158
mp 28156 28157 28159
intro 28160
gen 28161
mp 103 28155 28162
intro 28163
spec 95 1 2833
mp 56 28165 4520
intro 28166
gen 28167
mp 98 28164 28168
intro 28169
spec 90 51 2833
mp 53 28171 12161
intro 28172
gen 28173
mp 93 28170 28174
intro 28175
* 69 208
* 17 236
= 28177 28178
imp 84 28179
all 28180
* 59 0
* 5 4723
= 28182 28183
ind 84
* 69 0
= 28186 1
= 15062 70
= 1 15058
refl 4723
law 28190
subst 28189 4723 0 28159 28191
refl 15058
law 28193
subst 28188 0 4723 28192 28194
= 1 15062
subst 28196 15058 0 15067 28194
subst 4122 15058 28183 28195 28197
mul0 59
law 28199
subst 28187 0 28183 28198 28200
mp 28184 28185 28201
* 378 6
= 28203 1
+ 82 69
* 378 5
+ 28206 378
= 28207 1
+ 83 69
+ 25400 378
= 28210 1
+ 59 5
* 17 28212
+ 69 17
* 127 28214
= 28215 268
= 1 27004
mulS 5 1
law 28218
refl 236
law 28220
subst 28217 236 28212 28219 28221
refl 28213
law 28223
subst 28216 28212 236 28222 28224
= 1 28215
* 127 1156
+ 25400 268
= 28227 28228
spec 23127 59 23128
spec 28229 5 28230
subst 28226 28213 28209 28231 28224
subst 28211 28213 28178 28225 28232
= 28207 24551
refl 28205
law 28235
subst 28234 82 83 2833 28236
subst 28208 28209 28178 28233 28237
mulS 69 1
law 28239
subst 28204 28205 28178 28238 28240
intro 28241
gen 28242
mp 28181 28202 28243
gen 28244
gen 28245
mp 87 28176 28246
intro 28247
* 1444 5
= 28249 1
* 1 18
* 5 1444
= 28252 1
+ 5058 64
+ 5061 5155
= 28255 1
+ 70 64
+ 163 5155
= 28258 16936
spec 66 1 2833
spec 65 5 28260
refl 28257
law 28262
subst 28259 64 59 28261 28263
= 28255 5168
spec 65 17 28260
refl 28254
law 28267
subst 28265 5058 70 28266 28268
subst 28256 28257 77 28264 28269
* 5 128
+ 5061 59
= 28271 28272
spec 73 17 12168
spec 28273 5 28274
subst 28253 28254 77 28270 28275
* 1444 1
* 1 1444
= 28277 28278
spec 66 18 2833
spec 28279 1 28280
subst 28250 28251 77 28276 28281
gen 28282
gen 28283
gen 28284
mp 81 28248 28285
intro 28286
* 17 27203
+ 69 235
= 28288 28289
imp 72 28290
all 28291
* 5 5092
+ 59 15058
= 28293 28294
ind 72
* 17 4715
= 28297 1
= 69 1
+ 59 0
+ 69 0
= 28301 1156
refl 28300
law 28303
subst 28302 0 15058 28197 28304
= 1 28301
add0 59
law 28307
subst 28306 28300 59 28308 28304
subst 28299 28300 28294 28305 28309
= 28297 70
refl 28293
law 28312
subst 28311 5092 1 5097 28313
subst 28298 59 28294 28310 28314
mp 28295 28296 28315
* 127 27218
= 28317 1
* 17 9
* 127 27216
= 28320 1
+ 68 17
* 127 18
+ 28323 127
= 28324 1
+ 71 17
+ 378 163
+ 28327 127
= 28328 1
+ 70 17
+ 69 28330
+ 163 127
+ 378 28332
= 28333 1177
mulS 17 1
law 28335
subst 26925 235 28330 28336 26927
refl 28331
law 28338
subst 28334 28330 235 28337 28339
+ 28327 1
+ 378 16936
= 28341 28342
+ 13547 1
+ 1352 8
= 28344 28345
all 28346
spec 23 69 2833
spec 28347 70 28348
spec 28343 17 28349
subst 28329 28331 28289 28340 28350
= 28324 5071
refl 28322
law 28353
subst 28352 68 71 2833 28354
subst 28325 28326 28289 28351 28355
mulS 17 8
law 28357
subst 28321 28322 28289 28356 28358
= 28317 268
refl 28288
law 28361
subst 28360 27203 9 27221 28362
subst 28318 28319 28289 28359 28363
intro 28364
gen 28365
mp 28292 28316 28366
gen 28367
gen 28368
mp 75 28287 28369
intro 28370
= 236 5154
imp 65 28372
all 28373
= 4723 48
ind 65
= 15058 1
subst 28377 0 48 5023 28159
mp 28375 28376 28378
= 27004 1
= 28214 1
spec 62 1 2833
spec 61 5 28382
subst 5160 5154 5158 28383 5178
= 28214 42
refl 28212
law 28386
subst 28385 59 64 2833 28387
subst 28381 5158 5154 28384 28388
subst 28380 28212 5154 28389 28219
intro 28390
gen 28391
mp 28374 28379 28392
gen 28393
mp 67 28371 28394
intro 28395
* 6 208
+ 236 208
= 28397 28398
imp 61 28399
all 28400
+ 4723 0
= 26300 28402
ind 61
= 26304 1
= 1 15059
add0 4723
law 28407
refl 28402
law 28409
subst 28406 28402 4723 28408 28410
subst 4122 4723 28402 28411 28192
subst 28405 0 28402 28412 26308
mp 28403 28404 28413
* 183 6
= 28415 1
+ 17430 183
= 28417 1
+ 60 6
+ 69 5
+ 28420 183
= 28421 1
+ 60 5
s 28423
+ 28420 17
s 28425
= 28426 1
+ 28212 1
s 28428
+ 28214 5
s 28430
= 28431 1
+ 28212 208
+ 28214 6
= 28434 27416
refl 28433
law 28436
subst 28435 28212 236 28222 28437
= 1 28434
addS 28212 1
law 28440
subst 28439 28433 28429 28441 28437
subst 28432 28433 28398 28438 28442
= 28426 208
+ 28420 1
+ 1156 5
= 28445 28446
+ 475 1
+ 1177 5
= 28448 28449
all 28450
spec 29 59 2833
spec 28451 1 28452
spec 28447 5 28453
refl 28424
law 28455
subst 28444 28423 28428 28454 28456
subst 28427 28429 28398 28443 28457
addS 60 5
law 28459
subst 28422 28424 28398 28458 28460
= 28417 27420
subst 28462 58 60 2833 26426
subst 28418 28419 28398 28461 28463
mulS 6 1
law 28465
subst 28416 26424 28398 28464 28466
intro 28467
gen 28468
mp 28401 28414 28469
gen 28470
mp 63 28396 28471
intro 28472
* 51 208
= 28474 208
imp 56 28475
all 28476
= 10592 0
ind 56
mp 28478 28479 10671
* 51 6
= 28481 1
+ 55 51
+ 749 51
= 28484 1
+ 55 0
s 28486
+ 749 0
s 28488
= 28489 1
s 55
= 750 208
refl 28491
law 28493
subst 28492 55 1 2833 28494
= 28489 208
add0 55
law 28497
refl 28487
law 28499
subst 28496 28486 55 28498 28500
subst 28490 28491 208 28495 28501
addS 55 0
law 28503
subst 28485 28487 208 28502 28504
mulS 51 1
law 28506
subst 28482 28483 208 28505 28507
intro 28508
gen 28509
mp 28477 28480 28510
mp 57 28473 28511
intro 28512
= 12157 1
+ 4723 1
+ 15058 5
= 28516 1
= 28516 13
refl 28515
law 28519
subst 28518 4723 0 28159 28520
subst 28517 2 1 17222 28521
mulS 1 0
law 28523
subst 28514 28515 1 28522 28524
gen 28525
mp 54 28513 28526
intro 28527
* 0 208
= 28529 0
imp 49 28530
all 28531
* 0 0
= 28533 0
ind 49
mul0 0
law 28536
mp 28534 28535 28537
* 0 6
= 28539 1
+ 48 0
+ 1519 0
= 28542 1
add0 48
law 28544
subst 28543 48 0 2833 28545
mulS 0 1
law 28547
subst 28540 28541 0 28546 28548
intro 28549
gen 28550
mp 28532 28538 28551
mp 50 28528 28552
intro 28553
= 128 25
imp 28555 10950
= 143 8
imp 28557 15163
all 28558
spec 40 17 2833
spec 28559 5 28560
spec 28556 1 28561
= 1471 1
spec 14 5 4694
subst 28563 13 8 28564 2833
subst 16514 42 8 28565 15863
mp 36 28562 28566
intro 28567
gen 28568
gen 28569
gen 28570
mp 47 28554 28571
intro 28572
+ 17 208
= 28574 27203
imp 28575 37
imp 38 28576
all 28577
= 4715 5092
imp 28579 119
ind 38
subst 28125 5092 1 5097 2833
subst 1368 4715 1 28582 5670
intro 28583
mp 28580 28581 28584
= 27457 9
inj 25 8
law 28587
+ 127 6
= 28589 1
subst 28590 27203 9 27221 2833
= 1 28589
addS 17 1
law 28593
refl 28574
law 28595
subst 28592 28574 27457 28594 28596
subst 27460 28574 9 28591 28597
mp 28586 28588 28598
mp 36 2833 28599
intro 28600
intro 28601
gen 28602
mp 28578 28585 28603
gen 28604
gen 28605
mp 41 28573 28606
intro 28607
+ 127 18
= 28609 1
+ 1444 5
= 28611 1
+ 16267 1
= 1461 22982
spec 14088 17 14089
spec 28614 1 28615
= 28611 13
refl 19
law 28618
subst 28617 18 16267 16272 28619
subst 28612 28613 31 28616 28620
= 1 28611
+ 1444 1
= 28623 22981
spec 6171 5 6172
spec 28624 1 28625
subst 28622 19 20 28626 28619
subst 28610 19 31 28621 28627
gen 28628
gen 28629
gen 28630
mp 35 28608 28631
intro 28632
+ 17 13
+ 150 17
= 1 28635
spec 6171 1 6172
spec 14087 5 28637
refl 26
law 28639
subst 28636 26 28634 28638 28640
= 28609 128
refl 20
law 28643
subst 28642 8 13 4518 28644
subst 28610 28634 26 28641 28645
subst 28612 20 26 28646 28626
gen 28647
gen 28648
gen 28649
mp 30 28633 28650
intro 28651
+ 18 208
+ 17 27203
= 28653 28654
imp 21 28655
all 28656
+ 8 0
+ 5 5092
= 28658 28659
ind 21
+ 18 0
= 28662 1
= 18 25
= 1 4715
refl 5092
law 28666
subst 28665 5092 1 5097 28667
subst 28664 1 5092 28668 16619
add0 8
law 28670
subst 28663 8 28659 28669 28671
mp 28660 28661 28672
+ 1444 6
= 28674 1
s 19
s 28611
= 28677 1
s 20
s 28609
= 28680 1
+ 17 9
+ 127 27216
= 28683 128
refl 28682
law 28685
subst 28684 9 27203 27224 28686
= 1 28683
addS 17 8
law 28689
subst 28688 28682 28679 28690 28686
subst 28681 28682 28654 28687 28691
= 28677 208
refl 28676
law 28694
subst 28693 19 20 2833 28695
subst 28678 28679 28654 28692 28696
addS 18 1
law 28698
subst 28675 28676 28654 28697 28699
intro 28700
gen 28701
mp 28657 28673 28702
gen 28703
gen 28704
mp 24 28652 28705
intro 28706
= 27203 24734
imp 14 28708
all 28709
= 5092 2
ind 14
= 1 17766
refl 2
law 28714
subst 28713 2 1 17222 28715
subst 28123 1 2 28716 5097
mp 28711 28712 28717
s 13
= 1 24737
spec 11 1 2833
spec 10 5 28721
subst 28720 24734 28719 28722 24763
= 27216 208
refl 9
law 28725
subst 28724 8 13 2833 28726
subst 27217 28719 24734 28723 28727
subst 27428 9 24734 28728 27221
intro 28729
gen 28730
mp 28710 28718 28731
gen 28732
mp 16 28707 28733
intro 28734
+ 6 208
s 27203
= 28736 28737
imp 10 28738
all 28739
+ 208 0
= 28741 5093
ind 10
+ 6 0
= 28744 1
subst 27370 1 5092 28668 27392
add0 208
law 28747
subst 28745 208 5093 28746 28748
mp 28742 28743 28749
+ 183 6
= 28751 1
s 7
s 24740
= 28754 1
s 9
s 27216
= 28757 208
refl 28756
law 28759
subst 28758 9 27203 27224 28760
= 28754 208
refl 28753
law 28763
subst 28762 7 9 2833 28764
subst 28755 28756 28737 28761 28765
addS 6 1
law 28767
subst 28752 28753 28737 28766 28768
intro 28769
gen 28770
mp 28740 28750 28771
gen 28772
mp 12 28735 28773
intro 28774
+ 0 208
= 28776 208
imp 3 28777
all 28778
= 10686 0
ind 3
mp 28780 28781 10688
+ 0 6
= 28783 1
s 2
s 17766
= 28786 208
refl 28785
law 28788
subst 28787 2 1 2833 28789
addS 0 1
law 28791
subst 28784 28785 208 28790 28792
intro 28793
gen 28794
mp 28779 28782 28795
mp 4 28775 28796"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n0 + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n1) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n1) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n1 * n6)) = ((Nat.succ 0) + (n1 * n7))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n4) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n5)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n1 * n7)) = ((Nat.succ 0) + (n1 * n8))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n5 : Nat, (((n2 + n5) = n4) → False)) → False))) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7))) → False)) → False) → False)) → False)) → ((((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → False) → ((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n3))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ n6) * n1))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n0 + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n1)))))))) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = n1)) → (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) ∧ (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n1)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n1 * n6)) = ((Nat.succ 0) + (n1 * n7)))))))))) ∧ (∀ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = n4)) ∧ (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n1)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n5)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n5))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n6)))))))) → (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n1 * n7)) = ((Nat.succ 0) + (n1 * n8)))))))))) → (∃ n5 : Nat, ((n2 + n5) = n4))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (Nat.succ n7)))))) ∧ (((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → False) → ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n7)))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (n2 = n3)))))))))) :=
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
