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
v n7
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
* 5 2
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
v n5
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
* 5 3
= 103 13
imp 104 9
all 105
imp 106 9
+ 5 3
= 108 39
imp 109 9
all 110
imp 111 9
= 24 74
imp 113 9
all 114
imp 115 9
imp 116 68
all 117
all 118
s 32
* 120 5
s 121
= 73 122
imp 123 9
all 124
imp 125 9
* 3 122
+ 127 39
= 13 128
imp 129 9
all 130
imp 131 9
imp 132 9
imp 126 133
imp 134 9
imp 135 9
imp 119 136
imp 137 9
imp 138 9
imp 22 139
imp 140 9
imp 141 9
all 142
imp 143 9
imp 144 9
all 145
imp 146 9
imp 147 9
imp 112 148
imp 149 9
imp 150 9
all 151
imp 152 9
imp 107 153
imp 102 154
all 155
all 156
all 157
+ 75 3
= 159 39
imp 160 9
all 161
imp 162 9
v n9
= 24 164
imp 165 9
all 166
imp 167 9
imp 168 68
all 169
all 170
s 25
* 172 5
s 173
= 159 174
imp 175 9
all 176
imp 177 9
* 3 174
+ 179 74
= 13 180
imp 181 9
all 182
imp 183 9
imp 184 9
imp 178 185
imp 186 9
imp 187 9
imp 171 188
imp 189 9
imp 190 9
imp 22 191
imp 192 9
imp 193 9
all 194
imp 195 9
imp 196 9
all 197
imp 198 9
v n8
= 24 200
imp 201 9
all 202
imp 203 9
imp 204 68
all 205
all 206
v n6
s 208
* 209 5
s 210
= 73 211
imp 212 9
all 213
imp 214 9
* 3 211
+ 216 39
= 13 217
imp 218 9
all 219
imp 220 9
imp 221 9
imp 215 222
imp 223 9
imp 224 9
imp 207 225
imp 226 9
imp 227 9
imp 22 228
imp 229 9
imp 230 9
all 231
imp 232 9
imp 233 9
all 234
imp 235 9
s 2
s 237
s 238
* 5 239
s 240
+ 241 3
= 242 54
imp 243 9
all 244
imp 245 9
+ 59 240
= 39 247
imp 248 9
all 249
imp 250 9
imp 251 9
imp 246 252
imp 253 9
imp 48 254
imp 29 255
all 256
all 257
+ 120 3
= 259 77
imp 260 9
all 261
imp 262 9
+ 82 32
= 13 264
imp 265 9
all 266
imp 267 9
imp 268 9
imp 263 269
imp 270 9
imp 271 9
imp 258 272
imp 273 9
imp 274 9
imp 22 275
imp 276 9
imp 277 9
all 278
imp 279 9
imp 280 9
all 281
imp 282 9
* 238 32
* 284 5
+ 13 285
* 284 3
+ 1 287
= 286 288
imp 289 9
all 290
imp 291 9
imp 292 9
all 293
imp 294 9
imp 295 9
imp 283 296
imp 236 297
imp 199 298
imp 163 299
all 300
all 301
all 302
all 303
all 304
s 200
= 24 306
imp 307 9
all 308
imp 309 9
imp 310 68
all 311
all 312
s 209
* 314 5
s 315
= 159 316
imp 317 9
all 318
imp 319 9
* 3 316
+ 321 74
= 13 322
imp 323 9
all 324
imp 325 9
imp 326 9
imp 320 327
imp 328 9
imp 329 9
imp 313 330
imp 331 9
imp 332 9
imp 22 333
imp 334 9
imp 335 9
all 336
imp 337 9
imp 338 9
all 339
imp 340 9
* 2 3
+ 342 1
= 13 343
imp 344 9
all 345
imp 346 9
* 5 208
s 348
+ 349 3
= 350 54
imp 351 9
all 352
imp 353 9
+ 59 348
= 39 355
imp 356 9
all 357
imp 358 9
imp 359 9
imp 354 360
imp 361 9
imp 48 362
imp 29 363
all 364
all 365
imp 366 272
imp 367 9
imp 368 9
imp 22 369
imp 370 9
imp 371 9
all 372
imp 373 9
imp 374 9
all 375
imp 376 9
= 5 288
imp 378 9
all 379
imp 380 9
imp 377 381
imp 347 382
imp 341 383
all 384
all 385
all 386
all 387
= 24 208
imp 389 9
all 390
imp 391 9
imp 392 255
all 393
all 394
* 72 5
s 396
= 259 397
imp 398 9
all 399
imp 400 9
* 3 397
+ 402 32
= 13 403
imp 404 9
all 405
imp 406 9
imp 407 9
imp 401 408
imp 409 9
imp 410 9
imp 395 411
imp 412 9
imp 413 9
imp 22 414
imp 415 9
imp 416 9
all 417
imp 418 9
imp 419 9
all 420
imp 421 9
* 238 13
* 423 343
+ 1 424
= 5 425
imp 426 9
all 427
imp 428 9
imp 422 429
imp 102 430
all 431
all 432
all 433
imp 434 9
imp 388 435
imp 436 9
imp 437 9
imp 305 438
imp 439 9
imp 440 9
imp 158 441
imp 442 9
+ 1 3
= 444 13
imp 445 9
all 446
imp 447 9
= 103 208
imp 449 9
all 450
imp 451 9
= 103 32
imp 453 9
all 454
imp 455 9
= 3 1
imp 456 457
imp 452 458
all 459
imp 204 363
all 461
all 462
= 259 211
imp 464 9
all 465
imp 466 9
+ 216 32
= 13 468
imp 469 9
all 470
imp 471 9
imp 472 9
imp 467 473
imp 474 9
imp 475 9
imp 463 476
imp 477 9
imp 478 9
imp 22 479
imp 480 9
imp 481 9
all 482
imp 483 9
imp 484 9
all 485
imp 486 9
* 208 5
+ 13 488
* 208 3
+ 1 490
= 489 491
imp 492 9
all 493
imp 494 9
imp 495 9
all 496
imp 497 9
imp 487 498
imp 460 499
all 500
all 501
imp 502 9
imp 448 503
imp 504 9
= 444 5
imp 506 9
all 507
imp 508 9
= 103 25
imp 510 9
all 511
imp 512 9
imp 513 458
all 514
* 25 5
+ 13 516
* 25 3
+ 1 518
= 517 519
imp 520 9
all 521
imp 522 9
imp 523 9
all 524
imp 525 9
imp 377 526
imp 515 527
all 528
all 529
imp 530 9
imp 509 531
imp 532 9
+ 32 3
= 534 5
imp 535 9
all 536
imp 537 9
imp 533 538
all 539
imp 540 9
imp 505 541
imp 542 9
imp 377 498
imp 460 544
all 545
all 546
* 13 3
= 548 5
imp 549 9
all 550
imp 551 9
imp 547 552
imp 543 553
all 554
all 555
all 556
= 39 2
imp 558 9
+ 209 3
= 560 174
imp 561 9
all 562
imp 563 9
+ 179 208
= 13 565
imp 566 9
all 567
imp 568 9
imp 569 9
imp 564 570
imp 571 9
imp 572 9
imp 171 573
imp 574 9
imp 575 9
imp 22 576
imp 577 9
imp 578 9
all 579
imp 580 9
imp 581 9
all 582
imp 583 9
= 32 0
= 13 0
imp 585 586
= 444 39
imp 588 9
all 589
imp 590 9
= 444 32
imp 592 9
all 593
imp 594 9
imp 168 363
all 596
all 597
= 259 174
imp 599 9
all 600
imp 601 9
+ 179 32
= 13 603
imp 604 9
all 605
imp 606 9
imp 607 9
imp 602 608
imp 609 9
imp 610 9
imp 598 611
imp 612 9
imp 613 9
imp 22 614
imp 615 9
imp 616 9
all 617
imp 618 9
imp 619 9
all 620
imp 621 9
imp 622 526
imp 515 623
all 624
all 625
imp 626 9
imp 595 627
imp 628 9
= 103 200
imp 630 9
all 631
imp 632 9
imp 633 458
all 634
* 200 5
+ 13 636
* 200 3
+ 1 638
= 637 639
imp 640 9
all 641
imp 642 9
imp 643 9
all 644
imp 645 9
imp 377 646
imp 635 647
all 648
all 649
imp 650 9
imp 509 651
imp 652 9
+ 39 3
= 654 5
imp 655 9
all 656
imp 657 9
imp 653 658
all 659
imp 660 9
imp 629 661
imp 662 9
imp 591 663
imp 664 9
imp 587 665
imp 666 9
= 4 74
imp 668 9
all 669
imp 670 9
+ 2 5
= 672 39
imp 671 673
+ 74 3
= 675 2
imp 676 9
all 677
imp 678 9
= 5 0
imp 679 680
imp 681 9
imp 674 682
imp 683 9
imp 392 68
all 685
all 686
imp 687 411
imp 688 9
imp 689 9
imp 22 690
imp 691 9
imp 692 9
all 693
imp 694 9
imp 695 9
all 696
imp 697 9
= 13 3
imp 698 699
imp 684 700
imp 667 701
imp 584 702
imp 559 703
all 704
all 705
all 706
all 707
all 708
= 1 0
= 3 0
imp 710 711
= 444 1
imp 713 9
all 714
imp 715 9
= 103 1
imp 717 9
all 718
imp 719 9
imp 720 458
all 721
+ 13 6
* 1 3
+ 1 724
= 723 725
imp 726 9
all 727
imp 728 9
imp 729 9
all 730
imp 731 9
imp 377 732
imp 722 733
all 734
all 735
imp 736 9
imp 509 737
imp 738 9
+ 13 3
= 740 5
imp 741 9
all 742
imp 743 9
imp 739 744
all 745
imp 746 9
imp 739 747
imp 748 9
imp 716 749
imp 750 9
imp 712 751
imp 752 9
imp 753 457
all 754
= 2 0
imp 756 711
= 444 2
imp 758 9
all 759
imp 760 9
= 103 2
imp 762 9
all 763
imp 764 9
imp 765 458
all 766
* 2 5
+ 13 768
+ 1 342
= 769 770
imp 771 9
all 772
imp 773 9
imp 774 9
all 775
imp 776 9
imp 377 777
imp 767 778
all 779
all 780
imp 781 9
imp 509 782
imp 783 9
imp 784 744
all 785
imp 786 9
imp 784 787
imp 788 9
imp 761 789
imp 790 9
imp 757 791
imp 792 9
imp 793 457
all 794
imp 795 9
imp 755 796
imp 797 9
imp 798 9
imp 709 799
imp 800 9
imp 557 801
imp 443 802"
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
= 246 5
imp 247 89
all 248
imp 249 89
imp 250 212
all 251
= 25 127
imp 253 89
all 254
imp 255 89
imp 256 216
imp 132 206
imp 258 89
imp 257 259
imp 260 89
imp 261 257
all 262
all 263
all 264
= 7 17
imp 266 89
all 267
imp 268 89
imp 215 269
all 270
all 271
s 142
+ 273 1
v n5
s 275
= 274 276
imp 277 89
all 278
imp 279 89
* 273 5
+ 281 127
= 282 275
* 273 1
+ 284 17
= 285 275
imp 286 219
imp 283 287
imp 280 288
all 289
all 290
all 291
all 292
all 293
all 294
s 127
= 184 296
imp 297 89
all 298
imp 299 89
* 296 1
+ 301 17
= 302 142
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
= 7 296
imp 310 89
all 311
imp 312 89
+ 301 5
= 314 142
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 321 119
imp 309 322
all 323
all 324
all 325
all 326
* 183 127
s 328
= 7 329
imp 330 89
all 331
imp 332 89
* 1 329
+ 334 5
= 142 335
imp 336 89
all 337
imp 338 89
imp 339 89
imp 333 340
imp 341 89
* 329 1
+ 343 5
= 344 142
imp 345 89
all 346
imp 347 89
imp 348 89
imp 333 349
imp 350 89
imp 342 351
all 352
all 353
all 354
all 355
* 296 142
s 357
= 184 358
imp 359 89
all 360
imp 361 89
* 1 358
+ 363 17
= 275 364
imp 365 89
all 366
imp 367 89
imp 368 89
imp 362 369
imp 370 89
= 7 358
imp 372 89
all 373
imp 374 89
+ 363 5
= 275 376
imp 377 89
all 378
imp 379 89
imp 380 89
imp 375 381
imp 382 89
imp 383 119
imp 371 384
all 385
all 386
all 387
all 388
all 389
s 51
+ 391 1
* 51 5
s 393
= 392 394
imp 395 89
all 396
imp 397 89
* 1 394
+ 399 51
= 17 400
imp 401 89
all 402
imp 403 89
imp 404 89
imp 398 405
imp 406 89
= 184 0
imp 408 89
all 409
imp 410 89
v n6
* 5 412
s 413
+ 414 1
s 183
* 416 127
s 417
= 415 418
imp 419 89
all 420
imp 421 89
* 1 418
+ 423 413
= 142 424
imp 425 89
all 426
imp 427 89
imp 428 89
imp 422 429
imp 430 89
imp 342 431
imp 411 432
all 433
all 434
+ 296 1
= 436 394
imp 437 89
all 438
imp 439 89
+ 399 127
= 17 441
imp 442 89
all 443
imp 444 89
imp 445 89
imp 440 446
imp 447 89
imp 448 89
imp 435 449
imp 450 89
imp 451 89
imp 407 452
imp 453 89
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
= 1 51
imp 460 461
all 462
all 463
= 246 6
imp 465 89
all 466
imp 467 89
all 468
= 314 17
imp 470 89
all 471
imp 472 89
imp 473 89
imp 313 474
imp 475 89
imp 476 89
all 477
imp 478 89
all 479
all 480
imp 351 342
all 482
all 483
all 484
all 485
imp 342 89
all 487
imp 488 89
all 489
all 490
all 491
s 412
= 184 493
imp 494 89
all 495
imp 496 89
v n7
* 5 498
s 499
+ 500 1
= 501 418
imp 502 89
all 503
imp 504 89
+ 423 499
= 142 506
imp 507 89
all 508
imp 509 89
imp 510 89
imp 505 511
imp 512 89
imp 342 513
imp 497 514
all 515
all 516
s 273
* 518 5
s 519
= 436 520
imp 521 89
all 522
imp 523 89
* 1 520
+ 525 127
= 17 526
imp 527 89
all 528
imp 529 89
imp 530 89
imp 524 531
imp 532 89
imp 533 89
imp 517 534
imp 535 89
imp 536 89
imp 407 537
imp 538 89
imp 539 89
all 540
imp 541 89
imp 542 89
all 543
imp 544 89
= 184 498
imp 546 89
all 547
imp 548 89
v n8
* 5 550
s 551
+ 552 1
= 553 418
imp 554 89
all 555
imp 556 89
+ 423 551
= 142 558
imp 559 89
all 560
imp 561 89
imp 562 89
imp 557 563
imp 564 89
imp 342 565
imp 549 566
all 567
all 568
* 276 5
s 570
= 436 571
imp 572 89
all 573
imp 574 89
* 1 571
+ 576 127
= 17 577
imp 578 89
all 579
imp 580 89
imp 581 89
imp 575 582
imp 583 89
imp 584 89
imp 569 585
imp 586 89
imp 587 89
imp 407 588
imp 589 89
imp 590 89
all 591
imp 592 89
imp 593 89
all 594
imp 595 89
* 1 127
= 5 597
imp 598 89
imp 596 599
imp 600 89
imp 601 89
all 602
imp 603 89
imp 545 604
all 605
all 606
all 607
= 274 571
imp 609 89
all 610
imp 611 89
+ 576 142
= 17 613
imp 614 89
all 615
imp 616 89
imp 617 89
imp 612 618
imp 619 89
imp 620 89
imp 569 621
imp 622 89
imp 623 89
imp 407 624
imp 625 89
imp 626 89
all 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 596 119
imp 632 633
all 634
all 635
all 636
all 637
= 246 17
imp 639 89
all 640
imp 641 89
= 246 69
imp 643 89
all 644
imp 645 89
imp 250 646
imp 642 647
all 648
all 649
* 127 1
= 651 17
imp 652 89
all 653
imp 654 89
= 651 69
imp 656 89
all 657
imp 658 89
imp 655 659
all 660
all 661
all 662
imp 188 123
all 664
all 665
= 25 69
imp 667 89
all 668
imp 669 89
imp 250 670
all 671
all 672
= 8 127
imp 674 89
all 675
imp 676 89
= 59 17
imp 678 89
all 679
imp 680 89
imp 677 681
imp 250 682
all 683
imp 136 89
imp 684 685
imp 686 89
imp 687 89
imp 250 688
imp 689 89
imp 690 89
all 691
imp 692 89
all 693
all 694
* 5 5
* 5 696
s 697
= 58 698
imp 699 89
all 700
imp 701 89
imp 250 702
all 703
* 127 17
* 705 59
* 163 70
= 706 707
all 708
all 709
all 710
all 711
= 246 142
imp 713 89
all 714
imp 715 89
= 8 142
imp 717 89
all 718
imp 719 89
= 59 275
imp 721 89
all 722
imp 723 89
imp 720 724
imp 250 725
all 726
* 183 275
s 728
* 729 5
* 296 275
s 731
* 732 1
s 733
= 730 734
imp 735 89
all 736
imp 737 89
imp 738 89
all 739
imp 740 89
imp 269 741
imp 256 742
imp 727 743
imp 716 744
all 745
all 746
all 747
all 748
s 70
* 5 750
+ 751 1
* 17 752
s 753
s 69
* 755 750
= 754 756
all 757
all 758
all 759
= 59 127
imp 761 89
all 762
imp 763 89
imp 219 764
imp 250 765
all 766
= 7 127
imp 768 89
all 769
imp 770 89
* 6 142
s 772
* 773 1
* 358 17
s 775
= 774 776
imp 777 89
all 778
imp 779 89
imp 771 780
all 781
imp 782 89
all 783
imp 784 89
imp 767 785
imp 642 786
all 787
all 788
s 301
+ 705 5
* 790 791
+ 17 792
* 1 791
+ 794 17
* 795 296
+ 796 5
= 793 797
all 798
all 799
all 800
all 801
* 358 1
= 803 5
imp 804 89
all 805
imp 806 89
+ 275 5
= 808 364
imp 809 89
all 810
imp 811 89
imp 812 89
imp 362 813
imp 814 89
imp 807 815
imp 371 816
all 817
all 818
all 819
all 820
all 821
= 246 127
imp 823 89
all 824
imp 825 89
= 59 142
imp 827 89
all 828
imp 829 89
imp 677 830
imp 250 831
all 832
= 5 364
imp 834 89
all 835
imp 836 89
imp 837 89
imp 362 838
imp 839 89
= 184 275
imp 841 89
all 842
imp 843 89
* 183 412
s 845
= 7 846
imp 847 89
all 848
imp 849 89
* 1 846
+ 851 5
= 498 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 850 857
imp 858 89
= 127 852
imp 860 89
all 861
imp 862 89
imp 863 89
imp 850 864
imp 865 89
imp 859 866
imp 844 867
all 868
all 869
imp 870 89
imp 840 871
imp 872 89
imp 873 89
all 874
imp 875 89
imp 677 876
imp 833 877
imp 826 878
all 879
all 880
all 881
all 882
imp 342 720
all 884
all 885
all 886
all 887
= 143 5
imp 889 89
all 890
imp 891 89
* 183 142
s 893
= 7 894
imp 895 89
all 896
imp 897 89
* 1 894
+ 899 5
= 127 900
imp 901 89
all 902
imp 903 89
imp 904 89
imp 898 905
imp 906 89
imp 859 907
imp 844 908
all 909
all 910
imp 911 89
all 912
imp 913 89
imp 892 914
imp 684 915
imp 250 916
all 917
all 918
all 919
all 920
s 281
= 436 922
imp 923 89
all 924
imp 925 89
* 1 922
+ 927 127
= 17 928
imp 929 89
all 930
imp 931 89
imp 932 89
imp 926 933
imp 934 89
= 184 412
imp 936 89
all 937
imp 938 89
* 183 498
s 940
= 7 941
imp 942 89
all 943
imp 944 89
* 1 941
+ 946 5
= 550 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 945 952
imp 953 89
imp 954 342
imp 939 955
all 956
all 957
imp 958 89
imp 935 959
imp 960 89
imp 961 89
all 962
imp 963 89
imp 964 89
all 965
imp 966 89
all 967
all 968
all 969
all 970
* 183 550
s 972
= 7 973
imp 974 89
all 975
imp 976 89
v n9
* 1 973
+ 979 5
= 978 980
imp 981 89
all 982
imp 983 89
imp 984 89
imp 977 985
imp 986 89
imp 987 859
imp 844 988
all 989
all 990
= 184 127
imp 992 89
all 993
imp 994 89
= 275 900
imp 996 89
all 997
imp 998 89
imp 999 89
imp 898 1000
imp 1001 89
imp 1002 859
imp 995 1003
imp 991 1004
all 1005
all 1006
all 1007
all 1008
all 1009
all 1010
all 1011
imp 939 514
all 1013
all 1014
imp 935 89
imp 1015 1016
imp 1017 89
imp 1018 89
imp 407 1019
imp 1020 89
imp 1021 89
all 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
* 127 275
s 1028
+ 1029 1
= 1030 520
imp 1031 89
all 1032
imp 1033 89
+ 525 1028
= 17 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
imp 1034 1040
imp 1041 89
imp 1042 89
imp 517 1043
imp 1044 89
imp 1045 89
imp 407 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1027 1054
all 1055
all 1056
all 1057
imp 1027 250
all 1059
all 1060
imp 250 1061
all 1062
+ 69 1
= 1064 127
imp 1065 89
imp 771 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
all 1072
imp 1073 89
imp 250 1074
all 1075
all 1076
= 17 0
= 5 0
imp 1078 1079
= 7 142
imp 1081 89
all 1082
imp 1083 89
+ 705 1
= 1085 142
imp 1086 89
imp 1084 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 826 1092
imp 1093 89
imp 1080 1094
imp 1095 89
imp 1068 1096
all 1097
all 1098
all 1099
all 1100
imp 1079 206
imp 642 1071
imp 1103 89
imp 1102 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
all 1109
all 1110
= 1 127
imp 1078 1112
+ 651 5
= 1114 142
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
imp 771 1119
imp 1120 89
imp 826 1121
imp 1122 89
imp 1113 1123
imp 1124 89
imp 1068 1125
all 1126
all 1127
all 1128
all 1129
= 1 17
imp 1079 1131
+ 70 5
= 1133 127
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
imp 269 1138
imp 1139 89
imp 642 1140
imp 1141 89
imp 1132 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
all 1147
all 1148
= 391 0
= 1 5
imp 1150 1151
= 246 391
imp 1153 89
all 1154
imp 1155 89
= 7 391
imp 1157 89
all 1158
imp 1159 89
* 391 1
+ 1161 5
= 1162 17
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 1160 1167
imp 1168 89
imp 1156 1169
imp 1170 89
imp 1152 1171
imp 1172 89
imp 207 461
imp 1173 1174
all 1175
all 1176
+ 1 1
= 5 1178
imp 1179 89
all 1180
imp 1181 89
= 1161 5
imp 1183 89
all 1184
imp 1185 89
imp 1182 1186
imp 1186 1182
imp 1188 89
imp 1187 1189
imp 1190 89
all 1191
imp 231 89
all 1193
imp 1194 89
imp 1195 206
all 1196
= 651 18
imp 1198 89
all 1199
imp 1200 89
= 651 5
imp 1202 89
all 1203
imp 1204 89
imp 1201 1205
imp 655 1206
all 1207
all 1208
all 1209
imp 1201 655
imp 1205 1211
all 1212
all 1213
all 1214
+ 17 163
+ 0 651
= 1216 1217
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
= 70 5
imp 1225 89
all 1226
imp 1227 89
imp 1224 1228
all 1229
all 1230
* 142 5
+ 127 1232
* 142 1
+ 17 1234
= 1233 1235
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
+ 17 1232
+ 127 1234
= 1243 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 1242 1251
all 1252
all 1253
all 1254
= 436 275
imp 1256 89
all 1257
imp 1258 89
* 142 127
+ 1260 17
= 1261 275
imp 1262 89
imp 1259 1263
imp 1264 89
= 7 275
imp 1266 89
all 1267
imp 1268 89
+ 1232 1
= 1270 275
imp 1271 89
imp 1269 1272
imp 1273 89
= 127 5
= 17 1
imp 1276 89
imp 1275 1277
imp 1278 89
imp 1274 1279
imp 1265 1280
all 1281
all 1282
all 1283
all 1284
all 1285
all 1286
imp 1125 1068
imp 1096 1288
imp 826 1289
all 1290
all 1291
all 1292
all 1293
imp 1125 1065
imp 1096 1295
all 1296
all 1297
all 1298
all 1299
+ 142 651
= 1216 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1144 1308
all 1309
all 1310
all 1311
imp 207 123
imp 1228 1313
all 1314
all 1315
+ 17 142
* 275 5
+ 1317 1318
+ 17 127
* 275 1
+ 1320 1321
= 1319 1322
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
+ 142 1318
+ 127 1321
= 1330 1331
imp 1332 89
all 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1329 1338
all 1339
all 1340
all 1341
all 1342
imp 1338 1329
all 1344
all 1345
all 1346
all 1347
imp 1228 1224
all 1349
all 1350
+ 127 17
+ 1352 1234
= 1233 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 1205
imp 1205 1360
imp 1362 89
imp 1361 1363
imp 1364 89
all 1365
all 1366
all 1367
+ 1320 1
= 1369 5
imp 1370 89
all 1371
imp 1372 89
imp 201 1373
imp 1242 1374
all 1375
all 1376
all 1377
+ 5 127
= 184 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 123
imp 1242 1384
all 1385
all 1386
all 1387
imp 771 119
imp 995 1389
imp 1242 1390
all 1391
all 1392
all 1393
+ 127 1318
+ 17 1321
= 1395 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
= 1330 1396
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1403 1410
imp 1338 1411
all 1412
all 1413
all 1414
all 1415
+ 17 651
= 1216 1417
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
all 1424
all 1425
* 0 5
+ 127 1427
+ 17 48
= 1428 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1436 119
imp 119 1436
imp 1438 89
imp 1437 1439
imp 1440 89
all 1441
all 1442
= 142 0
= 5 127
imp 1444 1445
= 246 275
imp 1447 89
all 1448
imp 1449 89
+ 1321 17
= 1451 142
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 844 1456
imp 1457 89
imp 1450 1458
imp 1459 89
imp 1446 1460
imp 1461 89
imp 1444 1131
+ 1321 5
= 1464 127
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
imp 1269 1469
imp 1470 89
imp 1450 1471
imp 1472 89
imp 1463 1473
imp 1474 89
* 412 5
+ 275 1476
* 412 1
+ 142 1478
= 1477 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1486 119
imp 119 1486
imp 1488 89
imp 1487 1489
imp 1490 89
imp 1475 1491
imp 1462 1492
all 1493
all 1494
all 1495
all 1496
all 1497
imp 1078 1445
+ 651 17
= 1500 142
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 995 1505
imp 1506 89
imp 826 1507
imp 1508 89
imp 1499 1509
imp 1510 89
imp 1125 119
imp 1511 1512
all 1513
all 1514
all 1515
all 1516
= 1133 0
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
imp 269 1522
imp 1523 89
imp 642 1524
imp 1525 89
imp 1102 1526
imp 1527 89
imp 1528 206
all 1529
all 1530
= 70 127
imp 1532 89
all 1533
imp 1534 89
imp 206 1535
imp 1535 206
imp 1537 89
imp 1536 1538
imp 1539 89
imp 1144 1540
all 1541
all 1542
all 1543
+ 142 69
+ 127 70
= 1545 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1079 1112
= 1133 142
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 269 1559
imp 1560 89
imp 642 1561
imp 1562 89
imp 1554 1563
imp 1564 89
imp 1565 1131
all 1566
imp 201 1567
imp 1553 1568
all 1569
all 1570
all 1571
imp 1173 206
all 1573
imp 1182 1574
imp 1574 1182
imp 1576 89
imp 1575 1577
imp 1578 89
all 1579
imp 1182 89
imp 1173 461
all 1582
imp 1581 1583
imp 1583 1581
imp 1585 89
imp 1584 1586
imp 1587 89
all 1588
* 391 5
+ 1590 51
= 1161 1591
imp 1592 89
all 1593
all 1594
imp 1594 89
imp 1596 89
all 1597
= 1591 1178
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
+ 1161 51
= 5 1605
imp 1606 89
all 1607
imp 1608 89
imp 1581 1609
imp 1609 1581
imp 1611 89
imp 1610 1612
imp 1613 89
all 1614
imp 681 461
imp 764 1616
all 1617
imp 764 461
imp 681 1619
all 1620
imp 1618 1621
all 1622
all 1623
= 48 5
imp 1625 89
all 1626
imp 1627 89
imp 1628 206
all 1629
imp 681 119
imp 1228 1631
all 1632
all 1633
= 59 51
imp 1635 89
all 1636
imp 1637 89
imp 1638 461
all 1639
+ 705 51
= 59 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 1616
all 1646
all 1647
all 1648
= 59 391
imp 1650 89
all 1651
imp 1652 89
imp 1653 1616
all 1654
imp 1655 1609
imp 1609 1655
imp 1657 89
imp 1656 1658
imp 1659 89
all 1660
imp 1228 1205
imp 655 1662
all 1663
all 1664
all 1665
imp 830 1616
all 1667
imp 1618 1668
imp 655 1669
all 1670
all 1671
all 1672
* 5 275
s 1674
+ 1675 1
= 1676 418
imp 1677 89
all 1678
imp 1679 89
+ 423 1674
= 142 1681
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
imp 1680 1686
imp 1687 89
imp 342 1688
imp 411 1689
all 1690
all 1691
imp 407 89
imp 1692 1693
imp 1694 89
imp 1695 89
imp 407 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
all 1704
imp 1027 89
all 1706
imp 1707 89
all 1708
all 1709
imp 681 681
imp 102 1711
all 1712
imp 1713 89
imp 92 1714
imp 1715 89
imp 1716 89
imp 102 1717
imp 1718 89
all 1719
imp 764 681
imp 830 1721
all 1722
imp 1723 89
imp 681 1724
imp 1725 89
imp 1726 89
imp 764 1727
imp 1728 89
imp 830 681
imp 764 1730
all 1731
imp 1732 89
imp 764 1733
imp 1734 89
imp 1735 89
imp 681 1736
imp 1737 89
imp 1729 1738
all 1739
all 1740
all 1741
= 1234 127
imp 1743 89
all 1744
imp 1745 89
imp 1242 1403
imp 1746 1747
all 1748
all 1749
all 1750
all 1751
imp 724 681
imp 830 1753
all 1754
imp 1755 89
imp 830 1756
imp 1757 89
imp 1758 89
imp 764 1759
imp 1760 89
imp 764 1753
all 1762
imp 1763 89
imp 830 1764
imp 1765 89
imp 1766 89
imp 681 1767
imp 1768 89
imp 1761 1769
imp 1338 1770
all 1771
all 1772
all 1773
all 1774
= 127 0
= 5 17
imp 1776 1777
= 184 142
imp 1779 89
all 1780
imp 1781 89
+ 1234 17
= 1783 127
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1782 1788
imp 1789 89
imp 716 1790
imp 1791 89
imp 1778 1792
imp 1793 89
imp 724 1730
all 1795
imp 1796 89
imp 764 1797
imp 1798 89
imp 1799 89
imp 830 1800
imp 1801 89
imp 1769 1802
imp 1794 1803
all 1804
all 1805
all 1806
all 1807
imp 1729 89
all 1809
imp 1810 89
imp 256 1811
all 1812
all 1813
all 1814
all 1811
all 1816
* 705 1
= 1818 163
imp 1819 89
all 1820
imp 1821 89
imp 1228 1822
all 1823
all 1824
all 1825
imp 1078 89
imp 1822 1228
imp 1827 1828
all 1829
all 1830
all 1831
= 651 275
imp 1833 89
all 1834
imp 1835 89
= 651 142
imp 1837 89
all 1838
imp 1839 89
= 59 412
imp 1841 89
all 1842
imp 1843 89
imp 724 830
imp 1844 1845
all 1846
imp 1847 89
imp 1840 1848
imp 1849 89
imp 1850 89
imp 1836 1851
imp 1852 89
* 17 275
= 59 1854
imp 1855 89
all 1856
imp 1857 89
* 17 142
= 59 1859
imp 1860 89
all 1861
imp 1862 89
* 17 127
= 59 1864
imp 1865 89
all 1866
imp 1867 89
imp 1863 1868
imp 1858 1869
imp 1853 1870
all 1871
all 1872
all 1873
all 1874
all 1875
imp 119 1228
all 1877
all 1878
= 55 17
imp 1880 89
all 1881
imp 1882 89
imp 681 1638
imp 764 1884
all 1885
imp 1886 89
imp 97 1887
imp 1888 89
imp 1889 89
imp 1883 1890
imp 1891 89
imp 1618 1892
all 1893
all 1894
= 59 705
imp 1896 89
all 1897
imp 1898 89
imp 1899 764
imp 764 1899
imp 1901 89
imp 1900 1902
imp 1903 89
imp 1621 1904
all 1905
all 1906
all 1907
imp 1653 461
imp 681 1909
all 1910
* 5 391
s 1912
+ 1913 1
= 1914 418
imp 1915 89
all 1916
imp 1917 89
+ 423 1912
= 142 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1918 1924
imp 1925 89
imp 342 1926
imp 939 1927
all 1928
all 1929
imp 1930 1016
imp 1931 89
imp 1932 89
imp 407 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 1668
all 1942
all 1943
imp 1911 1944
all 1945
imp 1911 1609
imp 1609 1911
imp 1948 89
imp 1947 1949
imp 1950 89
all 1951
imp 549 1927
all 1953
all 1954
imp 1955 621
imp 1956 89
imp 1957 89
imp 407 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 844 1927
all 1967
all 1968
* 296 5
s 1970
= 274 1971
imp 1972 89
all 1973
imp 1974 89
* 1 1971
+ 1976 142
= 17 1977
imp 1978 89
all 1979
imp 1980 89
imp 1981 89
imp 1975 1982
imp 1983 89
imp 1984 89
imp 1969 1985
imp 1986 89
imp 1987 89
imp 407 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
imp 720 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 681 2002
imp 1966 2003
all 2004
all 2005
all 2006
+ 276 1
= 2008 142
imp 2009 89
all 2010
imp 2011 89
= 184 978
imp 2013 89
all 2014
imp 2015 89
imp 2016 1927
all 2017
all 2018
s 498
* 2020 5
s 2021
= 2008 2022
imp 2023 89
all 2024
imp 2025 89
* 1 2022
+ 2027 275
= 17 2028
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
imp 2026 2033
imp 2034 89
imp 2035 89
imp 2019 2036
imp 2037 89
imp 2038 89
imp 407 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
= 184 550
imp 2048 89
all 2049
imp 2050 89
imp 2051 1927
all 2052
all 2053
* 493 5
s 2055
= 274 2056
imp 2057 89
all 2058
imp 2059 89
* 1 2056
+ 2061 142
= 17 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
imp 2060 2067
imp 2068 89
imp 2069 89
imp 2054 2070
imp 2071 89
imp 2072 89
imp 407 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
s 391
s 2082
s 2083
* 5 2084
s 2085
+ 2086 1
= 2087 418
imp 2088 89
all 2089
imp 2090 89
+ 423 2085
= 142 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
imp 2091 2097
imp 2098 89
imp 342 2099
imp 549 2100
all 2101
all 2102
imp 2103 585
imp 2104 89
imp 2105 89
imp 407 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
* 2083 127
* 2115 5
+ 17 2116
* 2115 1
+ 51 2118
= 2117 2119
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
imp 2114 2127
imp 2081 2128
imp 2047 2129
imp 2012 2130
all 2131
all 2132
all 2133
all 2134
all 2135
s 550
= 184 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 1927
all 2142
all 2143
s 493
* 2145 5
s 2146
= 2008 2147
imp 2148 89
all 2149
imp 2150 89
* 1 2147
+ 2152 275
= 17 2153
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
imp 2151 2158
imp 2159 89
imp 2160 89
imp 2144 2161
imp 2162 89
imp 2163 89
imp 407 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
= 17 1605
imp 2173 89
all 2174
imp 2175 89
imp 549 432
all 2177
all 2178
imp 2179 585
imp 2180 89
imp 2181 89
imp 407 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
= 5 2119
imp 2191 89
all 2192
imp 2193 89
imp 2190 2194
imp 2176 2195
imp 2172 2196
all 2197
all 2198
all 2199
all 2200
imp 939 2100
all 2202
all 2203
imp 2204 1016
imp 2205 89
imp 2206 89
imp 407 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
* 2083 17
* 2216 1605
+ 51 2217
= 5 2218
imp 2219 89
all 2220
imp 2221 89
imp 2215 2222
imp 1966 2223
all 2224
all 2225
all 2226
imp 2227 89
imp 2201 2228
imp 2229 89
imp 2230 89
imp 2136 2231
imp 2232 89
imp 2233 89
imp 2007 2234
imp 2235 89
imp 1844 1619
all 2237
imp 2051 432
all 2239
all 2240
= 436 2056
imp 2242 89
all 2243
imp 2244 89
+ 2061 127
= 17 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 2245 2251
imp 2252 89
imp 2253 89
imp 2241 2254
imp 2255 89
imp 2256 89
imp 407 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
+ 17 1476
+ 51 1478
= 2266 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2265 2274
imp 2238 2275
all 2276
all 2277
imp 2278 89
imp 642 2279
imp 2280 89
= 59 498
imp 2282 89
all 2283
imp 2284 89
imp 2285 1619
all 2286
* 498 5
+ 17 2288
* 498 1
+ 51 2290
= 2289 2291
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2190 2298
imp 2287 2299
all 2300
all 2301
imp 2302 89
imp 250 2303
imp 2304 89
imp 2305 136
all 2306
imp 2307 89
imp 2281 2308
imp 2309 89
imp 2190 2274
imp 2238 2311
all 2312
all 2313
imp 2314 1228
imp 2310 2315
all 2316
all 2317
all 2318
= 184 2020
imp 2320 89
all 2321
imp 2322 89
imp 2323 1927
all 2324
all 2325
s 276
* 2327 5
s 2328
= 274 2329
imp 2330 89
all 2331
imp 2332 89
* 1 2329
+ 2334 142
= 17 2335
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
imp 2333 2340
imp 2341 89
imp 2342 89
imp 2326 2343
imp 2344 89
imp 2345 89
imp 407 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
* 2083 5
= 2355 0
imp 2356 206
= 246 2216
imp 2358 89
all 2359
imp 2360 89
* 2083 275
= 59 2362
imp 2363 89
all 2364
imp 2365 89
imp 2366 1619
all 2367
* 2362 5
+ 17 2369
* 2362 1
+ 51 2371
= 2370 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2190 2379
imp 2368 2380
all 2381
all 2382
imp 2383 89
imp 250 2384
imp 2385 89
* 2083 412
= 59 2387
imp 2388 89
all 2389
imp 2390 89
imp 2391 1619
all 2392
* 2387 5
+ 17 2394
* 2387 1
+ 51 2396
= 2395 2397
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2190 2404
imp 2393 2405
all 2406
all 2407
imp 2408 89
imp 250 2409
imp 2410 89
imp 2411 123
all 2412
imp 2413 89
imp 2386 2414
imp 2415 89
imp 2361 2416
imp 2417 89
imp 2357 2418
imp 2419 89
imp 2420 1151
imp 2354 2421
all 2422
all 2423
all 2424
imp 2319 2425
imp 2236 2426
= 184 51
imp 2428 89
all 2429
imp 2430 89
imp 2431 1689
all 2432
all 2433
s 1590
= 436 2435
imp 2436 89
all 2437
imp 2438 89
* 1 2435
+ 2440 127
= 17 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 2439 2446
imp 2447 89
imp 2448 89
imp 2434 2449
imp 2450 89
imp 2451 89
imp 407 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
all 2460
imp 1150 206
imp 1653 1619
all 2463
+ 17 1590
+ 51 1161
= 2465 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2190 2473
imp 2464 2474
all 2475
all 2476
imp 2477 89
imp 250 2478
imp 2479 89
imp 2480 123
all 2481
imp 2482 89
imp 2480 2483
imp 2484 89
imp 1156 2485
imp 2486 89
imp 2462 2487
imp 2488 89
imp 2489 461
all 2490
imp 261 258
all 2492
all 2493
all 2494
+ 127 393
+ 17 55
= 2496 2497
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
all 2504
all 2505
= 51 0
imp 2507 206
= 246 51
imp 2509 89
all 2510
imp 2511 89
imp 1638 1619
all 2513
+ 17 393
+ 51 55
= 2515 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2190 2523
imp 2514 2524
all 2525
all 2526
imp 2527 89
imp 250 2528
imp 2529 89
imp 2530 123
all 2531
imp 2532 89
imp 2530 2533
imp 2534 89
imp 2512 2535
imp 2536 89
imp 2508 2537
imp 2538 89
imp 2539 461
all 2540
imp 2491 89
imp 2541 2542
imp 2543 89
= 142 391
imp 2545 89
+ 493 1
= 2547 2022
imp 2548 89
all 2549
imp 2550 89
+ 2027 412
= 17 2552
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
imp 2551 2557
imp 2558 89
imp 2559 89
imp 2019 2560
imp 2561 89
imp 2562 89
imp 407 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 1776 1078
imp 2016 432
all 2573
all 2574
= 436 2022
imp 2576 89
all 2577
imp 2578 89
+ 2027 127
= 17 2580
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
imp 2579 2585
imp 2586 89
imp 2587 89
imp 2575 2588
imp 2589 89
imp 2590 89
imp 407 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 2298
imp 2287 2600
all 2601
all 2602
imp 2603 89
imp 826 2604
imp 2605 89
= 59 550
imp 2607 89
all 2608
imp 2609 89
imp 2610 1619
all 2611
* 550 5
+ 17 2613
* 550 1
+ 51 2615
= 2614 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2190 2623
imp 2612 2624
all 2625
all 2626
imp 2627 89
imp 250 2628
imp 2629 89
imp 2630 892
all 2631
imp 2632 89
imp 2606 2633
imp 2634 89
imp 716 2635
imp 2636 89
imp 2572 2637
imp 2638 89
= 392 275
imp 2640 89
all 2641
imp 2642 89
+ 391 5
= 2644 142
imp 2643 2645
+ 275 1
= 2647 391
imp 2648 89
all 2649
imp 2650 89
imp 2651 1079
imp 2652 89
imp 2646 2653
imp 2654 89
imp 1941 1276
imp 2655 2656
imp 2639 2657
imp 2571 2658
imp 2546 2659
all 2660
all 2661
all 2662
all 2663
all 2664
hyp
= 2647 51
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
= 17 208
imp 2672 89
all 2673
spec 251 5 2666
= 0 5
imp 2676 89
= 2 17
imp 2678 89
all 2679
imp 2680 89
= 0 1
imp 2682 89
imp 2683 250
imp 112 2684
spec 225 0 2666
spec 2685 5 2686
spec 112 5 2666
mp 2681 2687 2688
= 275 1
= 392 391
refl 5
law 2692
subst 1131 5 0 2666 2693
+ 391 0
= 2695 1
+ 51 51
= 1 391
= 1 2697
= 2697 1
+ 51 0
s 2701
= 2702 208
add0 51
law 2704
refl 2702
law 2706
subst 2703 2701 51 2705 2707
addS 51 0
law 2709
subst 2700 2702 391 2708 2710
refl 2697
law 2712
subst 2699 2697 391 2711 2713
refl 391
law 2715
subst 2698 391 2697 2714 2716
+ 2697 0
add0 2697
law 2719
+ 1 0
= 2695 2721
refl 2695
law 2723
subst 2722 391 2697 2714 2724
subst 2696 2718 2697 2720 2725
subst 2696 2697 391 2717 2726
subst 2691 0 5 2694 2727
+ 391 17
= 1 2729
= 392 412
imp 2731 89
all 2732
imp 2733 89
imp 2734 2640
+ 412 1
= 2736 391
imp 2737 89
all 2738
imp 2739 89
imp 2740 206
imp 2741 89
imp 2735 2742
imp 2743 89
imp 2744 2735
= 25 498
imp 2746 89
all 2747
imp 2748 89
= 8 412
imp 2749 2750
+ 498 1
= 2752 17
imp 2753 89
all 2754
imp 2755 89
imp 2756 206
imp 2757 89
imp 2751 2758
imp 2759 89
imp 2760 2751
all 2761
spec 264 142 2666
spec 2762 391 2763
spec 2745 5 2764
mp 2655 2765 2666
= 2736 5
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
= 7 412
imp 2772 89
all 2773
imp 2774 89
imp 2771 2775
spec 271 142 2666
spec 2776 51 2777
mp 2671 2778 2666
mp 2643 2766 2779
refl 2644
law 2781
subst 2730 2644 142 2780 2782
subst 2690 2644 391 2728 2783
mp 2545 2666 2784
intro 2785
refl 0
law 2787
subst 206 0 5 2666 2788
mp 1079 2786 2789
intro 2790
mp 2677 2689 2791
mp 642 2675 2792
= 142 2355
imp 2356 1776
v n10
= 184 2796
imp 2797 89
all 2798
imp 2799 89
imp 2800 432
all 2801
all 2802
* 2137 5
s 2804
= 436 2805
imp 2806 89
all 2807
imp 2808 89
* 1 2805
+ 2810 127
= 17 2811
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
imp 2809 2816
imp 2817 89
imp 2818 89
imp 2803 2819
imp 2820 89
imp 2821 89
imp 407 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 2379
imp 2368 2831
all 2832
all 2833
imp 2834 89
imp 716 2835
imp 2836 89
= 2647 5
imp 2838 89
all 2839
imp 2840 89
imp 2411 2841
all 2842
imp 2843 89
imp 2837 2844
imp 2845 89
imp 2361 2846
imp 2847 89
imp 2795 2848
imp 2849 89
= 184 276
imp 2851 89
all 2852
imp 2853 89
imp 2854 1927
all 2855
all 2856
s 296
* 2858 5
s 2859
= 274 2860
imp 2861 89
all 2862
imp 2863 89
* 1 2860
+ 2865 142
= 17 2866
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
imp 2864 2871
imp 2872 89
imp 2873 89
imp 2857 2874
imp 2875 89
imp 2876 89
imp 407 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 497 1927
all 2886
all 2887
= 2008 520
imp 2889 89
all 2890
imp 2891 89
+ 525 275
= 17 2893
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
imp 2892 2898
imp 2899 89
imp 2900 89
imp 2888 2901
imp 2902 89
imp 2903 89
imp 407 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
= 2216 0
imp 2913 206
= 246 2115
imp 2915 89
all 2916
imp 2917 89
* 2083 498
= 59 2919
imp 2920 89
all 2921
imp 2922 89
imp 2923 1619
all 2924
* 2919 5
+ 17 2926
* 2919 1
+ 51 2928
= 2927 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2190 2936
imp 2925 2937
all 2938
all 2939
imp 2940 89
imp 250 2941
imp 2942 89
imp 2943 123
all 2944
imp 2945 89
imp 2411 2946
imp 2947 89
imp 2918 2948
imp 2949 89
imp 2914 2950
imp 2951 89
imp 2952 1131
imp 2912 2953
mp 2236 2666 2666
mp 2319 2955 2666
spec 2424 1 2956
spec 2423 5 2957
spec 2954 127 2958
= 2008 1971
imp 2960 89
all 2961
imp 2962 89
+ 1976 275
= 17 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 2963 2969
imp 2970 89
imp 2971 89
imp 1969 2972
imp 2973 89
imp 2974 89
imp 407 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
subst 2983 17 208 2666 2666
mp 2885 2959 2984
imp 206 1444
imp 830 1619
all 2987
v n11
= 184 2989
imp 2990 89
all 2991
imp 2992 89
imp 2993 432
all 2994
all 2995
s 978
* 2997 5
s 2998
= 436 2999
imp 3000 89
all 3001
imp 3002 89
* 1 2999
+ 3004 127
= 17 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3003 3010
imp 3011 89
imp 3012 89
imp 2996 3013
imp 3014 89
imp 3015 89
imp 407 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
+ 51 1234
= 1243 3025
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3024 3032
imp 2988 3033
all 3034
all 3035
imp 3036 89
imp 1450 3037
imp 3038 89
imp 724 1619
all 3040
+ 17 1318
+ 51 1321
= 3042 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 2190 3050
imp 3041 3051
all 3052
all 3053
imp 3054 89
imp 250 3055
imp 3056 89
imp 3057 2770
all 3058
imp 3059 89
imp 3039 3060
imp 3061 89
imp 250 3062
imp 3063 89
imp 2986 3064
imp 3065 89
subst 3066 142 2355 2666 2666
mp 2850 2985 3067
intro 3068
imp 2800 1927
all 3070
all 3071
* 2083 142
s 3073
+ 3074 1
= 3075 2805
imp 3076 89
all 3077
imp 3078 89
+ 2810 3073
= 17 3080
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
imp 3079 3085
imp 3086 89
imp 3087 89
imp 3072 3088
imp 3089 89
imp 3090 89
imp 407 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
+ 2020 1
= 3100 2805
imp 3101 89
all 3102
imp 3103 89
+ 2810 498
= 17 3105
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
imp 3104 3110
imp 3111 89
imp 3112 89
imp 3072 3113
imp 3114 89
imp 3115 89
imp 407 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 2993 1927
all 3125
all 3126
+ 2137 1
= 3128 2999
imp 3129 89
all 3130
imp 3131 89
+ 3004 550
= 17 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3132 3138
imp 3139 89
imp 3140 89
imp 3127 3141
imp 3142 89
imp 3143 89
imp 407 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3127 3013
imp 3153 89
imp 3154 89
imp 407 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 2690
imp 3152 3164
v n12
= 184 3166
imp 3167 89
all 3168
imp 3169 89
imp 3170 1927
all 3171
all 3172
s 2796
* 3174 5
s 3175
= 274 3176
imp 3177 89
all 3178
imp 3179 89
* 1 3176
+ 3181 142
= 17 3182
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
imp 3180 3187
imp 3188 89
imp 3189 89
imp 3173 3190
imp 3191 89
imp 3192 89
imp 407 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
= 436 3176
imp 3202 89
all 3203
imp 3204 89
+ 3181 127
= 17 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 3205 3211
imp 3212 89
imp 3213 89
imp 3173 3214
imp 3215 89
imp 3216 89
imp 407 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 119
imp 3201 3226
all 3227
imp 1955 585
imp 3229 89
imp 3230 89
imp 407 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 119
imp 1966 3240
all 3241
all 3242
spec 637 391 2666
spec 3243 275 3244
spec 3228 142 3245
spec 3165 2355 3246
mp 3124 3247 2666
s 2362
+ 3249 1
= 3250 1971
imp 3251 89
all 3252
imp 3253 89
+ 1976 2362
= 17 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3254 3260
imp 3261 89
imp 3262 89
imp 1969 3263
imp 3264 89
imp 3265 89
imp 407 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
= 2858 1
= 2729 275
imp 2734 3276
imp 2740 1078
imp 3278 89
imp 3277 3279
imp 3280 89
= 392 498
imp 3282 89
all 3283
imp 3284 89
imp 3285 2731
= 2752 391
imp 3287 89
all 3288
imp 3289 89
imp 3290 206
imp 3291 89
imp 3286 3292
imp 3293 89
imp 3294 3286
= 25 550
imp 3296 89
all 3297
imp 3298 89
= 8 498
imp 3299 3300
+ 550 1
= 3302 17
imp 3303 89
all 3304
imp 3305 89
imp 3306 206
imp 3307 89
imp 3301 3308
imp 3309 89
imp 3310 3301
all 3311
spec 264 275 2666
spec 3312 391 3313
spec 3295 17 3314
mp 3281 3315 2666
= 2736 51
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
= 2752 5
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
= 7 498
imp 3327 89
all 3328
imp 3329 89
imp 3326 3330
spec 271 275 2666
spec 3331 51 3332
mp 3321 3333 2666
mp 2734 3316 3334
+ 51 17
+ 51 3336
+ 391 127
= 1 3338
= 3338 1
+ 2697 17
+ 2697 1
+ 51 246
= 3342 3343
+ 51 5
+ 3345 1
+ 51 8
= 3346 3347
all 3348
spec 23 51 2666
spec 3349 51 3350
spec 3344 17 3351
+ 1 127
= 3338 3353
refl 2729
law 3355
subst 3354 391 2697 2714 3356
subst 3340 3341 3337 3352 3357
subst 3339 2729 3337 3358 3356
+ 3336 51
+ 51 127
+ 3361 51
= 3362 1
+ 17 51
+ 51 3364
+ 127 51
+ 51 3366
= 3367 246
= 128 3353
spec 15 17 2666
spec 3369 51 3370
refl 3365
law 3372
subst 3368 3364 3336 3371 3373
+ 3361 1
+ 51 128
= 3375 3376
spec 3349 17 3350
spec 3377 51 3378
subst 3363 3365 3337 3374 3379
s 3336
= 1 3362
+ 3336 0
s 3383
+ 3361 0
s 3385
= 3386 208
add0 3336
law 3388
refl 3384
law 3390
subst 3387 3383 3336 3389 3391
addS 3336 0
law 3393
subst 3363 3384 3381 3392 3394
refl 3360
law 3396
subst 3382 3360 3381 3395 3397
= 2858 208
= 296 1
= 1 3366
= 3366 1
+ 17 0
s 3403
+ 127 0
s 3405
= 3406 208
add0 17
law 3408
refl 3404
law 3410
subst 3407 3403 17 3409 3411
addS 17 0
law 3413
subst 3402 3404 183 3412 3414
refl 3364
law 3416
subst 3401 3364 183 3415 3417
subst 3400 3364 3336 3371 3418
refl 416
law 3420
subst 3399 183 3336 3419 3421
subst 3275 3381 3360 3398 3422
subst 3275 3360 3337 3380 3423
subst 3275 3337 2729 3359 3424
subst 3275 2729 275 3335 3425
s 2137
= 184 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 1927
all 3432
all 3433
s 2145
* 3435 5
s 3436
= 436 3437
imp 3438 89
all 3439
imp 3440 89
* 1 3437
+ 3442 127
= 17 3443
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
imp 3441 3448
imp 3449 89
imp 3450 89
imp 3434 3451
imp 3452 89
imp 3453 89
imp 407 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
* 1912 391
* 17 391
* 3464 391
= 3465 1
+ 5 5
+ 5 3467
+ 5 3468
= 1 2216
= 2216 1
+ 51 2697
+ 51 3472
* 3473 5
* 3473 17
= 3475 1
* 3472 5
+ 393 3477
* 51 17
* 3472 17
+ 3479 3480
= 3481 1
+ 5 3477
+ 17 3480
= 3484 25
= 3480 1
* 2697 5
+ 393 3487
* 2697 17
+ 3479 3489
= 3490 1
+ 5 3487
+ 17 3489
= 3493 25
= 3489 1
+ 393 393
+ 3479 3479
= 3497 1
+ 5 393
+ 17 3479
= 3500 25
spec 56 5 2666
refl 3499
law 3503
subst 3501 393 5 3502 3504
+ 1 3479
= 3497 3506
refl 3496
law 3508
subst 3507 393 5 3502 3509
subst 3498 3499 3467 3505 3510
* 2697 1
+ 55 55
= 3512 3513
* 3345 1
+ 55 59
= 3515 3516
all 3517
spec 80 51 2666
spec 3518 51 3519
spec 3514 5 3520
subst 3495 3496 3467 3511 3521
refl 3492
law 3523
subst 3494 3487 3467 3522 3524
+ 1 3489
= 3490 3526
refl 3488
law 3528
subst 3527 393 5 3502 3529
subst 3491 3492 3468 3525 3530
* 3472 1
+ 55 3512
= 3532 3533
spec 3518 2697 3519
spec 3534 5 3535
subst 3486 3488 3468 3531 3536
refl 3483
law 3538
subst 3485 3477 3468 3537 3539
+ 1 3480
= 3481 3541
refl 3478
law 3543
subst 3542 393 5 3502 3544
subst 3482 3483 3469 3540 3545
* 3473 1
+ 55 3532
= 3547 3548
spec 3518 3472 3519
spec 3549 5 3550
subst 3476 3478 3469 3546 3551
* 1 17
= 2216 3553
= 2083 1
+ 3472 51
= 3556 1
+ 2697 51
+ 51 3558
= 3559 246
spec 3344 51 3351
refl 3559
law 3562
subst 3560 3558 3472 3561 3563
+ 3472 1
+ 51 3342
= 3565 3566
spec 3349 2697 3350
spec 3567 51 3568
subst 3557 3559 3473 3564 3569
s 3472
= 1 3556
+ 3472 0
s 3573
= 3574 208
add0 3472
law 3576
refl 3574
law 3578
subst 3575 3573 3472 3577 3579
addS 3472 0
law 3581
subst 3557 3574 3571 3580 3582
refl 3556
law 3584
subst 3572 3556 3571 3583 3585
= 2083 208
= 2082 1
s 2697
= 1 3558
= 3558 1
s 2718
= 3592 208
refl 3592
law 3594
subst 3593 2718 2697 2720 3595
addS 2697 0
law 3597
subst 3591 3592 3589 3596 3598
refl 3558
law 3600
subst 3590 3558 3589 3599 3601
= 2082 208
refl 2082
law 3604
subst 3603 391 2697 2714 3605
subst 3588 3589 3558 3602 3606
subst 3588 3558 3472 3561 3607
refl 2083
law 3609
subst 3587 2082 3472 3608 3610
subst 3555 3571 3556 3586 3611
subst 3555 3556 3473 3570 3612
refl 2355
law 3614
subst 3554 2083 3473 3613 3615
subst 3471 3474 3469 3552 3616
subst 3470 2355 3469 3617 3615
* 3467 2697
+ 17 17
* 3620 2697
= 3621 1
+ 3467 3467
+ 3620 1
+ 17 25
= 3624 3625
+ 127 8
= 174 3627
all 3628
spec 23 5 2666
spec 3629 5 3630
spec 3626 3467 3631
* 5 2697
+ 3633 3633
* 17 2697
+ 3635 3635
= 3636 1
+ 3467 3633
+ 3620 3635
= 3639 3624
= 3635 1
* 5 51
+ 3642 3642
* 17 51
+ 3644 3644
= 3645 1
+ 5 3642
+ 17 3644
= 3648 25
spec 53 5 2666
refl 3647
law 3651
subst 3649 3642 5 3650 3652
+ 1 3644
= 3645 3654
refl 3643
law 3656
subst 3655 3642 5 3650 3657
subst 3646 3647 3467 3653 3658
* 17 246
+ 3644 70
= 3660 3661
* 127 8
+ 163 651
= 3663 3664
all 3665
spec 74 5 2666
spec 3666 51 3667
spec 3662 51 3668
subst 3641 3643 3467 3659 3669
refl 3638
law 3671
subst 3640 3633 3467 3670 3672
+ 1 3635
= 3636 3674
refl 3634
law 3676
subst 3675 3633 3467 3670 3677
subst 3637 3638 3623 3673 3678
* 3620 1
+ 70 70
= 3680 3681
* 150 1
+ 651 59
= 3683 3684
all 3685
spec 80 5 2666
spec 3686 5 3687
spec 3682 2697 3688
subst 3622 3634 3623 3679 3689
subst 3622 3623 3469 3632 3690
* 3467 391
* 3620 391
= 3693 3680
refl 3692
law 3695
subst 3694 391 2697 2714 3696
* 1 391
= 3465 3698
= 3464 1
= 3464 70
refl 1912
law 3702
subst 3701 391 2697 2714 3703
subst 3700 3633 3467 3670 3704
refl 3463
law 3706
subst 3699 1912 3467 3705 3707
subst 3466 3692 3619 3697 3708
subst 3466 3619 3469 3691 3709
subst 3466 3469 2355 3618 3710
* 142 391
s 3712
+ 3713 1
= 3714 2329
imp 3715 89
all 3716
imp 3717 89
+ 2334 3712
= 17 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3718 3724
imp 3725 89
imp 3726 89
imp 2326 3727
imp 3728 89
imp 3729 89
imp 407 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
= 436 2147
imp 3739 89
all 3740
imp 3741 89
+ 2152 127
= 17 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3742 3748
imp 3749 89
imp 3750 89
imp 2144 3751
imp 3752 89
imp 3753 89
imp 407 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
* 127 391
s 3763
+ 3764 1
= 3765 3437
imp 3766 89
all 3767
imp 3768 89
+ 3442 3763
= 17 3770
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 3769 3775
imp 3776 89
imp 3777 89
imp 3434 3778
imp 3779 89
imp 3780 89
imp 407 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
all 3787
imp 3788 89
imp 3762 3789
= 3765 520
imp 3791 89
all 3792
imp 3793 89
+ 525 3763
= 17 3795
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
imp 3794 3800
imp 3801 89
imp 3802 89
imp 2888 3803
imp 3804 89
imp 3805 89
imp 407 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 1941 3814
all 3815
spec 1057 391 2666
spec 3816 183 3817
spec 3790 1912 3818
imp 2054 2254
imp 3820 89
imp 3821 89
imp 407 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
= 3765 2147
imp 3831 89
all 3832
imp 3833 89
+ 2152 3763
= 17 3835
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
imp 3834 3840
imp 3841 89
imp 3842 89
imp 2144 3843
imp 3844 89
imp 3845 89
imp 407 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 3830 3854
spec 3816 17 3817
spec 3855 5 3856
mp 1966 3857 2666
mp 3738 3819 3858
subst 3462 3463 2355 3711 3859
subst 3274 416 275 3426 3860
mp 3099 3248 3861
mp 2794 3069 3862
mp 1275 2666 3863
intro 3864
gen 3865
mp 2674 2793 3866
intro 3867
dne 3868
mp 1276 2666 3869
intro 3870
imp 1444 89
= 142 51
= 127 391
= 127 1
imp 411 1927
all 3876
all 3877
imp 3878 449
imp 3879 89
imp 3880 89
imp 407 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 461
spec 463 391 2666
spec 3890 1 3891
imp 2744 2741
imp 2760 2757
all 3894
spec 2494 142 2666
spec 3895 391 3896
spec 3893 5 3897
mp 2655 3898 2666
imp 250 2770
imp 3320 3900
imp 123 3325
imp 2756 3902
all 3903
spec 140 142 2666
spec 3904 51 3905
spec 3901 391 3906
mp 2670 3907 2666
= 2697 391
spec 1154 51 2666
mp 3909 3910 2717
intro 3911
mp 1156 3908 3912
mp 2651 3899 3913
subst 1996 5 0 3914 2666
mp 3889 3892 3915
refl 1
law 3917
subst 1151 1 51 3916 3918
imp 1150 1078
imp 2599 2473
imp 2464 3921
all 3922
all 3923
imp 3924 89
imp 826 3925
imp 3926 89
imp 2480 892
all 3928
imp 3929 89
imp 3927 3930
imp 3931 89
imp 1156 3932
imp 3933 89
imp 3920 3934
imp 3935 89
spec 2490 17 2666
imp 206 1776
imp 2830 3032
imp 2988 3939
all 3940
all 3941
imp 3942 89
imp 716 3943
imp 3944 89
imp 3057 2841
all 3946
imp 3947 89
imp 3945 3948
imp 3949 89
imp 250 3950
imp 3951 89
imp 3938 3952
imp 3953 89
subst 3954 127 391 2666 2666
mp 3936 3937 3955
subst 3875 51 1 3919 3956
intro 3957
imp 2431 1927
all 3959
all 3960
+ 2082 1
= 3962 2435
imp 3963 89
all 3964
imp 3965 89
+ 2440 391
= 17 3967
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
imp 3966 3972
imp 3973 89
imp 3974 89
imp 3961 3975
imp 3976 89
imp 3977 89
imp 407 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
= 2547 2435
imp 3987 89
all 3988
imp 3989 89
+ 2440 412
= 17 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
imp 3990 3996
imp 3997 89
imp 3998 89
imp 3961 3999
imp 4000 89
imp 4001 89
imp 407 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
= 3100 2435
imp 4011 89
all 4012
imp 4013 89
+ 2440 498
= 17 4015
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
imp 4014 4020
imp 4021 89
imp 4022 89
imp 3961 4023
imp 4024 89
imp 4025 89
imp 407 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 3961 2449
imp 4035 89
imp 4036 89
imp 407 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
= 142 1
imp 4045 4046
imp 4034 4047
= 274 2435
imp 4049 89
all 4050
imp 4051 89
+ 2440 142
= 17 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
imp 4052 4058
imp 4059 89
imp 4060 89
imp 3961 4061
imp 4062 89
imp 4063 89
imp 407 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4045 119
imp 4072 4073
all 4074
spec 3243 51 3244
spec 4075 127 4076
spec 4048 391 4077
= 3100 1971
imp 4079 89
all 4080
imp 4081 89
+ 1976 498
= 17 4083
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
imp 4082 4088
imp 4089 89
imp 4090 89
imp 1969 4091
imp 4092 89
imp 4093 89
imp 407 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
all 4100
imp 4101 89
subst 4102 142 51 2666 2666
mp 4010 4078 4103
spec 2460 391 2666
mp 3986 4104 4105
mp 3874 3958 4106
intro 4107
imp 2750 89
all 4109
imp 4110 89
imp 4111 2690
imp 2770 4112
spec 229 142 2666
spec 4113 51 4114
mp 2670 4115 2666
= 0 142
imp 4117 89
= 2 275
imp 4119 89
all 4120
imp 4121 89
spec 2685 142 2686
spec 112 142 2666
mp 4122 4123 4124
subst 206 0 142 2666 2788
mp 1444 2666 4126
intro 4127
mp 4118 4125 4128
mp 1450 4116 4129
mp 3873 4108 4130
mp 1276 2666 4131
intro 4132
= 127 51
imp 2507 1078
imp 2599 2523
imp 2514 4136
all 4137
all 4138
imp 4139 89
imp 826 4140
imp 4141 89
imp 2530 892
all 4143
imp 4144 89
imp 4142 4145
imp 4146 89
imp 2512 4147
imp 4148 89
imp 4135 4149
imp 4150 89
spec 2540 17 2666
subst 3954 127 51 2666 2666
mp 4151 4152 4153
subst 3875 51 1 3919 4154
intro 4155
= 2547 394
imp 4157 89
all 4158
imp 4159 89
+ 399 412
= 17 4161
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
imp 4160 4166
imp 4167 89
imp 4168 89
imp 3878 4169
imp 4170 89
imp 4171 89
imp 407 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
spec 3890 127 3891
subst 4102 142 0 2666 2666
mp 4180 4181 4182
mp 4134 4156 4183
mp 1276 2666 4184
intro 4185
mp 3872 4133 4186
intro 4187
dne 4188
mp 1276 2666 4189
intro 4190
mp 2671 3871 4191
intro 4192
dne 4193
intro 4194
intro 4195
intro 4196
intro 4197
intro 4198
gen 4199
gen 4200
gen 4201
gen 4202
gen 4203
mp 2665 2666 4204
mp 2541 2666 2666
mp 2491 4206 2666
intro 4207
mp 2544 4205 4208
intro 4209
intro 4210
intro 4211
intro 4212
= 8 51
imp 4214 89
all 4215
imp 4216 89
spec 229 1 2666
spec 228 51 4218
imp 2431 432
all 4220
all 4221
imp 4222 2449
imp 4223 89
imp 4224 89
imp 407 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 2523
imp 2514 4234
all 4235
all 4236
imp 4237 89
imp 2512 4238
imp 4239 89
mp 2536 2666 2666
intro 4241
intro 4242
mp 2538 2666 4243
intro 4244
dne 4245
= 2701 51
spec 2510 0 2666
mp 4247 4248 2705
intro 4249
mp 2512 4246 4250
mp 2532 2666 2666
intro 4252
intro 4253
mp 2534 4251 4254
intro 4255
dne 4256
spec 2531 51 4257
mp 2512 2666 4250
spec 2505 1 2666
spec 2504 51 4260
intro 4261
intro 4262
gen 4263
gen 4264
mp 4237 4259 4265
intro 4266
mp 4240 4258 4267
mp 4217 4219 4268
mp 2530 2666 2666
intro 4270
intro 4271
mp 2534 4251 4272
intro 4273
dne 4274
mp 250 2666 2666
intro 4276
intro 4277
mp 2529 4275 4278
intro 4279
dne 4280
mp 250 4269 4281
intro 4282
gen 4283
mp 2541 4213 4284
intro 4285
+ 5 55
= 2515 4287
imp 4288 89
all 4289
imp 4290 89
spec 2502 1 2666
+ 1 393
= 4287 4293
spec 4289 5 2666
= 2515 1
+ 5 3479
= 1 4297
= 4297 8
refl 4293
law 4300
subst 4299 393 5 3502 4301
subst 4298 4293 13 4302 4301
= 25 42
spec 15 5 2666
spec 4304 1 4305
= 2515 25
spec 56 1 2666
refl 4287
law 4309
subst 4307 55 1 4308 4310
subst 4296 8 13 4306 4311
subst 4296 13 4293 4303 4312
mp 4294 4295 4313
intro 4314
mp 4291 4292 4315
intro 4316
gen 4317
gen 4318
mp 2506 4286 4319
intro 4320
mp 258 2666 2666
intro 4322
intro 4323
mp 260 2666 4324
intro 4325
dne 4326
mp 132 4327 2666
intro 4328
intro 4329
gen 4330
gen 4331
gen 4332
mp 2495 4321 4333
intro 4334
imp 4233 2473
imp 2464 4336
all 4337
all 4338
imp 4339 89
imp 2512 4340
imp 4341 89
mp 2486 2666 2666
intro 4343
intro 4344
mp 2488 2666 4345
intro 4346
dne 4347
mp 1156 4348 3912
mp 2482 2666 2666
intro 4350
intro 4351
mp 2484 4349 4352
intro 4353
dne 4354
spec 2481 51 4355
imp 2464 2176
imp 2176 2464
imp 4358 89
imp 4357 4359
spec 1660 5 2666
mp 4357 2666 2666
intro 4362
intro 4363
mp 4360 4361 4364
intro 4365
dne 4366
mp 2464 4367 2666
+ 127 1590
= 4369 2466
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
* 391 0
+ 17 4377
= 4378 2466
imp 4379 89
all 4380
imp 4381 89
spec 4374 0 2666
+ 5 4377
= 4384 2466
spec 4380 1 2666
= 4378 1
= 1591 1
+ 51 1178
+ 51 1590
= 1 4390
= 4390 246
= 1590 1
= 3487 1
= 3496 1
+ 1 55
= 3499 8
refl 4396
law 4398
subst 4397 55 1 4308 4399
= 3496 4293
refl 3513
law 4402
subst 4401 55 1 4308 4403
subst 4395 4396 1178 4400 4404
spec 3514 1 3520
subst 4394 3513 1178 4405 4406
= 1590 64
refl 1161
law 4409
subst 4408 391 2697 2714 4410
subst 4393 3512 1178 4407 4411
refl 2466
law 4413
subst 4392 1161 1178 4412 4414
subst 4391 2466 4389 4415 4414
+ 1178 51
+ 3467 51
= 4418 1
+ 1 246
+ 5 246
= 4421 3347
spec 34 1 2666
spec 33 51 4423
spec 4422 1 4424
+ 1 51
+ 1 4426
+ 5 51
+ 5 4428
= 4429 8
spec 15 1 2666
spec 14 51 4431
refl 4427
law 4433
subst 4430 4426 246 4432 4434
+ 3467 1
+ 5 8
= 4436 4437
spec 23 1 2666
spec 22 1 4439
spec 4438 51 4440
subst 4419 4427 4420 4435 4441
subst 4419 4420 4389 4425 4442
= 1591 4426
refl 1605
law 4445
subst 4444 1161 1178 4412 4446
subst 4388 4417 4389 4443 4447
subst 4388 4389 2466 4416 4448
subst 3875 1605 2466 4449 2666
subst 1276 17 2466 4450 2666
+ 5 0
add0 5
law 4453
= 4378 25
= 4377 1
* 2697 0
mul0 2697
law 4458
* 1 0
= 4377 4460
refl 4377
law 4462
subst 4461 391 2697 2714 4463
subst 4456 4457 0 4459 4464
refl 4384
law 4466
subst 4455 4377 0 4465 4467
subst 4387 4452 5 4454 4468
subst 4387 5 2466 4451 4469
mp 4385 4386 4470
intro 4471
mp 4382 4383 4472
intro 4473
mp 4376 2666 4474
intro 4475
gen 4476
mp 2175 4368 4477
intro 4478
dne 4479
intro 4480
imp 4222 4061
imp 4482 89
imp 4483 89
imp 407 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 2431 514
all 4493
all 4494
imp 4495 4061
imp 4496 89
imp 4497 89
imp 407 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4495 2449
imp 4507 89
imp 4508 89
imp 407 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 119
imp 4506 4518
imp 2431 566
all 4520
all 4521
imp 4522 4061
imp 4523 89
imp 4524 89
imp 407 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4522 2449
imp 4534 89
imp 4535 89
imp 407 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4544 119
imp 4533 4545
all 4546
* 5 978
s 4548
+ 4549 1
= 4550 418
imp 4551 89
all 4552
imp 4553 89
+ 423 4548
= 142 4555
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
imp 4554 4560
imp 4561 89
imp 342 4562
imp 549 4563
all 4564
all 4565
imp 4566 621
imp 4567 89
imp 4568 89
imp 407 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4566 585
imp 4578 89
imp 4579 89
imp 407 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4588 119
imp 4577 4589
all 4590
all 4591
spec 637 5 2666
spec 4592 51 4593
spec 4547 1 4594
spec 4519 5 4595
mp 4233 4596 2666
spec 2460 5 2666
mp 4492 4597 4598
mp 1151 4481 4599
intro 4600
intro 4601
gen 4602
gen 4603
mp 4339 4259 4604
intro 4605
mp 4342 4356 4606
mp 4217 4219 4607
mp 2480 2666 2666
intro 4609
intro 4610
mp 2484 4349 4611
intro 4612
dne 4613
mp 2479 4614 4278
intro 4615
dne 4616
mp 250 4608 4617
intro 4618
gen 4619
mp 2491 4335 4620
intro 4621
* 127 142
s 4623
+ 4624 1
= 4625 2435
imp 4626 89
all 4627
imp 4628 89
+ 2440 4623
= 17 4630
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
imp 4629 4635
imp 4636 89
imp 4637 89
imp 4222 4638
imp 4639 89
imp 4640 89
imp 407 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 460 4649
spec 1057 1 2666
spec 1056 0 4651
spec 4650 51 4652
spec 1704 1 2666
mp 1704 4653 4654
subst 4233 55 1 4308 4655
gen 4656
mp 2461 4622 4657
intro 4658
= 8 273
imp 4660 89
all 4661
imp 4662 89
imp 4663 1997
imp 4664 89
imp 4665 89
all 4666
= 8 276
imp 4668 89
all 4669
imp 4670 89
imp 4671 1997
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 764 4676
imp 2172 4677
= 184 2997
imp 4679 89
all 4680
imp 4681 89
imp 4682 1927
all 4683
all 4684
s 2020
* 4686 5
s 4687
= 274 4688
imp 4689 89
all 4690
imp 4691 89
* 1 4688
+ 4693 142
= 17 4694
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
imp 4692 4699
imp 4700 89
imp 4701 89
imp 4685 4702
imp 4703 89
imp 4704 89
imp 407 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
= 8 493
imp 4714 89
all 4715
imp 4716 89
imp 4717 1997
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 681 4722
imp 4713 4723
all 4724
mp 2007 2666 2666
intro 4726
intro 4727
mp 2235 2666 4728
intro 4729
dne 4730
spec 2006 183 4731
spec 4725 5 4732
spec 4678 1 4733
mp 2354 4734 2666
imp 2265 2379
imp 2368 4736
all 4737
all 4738
imp 2265 2404
imp 2393 4740
all 4741
all 4742
imp 4743 89
imp 642 4744
imp 4745 89
imp 2943 136
all 4747
imp 4748 89
imp 4746 4749
imp 4750 89
imp 2408 1228
imp 4751 4752
imp 2265 2936
imp 2925 4754
all 4755
all 4756
imp 4757 89
imp 642 4758
imp 4759 89
* 2083 550
= 59 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 1619
all 4766
* 4761 5
+ 17 4768
* 4761 1
+ 51 4770
= 4769 4771
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 2190 4778
imp 4767 4779
all 4780
all 4781
imp 4782 89
imp 250 4783
imp 4784 89
imp 4785 136
all 4786
imp 4787 89
imp 4760 4788
imp 4789 89
imp 2940 1228
imp 4790 4791
all 4792
spec 2318 2355 2666
spec 4793 1 4794
spec 4753 5 4795
mp 2417 2666 2666
intro 4797
intro 4798
mp 2419 2666 4799
intro 4800
dne 4801
= 246 2083
imp 4803 89
all 4804
imp 4805 89
= 246 2355
imp 4807 89
all 4808
imp 4809 89
imp 250 4810
imp 4806 4811
spec 649 2083 2666
spec 4812 5 4813
imp 250 250
imp 2512 4815
imp 123 250
imp 642 4817
all 4818
spec 140 51 2666
spec 4819 51 4820
spec 4816 2083 4821
spec 468 0 2666
mp 2512 4822 4823
+ 51 2082
= 4825 2083
spec 4804 2082 2666
= 4825 1
= 1 2083
subst 4829 2083 3473 3613 3610
= 4825 246
refl 4825
law 4832
subst 4831 2082 3472 3608 4833
subst 4828 3473 2083 4830 4834
mp 4826 4827 4835
intro 4836
mp 4806 4824 4837
mp 4806 4814 4838
imp 3762 250
imp 1941 250
all 4841
spec 1062 391 2666
spec 468 51 2666
mp 1156 4843 4844
spec 4842 183 4845
spec 4840 5 4846
mp 2354 4847 2666
mp 642 4839 4848
mp 2361 4802 4849
mp 2416 4796 4850
* 3073 1
+ 51 4852
= 5 4853
imp 4854 89
all 4855
= 2547 4688
imp 4857 89
all 4858
imp 4859 89
+ 4693 412
= 17 4861
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 4860 4866
imp 4867 89
imp 4868 89
imp 4685 4869
imp 4870 89
imp 4871 89
imp 407 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
= 184 3174
imp 4881 89
all 4882
imp 4883 89
imp 4884 1927
all 4885
all 4886
* 3427 5
s 4888
= 3100 4889
imp 4890 89
all 4891
imp 4892 89
* 1 4889
+ 4894 498
= 17 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 4893 4900
imp 4901 89
imp 4902 89
imp 4887 4903
imp 4904 89
imp 4905 89
imp 407 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
= 127 1605
imp 4915 89
all 4916
imp 4917 89
imp 2016 514
all 4919
all 4920
imp 4921 2588
imp 4922 89
imp 4923 89
imp 407 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
= 5 2372
imp 4933 89
all 4934
imp 4935 89
imp 4932 4936
imp 4918 4937
imp 4914 4938
s 2989
= 184 4940
imp 4941 89
all 4942
imp 4943 89
imp 4944 1927
all 4945
all 4946
s 2997
* 4948 5
s 4949
= 3128 4950
imp 4951 89
all 4952
imp 4953 89
* 1 4950
+ 4955 550
= 17 4956
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
imp 4954 4961
imp 4962 89
imp 4963 89
imp 4947 4964
imp 4965 89
imp 4966 89
imp 407 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
= 5 2397
imp 4976 89
all 4977
imp 4978 89
imp 2830 4979
imp 2176 4980
imp 4975 4981
all 4982
s 3166
= 184 4984
imp 4985 89
all 4986
imp 4987 89
imp 4988 1927
all 4989
all 4990
s 3174
* 4992 5
s 4993
= 2008 4994
imp 4995 89
all 4996
imp 4997 89
* 1 4994
+ 4999 275
= 17 5000
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
imp 4998 5005
imp 5006 89
imp 5007 89
imp 4991 5008
imp 5009 89
imp 5010 89
imp 407 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
imp 5019 2196
all 5020
all 5021
mp 2233 2666 2666
intro 5023
intro 5024
mp 2235 2666 5025
intro 5026
dne 5027
mp 2230 2666 2666
intro 5029
intro 5030
mp 2232 5028 5031
intro 5032
dne 5033
mp 2201 2666 2666
intro 5035
intro 5036
mp 2229 5034 5037
intro 5038
dne 5039
spec 2200 142 5040
spec 5022 127 5041
spec 4983 5 5042
spec 4939 1 5043
mp 4880 5044 2666
= 1161 3073
imp 5046 89
all 5047
imp 5048 89
= 1161 2362
imp 5050 89
all 5051
imp 5052 89
imp 2391 1616
all 5054
imp 5055 1655
imp 5053 5056
= 1161 17
imp 5058 89
all 5059
imp 5060 89
imp 1618 1655
imp 5061 5062
all 5063
spec 1672 391 2666
spec 5064 2115 5065
spec 5057 5 5066
* 391 127
* 391 5068
= 5069 2115
spec 5047 5068 2666
* 391 142
* 391 5072
= 5073 1
+ 127 127
+ 127 5075
+ 127 5076
= 1 3073
= 3073 1
* 3473 127
* 3473 142
= 5081 1
* 51 127
* 3472 127
+ 5083 5084
* 51 142
* 3472 142
+ 5086 5087
= 5088 1
+ 127 5084
+ 142 5087
= 5091 143
= 5087 1
* 2697 127
+ 5083 5094
* 2697 142
+ 5086 5096
= 5097 1
+ 127 5094
+ 142 5096
= 5100 143
= 5096 1
+ 5083 5083
+ 5086 5086
= 5104 1
+ 127 5083
+ 142 5086
= 5107 143
spec 56 127 2666
refl 5106
law 5110
subst 5108 5083 127 5109 5111
+ 1 5086
= 5104 5113
refl 5103
law 5115
subst 5114 5083 127 5109 5116
subst 5105 5106 5075 5112 5117
spec 3514 127 3520
subst 5102 5103 5075 5118 5119
refl 5099
law 5121
subst 5101 5094 5075 5120 5122
+ 1 5096
= 5097 5124
refl 5095
law 5126
subst 5125 5083 127 5109 5127
subst 5098 5099 5076 5123 5128
spec 3534 127 3535
subst 5093 5095 5076 5129 5130
refl 5090
law 5132
subst 5092 5084 5076 5131 5133
+ 1 5087
= 5088 5135
refl 5085
law 5137
subst 5136 5083 127 5109 5138
subst 5089 5090 5077 5134 5139
spec 3549 127 3550
subst 5082 5085 5077 5140 5141
* 1 142
= 3073 5143
refl 2115
law 5145
subst 5144 2083 3473 3613 5146
subst 5079 5080 5077 5142 5147
subst 5078 2115 5077 5148 5146
* 2697 5075
+ 142 142
* 2697 5151
= 5152 1
+ 5075 5075
+ 5151 1
+ 142 143
= 5155 5156
+ 808 1
+ 275 8
= 5158 5159
all 5160
spec 23 127 2666
spec 5161 127 5162
spec 5157 5075 5163
* 51 5075
+ 5165 5165
* 51 5151
+ 5167 5167
= 5168 1
+ 5075 5165
+ 5151 5167
= 5171 5155
= 5167 1
* 51 143
+ 5086 55
= 5174 5175
* 51 8
+ 393 55
= 5177 5178
all 5179
spec 74 51 2666
spec 5180 127 5181
spec 5176 127 5182
subst 5173 5103 5075 5118 5183
refl 5170
law 5185
subst 5172 5165 5075 5184 5186
+ 1 5167
= 5168 5188
refl 5166
law 5190
subst 5189 5165 5075 5184 5191
subst 5169 5170 5154 5187 5192
spec 3514 5075 3520
subst 5153 5166 5154 5193 5194
subst 5153 5154 5077 5164 5195
* 2697 5068
* 2697 5072
= 5198 3512
= 5072 1
= 5072 5143
refl 5068
law 5202
subst 5201 391 2697 2714 5203
subst 5200 5094 5075 5120 5204
refl 5197
law 5206
subst 5199 5068 5075 5205 5207
* 1 5072
= 5073 5209
refl 5069
law 5211
subst 5210 391 2697 2714 5212
subst 5074 5197 5150 5208 5213
subst 5074 5150 5077 5196 5214
subst 5074 5077 2115 5149 5215
mp 5070 5071 5216
intro 5217
mp 5049 5067 5218
mp 2368 5219 2666
mp 2464 4367 5220
mp 2176 5045 5221
mp 2265 5222 2666
+ 127 2394
= 5224 2397
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
* 2362 0
+ 17 5232
= 5233 2372
imp 5234 89
all 5235
imp 5236 89
spec 5229 0 2666
* 3073 0
+ 5 5239
= 5240 4853
spec 5235 1 2666
= 5233 1
refl 4853
law 5244
subst 1276 4853 4853 5245 2666
= 5233 25
= 5232 1
+ 142 5151
+ 142 5249
* 5250 0
mul0 5250
law 5252
= 5232 4460
= 2362 1
* 3473 275
= 5256 1
* 51 275
* 3472 275
+ 5258 5259
= 5260 1
+ 275 5259
= 5262 2647
= 5259 1
* 2697 275
+ 5258 5265
= 5266 1
+ 275 5265
= 5268 2647
= 5265 1
+ 5258 5258
= 5271 1
+ 275 5258
= 5273 2647
spec 56 142 2666
refl 5107
law 5276
subst 5274 5086 142 5275 5277
+ 1 5258
= 5271 5279
refl 5104
law 5281
subst 5280 5086 142 5275 5282
subst 5272 5107 5151 5278 5283
spec 3514 142 3520
subst 5270 5104 5151 5284 5285
refl 5100
law 5287
subst 5269 5096 5151 5286 5288
+ 1 5265
= 5266 5290
refl 5097
law 5292
subst 5291 5086 142 5275 5293
subst 5267 5100 5249 5289 5294
spec 3534 142 3535
subst 5264 5097 5249 5295 5296
refl 5091
law 5298
subst 5263 5087 5249 5297 5299
+ 1 5259
= 5260 5301
refl 5088
law 5303
subst 5302 5086 142 5275 5304
subst 5261 5091 5250 5300 5305
spec 3549 142 3550
subst 5257 5088 5250 5306 5307
* 1 275
= 2362 5309
refl 3073
law 5311
subst 5310 2083 3473 3613 5312
subst 5255 5081 5250 5308 5313
refl 5239
law 5315
subst 5254 3073 5250 5314 5316
subst 5248 5251 0 5253 5317
refl 5240
law 5319
subst 5247 5239 0 5318 5320
subst 5243 4452 5 4454 5321
subst 5243 5 4853 5246 5322
mp 5241 5242 5323
intro 5324
mp 5237 5238 5325
intro 5326
mp 5231 2666 5327
intro 5328
gen 5329
mp 4856 5223 5330
intro 5331
dne 5332
intro 5333
intro 5334
gen 5335
gen 5336
mp 4739 4851 5337
mp 681 4735 5338
= 1 296
imp 5340 89
= 7 273
imp 5342 89
all 5343
imp 5344 89
imp 2114 89
all 5346
imp 2215 89
all 5348
imp 5349 89
spec 1709 2084 2666
spec 5350 5 5351
= 2008 922
imp 5353 89
all 5354
imp 5355 89
+ 927 275
= 17 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
imp 5356 5362
imp 5363 89
imp 5364 89
imp 1930 5365
imp 5366 89
imp 5367 89
imp 407 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
= 436 493
imp 5377 89
all 5378
imp 5379 89
= 2547 571
imp 5381 89
all 5382
imp 5383 89
+ 576 412
= 17 5385
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
imp 5384 5390
imp 5391 89
imp 5392 89
imp 1955 5393
imp 5394 89
imp 5395 89
imp 407 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 2051 2100
all 5405
all 5406
imp 5407 2254
imp 5408 89
imp 5409 89
imp 407 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 2404 89
imp 5418 5419
imp 4914 5420
imp 5404 5421
imp 5380 5422
= 274 2020
imp 5424 89
all 5425
imp 5426 89
= 3100 2056
imp 5428 89
all 5429
imp 5430 89
+ 2061 498
= 17 5432
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
imp 5431 5437
imp 5438 89
imp 5439 89
imp 2054 5440
imp 5441 89
imp 5442 89
imp 407 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
= 274 4950
imp 5452 89
all 5453
imp 5454 89
+ 4955 142
= 17 5456
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 5455 5461
imp 5462 89
imp 5463 89
imp 4947 5464
imp 5465 89
imp 5466 89
imp 407 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 2016 2100
all 5476
all 5477
imp 5478 2588
imp 5479 89
imp 5480 89
imp 407 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5489 2127
imp 5475 5490
imp 5451 5491
imp 5427 5492
all 5493
= 2008 2137
imp 5495 89
all 5496
imp 5497 89
= 274 4994
imp 5499 89
all 5500
imp 5501 89
+ 4999 142
= 17 5503
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
imp 5502 5508
imp 5509 89
imp 5510 89
imp 4991 5511
imp 5512 89
imp 5513 89
imp 407 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5522 2128
imp 2047 5523
imp 5498 5524
all 5525
all 5526
= 2547 142
imp 5528 89
all 5529
imp 5530 89
= 2008 2805
imp 5532 89
all 5533
imp 5534 89
+ 2810 275
= 17 5536
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
imp 5535 5541
imp 5542 89
imp 5543 89
imp 3072 5544
imp 5545 89
imp 5546 89
imp 407 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
all 5553
imp 5554 89
imp 5555 2129
imp 5531 5556
all 5557
all 5558
all 5559
mp 2136 2666 2666
intro 5561
intro 5562
mp 2232 5028 5563
intro 5564
dne 5565
spec 2135 5 5566
spec 5560 273 5567
spec 5527 17 5568
spec 5494 127 5569
spec 5423 1 5570
mp 2854 5571 2666
mp 5376 5572 2666
mp 4880 5573 2666
mp 2114 5574 2666
= 59 2084
imp 5576 89
all 5577
imp 5578 89
imp 5579 461
imp 2366 5580
all 5581
imp 2391 5580
all 5583
imp 5418 2404
imp 5584 5585
imp 2599 2936
imp 2925 5587
all 5588
all 5589
imp 5590 89
imp 826 5591
imp 5592 89
imp 4785 892
all 5594
imp 5595 89
imp 5593 5596
= 246 3073
imp 5598 89
all 5599
imp 5600 89
= 2115 0
imp 5602 1078
imp 5597 89
imp 5601 5604
imp 5605 89
imp 5603 5606
mp 5605 2666 2666
intro 5608
intro 5609
mp 5607 2666 5610
intro 5611
dne 5612
spec 4812 127 4813
mp 4806 5614 4838
= 436 4889
imp 5616 89
all 5617
imp 5618 89
+ 4894 127
= 17 5620
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 5619 5625
imp 5626 89
imp 5627 89
imp 4887 5628
imp 5629 89
imp 5630 89
imp 407 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 5639 250
spec 4842 273 4845
spec 5640 127 5641
mp 4880 5642 2666
mp 716 5615 5643
mp 5601 5613 5644
mp 5593 2666 2666
intro 5646
intro 5647
mp 5597 5645 5648
intro 5649
dne 5650
mp 5590 2666 2666
intro 5652
intro 5653
mp 5592 5651 5654
intro 5655
dne 5656
spec 5589 2084 5657
spec 5586 1 5658
imp 2366 461
imp 5579 5660
all 5661
imp 5579 1616
all 5663
imp 681 5580
all 5665
imp 5664 5666
spec 1623 2084 2666
spec 5667 2115 5668
s 4948
= 184 5670
imp 5671 89
all 5672
imp 5673 89
imp 5674 1927
all 5675
all 5676
s 2387
+ 5678 1
s 4686
s 5680
* 5681 5
s 5682
= 5679 5683
imp 5684 89
all 5685
imp 5686 89
* 1 5683
+ 5688 2387
= 17 5689
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
imp 5687 5694
imp 5695 89
imp 5696 89
imp 5677 5697
imp 5698 89
imp 5699 89
imp 407 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
s 4992
= 184 5709
imp 5710 89
all 5711
imp 5712 89
imp 5713 1927
all 5714
all 5715
s 3427
s 5717
* 5718 5
s 5719
= 436 5720
imp 5721 89
all 5722
imp 5723 89
* 1 5720
+ 5725 127
= 17 5726
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 5724 5731
imp 5732 89
imp 5733 89
imp 5716 5734
imp 5735 89
imp 5736 89
imp 407 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5745 5664
imp 1941 5664
all 5747
s 518
imp 5579 1909
all 5750
spec 1945 2084 2666
= 2084 1605
imp 5753 89
all 5754
imp 5755 89
imp 5751 5756
imp 5756 5751
imp 5758 89
imp 5757 5759
spec 1951 2084 2666
mp 5758 2666 2666
intro 5762
intro 5763
mp 5760 5761 5764
intro 5765
dne 5766
* 391 391
+ 5768 51
= 2084 5769
spec 5754 391 2666
= 2084 1
+ 51 3473
= 1 5769
= 5769 1
+ 3473 51
= 5776 1
+ 51 3556
= 5778 246
refl 5778
law 5780
subst 5779 3556 3473 3570 5781
+ 3473 1
+ 51 3565
= 5783 5784
spec 3349 3472 3350
spec 5785 51 5786
subst 5777 5778 5773 5782 5787
= 5769 4426
= 5768 1
* 2697 2697
= 5791 1
+ 2697 2697
spec 3344 2697 3351
* 51 2697
+ 5795 5795
= 5796 1
+ 2697 5795
= 5798 3342
= 5795 1
* 51 51
+ 5801 5801
= 5802 1
+ 51 5801
= 5804 246
spec 56 51 2666
refl 5804
law 5807
subst 5805 5801 51 5806 5808
+ 1 5801
= 5802 5810
refl 5802
law 5812
subst 5811 5801 51 5806 5813
subst 5803 5804 2697 5809 5814
* 51 246
+ 5801 55
= 5816 5817
spec 5180 51 5181
spec 5818 51 5819
subst 5800 5802 2697 5815 5820
refl 5798
law 5822
subst 5799 5795 2697 5821 5823
+ 1 5795
= 5796 5825
refl 5796
law 5827
subst 5826 5795 2697 5821 5828
subst 5797 5798 5793 5824 5829
spec 3514 2697 3520
subst 5792 5796 5793 5830 5831
subst 5792 5793 3473 5794 5832
* 2697 391
= 5834 3512
refl 5834
law 5836
subst 5835 391 2697 2714 5837
= 5768 3698
refl 5768
law 5840
subst 5839 391 2697 2714 5841
subst 5790 5834 5791 5838 5842
subst 5790 5791 3473 5833 5843
refl 5769
law 5845
subst 5789 5768 3473 5844 5846
subst 5775 5776 5773 5788 5847
subst 5774 5769 5773 5848 5846
s 3473
= 1 5776
+ 3473 0
s 5852
= 5853 208
add0 3473
law 5855
refl 5853
law 5857
subst 5854 5852 3473 5856 5858
addS 3473 0
law 5860
subst 5777 5853 5850 5859 5861
refl 5776
law 5863
subst 5851 5776 5850 5862 5864
= 2084 208
refl 2084
law 5867
subst 5866 2083 3473 3613 5868
subst 5772 5850 5776 5865 5869
subst 5772 5776 5773 5788 5870
subst 5772 5773 5769 5849 5871
mp 5770 5771 5872
intro 5873
mp 5756 5767 5874
mp 5751 5752 5875
spec 5748 5749 5876
spec 5746 2115 5877
* 3763 391
* 3712 391
= 5880 1
* 5075 2697
* 5151 2697
= 5883 1
* 127 2697
+ 5885 5885
* 142 2697
+ 5887 5887
= 5888 1
+ 5075 5885
+ 5151 5887
= 5891 5155
= 5887 1
* 127 51
+ 5894 5894
* 142 51
+ 5896 5896
= 5897 1
+ 127 5894
+ 142 5896
= 5900 143
spec 53 127 2666
refl 5899
law 5903
subst 5901 5894 127 5902 5904
+ 1 5896
= 5897 5906
refl 5895
law 5908
subst 5907 5894 127 5902 5909
subst 5898 5899 5075 5905 5910
* 142 246
+ 5896 1234
= 5912 5913
* 275 8
+ 1318 1321
= 5915 5916
all 5917
spec 74 127 2666
spec 5918 51 5919
spec 5914 51 5920
subst 5893 5895 5075 5911 5921
refl 5890
law 5923
subst 5892 5885 5075 5922 5924
+ 1 5887
= 5888 5926
refl 5886
law 5928
subst 5927 5885 5075 5922 5929
subst 5889 5890 5154 5925 5930
* 5151 1
+ 1234 1234
= 5932 5933
* 808 1
+ 1321 59
= 5935 5936
all 5937
spec 80 127 2666
spec 5938 127 5939
spec 5934 2697 5940
subst 5884 5886 5154 5931 5941
subst 5884 5154 5077 5164 5942
* 5075 391
* 5151 391
= 5945 5932
refl 5944
law 5947
subst 5946 391 2697 2714 5948
= 5880 3698
= 3712 1
= 3712 1234
refl 3763
law 5953
subst 5952 391 2697 2714 5954
subst 5951 5885 5075 5922 5955
refl 5879
law 5957
subst 5950 3763 5075 5956 5958
subst 5881 5944 5882 5949 5959
subst 5881 5882 5077 5943 5960
subst 5881 5077 2115 5149 5961
= 184 4948
imp 5963 89
all 5964
imp 5965 89
imp 5966 1927
all 5967
all 5968
* 412 391
s 5970
+ 5971 1
* 5680 5
s 5973
= 5972 5974
imp 5975 89
all 5976
imp 5977 89
* 1 5974
+ 5979 5970
= 17 5980
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
imp 5978 5985
imp 5986 89
imp 5987 89
imp 5969 5988
imp 5989 89
imp 5990 89
imp 407 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
all 5997
imp 5998 89
= 184 4992
imp 6000 89
all 6001
imp 6002 89
imp 6003 1927
all 6004
all 6005
* 5717 5
s 6007
= 436 6008
imp 6009 89
all 6010
imp 6011 89
* 1 6008
+ 6013 127
= 17 6014
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 6012 6019
imp 6020 89
imp 6021 89
imp 6006 6022
imp 6023 89
imp 6024 89
imp 407 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
= 3765 5720
imp 6034 89
all 6035
imp 6036 89
+ 5725 3763
= 17 6038
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
imp 6037 6043
imp 6044 89
imp 6045 89
imp 5716 6046
imp 6047 89
imp 6048 89
imp 407 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6033 6057
spec 3816 518 3817
spec 6058 3763 6059
= 3765 6008
imp 6061 89
all 6062
imp 6063 89
+ 6013 3763
= 17 6065
imp 6066 89
all 6067
imp 6068 89
imp 6069 89
imp 6064 6070
imp 6071 89
imp 6072 89
imp 6006 6073
imp 6074 89
imp 6075 89
imp 407 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
imp 5639 6084
spec 3816 273 3817
spec 6085 127 6086
mp 4880 6087 2666
mp 5999 6060 6088
subst 5745 5879 2115 5962 6089
mp 5708 5878 6090
mp 5662 5669 6091
mp 5582 5659 6092
mp 2114 6093 2666
mp 2379 5575 6094
mp 89 2666 6095
intro 6096
gen 6097
mp 5347 5352 6098
intro 6099
dne 6100
intro 6101
spec 225 1 2666
spec 224 296 6103
mp 4663 6104 2666
mp 5341 6105 2666
mp 5345 6102 6106
intro 6107
dne 6108
mp 1777 2666 6109
intro 6110
= 274 2147
imp 6112 89
all 6113
imp 6114 89
+ 2152 142
= 17 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6115 6121
imp 6122 89
imp 6123 89
imp 2144 6124
imp 6125 89
imp 6126 89
imp 407 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
= 2008 4688
imp 6136 89
all 6137
imp 6138 89
+ 4693 275
= 17 6140
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
imp 6139 6145
imp 6146 89
imp 6147 89
imp 4685 6148
imp 6149 89
imp 6150 89
imp 407 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
= 436 4688
imp 6160 89
all 6161
imp 6162 89
+ 4693 127
= 17 6164
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
imp 6163 6169
imp 6170 89
imp 6171 89
imp 4685 6172
imp 6173 89
imp 6174 89
imp 407 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6183 1276
imp 6159 6184
= 274 4889
imp 6186 89
all 6187
imp 6188 89
+ 4894 142
= 17 6190
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
imp 6189 6195
imp 6196 89
imp 6197 89
imp 4887 6198
imp 6199 89
imp 6200 89
imp 407 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
imp 5639 119
imp 6209 6210
all 6211
spec 3243 296 3244
spec 6212 5 6213
spec 6185 17 6214
subst 2983 1 296 2666 2666
mp 6135 6215 6216
mp 2172 6217 2666
mp 1777 2666 6218
intro 6219
mp 5341 6111 6220
intro 6221
dne 6222
intro 6223
mp 1996 2666 2666
intro 6225
intro 6226
mp 4664 2666 6227
intro 6228
dne 6229
mp 1996 6224 6230
intro 6231
mp 4663 2666 2666
intro 6233
intro 6234
mp 4664 2666 6235
intro 6236
dne 6237
mp 4663 6232 6238
intro 6239
mp 4665 6240 2666
mp 1777 2666 6241
intro 6242
gen 6243
mp 4667 5339 6244
intro 6245
dne 6246
intro 6247
intro 6248
gen 6249
gen 6250
gen 6251
intro 6252
intro 6253
mp 2427 4659 6254
intro 6255
spec 1660 1 2666
mp 1656 2666 2666
intro 6258
intro 6259
mp 1659 6257 6260
intro 6261
dne 6262
spec 1623 1 2666
spec 1622 391 6264
mp 1911 6265 2666
mp 1655 6263 6266
intro 6267
mp 1947 2666 6268
imp 1655 1911
spec 1623 391 2666
spec 6270 1 6271
mp 1657 2666 2666
intro 6273
intro 6274
mp 1659 6257 6275
intro 6276
dne 6277
mp 1609 6278 2666
mp 1655 6272 6279
intro 6280
mp 1948 6269 6281
intro 6282
gen 6283
mp 1952 6256 6284
intro 6285
imp 2888 534
imp 6287 89
imp 6288 89
imp 407 6289
imp 6290 89
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
imp 6297 1668
all 6298
imp 1943 6299
all 6300
imp 3889 1618
all 6302
ind 1943
spec 1639 1 2666
= 274 394
imp 6306 89
all 6307
imp 6308 89
+ 399 142
= 17 6310
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
imp 6309 6315
imp 6316 89
imp 6317 89
imp 3878 6318
imp 6319 89
imp 6320 89
imp 407 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
spec 3890 5 3891
mp 6329 6330 2666
subst 1228 5 51 6331 2666
mp 1638 6305 6332
intro 6333
intro 6334
gen 6335
intro 6336
gen 6337
mp 6303 6304 6338
= 5 3698
imp 6340 89
imp 3239 6341
imp 6342 89
imp 6343 89
all 6344
= 436 2329
imp 6346 89
all 6347
imp 6348 89
+ 2334 127
= 17 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 6349 6355
imp 6356 89
imp 6357 89
imp 2326 6358
imp 6359 89
imp 6360 89
imp 407 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 3830 6341
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6369 6374
imp 6345 89
imp 6297 6376
all 6377
spec 607 391 2666
spec 6378 5 6379
spec 6375 1 6380
mp 6297 6381 2666
imp 724 1616
all 6383
spec 2237 1 2666
mp 724 6385 2666
= 59 3464
imp 6387 89
all 6388
imp 6389 89
imp 6390 681
imp 681 6390
imp 6392 89
imp 6391 6393
= 59 3763
imp 6395 89
all 6396
imp 6397 89
imp 6398 764
imp 764 6398
imp 6400 89
imp 6399 6401
imp 6402 89
imp 1911 6403
= 59 161
imp 6405 89
all 6406
imp 6407 89
imp 6408 830
imp 830 6408
imp 6410 89
imp 6409 6411
imp 6412 89
imp 1621 6413
all 6414
spec 1907 5 2666
spec 6415 391 6416
spec 6404 1 6417
imp 1844 1909
all 6419
= 70 412
imp 6421 89
all 6422
imp 6423 89
imp 2285 1616
all 6425
imp 6426 1618
imp 6424 6427
spec 1672 1 2666
spec 1671 142 6429
spec 6428 391 6430
mp 724 6431 2666
mp 6420 6432 2666
mp 1911 6418 6433
mp 6391 2666 2666
intro 6435
intro 6436
mp 6394 6434 6437
intro 6438
dne 6439
subst 1228 17 1912 2666 2666
mp 6390 6440 6441
mp 681 6386 6442
intro 6443
intro 6444
gen 6445
intro 6446
imp 1844 1616
all 6448
imp 3830 6449
spec 6450 1 2666
mp 3239 6451 2666
mp 6384 6447 6452
intro 6453
mp 6340 2666 2666
intro 6455
intro 6456
mp 6342 2666 6457
intro 6458
dne 6459
mp 6340 6454 6460
intro 6461
mp 3239 2666 2666
intro 6463
intro 6464
mp 6342 2666 6465
intro 6466
dne 6467
mp 3239 6462 6468
intro 6469
mp 6343 6470 2666
mp 3041 2666 6471
intro 6472
gen 6473
mp 6345 6382 6474
intro 6475
dne 6476
intro 6477
gen 6478
intro 6479
gen 6480
mp 6301 6339 6481
intro 6482
gen 6483
mp 1946 6286 6484
intro 6485
spec 53 17 2666
= 59 163
imp 6488 89
all 6489
imp 6490 89
imp 764 1638
imp 681 6492
all 6493
imp 6494 89
imp 1883 6495
imp 6496 89
imp 6497 89
imp 97 6498
imp 6499 89
= 55 127
imp 6501 89
all 6502
imp 6503 89
imp 830 1638
imp 764 6505
all 6506
imp 6507 89
imp 6504 6508
imp 6509 89
imp 6510 89
imp 1883 6511
imp 6512 89
= 59 1260
imp 6514 89
all 6515
imp 6516 89
= 59 5896
imp 6518 89
all 6519
imp 6520 89
imp 6517 6521
imp 6408 6522
imp 6513 6523
= 55 142
imp 6525 89
all 6526
imp 6527 89
imp 724 1638
imp 830 6529
all 6530
imp 6531 89
imp 6528 6532
imp 6533 89
imp 6534 89
imp 6504 6535
imp 6536 89
= 59 3644
imp 6538 89
all 6539
imp 6540 89
imp 1863 6541
imp 1868 6542
imp 6537 6543
all 6544
imp 1844 830
imp 724 6546
all 6547
imp 6548 89
imp 1836 6549
imp 6550 89
imp 6551 89
imp 1840 6552
imp 6553 89
imp 1858 1868
imp 1863 6555
imp 6554 6556
all 6557
all 6558
spec 1875 1 2666
spec 1874 5 6560
spec 6559 51 6561
spec 6545 17 6562
spec 6524 1 6563
spec 1894 1 2666
spec 1893 5 6565
mp 1621 6566 2666
mp 6500 6564 6567
= 3553 70
spec 6489 17 2666
= 1 163
= 651 597
spec 66 17 2666
spec 6572 1 6573
refl 70
law 6575
subst 6571 70 3553 6574 6576
mp 6569 6570 6577
intro 6578
mp 6491 6568 6579
mp 1899 6580 2666
subst 1228 3644 17 6487 6581
intro 6582
mp 1900 2666 6583
= 70 142
imp 6585 89
all 6586
imp 6587 89
= 70 1232
imp 6589 89
all 6590
imp 6591 89
imp 6588 6592
spec 662 1 2666
spec 661 17 6594
spec 6593 5 6595
mp 764 6596 2666
intro 6597
mp 1901 6584 6598
intro 6599
intro 6600
gen 6601
gen 6602
gen 6603
mp 1908 6486 6604
intro 6605
spec 97 5 2666
mp 1883 2666 6607
spec 97 1 2666
mp 97 2666 6609
spec 1878 1 2666
spec 1877 51 6611
spec 2987 1 2666
mp 764 6613 2666
mp 681 6614 2666
mp 461 6612 6615
intro 6616
intro 6617
gen 6618
mp 1886 6610 6619
intro 6620
mp 1889 6608 6621
intro 6622
intro 6623
gen 6624
gen 6625
mp 1895 6606 6626
intro 6627
spec 92 5 2666
subst 1205 5 1 2666 6629
intro 6630
gen 6631
gen 6632
mp 1879 6628 6633
intro 6634
imp 1079 89
* 127 412
= 59 6637
imp 6638 89
all 6639
imp 6640 89
= 59 1028
imp 6642 89
all 6643
imp 6644 89
* 142 498
= 59 6646
imp 6647 89
all 6648
imp 6649 89
* 142 412
= 59 6651
imp 6652 89
all 6653
imp 6654 89
imp 6655 681
imp 6650 6656
all 6657
imp 6658 89
imp 6645 6659
imp 6660 89
imp 6661 89
imp 6641 6662
imp 6663 89
imp 6664 89
all 6665
* 275 550
= 59 6667
imp 6668 89
all 6669
imp 6670 89
imp 6671 1721
all 6672
imp 6673 89
imp 681 6674
imp 6675 89
imp 6676 89
imp 6650 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
* 5 127
* 5 142
spec 1816 6684 2666
spec 6682 6683 6685
= 70 4623
imp 6687 89
all 6688
imp 6689 89
= 651 1028
imp 6691 89
all 6692
imp 6693 89
= 651 6637
imp 6695 89
all 6696
imp 6697 89
mp 6661 2666 2666
intro 6699
intro 6700
mp 6663 2666 6701
intro 6702
dne 6703
mp 6658 2666 2666
intro 6705
intro 6706
mp 6660 6704 6707
intro 6708
dne 6709
spec 6657 17 6710
= 1854 1854
spec 6696 275 2666
refl 1854
law 6714
mp 6712 6713 6715
intro 6716
mp 6698 6711 6717
= 1859 1859
spec 6692 142 2666
refl 1859
law 6721
mp 6719 6720 6722
intro 6723
mp 6694 6718 6724
* 142 275
= 651 6726
imp 6727 89
all 6728
imp 6729 89
= 70 6726
imp 6731 89
all 6732
imp 6733 89
= 1234 5
imp 6735 89
all 6736
imp 6737 89
imp 1205 6738
imp 1746 6739
= 1321 17
imp 6741 89
all 6742
imp 6743 89
= 1321 5
imp 6745 89
all 6746
imp 6747 89
imp 1228 6748
imp 6744 6749
all 6750
spec 1665 17 2666
spec 6751 5 6752
spec 6740 4623 6753
= 651 6651
imp 6755 89
all 6756
imp 6757 89
= 651 6646
imp 6759 89
all 6760
imp 6761 89
* 275 498
= 59 6763
imp 6764 89
all 6765
imp 6766 89
imp 6767 764
imp 6671 6768
= 70 6651
imp 6770 89
all 6771
imp 6772 89
all 6769
imp 6774 89
imp 6773 6775
= 70 6646
imp 6777 89
all 6778
imp 6779 89
imp 6776 89
imp 6781 89
imp 6780 6782
mp 6781 2666 2666
intro 6784
intro 6785
mp 6783 2666 6786
intro 6787
dne 6788
mp 6774 2666 2666
intro 6790
intro 6791
mp 6776 6789 6792
intro 6793
dne 6794
spec 6769 17 6795
mp 6762 6796 2666
mp 6758 6797 2666
mp 655 6754 6798
* 275 412
= 59 6800
imp 6801 89
all 6802
imp 6803 89
* 275 17
* 6805 1
= 6806 1318
imp 6807 89
all 6808
imp 6809 89
imp 1228 6810
* 412 17
* 6812 1
= 6813 1476
imp 6814 89
all 6815
imp 6816 89
imp 1228 6817
all 6818
spec 1825 127 2666
spec 6819 1 6820
spec 6811 142 6821
imp 2285 1844
imp 2610 6823
= 1321 412
imp 6825 89
all 6826
imp 6827 89
all 6824
imp 6829 89
imp 6828 6830
= 1321 498
imp 6832 89
all 6833
imp 6834 89
imp 6831 89
imp 6836 89
imp 6835 6837
mp 6836 2666 2666
intro 6839
intro 6840
mp 6838 2666 6841
intro 6842
dne 6843
mp 6829 2666 2666
intro 6845
intro 6846
mp 6831 6844 6847
intro 6848
dne 6849
spec 6824 1 6850
* 1232 1
= 6852 6646
imp 6853 89
all 6854
imp 6855 89
imp 1776 89
imp 6810 1228
imp 3872 6858
= 275 0
imp 6860 89
imp 6817 1228
imp 6861 6862
all 6863
spec 1831 127 2666
spec 6864 1 6865
spec 6859 412 6866
mp 6857 6867 2666
= 1 1232
refl 651
law 6870
subst 6869 651 5 2666 6871
mp 6780 2666 2666
intro 6873
intro 6874
mp 6783 2666 6875
intro 6876
dne 6877
subst 6671 5 651 6872 6878
mp 6856 6868 6879
mp 2285 6851 6880
= 6852 6651
imp 6882 89
all 6883
imp 6884 89
spec 6859 275 6866
mp 6857 6886 2666
mp 6773 2666 2666
intro 6888
intro 6889
mp 6776 6789 6890
intro 6891
dne 6892
subst 6767 5 651 6872 6893
mp 6885 6887 6894
mp 1844 6881 6895
mp 724 6822 6896
subst 6804 651 5 2666 6897
mp 6734 6799 6898
mp 6730 2666 6899
intro 6900
gen 6901
mp 1204 6725 6902
intro 6903
dne 6904
mp 6690 2666 6905
intro 6906
gen 6907
mp 6666 6686 6908
intro 6909
dne 6910
mp 1868 2666 6911
intro 6912
* 5 17
= 1 1864
= 597 0
spec 49 17 2666
subst 6916 0 5 2694 6917
refl 6914
law 6919
subst 6915 6914 0 6918 6920
spec 102 1 2666
subst 1228 0 6914 6921 6922
mp 1868 2666 6923
intro 6924
mp 6636 6913 6925
intro 6926
dne 6927
intro 6928
intro 6929
intro 6930
gen 6931
gen 6932
gen 6933
gen 6934
gen 6935
mp 1876 6635 6936
intro 6937
spec 653 1 2666
= 142 208
imp 6940 89
all 6941
spec 213 127 2666
mp 6857 6943 2666
= 163 17
* 163 208
= 6946 235
* 161 208
* 127 208
= 6948 6949
= 161 127
imp 6950 6951
* 275 127
* 6953 208
= 6954 236
= 6953 5
imp 6955 6956
all 6957
spec 244 163 2666
spec 6958 17 6959
spec 6952 1 6960
* 161 1
= 6962 651
* 161 275
= 6964 1
* 1260 5
* 275 142
* 6967 17
= 6968 1
= 1321 5309
spec 66 142 2666
spec 6970 17 6971
subst 6969 161 1859 6972 2666
* 5 4623
= 1 6968
* 4623 5
* 6726 17
= 6977 1
* 127 6684
* 142 1854
= 6980 1
* 6683 142
* 1859 1
* 17 1234
= 6983 6984
* 163 1
* 127 59
= 6986 6987
all 6988
spec 86 5 2666
spec 6989 127 6990
spec 6985 142 6991
* 163 142
= 6964 5309
= 1234 5143
spec 66 127 2666
spec 6995 5 6996
refl 6993
law 6998
subst 6994 163 6683 6997 6999
= 1 6964
* 142 70
= 6962 7002
* 1318 1
* 275 59
= 7004 7005
all 7006
spec 86 127 2666
spec 7007 5 7008
spec 7003 142 7009
subst 7001 6993 6979 7010 6999
subst 6981 6993 6982 7000 7011
subst 6981 6982 6974 6992 7012
* 127 1232
* 142 6805
= 7015 1234
spec 6970 5 6971
refl 7014
law 7018
subst 7016 1232 6684 7017 7019
* 6726 1
* 142 1321
= 7021 7022
spec 7007 142 7008
spec 7023 5 7024
subst 6978 7014 6979 7020 7025
subst 6978 6979 6974 7013 7026
= 6968 3553
spec 6970 127 6971
refl 6966
law 7030
subst 7028 1260 4623 7029 7031
subst 6969 6976 6974 7027 7032
subst 6975 6966 6974 7033 7031
subst 6965 6982 6974 6992 7000
subst 6965 6974 6966 7034 7035
subst 6965 6966 1859 6973 7036
subst 6963 142 208 2666 7037
mp 6947 6961 7038
mp 6945 2666 7039
intro 7040
gen 7041
mp 6942 6944 7042
intro 7043
dne 7044
mp 1225 6939 7045
intro 7046
mp 655 2666 7047
intro 7048
gen 7049
mp 1821 2666 7050
intro 7051
dne 7052
intro 7053
intro 7054
gen 7055
gen 7056
gen 7057
mp 1832 6938 7058
intro 7059
* 1260 1
= 7061 161
imp 7062 89
all 7063
imp 7064 89
spec 7063 1 2666
= 6966 1
* 127 70
* 142 163
= 7069 1234
refl 7068
law 7071
subst 7070 70 5 2666 7072
* 1 1864
= 1 7069
= 7069 1
* 127 3553
* 142 6683
= 7078 1
* 1 705
* 5 1260
= 7081 59
spec 6995 17 6996
refl 7080
law 7084
subst 7082 705 1864 7083 7085
* 597 17
* 6684 1
* 5 1234
= 7088 7089
spec 86 1 2666
spec 85 127 7091
spec 7090 17 7092
* 651 17
* 1232 127
= 7095 597
spec 6995 1 6996
refl 7094
law 7098
subst 7096 651 597 7097 7099
= 1 7095
* 142 59
= 6852 7102
spec 7007 1 7008
spec 7103 17 7104
subst 7101 7094 7077 7105 7099
subst 7079 7094 7087 7100 7106
subst 7079 7087 7080 7093 7107
subst 7079 7080 7074 7086 7108
subst 7070 70 3553 6574 7072
subst 7076 7077 7074 7109 7110
subst 7075 7068 7074 7111 7072
* 1864 1
= 6976 1
* 17 597
= 6979 1
* 3553 127
* 6683 1
* 5 651
= 7118 7119
spec 85 17 7091
spec 7120 127 7121
* 70 127
= 6993 5143
refl 7123
law 7125
subst 7124 70 3553 6574 7126
= 1 6993
all 7103
spec 86 17 2666
spec 7129 1 7130
spec 6988 127 7131
subst 7128 7123 7115 7132 7126
subst 7116 7123 7117 7127 7133
subst 7116 7117 7074 7122 7134
* 17 651
= 7014 651
refl 7136
law 7138
subst 7137 651 597 7097 7139
* 4623 1
* 127 1234
= 7141 7142
spec 7129 127 7130
spec 7143 1 7144
subst 7114 7136 7115 7140 7145
subst 7114 7115 7074 7135 7146
= 6966 64
refl 1818
law 7149
subst 7148 705 1864 7083 7150
subst 7067 7113 7074 7147 7151
subst 7067 7074 7068 7112 7152
subst 7067 7068 163 7073 7153
mp 1819 7066 7154
intro 7155
mp 7065 2666 7156
intro 7157
gen 7158
mp 1227 2666 7159
intro 7160
dne 7161
intro 7162
gen 7163
gen 7164
gen 7165
mp 1826 7060 7166
intro 7167
= 25 17
imp 7169 89
all 7170
imp 7171 89
= 128 127
imp 7173 89
all 7174
imp 7175 89
imp 724 1721
all 7177
imp 7178 89
imp 681 7179
imp 7180 89
imp 7181 89
imp 830 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 7176 7187
= 25 142
imp 7189 89
all 7190
imp 7191 89
imp 7192 1811
all 7193
spec 1814 5 2666
spec 7194 5 7195
spec 7188 1 7196
spec 107 5 2666
mp 7172 7197 7198
gen 7199
gen 7200
mp 1817 7168 7201
intro 7202
= 25 296
imp 7204 89
all 7205
imp 7206 89
imp 7207 1811
all 7208
all 7209
imp 1814 7210
all 7211
= 25 0
imp 7213 89
all 7214
imp 7215 89
imp 7216 1811
all 7217
all 7218
ind 1814
imp 764 1711
all 7221
imp 7222 89
imp 92 7223
imp 7224 89
imp 7225 89
imp 681 7226
imp 7227 89
spec 1809 1 2666
= 70 17
imp 7230 89
all 7231
imp 7232 89
imp 764 764
imp 681 7234
all 7235
imp 7236 89
imp 7233 7237
imp 7238 89
imp 7239 89
imp 1228 7240
imp 7241 89
spec 1196 5 2666
mp 7216 7243 2666
subst 1131 5 0 7244 2693
spec 1719 1 2666
subst 7242 0 5 7245 7246
mp 7228 7229 7247
intro 7248
intro 7249
gen 7250
gen 7251
mp 7219 7220 7252
imp 1078 1151
= 1114 17
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
imp 771 7259
imp 7260 89
imp 826 7261
imp 7262 89
imp 7254 7263
imp 7264 89
imp 7265 89
all 7266
spec 1148 1 2666
spec 1147 5 7268
imp 1802 89
all 7270
imp 7271 89
imp 1769 89
all 7273
= 25 275
imp 7275 89
all 7276
imp 7277 89
imp 7278 1811
= 25 412
imp 7280 89
all 7281
imp 7282 89
imp 7283 1811
all 7284
spec 7285 1 2666
spec 7279 17 7286
spec 665 1 2666
spec 664 127 7288
= 128 273
imp 7290 89
all 7291
imp 7292 89
imp 892 201
imp 1782 7294
= 436 17
imp 7296 89
all 7297
imp 7298 89
= 436 5
imp 7300 89
all 7301
imp 7302 89
imp 123 7303
imp 7299 7304
all 7305
spec 140 208 2666
spec 7306 17 7307
spec 7295 296 7308
mp 7262 2666 2666
intro 7310
intro 7311
mp 7264 2666 7312
intro 7313
dne 7314
= 0 17
imp 7316 89
= 2 127
imp 7318 89
all 7319
imp 7320 89
spec 2685 17 2686
spec 112 17 2666
mp 7321 7322 7323
subst 206 0 17 2666 2788
mp 1078 2666 7325
intro 7326
mp 7317 7324 7327
mp 826 7315 7328
mp 771 2666 2666
intro 7330
intro 7331
mp 7260 7329 7332
intro 7333
dne 7334
mp 771 7309 7335
mp 7293 7336 2666
mp 5345 7289 7337
mp 720 7287 7338
imp 1844 1753
all 7340
imp 7341 89
imp 830 7342
imp 7343 89
imp 7344 89
imp 724 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
spec 7348 1 2666
= 17 127
imp 1444 7352
+ 1321 127
= 7354 142
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
imp 1259 7359
imp 7360 89
imp 1450 7361
imp 7362 89
imp 7353 7363
imp 7364 89
imp 1844 681
imp 830 7366
all 7367
imp 7368 89
imp 724 7369
imp 7370 89
imp 7371 89
imp 764 7372
imp 7373 89
imp 7374 7347
imp 7365 7375
= 5 142
imp 6860 7377
= 246 412
imp 7379 89
all 7380
imp 7381 89
+ 1478 17
= 7383 275
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
imp 939 7388
imp 7389 89
imp 7382 7390
imp 7391 89
imp 7378 7392
imp 7393 89
imp 2285 681
imp 764 7395
all 7396
imp 7397 89
imp 1844 7398
imp 7399 89
imp 7400 89
imp 681 7401
imp 7402 89
imp 2285 7366
all 7404
imp 7405 89
imp 724 7406
imp 7407 89
imp 7408 89
imp 1844 7409
imp 7410 89
imp 7403 7411
imp 7394 7412
all 7413
= 412 0
imp 7415 1777
= 246 498
imp 7417 89
all 7418
imp 7419 89
+ 2290 17
= 7421 127
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
imp 549 7426
imp 7427 89
imp 7420 7428
imp 7429 89
imp 7416 7430
imp 7431 89
imp 2610 681
imp 764 7433
all 7434
imp 7435 89
imp 2285 7436
imp 7437 89
imp 7438 89
imp 681 7439
imp 7440 89
imp 2610 1730
all 7442
imp 7443 89
imp 764 7444
imp 7445 89
imp 7446 89
imp 2285 7447
imp 7448 89
imp 7441 7449
imp 7432 7450
all 7451
all 7452
spec 1807 127 2666
spec 7453 17 7454
spec 7414 5 7455
spec 7376 1 7456
mp 1794 7457 2666
mp 1769 7458 2666
mp 1802 7351 7459
intro 7460
mp 7350 2666 7461
intro 7462
gen 7463
mp 7274 7339 7464
intro 7465
dne 7466
mp 7272 2666 7467
intro 7468
gen 7469
mp 7267 7269 7470
intro 7471
dne 7472
mp 1811 2666 7473
intro 7474
subst 7242 0 5 2694 7246
mp 7228 7229 7476
intro 7477
mp 1811 2666 7478
intro 7479
mp 6636 7475 7480
intro 7481
dne 7482
intro 7483
gen 7484
gen 7485
intro 7486
gen 7487
mp 7212 7253 7488
mp 1815 7203 7489
intro 7490
imp 724 7366
all 7492
imp 7493 89
imp 724 7494
imp 7495 89
imp 7496 89
imp 830 7497
imp 7498 89
imp 7499 7347
imp 1844 1721
all 7501
imp 7502 89
imp 681 7503
imp 7504 89
imp 7505 89
imp 724 7506
imp 7507 89
imp 764 7366
all 7509
imp 7510 89
imp 724 7511
imp 7512 89
imp 7513 89
imp 681 7514
imp 7515 89
imp 7508 7516
all 7517
spec 1741 17 2666
spec 7518 127 7519
spec 7500 1 7520
+ 142 1321
= 1395 7522
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
+ 142 1476
+ 275 1478
= 7530 7531
imp 7532 89
all 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
imp 7374 7499
imp 7538 7539
+ 275 2288
+ 127 2290
= 7541 7542
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 724 7395
all 7550
imp 7551 89
imp 1844 7552
imp 7553 89
imp 7554 89
imp 830 7555
imp 7556 89
imp 7557 7403
imp 7549 7558
all 7559
+ 142 2613
+ 127 2615
= 7561 7562
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
imp 830 7433
all 7570
imp 7571 89
imp 2285 7572
imp 7573 89
imp 7574 89
imp 764 7575
imp 7576 89
imp 7577 7441
imp 7569 7578
all 7579
all 7580
spec 1774 127 2666
spec 7581 5 7582
spec 7560 17 7583
spec 7540 1 7584
imp 1444 1112
= 1464 142
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 1269 7591
imp 7592 89
imp 1450 7593
imp 7594 89
imp 7586 7595
imp 7596 89
= 2266 7531
imp 7598 89
all 7599
imp 7600 89
imp 7601 89
all 7602
imp 7603 89
imp 7597 7604
= 1 142
imp 1079 7606
= 1133 275
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
imp 269 7612
imp 7613 89
imp 642 7614
imp 7615 89
imp 7607 7616
imp 7617 89
+ 412 651
= 1216 7619
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
all 7624
imp 7625 89
imp 7618 7626
all 7627
spec 1311 17 2666
spec 7628 127 7629
spec 7605 5 7630
mp 1794 7631 2666
mp 7529 7585 7632
mp 1769 7633 2666
mp 1761 7521 7634
intro 7635
intro 7636
gen 7637
gen 7638
gen 7639
gen 7640
mp 1808 7491 7641
intro 7642
+ 127 69
+ 0 70
= 7644 7645
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
spec 1230 1 2666
spec 1229 5 7653
= 1545 7645
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
all 7659
imp 7660 89
+ 142 70
= 7644 7662
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
+ 142 163
+ 275 651
= 7670 7671
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
+ 275 163
= 7679 1417
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
all 7684
imp 7685 89
= 7670 1417
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 7686 7693
imp 7678 7694
+ 275 1232
= 7696 1244
imp 7697 89
all 7698
imp 7699 89
imp 7700 89
all 7701
imp 7702 89
= 7696 1235
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 1242 7710
imp 7703 7711
all 7712
spec 1415 1 2666
spec 1414 5 7714
spec 7713 17 7715
spec 7695 0 7716
= 1216 7671
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
all 7722
imp 7723 89
imp 7686 7724
spec 1254 1 2666
spec 1253 17 7726
spec 7725 5 7727
= 70 275
imp 7729 89
all 7730
imp 7731 89
+ 17 1478
= 1477 7733
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
all 7738
imp 7739 89
imp 7740 7686
imp 7732 7741
= 651 412
imp 7743 89
all 7744
imp 7745 89
+ 127 2288
+ 17 2290
= 7747 7748
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
all 7753
imp 7754 89
imp 7755 1242
imp 7746 7756
all 7757
spec 1751 1 2666
spec 1750 127 7759
spec 7758 17 7760
spec 7742 5 7761
mp 1758 2666 2666
intro 7763
intro 7764
mp 1760 2666 7765
intro 7766
dne 7767
mp 830 2666 2666
intro 7769
intro 7770
mp 1757 7768 7771
intro 7772
dne 7773
mp 830 7762 7774
mp 1338 7775 2666
mp 1553 7728 7776
mp 7669 7717 7777
spec 1350 1 2666
spec 1349 17 7779
mp 764 2666 2666
intro 7781
intro 7782
mp 1760 2666 7783
intro 7784
dne 7785
mp 764 7780 7786
mp 7661 7778 7787
mp 7652 7654 7788
mp 681 2666 7789
mp 830 2666 7774
imp 1844 764
imp 724 7792
all 7793
imp 7794 89
imp 7732 7795
imp 7796 89
imp 7797 89
imp 6588 7798
mp 7797 2666 2666
intro 7800
intro 7801
mp 7799 2666 7802
intro 7803
dne 7804
mp 7794 2666 2666
intro 7806
intro 7807
mp 7796 7805 7808
intro 7809
dne 7810
spec 7793 1 7811
+ 275 69
= 7813 7645
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
spec 1229 127 7653
= 7813 7662
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
+ 412 163
= 7829 7671
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
= 7829 1417
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7686 7843
imp 7836 7844
+ 498 1232
= 7846 1244
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
= 7846 1235
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
imp 1242 7860
imp 7853 7861
all 7862
spec 1414 127 7714
spec 7863 17 7864
spec 7845 0 7865
+ 275 70
= 1545 7867
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
spec 7725 127 7727
= 7541 7748
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
imp 7882 7686
imp 6424 7883
= 651 498
imp 7885 89
all 7886
imp 7887 89
+ 127 2613
+ 17 2615
= 7889 7890
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
imp 7897 1242
imp 7888 7898
all 7899
spec 1750 142 7759
spec 7900 17 7901
spec 7884 127 7902
mp 724 7903 2666
+ 412 2288
= 7905 7748
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
+ 412 2290
= 2289 7913
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
imp 7912 7920
= 2614 7562
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 7897 7928
all 7929
spec 1254 142 2666
spec 7930 127 7931
spec 7921 17 7932
mp 1486 7933 2666
mp 7538 7904 7934
mp 7874 7875 7935
mp 7828 7866 7936
mp 764 7780 2666
mp 7661 7937 7938
mp 7820 7821 7939
mp 830 7812 7940
mp 724 7941 2666
intro 7942
intro 7943
gen 7944
mp 1763 7791 7945
intro 7946
mp 1766 7790 7947
intro 7948
intro 7949
intro 7950
gen 7951
gen 7952
gen 7953
gen 7954
mp 1775 7643 7955
intro 7956
+ 127 1478
= 7530 7958
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
all 7963
imp 7964 89
+ 142 2290
= 7541 7966
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
+ 412 2613
+ 275 2615
= 7974 7975
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
* 498 705
+ 275 7983
= 7984 7966
imp 7985 89
all 7986
imp 7987 89
spec 7980 69 2666
* 412 69
+ 142 7990
* 412 70
+ 127 7992
= 7991 7993
spec 7986 70 2666
= 7984 1
* 6812 5
+ 142 7997
* 498 127
* 7999 17
+ 275 8000
= 8001 1
+ 275 6812
= 8003 1
= 7530 1
+ 127 6813
* 7999 5
+ 142 8007
= 8008 1
* 17 412
* 1 8010
+ 8011 127
* 498 163
+ 142 8013
= 1 8014
= 8014 1
+ 127 8011
+ 1 142
= 143 8018
spec 15 127 2666
spec 8019 8011 8020
= 8014 143
= 8013 1
* 412 3553
* 498 6683
= 8025 1
* 1 6812
* 5 7999
= 8028 59
* 1 498
= 2290 8030
spec 66 412 2666
spec 8031 17 8032
refl 8027
law 8034
subst 8029 6812 8010 8033 8035
* 1 412
* 8037 17
* 499 1
* 5 2290
= 8039 8040
spec 85 412 7091
spec 8041 17 8042
* 1478 17
* 2288 127
= 8045 597
spec 8031 1 8032
refl 8044
law 8048
subst 8046 1478 8037 8047 8049
= 1 8045
* 2288 1
* 498 59
= 8052 8053
* 2613 1
* 550 59
= 8055 8056
all 8057
spec 86 412 2666
spec 8058 1 8059
spec 8054 17 8060
subst 8051 8044 8024 8061 8049
subst 8026 8044 8038 8050 8062
subst 8026 8038 8027 8043 8063
subst 8026 8027 8011 8036 8064
= 8013 2290
refl 7992
law 8067
subst 8066 70 3553 6574 8068
subst 8023 8024 8011 8065 8069
refl 7993
law 8071
subst 8022 7992 8011 8070 8072
subst 8016 8017 8012 8021 8073
subst 8015 7993 8012 8074 8072
= 8008 143
= 8007 1
* 8010 1
* 127 498
* 8079 5
= 8080 1
* 17 8037
* 127 499
= 8083 1
* 3553 412
spec 7120 412 7121
* 70 412
* 163 498
= 8088 8030
refl 8087
law 8090
subst 8089 70 3553 6574 8091
= 1 8088
spec 6988 412 7131
subst 8093 8087 8082 8094 8091
subst 8084 8087 8085 8092 8095
subst 8084 8085 8011 8086 8096
* 17 1478
* 127 2288
= 8099 651
refl 8098
law 8101
subst 8100 1478 8037 8047 8102
* 8079 1
* 127 2290
= 8104 8105
spec 7129 412 7130
spec 8106 1 8107
subst 8081 8098 8082 8103 8108
subst 8081 8082 8011 8097 8109
= 8007 64
refl 6813
law 8112
subst 8111 6812 8010 8033 8113
subst 8077 8078 8011 8110 8114
refl 8006
law 8116
subst 8076 6813 8011 8115 8117
subst 8009 8017 8012 8021 8118
subst 8009 8012 7993 8075 8119
+ 142 64
= 7530 8121
= 1 7999
refl 6812
law 8124
subst 8123 6812 275 2666 8125
refl 1331
law 8127
subst 8122 275 6812 8126 8128
subst 8005 8006 7993 8120 8129
subst 8004 1331 7993 8130 2666
+ 275 3553
= 8001 8132
refl 7998
law 8134
subst 8133 6812 275 2666 8135
subst 8002 1330 7993 8131 8136
* 5 8010
+ 8138 142
= 1 8001
+ 142 8138
+ 1 275
= 2647 8142
spec 15 142 2666
spec 8143 8138 8144
= 8001 2647
= 8000 1
* 8010 5
* 8079 17
= 8149 1
* 17 413
* 17 498
* 127 8152
= 8153 1
* 6914 412
= 7113 7136
spec 6989 17 6990
spec 8156 412 8157
* 69 412
* 705 498
= 8160 8030
spec 6572 5 6573
refl 8159
law 8163
subst 8161 69 6914 8162 8164
= 1 8160
= 1818 7068
spec 7129 5 7130
spec 8167 412 8168
subst 8166 8159 8151 8169 8164
subst 8154 8159 8155 8165 8170
subst 8154 8155 8138 8158 8171
* 17 1476
* 498 17
* 127 8174
= 8175 651
spec 8031 5 8032
refl 8173
law 8178
subst 8176 1476 413 8177 8179
spec 8106 5 8107
subst 8150 8173 8151 8180 8181
subst 8150 8151 8138 8172 8182
= 8000 3553
refl 7997
law 8185
subst 8184 6812 8010 8033 8186
subst 8147 8148 8138 8183 8187
subst 8146 7997 8138 8188 8135
subst 8002 8141 8139 8145 8189
subst 8140 7998 8139 8190 8135
= 7984 2647
= 7983 1
* 412 6914
* 498 1864
= 8195 1
* 5 6812
* 17 7999
= 8198 70
refl 8197
law 8200
subst 8199 6812 8010 8033 8201
* 413 17
* 8152 1
* 17 2290
= 8204 8205
spec 6989 412 6990
spec 8206 17 8207
* 1476 17
* 8174 127
= 8210 597
refl 8209
law 8212
subst 8211 1476 413 8177 8213
= 1 8210
* 8174 1
* 498 70
= 8216 8217
spec 8058 5 8059
spec 8218 17 8219
subst 8215 8209 8194 8220 8213
subst 8196 8209 8203 8214 8221
subst 8196 8203 8197 8208 8222
subst 8196 8197 8138 8202 8223
= 7983 2290
refl 7990
law 8226
subst 8225 69 6914 8162 8227
subst 8193 8194 8138 8224 8228
refl 7991
law 8230
subst 8192 7990 8138 8229 8231
subst 7996 8141 8139 8145 8232
subst 7996 8139 7998 8191 8233
subst 7996 7998 7993 8137 8234
mp 7994 7995 8235
intro 8236
mp 7988 7989 8237
intro 8238
mp 7982 2666 8239
intro 8240
gen 8241
mp 1334 2666 8242
intro 8243
dne 8244
mp 7973 2666 8245
intro 8246
gen 8247
mp 1337 2666 8248
intro 8249
dne 8250
mp 7965 2666 8251
intro 8252
gen 8253
mp 1745 2666 8254
intro 8255
dne 8256
intro 8257
intro 8258
gen 8259
gen 8260
gen 8261
gen 8262
mp 1752 7957 8263
intro 8264
mp 1726 2666 2666
intro 8266
intro 8267
mp 1728 2666 8268
intro 8269
dne 8270
mp 681 2666 2666
intro 8272
intro 8273
mp 1725 8271 8274
intro 8275
dne 8276
mp 681 2666 8277
mp 1728 2666 7783
intro 8279
dne 8280
mp 764 2666 8281
imp 830 764
imp 724 8283
all 8284
imp 8285 89
imp 1535 8286
imp 8287 89
imp 8288 89
imp 6588 8289
mp 8288 2666 2666
intro 8291
intro 8292
mp 8290 2666 8293
intro 8294
dne 8295
mp 8285 2666 2666
intro 8297
intro 8298
mp 8287 8296 8299
intro 8300
dne 8301
spec 8284 1 8302
mp 830 8303 2666
mp 764 8304 2666
intro 8305
intro 8306
gen 8307
mp 1732 8282 8308
intro 8309
mp 1735 8278 8310
intro 8311
intro 8312
gen 8313
gen 8314
gen 8315
mp 1742 8265 8316
intro 8317
mp 102 2666 6922
spec 92 1 2666
mp 92 2666 8320
intro 2666
intro 8322
gen 8323
mp 1713 8321 8324
intro 8325
mp 1716 8319 8326
intro 8327
gen 8328
mp 1720 8318 8329
intro 8330
imp 545 89
all 8332
imp 8333 89
imp 1708 8334
all 8335
imp 460 89
all 8337
imp 8338 89
ind 1708
spec 8337 51 2666
mp 1704 8341 4654
intro 8342
mp 8339 8340 8343
imp 2323 566
all 8345
all 8346
imp 8347 6358
imp 8348 89
imp 8349 89
imp 407 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
imp 8358 89
all 8359
imp 8360 89
spec 8359 3553 2666
s 6637
+ 8363 1
= 8364 2329
imp 8365 89
all 8366
imp 8367 89
+ 2334 6637
= 17 8369
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
imp 8368 8374
imp 8375 89
imp 8376 89
imp 8347 8377
imp 8378 89
imp 8379 89
imp 407 8380
imp 8381 89
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
imp 596 8388
imp 939 4563
all 8390
all 8391
imp 8392 1016
imp 8393 89
imp 8394 89
imp 407 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 497 4563
all 8404
all 8405
s 8079
+ 8407 1
= 8408 520
imp 8409 89
all 8410
imp 8411 89
+ 525 8079
= 17 8413
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 8412 8418
imp 8419 89
imp 8420 89
imp 8406 8421
imp 8422 89
imp 8423 89
imp 407 8424
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
imp 8403 8432
all 8433
spec 1057 17 2666
spec 8434 5 8435
spec 8389 1 8436
mp 1027 8437 2666
mp 1054 8362 8438
intro 8439
mp 8361 2666 8440
intro 8441
gen 8442
mp 1707 2666 8443
intro 8444
dne 8445
intro 8446
gen 8447
mp 8336 8344 8448
gen 8449
mp 1710 8331 8450
intro 8451
= 51 400
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
imp 398 8457
imp 8458 89
= 51 335
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
imp 333 8464
imp 8465 89
s 6684
+ 8467 1
= 8468 418
imp 8469 89
all 8470
imp 8471 89
+ 423 6684
= 51 8473
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
imp 8472 8478
imp 8479 89
imp 8466 8480
imp 411 8481
all 8482
all 8483
imp 8459 89
imp 8484 8485
imp 8486 89
imp 8487 89
imp 8459 8488
imp 8489 89
imp 8490 89
all 8491
imp 8492 89
spec 1702 51 2666
s 5801
= 392 8495
imp 8496 89
all 8497
imp 8498 89
* 1 8495
+ 8500 51
= 51 8501
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
imp 8499 8506
imp 8507 89
* 183 51
s 8509
= 7 8510
imp 8511 89
all 8512
imp 8513 89
* 1 8510
+ 8515 5
= 51 8516
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
imp 8514 8521
imp 8522 89
s 6683
+ 8524 1
* 416 51
s 8526
= 8525 8527
imp 8528 89
all 8529
imp 8530 89
* 1 8527
+ 8532 6683
= 51 8533
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
imp 8531 8538
imp 8539 89
imp 8523 8540
imp 411 8541
all 8542
all 8543
imp 8508 89
imp 8544 8545
imp 8546 89
imp 8547 89
imp 8508 8548
imp 8549 89
spec 8491 51 2666
= 2695 8495
spec 8497 0 2666
= 1 8495
= 8495 1
= 8495 208
refl 8495
law 8557
subst 8556 5801 51 5806 8558
subst 8555 391 2697 2714 8559
subst 8554 8495 2697 8560 8558
subst 2696 2697 8495 8561 2726
mp 8552 8553 8562
intro 8563
mp 8499 2666 8564
* 0 8495
+ 8566 51
= 51 8567
spec 8503 0 2666
= 1 8567
= 8567 1
+ 0 51
spec 3 51 2666
= 8567 4426
= 8566 1
* 0 2697
spec 49 2697 2666
= 8566 48
refl 8566
law 8579
subst 8578 8495 2697 8560 8580
subst 8575 8576 0 8577 8581
refl 8567
law 8583
subst 8574 8566 0 8582 8584
subst 8571 8572 51 8573 8585
subst 8570 8567 51 8586 8584
mp 8568 8569 8587
intro 8588
mp 8505 8565 8589
intro 8590
mp 8508 2666 8591
= 184 17
imp 8593 89
all 8594
imp 8595 89
spec 196 5 2666
= 436 0
imp 8598 89
all 8599
imp 8600 89
imp 112 7303
imp 8601 8602
= 274 17
imp 8604 89
all 8605
imp 8606 89
= 274 5
imp 8608 89
all 8609
imp 8610 89
imp 123 8611
imp 8607 8612
all 8613
spec 140 6 2666
spec 8614 0 8615
spec 8603 5 8616
mp 411 8617 2666
mp 2681 8618 2688
mp 8596 8597 8619
intro 8620
dne 8621
intro 8622
intro 8623
gen 8624
gen 8625
mp 8544 2666 8626
mp 8508 8627 8591
intro 8628
mp 8547 8592 8629
intro 8630
mp 8550 8551 8631
intro 8632
mp 8493 8494 8633
intro 8634
gen 8635
mp 1705 8452 8636
intro 8637
imp 6748 1228
imp 7732 8639
spec 1665 1 2666
spec 1664 127 8641
spec 8640 17 8642
mp 830 8643 2666
mp 1746 8644 2666
mp 764 6613 8645
mp 681 8646 2666
intro 8647
intro 8648
gen 8649
intro 8650
intro 8651
gen 8652
gen 8653
gen 8654
mp 1673 8638 8655
intro 8656
= 1234 17
imp 8658 89
all 8659
imp 8660 89
= 1321 127
imp 8662 89
all 8663
imp 8664 89
= 7102 17
spec 8663 59 2666
* 275 69
= 8668 1
* 6805 5
= 8670 1
= 8670 64
refl 6852
law 8673
subst 8672 1232 127 2666 8674
subst 8671 651 17 2666 8675
= 1 8670
* 275 70
= 6806 8678
* 1476 1
* 412 59
= 8680 8681
all 8682
spec 86 142 2666
spec 8683 5 8684
spec 8679 1 8685
subst 8677 6852 7102 8686 8674
subst 8669 6852 17 8676 8687
mp 8666 8667 8688
intro 8689
mp 8665 2666 8690
intro 8691
gen 8692
mp 654 2666 8693
intro 8694
dne 8695
mp 8661 2666 8696
intro 8697
gen 8698
mp 654 2666 8699
intro 8700
dne 8701
intro 8702
intro 8703
gen 8704
gen 8705
gen 8706
mp 1666 8657 8707
intro 8708
spec 1614 1 2666
mp 1610 2666 2666
intro 8711
intro 8712
mp 1613 8710 8713
intro 8714
dne 8715
= 51 391
imp 2691 89
all 8718
imp 8719 89
= 392 5
imp 8721 89
all 8722
imp 8723 89
= 51 1
imp 8725 89
imp 8724 8726
spec 204 51 2666
spec 8727 391 8728
= 2695 391
spec 8718 0 2666
mp 8730 8731 2727
intro 8732
mp 8720 8729 8733
= 1161 391
imp 8735 89
all 8736
imp 8737 89
spec 1654 391 2666
spec 92 391 2666
mp 8738 8739 8740
spec 1191 1 2666
mp 1187 2666 2666
intro 8743
intro 8744
mp 1190 8742 8745
intro 8746
dne 8747
mp 1182 8748 2666
mp 1186 8741 8749
subst 2698 391 51 8750 2716
mp 8717 8734 8751
intro 8752
mp 1581 8716 8753
intro 8754
mp 1656 2666 8755
+ 3698 51
+ 1912 51
= 8758 1
subst 1131 5 1605 2666 2693
= 1 1591
subst 8761 1605 4389 4448 4446
= 8758 4426
= 1912 1
* 1 2697
= 3633 1
+ 52 52
= 3643 1
+ 1 52
= 3647 8
spec 53 1 2666
refl 8769
law 8772
subst 8770 52 1 8771 8773
+ 1 3642
= 3643 8775
refl 8767
law 8777
subst 8776 52 1 8771 8778
subst 8768 8769 1178 8774 8779
* 5 246
+ 3642 59
= 8781 8782
spec 74 1 2666
spec 73 51 8784
spec 8783 51 8785
subst 8766 8767 1178 8780 8786
= 1912 59
refl 3698
law 8789
subst 8788 391 2697 2714 8790
subst 8764 8765 1178 8787 8791
refl 8757
law 8793
subst 8763 3698 1178 8792 8794
subst 8759 4417 4389 4443 8795
subst 8759 4389 1605 8762 8796
subst 8759 1605 5 8760 8797
+ 3464 51
= 59 8799
imp 8800 89
all 8801
imp 8802 89
imp 8803 1909
all 8804
+ 3763 51
= 59 8806
imp 8807 89
all 8808
imp 8809 89
imp 8810 1616
all 8811
imp 8810 461
imp 681 8813
all 8814
imp 8812 8815
spec 1623 8757 2666
spec 8816 391 8817
spec 1648 1 2666
spec 1647 391 8819
mp 8805 8818 8820
subst 1655 8757 5 8798 8821
mp 2464 2666 8822
intro 8823
gen 8824
mp 1608 2666 8825
intro 8826
dne 8827
intro 8828
mp 1657 8756 8829
intro 8830
gen 8831
mp 1661 8709 8832
intro 8833
= 70 1260
imp 8835 89
all 8836
imp 8837 89
+ 1260 5
= 70 8839
imp 8840 89
all 8841
imp 8842 89
imp 8843 1228
imp 8838 8844
spec 1209 1 2666
spec 1208 69 8846
spec 8845 51 8847
= 1 705
refl 69
law 8850
subst 8849 69 6914 8162 8851
= 70 163
imp 8853 89
all 8854
imp 8855 89
imp 1535 8856
spec 661 5 6594
spec 8857 17 8858
mp 681 8859 2666
subst 1228 6914 69 8852 8860
mp 1899 8848 8861
mp 1645 8862 2666
mp 1638 6305 8863
intro 8864
intro 8865
gen 8866
gen 8867
gen 8868
mp 1649 8834 8869
intro 8870
spec 1633 1 2666
spec 1632 51 8872
mp 1638 8873 2666
mp 97 8874 6609
intro 8875
gen 8876
mp 1640 8871 8877
intro 8878
imp 677 1276
imp 136 8880
spec 229 5 2666
spec 8881 1 8882
imp 207 136
imp 1205 8884
spec 1315 5 2666
spec 8885 1 8886
mp 1228 8887 2666
mp 207 8888 2666
mp 123 8883 8889
spec 1315 1 2666
spec 1314 5 8891
mp 681 8892 2666
mp 6636 8893 2666
mp 219 8890 8894
mp 119 2666 8895
intro 8896
subst 119 0 5 2694 2666
intro 8898
= 48 17
imp 8900 89
all 8901
imp 8902 89
spec 1629 5 2666
subst 764 1 0 2666 2666
mp 8903 8904 8905
mp 1079 8899 8906
subst 1151 1 5 8907 3918
mp 119 2666 8908
intro 8909
mp 207 8897 8910
intro 8911
dne 8912
mp 119 2666 8913
intro 8914
subst 1151 1 0 2666 3918
subst 1276 0 1 8916 2666
intro 8917
spec 1629 1 2666
subst 681 5 0 2666 2666
mp 1628 8919 8920
mp 206 8918 8921
mp 119 2666 8922
intro 8923
mp 6636 8915 8924
intro 8925
dne 8926
intro 8927
intro 8928
gen 8929
gen 8930
mp 1634 8879 8931
intro 8932
spec 49 1 2666
= 1 1427
refl 48
law 8936
subst 8935 48 5 2666 8937
subst 1276 48 0 8934 8938
mp 1079 2666 8939
intro 8940
gen 8941
mp 1627 2666 8942
intro 8943
dne 8944
intro 8945
gen 8946
mp 1630 8933 8947
intro 8948
intro 6615
intro 8950
gen 8951
intro 8952
gen 8953
gen 8954
mp 1624 8949 8955
intro 8956
+ 1590 1
= 8958 17
imp 8959 89
imp 1160 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 1156 8965
imp 8966 89
imp 2462 8967
imp 8968 89
imp 8969 89
all 8970
spec 1110 1 2666
spec 1109 391 8972
imp 1150 1131
= 1162 127
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
imp 1160 8979
imp 8980 89
imp 1156 8981
imp 8982 89
imp 8974 8983
imp 8984 89
imp 8985 89
all 8986
imp 1565 89
all 8988
imp 8989 89
spec 1148 5 2666
spec 8990 391 8991
= 17 1591
spec 4916 5 2666
* 391 17
+ 8995 51
= 1 8996
= 8996 1
imp 1150 1079
+ 8995 1
= 9000 127
imp 9001 89
imp 1160 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
imp 1156 9007
imp 9008 89
imp 8999 9009
imp 9010 89
+ 5068 1
= 9012 142
imp 9013 89
imp 1160 9014
imp 9015 89
imp 9016 89
all 9017
imp 9018 89
imp 1156 9019
imp 9020 89
imp 3920 9021
imp 9022 89
imp 1150 1112
= 1162 142
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
imp 1160 9029
imp 9030 89
imp 1156 9031
imp 9032 89
imp 9024 9033
imp 9034 89
imp 9035 9001
imp 9023 9036
= 9000 275
imp 9038 89
imp 1160 9039
imp 9040 89
imp 9041 89
all 9042
imp 9043 89
imp 1156 9044
imp 9045 89
imp 8999 9046
imp 9047 89
imp 1150 7606
= 1162 275
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
imp 1160 9054
imp 9055 89
imp 1156 9056
imp 9057 89
imp 9049 9058
imp 9059 89
= 8958 142
imp 9060 9061
imp 9048 9062
all 9063
= 1085 412
imp 9065 89
imp 1084 9066
imp 9067 89
imp 9068 89
all 9069
imp 9070 89
imp 826 9071
imp 9072 89
imp 1080 9073
imp 9074 89
= 1 275
imp 1078 9076
= 1114 412
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
imp 771 9082
imp 9083 89
imp 826 9084
imp 9085 89
imp 9077 9086
imp 9087 89
= 1064 275
imp 9088 9089
imp 9075 9090
all 9091
all 9092
spec 1299 17 2666
spec 9093 391 9094
spec 9064 5 9095
spec 9037 1 9096
mp 9011 9097 2666
mp 8985 9098 2666
= 8996 9000
imp 9035 461
= 127 1178
imp 9102 89
all 9103
imp 9104 89
imp 9105 89
all 9101
imp 9106 9107
imp 9107 9106
imp 9109 89
imp 9108 9110
spec 1588 17 2666
mp 9108 2666 2666
intro 9113
intro 9114
mp 9111 9112 9115
intro 9116
dne 9117
mp 9106 9118 2666
spec 9101 1 9119
mp 8985 9120 2666
subst 1151 1 51 9121 3918
refl 1591
law 9123
subst 9100 51 1 9122 9124
subst 8998 8958 17 9099 9125
subst 8997 1591 17 9126 9124
mp 8993 8994 9127
intro 9128
mp 4918 2666 9129
intro 9130
gen 9131
mp 8987 8992 9132
intro 9133
dne 9134
mp 2176 2666 9135
intro 9136
gen 9137
mp 8971 8973 9138
intro 9139
dne 9140
intro 9141
mp 1610 2666 9142
= 17 1178
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
spec 1603 1 2666
subst 1581 1605 5 8760 9149
mp 9148 2666 9150
intro 9151
gen 9152
mp 1608 2666 9153
intro 9154
dne 9155
intro 9156
mp 1611 9143 9157
intro 9158
gen 9159
mp 1615 8957 9160
intro 9161
spec 1597 1 2666
imp 1602 1596
imp 1596 1602
imp 9165 89
imp 9164 9166
spec 1191 1605 2666
mp 9164 2666 2666
intro 9169
intro 9170
mp 9167 9168 9171
intro 9172
dne 9173
mp 1602 9174 2666
mp 1596 9163 9175
intro 9176
gen 9177
mp 1604 9162 9178
intro 9179
= 1161 8996
imp 9181 89
spec 1594 5 2666
spec 9182 1 9183
mp 1592 9184 2666
mp 89 2666 9185
intro 9186
gen 9187
mp 1594 2666 9188
intro 9189
dne 9190
intro 9191
gen 9192
mp 1598 9180 9193
intro 9194
imp 219 89
s 8996
+ 9197 1
= 9198 8996
imp 9199 89
all 9200
imp 9201 89
spec 196 1591 2666
+ 8996 1
= 9204 8996
imp 9205 89
all 9206
imp 9207 89
+ 5068 51
s 9209
+ 9210 1
= 9211 9209
imp 9212 89
all 9213
imp 9214 89
+ 9209 1
= 9216 5
imp 9217 89
all 9218
imp 9219 89
= 9211 5
imp 9221 89
all 9222
imp 9223 89
imp 9220 9224
imp 9215 9225
+ 5072 51
s 9227
+ 9228 1
= 9229 17
imp 9230 89
all 9231
imp 9232 89
= 9229 5
imp 9234 89
all 9235
imp 9236 89
imp 123 9237
imp 9233 9238
all 9239
s 1591
spec 140 9241 2666
spec 9240 1591 9242
spec 9226 1591 9243
* 391 183
+ 9245 1
= 9246 8996
imp 9247 89
all 9248
imp 9249 89
= 9198 9245
imp 9251 89
all 9252
imp 9253 89
* 391 296
= 9211 9255
imp 9256 89
all 9257
imp 9258 89
+ 9255 1
= 9260 5
imp 9261 89
all 9262
imp 9263 89
imp 9264 9224
imp 9259 9265
* 391 6
spec 9240 9267 9242
spec 9266 1591 9268
= 9241 9267
= 9197 1
imp 9271 9224
spec 125 9241 2666
spec 9272 9267 9273
+ 51 3467
+ 51 9275
= 1 9245
= 9245 1
* 2697 3345
* 2697 3336
= 9280 1
+ 3345 3345
+ 3336 3336
= 9283 1
+ 5 3345
+ 51 9285
+ 17 3336
+ 51 9287
= 9288 246
+ 17 246
+ 51 25
= 9290 9291
+ 5 128
= 3627 9293
all 9294
spec 34 5 2666
spec 9295 51 9296
spec 9292 5 9297
refl 9286
law 9299
subst 9289 9285 9275 9298 9300
+ 3336 1
= 9302 9291
spec 3349 5 3350
spec 9303 3345 9304
subst 9284 9286 9276 9301 9305
* 51 3345
+ 9307 9307
* 51 3336
+ 9309 9309
= 9310 1
+ 3345 9307
+ 3336 9309
= 9313 9302
= 9309 1
+ 5801 393
+ 5801 3479
= 9317 1
+ 51 393
+ 51 3479
= 9320 246
refl 9319
law 9322
subst 9321 393 5 3502 9323
= 9317 3506
refl 9316
law 9326
subst 9325 5801 51 5806 9327
subst 9318 9319 3345 9324 9328
spec 5818 5 5819
subst 9315 9316 3345 9329 9330
refl 9312
law 9332
subst 9314 9307 3345 9331 9333
+ 1 9309
= 9310 9335
refl 9308
law 9337
subst 9336 9307 3345 9331 9338
subst 9311 9312 9282 9334 9339
spec 3514 3345 3520
subst 9281 9308 9282 9340 9341
subst 9281 9282 9276 9306 9342
* 2697 6
* 2697 183
= 9345 3512
= 183 1
spec 4304 51 4305
= 1 3364
= 3364 1
s 4452
= 3404 208
refl 9351
law 9353
subst 9352 4452 5 4454 9354
addS 5 0
law 9356
subst 9350 9351 6 9355 9357
refl 4428
law 9359
subst 9349 4428 6 9358 9360
subst 9347 4428 3345 9348 9361
refl 9344
law 9363
subst 9346 6 3345 9362 9364
* 1 183
= 9245 9366
refl 9267
law 9368
subst 9367 391 2697 2714 9369
subst 9278 9344 9279 9365 9370
subst 9278 9279 9276 9343 9371
subst 9277 9267 9276 9372 9369
+ 9275 51
+ 51 3620
+ 9375 51
= 9376 1
+ 51 4418
+ 3620 51
+ 51 9379
= 9380 246
= 9379 1
+ 17 3364
= 9383 25
refl 4429
law 9385
subst 9384 4428 3345 9348 9386
spec 3626 51 3631
subst 9382 4429 9285 9387 9388
subst 9382 9285 9275 9298 9389
refl 9378
law 9391
subst 9381 4418 9275 9390 9392
+ 9375 1
+ 51 3624
= 9394 9395
spec 3349 3467 3350
spec 9396 51 9397
subst 9377 9378 9276 9393 9398
s 9275
= 1 9376
+ 9275 0
s 9402
+ 9375 0
s 9404
= 9405 208
add0 9275
law 9407
refl 9403
law 9409
subst 9406 9402 9275 9408 9410
addS 9275 0
law 9412
subst 9377 9403 9400 9411 9413
refl 9374
law 9415
subst 9401 9374 9400 9414 9416
= 9197 208
= 8996 4426
= 8995 1
= 8995 3553
refl 1590
law 9422
subst 9421 391 2697 2714 9423
subst 9420 3487 3467 3522 9424
subst 9419 1590 3467 9425 9124
subst 8998 4418 9275 9390 9426
refl 9241
law 9428
subst 9418 1591 9275 9427 9429
subst 9271 9400 9374 9417 9430
subst 9271 9374 9276 9399 9431
subst 9271 9276 9267 9373 9432
mp 9270 9274 9433
mp 9254 9269 9434
= 8958 8996
imp 9436 89
all 9437
imp 9438 89
= 9246 1590
imp 9440 89
all 9441
imp 9442 89
= 9260 8995
imp 9444 89
all 9445
imp 9446 89
= 9000 5
imp 9448 89
all 9449
imp 9450 89
imp 9451 9264
imp 9447 9452
* 391 273
+ 9454 1
= 9455 17
imp 9456 89
all 9457
imp 9458 89
= 9455 5
imp 9460 89
all 9461
imp 9462 89
imp 123 9463
imp 9459 9464
all 9465
spec 140 9267 2666
spec 9466 1161 9467
spec 9453 1591 9468
= 9260 1590
imp 9470 89
all 9471
imp 9472 89
imp 7303 9473
imp 8720 9474
= 9000 1590
imp 9476 89
all 9477
imp 9478 89
imp 123 9479
imp 8720 9480
all 9481
= 392 127
imp 9483 89
all 9484
imp 9485 89
= 9000 163
imp 9487 89
all 9488
imp 9489 89
imp 123 9490
imp 9486 9491
all 9492
all 9493
spec 172 391 2666
spec 9494 391 9495
spec 9482 6 9496
spec 9475 1 9497
spec 107 391 2666
mp 8720 9498 9499
spec 271 1 2666
spec 270 5 9501
mp 9196 9502 2666
mp 201 9500 9503
mp 9443 9469 9504
imp 4393 9451
spec 125 1161 2666
spec 9506 1591 9507
mp 1592 9508 2666
mp 9439 9505 9509
mp 9250 9435 9510
mp 9202 9244 9511
spec 107 1591 2666
mp 9208 9512 9513
mp 9202 9203 9514
mp 89 2666 9515
intro 9516
s 8995
+ 9518 1
= 9519 8995
imp 9520 89
all 9521
imp 9522 89
spec 196 1590 2666
= 9000 8995
imp 9525 89
all 9526
imp 9527 89
s 5068
+ 9529 1
= 9530 5068
imp 9531 89
all 9532
imp 9533 89
= 9012 5
imp 9535 89
all 9536
imp 9537 89
= 9530 5
imp 9539 89
all 9540
imp 9541 89
imp 9538 9542
imp 9534 9543
s 5072
+ 9545 1
= 9546 17
imp 9547 89
all 9548
imp 9549 89
= 9546 5
imp 9551 89
all 9552
imp 9553 89
imp 123 9554
imp 9550 9555
all 9556
spec 140 2435 2666
spec 9557 1590 9558
spec 9544 1590 9559
= 8958 8995
imp 9561 89
all 9562
imp 9563 89
= 9519 1590
imp 9565 89
all 9566
imp 9567 89
= 9530 8995
imp 9569 89
all 9570
imp 9571 89
imp 9451 9542
imp 9572 9573
spec 9557 1161 9558
spec 9574 1590 9575
= 2435 1161
= 9518 1
imp 9578 9542
spec 125 2435 2666
spec 9579 1161 9580
= 1 1590
subst 9582 1161 1591 2666 4410
subst 8997 1591 9275 9427 9124
s 3467
= 1 9379
+ 3467 0
s 9587
+ 3620 0
s 9589
= 9590 208
add0 3467
law 9592
refl 9588
law 9594
subst 9591 9587 3467 9593 9595
addS 3467 0
law 9597
subst 9382 9588 9585 9596 9598
refl 4418
law 9600
subst 9586 4418 9585 9599 9601
= 9518 208
refl 2435
law 9604
subst 9603 1590 3467 9425 9605
subst 9578 9585 4418 9602 9606
subst 9578 4418 9275 9390 9607
subst 9578 9275 1591 9584 9608
subst 9578 1591 1161 9583 9609
mp 9577 9581 9610
mp 9568 9576 9611
spec 9482 1 9496
spec 9481 5 9613
mp 8720 9614 9499
mp 219 9615 2666
mp 9564 9612 9616
mp 9523 9560 9617
spec 107 1590 2666
mp 9528 9618 9619
mp 9523 9524 9620
mp 89 2666 9621
intro 9622
mp 9196 9517 9623
intro 9624
dne 9625
intro 9626
gen 9627
gen 9628
mp 1595 9195 9629
intro 9630
imp 8985 1174
spec 1176 5 2666
spec 9632 1 9633
mp 1173 9634 2666
imp 9147 5061
imp 5061 9147
imp 9637 89
imp 9636 9638
spec 1191 5 2666
mp 9637 2666 2666
intro 9641
intro 9642
mp 9639 9640 9643
intro 9644
dne 9645
imp 206 5061
imp 5061 206
imp 9648 89
imp 9647 9649
= 1161 127
imp 9651 89
all 9652
imp 9653 89
imp 206 9654
imp 9654 206
imp 9656 89
imp 9655 9657
imp 9658 89
imp 8985 9659
imp 206 6588
imp 6588 206
imp 9662 89
imp 9661 9663
imp 9664 89
imp 1565 9665
all 9666
spec 1543 5 2666
spec 9667 391 9668
spec 9660 1 9669
mp 1173 9670 2666
mp 9647 2666 2666
intro 9672
intro 9673
mp 9650 9671 9674
intro 9675
dne 9676
mp 206 9677 2666
mp 5061 9646 9678
mp 9147 2666 9679
intro 9680
mp 207 9635 9681
intro 9682
gen 9683
intro 9684
mp 1584 2666 9685
imp 1173 89
all 9687
spec 1147 391 7268
= 0 51
imp 250 2683
spec 204 0 2666
spec 9691 51 9692
mp 2512 9693 4823
imp 8985 461
spec 9695 1 2666
mp 1173 9696 2666
imp 8985 206
all 9698
imp 9147 9699
imp 9699 9147
imp 9701 89
imp 9700 9702
spec 1579 5 2666
mp 9700 2666 2666
intro 9705
intro 9706
mp 9703 9704 9707
intro 9708
dne 9709
mp 9147 9710 2666
spec 9698 1 9711
mp 1173 9712 2666
subst 1151 1 0 9713 3918
subst 2682 1 51 9697 9714
mp 9690 9694 9715
mp 89 2666 9716
intro 9717
gen 9718
mp 9688 9689 9719
intro 9720
dne 9721
intro 9722
intro 9723
mp 1585 9686 9724
intro 9725
gen 9726
mp 1589 9631 9727
intro 9728
+ 0 1161
= 2465 9730
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
imp 1144 206
all 9738
imp 250 9739
imp 7652 9740
spec 1571 1 2666
spec 1570 0 9742
spec 9741 391 9743
imp 1186 9737
spec 1350 391 2666
spec 9745 1 9746
mp 1186 9747 8749
mp 9737 9744 9748
mp 1156 9749 3912
intro 9750
mp 1575 2666 9751
mp 1188 2666 2666
intro 9753
intro 9754
mp 1190 8742 9755
intro 9756
dne 9757
imp 9737 1186
spec 1230 391 2666
spec 9759 1 9760
= 4369 9730
imp 9762 89
all 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
+ 142 1590
+ 17 1161
= 9769 9770
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
all 9775
imp 9776 89
spec 9698 1 2666
mp 1173 9778 2666
+ 127 1161
= 2465 9780
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
all 9785
imp 9786 89
= 4369 9770
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
imp 9794 9787
all 9795
spec 1254 391 2666
spec 9796 1 9797
spec 9795 5 9798
+ 142 1161
= 2465 9800
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
all 9805
imp 9806 89
imp 8985 9807
imp 1565 7724
all 9809
spec 1311 5 2666
spec 9810 391 9811
spec 9808 1 9812
mp 1173 9813 2666
mp 9787 9799 9814
subst 9777 1 0 9779 9815
mp 9768 2666 9816
intro 9817
gen 9818
mp 9688 9689 9819
intro 9820
dne 9821
mp 9737 9761 9822
mp 1186 9758 9823
intro 9824
mp 1576 9752 9825
intro 9826
gen 9827
mp 1580 9729 9828
intro 9829
imp 1084 119
imp 1782 9831
imp 1403 9832
all 9833
spec 1393 5 2666
spec 9834 1 9835
spec 1391 17 9836
= 7679 1301
imp 9838 89
all 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
+ 412 1234
= 1233 9845
imp 9846 89
all 9847
imp 9848 89
imp 9849 89
all 9850
imp 9851 89
+ 412 1232
= 9853 1235
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
all 9858
imp 9859 89
imp 9860 1242
imp 9852 9861
+ 127 1476
= 9863 7733
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
all 9868
imp 9869 89
= 7530 7733
imp 9871 89
all 9872
imp 9873 89
imp 9874 89
all 9875
imp 9876 89
imp 9870 9877
imp 7965 9878
all 9879
all 9880
spec 1415 5 2666
spec 9881 1 9882
spec 1413 127 9883
spec 9862 17 9884
imp 1078 7606
= 1114 275
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
imp 771 9891
imp 9892 89
imp 826 9893
imp 9894 89
imp 9886 9895
imp 9896 89
= 1243 9845
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
all 9902
imp 9903 89
imp 9897 9904
imp 1079 9076
= 1133 412
imp 9907 89
all 9908
imp 9909 89
imp 9910 89
imp 269 9911
imp 9912 89
imp 642 9913
imp 9914 89
imp 9906 9915
imp 9916 89
+ 498 651
= 1216 9918
imp 9919 89
all 9920
imp 9921 89
imp 9922 89
all 9923
imp 9924 89
imp 9917 9925
all 9926
spec 1311 127 2666
spec 9927 5 9928
spec 9905 1 9929
mp 1565 9930 2666
mp 7724 9885 9931
mp 9844 9932 2666
mp 1308 9837 9933
mp 1562 2666 2666
intro 9935
intro 9936
mp 1564 2666 9937
intro 9938
dne 9939
= 246 296
imp 9941 89
all 9942
imp 9943 89
= 246 273
imp 9945 89
all 9946
imp 9947 89
imp 8611 250
imp 9948 9949
spec 4819 183 4820
spec 9950 5 9951
imp 112 468
spec 190 0 2666
spec 9953 17 9954
mp 7321 9955 7323
mp 9944 9952 9956
mp 7299 9957 2666
mp 642 9940 9958
mp 269 2666 2666
intro 9960
intro 9961
mp 1560 9959 9962
intro 9963
dne 9964
mp 269 9934 9965
mp 7299 9966 2666
intro 9967
gen 9968
intro 9969
intro 9970
gen 9971
gen 9972
gen 9973
mp 1572 9830 9974
intro 9975
= 7670 1217
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
+ 0 1234
= 1243 9984
imp 9985 89
all 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 9991 1205
spec 1230 5 2666
spec 9992 17 9993
= 3042 1331
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
imp 1403 10001
all 10002
spec 1254 5 2666
spec 10003 1 10004
spec 1252 17 10005
+ 275 1234
= 1243 10007
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
all 10012
imp 10013 89
imp 1125 10014
spec 7628 5 7629
spec 10015 1 10016
mp 1144 10017 2666
mp 1308 10006 10018
subst 7710 1 0 2666 10019
mp 9983 9994 10020
intro 10021
mp 1536 2666 10022
imp 1078 206
= 1114 0
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
imp 771 10029
imp 10030 89
imp 826 10031
imp 10032 89
imp 10024 10033
imp 10034 89
imp 10035 89
all 10036
imp 1528 89
all 10038
imp 10039 89
spec 1148 0 2666
spec 10040 5 10041
imp 1776 206
+ 1234 5
= 10044 0
imp 10045 89
all 10046
imp 10047 89
imp 10048 89
imp 1084 10049
imp 10050 89
imp 716 10051
imp 10052 89
imp 10043 10053
imp 10054 89
imp 10055 206
spec 1530 17 2666
spec 10056 1 10057
mp 10035 10058 2666
= 7696 9984
imp 10060 89
all 10061
imp 10062 89
imp 10063 89
all 10064
imp 10065 89
imp 10066 119
imp 119 10066
imp 10068 89
imp 10067 10069
= 17 142
imp 1776 10071
= 436 142
imp 10073 89
all 10074
imp 10075 89
+ 1234 127
= 10077 275
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
imp 10076 10082
imp 10083 89
imp 716 10084
imp 10085 89
imp 10072 10086
imp 10087 89
+ 412 1318
+ 0 1321
= 10089 10090
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
imp 10097 1276
imp 1276 10097
imp 10099 89
imp 10098 10100
imp 10101 89
imp 10055 10102
imp 10088 10103
= 5 275
imp 1444 10105
= 1451 412
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
imp 844 10111
imp 10112 89
imp 1450 10113
imp 10114 89
imp 10106 10115
imp 10116 89
imp 1444 206
= 1464 0
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
imp 1269 10123
imp 10124 89
imp 1450 10125
imp 10126 89
imp 10118 10127
imp 10128 89
+ 498 1476
+ 0 1478
= 10130 10131
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
imp 10138 119
imp 119 10138
imp 10140 89
imp 10139 10141
imp 10142 89
imp 10129 10143
imp 10117 10144
all 10145
= 5 412
imp 6860 10147
= 7383 498
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
imp 939 10153
imp 10154 89
imp 7382 10155
imp 10156 89
imp 10148 10157
imp 10158 89
imp 6860 1131
+ 1478 5
= 10161 127
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
imp 2775 10166
imp 10167 89
imp 7382 10168
imp 10169 89
imp 10160 10170
imp 10171 89
+ 550 2288
= 10173 7966
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
imp 10180 119
imp 119 10180
imp 10182 89
imp 10181 10183
imp 10184 89
imp 10172 10185
imp 10159 10186
all 10187
all 10188
imp 7415 1445
= 7421 142
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
imp 549 10195
imp 10196 89
imp 7420 10197
imp 10198 89
imp 10190 10199
imp 10200 89
imp 7415 1131
+ 2290 5
= 10203 127
imp 10204 89
all 10205
imp 10206 89
imp 10207 89
imp 3330 10208
imp 10209 89
imp 7420 10210
imp 10211 89
imp 10202 10212
imp 10213 89
+ 275 2613
+ 142 2615
= 10215 10216
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
all 10221
imp 10222 89
imp 10223 119
imp 119 10223
imp 10225 89
imp 10224 10226
imp 10227 89
imp 10214 10228
imp 10201 10229
all 10230
all 10231
all 10232
spec 1497 17 2666
spec 10233 127 10234
spec 10189 0 10235
spec 10146 5 10236
spec 10104 1 10237
mp 1511 10238 2666
mp 10035 10239 2666
mp 10067 2666 2666
intro 10241
intro 10242
mp 10070 10240 10243
intro 10244
dne 10245
= 3042 10090
imp 10247 89
all 10248
imp 10249 89
imp 10250 89
all 10251
imp 10252 89
imp 6738 10253
spec 1350 17 2666
spec 10254 127 10255
mp 1840 10256 2666
mp 10066 10246 10257
subst 1276 1 0 10059 10258
mp 1079 2666 10259
intro 10260
gen 10261
mp 10037 10042 10262
intro 10263
dne 10264
intro 10265
mp 1537 10023 10266
intro 10267
intro 10268
gen 10269
gen 10270
gen 10271
mp 1544 9976 10272
intro 10273
= 0 0
imp 1079 10275
+ 70 0
= 10277 0
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
imp 642 10282
imp 10283 89
imp 642 10284
imp 10285 89
imp 10276 10286
imp 10287 89
= 1500 0
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
imp 995 10293
imp 10294 89
imp 826 10295
imp 10296 89
imp 1080 10297
imp 10298 89
imp 10035 119
imp 10299 10300
imp 1776 1079
= 1783 0
imp 10303 89
all 10304
imp 10305 89
imp 10306 89
imp 1782 10307
imp 10308 89
imp 716 10309
imp 10310 89
imp 10302 10311
imp 10312 89
imp 10055 119
imp 10313 10314
all 10315
all 10301
all 10317
spec 1516 0 2666
spec 10318 5 10319
spec 10316 1 10320
spec 10301 0 10321
mp 1528 10322 2666
intro 2788
mp 10276 2666 10324
mp 642 2666 2666
* 5 0
+ 10327 0
= 10328 0
spec 10279 0 2666
* 17 0
+ 10331 0
= 10332 1
+ 0 0
add0 0
law 10335
= 10332 2721
mul0 5
law 10338
refl 10328
law 10340
subst 10337 10327 0 10339 10341
subst 10333 10334 0 10336 10342
mp 10329 10330 10343
intro 10344
mp 10281 10326 10345
intro 10346
intro 10347
mp 10285 10325 10348
intro 10349
mp 10288 10323 10350
intro 10351
gen 10352
gen 10353
mp 1531 10274 10354
intro 10355
imp 10076 1502
imp 10357 89
= 1783 275
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
imp 1782 10363
imp 10364 89
= 127 17
imp 1259 10360
imp 10367 89
imp 10366 89
imp 119 10369
= 274 275
imp 10371 89
all 10372
imp 10373 89
+ 1232 127
= 10375 275
imp 10376 89
imp 10374 10377
imp 10378 89
= 2008 412
imp 10380 89
all 10381
imp 10382 89
+ 6805 142
= 10384 412
imp 10385 89
imp 10383 10386
imp 10387 89
+ 1318 1
= 10389 412
imp 10390 89
imp 2775 10391
imp 10392 89
imp 4046 89
imp 37 10394
imp 10395 89
imp 10393 10396
imp 10388 10397
= 2547 498
imp 10399 89
all 10400
imp 10401 89
* 412 127
+ 10403 275
= 10404 498
imp 10405 89
imp 10402 10406
imp 10407 89
+ 1476 1
= 10409 498
imp 10410 89
imp 3330 10411
imp 10412 89
imp 2690 89
imp 1275 10414
imp 10415 89
imp 10413 10416
imp 10408 10417
all 10418
= 436 550
imp 10420 89
all 10421
imp 10422 89
* 498 142
+ 10424 17
= 10425 550
imp 10426 89
imp 10423 10427
imp 10428 89
= 7 550
imp 10430 89
all 10431
imp 10432 89
+ 2288 1
= 10434 550
imp 10435 89
imp 10433 10436
imp 10437 89
= 142 5
imp 10439 1277
imp 10440 89
imp 10438 10441
imp 10429 10442
all 10443
all 10444
= 436 978
imp 10446 89
all 10447
imp 10448 89
* 550 127
+ 10450 17
= 10451 978
imp 10452 89
imp 10449 10453
imp 10454 89
= 7 978
imp 10456 89
all 10457
imp 10458 89
+ 2613 1
= 10460 978
imp 10461 89
imp 10459 10462
imp 10463 89
imp 10464 1279
imp 10455 10465
all 10466
all 10467
all 10468
= 1261 2796
imp 10470 89
imp 1259 10471
imp 10472 89
= 1270 2796
imp 10474 89
imp 1269 10475
imp 10476 89
imp 10477 1279
imp 10473 10478
all 10479
all 10480
all 10481
all 10482
spec 1286 275 2666
spec 10483 142 10484
spec 10469 5 10485
spec 10445 127 10486
spec 10419 1 10487
spec 10398 17 10488
mp 10379 10489 2666
mp 10368 10490 2666
mp 10366 2666 2666
intro 10492
intro 10493
mp 10370 10491 10494
intro 10495
dne 10496
intro 10497
mp 1259 2666 2666
mp 10359 10499 2666
intro 10500
mp 10368 10498 10501
mp 10366 2666 10502
intro 10503
gen 10504
mp 10361 2666 10505
intro 10506
dne 10507
intro 10508
mp 10362 2666 2666
intro 10510
intro 10511
mp 10364 2666 10512
intro 10513
dne 10514
mp 10362 10509 10515
intro 10516
mp 1782 2666 2666
intro 10518
intro 10519
mp 10364 2666 10520
intro 10521
dne 10522
mp 1782 10517 10523
intro 10524
imp 1776 7377
imp 716 10365
imp 10527 89
imp 10526 10528
mp 10527 2666 2666
intro 10530
intro 10531
mp 10529 2666 10532
intro 10533
dne 10534
= 0 127
imp 10536 89
= 2 142
imp 10538 89
all 10539
imp 10540 89
spec 2685 127 2686
spec 112 127 2666
mp 10541 10542 10543
subst 206 0 127 2666 2788
mp 1776 2666 10545
intro 10546
mp 10537 10544 10547
mp 716 10535 10548
mp 10365 10525 10549
intro 10550
mp 10076 2666 2666
mp 1501 10552 2666
intro 10553
mp 10358 10551 10554
mp 37 2666 10555
intro 10556
gen 10557
mp 1503 2666 10558
intro 10559
dne 10560
intro 10561
mp 1504 2666 2666
intro 10563
intro 10564
mp 1506 2666 10565
intro 10566
dne 10567
mp 1504 10562 10568
intro 10569
mp 995 2666 2666
intro 10571
intro 10572
mp 1506 2666 10573
intro 10574
dne 10575
mp 995 10570 10576
intro 10577
mp 1508 2666 2666
intro 10579
intro 10580
mp 1510 2666 10581
intro 10582
dne 10583
mp 826 10584 7328
mp 1507 10578 10585
mp 119 2666 10586
intro 10587
mp 1113 2666 2666
intro 10589
intro 10590
mp 1124 2666 10591
intro 10592
dne 10593
mp 1078 10594 2666
subst 1151 1 127 10595 3918
mp 1499 2666 2666
intro 10597
intro 10598
mp 1510 2666 10599
intro 10600
dne 10601
mp 1078 10602 2666
subst 1276 127 1 10596 10603
mp 119 2666 10604
intro 10605
mp 1827 10588 10606
intro 10607
dne 10608
intro 10609
intro 10610
gen 10611
gen 10612
gen 10613
gen 10614
mp 1517 10356 10615
intro 10616
+ 142 2288
= 10618 7748
imp 10619 89
all 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
= 436 412
imp 10626 89
all 10627
imp 10628 89
imp 2775 1276
imp 10629 10630
imp 10625 10631
imp 3330 119
imp 549 10633
imp 7897 10634
all 10635
spec 1393 142 2666
spec 10636 5 10637
spec 10632 1 10638
= 9863 7531
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
all 10644
imp 10645 89
= 10618 7913
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
imp 7912 10625
imp 10653 10654
= 10215 7562
imp 10656 89
all 10657
imp 10658 89
imp 10659 89
all 10660
imp 10661 89
= 10215 7890
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
all 10667
imp 10668 89
imp 7897 10669
imp 10662 10670
all 10671
* 978 5
+ 142 10673
* 978 1
+ 127 10675
= 10674 10676
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
all 10681
imp 10682 89
+ 127 10673
+ 17 10675
= 10684 10685
imp 10686 89
all 10687
imp 10688 89
imp 10689 89
all 10690
imp 10691 89
= 10674 10685
imp 10693 89
all 10694
imp 10695 89
imp 10696 89
all 10697
imp 10698 89
imp 10692 10699
imp 10683 10700
all 10701
all 10702
spec 1415 142 2666
spec 10703 5 10704
spec 10672 127 10705
spec 10655 1 10706
imp 6860 7606
= 10161 275
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
imp 2775 10713
imp 10714 89
imp 7382 10715
imp 10716 89
imp 10708 10717
imp 10718 89
imp 10719 7920
spec 9927 142 9928
spec 10720 5 10721
mp 1462 10722 2666
mp 10646 10707 10723
+ 275 2290
= 7905 10725
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
imp 7882 7912
imp 10732 10733
+ 498 2613
= 10735 7562
imp 10736 89
all 10737
imp 10738 89
imp 10739 89
all 10740
imp 10741 89
= 10735 7890
imp 10743 89
all 10744
imp 10745 89
imp 10746 89
all 10747
imp 10748 89
imp 7897 10749
imp 10742 10750
all 10751
spec 10703 127 10704
spec 10752 17 10753
spec 10734 1 10754
mp 1486 10755 2666
= 2266 1479
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
all 10761
imp 10762 89
= 2289 7542
imp 10764 89
all 10765
imp 10766 89
imp 10767 89
all 10768
imp 10769 89
imp 7755 10770
spec 7930 1 7931
spec 10771 17 10772
imp 6860 1112
= 10161 142
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
imp 2775 10779
imp 10780 89
imp 7382 10781
imp 10782 89
imp 10774 10783
imp 10784 89
= 2289 10725
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
all 10790
imp 10791 89
imp 10785 10792
spec 7628 142 7629
spec 10793 1 10794
mp 1475 10795 2666
mp 10763 10773 10796
mp 9877 10756 10797
mp 7740 10724 10798
mp 9870 10639 10799
mp 1459 2666 2666
intro 10801
intro 10802
mp 1461 2666 10803
intro 10804
dne 10805
mp 1450 10806 4129
mp 844 2666 2666
intro 10808
intro 10809
mp 1457 10807 10810
intro 10811
dne 10812
mp 844 10800 10813
mp 1472 2666 2666
intro 10815
intro 10816
mp 1474 2666 10817
intro 10818
dne 10819
mp 1450 10820 4129
mp 1269 2666 2666
intro 10822
intro 10823
mp 1470 10821 10824
intro 10825
dne 10826
mp 1269 10814 10827
mp 119 2666 10828
intro 10829
mp 1463 2666 2666
intro 10831
intro 10832
mp 1474 2666 10833
intro 10834
dne 10835
mp 1444 10836 2666
subst 1151 1 17 10837 3918
+ 275 1427
+ 142 48
= 10839 10840
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
all 10845
imp 10846 89
imp 10847 10366
imp 10366 10847
imp 10849 89
imp 10848 10850
+ 412 1427
= 10852 1429
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
all 10857
imp 10858 89
imp 10859 4046
imp 4046 10859
imp 10861 89
imp 10860 10862
imp 10863 89
spec 1442 127 2666
spec 10864 17 10865
mp 10848 2666 2666
intro 10867
intro 10868
mp 10851 10866 10869
intro 10870
dne 10871
+ 412 69
= 10873 7867
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
subst 10880 142 0 2666 2666
mp 10847 10872 10881
subst 4046 17 1 10838 10882
mp 1446 2666 2666
intro 10884
intro 10885
mp 1461 2666 10886
intro 10887
dne 10888
mp 1444 10889 2666
subst 1276 127 1 10883 10890
mp 119 2666 10891
intro 10892
mp 3872 10830 10893
intro 10894
dne 10895
intro 10896
mp 1487 2666 10897
= 9863 1479
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
all 10903
imp 10904 89
= 1477 7958
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
all 10910
imp 10911 89
= 7905 7966
imp 10913 89
all 10914
imp 10915 89
imp 10916 89
all 10917
imp 10918 89
imp 10625 7912
imp 10919 10920
spec 10752 5 10753
spec 10921 17 10922
= 2289 7966
imp 10924 89
all 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 10625 10930
spec 7930 5 7931
spec 10931 127 10932
mp 10646 10933 10723
mp 10912 10923 10934
subst 1131 5 1 2666 2693
subst 10792 1 5 10936 10796
mp 10905 10935 10937
intro 10938
mp 1488 10898 10939
intro 10940
intro 10941
intro 10942
gen 10943
gen 10944
gen 10945
gen 10946
gen 10947
mp 1498 10617 10948
intro 10949
* 0 17
+ 142 10951
= 10952 1
= 1428 1
= 1428 128
refl 1429
law 10956
subst 10955 48 0 8934 10957
subst 10954 3403 17 3409 10958
subst 10953 1429 17 10959 2666
= 1 10952
add0 127
law 10962
= 10952 143
spec 49 5 2666
refl 1428
law 10966
subst 10964 1427 0 10965 10967
subst 10953 3405 127 10963 10968
subst 10961 1428 127 10969 10967
subst 4046 1428 17 10960 10970
mp 10366 2666 10971
intro 10972
gen 10973
mp 1432 2666 10974
intro 10975
dne 10976
mp 37 2666 10977
intro 10978
gen 10979
mp 1435 2666 10980
intro 10981
dne 10982
intro 10983
mp 1437 2666 10984
+ 142 1427
= 10986 1429
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
all 10991
imp 10992 89
+ 17 1427
= 10994 1429
imp 10995 89
all 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
spec 1425 0 2666
spec 11001 5 11002
subst 10993 5 1 2666 11003
intro 11004
mp 1438 10985 11005
intro 11006
gen 11007
gen 11008
mp 1443 10950 11009
intro 11010
+ 5 10331
+ 5 70
= 11012 11013
imp 11014 89
all 11015
imp 11016 89
spec 1422 0 2666
+ 1 10327
= 11019 11019
spec 11015 0 2666
refl 11019
law 11022
mp 11020 11021 11023
intro 11024
mp 11017 11018 11025
intro 11026
gen 11027
gen 11028
mp 1426 11011 11029
intro 11030
= 10735 7975
imp 11032 89
all 11033
imp 11034 89
imp 11035 89
all 11036
imp 11037 89
+ 550 10673
+ 412 10675
= 11039 11040
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
* 550 148
+ 498 11048
= 11049 7975
imp 11050 89
all 11051
imp 11052 89
spec 11045 150 2666
* 498 150
+ 412 11055
* 498 25
+ 142 11057
= 11056 11058
spec 11051 25 2666
= 11049 1
+ 412 7999
+ 11062 2288
* 550 142
+ 498 11064
* 550 17
+ 11065 11066
= 11067 1
+ 275 8174
+ 11069 2288
+ 412 10450
+ 11071 11066
= 11072 1
+ 7541 8174
+ 412 11066
+ 11075 10450
= 11076 1
+ 7966 8174
+ 10215 10450
= 11079 1
+ 8152 142
+ 8030 11081
* 550 150
+ 275 11083
= 1 11084
= 11084 1
+ 8030 8152
+ 142 11087
* 127 550
+ 551 11089
+ 275 11090
= 11091 1
+ 142 8152
+ 8030 11093
+ 275 11089
+ 551 11095
+ 551 1
= 11096 11097
spec 8143 8152 8144
refl 11094
law 11100
subst 11098 11093 11081 11099 11101
+ 275 11097
+ 551 2647
= 11103 11104
+ 412 8
+ 5 2736
= 11106 11107
all 11108
spec 34 142 2666
spec 11109 8030 11110
spec 11105 8152 11111
subst 11092 11094 11082 11102 11112
= 11084 2647
= 11083 1
* 498 42
* 550 1379
= 11117 1
+ 2290 8174
+ 2613 10450
= 11120 1
+ 8030 8174
+ 551 10450
= 11123 11097
* 1 550
= 2615 11125
spec 66 498 2666
spec 11126 17 11127
refl 11122
law 11129
subst 11124 8174 8152 11128 11130
+ 1 10450
= 11120 11132
spec 11126 1 11127
refl 11119
law 11135
subst 11133 2290 8030 11134 11136
subst 11121 11122 11087 11131 11137
* 550 8
+ 2613 2615
= 11139 11140
* 978 8
+ 10673 10675
= 11142 11143
all 11144
spec 74 498 2666
spec 11145 1 11146
spec 11141 17 11147
subst 11118 11119 11087 11138 11148
= 11083 2615
spec 3369 1 3370
refl 11057
law 11152
subst 11150 25 42 11151 11153
subst 11115 11116 11087 11149 11154
refl 11058
law 11156
subst 11114 11057 11087 11155 11157
subst 11086 11088 11082 11113 11158
subst 11085 11058 11082 11159 11157
+ 8030 142
+ 11161 8152
+ 551 275
+ 11163 11089
= 11164 1
+ 11163 1
= 11166 11104
* 17 978
+ 11168 5
+ 11169 1
+ 11168 8
= 11170 11171
all 11172
spec 23 8030 2666
spec 11173 142 11174
spec 11167 8152 11175
subst 11165 11094 11082 11102 11176
+ 11161 8174
+ 11163 10450
= 11179 11166
refl 11178
law 11181
subst 11180 8174 8152 11128 11182
= 11079 11132
= 10215 1
+ 142 8030
spec 8143 8030 8144
= 10215 2647
refl 7966
law 11189
subst 11188 2290 8030 11134 11190
subst 11185 11186 11161 11187 11191
refl 11078
law 11193
subst 11184 7966 11161 11192 11194
subst 11080 11178 11162 11183 11195
subst 11080 11162 11082 11177 11196
subst 11080 11082 11058 11160 11197
= 11076 11132
refl 11074
law 11200
subst 11199 7541 7966 2666 11201
subst 11077 11078 11058 11198 11202
+ 8152 275
+ 499 11204
= 1 11076
+ 499 275
+ 11207 8152
* 17 550
+ 11209 412
+ 11210 11089
= 11211 1
+ 275 8152
+ 499 11213
+ 412 11089
+ 11209 11215
+ 11209 1
= 11216 11217
+ 1 412
= 2736 11219
spec 15 275 2666
spec 11220 8152 11221
refl 11214
law 11223
subst 11218 11213 11204 11222 11224
+ 11210 1
+ 11209 2736
= 11226 11227
* 127 978
+ 11229 5
+ 11230 1
+ 11229 8
= 11231 11232
all 11233
spec 23 499 2666
spec 11234 275 11235
spec 11228 8152 11236
subst 11212 11214 11205 11225 11237
+ 11207 8174
+ 11210 10450
= 11240 11226
refl 11239
law 11242
subst 11241 8174 8152 11128 11243
= 11075 1
+ 275 499
spec 11220 499 11221
= 11075 2736
spec 11126 5 11127
refl 7541
law 11250
subst 11248 2288 499 11249 11251
subst 11245 11246 11207 11247 11252
subst 11199 7541 11207 11253 11201
subst 11077 11239 11208 11244 11254
subst 11077 11208 11205 11238 11255
subst 11206 11074 11205 11256 11201
+ 11204 499
+ 11089 412
+ 11259 11209
= 11260 1
+ 8152 11207
+ 11089 11217
+ 11089 1
+ 11209 11264
= 11263 11265
* 142 978
+ 11267 8
+ 11267 1
+ 5 11269
= 11268 11270
all 11271
spec 34 8152 2666
spec 11272 499 11273
spec 11266 275 11274
+ 8152 11246
+ 412 11209
+ 11089 11277
= 11278 11264
refl 11276
law 11280
subst 11279 11246 11207 11247 11281
+ 11259 1
+ 11089 2736
= 11283 11284
+ 11267 5
+ 11286 1
= 11287 11268
all 11288
spec 23 8152 2666
spec 11289 275 11290
spec 11285 499 11291
subst 11261 11276 11262 11282 11292
subst 11261 11262 11205 11275 11293
+ 11204 2288
+ 11259 11066
= 11296 11283
refl 11295
law 11298
subst 11297 2288 499 11249 11299
+ 1 11066
= 11072 11301
= 11071 1
= 11071 2736
refl 11069
law 11305
subst 11304 8174 8152 11128 11306
subst 11303 11213 11204 11222 11307
refl 11070
law 11309
subst 11302 11069 11204 11308 11310
subst 11073 11295 11258 11300 11311
subst 11073 11258 11205 11294 11312
subst 11073 11205 11074 11257 11313
subst 11073 11074 11058 11203 11314
= 11067 11301
refl 11063
law 11317
subst 11316 11062 11069 2666 11318
subst 11068 11070 11058 11315 11319
+ 8079 412
+ 499 11321
= 1 11067
+ 11321 499
* 142 550
+ 11325 498
+ 11326 11209
= 11327 1
+ 499 412
+ 8079 11329
+ 11325 11217
+ 11325 1
+ 11209 11332
= 11331 11333
* 275 978
+ 11335 8
+ 11335 1
+ 5 11337
= 11336 11338
all 11339
spec 34 8079 2666
spec 11340 499 11341
spec 11334 412 11342
+ 412 499
+ 8079 11344
+ 498 11209
+ 11325 11346
= 11347 11332
+ 1 498
= 2752 11349
spec 15 412 2666
spec 11350 499 11351
refl 11345
law 11353
subst 11348 11344 11329 11352 11354
+ 11326 1
+ 11325 2752
= 11356 11357
+ 11335 5
+ 11359 1
= 11360 11336
all 11361
spec 23 8079 2666
spec 11362 412 11363
spec 11358 499 11364
subst 11328 11345 11330 11355 11365
subst 11328 11330 11322 11343 11366
+ 11321 2288
+ 11326 11066
= 11369 11356
refl 11368
law 11371
subst 11370 2288 499 11249 11372
= 11065 1
+ 412 8079
spec 11350 8079 11351
= 11065 2752
spec 11126 127 11127
refl 11062
law 11379
subst 11377 7999 8079 11378 11380
subst 11374 11375 11321 11376 11381
subst 11316 11062 11321 11382 11318
subst 11068 11368 11324 11373 11383
subst 11068 11324 11322 11367 11384
subst 11323 11063 11322 11385 11318
+ 499 8079
+ 412 11387
+ 11209 11325
+ 498 11389
= 11390 1
+ 499 11375
+ 498 11325
+ 11209 11393
= 11394 11217
refl 11392
law 11396
subst 11395 11375 11321 11376 11397
+ 498 11217
+ 11209 2752
= 11399 11400
+ 550 8
+ 5 3302
= 11402 11403
all 11404
spec 34 412 2666
spec 11405 499 11406
spec 11401 8079 11407
subst 11391 11392 11322 11398 11408
= 11049 2752
= 11048 1
* 498 1379
* 550 1317
= 11413 1
+ 2288 7999
+ 11066 11064
= 11416 1
+ 499 7999
+ 11209 11064
= 11419 11217
refl 11418
law 11421
subst 11420 7999 8079 11378 11422
+ 1 11064
= 11416 11424
refl 11415
law 11426
subst 11425 2288 499 11249 11427
subst 11417 11418 11387 11423 11428
* 550 25
+ 11066 2615
= 11430 11431
spec 11145 5 11146
spec 11432 127 11433
subst 11414 11415 11387 11429 11434
= 11048 2615
spec 8019 5 8020
refl 11055
law 11438
subst 11436 150 1379 11437 11439
subst 11411 11412 11387 11435 11440
refl 11056
law 11442
subst 11410 11055 11387 11441 11443
subst 11061 11388 11322 11409 11444
subst 11061 11322 11063 11386 11445
subst 11061 11063 11058 11320 11446
mp 11059 11060 11447
intro 11448
mp 11053 11054 11449
intro 11450
mp 11047 2666 11451
intro 11452
gen 11453
mp 7969 2666 11454
intro 11455
dne 11456
mp 11038 2666 11457
intro 11458
gen 11459
mp 7972 2666 11460
intro 11461
dne 11462
mp 10919 2666 11463
intro 11464
gen 11465
mp 1334 2666 11466
intro 11467
dne 11468
mp 10912 2666 11469
intro 11470
gen 11471
mp 1337 2666 11472
intro 11473
dne 11474
intro 11475
intro 11476
gen 11477
gen 11478
gen 11479
gen 11480
mp 1416 11031 11481
intro 11482
+ 5 142
= 436 11484
imp 11485 89
all 11486
imp 11487 89
imp 11488 136
imp 1410 11489
+ 5 275
= 184 11491
imp 11492 89
all 11493
imp 11494 89
imp 11495 123
imp 9870 11496
all 11497
spec 1387 17 2666
spec 11498 5 11499
spec 11490 1 11500
mp 1242 11501 2666
= 128 1379
imp 11503 89
all 11504
imp 11505 89
imp 892 7303
imp 10076 11507
spec 8614 17 8615
spec 11508 42 11509
mp 995 11510 2666
spec 11504 1 2666
mp 4304 11512 11151
intro 11513
mp 11506 11511 11514
mp 1383 11502 11515
mp 123 8883 11516
= 7 1320
imp 11518 89
all 11519
imp 11520 89
= 184 11484
imp 11522 89
all 11523
imp 11524 89
imp 11525 123
imp 1403 11526
spec 11498 1 11499
spec 11527 5 11528
= 3042 7522
imp 11530 89
all 11531
imp 11532 89
imp 11533 89
all 11534
imp 11535 89
imp 1410 11536
= 2266 7958
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
imp 9870 11544
all 11545
spec 1254 17 2666
spec 11546 5 11547
spec 11537 1 11548
mp 1242 11549 2666
mp 1251 11529 11550
= 128 1320
imp 11552 89
all 11553
imp 11554 89
+ 5 17
spec 7295 11556 7308
mp 771 11557 2666
= 18 11556
spec 11553 5 2666
spec 3369 5 3370
mp 11559 11560 11561
intro 11562
mp 11555 11558 11563
mp 11521 11551 11564
mp 219 11517 11565
intro 11566
intro 11567
intro 11568
gen 11569
gen 11570
gen 11571
mp 1394 11483 11572
intro 11573
+ 1379 1
= 11575 17
imp 11576 89
all 11577
imp 11578 89
= 436 1317
imp 11580 89
all 11581
imp 11582 89
+ 1317 1
= 11584 5
imp 11585 89
all 11586
imp 11587 89
imp 11588 7303
imp 11583 11589
spec 8614 42 8615
spec 11590 5 11591
mp 1383 11592 2666
imp 201 11588
imp 1403 11594
+ 17 275
+ 11596 1
= 11597 5
imp 11598 89
all 11599
imp 11600 89
imp 201 11601
imp 9870 11602
all 11603
spec 1377 17 2666
spec 11604 1 11605
spec 11595 5 11606
mp 1251 11607 11550
imp 685 771
spec 271 5 2666
spec 11609 1 11610
mp 215 11611 2666
mp 269 11608 11612
mp 11579 11593 11613
mp 8596 8597 11614
intro 11615
dne 11616
intro 11617
intro 11618
gen 11619
gen 11620
gen 11621
mp 1388 11574 11622
intro 11623
= 25 183
imp 11625 89
all 11626
imp 11627 89
= 128 296
imp 11629 89
all 11630
imp 11631 89
imp 7303 136
imp 11632 11633
= 143 17
imp 11635 89
all 11636
imp 11637 89
imp 123 892
imp 11638 11639
all 11640
spec 140 5 2666
spec 11641 6 11642
spec 11634 1 11643
spec 117 5 2666
mp 11628 11644 11645
mp 201 11646 2666
+ 127 142
+ 11648 1
= 11649 17
imp 11650 89
all 11651
imp 11652 89
= 174 17
imp 11654 89
all 11655
imp 11656 89
= 11649 150
imp 11658 89
all 11659
imp 11660 89
+ 142 275
+ 11662 1
= 11663 148
imp 11664 89
all 11665
imp 11666 89
= 149 5
imp 11668 89
all 11669
imp 11670 89
= 11663 5
imp 11672 89
all 11673
imp 11674 89
imp 11671 11675
imp 11667 11676
+ 275 412
+ 11678 1
= 11679 17
imp 11680 89
all 11681
imp 11682 89
= 11679 5
imp 11684 89
all 11685
imp 11686 89
imp 123 11687
imp 11683 11688
all 11689
spec 140 1320 2666
spec 11690 25 11691
spec 11677 5 11692
= 143 142
imp 11694 89
all 11695
imp 11696 89
+ 142 5
= 11663 11698
imp 11699 89
all 11700
imp 11701 89
imp 2841 11702
imp 11697 11703
= 2647 275
imp 11705 89
all 11706
imp 11707 89
+ 275 17
+ 11709 1
= 11710 808
imp 11711 89
all 11712
imp 11713 89
imp 123 11714
imp 11708 11715
all 11716
= 2736 127
imp 11718 89
all 11719
imp 11720 89
+ 412 17
+ 11722 1
= 11723 150
imp 11724 89
all 11725
imp 11726 89
imp 123 11727
imp 11721 11728
all 11729
all 11730
spec 159 17 2666
spec 11731 17 11732
spec 11717 127 11733
spec 11704 1 11734
spec 107 17 2666
mp 7176 11735 11736
imp 207 2841
imp 6748 11738
spec 1315 127 2666
spec 11739 1 11740
+ 148 1321
= 1330 11742
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
imp 11749 6738
imp 6738 11749
imp 11751 89
imp 11750 11752
+ 11709 1478
= 1477 11754
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
imp 11761 6748
imp 6748 11761
imp 11763 89
imp 11762 11764
imp 11765 89
+ 1352 2290
= 7747 11767
imp 11768 89
all 11769
imp 11770 89
imp 11771 89
all 11772
imp 11773 89
= 1478 5
imp 11775 89
all 11776
imp 11777 89
imp 11774 11778
imp 11778 11774
imp 11780 89
imp 11779 11781
imp 11782 89
all 11783
spec 1367 127 2666
spec 11784 17 11785
spec 11766 1 11786
mp 11750 2666 2666
intro 11788
intro 11789
mp 11753 11787 11790
intro 11791
dne 11792
= 1 150
refl 25
law 11795
subst 11794 25 5 2666 11796
subst 7740 5 25 11797 2666
mp 11749 11793 11798
mp 6738 11741 11799
mp 207 11800 2666
mp 892 11737 11801
mp 11661 11693 11802
= 150 1
imp 11804 11671
spec 125 25 2666
spec 11805 5 11806
mp 120 11807 2666
mp 11657 11803 11808
intro 11809
imp 3875 89
imp 8611 11811
spec 204 17 2666
spec 11812 5 11813
mp 7299 11814 2666
= 3405 1
= 3405 128
refl 3403
law 11818
subst 11817 0 1 8916 11819
subst 11816 25 5 2666 11820
= 1 3405
subst 11822 3403 17 3409 11819
subst 3875 3403 5 11821 11823
mp 37 11815 11824
intro 11825
mp 207 11810 11826
mp 11653 2666 11827
intro 11828
gen 11829
mp 122 11647 11830
intro 11831
dne 11832
intro 11833
intro 11834
gen 11835
gen 11836
gen 11837
mp 1378 11624 11838
intro 11839
imp 10253 6738
spec 1230 17 2666
spec 11841 1 11842
+ 1352 1232
+ 3405 1234
= 11844 11845
imp 11846 89
all 11847
imp 11848 89
imp 11849 89
all 11850
imp 11851 89
+ 1320 1318
+ 3403 1321
= 11853 11854
imp 11855 89
all 11856
imp 11857 89
imp 11858 89
all 11859
imp 11860 89
= 1395 10090
imp 11862 89
all 11863
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
imp 11861 11868
+ 1317 1476
+ 1320 1478
= 11870 11871
imp 11872 89
all 11873
imp 11874 89
imp 11875 89
all 11876
imp 11877 89
imp 11878 7965
all 11879
+ 1317 2288
+ 1320 2290
= 11881 11882
imp 11883 89
all 11884
imp 11885 89
imp 11886 89
all 11887
imp 11888 89
= 10618 7542
imp 11890 89
all 11891
imp 11892 89
imp 11893 89
all 11894
imp 11895 89
imp 11889 11896
all 11897
all 11898
spec 1342 17 2666
spec 11899 1 11900
spec 11880 0 11901
spec 11869 5 11902
+ 142 127
+ 11904 1318
= 11905 1396
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
all 11910
imp 11911 89
= 1 3403
refl 4452
law 11914
subst 11913 4452 5 4454 11915
refl 8
law 11917
spec 11537 8 11548
mp 1360 11919 2666
subst 11536 8 8 11918 11920
subst 11912 5 4452 11916 11921
mp 11852 11903 11922
mp 9991 11843 11923
intro 11924
mp 1361 2666 11925
= 11844 1244
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
all 11931
imp 11932 89
+ 11904 1321
= 3042 11934
imp 11935 89
all 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
imp 11912 11941
spec 11546 8 11547
spec 11942 5 11943
+ 142 0
+ 11945 1321
= 3042 11946
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
imp 11868 11861
imp 7965 11878
all 11955
imp 11896 11889
all 11957
all 11958
spec 1347 17 2666
spec 11959 1 11960
spec 11956 0 11961
spec 11954 5 11962
spec 10254 1 10255
mp 1205 11964 2666
mp 9991 11963 11965
subst 11953 8 8 11918 11966
subst 11912 4452 5 4454 11967
mp 11933 11944 11968
intro 11969
mp 1362 11926 11970
intro 11971
gen 11972
gen 11973
gen 11974
mp 1368 11840 11975
intro 11976
= 1233 9984
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
all 11982
imp 11983 89
* 127 0
+ 17 11985
= 11986 1217
imp 11987 89
all 11988
imp 11989 89
spec 11982 0 2666
= 11012 7645
spec 11988 1 2666
= 11986 1
= 163 1
+ 0 163
= 1 11996
= 11996 1
+ 0 3553
spec 3 3553 2666
= 11996 2
refl 7645
law 12002
subst 12001 70 3553 6574 12003
subst 11998 11999 3553 12000 12004
subst 11997 7645 3553 12005 12003
subst 11995 3553 7645 12006 6574
subst 6571 70 5 2666 6576
subst 1276 70 7645 12007 12008
= 11986 25
mul0 17
law 12011
refl 11012
law 12013
subst 12010 10331 0 12012 12014
subst 11994 4452 5 4454 12015
subst 11994 5 7645 12009 12016
mp 11992 11993 12017
intro 12018
mp 11990 11991 12019
intro 12020
mp 11984 2666 12021
intro 12022
gen 12023
mp 1227 2666 12024
intro 12025
dne 12026
intro 12027
gen 12028
gen 12029
mp 1351 11977 12030
intro 12031
+ 127 275
+ 12033 1476
+ 11648 1478
= 12034 12035
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
all 12040
imp 12041 89
+ 142 412
+ 12043 2288
+ 11662 2290
= 12044 12045
imp 12046 89
all 12047
imp 12048 89
imp 12049 89
all 12050
imp 12051 89
+ 12033 6812
= 12053 12035
imp 12054 89
all 12055
imp 12056 89
spec 12050 5 2666
spec 12055 1 2666
= 12053 1
+ 17 1330
+ 127 8003
= 12062 1
+ 17 1331
+ 127 7530
= 12065 1
+ 5309 1320
+ 11648 1476
= 1 12068
= 12068 1
+ 1320 5309
+ 11648 413
= 12072 1
+ 5309 127
+ 17 12074
+ 413 1
+ 127 12076
+ 413 128
= 12077 12078
+ 142 8
+ 5 143
= 12080 12081
all 12082
spec 34 17 2666
spec 12083 5309 12084
spec 12079 127 12085
+ 127 5309
+ 17 12087
+ 142 413
+ 127 12089
= 12090 128
spec 8019 5309 8020
refl 12088
law 12093
subst 12091 12087 12074 12092 12094
+ 127 143
= 11649 12096
+ 11698 1
= 12098 12080
all 12099
spec 23 17 2666
spec 12100 127 12101
spec 12097 5309 12102
subst 12073 12088 12075 12095 12103
subst 12073 12075 12067 12086 12104
= 12068 11649
= 1478 8037
spec 66 275 2666
spec 12107 1 12108
refl 1322
law 12110
subst 12106 1321 5309 12109 12111
subst 12070 12071 12067 12105 12112
subst 12069 1322 12067 12113 12111
= 12065 128
= 7530 143
subst 12116 1321 5309 12109 8128
subst 8005 12087 12074 12092 12117
refl 12064
law 12119
subst 12115 1331 12074 12118 12120
subst 12066 12075 12067 12086 12121
subst 12066 12067 1322 12114 12122
= 12062 128
refl 12061
law 12125
subst 12124 1330 1331 2666 12126
subst 12063 12064 1322 12123 12127
+ 1674 1317
= 1 12062
+ 1674 142
+ 17 12131
+ 8010 1
+ 127 12133
+ 8010 128
= 12134 12135
spec 12083 1674 12084
spec 12136 142 12137
+ 142 1674
spec 8143 1674 8144
= 8003 2647
spec 12107 5 12108
refl 1330
law 12143
subst 12141 1318 1674 12142 12144
subst 8004 12139 12131 12140 12145
subst 12124 1330 12131 12146 12126
subst 12063 12132 12129 12138 12147
subst 12130 12061 12129 12148 12126
+ 1317 1674
+ 12033 8010
= 12151 1
+ 17 12139
+ 275 8010
+ 127 12154
= 12155 128
refl 12153
law 12157
subst 12156 12139 12131 12140 12158
+ 12033 1
+ 127 2647
= 12160 12161
spec 12100 142 12101
spec 12162 1674 12163
subst 12152 12153 12132 12159 12164
subst 12152 12132 12129 12138 12165
= 12053 12160
refl 1319
law 12168
subst 12167 1318 1674 12142 12169
subst 12060 12150 12129 12166 12170
subst 12060 12129 12061 12149 12171
subst 12060 12061 1322 12128 12172
mp 1323 12059 12173
intro 12174
mp 12057 12058 12175
intro 12176
mp 12052 2666 12177
intro 12178
gen 12179
mp 1334 2666 12180
intro 12181
dne 12182
mp 12042 2666 12183
intro 12184
gen 12185
mp 1337 2666 12186
intro 12187
dne 12188
intro 12189
gen 12190
gen 12191
gen 12192
gen 12193
mp 1348 12032 12194
intro 12195
= 8003 1479
imp 12197 89
all 12198
imp 12199 89
spec 10730 5 2666
spec 12198 1 2666
= 12061 12064
+ 1 8003
+ 1 7530
= 12204 12205
= 8003 7530
imp 12206 12207
+ 1 11062
= 12209 13
= 11062 5
imp 12210 12211
all 12212
spec 46 1330 2666
spec 12213 1331 12214
spec 12208 17 12215
= 1 12065
subst 12217 12064 12067 12122 12120
subst 12070 12067 12064 12218 12113
subst 12060 1322 12064 12219 2666
= 1 12053
subst 12221 1319 12129 12171 12169
subst 12063 12129 1319 12222 12148
subst 12063 1319 12064 12220 12223
mp 12203 12216 12224
mp 1332 12202 12225
intro 12226
mp 12200 12201 12227
intro 12228
mp 10732 2666 12229
intro 12230
gen 12231
mp 1325 2666 12232
intro 12233
dne 12234
mp 1486 2666 12235
intro 12236
gen 12237
mp 1328 2666 12238
intro 12239
dne 12240
intro 12241
gen 12242
gen 12243
gen 12244
gen 12245
mp 1343 12196 12246
intro 12247
+ 163 1
= 12249 17
imp 12250 89
all 12251
imp 12252 89
= 128 163
imp 12254 89
all 12255
imp 12256 89
= 143 161
imp 12258 89
all 12259
imp 12260 89
= 162 5
imp 12262 89
all 12263
imp 12264 89
imp 12265 892
imp 12261 12266
= 2647 17
imp 12268 89
all 12269
imp 12270 89
imp 123 2841
imp 12271 12272
all 12273
spec 140 17 2666
spec 12274 70 12275
spec 12267 5 12276
= 143 1232
imp 12278 89
all 12279
imp 12280 89
imp 250 12281
spec 672 17 2666
spec 12282 1 12283
spec 2685 1 2686
spec 112 1 2666
mp 112 12285 12286
subst 206 0 1 2666 2788
mp 206 2666 12288
intro 12289
mp 2683 12287 12290
mp 250 12284 12291
mp 12257 12277 12292
imp 11995 12265
spec 125 70 2666
spec 12294 5 12295
mp 1225 12296 2666
mp 12253 12293 12297
intro 12298
= 163 651
subst 12300 1 0 2666 6576
subst 11995 10331 0 12012 12301
subst 1276 70 0 12302 12008
mp 1079 2666 12303
intro 12304
mp 207 12299 12305
mp 132 2666 12306
intro 12307
gen 12308
mp 1227 2666 12309
intro 12310
dne 12311
intro 12312
intro 12313
gen 12314
gen 12315
mp 1316 12248 12316
intro 12317
= 12249 142
imp 12319 89
imp 1084 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
imp 826 12325
imp 12326 89
imp 10024 12327
imp 12328 89
imp 12329 89
all 12330
imp 9089 89
imp 771 12332
imp 12333 89
imp 12334 89
all 12335
imp 12336 89
imp 642 12337
imp 12338 89
imp 1102 12339
imp 12340 89
imp 12341 89
all 12342
imp 12343 89
spec 1110 17 2666
spec 12344 5 12345
= 1233 10007
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
all 12351
imp 12352 89
spec 12351 1 2666
+ 127 10331
= 11013 12355
spec 1303 0 2666
= 1216 1
+ 163 17
= 12359 1
+ 142 11985
= 1 12361
= 12361 1
= 12361 143
refl 12355
law 12365
subst 12364 10331 0 12012 12366
subst 12363 3405 127 10963 12367
subst 12362 12355 127 12368 12366
= 162 275
imp 12370 89
imp 1269 12371
imp 12372 89
imp 12373 89
all 12374
imp 12375 89
imp 716 12376
imp 12377 89
imp 10302 12378
imp 12379 89
imp 1776 7606
= 10044 275
imp 12382 89
all 12383
imp 12384 89
imp 12385 89
imp 1084 12386
imp 12387 89
imp 716 12388
imp 12389 89
imp 12381 12390
imp 12391 89
imp 12392 12319
imp 12380 12393
imp 1444 1079
+ 6805 1
= 12396 412
imp 12397 89
imp 2775 12398
imp 12399 89
imp 12400 89
all 12401
imp 12402 89
imp 1450 12403
imp 12404 89
imp 12395 12405
imp 12406 89
imp 1444 9076
= 1464 412
imp 12409 89
all 12410
imp 12411 89
imp 12412 89
imp 1269 12413
imp 12414 89
imp 1450 12415
imp 12416 89
imp 12408 12417
imp 12418 89
imp 12419 1271
imp 12407 12420
all 12421
= 1085 498
imp 12423 89
imp 1084 12424
imp 12425 89
imp 12426 89
all 12427
imp 12428 89
imp 826 12429
imp 12430 89
imp 1080 12431
imp 12432 89
= 1 412
imp 1078 12434
= 1114 498
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
imp 771 12440
imp 12441 89
imp 826 12442
imp 12443 89
imp 12435 12444
imp 12445 89
= 1064 412
imp 12446 12447
imp 12433 12448
all 12449
all 12450
spec 1299 127 2666
spec 12451 17 12452
spec 12422 1 12453
spec 12394 5 12454
mp 12329 12455 2666
mp 1511 12456 2666
subst 12360 127 12355 12369 12457
+ 3553 5
= 1 12359
= 12359 42
refl 1133
law 12462
subst 12461 70 3553 6574 12463
subst 12460 1133 12459 12464 12463
+ 5 3553
spec 4304 3553 4305
= 1216 25
refl 11013
law 12469
subst 12468 70 3553 6574 12470
subst 12358 12466 12459 12467 12471
subst 12358 12459 1133 12465 12472
subst 12358 1133 12355 12458 12473
mp 12356 12357 12474
intro 12475
mp 1305 12354 12476
intro 12477
mp 12353 2666 12478
intro 12479
gen 12480
mp 12331 12346 12481
intro 12482
dne 12483
intro 12484
gen 12485
gen 12486
gen 12487
mp 1312 12318 12488
intro 12489
+ 1260 1
= 12491 275
imp 12492 89
imp 1269 12493
imp 12494 89
imp 12495 89
all 12496
imp 12497 89
imp 716 12498
imp 12499 89
imp 2572 12500
imp 12501 89
imp 12392 1089
imp 12502 12503
imp 716 12504
imp 12419 1274
imp 12407 12506
imp 1450 12507
all 12508
imp 12447 89
imp 771 12510
imp 12511 89
imp 12446 12512
imp 12433 12513
imp 826 12514
all 12515
all 12516
spec 1293 127 2666
spec 12517 17 12518
spec 12509 5 12519
spec 12505 1 12520
mp 826 12521 7328
mp 1096 12522 2666
mp 1125 12523 2666
mp 1065 2666 2666
intro 12525
intro 12526
mp 1067 12524 12527
intro 12528
dne 12529
mp 1065 2666 12530
intro 12531
= 791 1
spec 3 1 2666
= 791 13
= 705 1
= 705 3553
subst 12537 17 0 2666 8851
subst 12536 1427 0 10965 12538
refl 1064
law 12540
subst 12535 69 0 12539 12541
subst 12533 2 1 12534 12542
subst 12533 1 127 10595 12543
mp 1065 2666 12544
intro 12545
mp 1827 12532 12546
intro 12547
dne 12548
intro 12549
intro 12550
gen 12551
gen 12552
gen 12553
gen 12554
mp 1300 12490 12555
intro 12556
mp 1093 2666 2666
intro 12558
intro 12559
mp 1095 2666 12560
intro 12561
dne 12562
mp 826 12563 2666
= 791 142
imp 12565 89
imp 1782 12566
imp 12567 89
+ 6967 1
= 12569 412
imp 12570 89
imp 2775 12571
imp 12572 89
imp 1777 89
imp 3875 12574
= 8839 275
imp 12576 89
imp 844 12577
imp 12578 89
+ 6967 17
= 12580 412
imp 12581 89
imp 10629 12582
imp 12583 89
imp 10393 10441
imp 12584 12585
= 274 498
imp 12587 89
all 12588
imp 12589 89
* 412 275
+ 12591 127
= 12592 498
imp 12593 89
imp 12590 12594
imp 12595 89
= 275 5
imp 12597 11811
imp 12598 89
imp 10413 12599
imp 12596 12600
all 12601
* 498 412
+ 12603 17
= 12604 550
imp 12605 89
imp 10423 12606
imp 12607 89
= 412 5
imp 12609 1277
imp 12610 89
imp 10438 12611
imp 12608 12612
all 12613
all 12614
spec 10469 127 10485
spec 12615 5 12616
spec 12602 1 12617
spec 12586 17 12618
mp 12579 12619 2666
mp 10368 12620 2666
mp 1777 2666 2666
intro 12622
intro 12623
mp 12575 12621 12624
intro 12625
dne 12626
subst 12573 5 17 12627 2666
intro 12628
mp 10368 12629 10501
mp 1265 2666 12630
intro 12631
gen 12632
mp 10361 2666 12633
intro 12634
dne 12635
intro 12636
mp 10362 12637 10515
intro 12638
mp 1782 12639 10523
intro 12640
mp 716 10535 2666
mp 10365 12641 12642
intro 12643
mp 1086 2666 2666
intro 12645
intro 12646
mp 1088 2666 12647
intro 12648
dne 12649
mp 1086 12644 12650
intro 12651
mp 1084 2666 2666
intro 12653
intro 12654
mp 1088 2666 12655
intro 12656
dne 12657
mp 1084 12652 12658
intro 12659
mp 1089 12660 2666
mp 12568 2666 12661
intro 12662
gen 12663
mp 1091 12564 12664
intro 12665
dne 12666
intro 12667
intro 12668
intro 12669
gen 12670
gen 12671
gen 12672
gen 12673
mp 1294 12557 12674
intro 12675
= 275 208
imp 12677 89
all 12678
spec 251 142 2666
spec 9950 142 9951
mp 9944 12681 9956
intro 10499
intro 12683
mp 1264 2666 12684
intro 12685
dne 12686
mp 1259 12682 12687
mp 1450 12680 12688
= 142 17
imp 1275 89
imp 12690 12691
imp 12692 89
= 274 6
imp 12694 89
all 12695
imp 12696 89
* 208 142
+ 12698 127
= 12699 412
imp 12700 89
imp 12697 12701
imp 12702 89
* 208 17
+ 12704 5
= 12705 412
imp 12706 89
imp 188 12707
imp 12708 89
= 128 275
imp 12710 89
all 12711
imp 12712 89
= 2647 127
imp 12714 89
all 12715
imp 12716 89
spec 4113 17 4114
= 436 183
imp 12719 89
all 12720
imp 12721 89
* 6 127
+ 12723 17
= 12724 498
+ 58 142
= 12726 498
imp 12727 720
imp 12725 12728
imp 12722 12729
= 274 296
imp 12731 89
all 12732
imp 12733 89
* 183 5
+ 12735 127
= 12736 550
* 183 1
+ 12738 275
= 12739 550
imp 12740 219
imp 12737 12741
imp 12734 12742
all 12743
= 2008 273
imp 12745 89
all 12746
imp 12747 89
+ 1970 142
= 12749 978
= 302 978
imp 12751 219
imp 12750 12752
imp 12748 12753
all 12754
all 12755
= 282 2796
= 285 2796
imp 12758 219
imp 12757 12759
imp 280 12760
all 12761
all 12762
all 12763
= 282 2989
= 285 2989
imp 12766 219
imp 12765 12767
imp 280 12768
all 12769
all 12770
all 12771
all 12772
spec 294 412 2666
spec 12773 1 12774
spec 12764 5 12775
spec 12756 127 12776
spec 12744 17 12777
spec 12730 142 12778
mp 188 12779 2666
mp 12706 12780 2666
mp 12700 12781 2666
mp 12717 12718 12782
= 2008 183
imp 12784 89
all 12785
imp 12786 89
* 6 275
+ 12788 142
= 12789 498
+ 58 17
= 12791 498
imp 12792 4111
imp 12790 12793
imp 12787 12794
= 2547 296
imp 12796 89
all 12797
imp 12798 89
+ 12735 275
= 12800 550
+ 12738 127
= 12802 550
imp 12803 219
imp 12801 12804
imp 12799 12805
all 12806
= 3100 273
imp 12808 89
all 12809
imp 12810 89
+ 1970 412
= 12812 978
imp 12813 12752
imp 12811 12814
all 12815
all 12816
spec 12764 127 12775
spec 12817 5 12818
spec 12807 142 12819
spec 12795 17 12820
mp 12697 12821 2666
mp 12700 12822 2666
mp 12706 12823 2666
mp 12713 12783 12824
mp 12690 2666 12825
+ 12698 5
= 12699 12827
= 8018 42
imp 12829 12690
= 8142 13
imp 12831 12597
all 12832
spec 46 127 2666
spec 12833 5 12834
spec 12830 12698 12835
= 12789 1
= 498 1
= 12724 12791
refl 142
law 12840
subst 9076 142 17 12825 12841
refl 12705
law 12843
subst 12839 17 142 12842 12844
= 1 12724
subst 12846 12705 412 2666 12844
subst 12838 12705 12827 12845 12847
subst 12837 412 12827 12848 2666
mp 12828 12836 12849
mp 1275 12826 12850
intro 12851
intro 12852
mp 12706 2666 2666
intro 12854
intro 12855
mp 12708 2666 12856
intro 12857
dne 12858
mp 12706 12853 12859
intro 12860
mp 188 2666 2666
intro 12862
intro 12863
mp 12708 2666 12864
intro 12865
dne 12866
mp 188 12861 12867
intro 12868
+ 597 17
= 12870 498
imp 12871 89
imp 7303 12872
imp 12873 89
subst 12874 275 208 2666 2666
mp 12709 12869 12875
intro 12876
mp 12700 2666 2666
intro 12878
intro 12879
mp 12702 2666 12880
intro 12881
dne 12882
mp 12700 12877 12883
intro 12884
mp 12697 2666 2666
intro 12886
intro 12887
mp 12702 2666 12888
intro 12889
dne 12890
mp 12697 12885 12891
intro 12892
= 2008 5
imp 12894 89
all 12895
imp 12896 89
+ 5309 142
= 12898 498
imp 12899 89
imp 12897 12900
imp 12901 89
subst 12902 275 208 2666 2666
mp 12703 12893 12903
mp 12693 2666 12904
intro 12905
gen 12906
mp 12679 12689 12907
intro 12908
dne 12909
intro 12910
intro 12911
gen 12912
gen 12913
gen 12914
gen 12915
gen 12916
gen 12917
mp 1287 12676 12918
intro 12919
spec 7536 1 2666
= 1235 1233
spec 7524 5 2666
+ 142 6805
= 1 12924
refl 1233
law 12926
subst 12925 1233 1235 2666 12927
mp 12922 12923 12928
intro 12929
mp 7526 12921 12930
intro 12931
mp 7538 2666 12932
intro 12933
gen 12934
mp 1238 2666 12935
intro 12936
dne 12937
mp 7529 2666 12938
intro 12939
gen 12940
mp 1241 2666 12941
intro 12942
dne 12943
intro 12944
gen 12945
gen 12946
gen 12947
mp 1255 12920 12948
intro 12949
+ 127 161
= 1234 12951
imp 12952 89
all 12953
imp 12954 89
= 1234 161
imp 12956 89
all 12957
imp 12958 89
= 1321 11698
imp 12960 89
all 12961
imp 12962 89
= 1321 142
imp 12964 89
all 12965
imp 12966 89
imp 12963 12967
imp 6748 12968
= 1478 18
imp 12970 89
all 12971
imp 12972 89
= 1478 17
imp 12974 89
all 12975
imp 12976 89
imp 12973 12977
imp 11778 12978
all 12979
spec 1214 127 2666
spec 12980 17 12981
spec 12969 163 12982
= 163 163
spec 12957 5 2666
refl 163
law 12986
mp 12984 12985 12987
intro 12988
mp 12959 12983 12989
= 651 1216
spec 12953 1 2666
= 1232 1
= 1 12951
refl 1216
law 12995
subst 12994 1216 1217 2666 12996
+ 0 1232
= 1 12998
= 12998 1
+ 0 597
spec 3 597 2666
= 12998 2
refl 1217
law 13004
subst 13003 651 597 7097 13005
subst 13000 13001 597 13002 13006
subst 12999 1217 597 13007 13005
subst 12993 597 1217 13008 7097
subst 12993 1217 1216 12997 13009
mp 12991 12992 13010
intro 13011
mp 12955 12990 13012
mp 1746 2666 13013
intro 13014
gen 13015
mp 1220 2666 13016
intro 13017
dne 13018
mp 655 2666 13019
intro 13020
gen 13021
mp 1223 2666 13022
intro 13023
dne 13024
intro 13025
gen 13026
gen 13027
mp 1231 12950 13028
intro 13029
= 651 11556
imp 13031 89
all 13032
imp 13033 89
= 1234 18
imp 13035 89
all 13036
imp 13037 89
imp 13038 6738
imp 8661 13039
= 1321 18
imp 13041 89
all 13042
imp 13043 89
imp 13044 6748
imp 6744 13045
all 13046
spec 1209 17 2666
spec 13047 1 13048
spec 13040 5 13049
mp 1205 13050 2666
subst 6738 8 13 4306 2666
mp 13034 13051 13052
intro 13053
intro 13054
gen 13055
gen 13056
gen 13057
mp 1215 13030 13058
intro 13059
= 1234 1352
imp 13061 89
all 13062
+ 11904 1
= 13064 142
imp 13065 89
all 13066
imp 13067 89
refl 17
law 13069
subst 1112 17 0 2666 13070
spec 102 142 2666
subst 11778 0 17 13071 13072
intro 13073
= 128 0
imp 13075 89
all 13076
imp 13077 89
spec 1196 17 2666
+ 0 142
= 11649 13080
imp 13081 89
all 13082
imp 13083 89
+ 0 5
= 12098 13085
imp 13086 89
all 13087
imp 13088 89
= 143 0
imp 13090 89
all 13091
imp 13092 89
imp 13089 13093
= 5158 18
imp 13095 89
all 13096
imp 13097 89
imp 13098 12271
all 13099
spec 181 17 2666
spec 13100 0 13101
spec 13094 127 13102
= 13064 13080
imp 13104 89
all 13105
imp 13106 89
= 11649 11904
imp 13108 89
all 13109
imp 13110 89
+ 275 142
= 11663 13112
imp 13113 89
all 13114
imp 13115 89
+ 13112 1
= 13117 5
imp 13118 89
all 13119
imp 13120 89
imp 13121 11675
imp 13116 13122
+ 0 127
spec 11690 1352 11691
spec 13123 13124 13125
= 1320 1352
= 11648 1
imp 13128 11675
spec 125 1320 2666
spec 13129 1352 13130
= 1 11904
spec 8019 17 8020
refl 1352
law 13134
subst 13132 1352 1320 13133 13135
mp 13127 13131 13136
mp 13111 13126 13137
= 143 13080
imp 13139 89
all 13140
imp 13141 89
= 13117 275
imp 13143 89
all 13144
imp 13145 89
imp 2841 13121
imp 13146 13147
+ 412 275
+ 13149 1
= 13150 17
imp 13151 89
all 13152
imp 13153 89
= 13150 5
imp 13155 89
all 13156
imp 13157 89
imp 123 13158
imp 13154 13159
all 13160
spec 140 1352 2666
spec 13161 127 13162
spec 13148 13124 13163
mp 13068 13164 2666
= 127 13124
imp 4046 2841
spec 125 127 2666
spec 13167 13124 13168
= 1 13080
spec 3 127 2666
refl 13124
law 13172
subst 13170 13124 127 13171 13173
mp 13166 13169 13174
mp 13142 13165 13175
mp 13107 13138 13176
mp 13084 13103 13177
mp 13078 13079 13178
mp 1078 13074 13179
intro 13180
= 10389 142
imp 13182 89
all 13183
imp 13184 89
= 13064 1318
imp 13186 89
all 13187
imp 13188 89
= 13117 6812
imp 13190 89
all 13191
imp 13192 89
+ 6812 1
= 13194 5
imp 13195 89
all 13196
imp 13197 89
imp 13198 13121
imp 13193 13199
spec 13161 1234 13162
spec 13200 127 13201
= 1352 1234
= 11904 1
imp 13204 13121
spec 125 1352 2666
spec 13205 1234 13206
= 1 1318
refl 1234
law 13209
subst 13208 1234 1352 2666 13210
mp 13203 13207 13211
mp 13189 13202 13212
= 12396 142
imp 13214 89
all 13215
imp 13216 89
= 10389 6805
imp 13218 89
all 13219
imp 13220 89
= 13194 10403
imp 13222 89
all 13223
imp 13224 89
+ 10403 1
= 13226 5
imp 13227 89
all 13228
imp 13229 89
imp 13230 13198
imp 13225 13231
+ 7999 1
= 13233 17
imp 13234 89
all 13235
imp 13236 89
= 13233 5
imp 13238 89
all 13239
imp 13240 89
imp 123 13241
imp 13237 13242
all 13243
spec 140 1234 2666
spec 13244 1232 13245
spec 13232 127 13246
= 2736 412
imp 13248 89
all 13249
imp 13250 89
= 13194 1476
imp 13252 89
all 13253
imp 13254 89
imp 123 13255
imp 13251 13256
= 2752 498
imp 13258 89
all 13259
imp 13260 89
+ 8174 1
= 13262 2288
imp 13263 89
all 13264
imp 13265 89
imp 123 13266
imp 13261 13267
all 13268
= 3302 127
imp 13270 89
all 13271
imp 13272 89
+ 11066 1
= 13274 163
imp 13275 89
all 13276
imp 13277 89
imp 123 13278
imp 13273 13279
all 13280
all 13281
spec 172 142 2666
spec 13282 142 13283
spec 13269 1 13284
spec 13257 5 13285
spec 107 142 2666
mp 11708 13286 13287
imp 685 677
spec 221 5 2666
spec 13289 1 13290
mp 215 13291 2666
mp 219 13288 13292
mp 13221 13247 13293
= 1232 127
= 6805 1
imp 13296 13230
spec 125 1232 2666
spec 13297 127 13298
mp 13295 13299 2666
mp 13217 13294 13300
mp 13185 13213 13301
mp 13068 13181 13302
mp 8665 2666 13303
intro 13304
= 1478 142
imp 13306 89
all 13307
imp 13308 89
spec 13307 1 2666
= 7522 11904
+ 1 1476
= 13312 8018
= 1476 142
imp 13313 13314
+ 1 8174
= 13316 13
= 8174 5
imp 13317 13318
all 13319
spec 46 1321 2666
spec 13320 127 13321
spec 13315 142 13322
= 1477 1
+ 6805 1321
+ 10403 1476
= 13326 1
* 275 25
* 412 150
= 13329 1
= 13329 1478
refl 13328
law 13332
subst 13331 25 5 2666 13333
subst 13330 1318 11904 2666 13334
= 1 13329
* 412 128
+ 10403 1478
= 13337 13338
* 498 8
+ 2288 2290
= 13340 13341
all 13342
spec 74 275 2666
spec 13343 17 13344
spec 13339 1 13345
subst 13336 13328 13325 13346 13333
subst 13327 13328 11904 13335 13347
= 1477 13312
= 1 10403
refl 6805
law 13351
subst 13350 6805 142 2666 13352
refl 7522
law 13354
subst 13349 142 6805 13353 13355
subst 13324 13325 11904 13348 13356
mp 13311 13323 13357
mp 8662 13310 13358
intro 13359
mp 13309 2666 13360
intro 13361
gen 13362
mp 122 2666 13363
intro 13364
dne 13365
mp 8665 2666 13366
intro 13367
mp 215 13305 13368
intro 13369
dne 13370
mp 8665 2666 13371
intro 13372
gen 13373
mp 13063 2666 13374
intro 13375
dne 13376
mp 8661 2666 13377
intro 13378
gen 13379
mp 654 2666 13380
intro 13381
dne 13382
intro 13383
intro 13384
gen 13385
gen 13386
gen 13387
mp 1210 13060 13388
intro 13389
spec 228 0 4218
mp 1195 13391 2666
mp 112 13392 12286
intro 13393
gen 13394
mp 1197 13390 13395
intro 13396
spec 5059 1 2666
subst 1131 5 1178 2666 2693
subst 4393 1178 5 13399 4412
mp 1183 13398 13400
intro 13401
mp 5061 2666 13402
intro 13403
gen 13404
mp 1181 2666 13405
intro 13406
dne 13407
intro 13408
mp 1187 2666 13409
spec 9145 1 2666
subst 9582 1161 5 2666 4410
subst 1276 1161 1178 4412 13412
mp 1179 13411 13413
intro 13414
mp 9147 2666 13415
intro 13416
gen 13417
mp 1185 2666 13418
intro 13419
dne 13420
intro 13421
mp 1188 13410 13422
intro 13423
gen 13424
mp 1192 13397 13425
intro 13426
spec 664 51 7288
mp 1170 2666 2666
intro 13429
intro 13430
mp 1172 2666 13431
intro 13432
dne 13433
mp 1156 13434 4844
mp 1160 2666 2666
intro 13436
intro 13437
mp 1168 13435 13438
intro 13439
dne 13440
mp 1160 13428 13441
mp 4217 4219 13442
mp 250 13443 12291
intro 13444
intro 13445
gen 13446
gen 13447
mp 1177 13427 13448
intro 13449
= 1064 142
imp 13451 89
imp 771 13452
imp 13453 89
imp 13454 89
all 13455
imp 13456 89
imp 13457 89
all 13458
imp 13459 89
imp 250 13460
spec 1076 5 2666
spec 13461 1 13462
mp 250 13463 12291
imp 1125 89
all 13465
imp 13466 89
imp 12392 89
all 13468
imp 13469 89
spec 13468 1 2666
imp 1089 12392
imp 1274 12419
all 13473
imp 12512 12446
all 13475
all 13476
spec 1129 127 2666
spec 13477 17 13478
spec 13474 5 13479
spec 13472 1 13480
mp 1068 13481 2666
mp 1125 13471 13482
intro 13483
mp 13470 2666 13484
intro 13485
gen 13486
mp 1070 2666 13487
intro 13488
dne 13489
mp 13467 2666 13490
intro 13491
gen 13492
mp 1073 13464 13493
intro 13494
dne 13495
mp 1147 2666 13496
intro 13497
= 5 5
imp 206 13499
+ 59 17
= 13501 17
imp 13502 89
all 13503
imp 13504 89
imp 13505 89
imp 201 13506
imp 13507 89
imp 250 13508
imp 13509 89
imp 13500 13510
imp 13511 89
spec 1145 5 2666
intro 2693
mp 13500 2666 13514
spec 9691 1 9692
mp 250 13516 2666
mp 2682 13517 8916
intro 13518
dne 13519
intro 13520
mp 13509 13515 13521
intro 13522
mp 13512 13513 13523
intro 13524
mp 1147 2666 13525
intro 13526
mp 207 13498 13527
intro 13528
dne 13529
gen 13530
gen 13531
mp 1149 13450 13532
intro 13533
spec 9691 17 9692
= 246 183
imp 13536 89
all 13537
imp 13538 89
imp 201 250
imp 13539 13540
spec 4819 208 4820
spec 13541 17 13542
spec 9953 1 9954
mp 112 13544 12286
mp 468 13543 13545
mp 1067 2666 7332
intro 13547
dne 13548
mp 771 13546 13549
mp 826 13535 13550
mp 7316 13551 13071
intro 13552
dne 13553
intro 13554
mp 1113 2666 13555
mp 771 2666 13549
spec 1116 5 2666
mp 1067 2666 12527
intro 13559
dne 13560
mp 1065 13558 13561
intro 13562
mp 1118 13557 13563
intro 13564
intro 13565
mp 1122 13556 13566
intro 13567
intro 13568
gen 13569
gen 13570
gen 13571
gen 13572
mp 1130 13534 13573
intro 13574
imp 12331 89
imp 1274 89
all 13577
imp 13578 89
imp 716 13579
imp 13580 89
imp 10043 13581
imp 13582 89
imp 13583 89
all 13584
imp 13585 89
spec 13584 5 2666
imp 1089 12502
imp 1274 12407
all 13589
imp 12512 12433
all 13591
all 13592
spec 1100 127 2666
spec 13593 17 13594
spec 13590 5 13595
spec 13588 1 13596
mp 1068 13597 2666
mp 1096 13587 13598
intro 13599
mp 13586 2666 13600
intro 13601
gen 13602
mp 1070 2666 13603
intro 13604
dne 13605
mp 13576 2666 13606
intro 13607
gen 13608
mp 1073 13464 13609
intro 13610
dne 13611
mp 1109 2666 13612
intro 13613
imp 206 10275
+ 10327 1
= 13616 17
imp 13617 89
imp 269 13618
imp 13619 89
imp 13620 89
all 13621
imp 13622 89
imp 250 13623
imp 13624 89
imp 13615 13625
imp 13626 89
spec 1107 0 2666
mp 13615 2666 10324
mp 13624 13629 13521
intro 13630
mp 13627 13628 13631
intro 13632
mp 1109 2666 13633
intro 13634
mp 207 13614 13635
intro 13636
dne 13637
gen 13638
gen 13639
mp 1111 13575 13640
intro 13641
mp 1080 2666 13555
spec 1090 1 2666
mp 1068 13644 2666
intro 13645
intro 13646
mp 1093 13643 13647
intro 13648
intro 13649
gen 13650
gen 13651
gen 13652
gen 13653
mp 1101 13642 13654
intro 13655
spec 251 1 2666
mp 250 13657 2666
imp 12325 89
all 13659
imp 13660 89
imp 12337 89
all 13662
imp 13663 89
subst 1131 5 208 2666 2693
= 7 183
imp 13666 89
all 13667
imp 13668 89
+ 12738 5
= 13670 142
imp 13671 89
all 13672
imp 13673 89
imp 13674 89
imp 13669 13675
imp 13676 89
imp 13677 89
all 13678
spec 480 1 2666
spec 479 17 13680
+ 1970 1
= 13682 275
imp 13683 89
imp 5345 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
= 7 276
imp 13693 89
all 13694
imp 13695 89
+ 281 1
= 13697 412
imp 13698 89
imp 13696 13699
imp 13700 89
imp 13701 89
all 13702
imp 13703 89
imp 13704 89
all 13705
imp 13706 89
spec 13705 1 2666
imp 300 13672
imp 13709 89
spec 13687 5 2666
mp 300 2666 2666
mp 13671 13712 2666
intro 13713
mp 13710 13711 13714
intro 13715
mp 13689 13708 13716
intro 13717
mp 13707 2666 13718
intro 13719
gen 13720
mp 13673 2666 13721
intro 13722
dne 13723
intro 13724
mp 13674 2666 2666
intro 13726
intro 13727
mp 13676 2666 13728
intro 13729
dne 13730
mp 13674 13725 13731
intro 13732
mp 13669 2666 2666
intro 13734
intro 13735
mp 13676 2666 13736
intro 13737
dne 13738
mp 13669 13733 13739
intro 13740
mp 13677 13741 2666
mp 13692 2666 13742
intro 13743
gen 13744
mp 13679 13681 13745
intro 13746
dne 13747
subst 13664 208 5 13665 13748
mp 13661 2666 13749
intro 13750
gen 13751
mp 211 13658 13752
intro 13753
dne 13754
intro 13755
gen 13756
gen 13757
mp 1077 13656 13758
intro 13759
imp 545 250
all 13761
imp 1060 13762
all 13763
imp 460 250
all 13765
ind 1060
imp 411 514
all 13768
all 13769
imp 13770 449
imp 13771 89
imp 13772 89
imp 407 13773
imp 13774 89
imp 13775 89
all 13776
imp 13777 89
imp 13778 89
all 13779
imp 13780 89
imp 13781 461
spec 463 5 2666
spec 13782 1 13783
mp 460 13784 2666
subst 1151 1 51 13785 3918
spec 107 51 2666
subst 250 51 1 13786 13787
intro 13788
gen 13789
mp 13766 13767 13790
imp 2051 4563
all 13792
all 13793
imp 13794 2254
imp 13795 89
imp 13796 89
imp 407 13797
imp 13798 89
imp 13799 89
all 13800
imp 13801 89
imp 13802 89
all 13803
imp 13804 89
= 5 5143
imp 13806 89
imp 13805 13807
imp 13808 89
imp 13809 89
all 13810
imp 13811 89
imp 8358 13812
imp 8406 534
imp 13814 89
imp 13815 89
imp 407 13816
imp 13817 89
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
all 13822
imp 13823 89
* 5 2796
s 13825
+ 13826 1
= 13827 418
imp 13828 89
all 13829
imp 13830 89
+ 423 13825
= 142 13832
imp 13833 89
all 13834
imp 13835 89
imp 13836 89
imp 13831 13837
imp 13838 89
imp 342 13839
imp 549 13840
all 13841
all 13842
imp 13843 585
imp 13844 89
imp 13845 89
imp 407 13846
imp 13847 89
imp 13848 89
all 13849
imp 13850 89
imp 13851 89
all 13852
imp 13853 89
= 5 5309
imp 13855 89
imp 13854 13856
imp 13857 89
imp 13858 89
all 13859
imp 13860 89
imp 13824 13861
all 13862
spec 607 17 2666
spec 13863 5 13864
spec 13813 1 13865
mp 545 13866 2666
mp 598 2666 2666
intro 13868
intro 13869
mp 600 2666 13870
intro 13871
dne 13872
subst 1131 5 597 13873 2693
spec 649 1 2666
spec 648 127 13875
imp 13805 250
spec 13877 1 2666
mp 596 2666 2666
intro 13879
intro 13880
mp 600 2666 13881
intro 13882
dne 13883
mp 596 13878 13884
mp 250 13876 13885
mp 716 13886 2666
subst 250 597 5 13874 13887
mp 642 2666 13888
intro 13889
gen 13890
mp 603 13867 13891
intro 13892
dne 13893
intro 13894
gen 13895
intro 13896
gen 13897
mp 13764 13791 13898
intro 13899
gen 13900
mp 1063 13760 13901
intro 13902
s 6651
+ 13904 1
= 13905 2329
imp 13906 89
all 13907
imp 13908 89
+ 2334 6651
= 17 13910
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
imp 13909 13915
imp 13916 89
imp 13917 89
imp 8347 13918
imp 13919 89
imp 13920 89
imp 407 13921
imp 13922 89
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
all 13927
imp 13928 89
imp 2141 4563
all 13930
all 13931
s 6763
+ 13933 1
= 13934 2147
imp 13935 89
all 13936
imp 13937 89
+ 2152 6763
= 17 13939
imp 13940 89
all 13941
imp 13942 89
imp 13943 89
imp 13938 13944
imp 13945 89
imp 13946 89
imp 13932 13947
imp 13948 89
imp 13949 89
imp 407 13950
imp 13951 89
imp 13952 89
all 13953
imp 13954 89
imp 13955 89
all 13956
imp 13957 89
= 7 729
imp 13959 89
all 13960
imp 13961 89
* 1 729
+ 13963 5
= 412 13964
imp 13965 89
all 13966
imp 13967 89
imp 13968 89
imp 13962 13969
imp 13970 89
imp 13971 342
imp 2141 13972
all 13973
all 13974
imp 13975 89
imp 13946 13976
imp 13977 89
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
all 13982
imp 859 342
imp 4682 13984
all 13985
all 13986
imp 13987 89
imp 6171 13988
imp 13989 89
imp 13990 89
all 13991
imp 13992 89
imp 13993 89
all 13994
imp 13995 89
= 978 947
imp 13997 89
all 13998
imp 13999 89
imp 14000 89
imp 945 14001
imp 14002 89
imp 14003 342
imp 939 14004
all 14005
all 14006
imp 14007 89
imp 935 14008
imp 14009 89
imp 14010 89
all 14011
imp 14012 89
imp 14013 89
all 14014
imp 14015 89
all 14016
all 14017
spec 970 5 2666
spec 14018 1 14019
spec 968 296 14020
spec 13996 1859 14021
imp 4682 13840
all 14023
all 14024
* 412 550
s 14026
+ 14027 1
= 14028 4688
imp 14029 89
all 14030
imp 14031 89
+ 4693 14026
= 17 14033
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
imp 14032 14038
imp 14039 89
imp 14040 89
imp 14025 14041
imp 14042 89
imp 14043 89
imp 407 14044
imp 14045 89
imp 14046 89
all 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
* 5 2989
s 14053
+ 14054 1
= 14055 418
imp 14056 89
all 14057
imp 14058 89
+ 423 14053
= 142 14060
imp 14061 89
all 14062
imp 14063 89
imp 14064 89
imp 14059 14065
imp 14066 89
imp 342 14067
imp 4884 14068
all 14069
all 14070
* 498 978
s 14072
+ 14073 1
= 14074 4889
imp 14075 89
all 14076
imp 14077 89
+ 4894 14072
= 17 14079
imp 14080 89
all 14081
imp 14082 89
imp 14083 89
imp 14078 14084
imp 14085 89
imp 14086 89
imp 14071 14087
imp 14088 89
imp 14089 89
imp 407 14090
imp 14091 89
imp 14092 89
all 14093
imp 14094 89
imp 14095 89
all 14096
imp 14097 89
= 127 400
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
imp 398 14103
imp 14104 89
= 275 335
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
imp 333 14110
imp 14111 89
= 275 13832
imp 14113 89
all 14114
imp 14115 89
imp 14116 89
imp 13831 14117
imp 14118 89
imp 14112 14119
imp 4682 14120
all 14121
all 14122
= 127 14033
imp 14124 89
all 14125
imp 14126 89
imp 14127 89
imp 14032 14128
imp 14129 89
imp 14130 89
imp 14123 14131
imp 14132 89
imp 14133 89
imp 14105 14134
imp 14135 89
imp 14136 89
all 14137
imp 14138 89
spec 14096 5 2666
spec 14137 1 2666
s 5083
= 392 14142
imp 14143 89
all 14144
imp 14145 89
* 1 14142
+ 14147 51
= 142 14148
imp 14149 89
all 14150
imp 14151 89
imp 14152 89
imp 14146 14153
imp 14154 89
= 246 493
imp 14156 89
all 14157
imp 14158 89
= 246 2020
imp 14160 89
all 14161
imp 14162 89
s 5086
= 7 14164
imp 14165 89
all 14166
imp 14167 89
* 1 14164
+ 14169 5
= 275 14170
imp 14171 89
all 14172
imp 14173 89
imp 14174 89
imp 14168 14175
imp 14176 89
s 3479
= 7 14178
imp 14179 89
all 14180
imp 14181 89
* 1 14178
+ 14183 5
= 127 14184
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
imp 14182 14189
imp 14190 89
imp 14177 14191
imp 14163 14192
spec 13974 0 2666
spec 14193 51 14194
spec 468 275 2666
mp 14159 14195 14196
mp 14155 14197 2666
mp 407 2666 14198
= 5 498
imp 14200 89
* 416 275
s 14202
= 4550 14203
imp 14204 89
all 14205
imp 14206 89
* 1 14203
+ 14208 4548
= 412 14209
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
imp 14207 14214
imp 14215 89
+ 416 1
= 14217 2137
imp 14218 89
all 14219
imp 14220 89
+ 2858 1
= 14222 2997
imp 14223 89
all 14224
imp 14225 89
* 2858 412
s 14227
= 7 14228
imp 14229 89
all 14230
imp 14231 89
* 1 14228
+ 14233 5
= 498 14234
imp 14235 89
all 14236
imp 14237 89
imp 14238 89
imp 14232 14239
imp 14240 89
* 2858 142
s 14242
= 7 14243
imp 14244 89
all 14245
imp 14246 89
* 1 14243
+ 14248 5
= 275 14249
imp 14250 89
all 14251
imp 14252 89
imp 14253 89
imp 14247 14254
imp 14255 89
imp 14241 14256
imp 14226 14257
imp 954 13971
imp 4884 14259
all 14260
spec 14261 6 2666
spec 14258 11125 14262
= 14222 6
imp 14264 89
all 14265
imp 14266 89
imp 7303 14267
spec 190 6 2666
spec 14268 498 14269
mp 2051 14270 2666
mp 14221 14263 14271
* 296 412
s 14273
= 7 14274
imp 14275 89
all 14276
imp 14277 89
* 1 14274
+ 14279 5
= 498 14280
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
imp 14278 14285
imp 14286 89
= 13827 14228
imp 14288 89
all 14289
imp 14290 89
+ 14233 13825
= 498 14292
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
imp 14291 14297
imp 14298 89
imp 14287 14299
imp 10449 14300
* 416 498
s 14302
= 14055 14303
imp 14304 89
all 14305
imp 14306 89
* 1 14303
+ 14308 14053
= 550 14309
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
imp 14307 14314
imp 14315 89
imp 954 14316
imp 2800 14317
all 14318
spec 14319 5 2666
spec 14301 1 14320
mp 2051 14321 2666
all 14261
imp 4944 988
all 14324
all 14325
= 436 2997
imp 14327 89
all 14328
imp 14329 89
imp 383 14287
imp 14330 14331
imp 14326 14332
* 183 978
s 14334
= 7 14335
imp 14336 89
all 14337
imp 14338 89
* 1 14335
+ 14340 5
= 2796 14341
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
imp 14339 14346
imp 14347 89
imp 14348 954
imp 4988 14349
all 14350
all 14351
imp 13971 954
imp 4884 14353
imp 14352 14354
all 14355
* 183 2796
s 14357
= 7 14358
imp 14359 89
all 14360
imp 14361 89
* 1 14358
+ 14363 5
= 2989 14364
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
imp 14362 14369
imp 14370 89
imp 14371 987
imp 844 14372
all 14373
all 14374
imp 859 987
imp 995 14376
imp 14375 14377
all 14378
all 14379
* 183 2989
s 14381
= 7 14382
imp 14383 89
all 14384
imp 14385 89
* 1 14382
+ 14387 5
= 3166 14388
imp 14389 89
all 14390
imp 14391 89
imp 14392 89
imp 14386 14393
imp 14394 89
= 2796 852
imp 14396 89
all 14397
imp 14398 89
imp 14399 89
imp 850 14400
imp 14401 89
imp 14395 14402
imp 844 14403
all 14404
all 14405
= 550 900
imp 14407 89
all 14408
imp 14409 89
imp 14410 89
imp 898 14411
imp 14412 89
imp 14413 14348
imp 995 14414
imp 14406 14415
all 14416
all 14417
all 14418
* 183 3166
s 14420
= 7 14421
imp 14422 89
all 14423
imp 14424 89
v n13
* 1 14421
+ 14427 5
= 14426 14428
imp 14429 89
all 14430
imp 14431 89
imp 14432 89
imp 14425 14433
imp 14434 89
imp 14435 859
imp 844 14436
all 14437
all 14438
imp 1002 14371
imp 995 14440
imp 14439 14441
all 14442
all 14443
all 14444
all 14445
v n14
= 14447 980
imp 14448 89
all 14449
imp 14450 89
imp 14451 89
imp 977 14452
imp 14453 89
imp 14454 859
imp 844 14455
all 14456
all 14457
= 3166 852
imp 14459 89
all 14460
imp 14461 89
imp 14462 89
imp 850 14463
imp 14464 89
imp 1002 14465
imp 995 14466
imp 14458 14467
all 14468
all 14469
all 14470
all 14471
all 14472
spec 1011 275 2666
spec 14473 142 14474
spec 14446 127 14475
spec 14419 17 14476
spec 14380 2020 14477
spec 14356 5 14478
spec 14333 1 14479
mp 14323 14480 2666
mp 2141 14481 2666
mp 342 14482 2666
mp 13971 14322 14483
mp 14216 14272 14484
intro 14485
imp 1277 7303
imp 136 14487
spec 225 5 2666
spec 14488 498 14489
= 436 6
imp 14491 89
all 14492
imp 14493 89
imp 14494 136
spec 665 5 2666
spec 14495 498 14496
mp 2141 14497 2666
mp 3299 14490 14498
mp 14201 14499 2666
mp 2051 14486 14500
mp 4562 2666 14501
intro 14502
* 17 2796
s 14504
+ 14505 1
s 6
* 14507 142
s 14508
= 14506 14509
imp 14510 89
all 14511
imp 14512 89
* 1 14509
+ 14514 14504
= 275 14515
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
imp 14513 14520
imp 14521 89
subst 1131 5 498 2666 2693
* 4948 142
s 14524
= 13827 14525
imp 14526 89
all 14527
imp 14528 89
* 1 14525
+ 14530 13825
= 275 14531
imp 14532 89
all 14533
imp 14534 89
imp 14535 89
imp 14529 14536
imp 14537 89
* 2137 127
s 14539
= 7 14540
imp 14541 89
all 14542
imp 14543 89
* 1 14540
+ 14545 5
= 142 14546
imp 14547 89
all 14548
imp 14549 89
imp 14550 89
imp 14544 14551
imp 14552 89
= 3100 14540
imp 14554 89
all 14555
imp 14556 89
+ 14545 498
= 142 14558
imp 14559 89
all 14560
imp 14561 89
imp 14562 89
imp 14557 14563
imp 14564 89
* 2997 142
s 14566
= 3128 14567
imp 14568 89
all 14569
imp 14570 89
* 1 14567
+ 14572 550
= 275 14573
imp 14574 89
all 14575
imp 14576 89
imp 14577 89
imp 14571 14578
imp 14579 89
= 7 14567
imp 14581 89
all 14582
imp 14583 89
+ 14572 5
= 275 14585
imp 14586 89
all 14587
imp 14588 89
imp 14589 89
imp 14584 14590
imp 14591 89
imp 14592 12838
imp 14580 14593
* 3174 275
s 14595
= 184 14596
imp 14597 89
all 14598
imp 14599 89
* 1 14596
+ 14601 17
= 412 14602
imp 14603 89
all 14604
imp 14605 89
imp 14606 89
imp 14600 14607
imp 14608 89
= 7 14596
imp 14610 89
all 14611
imp 14612 89
+ 14601 5
= 412 14614
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
imp 14613 14619
imp 14620 89
imp 14621 119
imp 14609 14622
all 14623
= 184 14274
imp 14625 89
all 14626
imp 14627 89
+ 14279 17
= 498 14629
imp 14630 89
all 14631
imp 14632 89
imp 14633 89
imp 14628 14634
imp 14635 89
imp 14287 119
imp 14636 14637
all 14638
all 14639
= 550 364
imp 14641 89
all 14642
imp 14643 89
imp 14644 89
imp 362 14645
imp 14646 89
= 550 376
imp 14648 89
all 14649
imp 14650 89
imp 14651 89
imp 375 14652
imp 14653 89
imp 14654 119
imp 14647 14655
all 14656
all 14657
all 14658
spec 389 127 2666
spec 14659 17 14660
spec 14640 498 14661
spec 14624 412 14662
spec 14594 1 14663
* 2137 275
s 14665
= 3100 14666
imp 14667 89
all 14668
imp 14669 89
* 1 14666
+ 14671 498
= 412 14672
imp 14673 89
all 14674
imp 14675 89
imp 14676 89
imp 14670 14677
imp 14678 89
= 3128 2137
imp 14680 89
all 14681
imp 14682 89
+ 2997 1
= 14684 2997
imp 14685 89
all 14686
imp 14687 89
* 2997 412
s 14689
= 7 14690
imp 14691 89
all 14692
imp 14693 89
* 1 14690
+ 14695 5
= 498 14696
imp 14697 89
all 14698
imp 14699 89
imp 14700 89
imp 14694 14701
imp 14702 89
imp 14703 14592
imp 14688 14704
spec 14261 498 2666
spec 14705 412 14706
spec 107 2020 2666
mp 14683 14707 14708
mp 14679 14709 2666
mp 14565 14664 14710
= 184 773
imp 14712 89
all 14713
imp 14714 89
* 1 773
+ 14716 17
= 275 14717
imp 14718 89
all 14719
imp 14720 89
imp 14721 89
imp 14715 14722
imp 14723 89
subst 14724 5 498 2666 2666
mp 14553 14711 14725
subst 14538 412 1 14726 2666
subst 14522 498 5 14523 14727
mp 4562 2666 14728
intro 14729
mp 14201 14503 14730
intro 14731
dne 14732
intro 14733
intro 14734
gen 14735
gen 14736
mp 13932 2666 14737
mp 13946 14738 2666
intro 14739
mp 13949 14199 14740
intro 14741
mp 13952 14141 14742
intro 14743
mp 14139 14140 14744
intro 14745
intro 14746
mp 13975 2666 2666
intro 14748
intro 14749
mp 13977 2666 14750
intro 14751
dne 14752
mp 13975 14747 14753
intro 14754
mp 13946 2666 2666
intro 14756
intro 14757
mp 13977 2666 14758
intro 14759
dne 14760
mp 13946 14755 14761
intro 14762
mp 13978 14763 2666
mp 14098 2666 14764
intro 14765
gen 14766
mp 13980 2666 14767
intro 14768
dne 14769
mp 14052 2666 14770
intro 14771
gen 14772
mp 13983 14022 14773
intro 14774
dne 14775
intro 14776
mp 935 2666 2666
intro 14778
intro 14779
mp 1017 2666 14780
intro 14781
dne 14782
mp 935 14777 14783
intro 14784
mp 1015 2666 2666
intro 14786
intro 14787
mp 1017 2666 14788
intro 14789
dne 14790
mp 1015 14785 14791
intro 14792
mp 1018 2666 2666
intro 14794
intro 14795
mp 1020 2666 14796
intro 14797
dne 14798
mp 1018 14793 14799
intro 14800
mp 407 2666 2666
intro 14802
intro 14803
mp 1020 2666 14804
intro 14805
dne 14806
mp 407 14801 14807
intro 14808
mp 1021 14809 2666
mp 13958 2666 14810
intro 14811
gen 14812
mp 1023 2666 14813
intro 14814
dne 14815
mp 13929 2666 14816
intro 14817
gen 14818
mp 1026 2666 14819
intro 14820
dne 14821
intro 14822
gen 14823
gen 14824
gen 14825
mp 1058 13903 14826
intro 14827
* 296 498
s 14829
= 7 14830
imp 14831 89
all 14832
imp 14833 89
* 1 14830
+ 14835 5
= 550 14836
imp 14837 89
all 14838
imp 14839 89
imp 14840 89
imp 14834 14841
imp 14842 89
imp 14843 89
all 14844
imp 987 89
all 14846
imp 14847 89
= 2796 335
imp 14849 89
all 14850
imp 14851 89
imp 14852 89
imp 333 14853
imp 14854 89
imp 14855 89
all 14856
imp 14857 89
all 14858
spec 491 412 2666
spec 14859 275 14860
spec 14848 5 14861
= 184 14830
imp 14863 89
all 14864
imp 14865 89
+ 14835 17
= 550 14867
imp 14868 89
all 14869
imp 14870 89
imp 14871 89
imp 14866 14872
imp 14873 89
* 273 550
s 14875
= 7 14876
imp 14877 89
all 14878
imp 14879 89
* 1 14876
+ 14881 5
= 978 14882
imp 14883 89
all 14884
imp 14885 89
imp 14886 89
imp 14880 14887
imp 14888 89
= 184 732
imp 14890 89
all 14891
imp 14892 89
* 1 732
+ 14894 17
= 412 14895
imp 14896 89
all 14897
imp 14898 89
imp 14899 89
imp 14893 14900
imp 14901 89
= 7 732
imp 14903 89
all 14904
imp 14905 89
+ 14894 5
= 412 14907
imp 14908 89
all 14909
imp 14910 89
imp 14911 89
imp 14906 14912
imp 14913 89
* 273 412
s 14915
= 184 14916
imp 14917 89
all 14918
imp 14919 89
* 1 14916
+ 14921 17
= 498 14922
imp 14923 89
all 14924
imp 14925 89
imp 14926 89
imp 14920 14927
imp 14928 89
= 7 14916
imp 14930 89
all 14931
imp 14932 89
+ 14921 5
= 498 14934
imp 14935 89
all 14936
imp 14937 89
imp 14938 89
imp 14933 14939
imp 14940 89
imp 14941 119
imp 14929 14942
* 276 498
s 14944
= 184 14945
imp 14946 89
all 14947
imp 14948 89
* 1 14945
+ 14950 17
= 550 14951
imp 14952 89
all 14953
imp 14954 89
imp 14955 89
imp 14949 14956
imp 14957 89
= 7 14945
imp 14959 89
all 14960
imp 14961 89
+ 14950 5
= 550 14963
imp 14964 89
all 14965
imp 14966 89
imp 14967 89
imp 14962 14968
imp 14969 89
imp 14970 119
imp 14958 14971
all 14972
* 296 550
s 14974
= 184 14975
imp 14976 89
all 14977
imp 14978 89
* 1 14975
+ 14980 17
= 978 14981
imp 14982 89
all 14983
imp 14984 89
imp 14985 89
imp 14979 14986
imp 14987 89
= 7 14975
imp 14989 89
all 14990
imp 14991 89
+ 14980 5
= 978 14993
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
imp 14992 14998
imp 14999 89
imp 15000 119
imp 14988 15001
all 15002
all 15003
= 2796 364
imp 15005 89
all 15006
imp 15007 89
imp 15008 89
imp 362 15009
imp 15010 89
= 2796 376
imp 15012 89
all 15013
imp 15014 89
imp 15015 89
imp 375 15016
imp 15017 89
imp 15018 119
imp 15011 15019
all 15020
all 15021
all 15022
spec 389 275 2666
spec 15023 142 15024
spec 15004 17 15025
spec 14973 1 15026
spec 14943 5 15027
imp 14889 14941
imp 10374 15029
imp 939 14349
all 15031
spec 15032 17 2666
spec 15030 1 15033
mp 10076 15034 2666
mp 14843 15035 2666
mp 14914 15028 15036
mp 14902 15037 2666
subst 14889 1 5 15038 2666
mp 14874 2666 15039
intro 15040
gen 15041
mp 14845 14862 15042
intro 15043
dne 15044
intro 15045
intro 15046
intro 15047
gen 15048
gen 15049
gen 15050
gen 15051
gen 15052
gen 15053
gen 15054
mp 1012 14828 15055
intro 15056
imp 720 681
imp 250 15058
all 15059
= 11710 5
imp 15061 89
all 15062
imp 15063 89
imp 15064 89
imp 15060 15065
imp 15066 89
imp 15067 89
imp 250 15068
imp 15069 89
imp 15070 89
all 15071
+ 412 127
+ 15073 1
= 15074 5
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
imp 684 15079
imp 15080 89
imp 15081 89
imp 250 15082
imp 15083 89
imp 15084 89
all 15085
imp 15086 89
spec 694 128 2666
spec 15087 5 15088
imp 987 342
imp 549 15090
all 15091
all 15092
imp 15093 89
imp 620 15094
imp 15095 89
imp 15096 89
all 15097
imp 15098 89
imp 15099 89
all 15100
imp 15101 89
imp 954 907
imp 939 15103
all 15104
all 15105
imp 15106 89
all 15107
= 8 275
imp 15109 89
all 15110
imp 15111 89
imp 15112 681
imp 250 15113
all 15114
imp 987 907
imp 549 15116
all 15117
all 15118
imp 15119 89
all 15120
imp 15121 89
imp 2770 15122
imp 15115 15123
imp 250 15124
imp 14348 907
imp 844 15126
all 15127
all 15128
imp 15129 89
all 15130
imp 15131 89
imp 3325 15132
imp 684 15133
imp 250 15134
all 15135
= 3302 5
imp 15137 89
all 15138
imp 15139 89
= 2989 852
imp 15141 89
all 15142
imp 15143 89
imp 15144 89
imp 850 15145
imp 15146 89
imp 15147 907
imp 844 15148
all 15149
all 15150
imp 15151 89
all 15152
imp 15153 89
imp 15140 15154
imp 684 15155
imp 250 15156
all 15157
all 15158
spec 920 142 2666
spec 15159 127 15160
spec 15136 17 15161
spec 15125 1 15162
mp 250 15163 2666
mp 15060 15164 2666
= 2647 11709
imp 15166 89
all 15167
imp 15168 89
= 2736 15073
imp 15170 89
all 15171
imp 15172 89
imp 15078 2770
imp 15173 15174
spec 3904 11698 3905
spec 15175 1 15176
= 11698 11698
spec 15167 5 2666
refl 11698
law 15180
mp 15178 15179 15181
intro 15182
mp 15169 15177 15183
mp 15064 15184 2666
mp 2841 15165 15185
= 2008 2056
imp 15187 89
all 15188
imp 15189 89
+ 2061 275
= 17 15191
imp 15192 89
all 15193
imp 15194 89
imp 15195 89
imp 15190 15196
imp 15197 89
imp 14348 342
imp 2051 15199
all 15200
all 15201
imp 15202 89
imp 15198 15203
imp 15204 89
imp 15205 89
all 15206
imp 15207 89
imp 15208 89
all 15209
imp 15210 89
* 276 127
s 15212
= 274 15213
imp 15214 89
all 15215
imp 15216 89
* 1 15213
+ 15218 142
= 5 15219
imp 15220 89
all 15221
imp 15222 89
imp 15223 89
imp 15217 15224
imp 15225 89
= 142 13964
imp 15227 89
all 15228
imp 15229 89
imp 15230 89
imp 13962 15231
imp 15232 89
= 127 13964
imp 15234 89
all 15235
imp 15236 89
imp 15237 89
imp 13962 15238
imp 15239 89
imp 15233 15240
imp 549 15241
all 15242
all 15243
imp 15244 89
imp 15226 15245
imp 15246 89
imp 15247 89
all 15248
imp 15112 764
imp 250 15250
all 15251
imp 4111 830
imp 250 15253
all 15254
* 493 142
s 15256
= 184 15257
imp 15258 89
all 15259
imp 15260 89
* 1 15257
+ 15262 17
= 5 15263
imp 15264 89
all 15265
imp 15266 89
imp 15267 89
imp 15261 15268
imp 15269 89
= 275 852
imp 15271 89
all 15272
imp 15273 89
imp 15274 89
imp 850 15275
imp 15276 89
imp 15277 866
imp 2051 15278
all 15279
all 15280
imp 15281 89
imp 15270 15282
imp 15283 89
imp 15284 89
all 15285
imp 15286 89
imp 677 15287
imp 15255 15288
imp 826 15289
imp 677 724
imp 250 15291
all 15292
= 5 14895
imp 15294 89
all 15295
imp 15296 89
imp 15297 89
imp 14893 15298
imp 15299 89
= 412 947
imp 15301 89
all 15302
imp 15303 89
imp 15304 89
imp 945 15305
imp 15306 89
= 127 947
imp 15308 89
all 15309
imp 15310 89
imp 15311 89
imp 945 15312
imp 15313 89
imp 15307 15314
imp 844 15315
all 15316
all 15317
imp 15318 89
imp 15300 15319
imp 15320 89
imp 15321 89
all 15322
imp 15323 89
imp 720 15324
imp 15293 15325
imp 716 15326
all 15327
spec 882 1 2666
spec 881 5 15329
spec 15328 127 15330
spec 15290 17 15331
mp 642 15332 2666
mp 15252 15333 2666
= 15074 17
imp 15335 89
all 15336
imp 15337 89
= 128 15073
imp 15339 89
all 15340
imp 15341 89
+ 498 142
= 143 15343
imp 15344 89
all 15345
imp 15346 89
+ 15343 1
= 15348 5
imp 15349 89
all 15350
imp 15351 89
imp 15352 892
imp 15347 15353
spec 12274 11709 12275
spec 15354 5 15355
= 11596 11709
spec 15340 275 2666
spec 3369 275 3370
mp 15357 15358 15359
intro 15360
mp 15342 15356 15361
mp 15338 15362 2666
mp 132 15334 15363
imp 14371 342
imp 2016 15365
all 15366
all 15367
imp 15368 89
imp 2559 15369
imp 15370 89
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
all 15375
imp 15376 89
spec 15375 1 2666
imp 987 15240
imp 549 15379
all 15380
all 15381
imp 15382 89
imp 15226 15383
imp 15384 89
spec 15206 17 2666
mp 15226 2666 2666
= 275 14280
imp 15388 89
all 15389
imp 15390 89
imp 15391 89
imp 14278 15392
imp 15393 89
= 142 14280
imp 15395 89
all 15396
imp 15397 89
imp 15398 89
imp 14278 15399
imp 15400 89
imp 15394 15401
imp 10423 15402
= 275 947
imp 15404 89
all 15405
imp 15406 89
imp 15407 89
imp 945 15408
imp 15409 89
imp 15307 15410
imp 2016 15411
all 15412
spec 15413 5 2666
spec 15403 1 15414
mp 549 15415 2666
* 296 978
s 15417
= 7 15418
imp 15419 89
all 15420
imp 15421 89
* 1 15418
+ 15423 5
= 2796 15424
imp 15425 89
all 15426
imp 15427 89
imp 15428 89
imp 15422 15429
imp 15430 89
imp 15431 15394
imp 10423 15432
imp 14371 15307
imp 2016 15434
all 15435
spec 15436 5 2666
spec 15433 1 15437
mp 549 15438 2666
mp 987 15439 2666
mp 15233 15416 15440
intro 15441
intro 15442
gen 15443
gen 15444
mp 15382 15387 15445
intro 15446
mp 15385 15386 15447
intro 15448
mp 15208 15378 15449
intro 15450
intro 15451
mp 15244 2666 2666
intro 15453
intro 15454
mp 15246 2666 15455
intro 15456
dne 15457
mp 15244 15452 15458
intro 15459
intro 15387
intro 15461
mp 15246 2666 15462
intro 15463
dne 15464
mp 15226 15460 15465
intro 15466
mp 15247 15467 2666
mp 15377 2666 15468
intro 15469
gen 15470
mp 15249 15364 15471
intro 15472
dne 15473
mp 15211 2666 15474
intro 15475
gen 15476
mp 15108 15186 15477
intro 15478
dne 15479
intro 15480
mp 15064 2666 2666
intro 15482
intro 15483
mp 15066 2666 15484
intro 15485
dne 15486
mp 15064 15481 15487
intro 15488
mp 15060 2666 2666
intro 15490
intro 15491
mp 15066 2666 15492
intro 15493
dne 15494
mp 15060 15489 15495
intro 15496
mp 15067 2666 2666
intro 15498
intro 15499
mp 15069 2666 15500
intro 15501
dne 15502
mp 15067 15497 15503
intro 15504
mp 15069 2666 4278
intro 15506
dne 15507
mp 250 15505 15508
intro 15509
mp 15070 15510 2666
mp 15102 2666 15511
intro 15512
gen 15513
mp 15072 15089 15514
intro 15515
dne 15516
gen 15517
gen 15518
gen 15519
gen 15520
mp 971 15057 15521
intro 15522
imp 954 15240
imp 1782 15524
all 15525
all 15526
imp 15527 89
all 15528
imp 15529 89
imp 677 15530
all 15531
spec 15531 5 2666
mp 7172 15533 7198
intro 15534
= 184 273
imp 15536 89
all 15537
imp 15538 89
imp 15539 15524
all 15540
all 15541
imp 15542 89
all 15543
imp 15544 89
imp 771 15545
imp 15531 15546
all 15547
imp 411 908
all 15549
all 15550
imp 15551 89
all 15552
imp 15553 89
imp 2681 15554
ind 15531
= 0 335
imp 15557 89
all 15558
imp 15559 89
imp 15560 89
imp 333 15561
imp 15562 89
imp 13971 15563
imp 411 15564
all 15565
all 15566
spec 15552 0 2666
mp 15567 15568 8626
intro 15569
intro 15570
mp 15555 15556 15571
mp 677 2666 2666
imp 987 866
imp 2854 15574
all 15575
all 15576
imp 15577 89
all 15578
imp 15579 89
imp 14287 89
all 15581
imp 954 89
all 15583
imp 15584 89
= 978 335
imp 15586 89
all 15587
imp 15588 89
imp 15589 89
imp 333 15590
imp 15591 89
imp 15592 89
all 15593
imp 15594 89
all 15595
spec 491 275 2666
spec 15596 142 15597
spec 15585 5 15598
imp 14348 15314
imp 497 15600
all 15601
all 15602
imp 15603 89
all 15604
imp 15605 89
* 273 275
s 15607
= 184 15608
imp 15609 89
all 15610
imp 15611 89
* 1 15608
+ 15613 17
= 5 15614
imp 15615 89
all 15616
imp 15617 89
imp 15618 89
imp 15612 15619
imp 15620 89
imp 15410 15314
imp 939 15622
all 15623
all 15624
imp 15625 89
imp 15621 15626
imp 15627 89
imp 15628 89
all 15629
imp 15112 1844
imp 250 15631
all 15632
* 276 412
s 15634
= 184 15635
imp 15636 89
all 15637
imp 15638 89
* 1 15635
+ 15640 17
= 5 15641
imp 15642 89
all 15643
imp 15644 89
imp 15645 89
imp 15639 15646
imp 15647 89
= 412 980
imp 15649 89
all 15650
imp 15651 89
imp 15652 89
imp 977 15653
imp 15654 89
= 127 980
imp 15656 89
all 15657
imp 15658 89
imp 15659 89
imp 977 15660
imp 15661 89
imp 15655 15662
imp 549 15663
all 15664
all 15665
imp 15666 89
imp 15648 15667
imp 15668 89
imp 15669 89
all 15670
imp 15671 89
imp 15112 15672
imp 15633 15673
imp 1450 15674
imp 677 2285
imp 250 15676
all 15677
= 5 14867
imp 15679 89
all 15680
imp 15681 89
imp 15682 89
imp 14866 15683
imp 15684 89
= 498 14341
imp 15686 89
all 15687
imp 15688 89
imp 15689 89
imp 14339 15690
imp 15691 89
= 127 14341
imp 15693 89
all 15694
imp 15695 89
imp 15696 89
imp 14339 15697
imp 15698 89
imp 15692 15699
imp 844 15700
all 15701
all 15702
imp 15703 89
imp 15685 15704
imp 15705 89
imp 15706 89
all 15707
imp 15708 89
imp 4111 15709
imp 15678 15710
imp 7382 15711
all 15712
= 550 852
imp 15714 89
all 15715
imp 15716 89
imp 15717 89
imp 850 15718
imp 15719 89
imp 15720 866
imp 844 15721
all 15722
all 15723
imp 15724 89
imp 840 15725
imp 15726 89
imp 15727 89
all 15728
imp 15729 89
imp 677 15730
imp 833 15731
imp 826 15732
all 15733
all 15734
spec 882 5 2666
spec 15735 127 15736
spec 15713 17 15737
spec 15675 1 15738
mp 716 15739 2666
imp 3300 89
all 15741
imp 15742 89
imp 15743 1844
imp 250 15744
spec 15745 1 2666
mp 250 15746 2666
= 143 412
imp 15748 89
all 15749
imp 15750 89
imp 2841 123
imp 7278 15752
spec 140 1 2666
spec 139 127 15754
spec 15753 275 15755
mp 720 15756 2666
mp 15751 15757 2666
mp 4111 15747 15758
intro 15759
intro 15760
gen 15761
mp 727 15740 15762
= 2752 142
imp 15764 89
all 15765
imp 15766 89
imp 15140 123
imp 3299 15768
spec 139 412 15754
spec 15769 127 15770
* 273 498
s 15772
= 7 15773
imp 15774 89
all 15775
imp 15776 89
* 1 15773
+ 15778 5
= 550 15779
imp 15780 89
all 15781
imp 15782 89
imp 15783 89
imp 15777 15784
imp 15785 89
= 8 550
imp 15787 89
all 15788
imp 15789 89
imp 15786 15790
= 8 978
imp 15792 89
all 15793
imp 15794 89
imp 987 15795
all 15796
= 8 2796
imp 15798 89
all 15799
imp 15800 89
imp 14855 15801
all 15802
all 15803
spec 887 412 2666
spec 15804 275 15805
spec 15797 17 15806
spec 15791 1 15807
mp 14287 15808 2666
mp 15743 15771 15809
mp 15767 15810 2666
mp 720 15763 15811
imp 14371 15662
imp 2323 15813
all 15814
all 15815
imp 15816 89
all 15817
imp 15818 89
spec 15817 1 2666
imp 10105 89
= 436 498
imp 15822 89
all 15823
imp 15824 89
= 412 14993
imp 15826 89
all 15827
imp 15828 89
imp 15829 89
imp 14992 15830
imp 15831 89
= 142 14993
imp 15833 89
all 15834
imp 15835 89
imp 15836 89
imp 14992 15837
imp 15838 89
imp 15832 15839
imp 15825 15840
= 275 14341
imp 15842 89
all 15843
imp 15844 89
imp 15845 89
imp 14339 15846
imp 15847 89
imp 15692 15848
imp 2051 15849
all 15850
spec 15851 5 2666
spec 15841 1 15852
mp 939 15853 2666
* 296 2796
s 15855
= 7 15856
imp 15857 89
all 15858
imp 15859 89
* 1 15856
+ 15861 5
= 2989 15862
imp 15863 89
all 15864
imp 15865 89
imp 15866 89
imp 15860 15867
imp 15868 89
imp 15869 15832
imp 15825 15870
imp 14395 15692
imp 2051 15872
all 15873
spec 15874 5 2666
spec 15871 1 15875
mp 939 15876 2666
mp 14348 15877 2666
mp 15410 15854 15878
intro 15879
spec 14488 275 14489
spec 14495 275 14496
mp 497 15882 2666
mp 7283 15881 15883
mp 15821 15884 2666
mp 939 15880 15885
mp 15314 2666 15886
intro 15887
* 6 550
s 15889
= 184 15890
imp 15891 89
all 15892
imp 15893 89
* 1 15890
+ 15895 17
= 142 15896
imp 15897 89
all 15898
imp 15899 89
imp 15900 89
imp 15894 15901
imp 15902 89
subst 1131 5 275 2666 2693
* 493 978
s 15905
= 7 15906
imp 15907 89
all 15908
imp 15909 89
* 1 15906
+ 15911 5
= 2796 15912
imp 15913 89
all 15914
imp 15915 89
imp 15916 89
imp 15910 15917
imp 15918 89
* 2020 550
s 15920
= 7 15921
imp 15922 89
all 15923
imp 15924 89
* 1 15921
+ 15926 5
= 142 15927
imp 15928 89
all 15929
imp 15930 89
imp 15931 89
imp 15925 15932
imp 15933 89
= 274 15906
imp 15935 89
all 15936
imp 15937 89
+ 15911 142
= 2796 15939
imp 15940 89
all 15941
imp 15942 89
imp 15943 89
imp 15938 15944
imp 15945 89
* 2020 2796
s 15947
= 2008 15948
imp 15949 89
all 15950
imp 15951 89
* 1 15948
+ 15953 275
= 2989 15954
imp 15955 89
all 15956
imp 15957 89
imp 15958 89
imp 15952 15959
imp 15960 89
= 7 15948
imp 15962 89
all 15963
imp 15964 89
+ 15953 5
= 2989 15966
imp 15967 89
all 15968
imp 15969 89
imp 15970 89
imp 15965 15971
imp 15972 89
imp 15973 4046
imp 15961 15974
* 2137 2989
s 15976
= 184 15977
imp 15978 89
all 15979
imp 15980 89
* 1 15977
+ 15982 17
= 3166 15983
imp 15984 89
all 15985
imp 15986 89
imp 15987 89
imp 15981 15988
imp 15989 89
= 7 15977
imp 15991 89
all 15992
imp 15993 89
+ 15982 5
= 3166 15995
imp 15996 89
all 15997
imp 15998 89
imp 15999 89
imp 15994 16000
imp 16001 89
imp 16002 119
imp 15990 16003
all 16004
* 296 3166
s 16006
= 184 16007
imp 16008 89
all 16009
imp 16010 89
* 1 16007
+ 16012 17
= 14426 16013
imp 16014 89
all 16015
imp 16016 89
imp 16017 89
imp 16011 16018
imp 16019 89
= 7 16007
imp 16021 89
all 16022
imp 16023 89
+ 16012 5
= 14426 16025
imp 16026 89
all 16027
imp 16028 89
imp 16029 89
imp 16024 16030
imp 16031 89
imp 16032 119
imp 16020 16033
all 16034
all 16035
= 14447 364
imp 16037 89
all 16038
imp 16039 89
imp 16040 89
imp 362 16041
imp 16042 89
= 14447 376
imp 16044 89
all 16045
imp 16046 89
imp 16047 89
imp 375 16048
imp 16049 89
imp 16050 119
imp 16043 16051
all 16052
all 16053
all 16054
spec 389 978 2666
spec 16055 550 16056
spec 16036 275 16057
spec 16005 127 16058
spec 15975 1 16059
mp 15946 16060 2666
mp 15919 16061 2666
subst 15934 127 1 16062 2666
intro 16063
* 6 2796
s 16065
= 184 16066
imp 16067 89
all 16068
imp 16069 89
* 1 16066
+ 16071 17
= 2989 16072
imp 16073 89
all 16074
imp 16075 89
imp 16076 89
imp 16070 16077
imp 16078 89
refl 275
law 16080
subst 12434 275 5 15904 16081
subst 16079 5 275 16082 2666
mp 15919 16064 16083
subst 15903 275 5 15904 16084
mp 15314 2666 16085
intro 16086
mp 15821 15888 16087
intro 16088
dne 16089
intro 16090
intro 16091
gen 16092
gen 16093
mp 15603 15820 16094
intro 16095
intro 16096
mp 15625 2666 2666
intro 16098
intro 16099
mp 15627 2666 16100
intro 16101
dne 16102
mp 15625 16097 16103
intro 16104
mp 15621 2666 2666
intro 16106
intro 16107
mp 15627 2666 16108
intro 16109
dne 16110
mp 15621 16105 16111
intro 16112
mp 15628 16113 2666
mp 15819 2666 16114
intro 16115
gen 16116
mp 15630 15812 16117
intro 16118
dne 16119
mp 15606 2666 16120
intro 16121
gen 16122
mp 15582 15599 16123
intro 16124
dne 16125
mp 15580 2666 16126
intro 16127
gen 16128
mp 15529 15573 16129
intro 16130
dne 16131
intro 16132
imp 201 123
imp 11628 16134
spec 139 208 15754
spec 16135 17 16136
spec 117 1 2666
mp 117 16137 16138
mp 771 16139 2666
mp 677 16133 16140
intro 16141
intro 16142
gen 16143
mp 15548 15572 16144
mp 15532 15535 16145
intro 16146
intro 16147
intro 16148
gen 16149
gen 16150
gen 16151
gen 16152
mp 921 15523 16153
intro 16154
mp 339 2666 2666
intro 16156
intro 16157
mp 341 2666 16158
intro 16159
dne 16160
+ 5 334
= 16162 142
spec 7276 334 2666
* 5 358
+ 17 16165
= 16166 1
subst 9076 142 335 2666 12841
spec 4304 334 4305
subst 16167 335 142 16168 16169
mp 16163 16164 16170
intro 16171
mp 7278 2666 16172
intro 16173
gen 16174
mp 338 16161 16175
intro 16176
dne 16177
intro 16178
gen 16179
gen 16180
gen 16181
gen 16182
mp 888 16155 16183
intro 16184
s 12788
* 16186 1
* 15608 17
s 16188
= 16187 16189
imp 16190 89
all 16191
imp 16192 89
imp 1084 16193
all 16194
imp 16195 89
all 16196
imp 219 724
imp 250 16198
all 16199
* 6 412
s 16201
* 16202 1
* 14274 17
s 16204
= 16203 16205
imp 16206 89
all 16207
imp 16208 89
imp 771 16209
all 16210
imp 16211 89
all 16212
imp 16213 89
imp 16200 16214
imp 716 16215
spec 788 17 2666
spec 16216 5 16217
mp 826 16218 2666
mp 833 16219 2666
= 436 15608
imp 16221 89
all 16222
imp 16223 89
+ 15613 127
= 5 16225
imp 16226 89
all 16227
imp 16228 89
imp 16229 89
imp 16224 16230
imp 16231 89
imp 954 15314
imp 939 16233
all 16234
all 16235
imp 16236 89
imp 16232 16237
imp 16238 89
imp 16239 89
all 16240
imp 16241 89
* 358 5
s 16243
* 357 275
+ 16245 17
* 16244 16246
+ 275 16247
= 16248 364
imp 16249 89
all 16250
imp 16251 89
imp 16252 89
imp 362 16253
imp 16254 89
* 15635 127
s 16256
* 15634 498
+ 16258 142
* 16257 16259
+ 498 16260
= 16261 852
imp 16262 89
all 16263
imp 16264 89
imp 16265 89
imp 850 16266
imp 16267 89
imp 859 16268
imp 844 16269
all 16270
all 16271
imp 16272 89
imp 16255 16273
imp 16274 89
s 343
* 328 142
+ 16277 5
* 16276 16278
+ 142 16279
spec 16240 16280 2666
= 25 357
imp 16282 89
all 16283
imp 16284 89
imp 136 14494
spec 190 5 2666
spec 16286 328 16287
= 143 357
imp 16289 89
all 16290
imp 16291 89
imp 2841 136
imp 12713 16293
spec 11641 127 11642
spec 16294 328 16295
mp 7192 16296 2666
+ 5086 1
= 16298 357
imp 16299 89
all 16300
imp 16301 89
= 143 5086
imp 16303 89
all 16304
imp 16305 89
= 2647 5258
imp 16307 89
all 16308
imp 16309 89
+ 5258 1
= 16311 5
imp 16312 89
all 16313
imp 16314 89
imp 16315 2841
imp 16310 16316
= 2736 17
imp 16318 89
all 16319
imp 16320 89
imp 123 2770
imp 16321 16322
all 16323
spec 140 127 2666
spec 16324 5083 16325
spec 16317 328 16326
= 127 5083
spec 13167 5083 13168
= 1 5086
refl 5083
law 16331
subst 16330 5083 127 5109 16332
mp 16328 16329 16333
mp 16306 16327 16334
= 16311 281
imp 16336 89
all 16337
imp 16338 89
imp 2841 16339
imp 9948 16340
= 246 276
imp 16342 89
all 16343
imp 16344 89
+ 3479 1
= 16346 570
imp 16347 89
all 16348
imp 16349 89
imp 123 16350
imp 16345 16351
all 16352
= 16346 163
imp 16354 89
all 16355
imp 16356 89
imp 123 16357
imp 826 16358
all 16359
all 16360
spec 172 51 2666
spec 16361 183 16362
spec 16353 127 16363
spec 16341 127 16364
spec 468 17 2666
mp 9944 16365 16366
spec 107 127 2666
mp 11697 16367 16368
mp 16302 16335 16369
mp 16292 16297 16370
mp 16285 16288 16371
mp 362 2666 16372
* 1 16278
+ 16374 142
* 16375 329
+ 16376 5
= 16280 16377
spec 16250 16375 2666
s 803
* 16380 16246
+ 275 16381
* 1 16246
+ 16383 275
* 16384 358
+ 16385 17
= 16382 16386
* 15608 1
s 16388
* 15607 412
+ 16390 5
* 16389 16391
+ 412 16392
* 1 16391
+ 16394 412
* 16395 15608
+ 16396 5
= 16393 16397
all 16398
* 15635 1
s 16400
* 15634 17
+ 16402 5
* 16401 16403
+ 17 16404
* 1 16403
+ 16406 17
* 16407 15635
+ 16408 5
= 16405 16409
all 16410
all 16411
spec 801 328 2666
spec 16412 142 16413
spec 16399 5 16414
spec 16387 1 16415
mp 16378 16379 16416
intro 16417
mp 16252 16373 16418
intro 16419
mp 16255 2666 16420
* 846 1
= 16422 16260
imp 16423 89
all 16424
imp 16425 89
* 14830 1
= 16427 5
imp 16428 89
all 16429
imp 16430 89
+ 550 5
= 16432 14867
imp 16433 89
all 16434
imp 16435 89
imp 16436 89
imp 14866 16437
imp 16438 89
imp 16431 16439
imp 14874 16440
+ 16390 127
* 16189 16442
= 184 14876
imp 16444 89
all 16445
imp 16446 89
+ 14881 17
= 978 16448
imp 16449 89
all 16450
imp 16451 89
imp 16452 89
imp 16447 16453
imp 16454 89
* 14876 1
= 16456 5
imp 16457 89
all 16458
imp 16459 89
+ 978 5
= 16461 16448
imp 16462 89
all 16463
imp 16464 89
imp 16465 89
imp 16447 16466
imp 16467 89
imp 16460 16468
imp 16455 16469
all 16470
= 184 15418
imp 16472 89
all 16473
imp 16474 89
+ 15423 17
= 2796 16476
imp 16477 89
all 16478
imp 16479 89
imp 16480 89
imp 16475 16481
imp 16482 89
* 15418 1
= 16484 5
imp 16485 89
all 16486
imp 16487 89
+ 2796 5
= 16489 16476
imp 16490 89
all 16491
imp 16492 89
imp 16493 89
imp 16475 16494
imp 16495 89
imp 16488 16496
imp 16483 16497
all 16498
all 16499
= 2989 364
imp 16501 89
all 16502
imp 16503 89
imp 16504 89
imp 362 16505
imp 16506 89
+ 2989 5
= 16508 364
imp 16509 89
all 16510
imp 16511 89
imp 16512 89
imp 362 16513
imp 16514 89
imp 807 16515
imp 16507 16516
all 16517
all 16518
all 16519
spec 821 412 2666
spec 16520 275 16521
spec 16500 5 16522
spec 16471 1 16523
spec 16441 16443 16524
mp 859 16525 2666
= 16422 16257
imp 16527 89
all 16528
imp 16529 89
* 493 498
s 16531
* 16532 142
s 16533
= 16427 16534
imp 16535 89
all 16536
imp 16537 89
* 16534 5
= 16427 16539
imp 16540 89
all 16541
imp 16542 89
imp 16538 16543
= 16456 17
imp 16545 89
all 16546
imp 16547 89
= 16456 69
imp 16549 89
all 16550
imp 16551 89
imp 16548 16552
all 16553
spec 662 16186 2666
spec 16554 16189 16555
spec 16544 16442 16556
* 6 498
s 16558
* 16559 1
= 16560 16534
imp 16561 89
all 16562
imp 16563 89
imp 2775 16564
spec 16565 5 2666
mp 844 16566 2666
mp 16530 16557 16567
mp 16426 16526 16568
intro 16569
intro 16570
gen 16571
gen 16572
mp 16272 16421 16573
intro 16574
mp 16275 16281 16575
intro 16576
mp 16242 2666 16577
intro 16578
gen 16579
mp 16197 16220 16580
intro 16581
dne 16582
intro 16583
intro 16584
intro 16585
gen 16586
gen 16587
gen 16588
gen 16589
mp 883 16185 16590
intro 16591
mp 362 2666 2666
intro 16593
intro 16594
mp 370 2666 16595
intro 16596
dne 16597
mp 362 2666 16598
mp 368 2666 2666
intro 16600
intro 16601
mp 370 2666 16602
intro 16603
dne 16604
= 11722 16225
imp 16606 89
all 16607
imp 16608 89
= 16388 17
imp 16610 89
all 16611
+ 498 127
+ 15640 142
= 16613 16614
imp 16615 89
all 16616
imp 16617 89
* 8 15608
+ 16619 127
= 11722 16620
spec 16616 8 2666
* 18 15635
+ 16623 142
= 3353 16624
* 5 15608
+ 16626 127
= 1 498
refl 412
law 16629
subst 16628 412 16627 2666 16630
* 17 15635
+ 16632 142
+ 16633 1
= 16634 16624
* 15635 5
= 1 16636
refl 16388
law 16638
subst 16637 16388 17 2666 16639
subst 1112 17 16388 16640 13070
+ 16633 16636
= 16642 1
* 1 6726
* 5 6726
+ 1674 127
+ 16645 16646
+ 5 16647
+ 5309 16648
+ 16644 16649
+ 1 16650
= 1 16624
= 16624 1
+ 16645 1674
+ 5 16654
+ 5309 16655
+ 16644 16656
+ 1 16657
+ 16658 127
* 5 6800
* 17 6800
+ 16661 8010
+ 17 16662
+ 413 16663
+ 16660 16664
+ 5 16665
+ 16666 142
= 16667 1
+ 16657 127
+ 1 16669
+ 16665 142
+ 5 16671
= 16672 8
= 16671 1
+ 16656 127
+ 16644 16675
+ 16664 142
+ 16660 16677
+ 16660 1
= 16678 16679
= 16677 1
+ 16655 127
+ 5309 16682
+ 16663 142
+ 413 16684
= 16685 12076
= 16684 1
+ 16654 127
+ 5 16688
+ 16662 142
+ 17 16690
= 16691 25
+ 16662 1
+ 16661 12133
= 16693 16694
* 412 498
* 127 16696
+ 16697 5
+ 16698 1
+ 16697 8
= 16699 16700
all 16701
spec 23 16645 2666
spec 16702 1674 16703
spec 16695 127 16704
refl 16689
law 16706
subst 16692 16688 16647 16705 16707
+ 16663 1
+ 17 16693
= 16709 16710
spec 3629 16654 3630
spec 16711 127 16712
subst 16687 16689 16648 16708 16713
refl 16683
law 16715
subst 16686 16682 16648 16714 16716
+ 16664 1
+ 413 16709
= 16718 16719
+ 8152 5
+ 16721 1
+ 8152 8
= 16722 16723
all 16724
spec 23 5309 2666
spec 16725 16655 16726
spec 16720 127 16727
subst 16681 16683 16649 16717 16728
refl 16676
law 16730
subst 16680 16675 16649 16729 16731
+ 16665 1
+ 16660 16718
= 16733 16734
* 17 16696
+ 16736 5
+ 16737 1
+ 16736 8
= 16738 16739
all 16740
spec 23 16644 2666
spec 16741 16656 16742
spec 16735 127 16743
subst 16674 16676 16650 16732 16744
refl 16670
law 16746
subst 16673 16669 16650 16745 16747
+ 16666 1
+ 5 16733
= 16749 16750
spec 22 16657 4439
spec 16751 127 16752
subst 16668 16670 16651 16748 16753
= 16624 8018
= 16623 1
+ 6726 275
+ 51 16757
* 13 16758
+ 6800 412
+ 51 16760
* 11556 16761
= 16762 1
+ 16644 5309
+ 1 16764
+ 16765 16655
+ 16660 413
+ 5 16767
+ 16768 16663
= 16769 1
+ 16764 16655
+ 1 16771
+ 16767 16663
+ 5 16773
= 16774 8
+ 16767 1
+ 16660 12076
= 16776 16777
spec 16741 5309 16742
spec 16778 16655 16779
refl 16772
law 16781
subst 16775 16771 16657 16780 16782
+ 16768 1
+ 5 16776
= 16784 16785
spec 22 16764 4439
spec 16786 16655 16787
subst 16770 16772 16658 16783 16788
* 1 16758
* 5 16758
+ 16790 16791
* 5 16761
* 17 16761
+ 16793 16794
= 16795 1
+ 16765 16791
+ 16768 16794
= 16798 16784
= 16794 1
* 5 16757
+ 3642 16801
* 17 16760
+ 3644 16803
= 16804 1
+ 5 16801
+ 17 16803
= 16807 25
+ 6800 1
* 17 16809
+ 16661 70
= 16810 16811
spec 3666 6726 3667
spec 16812 275 16813
refl 16806
law 16815
subst 16808 16801 16654 16814 16816
+ 1 16803
= 16804 16818
refl 16802
law 16820
subst 16819 3642 5 3650 16821
subst 16805 16806 16655 16817 16822
spec 3662 16757 3668
subst 16800 16802 16655 16823 16824
refl 16797
law 16826
subst 16799 16791 16655 16825 16827
+ 1 16794
= 16795 16829
= 16793 1
* 1 16757
+ 52 16832
* 5 16760
+ 3642 16834
= 16835 1
+ 1 16832
+ 5 16834
= 16838 8
* 5 16809
+ 16660 59
= 16840 16841
spec 73 6726 8784
spec 16842 275 16843
refl 16837
law 16845
subst 16839 16832 16764 16844 16846
+ 1 16834
= 16835 16848
refl 16833
law 16850
subst 16849 52 1 8771 16851
subst 16836 16837 16765 16847 16852
spec 8783 16757 8785
subst 16831 16833 16765 16853 16854
refl 16792
law 16856
subst 16830 16790 16765 16855 16857
subst 16796 16797 16766 16828 16858
* 11556 1
+ 59 70
= 16860 16861
spec 80 1 2666
spec 79 5 16863
spec 16862 16758 16864
subst 16763 16792 16766 16859 16865
subst 16763 16766 16658 16789 16866
* 13 15608
* 11556 15635
= 16869 16860
= 15635 1
+ 16757 51
+ 16760 51
= 16873 1
+ 51 275
+ 6726 16875
+ 6800 246
+ 51 16809
= 16877 16878
+ 16696 8
+ 16696 1
+ 5 16881
= 16880 16882
all 16883
spec 34 6726 2666
spec 16884 51 16885
spec 16879 275 16886
+ 275 51
+ 6726 16888
+ 412 51
+ 6800 16890
= 16891 16809
spec 11220 51 11221
refl 16889
law 16894
subst 16892 16888 16875 16893 16895
+ 16760 1
+ 6800 2736
= 16897 16898
+ 16696 5
+ 16900 1
= 16901 16880
all 16902
spec 23 6726 2666
spec 16903 275 16904
spec 16899 51 16905
subst 16874 16889 16876 16896 16906
subst 16874 16876 16758 16887 16907
s 16757
= 1 16873
+ 16757 0
s 16911
+ 16760 0
s 16913
= 16914 208
add0 16757
law 16916
refl 16912
law 16918
subst 16915 16911 16757 16917 16919
addS 16757 0
law 16921
subst 16874 16912 16909 16920 16922
refl 16872
law 16924
subst 16910 16872 16909 16923 16925
= 15635 208
= 15634 1
+ 51 142
* 16929 275
* 16875 412
= 16931 1
+ 275 6726
spec 11220 6726 11221
+ 5258 6726
* 51 412
+ 16936 6800
+ 1 6800
= 16937 16938
spec 56 275 2666
refl 16935
law 16941
subst 16939 5258 275 16940 16942
* 16875 1
+ 55 1321
= 16944 16945
spec 3518 142 3519
spec 16946 275 16947
subst 16932 16935 16933 16943 16948
subst 16932 16933 16757 16934 16949
= 15634 8037
= 276 1
+ 142 51
spec 8143 51 8144
= 1 16888
= 16888 1
s 11945
+ 275 0
s 16958
= 16959 208
add0 142
law 16961
refl 16957
law 16963
subst 16960 11945 142 16962 16964
addS 142 0
law 16966
subst 16956 16957 273 16965 16967
refl 16953
law 16969
subst 16955 16953 273 16968 16970
subst 16952 16953 16929 16954 16971
refl 15607
law 16973
subst 16951 273 16929 16972 16974
subst 16928 16930 16757 16950 16975
refl 15608
law 16977
subst 16927 15607 16757 16976 16978
subst 16871 16909 16872 16926 16979
subst 16871 16872 16758 16908 16980
refl 16868
law 16982
subst 16870 15608 16758 16981 16983
= 16623 15640
refl 16619
law 16986
subst 16985 8 13 4306 16987
subst 16756 16868 16759 16984 16988
subst 16756 16759 16658 16867 16989
refl 16620
law 16991
subst 16755 16619 16658 16990 16992
subst 16653 16659 16651 16754 16993
subst 16652 16620 16651 16994 16992
+ 16648 16765
+ 8010 142
+ 16661 16997
+ 17 16998
+ 16999 16768
= 17000 1
+ 5309 16647
+ 16644 17002
+ 1 17003
+ 5 17004
+ 413 16998
+ 16660 17006
+ 5 17007
+ 17 17008
= 17009 1
+ 5 17003
+ 1 17011
+ 17 17007
+ 5 17013
= 17014 8
= 17013 1
+ 5 17002
+ 16644 17017
+ 17 17006
+ 16660 17019
= 17020 16679
+ 17 12076
+ 413 25
= 17022 17023
spec 9295 5309 9296
spec 17024 16647 17025
refl 17018
law 17027
subst 17021 17017 16649 17026 17028
+ 17 16679
+ 16660 25
= 17030 17031
spec 9295 16644 9296
spec 17032 17002 17033
subst 17016 17018 16650 17029 17034
refl 17012
law 17036
subst 17015 17011 16650 17035 17037
spec 9295 1 9296
spec 32 17003 17039
subst 17010 17012 16651 17038 17040
+ 16647 16765
+ 5 17042
+ 16998 16768
+ 17 17044
= 17045 25
= 17044 1
+ 5309 16646
+ 16644 17048
+ 1 17049
+ 16645 17050
+ 413 16997
+ 16660 17052
+ 5 17053
+ 16661 17054
= 17055 1
+ 16645 17049
+ 1 17057
+ 16661 17053
+ 5 17059
= 17060 8
= 17059 1
+ 16645 17048
+ 16644 17063
+ 16661 17052
+ 16660 17065
= 17066 16679
+ 16661 12076
+ 16661 1
+ 413 17069
= 17068 17070
+ 16697 1
+ 5 17072
= 16700 17073
all 17074
spec 34 16645 2666
spec 17075 5309 17076
spec 17071 16646 17077
refl 17064
law 17079
subst 17067 17063 17002 17078 17080
+ 16661 16679
+ 16660 17069
= 17082 17083
spec 17075 16644 17076
spec 17084 17048 17085
subst 17062 17064 17003 17081 17086
refl 17058
law 17088
subst 17061 17057 17003 17087 17089
+ 16661 8
+ 5 17069
= 17091 17092
spec 17075 1 17076
spec 17093 17049 17094
subst 17056 17058 17004 17090 17095
+ 16646 16765
+ 16645 17097
+ 16997 16768
+ 16661 17099
= 17100 17069
= 17099 1
+ 16644 12074
+ 1 17103
+ 1674 17104
+ 413 142
+ 16660 17106
+ 5 17107
+ 8010 17108
= 17109 1
+ 1674 17103
+ 1 17111
+ 8010 17107
+ 5 17113
= 17114 8
= 17113 1
+ 1674 12074
+ 16644 17117
+ 8010 17106
+ 16660 17119
= 17120 16679
+ 8010 12076
+ 413 12133
= 17122 17123
+ 8079 8
+ 8079 1
+ 5 17126
= 17125 17127
all 17128
spec 34 1674 2666
spec 17129 5309 17130
spec 17124 127 17131
refl 17118
law 17133
subst 17121 17117 17048 17132 17134
+ 8010 16679
+ 16660 12133
= 17136 17137
spec 17129 16644 17130
spec 17138 12074 17139
subst 17116 17118 17049 17135 17140
refl 17112
law 17142
subst 17115 17111 17049 17141 17143
+ 8010 8
+ 5 12133
= 17145 17146
spec 17129 1 17130
spec 17147 17103 17148
subst 17110 17112 17050 17144 17149
+ 127 16765
+ 1674 17151
+ 142 16768
+ 8010 17153
= 17154 12133
= 17153 1
+ 127 16764
+ 1 17157
+ 142 16767
+ 5 17159
= 17160 8
= 17159 1
+ 16644 12087
+ 16660 12089
= 17164 16679
refl 17163
law 17166
subst 17165 12087 12074 12092 17167
+ 142 16679
+ 16660 143
= 17169 17170
+ 5 2647
= 5159 17172
all 17173
spec 34 127 2666
spec 17174 16644 17175
spec 17171 5309 17176
subst 17162 17163 17103 17168 17177
refl 17158
law 17179
subst 17161 17157 17103 17178 17180
spec 17174 1 17175
spec 12082 16764 17182
subst 17156 17158 17104 17181 17183
refl 17152
law 17185
subst 17155 17151 17104 17184 17186
+ 16997 1
+ 8010 143
= 17188 17189
+ 8079 5
+ 17191 1
= 17192 17125
all 17193
spec 23 1674 2666
spec 17194 127 17195
spec 17190 16765 17196
subst 17102 17152 17105 17187 17197
subst 17102 17105 17050 17150 17198
refl 17098
law 17200
subst 17101 17097 17050 17199 17201
+ 16998 1
+ 16661 17188
= 17203 17204
spec 16702 16646 16703
spec 17205 16765 17206
subst 17047 17098 17051 17202 17207
subst 17047 17051 17004 17096 17208
refl 17043
law 17210
subst 17046 17042 17004 17209 17211
+ 16999 1
+ 17 17203
= 17213 17214
spec 3629 16647 3630
spec 17215 16765 17216
subst 17001 17043 17005 17212 17217
subst 17001 17005 16651 17041 17218
+ 16648 16388
+ 16999 16636
= 17221 17213
= 16636 1
* 16758 1
* 16761 5
= 17225 1
* 16757 1
+ 55 17227
* 16760 5
+ 393 17229
= 17230 1
+ 1 17227
+ 5 17229
= 17233 8
= 17229 1
+ 7021 1321
* 6800 5
+ 17237 1476
= 17238 1
+ 16644 1321
+ 16660 1476
= 17241 16679
refl 17240
law 17243
subst 17242 1321 5309 12109 17244
= 17238 13312
= 17237 1
* 142 5309
* 275 413
= 17249 1
* 5143 275
* 1674 1
* 5 1321
= 17252 17253
spec 85 142 7091
spec 17254 275 17255
* 1234 275
* 1318 412
= 17258 8037
spec 6970 1 6971
refl 17257
law 17261
subst 17259 1234 5143 17260 17262
= 1 17258
spec 8683 1 8684
spec 7006 275 17265
subst 17264 17257 17248 17266 17262
subst 17250 17257 17251 17263 17267
subst 17250 17251 16644 17256 17268
* 275 1476
= 17270 1321
refl 7022
law 17272
subst 17271 1321 5309 12109 17273
* 6800 1
* 275 1478
= 17275 17276
spec 8683 275 8684
spec 17277 1 17278
subst 17247 7022 17248 17274 17279
subst 17247 17248 16644 17269 17280
refl 17236
law 17282
subst 17246 7021 16644 17281 17283
subst 17239 17240 16764 17245 17284
* 16760 1
+ 17275 1478
= 17286 17287
* 16900 1
* 16696 1
+ 17290 59
= 17289 17291
all 17292
spec 80 6726 2666
spec 17293 275 17294
spec 17288 1 17295
subst 17235 17236 16764 17285 17296
refl 17232
law 17298
subst 17234 17227 16764 17297 17299
+ 1 17229
= 17230 17301
refl 17228
law 17303
subst 17302 55 1 4308 17304
subst 17231 17232 16765 17300 17305
* 16761 1
+ 55 17286
= 17307 17308
spec 3518 16757 3519
spec 17309 1 17310
subst 17226 17228 16765 17306 17311
= 16636 64
subst 17313 15608 16758 16981 16639
subst 17223 17224 16765 17312 17314
refl 17220
law 17316
subst 17222 16388 16765 17315 17317
+ 1 16636
= 16642 17319
= 16633 1
= 16633 8018
= 16632 1
= 16632 70
refl 16626
law 17325
subst 17324 15608 16758 16981 17326
subst 17323 16791 16655 16825 17327
refl 16627
law 17329
subst 17322 16626 16655 17328 17330
subst 17321 16682 16648 16714 17331
+ 16627 16388
refl 17333
law 17334
subst 17320 16627 16648 17332 17335
subst 16643 17220 16996 17318 17336
subst 16643 16996 16651 17219 17337
subst 16643 16651 16620 16995 17338
subst 16635 16388 17 16641 17339
subst 16625 16627 412 16631 17340
mp 16621 16622 17341
intro 17342
mp 16618 2666 17343
intro 17344
gen 17345
mp 16612 2666 17346
intro 17347
dne 17348
mp 16609 2666 17349
intro 17350
gen 17351
mp 367 16605 17352
intro 17353
dne 17354
mp 812 16599 17355
intro 17356
intro 17357
intro 17358
gen 17359
gen 17360
gen 17361
gen 17362
gen 17363
mp 822 16592 17364
intro 17365
* 922 1261
+ 127 17367
= 17368 1
* 1 6683
* 127 127
* 17 17371
* 1 17372
+ 17 1864
+ 5 17374
+ 17373 17375
+ 7074 17376
+ 17370 17377
+ 64 17378
* 5 1261
+ 17380 127
* 17381 273
+ 17382 17
= 1 17383
= 17383 1
+ 17373 17374
+ 7074 17386
+ 17370 17387
+ 64 17388
+ 17389 5
* 5 1859
* 142 142
* 127 17392
* 5 17393
+ 127 4623
+ 17394 17395
+ 6974 17396
+ 17391 17397
+ 6914 17398
+ 17399 17
= 17400 1
+ 17388 5
+ 64 17402
+ 17398 17
+ 6914 17404
+ 6914 1
= 17405 17406
= 17404 1
+ 17387 5
+ 17370 17409
+ 17397 17
+ 17391 17411
+ 17391 1
= 17412 17413
= 17411 1
+ 17386 5
+ 7074 17416
+ 17396 17
+ 6974 17418
+ 6974 1
= 17419 17420
= 17418 1
+ 17374 5
+ 17373 17423
+ 17395 17
+ 17394 17425
+ 17394 1
= 17426 17427
= 17425 1
+ 5 1864
+ 17 17430
+ 127 25
+ 17 128
= 17432 17433
spec 12083 5 12084
spec 17434 1864 17435
+ 1864 5
+ 17 17437
+ 4623 17
+ 127 17439
= 17440 128
+ 4623 1
+ 1 4623
= 17442 17443
spec 15 1864 2666
spec 17444 5 17445
refl 17438
law 17447
subst 17441 17437 17430 17446 17448
+ 17395 1
+ 127 17442
= 17450 17451
spec 12100 1864 12101
spec 17452 5 17453
subst 17429 17438 17431 17449 17454
subst 17429 17431 17375 17436 17455
refl 17424
law 17457
subst 17428 17423 17375 17456 17458
+ 17396 1
+ 17394 17450
= 17460 17461
* 275 275
* 142 17463
* 17 17464
+ 17465 5
+ 17466 1
+ 17465 8
= 17467 17468
all 17469
spec 23 17373 2666
spec 17470 17374 17471
spec 17462 5 17472
subst 17422 17424 17376 17459 17473
refl 17417
law 17475
subst 17421 17416 17376 17474 17476
+ 17397 1
+ 6974 17460
= 17478 17479
* 17 6726
+ 17481 5
+ 17482 1
+ 17481 8
= 17483 17484
all 17485
spec 23 7074 2666
spec 17486 17386 17487
spec 17480 5 17488
subst 17415 17417 17377 17477 17489
refl 17410
law 17491
subst 17414 17409 17377 17490 17492
+ 17398 1
+ 17391 17478
= 17494 17495
* 17 1028
+ 17497 5
+ 17498 1
+ 17497 8
= 17499 17500
all 17501
spec 23 17370 2666
spec 17502 17387 17503
spec 17496 5 17504
subst 17408 17410 17378 17493 17505
refl 17403
law 17507
subst 17407 17402 17378 17506 17508
+ 17399 1
+ 6914 17494
= 17510 17511
+ 17437 1
+ 1864 8
= 17513 17514
all 17515
spec 23 64 2666
spec 17516 17388 17517
spec 17512 5 17518
subst 17401 17403 17379 17509 17519
= 17383 42
= 17382 1
+ 7074 17
+ 64 17523
* 17524 3361
+ 6974 127
+ 6914 17526
* 17527 16929
= 17528 1
+ 64 17370
+ 17530 17387
+ 6914 17391
+ 17532 1
+ 6914 17413
= 17533 17534
spec 17516 17370 17517
spec 17535 17387 17536
* 64 3361
* 17523 3361
+ 17538 17539
* 6914 16929
* 17526 16929
+ 17541 17542
= 17543 1
+ 17530 17539
+ 17532 17542
= 17546 17533
= 17542 1
+ 7074 17373
+ 17549 17374
+ 6974 17394
+ 17551 1
+ 6974 17427
= 17552 17553
spec 17486 17373 17487
spec 17554 17374 17555
* 7074 3361
* 17 3361
+ 17557 17558
* 6974 16929
* 127 16929
+ 17560 17561
= 17562 1
+ 17549 17558
+ 17551 17561
= 17565 17552
= 17561 1
+ 3644 1864
+ 5894 4623
= 17569 17443
refl 17568
law 17571
subst 17570 3644 17 6487 17572
* 127 246
+ 5894 651
= 17574 17575
* 142 8
+ 1232 1234
= 17577 17578
all 17579
spec 74 17 2666
spec 17580 51 17581
spec 17576 127 17582
subst 17567 17568 17374 17573 17583
refl 17564
law 17585
subst 17566 17558 17374 17584 17586
+ 1 17561
= 17562 17588
= 17560 1
* 7074 51
* 7074 127
+ 17591 17592
* 6974 51
* 6974 142
+ 17594 17595
= 17596 1
+ 7074 17592
+ 6974 17595
= 17599 17420
= 17595 1
* 1864 127
* 1 17602
* 4623 142
* 5 17604
= 17605 59
spec 7143 127 7144
refl 17603
law 17608
subst 17606 17602 17372 17607 17609
* 6974 1
* 5 7141
= 17611 17612
spec 85 1864 7091
spec 17613 127 17614
subst 17601 17603 17373 17610 17615
refl 17598
law 17617
subst 17600 17592 17373 17616 17618
+ 1 17595
= 17596 17620
spec 53 7074 2666
refl 17593
law 17623
subst 17621 17591 7074 17622 17624
subst 17597 17598 17549 17619 17625
* 6974 246
+ 17594 17611
= 17627 17628
* 17481 8
* 17481 5
* 17481 1
+ 17631 17632
= 17630 17633
all 17634
spec 74 7074 2666
spec 17635 51 17636
spec 17629 127 17637
subst 17590 17593 17549 17626 17638
refl 17559
law 17640
subst 17589 17557 17549 17639 17641
subst 17563 17564 17550 17587 17642
* 17526 1
+ 17611 651
= 17644 17645
* 17482 1
+ 17632 59
= 17647 17648
all 17649
spec 80 7074 2666
spec 17650 17 17651
spec 17646 3361 17652
subst 17548 17559 17550 17643 17653
subst 17548 17550 17387 17556 17654
refl 17545
law 17656
subst 17547 17539 17387 17655 17657
+ 1 17542
= 17543 17659
= 17541 1
* 64 51
* 64 127
+ 17662 17663
* 6914 51
* 6914 142
+ 17665 17666
= 17667 1
+ 64 17663
+ 6914 17666
= 17670 17406
* 6914 1
* 5 70
= 17672 17673
spec 85 5 7091
spec 17674 127 17675
refl 17669
law 17677
subst 17671 17663 17370 17676 17678
+ 1 17666
= 17667 17680
spec 53 64 2666
refl 17664
law 17683
subst 17681 17662 64 17682 17684
subst 17668 17669 17530 17679 17685
* 6914 246
+ 17665 17672
= 17687 17688
* 1864 8
* 1864 5
+ 17691 7113
= 17690 17692
all 17693
spec 74 64 2666
spec 17694 51 17695
spec 17689 127 17696
subst 17661 17664 17530 17686 17697
refl 17540
law 17699
subst 17660 17538 17530 17698 17700
subst 17544 17545 17531 17658 17701
* 17527 1
+ 17672 17644
= 17703 17704
* 17437 1
+ 7113 59
= 17706 17707
all 17708
spec 80 64 2666
spec 17709 17523 17710
spec 17705 3361 17711
subst 17529 17540 17531 17702 17712
subst 17529 17531 17389 17537 17713
* 17524 296
* 17527 273
= 17716 17703
= 273 1
spec 8019 51 8020
= 1 16953
= 16953 1
= 16957 208
refl 3406
law 17723
subst 17722 3405 127 10963 17724
addS 127 0
law 17726
subst 17721 3406 296 17725 17727
refl 3366
law 17729
subst 17720 3366 296 17728 17730
subst 17718 3366 3361 17719 17731
refl 17715
law 17733
subst 17717 296 3361 17732 17734
* 1 273
= 17382 17736
= 17381 1
+ 64 7074
+ 17739 17
+ 6914 6974
+ 17741 1
+ 6914 17420
= 17742 17743
spec 17516 7074 17517
spec 17744 17 17745
= 17381 3353
= 17380 1
* 1 17430
* 5 25
+ 6914 59
= 17750 17751
spec 73 5 8784
spec 17752 1864 17753
= 17380 59
= 1261 1
= 1261 42
refl 791
law 17758
subst 17757 705 1864 7083 17759
subst 17756 17437 17430 17446 17760
refl 794
law 17762
subst 17755 791 17430 17761 17763
subst 17748 17749 17739 17754 17764
refl 795
law 17766
subst 17747 794 17739 17765 17767
subst 17738 17740 17524 17746 17768
refl 796
law 17770
subst 17737 795 17524 17769 17771
subst 17522 17715 17525 17735 17772
subst 17522 17525 17389 17714 17773
refl 797
law 17775
subst 17521 796 17389 17774 17776
subst 17385 17390 17379 17520 17777
subst 17384 797 17379 17778 17776
+ 17373 17430
+ 7074 17780
+ 17370 17781
+ 64 17782
+ 17 17783
+ 17 4623
+ 17394 17785
+ 6974 17786
+ 17391 17787
+ 6914 17788
+ 127 17789
= 17790 1
+ 17 17782
+ 64 17792
+ 127 17788
+ 6914 17794
= 17795 17406
= 17794 1
+ 17 17781
+ 17370 17798
+ 127 17787
+ 17391 17800
= 17801 17413
= 17800 1
+ 17 17780
+ 7074 17804
+ 127 17786
+ 6974 17806
= 17807 17420
= 17806 1
+ 17373 17431
+ 127 17785
+ 17394 17811
= 17812 17427
refl 17810
law 17814
subst 17813 17431 17375 17436 17815
+ 127 17427
+ 17394 128
= 17817 17818
spec 12083 17373 12084
spec 17819 17430 17820
subst 17809 17810 17376 17816 17821
refl 17805
law 17823
subst 17808 17804 17376 17822 17824
+ 127 17420
+ 6974 128
= 17826 17827
spec 12083 7074 12084
spec 17828 17780 17829
subst 17803 17805 17377 17825 17830
refl 17799
law 17832
subst 17802 17798 17377 17831 17833
+ 127 17413
+ 17391 128
= 17835 17836
spec 12083 17370 12084
spec 17837 17781 17838
subst 17797 17799 17378 17834 17839
refl 17793
law 17841
subst 17796 17792 17378 17840 17842
+ 127 17406
+ 6914 128
= 17844 17845
spec 12083 64 12084
spec 17846 17782 17847
subst 17791 17793 17379 17843 17848
= 17368 128
= 17367 1
+ 1 597
+ 51 17852
* 17853 17430
+ 5 6684
+ 51 17855
* 17856 17785
= 17857 1
+ 17370 17549
+ 64 17859
+ 17430 17860
+ 17391 17551
+ 6914 17862
+ 17785 17863
= 17864 1
+ 17373 1864
+ 7074 17866
+ 17370 17867
+ 64 17868
+ 5 17869
+ 17394 4623
+ 6974 17871
+ 17391 17872
+ 6914 17873
+ 17 17874
= 17875 1
+ 5 17868
+ 64 17877
+ 17 17873
+ 6914 17879
= 17880 17406
= 17879 1
+ 5 17867
+ 17370 17883
+ 17 17872
+ 17391 17885
= 17886 17413
= 17885 1
+ 5 17866
+ 7074 17889
+ 17 17871
+ 6974 17891
= 17892 17420
+ 17 17427
+ 17394 25
= 17894 17895
spec 9295 17373 9296
spec 17896 1864 17897
refl 17890
law 17899
subst 17893 17889 17780 17898 17900
+ 17 17420
+ 6974 25
= 17902 17903
spec 9295 7074 9296
spec 17904 17866 17905
subst 17888 17890 17781 17901 17906
refl 17884
law 17908
subst 17887 17883 17781 17907 17909
+ 17 17413
+ 17391 25
= 17911 17912
spec 9295 17370 9296
spec 17913 17867 17914
subst 17882 17884 17782 17910 17915
refl 17878
law 17917
subst 17881 17877 17782 17916 17918
+ 17 17406
+ 6914 25
= 17920 17921
spec 9295 64 9296
spec 17922 17868 17923
subst 17876 17878 17783 17919 17924
+ 1864 17860
+ 5 17926
+ 4623 17863
+ 17 17928
= 17929 25
= 17928 1
+ 1864 17859
+ 64 17932
+ 4623 17862
+ 6914 17934
= 17935 17406
= 17934 1
+ 1864 17549
+ 17370 17938
+ 4623 17551
+ 17391 17940
= 17941 17413
= 17940 1
+ 1864 17373
+ 7074 17944
+ 4623 17394
+ 6974 17946
= 17947 17420
spec 17444 17373 17445
refl 17945
law 17950
subst 17948 17944 17866 17949 17951
+ 4623 17420
+ 6974 17442
= 17953 17954
+ 6726 8
+ 6726 1
+ 5 17957
= 17956 17958
all 17959
spec 34 1864 2666
spec 17960 7074 17961
spec 17955 17373 17962
subst 17943 17945 17867 17952 17963
refl 17939
law 17965
subst 17942 17938 17867 17964 17966
+ 4623 17413
+ 17391 17442
= 17968 17969
spec 17960 17370 17961
spec 17970 17549 17971
subst 17937 17939 17868 17967 17972
refl 17933
law 17974
subst 17936 17932 17868 17973 17975
+ 4623 17406
+ 6914 17442
= 17977 17978
spec 17960 64 17961
spec 17979 17859 17980
subst 17931 17933 17869 17976 17981
refl 17927
law 17983
subst 17930 17926 17869 17982 17984
+ 17785 1
+ 17 17442
= 17986 17987
spec 3629 1864 3630
spec 17988 17860 17989
subst 17865 17927 17870 17985 17990
subst 17865 17870 17783 17925 17991
* 51 17430
* 17852 17430
+ 17993 17994
* 51 17785
* 17855 17785
+ 17996 17997
= 17998 1
+ 17430 17994
+ 17785 17997
= 18001 17986
= 17997 1
+ 17370 17373
+ 17739 18004
+ 17391 17394
+ 17741 18006
= 18007 1
+ 7074 18004
+ 64 18009
+ 6974 18006
+ 6914 18011
= 18012 17406
+ 6974 17413
+ 17391 17420
= 18014 18015
+ 17481 1
+ 5 18017
= 17484 18018
all 18019
spec 34 7074 2666
spec 18020 17370 18021
spec 18016 17373 18022
refl 18010
law 18024
subst 18013 18009 17859 18023 18025
spec 17744 18004 17745
subst 18008 18010 17860 18026 18027
* 597 17430
+ 17749 18029
* 5 17785
* 6684 17785
+ 18031 18032
= 18033 1
+ 17739 18029
+ 17741 18032
= 18036 17742
= 18032 1
* 597 5
* 597 1864
+ 18039 18040
* 6684 17
* 6684 4623
+ 18042 18043
= 18044 1
+ 17370 18040
+ 17391 18043
= 18047 17413
= 18043 1
* 127 1864
* 1 18050
* 142 4623
* 5 18052
= 18053 59
= 18052 1
* 705 127
* 1260 142
= 18057 5143
refl 18056
law 18059
subst 18058 705 1864 7083 18060
= 1 18057
* 142 651
= 7061 18063
spec 7007 17 7008
spec 18064 127 18065
subst 18062 18056 18050 18066 18060
subst 18055 18056 17602 18061 18067
subst 18055 17602 17372 17607 18068
refl 18051
law 18070
subst 18054 18050 17372 18069 18071
spec 7090 1864 7092
subst 18049 18051 17373 18072 18073
refl 18046
law 18075
subst 18048 18040 17373 18074 18076
+ 1 18043
= 18044 18078
= 18042 1
* 1 163
* 5 161
= 18082 59
refl 18081
law 18084
subst 18083 163 6683 6997 18085
spec 7090 5 7092
subst 18080 18081 17370 18086 18087
refl 18041
law 18089
subst 18079 18039 17370 18088 18090
subst 18045 18046 18004 18077 18091
* 6684 25
+ 18042 7088
= 18093 18094
* 1854 8
* 1854 5
* 1854 1
+ 18097 18098
= 18096 18099
all 18100
spec 74 597 2666
spec 18101 5 18102
spec 18095 1864 18103
subst 18038 18041 18004 18092 18104
refl 18035
law 18106
subst 18037 18029 18004 18105 18107
+ 1 18032
= 18033 18109
refl 18030
law 18111
subst 18110 17749 17739 17754 18112
subst 18034 18035 18005 18108 18113
* 17855 1
+ 59 7088
= 18115 18116
spec 79 597 16863
spec 18117 17430 18118
subst 18003 18030 18005 18114 18119
subst 18003 18005 17860 18028 18120
refl 18000
law 18122
subst 18002 17994 17860 18121 18123
+ 1 17997
= 17998 18125
= 17996 1
* 51 1864
+ 393 18128
* 51 4623
+ 3479 18130
= 18131 1
+ 5 18128
+ 17 18130
= 18134 25
spec 56 1864 2666
refl 18133
law 18137
subst 18135 18128 1864 18136 18138
+ 1 18130
= 18131 18140
refl 18129
law 18142
subst 18141 393 5 3502 18143
subst 18132 18133 17430 18139 18144
* 51 25
+ 3479 55
= 18146 18147
spec 5180 5 5181
spec 18148 1864 18149
subst 18127 18129 17430 18145 18150
refl 17995
law 18152
subst 18126 17993 17430 18151 18153
subst 17999 18000 17861 18124 18154
* 17856 1
+ 55 18115
= 18156 18157
spec 3518 17852 3519
spec 18158 17430 18159
subst 17858 17995 17861 18155 18160
subst 17858 17861 17783 17992 18161
* 17853 791
* 17856 1261
= 18164 18156
refl 18163
law 18166
subst 18165 791 17430 17761 18167
* 1 1261
= 17367 18169
= 922 1
+ 17852 51
+ 17855 51
= 18173 1
+ 51 597
+ 1 18175
spec 4422 597 4424
+ 597 51
+ 1 18178
+ 6684 51
+ 5 18180
= 18181 8
+ 6684 1
+ 1 6684
= 18183 18184
spec 15 597 2666
spec 18185 51 18186
refl 18179
law 18188
subst 18182 18178 18175 18187 18189
+ 17855 1
+ 5 18183
= 18191 18192
spec 22 597 4439
spec 18193 51 18194
subst 18174 18179 18176 18190 18195
subst 18174 18176 17853 18177 18196
s 17852
= 1 18173
+ 17852 0
s 18200
+ 17855 0
s 18202
= 18203 208
add0 17852
law 18205
refl 18201
law 18207
subst 18204 18200 17852 18206 18208
addS 17852 0
law 18210
subst 18174 18201 18198 18209 18211
refl 18172
law 18213
subst 18199 18172 18198 18212 18214
= 922 208
= 281 1
* 3361 1
* 16929 5
= 18219 1
+ 55 651
+ 393 1232
= 18222 1
+ 1 651
+ 5 1232
= 18225 8
refl 18224
law 18227
subst 18226 651 597 7097 18228
+ 1 1232
= 18222 18230
refl 18221
law 18232
subst 18231 55 1 4308 18233
subst 18223 18224 17852 18229 18234
* 16929 1
+ 55 1234
= 18236 18237
spec 3518 127 3519
spec 18238 1 18239
subst 18220 18221 17852 18235 18240
= 281 64
refl 301
law 18243
subst 18242 296 3361 17732 18244
subst 18217 18218 17852 18241 18245
refl 790
law 18247
subst 18216 301 17852 18246 18248
subst 18171 18198 18172 18215 18249
subst 18171 18172 17853 18197 18250
refl 792
law 18252
subst 18170 790 17853 18251 18253
subst 17851 18163 17854 18168 18254
subst 17851 17854 17783 18162 18255
refl 793
law 18257
subst 17850 792 17783 18256 18258
subst 17369 17784 17379 17849 18259
subst 17369 17379 797 17779 18260
gen 18261
gen 18262
gen 18263
gen 18264
mp 802 17366 18265
intro 18266
imp 771 16193
all 18268
imp 18269 89
all 18270
imp 18271 89
imp 219 18272
all 18273
spec 18273 1 2666
spec 107 1 2666
mp 107 18275 18276
intro 18277
imp 313 16193
all 18279
imp 18280 89
all 18281
imp 18282 89
imp 269 18283
imp 18273 18284
all 18285
= 7 0
imp 18287 89
all 18288
imp 18289 89
imp 18290 780
all 18291
imp 18292 89
all 18293
imp 18294 89
imp 112 18295
ind 18273
s 12723
* 18298 1
* 329 0
s 18300
= 18299 18301
imp 18302 89
all 18303
imp 18304 89
imp 18290 18305
all 18306
spec 18293 0 2666
spec 196 1 2666
imp 112 201
imp 411 18310
spec 7306 0 7307
spec 18311 1 18312
mp 18290 18313 2666
mp 112 18314 12286
mp 195 18309 18315
intro 18316
dne 18317
intro 18318
gen 18319
mp 18307 18308 18320
intro 18321
intro 18322
mp 18296 18297 18323
spec 16135 5 16136
mp 117 18325 16138
mp 269 18326 2666
mp 219 2666 18327
* 15635 17
s 18329
= 16203 18330
imp 18331 89
all 18332
imp 18333 89
imp 5345 18334
all 18335
imp 18336 89
all 18337
imp 18338 89
* 732 5
= 18340 16389
imp 18341 89
all 18342
imp 18343 89
imp 18344 89
all 18345
* 846 5
= 18347 16401
imp 18348 89
all 18349
imp 18350 89
imp 18351 89
all 18352
imp 18353 89
imp 1084 18354
imp 11697 18355
imp 15633 18356
imp 1450 18357
imp 4111 2285
imp 250 18359
all 18360
* 941 5
s 16427
= 18362 18363
imp 18364 89
all 18365
imp 18366 89
imp 18367 89
all 18368
imp 18369 89
imp 269 18370
imp 7278 18371
imp 18361 18372
imp 7382 18373
all 18374
imp 720 2610
imp 250 18376
all 18377
* 973 5
* 14975 1
s 18380
= 18379 18381
imp 18382 89
all 18383
imp 18384 89
imp 18385 89
all 18386
imp 18387 89
imp 269 18388
imp 256 18389
imp 18378 18390
imp 7420 18391
all 18392
all 18393
spec 748 127 2666
spec 18394 17 18395
spec 18375 17 18396
spec 18358 5 18397
mp 716 18398 2666
mp 727 18399 2666
mp 7176 18400 11736
mp 995 18401 2666
* 16532 17
s 18403
= 16560 18404
imp 18405 89
all 18406
imp 18407 89
imp 13696 18408
all 18409
imp 18410 89
all 18411
imp 18412 89
= 7 493
imp 18414 89
all 18415
imp 18416 89
* 15890 1
* 15921 17
s 18419
= 18418 18420
imp 18421 89
all 18422
imp 18423 89
imp 18417 18424
all 18425
imp 18426 89
all 18427
imp 18428 89
* 142 18404
+ 18430 17
* 16532 18431
s 18432
= 16560 18433
imp 18434 89
all 18435
imp 18436 89
imp 13696 18437
all 18438
* 17 16389
+ 18440 1
spec 18427 18441 2666
* 973 1
= 18443 5
imp 18444 89
all 18445
imp 18446 89
s 16636
* 16257 18448
* 127 18448
+ 18450 5
* 15635 18451
s 18452
= 1 18433
* 16532 1
s 18455
* 142 18456
+ 18457 1
* 16532 18458
s 18459
* 16534 18456
= 18460 18461
* 15921 1
s 18463
* 5 18464
+ 18465 1
* 15921 18466
s 18467
* 15921 5
s 18469
* 18470 18464
= 18468 18471
all 18472
spec 759 15635 2666
spec 18473 127 18474
spec 18462 5 18475
refl 18453
law 18477
subst 18454 18453 18449 18476 18478
imp 7606 89
* 16534 18404
= 16560 18481
imp 18482 89
all 18483
imp 18484 89
* 15921 275
s 18486
= 18443 18487
imp 18488 89
all 18489
imp 18490 89
* 18487 5
= 18443 18492
imp 18493 89
all 18494
imp 18495 89
imp 18491 18496
= 16484 17
imp 18498 89
all 18499
imp 18500 89
= 16484 69
imp 18502 89
all 18503
imp 18504 89
imp 18501 18505
all 18506
* 208 412
s 18508
spec 662 18509 2666
spec 18507 16257 18510
spec 18497 18448 18511
= 18418 18487
imp 18513 89
all 18514
imp 18515 89
imp 2775 18516
spec 18517 1 2666
spec 224 142 6103
spec 664 142 7288
mp 13696 18520 2666
mp 15112 18519 18521
mp 18480 18522 2666
mp 1269 18518 18523
mp 16564 18512 18524
mp 18485 2666 18525
intro 18526
* 15921 127
s 18528
* 18487 18529
= 18418 18530
imp 18531 89
all 18532
imp 18533 89
subst 1151 1 142 2666 3918
* 493 550
s 18536
* 18537 1
= 18538 5
imp 18539 89
all 18540
imp 18541 89
* 18448 16257
= 1 18481
* 16534 1
* 1 16534
= 18545 18546
spec 66 16257 2666
spec 18547 18448 18548
refl 18449
law 18550
subst 18544 18449 18543 18549 18551
* 14945 1
= 18553 18404
imp 18554 89
all 18555
imp 18556 89
= 18538 18529
imp 18558 89
all 18559
imp 18560 89
* 18529 5
= 18538 18562
imp 18563 89
all 18564
imp 18565 89
imp 18561 18566
* 2020 978
s 18568
* 18569 1
= 18570 17
imp 18571 89
all 18572
imp 18573 89
= 18570 69
imp 18575 89
all 18576
imp 18577 89
imp 18574 18578
all 18579
spec 662 14916 2666
spec 18580 18448 18581
spec 18567 16257 18582
* 14916 17
= 18584 18448
spec 18555 17 2666
mp 18585 18586 2666
intro 18587
mp 18557 18583 18588
subst 18542 18543 18449 18552 18589
subst 18534 142 1 18535 18590
mp 18485 2666 18591
intro 18592
mp 18480 18527 18593
intro 18594
dne 18595
subst 18447 18449 18453 18479 18596
intro 18597
gen 18598
mp 18439 18442 18599
intro 18600
mp 18429 2666 18601
intro 18602
gen 18603
mp 18343 2666 18604
intro 18605
dne 18606
mp 18413 2666 18607
intro 18608
gen 18609
mp 18346 18402 18610
intro 18611
dne 18612
mp 18339 2666 18613
intro 18614
gen 18615
mp 18271 18328 18616
intro 18617
dne 18618
intro 18619
intro 18620
gen 18621
mp 18286 18324 18622
mp 18274 18278 18623
intro 18624
intro 18625
gen 18626
gen 18627
mp 789 18267 18628
intro 18629
s 163
* 17 18631
+ 18632 5
* 127 18633
s 18634
= 18635 1
* 17 17
* 5 18637
* 1 18638
+ 3553 6914
+ 18639 18640
+ 51 18641
s 705
* 18643 18631
= 1 18644
= 18644 1
+ 51 6914
+ 51 3553
* 18647 18648
+ 51 1864
+ 51 6683
* 18650 18651
= 18652 1
+ 18639 6914
+ 18648 18654
* 5 17372
+ 18656 1864
+ 18651 18657
= 18658 1
+ 3553 18654
+ 51 18660
+ 6683 18657
+ 51 18662
= 18663 246
+ 18656 1
+ 6683 18665
+ 6683 1
+ 18656 18667
= 18666 18668
+ 1859 8
+ 1859 1
+ 5 18671
= 18670 18672
all 18673
spec 34 3553 2666
spec 18674 18639 18675
spec 18669 6914 18676
refl 18661
law 18678
subst 18664 18660 18641 18677 18679
+ 18651 1
+ 51 18667
= 18681 18682
spec 3349 3553 3350
spec 18683 18654 18684
subst 18659 18661 18642 18680 18685
* 51 18648
* 6914 18648
+ 18687 18688
* 51 18651
* 1864 18651
+ 18690 18691
= 18692 1
+ 18648 18688
+ 18651 18691
= 18695 18681
= 18691 1
+ 6914 18639
+ 1864 1
+ 1 1864
= 18699 18700
spec 15 6914 2666
spec 18701 18639 18702
* 6914 3553
+ 17665 18704
* 1864 51
* 1864 6683
+ 18706 18707
= 18708 1
+ 6914 18704
+ 1864 18707
= 18711 18699
= 18707 1
* 1 18637
* 5 18714
* 5 17371
* 17 18716
= 18717 1
* 64 18637
spec 17674 18637 17675
* 59 18637
* 69 17371
* 1 17371
= 18722 18723
= 70 3553
spec 66 5 2666
spec 18725 1 18726
refl 18721
law 18728
subst 18724 59 64 18727 18729
= 1 18722
spec 6989 1 6990
spec 84 18637 18732
subst 18731 18721 18715 18733 18729
subst 18718 18721 18719 18730 18734
subst 18718 18719 18639 18720 18735
* 17 3553
* 5 18737
* 127 6683
* 17 18739
= 18740 70
= 18739 1
* 3553 17
spec 7120 17 7121
* 70 17
* 163 127
= 18746 597
refl 18745
law 18748
subst 18747 70 3553 6574 18749
= 1 18746
spec 6988 17 7131
subst 18751 18745 18737 18752 18749
subst 18742 18745 18743 18750 18753
subst 18742 18743 18714 18744 18754
refl 18738
law 18756
subst 18741 18737 18714 18755 18757
spec 8156 3553 8157
subst 18713 18738 18715 18758 18759
subst 18713 18715 18639 18736 18760
refl 18710
law 18762
subst 18712 18704 18639 18761 18763
+ 1 18707
= 18708 18765
spec 53 6914 2666
refl 18705
law 18768
subst 18766 17665 6914 18767 18769
subst 18709 18710 18698 18764 18770
* 1864 246
+ 18706 7113
= 18772 18773
* 4623 8
+ 6976 7141
= 18775 18776
all 18777
spec 74 6914 2666
spec 18778 51 18779
spec 18774 3553 18780
subst 18697 18705 18698 18771 18781
subst 18697 18698 18654 18703 18782
refl 18694
law 18784
subst 18696 18688 18654 18783 18785
+ 1 18691
= 18692 18787
= 18690 1
* 51 3553
+ 5801 18790
* 51 6683
+ 5801 18792
= 18793 1
+ 51 18790
+ 51 18792
= 18796 246
spec 56 3553 2666
refl 18795
law 18799
subst 18797 18790 3553 18798 18800
+ 1 18792
= 18793 18802
refl 18791
law 18804
subst 18803 5801 51 5806 18805
subst 18794 18795 18648 18801 18806
spec 5818 3553 5819
subst 18789 18791 18648 18807 18808
refl 18689
law 18810
subst 18788 18687 18648 18809 18811
subst 18693 18694 18655 18786 18812
* 18650 1
+ 55 7113
= 18814 18815
spec 3518 6914 3519
spec 18816 18648 18817
subst 18653 18689 18655 18813 18818
subst 18653 18655 18642 18686 18819
* 18647 750
* 18650 18631
= 18822 18814
= 18631 1
+ 3553 51
+ 1 6683
= 18667 18826
spec 15 3553 2666
spec 18827 51 18828
s 3553
+ 6683 51
= 1 18831
= 18831 1
+ 3553 0
s 18834
+ 6683 0
s 18836
= 18837 208
add0 3553
law 18839
refl 18835
law 18841
subst 18838 18834 3553 18840 18842
addS 3553 0
law 18844
subst 18833 18835 18830 18843 18845
refl 18825
law 18847
subst 18832 18825 18830 18846 18848
= 18631 208
refl 750
law 18851
subst 18850 70 3553 6574 18852
subst 18824 18830 18825 18849 18853
subst 18824 18825 18648 18829 18854
refl 18821
law 18856
subst 18823 750 18648 18855 18857
* 1 18631
= 18644 18859
= 18643 1
+ 6914 51
spec 18701 51 18702
s 6914
+ 1864 51
= 1 18865
= 18865 1
+ 6914 0
s 18868
+ 1864 0
s 18870
= 18871 208
add0 6914
law 18873
refl 18869
law 18875
subst 18872 18868 6914 18874 18876
addS 6914 0
law 18878
subst 18867 18869 18864 18877 18879
refl 18862
law 18881
subst 18866 18862 18864 18880 18882
= 18643 208
refl 755
law 18885
subst 18884 69 6914 8162 18886
subst 18861 18864 18862 18883 18887
subst 18861 18862 18647 18863 18888
refl 756
law 18890
subst 18860 755 18647 18889 18891
subst 18646 18821 18649 18858 18892
subst 18646 18649 18642 18820 18893
subst 18645 756 18642 18894 18891
+ 18641 51
+ 6683 1864
+ 18656 18897
+ 18898 51
= 18899 1
+ 51 18640
+ 18639 18901
+ 18656 246
+ 51 18665
= 18903 18904
* 17 17393
+ 18906 8
+ 18906 1
+ 5 18908
= 18907 18909
all 18910
spec 34 18639 2666
spec 18911 51 18912
spec 18905 18640 18913
+ 18640 51
+ 18639 18915
+ 18897 51
+ 18656 18917
= 18918 18665
= 18917 1
+ 3553 18647
+ 6683 246
= 18922 18682
spec 18674 51 18675
spec 18923 6914 18924
+ 3553 18862
+ 6683 18865
= 18927 18667
refl 18926
law 18929
subst 18928 18862 18647 18863 18930
+ 18897 1
+ 6683 18699
= 18932 18933
+ 1859 5
+ 18935 1
= 18936 18670
all 18937
spec 23 3553 2666
spec 18938 6914 18939
spec 18934 51 18940
subst 18920 18926 18921 18931 18941
subst 18920 18921 18901 18925 18942
refl 18916
law 18944
subst 18919 18915 18901 18943 18945
+ 18898 1
+ 18656 18932
= 18947 18948
+ 18906 5
+ 18950 1
= 18951 18907
all 18952
spec 23 18639 2666
spec 18953 18640 18954
spec 18949 51 18955
subst 18900 18916 18902 18946 18956
subst 18900 18902 18642 18914 18957
s 18641
= 1 18899
+ 18641 0
s 18961
+ 18898 0
s 18963
= 18964 208
add0 18641
law 18966
refl 18962
law 18968
subst 18965 18961 18641 18967 18969
addS 18641 0
law 18971
subst 18900 18962 18959 18970 18972
refl 18896
law 18974
subst 18960 18896 18959 18973 18975
= 18635 208
= 18634 1
* 1 6914
+ 18979 5
+ 1 18980
* 17 18981
* 5 1864
+ 18983 17
+ 5 18984
* 127 18985
= 18986 1
* 17 18980
+ 70 18988
* 127 18984
+ 163 18990
= 18991 1
+ 3553 18988
+ 6683 18990
= 18994 18667
= 18990 1
* 17 18979
+ 18997 69
* 127 18983
+ 18999 705
= 19000 1
+ 18639 69
+ 18656 705
= 19003 18665
refl 19002
law 19005
subst 19004 69 6914 8162 19006
+ 1 705
= 19000 19008
= 18999 1
* 17 6914
* 1 19011
* 5 18050
= 19013 59
= 18050 1
* 6914 17
spec 8156 17 8157
* 69 17
= 18056 597
refl 19018
law 19020
subst 19019 69 6914 8162 19021
= 1 18056
spec 8167 17 8168
subst 19023 19018 19011 19024 19021
subst 19015 19018 19016 19022 19025
subst 19015 19016 18638 19017 19026
refl 19012
law 19028
subst 19014 19011 18638 19027 19029
* 3553 6914
spec 7120 6914 7121
* 70 6914
* 163 1864
= 19034 7074
refl 19033
law 19036
subst 19035 70 3553 6574 19037
= 1 19034
spec 6988 6914 7131
subst 19039 19033 18997 19040 19037
subst 19010 19033 19031 19038 19041
subst 19010 19031 19012 19032 19042
subst 19010 19012 18639 19030 19043
refl 18998
law 19045
subst 19009 18997 18639 19044 19046
subst 19001 19002 18654 19007 19047
+ 18983 1
* 127 19049
+ 18999 651
= 19050 19051
spec 17580 18979 17581
spec 19052 5 19053
subst 18996 18998 18654 19048 19054
refl 18993
law 19056
subst 18995 18988 18654 19055 19057
+ 1 18990
= 18991 19059
refl 18989
law 19061
subst 19060 70 3553 6574 19062
subst 18992 18993 18660 19058 19063
spec 17580 1 17581
spec 3665 18980 19065
subst 18987 18989 18660 19064 19066
subst 18987 18660 18641 18677 19067
= 18634 651
= 18633 1
+ 18980 1
+ 18984 5
= 19072 1
+ 18979 13
+ 18983 8
+ 5 19049
= 19075 19076
* 17 4623
+ 19078 8
+ 19078 1
+ 5 19080
= 19079 19081
all 19082
spec 34 18979 2666
spec 19083 1 19084
spec 19077 5 19085
+ 18979 8
+ 18983 18
= 19088 19049
refl 19087
law 19090
subst 19089 8 13 4306 19091
+ 18984 1
+ 18983 25
= 19093 19094
+ 19078 5
+ 19096 1
= 19097 19079
all 19098
spec 23 18979 2666
spec 19099 5 19100
spec 19095 1 19101
subst 19073 19087 19074 19092 19102
subst 19073 19074 18981 19086 19103
= 18633 13
= 18632 1
* 5 18648
* 17 18651
= 19108 1
+ 5 18979
spec 4304 18979 4305
* 5 3553
+ 3642 19112
* 17 6683
+ 3644 19114
= 19115 1
+ 5 19112
+ 17 19114
= 19118 25
= 19114 1
* 64 17
spec 17674 17 17675
* 59 17
* 69 127
= 19124 597
refl 19123
law 19126
subst 19125 59 64 18727 19127
= 1 19124
spec 84 17 18732
subst 19129 19123 19112 19130 19127
subst 19120 19123 19121 19128 19131
subst 19120 19121 18979 19122 19132
refl 19117
law 19134
subst 19119 19112 18979 19133 19135
+ 1 19114
= 19115 19137
refl 19113
law 19139
subst 19138 3642 5 3650 19140
subst 19116 19117 19110 19136 19141
spec 3662 3553 3668
subst 19109 19113 19110 19142 19143
subst 19109 19110 18980 19111 19144
= 18632 70
refl 751
law 19147
subst 19146 750 18648 18855 19148
subst 19106 19107 18980 19145 19149
refl 752
law 19151
subst 19105 751 18980 19150 19152
subst 19070 19071 18981 19104 19153
refl 753
law 19155
subst 19069 752 18981 19154 19156
subst 18978 18982 18641 19068 19157
refl 754
law 19159
subst 18977 753 18641 19158 19160
subst 18636 18959 18896 18976 19161
subst 18636 18896 18642 18958 19162
subst 18636 18642 756 18895 19163
gen 19164
gen 19165
gen 19166
mp 760 18630 19167
intro 19168
* 14274 5
* 14916 1
s 19171
= 19170 19172
imp 19173 89
all 19174
imp 19175 89
imp 19176 89
all 19177
imp 19178 89
= 58 275
imp 19180 89
all 19181
spec 15632 208 2666
spec 468 1 2666
mp 468 19183 19184
= 128 142
imp 19186 89
all 19187
imp 19188 89
spec 7295 127 7308
+ 208 5
= 19191 17
spec 769 5 2666
+ 6 17
= 19194 1
+ 51 13
+ 183 5
= 1 19197
= 19197 1
+ 3336 5
= 19200 1
+ 51 18
= 19202 246
refl 3347
law 19204
subst 19203 8 13 4306 19205
spec 9303 1 9304
subst 19201 3347 19196 19206 19207
= 19197 13
refl 7
law 19210
subst 19209 6 3345 9362 19211
subst 19199 3346 19196 19208 19212
subst 19198 7 19196 19213 19211
+ 246 5
spec 3349 1 3350
spec 3348 5 19216
= 19194 42
= 6 1
= 1 4428
= 4428 1
s 2721
= 9351 208
add0 1
law 19224
refl 19222
law 19226
subst 19223 2721 1 19225 19227
addS 1 0
law 19229
subst 19221 19222 208 19228 19230
refl 4426
law 19232
subst 19220 4426 208 19231 19233
subst 19219 4426 246 4432 19234
refl 19191
law 19236
subst 19218 208 246 19235 19237
subst 19195 19215 19196 19217 19238
subst 19195 19196 7 19214 19239
subst 19195 7 17 2666 19240
mp 19192 19193 19241
intro 19242
mp 771 19190 19243
mp 19189 19244 2666
mp 1084 19185 19245
* 15773 5
s 18553
= 19247 19248
imp 19249 89
all 19250
imp 19251 89
imp 19252 89
all 19253
imp 19254 89
* 14274 1
* 14273 14273
* 14273 19257
s 19258
= 19256 19259
imp 19260 89
all 19261
= 246 14273
imp 19263 89
all 19264
imp 19265 89
spec 703 728 2666
= 246 281
imp 19268 89
all 19269
imp 19270 89
imp 250 19271
imp 9948 19272
spec 649 183 2666
spec 19273 275 19274
mp 9944 19275 16366
mp 7382 19276 2666
mp 19266 19267 19277
* 276 550
s 19279
* 19280 5
s 18538
= 19281 19282
imp 19283 89
all 19284
imp 19285 89
imp 19286 89
all 19287
imp 19288 89
* 273 17
* 273 15772
* 19290 19291
+ 19292 5
* 15773 19293
= 19294 19248
imp 19295 89
all 19296
imp 19297 89
* 296 14273
* 1970 19299
+ 19300 1
spec 19287 19301 2666
* 14274 19301
* 14916 19300
s 19304
= 19303 19305
spec 19296 19300 2666
= 19294 1
* 14274 19300
+ 19309 19256
* 15773 19292
+ 19311 19247
= 19312 1
+ 19309 19259
* 15772 15772
* 15772 19315
s 19316
+ 19311 19317
= 19318 1
* 845 19300
s 19320
+ 19309 19321
* 14829 19292
s 19323
+ 19311 19324
= 19325 1
+ 14274 845
* 19327 19300
s 19328
+ 15773 14829
* 19330 19292
s 19331
* 1 19292
s 19333
= 19332 19334
= 1 14945
= 14945 1
+ 296 183
* 19338 412
s 19339
+ 273 296
* 19341 498
s 19342
= 19343 1
+ 14273 845
s 19345
= 1 19330
+ 15773 1
+ 15772 1
s 19349
= 19348 19350
spec 11 14273 2666
spec 19351 845 19352
refl 19327
law 19354
subst 19347 19327 19346 19353 19355
= 19343 208
* 19341 1
+ 284 301
= 19358 19359
+ 276 5
* 19361 1
* 276 1
+ 19363 59
= 19362 19364
all 19365
spec 80 296 2666
spec 19366 183 19367
spec 19360 412 19368
refl 19340
law 19370
subst 19357 19339 19345 19369 19371
subst 19344 19346 19327 19356 19372
s 8030
= 14945 19374
+ 296 17
s 19376
= 1 19341
addS 296 17
law 19379
refl 19338
law 19381
subst 19378 19338 19377 19380 19382
= 276 208
+ 273 127
= 1 19385
refl 19376
law 19387
subst 19386 19376 142 2666 19388
refl 273
law 19390
subst 19384 142 19376 19389 19391
subst 16952 19377 19338 19383 19392
refl 14916
law 19394
subst 19375 273 19338 19393 19395
subst 19337 19340 19327 19373 19396
subst 19336 14916 19327 19397 19395
refl 19329
law 19399
subst 19335 19327 14916 19398 19400
+ 19309 19320
s 19402
+ 19311 19323
s 19404
= 19405 208
= 1 19331
* 19330 1
* 15773 1
* 14829 1
+ 19409 19410
= 19408 19411
+ 19280 5
* 19413 1
* 19280 1
+ 19415 59
= 19414 19416
all 19417
spec 80 14274 2666
spec 19418 845 19419
spec 19412 19300 19420
refl 19328
law 19422
subst 19407 19328 19402 19421 19423
refl 19403
law 19425
subst 19406 19402 19328 19424 19426
addS 19309 19320
law 19428
subst 19326 19403 19329 19427 19429
subst 19326 19329 19305 19401 19430
+ 19311 208
= 19318 19432
= 1 19323
= 19323 1
* 183 1970
* 412 19299
* 19436 19437
* 498 19291
* 1 19439
= 19440 19316
* 296 19290
= 1 19442
= 19442 1
* 296 12735
* 296 17
* 273 19446
= 19447 284
refl 19445
law 19449
subst 19448 12735 412 2666 19450
+ 18983 6683
+ 6914 19452
+ 5 19453
= 1 19447
= 19447 1
+ 5 6914
* 3361 19457
* 16929 17374
= 19459 1
+ 19457 19452
+ 17374 1
+ 17 18699
= 19462 19463
spec 3629 6914 3630
spec 19464 19452 19465
* 51 19457
* 127 19457
+ 19467 19468
* 51 17374
* 142 17374
+ 19470 19471
= 19472 1
+ 19457 19468
+ 17374 19471
= 19475 19462
= 19471 1
+ 6683 18983
+ 1 1859
= 18671 19479
spec 15 6683 2666
spec 19480 18983 19481
* 127 6914
+ 163 19483
* 142 1864
+ 161 19485
= 19486 1
+ 6683 19483
+ 1859 19485
= 19489 18671
= 19485 1
* 5 705
* 17 1260
= 19493 70
refl 19492
law 19495
subst 19494 705 1864 7083 19496
* 6683 17
spec 6985 17 6991
* 163 17
* 161 127
= 19501 597
refl 19500
law 19503
subst 19502 163 6683 6997 19504
= 1 19501
spec 7003 17 7009
subst 19506 19500 19483 19507 19504
subst 19491 19500 19498 19505 19508
subst 19491 19498 19492 19499 19509
subst 19491 19492 18983 19497 19510
refl 19488
law 19512
subst 19490 19483 18983 19511 19513
+ 1 19485
= 19486 19515
refl 19484
law 19517
subst 19516 163 6683 6997 19518
subst 19487 19488 19478 19514 19519
* 142 25
+ 161 1234
= 19521 19522
spec 5918 5 5919
spec 19523 6914 19524
subst 19477 19484 19478 19520 19525
subst 19477 19478 19452 19482 19526
refl 19474
law 19528
subst 19476 19468 19452 19527 19529
+ 1 19471
= 19472 19531
= 19470 1
* 51 6914
+ 393 19534
+ 3479 18128
= 19536 1
+ 5 19534
+ 17 18128
= 19539 25
spec 56 6914 2666
refl 19538
law 19542
subst 19540 19534 6914 19541 19543
+ 1 18128
= 19536 19545
refl 19535
law 19547
subst 19546 393 5 3502 19548
subst 19537 19538 19457 19544 19549
spec 18148 6914 18149
subst 19533 19535 19457 19550 19551
refl 19469
law 19553
subst 19532 19467 19457 19552 19554
subst 19473 19474 19461 19530 19555
spec 18238 19457 18239
subst 19460 19469 19461 19556 19557
subst 19460 19461 19454 19466 19558
* 3361 12735
* 16929 19446
= 19561 18236
= 19446 1
* 3336 5
* 3361 17
= 19565 1
+ 393 69
+ 3479 705
= 19568 1
+ 5 69
+ 17 705
= 19571 25
refl 19570
law 19573
subst 19572 69 6914 8162 19574
= 19568 19008
refl 19567
law 19577
subst 19576 393 5 3502 19578
subst 19569 19570 19457 19575 19579
= 18218 18221
spec 3518 17 3519
spec 19581 5 19582
subst 19566 19567 19457 19580 19583
= 19446 3553
refl 12735
law 19586
subst 19585 183 3336 3419 19587
subst 19563 19564 19457 19584 19588
refl 19560
law 19590
subst 19562 12735 19457 19589 19591
* 1 19446
= 19447 19593
subst 19594 296 3361 17732 19450
subst 19456 19560 19458 19592 19595
subst 19456 19458 19454 19559 19596
subst 19455 19445 19454 19597 19450
+ 5 6683
* 3336 19599
+ 17 1859
* 3361 19601
= 19602 1
+ 6914 18983
+ 19599 19604
+ 1864 19078
+ 19601 19606
= 19607 1
+ 6683 19604
+ 5 19609
+ 1859 19606
+ 17 19611
= 19612 25
= 19611 1
+ 6914 19478
+ 1859 19078
+ 1864 19616
= 19617 18699
refl 19615
law 19619
subst 19618 19478 19452 19482 19620
+ 1859 18699
+ 1864 18671
= 19622 19623
+ 1028 8
+ 1028 1
+ 5 19626
= 19625 19627
all 19628
spec 34 6683 2666
spec 19629 6914 19630
spec 19624 18983 19631
subst 19614 19615 19453 19621 19632
refl 19610
law 19634
subst 19613 19609 19453 19633 19635
+ 19601 1
+ 17 18671
= 19637 19638
spec 3629 6683 3630
spec 19639 19604 19640
subst 19608 19610 19454 19636 19641
* 51 19599
* 17 19599
+ 19643 19644
* 51 19601
* 127 19601
+ 19646 19647
= 19648 1
+ 19599 19644
+ 19601 19647
= 19651 19637
= 19647 1
+ 69 19114
* 127 1859
+ 705 19655
= 19656 1
+ 6914 19114
+ 1864 19655
= 19659 18699
= 19655 1
* 6914 127
spec 8156 127 8157
* 705 142
= 19664 5143
refl 19124
law 19666
subst 19665 69 6914 8162 19667
= 1 19664
spec 8167 127 8168
subst 19669 19124 19114 19670 19667
subst 19661 19124 19662 19668 19671
subst 19661 19662 18983 19663 19672
refl 19658
law 19674
subst 19660 19114 18983 19673 19675
+ 1 19655
= 19656 19677
refl 19654
law 19679
subst 19678 69 6914 8162 19680
subst 19657 19658 19604 19676 19681
* 127 25
+ 705 651
= 19683 19684
spec 17580 5 17581
spec 19685 6683 19686
subst 19653 19654 19604 19682 19687
refl 19650
law 19689
subst 19652 19644 19604 19688 19690
+ 1 19647
= 19648 19692
= 19646 1
+ 393 18792
* 51 1859
+ 3479 19696
= 19697 1
+ 5 18792
+ 17 19696
= 19700 25
spec 56 6683 2666
refl 19699
law 19703
subst 19701 18792 6683 19702 19704
+ 1 19696
= 19697 19706
refl 19695
law 19708
subst 19707 393 5 3502 19709
subst 19698 19699 19599 19705 19710
spec 18148 6683 18149
subst 19694 19695 19599 19711 19712
refl 19645
law 19714
subst 19693 19643 19599 19713 19715
subst 19649 19650 19605 19691 19716
spec 19581 19599 19582
subst 19603 19645 19605 19717 19718
subst 19603 19605 19454 19642 19719
* 3336 1970
* 3361 19290
= 19722 18218
= 19290 1
* 3361 5
* 16929 17
= 19726 1
+ 393 163
+ 3479 161
= 19729 1
+ 5 163
+ 17 161
= 19732 25
refl 19731
law 19734
subst 19733 163 6683 6997 19735
+ 1 161
= 19729 19737
refl 19728
law 19739
subst 19738 393 5 3502 19740
subst 19730 19731 19599 19736 19741
spec 18238 5 18239
subst 19727 19728 19599 19742 19743
= 19290 3553
refl 1970
law 19746
subst 19745 296 3361 17732 19747
subst 19724 19725 19599 19744 19748
refl 19721
law 19750
subst 19723 1970 19599 19749 19751
* 1 19290
= 19442 19753
refl 19436
law 19755
subst 19754 183 3336 3419 19756
subst 19444 19721 19600 19752 19757
subst 19444 19600 19454 19720 19758
subst 19444 19454 19445 19598 19759
subst 19444 19445 14273 19451 19760
subst 19443 19436 14273 19761 19756
* 15772 1
= 19763 19316
= 1 19439
= 19439 1
* 412 296
* 19767 14273
* 498 273
* 19769 15772
* 1 15772
= 19770 19771
spec 8031 296 8032
refl 19768
law 19774
subst 19772 19767 14273 19773 19775
= 1 19770
* 19769 1
* 498 284
= 19778 19779
spec 8058 296 8059
spec 19780 14273 19781
subst 19777 19768 19437 19782 19775
subst 19766 19768 19257 19776 19783
refl 19437
law 19785
subst 19765 19437 19257 19784 19786
refl 19258
law 19788
subst 19764 19257 19437 19787 19789
subst 19441 14273 19436 19762 19790
* 19290 1
* 14829 19792
* 19442 2290
= 19793 19794
* 14875 59
* 281 2615
= 19796 19797
all 19798
* 276 17
* 19800 59
* 570 70
= 19801 19802
all 19803
all 19804
spec 711 183 2666
spec 19805 412 19806
spec 19799 1970 19807
spec 19795 19299 19808
subst 19435 19438 19258 19791 19809
refl 19320
law 19811
subst 19434 19320 19258 19810 19812
refl 19314
law 19814
subst 19433 19258 19320 19813 19815
subst 19319 19322 19305 19431 19816
+ 19311 1
= 19312 19818
refl 19310
law 19820
subst 19819 19256 19259 2666 19821
subst 19313 19314 19305 19817 19822
+ 19292 1
* 15773 19824
+ 19311 19409
= 19825 19826
* 19280 8
+ 19281 19415
= 19828 19829
all 19830
spec 74 14274 2666
spec 19831 19300 19832
spec 19827 1 19833
subst 19308 19310 19305 19823 19834
mp 19306 19307 19835
intro 19836
mp 19298 19302 19837
intro 19838
mp 19289 2666 19839
intro 19840
gen 19841
mp 19262 19278 19842
intro 19843
dne 19844
mp 19255 2666 19845
intro 19846
gen 19847
mp 19182 19246 19848
intro 19849
dne 19850
mp 19179 2666 19851
intro 19852
gen 19853
mp 268 2666 19854
intro 19855
dne 19856
intro 19857
intro 19858
intro 19859
intro 19860
gen 19861
gen 19862
gen 19863
gen 19864
mp 749 19169 19865
intro 19866
* 1260 69
= 19868 1
* 127 83
* 127 69
* 142 19871
= 19872 1
* 127 17673
* 161 163
= 1 19875
spec 7003 70 7009
refl 707
law 19878
subst 19876 707 19874 19877 19879
= 19872 1234
= 19871 1
* 17 163
= 1 19883
= 19883 1
= 19883 70
refl 17673
law 19887
subst 19886 70 3553 6574 19888
subst 19885 19112 18979 19133 19889
subst 19884 17673 18979 19890 19888
* 17 64
= 19483 1
* 1 69
= 19492 59
refl 19894
law 19896
subst 19895 69 6914 8162 19897
* 3553 5
spec 7120 5 7121
* 70 5
= 19500 3553
refl 19901
law 19903
subst 19902 70 3553 6574 19904
= 1 19500
spec 6988 5 7131
subst 19906 19901 19892 19907 19904
subst 19893 19901 19899 19905 19908
subst 19893 19899 19894 19900 19909
subst 19893 19894 18979 19898 19910
= 19871 651
refl 83
law 19913
subst 19912 59 64 18727 19914
subst 19882 19892 18979 19911 19915
subst 19882 18979 17673 19891 19916
refl 19870
law 19918
subst 19881 83 17673 19917 19919
subst 19873 19874 707 19880 19920
spec 18064 59 18065
subst 19869 19870 707 19921 19922
gen 19923
gen 19924
gen 19925
gen 19926
mp 712 19867 19927
intro 19928
* 17 18637
s 19930
= 12738 19931
imp 19932 89
all 19933
imp 19934 89
s 59
* 6 19936
= 19937 698
spec 19933 19936 2666
s 64
* 208 19940
* 1 1
* 1 19942
s 19943
= 19941 19944
* 6 5
s 19946
* 14507 19947
= 19948 1
+ 19942 19943
+ 19942 19950
+ 19942 19951
+ 1 19952
+ 1 19953
+ 1 19954
+ 51 19955
+ 51 19956
* 208 208
* 208 19958
s 19959
* 6 6
* 6 19961
s 19962
= 1 19963
= 19963 1
+ 19956 51
+ 696 697
+ 696 19967
+ 696 19968
+ 5 19969
+ 5 19970
+ 5 19971
+ 51 19972
+ 19973 51
= 19974 1
+ 19955 51
+ 51 19976
+ 19972 51
+ 51 19978
= 19979 246
= 19978 1
+ 51 19954
+ 1 19982
spec 4422 19954 4424
+ 19954 51
+ 1 19985
+ 19971 51
+ 5 19987
= 19988 8
= 19987 1
+ 51 19953
+ 1 19991
spec 4422 19953 4424
+ 19953 51
+ 1 19994
+ 19970 51
+ 5 19996
= 19997 8
= 19996 1
+ 51 19952
+ 1 20000
spec 4422 19952 4424
+ 19952 51
+ 1 20003
+ 19969 51
+ 5 20005
= 20006 8
= 20005 1
+ 51 19951
+ 19942 20009
+ 696 246
+ 696 1
+ 51 20012
= 20011 20013
+ 18637 8
+ 18637 1
+ 5 20016
= 20015 20017
all 20018
spec 34 19942 2666
spec 20019 51 20020
spec 20014 19951 20021
+ 19951 51
+ 19942 20023
+ 19968 51
+ 696 20025
= 20026 20012
= 20025 1
+ 51 19950
+ 19942 20029
spec 20014 19950 20021
+ 19950 51
+ 19942 20032
+ 19967 51
+ 696 20034
= 20035 20012
= 20034 1
+ 51 19943
+ 19942 20038
spec 20014 19943 20021
+ 19943 51
+ 19942 20041
+ 697 51
+ 696 20043
= 20044 20012
+ 697 1
+ 1 697
= 20046 20047
spec 15 19943 2666
spec 20048 51 20049
refl 20042
law 20051
subst 20045 20041 20038 20050 20052
+ 19967 1
+ 696 20046
= 20054 20055
+ 18637 5
+ 20057 1
= 20058 20015
all 20059
spec 23 19942 2666
spec 20060 19943 20061
spec 20056 51 20062
subst 20037 20042 20039 20053 20063
subst 20037 20039 20029 20040 20064
refl 20033
law 20066
subst 20036 20032 20029 20065 20067
+ 19968 1
+ 696 20054
= 20069 20070
spec 20060 19950 20061
spec 20071 51 20072
subst 20028 20033 20030 20068 20073
subst 20028 20030 20009 20031 20074
refl 20024
law 20076
subst 20027 20023 20009 20075 20077
+ 19969 1
+ 696 20069
= 20079 20080
spec 20060 19951 20061
spec 20081 51 20082
subst 20008 20024 20010 20078 20083
subst 20008 20010 20000 20022 20084
refl 20004
law 20086
subst 20007 20003 20000 20085 20087
+ 19970 1
+ 5 20079
= 20089 20090
spec 22 19952 4439
spec 20091 51 20092
subst 19999 20004 20001 20088 20093
subst 19999 20001 19991 20002 20094
refl 19995
law 20096
subst 19998 19994 19991 20095 20097
+ 19971 1
+ 5 20089
= 20099 20100
spec 22 19953 4439
spec 20101 51 20102
subst 19990 19995 19992 20098 20103
subst 19990 19992 19982 19993 20104
refl 19986
law 20106
subst 19989 19985 19982 20105 20107
+ 19972 1
+ 5 20099
= 20109 20110
spec 22 19954 4439
spec 20111 51 20112
subst 19981 19986 19983 20108 20113
subst 19981 19983 19956 19984 20114
refl 19977
law 20116
subst 19980 19976 19956 20115 20117
+ 19973 1
+ 51 20109
= 20119 20120
spec 3349 19955 3350
spec 20121 51 20122
subst 19975 19977 19957 20118 20123
s 19956
= 1 19974
+ 19956 0
s 20127
+ 19973 0
s 20129
= 20130 208
add0 19956
law 20132
refl 20128
law 20134
subst 20131 20127 19956 20133 20135
addS 19956 0
law 20137
subst 19975 20128 20125 20136 20138
refl 19966
law 20140
subst 20126 19966 20125 20139 20141
= 19963 208
= 19962 1
+ 1 19942
+ 1 20145
+ 51 20146
* 246 20147
+ 5 696
+ 5 20149
+ 51 20150
* 3345 20151
= 20152 1
+ 1 19951
+ 20147 20154
+ 5 19968
+ 20151 20156
= 20157 1
+ 20146 20154
+ 51 20159
+ 20150 20156
+ 51 20161
= 20162 246
= 20161 1
+ 20145 20154
+ 1 20165
+ 20149 20156
+ 5 20167
= 20168 8
= 20167 1
+ 19942 20154
+ 1 20171
+ 696 20156
+ 5 20173
= 20174 8
+ 696 8
+ 5 20012
= 20176 20177
spec 20019 1 20020
spec 20178 19951 20179
refl 20172
law 20181
subst 20175 20171 19953 20180 20182
+ 20149 1
= 20184 20177
spec 22 19942 4439
spec 20185 20154 20186
subst 20170 20172 19954 20183 20187
refl 20166
law 20189
subst 20169 20165 19954 20188 20190
+ 20150 1
+ 5 20184
= 20192 20193
spec 22 20145 4439
spec 20194 20154 20195
subst 20164 20166 19955 20191 20196
refl 20160
law 20198
subst 20163 20159 19955 20197 20199
+ 20151 1
+ 51 20192
= 20201 20202
spec 3349 20146 3350
spec 20203 20154 20204
subst 20158 20160 19956 20200 20205
* 51 20147
* 1 20147
+ 20207 20208
* 51 20151
* 5 20151
+ 20210 20211
= 20212 1
+ 20147 20208
+ 20151 20211
= 20215 20201
= 20211 1
* 1 20146
+ 52 20218
* 5 20150
+ 3642 20220
= 20221 1
+ 1 20218
+ 5 20220
= 20224 8
= 20220 1
* 1 20145
+ 19942 20227
* 5 20149
+ 696 20229
= 20230 20012
* 5 8
+ 696 59
= 20232 20233
spec 73 1 8784
spec 20234 19942 20235
refl 20228
law 20237
subst 20231 20227 19950 20236 20238
spec 20234 20145 20235
subst 20226 20228 19951 20239 20240
refl 20223
law 20242
subst 20225 20218 19951 20241 20243
+ 1 20220
= 20221 20245
refl 20219
law 20247
subst 20246 52 1 8771 20248
subst 20222 20223 20154 20244 20249
spec 8783 20146 8785
subst 20217 20219 20154 20250 20251
refl 20214
law 20253
subst 20216 20208 20154 20252 20254
+ 1 20211
= 20212 20256
= 20210 1
* 51 20146
+ 5801 20259
* 51 20150
+ 5801 20261
= 20262 1
+ 51 20259
+ 51 20261
= 20265 246
= 20261 1
* 51 20145
+ 55 20268
* 51 20149
+ 393 20270
= 20271 1
+ 1 20268
+ 5 20270
= 20274 8
= 20270 1
* 51 19942
+ 55 20277
* 51 696
+ 393 20279
= 20280 1
+ 1 20277
+ 5 20279
= 20283 8
spec 56 19942 2666
refl 20282
law 20286
subst 20284 20277 19942 20285 20287
+ 1 20279
= 20280 20289
refl 20278
law 20291
subst 20290 55 1 4308 20292
subst 20281 20282 20145 20288 20293
spec 5180 1 5181
spec 5179 19942 20295
subst 20276 20278 20145 20294 20296
refl 20273
law 20298
subst 20275 20268 20145 20297 20299
+ 1 20270
= 20271 20301
refl 20269
law 20303
subst 20302 55 1 4308 20304
subst 20272 20273 20146 20300 20305
spec 5179 20145 20295
subst 20267 20269 20146 20306 20307
refl 20264
law 20309
subst 20266 20259 20146 20308 20310
+ 1 20261
= 20262 20312
refl 20260
law 20314
subst 20313 5801 51 5806 20315
subst 20263 20264 20147 20311 20316
spec 5818 20146 5819
subst 20258 20260 20147 20317 20318
refl 20209
law 20320
subst 20257 20207 20147 20319 20321
subst 20213 20214 20155 20255 20322
spec 3518 1 3519
spec 3517 20147 20324
subst 20153 20209 20155 20323 20325
subst 20153 20155 19956 20206 20326
* 246 19958
* 3345 19961
= 20329 3515
= 19961 1
* 246 246
* 3345 3345
= 20333 1
+ 246 20145
spec 3348 20145 19216
* 1 246
+ 5816 20337
* 5 3345
+ 9307 20339
= 20340 1
+ 246 20337
+ 3345 20339
= 20343 3346
= 20339 1
+ 52 19942
+ 3642 696
+ 1 696
= 20347 20348
refl 20346
law 20350
subst 20349 52 1 8771 20351
spec 8783 1 8785
subst 20345 20346 20145 20352 20353
refl 20342
law 20355
subst 20344 20337 20145 20354 20356
+ 1 20339
= 20340 20358
= 9307 1
= 9316 1
= 9319 246
refl 2516
law 20363
subst 20362 55 1 4308 20364
= 9316 4293
refl 5817
law 20367
subst 20366 5801 51 5806 20368
subst 20361 2516 246 20365 20369
spec 5818 1 5819
subst 20360 5817 246 20370 20371
refl 20338
law 20373
subst 20359 5816 246 20372 20374
subst 20341 20342 20335 20357 20375
spec 3517 246 20324
subst 20334 20338 20335 20376 20377
subst 20334 20335 20147 20336 20378
* 246 208
* 3345 6
= 20381 3515
refl 20380
law 20383
subst 20382 208 246 19235 20384
* 1 6
= 19961 20386
refl 19958
law 20388
subst 20387 208 246 19235 20389
subst 20331 20380 20332 20385 20390
subst 20331 20332 20147 20379 20391
refl 20328
law 20393
subst 20330 19958 20147 20392 20394
* 1 19961
= 19962 20396
refl 19959
law 20398
subst 20397 208 246 19235 20399
subst 20144 20328 20148 20395 20400
subst 20144 20148 19956 20327 20401
refl 19960
law 20403
subst 20143 19959 19956 20402 20404
subst 19965 20125 19966 20142 20405
subst 19965 19966 19957 20124 20406
subst 19964 19960 19957 20407 20404
+ 51 20145
* 3343 20409
+ 51 3345
+ 51 20149
* 20411 20412
= 20413 1
+ 1 20154
+ 51 20415
+ 20409 20416
+ 5 20156
+ 51 20418
+ 20412 20419
= 20420 1
+ 20145 20416
+ 51 20422
+ 20149 20419
+ 51 20424
= 20425 246
= 20424 1
+ 19942 20416
+ 1 20428
+ 696 20419
+ 5 20430
= 20431 8
= 20430 1
+ 19942 20415
+ 51 20434
+ 696 20418
+ 51 20436
= 20437 246
= 20436 1
spec 20178 20154 20179
subst 20439 20172 19954 20183 20440
refl 20435
law 20442
subst 20438 20434 19954 20441 20443
spec 20014 20415 20021
subst 20433 20435 19982 20444 20445
refl 20429
law 20447
subst 20432 20428 19982 20446 20448
spec 20185 20416 20186
subst 20427 20429 19983 20449 20450
subst 20427 19983 19956 19984 20451
refl 20423
law 20453
subst 20426 20422 19956 20452 20454
+ 20412 1
+ 51 20184
= 20456 20457
spec 3349 20145 3350
spec 20458 20416 20459
subst 20421 20423 19957 20455 20460
* 51 20409
* 246 20409
+ 20462 20463
* 51 20412
* 3345 20412
+ 20465 20466
= 20467 1
+ 20409 20463
+ 20412 20466
= 20470 20456
= 20466 1
+ 1 19950
+ 20409 20473
+ 5 19967
+ 20412 20475
= 20476 1
+ 20145 20473
+ 51 20478
+ 20149 20475
+ 51 20480
= 20481 246
= 20480 1
+ 19942 20473
+ 1 20484
+ 696 20475
+ 5 20486
= 20487 8
spec 20178 19950 20179
refl 20485
law 20490
subst 20488 20484 20154 20489 20491
spec 20185 20473 20186
subst 20483 20485 20415 20492 20493
refl 20479
law 20495
subst 20482 20478 20415 20494 20496
spec 20458 20473 20459
subst 20477 20479 20416 20497 20498
* 1 20409
+ 20462 20500
* 5 20412
+ 20465 20502
= 20503 1
+ 20409 20500
+ 20412 20502
= 20506 20456
= 20502 1
+ 52 20227
+ 3642 20229
= 20510 1
+ 1 20227
+ 5 20229
= 20513 8
refl 20512
law 20515
subst 20514 20227 19950 20236 20516
+ 1 20229
= 20510 20518
refl 20509
law 20520
subst 20519 52 1 8771 20521
subst 20511 20512 20473 20517 20522
spec 8783 20145 8785
subst 20508 20509 20473 20523 20524
refl 20505
law 20526
subst 20507 20500 20473 20525 20527
+ 1 20502
= 20503 20529
= 20465 1
+ 5801 20268
+ 5801 20270
= 20533 1
+ 51 20268
+ 51 20270
= 20536 246
refl 20535
law 20538
subst 20537 20268 20145 20297 20539
= 20533 20301
refl 20532
law 20542
subst 20541 5801 51 5806 20543
subst 20534 20535 20409 20540 20544
spec 5818 20145 5819
subst 20531 20532 20409 20545 20546
refl 20501
law 20548
subst 20530 20462 20409 20547 20549
subst 20504 20505 20474 20528 20550
spec 3517 20409 20324
subst 20472 20501 20474 20551 20552
subst 20472 20474 20416 20499 20553
refl 20469
law 20555
subst 20471 20463 20416 20554 20556
+ 1 20466
= 20467 20558
refl 20464
law 20560
subst 20559 20462 20409 20547 20561
subst 20468 20469 20417 20557 20562
* 20411 1
+ 55 3515
= 20564 20565
spec 3518 246 3519
spec 20566 20409 20567
subst 20414 20464 20417 20563 20568
subst 20414 20417 19957 20461 20569
* 208 1
s 20571
* 3343 20572
* 20411 19947
= 20574 20564
= 19947 1
+ 20145 51
+ 20149 51
= 20578 1
+ 51 19942
+ 1 20580
spec 4422 19942 4424
+ 19942 51
+ 1 20583
+ 696 51
+ 5 20585
= 20586 8
= 20012 20348
spec 15 19942 2666
spec 20588 51 20589
refl 20584
law 20591
subst 20587 20583 20580 20590 20592
spec 20185 51 20186
subst 20579 20584 20581 20593 20594
subst 20579 20581 20409 20582 20595
s 20145
= 1 20578
+ 20145 0
s 20599
+ 20149 0
s 20601
= 20602 208
add0 20145
law 20604
refl 20600
law 20606
subst 20603 20599 20145 20605 20607
addS 20145 0
law 20609
subst 20579 20600 20597 20608 20610
refl 20577
law 20612
subst 20598 20577 20597 20611 20613
= 19947 208
= 19946 1
* 246 1
* 3345 5
= 20618 1
+ 55 19942
+ 393 696
= 20621 20348
refl 20620
law 20623
subst 20622 55 1 4308 20624
spec 3517 1 20324
subst 20619 20620 20145 20625 20626
= 19946 64
refl 20571
law 20629
subst 20628 208 246 19235 20630
subst 20616 20617 20145 20627 20631
refl 20572
law 20633
subst 20615 20571 20145 20632 20634
subst 20576 20597 20577 20614 20635
subst 20576 20577 20409 20596 20636
refl 20573
law 20638
subst 20575 20572 20409 20637 20639
* 1 19947
= 19948 20641
s 208
= 14507 1
+ 246 51
+ 3345 51
= 20646 1
+ 51 4426
+ 51 4428
= 20649 246
refl 20648
law 20651
subst 20650 4426 246 4432 20652
spec 3348 51 19216
subst 20647 20648 3343 20653 20654
s 246
= 1 20646
+ 246 0
s 20658
+ 3345 0
s 20660
= 20661 208
add0 246
law 20663
refl 20659
law 20665
subst 20662 20658 246 20664 20666
addS 246 0
law 20668
subst 20647 20659 20656 20667 20669
refl 20645
law 20671
subst 20657 20645 20656 20670 20672
= 14507 208
refl 20643
law 20675
subst 20674 208 246 19235 20676
subst 20644 20656 20645 20673 20677
subst 20644 20645 3343 20655 20678
* 20643 20572
refl 20680
law 20681
subst 20642 20643 3343 20679 20682
subst 19949 20573 20410 20640 20683
subst 19949 20410 19957 20570 20684
subst 19949 19957 19960 20408 20685
subst 19945 208 5 13665 20686
mp 19938 19939 20687
intro 20688
mp 19935 2666 20689
intro 20690
gen 20691
mp 211 13658 20692
intro 20693
dne 20694
intro 20695
gen 20696
mp 704 19929 20697
intro 20698
= 8 296
imp 20700 89
all 20701
imp 20702 89
imp 20703 681
imp 250 20704
all 20705
imp 20706 685
imp 20707 89
imp 20708 89
imp 250 20709
imp 20710 89
imp 20711 89
all 20712
imp 20713 89
imp 693 20714
all 20715
imp 1195 681
imp 250 20717
all 20718
imp 20719 215
imp 20720 89
imp 20721 89
imp 250 20722
imp 20723 89
imp 20724 89
all 20725
imp 20726 89
ind 693
= 59 183
imp 20729 89
all 20730
imp 20731 89
imp 1195 20732
imp 250 20733
all 20734
imp 117 89
imp 20735 20736
imp 20737 89
imp 20738 89
imp 468 20739
imp 20740 89
spec 20725 208 2666
mp 468 2666 19184
= 246 0
imp 20744 89
all 20745
imp 20746 89
spec 196 0 2666
spec 4819 1 4820
spec 4818 0 20749
mp 250 20750 2666
mp 1195 20751 2666
mp 20747 20748 20752
intro 20753
dne 20754
intro 20755
intro 20756
gen 20757
mp 20735 2666 20758
mp 117 20759 16138
intro 20760
mp 20738 20743 20761
intro 20762
mp 20741 20742 20763
intro 20764
mp 20727 20728 20765
imp 4663 681
imp 250 20767
all 20768
imp 892 89
imp 20769 20770
imp 20771 89
imp 20772 89
imp 250 20773
imp 20774 89
imp 20775 89
all 20776
imp 20777 89
* 5 183
= 246 20779
imp 20780 89
all 20781
imp 20782 89
* 17 296
= 59 20784
imp 20785 89
all 20786
imp 20787 89
imp 20703 20788
imp 250 20789
all 20790
= 128 20779
imp 20792 89
all 20793
imp 20794 89
imp 20795 89
imp 20791 20796
imp 20797 89
imp 20798 89
imp 20783 20799
imp 20800 89
spec 20776 20386 2666
spec 648 6 13875
mp 250 20803 2666
spec 468 5 2666
mp 13539 20804 20805
mp 20783 2666 20806
= 1 183
imp 20808 89
spec 8857 183 8858
imp 720 764
imp 250 20811
spec 20812 1 2666
mp 250 20813 2666
spec 664 17 7288
spec 224 183 6103
mp 20703 20816 2666
mp 20809 20817 2666
mp 313 20815 20818
mp 677 20814 20819
mp 681 20810 20820
mp 20788 2666 20821
intro 20822
= 64 20779
spec 20786 5 2666
= 3553 20784
subst 1151 1 183 2666 3918
* 1 296
= 301 20828
spec 66 183 2666
spec 20829 5 20830
subst 20826 183 1 20827 20831
mp 20824 20825 20832
intro 20833
mp 20788 2666 20834
intro 20835
mp 20809 20823 20836
intro 20837
dne 20838
intro 20839
intro 20840
gen 20841
mp 20791 2666 20842
= 8 20779
imp 20844 89
all 20845
imp 20846 89
spec 12274 1 12275
spec 11640 20386 20848
mp 136 20849 2666
spec 672 1 2666
spec 671 6 20851
mp 13539 20852 20805
mp 20847 20850 20853
mp 20795 20843 20854
intro 20855
mp 20798 20807 20856
intro 20857
mp 20801 20802 20858
intro 20859
intro 20860
mp 136 2666 2666
intro 20862
intro 20863
mp 686 2666 20864
intro 20865
dne 20866
mp 136 20861 20867
intro 20868
mp 684 2666 2666
intro 20870
intro 20871
mp 686 2666 20872
intro 20873
dne 20874
mp 684 20869 20875
intro 20876
mp 687 2666 2666
intro 20878
intro 20879
mp 689 2666 20880
intro 20881
dne 20882
mp 687 20877 20883
intro 20884
mp 689 2666 4278
intro 20886
dne 20887
mp 250 20885 20888
intro 20889
mp 690 20890 2666
mp 20778 2666 20891
intro 20892
gen 20893
mp 692 2666 20894
intro 20895
dne 20896
intro 20897
gen 20898
mp 20716 20766 20899
gen 20900
mp 695 20699 20901
intro 20902
+ 3644 1
= 20904 69
imp 20905 89
all 20906
imp 20907 89
= 25 3644
imp 20909 89
all 20910
imp 20911 89
= 128 5894
imp 20913 89
all 20914
imp 20915 89
+ 5894 1
= 20917 5
imp 20918 89
all 20919
imp 20920 89
imp 20921 136
imp 20916 20922
spec 11641 3642 11642
spec 20923 59 20924
= 5 3642
imp 1276 136
spec 125 5 2666
spec 20927 3642 20928
= 1 3644
refl 3642
law 20931
subst 20930 3642 5 3650 20932
mp 20926 20929 20933
mp 20912 20925 20934
= 20917 163
imp 20936 89
all 20937
imp 20938 89
imp 250 20939
imp 7176 20940
= 162 1232
imp 20942 89
all 20943
imp 20944 89
imp 123 20945
imp 11697 20946
all 20947
= 12396 163
imp 20949 89
all 20950
imp 20951 89
imp 123 20952
imp 12717 20953
all 20954
all 20955
spec 172 5 2666
spec 20956 5 20957
spec 20948 51 20958
spec 20941 1 20959
mp 7172 20960 7198
mp 250 20961 2666
mp 20908 20935 20962
intro 20963
gen 20964
gen 20965
mp 673 20903 20966
intro 20967
+ 3364 1
= 20969 4428
imp 20970 89
all 20971
imp 20972 89
= 12098 18
imp 20974 89
all 20975
imp 20976 89
imp 20977 11638
all 20978
spec 181 5 2666
spec 20979 1 20980
spec 179 51 20981
= 184 4428
imp 20983 89
all 20984
imp 20985 89
= 20969 183
imp 20987 89
all 20988
imp 20989 89
+ 3366 1
= 20991 296
imp 20992 89
all 20993
imp 20994 89
= 20991 5
imp 20996 89
all 20997
imp 20998 89
imp 7303 20999
imp 20995 21000
+ 16953 1
= 21002 17
imp 21003 89
all 21004
imp 21005 89
= 21002 5
imp 21007 89
all 21008
imp 21009 89
imp 123 21010
imp 21006 21011
all 21012
spec 140 4428 2666
spec 21013 6 21014
spec 21001 4426 21015
= 4428 6
imp 9350 20999
spec 125 4428 2666
spec 21018 6 21019
refl 6
law 21021
subst 20808 6 3345 9362 21022
subst 9350 3345 6 21023 9348
mp 21017 21020 21024
mp 20990 21016 21025
= 7 4428
imp 21027 89
all 21028
imp 21029 89
imp 201 7303
imp 12722 21031
spec 8614 208 8615
spec 21032 4426 21033
mp 188 21034 2666
= 208 4426
imp 19219 201
spec 125 208 2666
spec 21037 4426 21038
subst 19220 4426 246 4432 19233
subst 19219 246 4426 21040 19235
mp 21036 21039 21041
mp 21030 21035 21042
mp 20986 21026 21043
mp 20973 20982 21044
intro 21045
gen 21046
gen 21047
mp 666 20968 21048
intro 21049
= 1234 705
imp 21051 89
all 21052
imp 21053 89
* 127 64
= 21055 69
spec 21052 64 2666
* 142 6914
= 21058 1
* 651 5
* 1232 17
= 21061 3553
refl 21060
law 21063
subst 21062 651 17 2666 21064
= 1 21061
spec 7103 5 7104
subst 21066 21060 21055 21067 21064
subst 21059 21060 69 21065 21068
mp 21056 21057 21069
intro 21070
mp 21054 2666 21071
intro 21072
gen 21073
mp 654 2666 21074
intro 21075
dne 21076
intro 21077
gen 21078
gen 21079
gen 21080
mp 663 21050 21081
intro 21082
+ 5801 1
= 21084 69
imp 21085 89
all 21086
imp 21087 89
= 246 5801
imp 21089 89
all 21090
imp 21091 89
= 21084 5
imp 21093 89
all 21094
imp 21095 89
imp 21096 250
imp 21092 21097
spec 4819 5801 4820
spec 21098 59 21099
= 51 5801
imp 8725 250
spec 125 51 2666
spec 21102 5801 21103
= 1 5801
refl 5801
law 21106
subst 21105 5801 51 5806 21107
mp 21101 21104 21108
mp 21092 21100 21109
= 21084 163
imp 21111 89
all 21112
imp 21113 89
imp 250 21114
imp 826 21115
= 16346 1232
imp 21117 89
all 21118
imp 21119 89
imp 123 21120
imp 716 21121
all 21122
spec 16361 5 16362
spec 21123 51 21124
spec 21116 1 21125
mp 642 21126 2666
mp 250 21127 2666
mp 21088 21110 21128
intro 21129
intro 21130
gen 21131
gen 21132
mp 650 21083 21133
intro 21134
imp 8347 2343
imp 21136 89
imp 21137 89
imp 407 21138
imp 21139 89
imp 21140 89
all 21141
imp 21142 89
imp 21143 89
all 21144
imp 21145 89
imp 8358 119
imp 21146 21147
all 21148
all 21149
imp 636 21150
all 21151
imp 13770 6318
imp 21153 89
imp 21154 89
imp 407 21155
imp 21156 89
imp 21157 89
all 21158
imp 21159 89
imp 21160 89
all 21161
imp 21162 89
imp 13781 119
imp 21163 21164
all 21165
all 21166
ind 636
imp 411 566
all 21169
all 21170
imp 21171 449
imp 21172 89
imp 21173 89
imp 407 21174
imp 21175 89
imp 21176 89
all 21177
imp 21178 89
imp 21179 89
all 21180
imp 21181 89
imp 21182 461
spec 463 17 2666
spec 21183 1 21184
mp 13781 21185 2666
subst 1151 1 51 21186 3918
spec 21183 5 21184
mp 21163 21188 2666
subst 1276 51 1 21187 21189
intro 21190
intro 21191
gen 21192
gen 21193
mp 21167 21168 21194
= 17 5143
imp 21196 89
imp 13805 21197
imp 21198 89
imp 21199 89
all 21200
imp 13932 3751
imp 21202 89
imp 21203 89
imp 407 21204
imp 21205 89
imp 21206 89
all 21207
imp 21208 89
imp 21209 89
all 21210
imp 21211 89
imp 2016 13840
all 21213
all 21214
imp 21215 2588
imp 21216 89
imp 21217 89
imp 407 21218
imp 21219 89
imp 21220 89
all 21221
imp 21222 89
imp 21223 89
all 21224
imp 21225 89
imp 21226 13856
imp 21227 89
imp 21228 89
all 21229
imp 21230 89
imp 21212 21231
imp 497 13840
all 21233
all 21234
imp 21235 534
imp 21236 89
imp 21237 89
imp 407 21238
imp 21239 89
imp 21240 89
all 21241
imp 21242 89
imp 21243 89
all 21244
imp 21245 89
imp 549 14068
all 21247
all 21248
imp 21249 585
imp 21250 89
imp 21251 89
imp 407 21252
imp 21253 89
imp 21254 89
all 21255
imp 21256 89
imp 21257 89
all 21258
imp 21259 89
= 5 8037
imp 21261 89
imp 21260 21262
imp 21263 89
imp 21264 89
all 21265
imp 21266 89
imp 21246 21267
all 21268
spec 607 127 2666
spec 21269 17 21270
spec 21232 5 21271
mp 21146 21272 2666
= 17 5309
imp 21274 89
imp 21226 21275
imp 21276 89
imp 21277 89
all 21278
imp 13932 6124
imp 21280 89
imp 21281 89
imp 407 21282
imp 21283 89
imp 21284 89
all 21285
imp 21286 89
imp 21287 89
all 21288
imp 21289 89
imp 14025 6172
imp 21291 89
imp 21292 89
imp 407 21293
imp 21294 89
imp 21295 89
all 21296
imp 21297 89
imp 21298 89
all 21299
imp 21300 89
imp 2800 14068
all 21302
all 21303
imp 21304 2819
imp 21305 89
imp 21306 89
imp 407 21307
imp 21308 89
imp 21309 89
all 21310
imp 21311 89
imp 21312 89
all 21313
imp 21314 89
imp 21315 21262
imp 21316 89
imp 21317 89
all 21318
imp 21319 89
imp 21301 21320
imp 497 14068
all 21322
all 21323
imp 21324 534
imp 21325 89
imp 21326 89
imp 407 21327
imp 21328 89
imp 21329 89
all 21330
imp 21331 89
imp 21332 89
all 21333
imp 21334 89
* 5 3166
s 21336
+ 21337 1
= 21338 418
imp 21339 89
all 21340
imp 21341 89
+ 423 21336
= 142 21343
imp 21344 89
all 21345
imp 21346 89
imp 21347 89
imp 21342 21348
imp 21349 89
imp 342 21350
imp 549 21351
all 21352
all 21353
imp 21354 585
imp 21355 89
imp 21356 89
imp 407 21357
imp 21358 89
imp 21359 89
all 21360
imp 21361 89
imp 21362 89
all 21363
imp 21364 89
= 5 8030
imp 21366 89
imp 21365 21367
imp 21368 89
imp 21369 89
all 21370
imp 21371 89
imp 21335 21372
all 21373
spec 607 142 2666
spec 21374 127 21375
spec 21321 5 21376
mp 21290 21377 2666
= 8010 1
mp 21274 2666 2666
intro 21380
intro 21381
mp 21276 2666 21382
intro 21383
dne 21384
subst 1112 17 5309 21385 13070
= 8010 8037
= 274 2022
imp 21388 89
all 21389
imp 21390 89
+ 2027 142
= 17 21392
imp 21393 89
all 21394
imp 21395 89
imp 21396 89
imp 21391 21397
imp 21398 89
imp 21399 89
imp 21215 21400
imp 21401 89
imp 21402 89
imp 407 21403
imp 21404 89
imp 21405 89
all 21406
imp 21407 89
imp 21408 89
all 21409
imp 21410 89
imp 21304 5544
imp 21412 89
imp 21413 89
imp 407 21414
imp 21415 89
imp 21416 89
all 21417
imp 21418 89
imp 21419 89
all 21420
imp 21421 89
imp 21315 1276
imp 21422 21423
imp 2993 21351
all 21425
all 21426
= 274 2999
imp 21428 89
all 21429
imp 21430 89
+ 3004 142
= 17 21432
imp 21433 89
all 21434
imp 21435 89
imp 21436 89
imp 21431 21437
imp 21438 89
imp 21439 89
imp 21427 21440
imp 21441 89
imp 21442 89
imp 407 21443
imp 21444 89
imp 21445 89
all 21446
imp 21447 89
imp 21448 89
all 21449
imp 21450 89
imp 21427 3013
imp 21452 89
imp 21453 89
imp 407 21454
imp 21455 89
imp 21456 89
all 21457
imp 21458 89
imp 21459 89
all 21460
imp 21461 89
imp 21462 119
imp 21451 21463
all 21464
spec 21465 5 2666
spec 21424 1 21466
= 127 1674
imp 21468 89
imp 21411 21469
mp 21411 2666 2666
intro 21471
intro 21472
mp 21470 2666 21473
intro 21474
dne 21475
mp 21411 21467 21476
mp 21226 2666 2666
intro 21478
intro 21479
mp 21276 2666 21480
intro 21481
dne 21482
mp 21226 21477 21483
refl 1674
law 21485
subst 21387 5 1 21484 21486
subst 21379 5309 17 21386 21487
mp 21468 2666 2666
intro 21489
intro 21490
mp 21470 2666 21491
intro 21492
dne 21493
subst 4046 1674 17 21488 21494
mp 10366 2666 21495
intro 21496
gen 21497
mp 21279 21378 21498
intro 21499
dne 21500
mp 37 2666 21501
intro 21502
gen 21503
mp 21201 21273 21504
intro 21505
dne 21506
intro 21507
intro 21508
gen 21509
gen 21510
intro 21511
gen 21512
mp 21152 21195 21513
gen 21514
mp 638 21135 21515
intro 21516
imp 21201 89
= 127 5309
imp 21519 89
imp 21226 21520
imp 21521 89
imp 21522 89
all 21523
imp 21524 89
s 19800
= 7 21526
imp 21527 89
all 21528
imp 21529 89
* 1 21526
+ 21531 5
= 127 21532
imp 21533 89
all 21534
imp 21535 89
imp 21536 89
imp 21530 21537
imp 21538 89
imp 21539 89
all 21540
imp 14112 89
all 21542
imp 21543 89
all 21544
spec 491 5 2666
spec 21545 1 21546
spec 489 127 21547
= 142 8037
imp 21549 89
imp 21315 21550
imp 21551 89
imp 21552 89
all 21553
imp 21554 89
spec 21553 1 2666
= 142 400
imp 21557 89
all 21558
imp 21559 89
imp 21560 89
imp 398 21561
imp 21562 89
= 412 335
imp 21564 89
all 21565
imp 21566 89
imp 21567 89
imp 333 21568
imp 21569 89
= 412 4555
imp 21571 89
all 21572
imp 21573 89
imp 21574 89
imp 4554 21575
imp 21576 89
imp 21570 21577
imp 2051 21578
all 21579
all 21580
= 184 2056
imp 21582 89
all 21583
imp 21584 89
+ 2061 17
= 142 21586
imp 21587 89
all 21588
imp 21589 89
imp 21590 89
imp 21585 21591
imp 21592 89
imp 21593 89
imp 21581 21594
imp 21595 89
imp 21596 89
imp 21563 21597
imp 21598 89
imp 21599 89
all 21600
imp 21601 89
spec 21224 17 2666
= 392 14178
imp 21604 89
all 21605
imp 21606 89
+ 14183 51
= 127 21608
imp 21609 89
all 21610
imp 21611 89
imp 21612 89
imp 21607 21613
imp 21614 89
* 416 142
s 21616
= 553 21617
imp 21618 89
all 21619
imp 21620 89
* 1 21617
+ 21622 551
= 275 21623
imp 21624 89
all 21625
imp 21626 89
imp 21627 89
imp 21621 21628
imp 21629 89
imp 1002 21630
imp 549 21631
all 21632
all 21633
imp 21634 21540
imp 21635 89
imp 21636 89
imp 21615 21637
imp 21638 89
spec 21600 5 2666
mp 21615 2666 2666
= 436 2137
imp 21642 89
all 21643
imp 21644 89
* 2858 275
s 21646
= 4550 21647
imp 21648 89
all 21649
imp 21650 89
* 1 21647
+ 21652 4548
= 412 21653
imp 21654 89
all 21655
imp 21656 89
imp 21657 89
imp 21651 21658
imp 21659 89
imp 14914 21660
imp 21645 21661
* 416 412
s 21663
= 13827 21664
imp 21665 89
all 21666
imp 21667 89
* 1 21664
+ 21669 13825
= 498 21670
imp 21671 89
all 21672
imp 21673 89
imp 21674 89
imp 21668 21675
imp 21676 89
imp 859 21677
imp 4682 21678
all 21679
spec 21680 5 2666
spec 21662 1 21681
= 2752 2020
imp 21683 89
all 21684
imp 21685 89
imp 15140 7303
imp 10423 21687
spec 8614 412 8615
spec 21688 493 21689
mp 549 21690 2666
spec 117 412 2666
mp 21686 21691 21692
mp 2323 21682 21693
mp 1002 21694 2666
intro 21695
intro 21696
gen 21697
gen 21698
mp 21634 2666 21699
mp 21539 21700 2666
intro 21701
mp 21636 21641 21702
intro 21703
mp 21639 21640 21704
intro 21705
mp 21602 21603 21706
intro 21707
mp 21226 2666 21708
* 2327 17
s 21710
= 415 21711
imp 21712 89
all 21713
imp 21714 89
* 1 21711
+ 21716 413
= 127 21717
imp 21718 89
all 21719
imp 21720 89
imp 21721 89
imp 21715 21722
imp 21723 89
= 274 21711
imp 21725 89
all 21726
imp 21727 89
+ 21716 142
= 127 21729
imp 21730 89
all 21731
imp 21732 89
imp 21733 89
imp 21728 21734
imp 21735 89
* 2145 127
s 21737
= 2008 21738
imp 21739 89
all 21740
imp 21741 89
* 1 21738
+ 21743 275
= 142 21744
imp 21745 89
all 21746
imp 21747 89
imp 21748 89
imp 21742 21749
imp 21750 89
= 7 21738
imp 21752 89
all 21753
imp 21754 89
+ 21743 5
= 142 21756
imp 21757 89
all 21758
imp 21759 89
imp 21760 89
imp 21755 21761
imp 21762 89
imp 21763 4046
imp 21751 21764
* 4686 142
s 21766
= 184 21767
imp 21768 89
all 21769
imp 21770 89
* 1 21767
+ 21772 17
= 275 21773
imp 21774 89
all 21775
imp 21776 89
imp 21777 89
imp 21771 21778
imp 21779 89
= 7 21767
imp 21781 89
all 21782
imp 21783 89
+ 21772 5
= 275 21785
imp 21786 89
all 21787
imp 21788 89
imp 21789 89
imp 21784 21790
imp 21791 89
imp 21792 119
imp 21780 21793
all 21794
imp 14914 119
imp 14902 21796
all 21797
all 21798
= 498 364
imp 21800 89
all 21801
imp 21802 89
imp 21803 89
imp 362 21804
imp 21805 89
= 498 376
imp 21807 89
all 21808
imp 21809 89
imp 21810 89
imp 375 21811
imp 21812 89
imp 21813 119
imp 21806 21814
all 21815
all 21816
all 21817
spec 389 17 2666
spec 21818 5 21819
spec 21799 273 21820
spec 21795 127 21821
spec 21765 5309 21822
mp 21736 21823 2666
= 2008 276
imp 21825 89
all 21826
imp 21827 89
= 2547 493
imp 21829 89
all 21830
imp 21831 89
* 493 127
s 21833
= 7 21834
imp 21835 89
all 21836
imp 21837 89
* 1 21834
+ 21839 5
= 142 21840
imp 21841 89
all 21842
imp 21843 89
imp 21844 89
imp 21838 21845
imp 21846 89
= 501 21738
imp 21848 89
all 21849
imp 21850 89
+ 21743 499
= 142 21852
imp 21853 89
all 21854
imp 21855 89
imp 21856 89
imp 21851 21857
imp 21858 89
imp 21847 21859
imp 21832 21860
imp 2323 21631
all 21862
spec 21863 142 2666
spec 21861 1 21864
spec 107 273 2666
mp 21828 21865 21866
mp 21539 21867 2666
mp 21724 21824 21868
mp 21519 21709 21869
intro 21870
mp 21522 21556 21871
intro 21872
mp 21555 2666 21873
intro 21874
gen 21875
mp 21541 21548 21876
intro 21877
dne 21878
intro 21879
mp 533 2666 2666
intro 21881
intro 21882
mp 535 2666 21883
intro 21884
dne 21885
mp 533 21880 21886
intro 21887
mp 517 2666 2666
intro 21889
intro 21890
mp 535 2666 21891
intro 21892
dne 21893
mp 517 21888 21894
intro 21895
mp 536 2666 2666
intro 21897
intro 21898
mp 538 2666 21899
intro 21900
dne 21901
mp 536 21896 21902
intro 21903
mp 538 2666 14804
intro 21905
dne 21906
mp 407 21904 21907
intro 21908
mp 539 21909 2666
mp 21525 2666 21910
intro 21911
gen 21912
mp 541 2666 21913
intro 21914
dne 21915
mp 21518 2666 21916
intro 21917
gen 21918
mp 544 2666 21919
intro 21920
dne 21921
intro 21922
gen 21923
gen 21924
gen 21925
mp 608 21517 21926
intro 21927
imp 351 89
all 21929
+ 803 5
= 21931 17
imp 21932 89
all 21933
imp 21934 89
imp 21935 89
imp 375 21936
imp 21937 89
imp 21938 89
all 21939
imp 21940 89
* 208 5
spec 480 21942 2666
spec 21941 17 21943
imp 383 89
all 21945
imp 21946 89
spec 21945 1 2666
= 21931 275
imp 21949 89
all 21950
imp 21951 89
imp 21952 89
imp 375 21953
imp 21954 89
imp 21955 383
* 729 1
+ 21957 5
= 21958 412
imp 21959 89
all 21960
imp 21961 89
imp 21962 89
imp 13962 21963
imp 21964 89
imp 21965 13971
all 21966
= 344 498
imp 21968 89
all 21969
imp 21970 89
imp 21971 89
imp 333 21972
imp 21973 89
= 498 335
imp 21975 89
all 21976
imp 21977 89
imp 21978 89
imp 333 21979
imp 21980 89
imp 21974 21981
all 21982
all 21983
spec 485 127 2666
spec 21984 17 21985
spec 21967 5 21986
spec 21956 1 21987
mp 351 21988 2666
mp 342 21948 21989
intro 21990
mp 21947 2666 21991
intro 21992
gen 21993
mp 21930 21944 21994
intro 21995
dne 21996
gen 21997
gen 21998
gen 21999
mp 492 21928 22000
intro 22001
mp 333 2666 2666
intro 22003
intro 22004
mp 350 2666 22005
intro 22006
dne 22007
mp 333 2666 22008
mp 348 2666 2666
intro 22010
intro 22011
mp 350 2666 22012
intro 22013
dne 22014
spec 366 1 2666
+ 16243 17
= 22017 42
= 803 363
spec 66 329 2666
spec 22019 1 22020
refl 344
law 22022
subst 22018 343 334 22021 22023
= 1 22017
subst 22025 344 142 2666 22023
subst 2690 344 335 22024 22026
mp 336 22016 22027
intro 22028
mp 368 2666 22029
intro 22030
gen 22031
mp 347 22015 22032
intro 22033
dne 22034
mp 339 22009 22035
intro 22036
intro 22037
gen 22038
gen 22039
gen 22040
gen 22041
mp 486 22002 22042
intro 22043
= 314 183
imp 22045 89
all 22046
imp 22047 89
imp 22048 89
imp 313 22049
imp 22050 89
imp 22051 89
all 22052
imp 22053 89
imp 479 22054
all 22055
= 13670 0
imp 22057 89
all 22058
imp 22059 89
imp 22060 89
imp 13669 22061
imp 22062 89
imp 22063 89
all 22064
imp 22065 89
ind 479
+ 58 0
= 22068 0
imp 22069 89
all 22070
imp 22071 89
imp 22072 89
imp 468 22073
imp 22074 89
spec 22064 0 2666
* 208 0
+ 22077 0
= 22078 0
spec 22070 0 2666
* 6 0
+ 22081 0
= 22082 1
mul0 208
law 22084
add0 22077
law 22086
subst 22083 22077 0 22085 22087
mp 22079 22080 22088
intro 22089
mp 22072 20743 22090
intro 22091
mp 22075 22076 22092
intro 22093
mp 22066 22067 22094
+ 284 5
= 22096 296
imp 22097 89
all 22098
imp 22099 89
imp 22100 89
imp 5345 22101
imp 22102 89
imp 22103 89
all 22104
imp 22105 89
mp 473 2666 2666
intro 22107
intro 22108
mp 475 2666 22109
intro 22110
dne 22111
+ 19363 5
= 22113 273
imp 22114 89
all 22115
imp 22116 89
imp 22117 89
imp 13696 22118
imp 22119 89
imp 22120 89
all 22121
imp 22122 89
= 6 296
imp 22124 89
= 14217 273
imp 22126 89
all 22127
imp 22128 89
+ 284 183
= 22130 296
imp 22131 89
all 22132
imp 22133 89
imp 22134 89
imp 22129 22135
imp 22136 89
spec 22121 6 2666
imp 9347 89
= 14222 5
imp 22140 89
all 22141
imp 22142 89
imp 22139 22143
imp 7303 22144
spec 225 6 2666
spec 22145 296 22146
mp 15539 22147 2666
mp 22125 22148 2666
mp 22129 2666 22149
+ 301 6
= 22151 183
spec 22132 1 2666
+ 281 183
= 22154 1
s 314
+ 281 17
s 22157
= 22158 208
refl 22156
law 22160
subst 22159 314 17 2666 22161
addS 301 5
law 22163
subst 22155 22156 183 22162 22164
mp 22152 22153 22165
intro 22166
mp 22134 22150 22167
intro 22168
mp 22137 22138 22169
intro 22170
mp 22123 2666 22171
intro 22172
+ 284 0
= 22174 296
imp 22175 89
all 22176
imp 22177 89
imp 22178 89
imp 9948 22179
imp 22180 89
spec 22121 0 2666
spec 468 127 2666
mp 9948 2666 22183
* 296 208
+ 22185 0
= 22186 183
spec 22176 208 2666
* 273 6
+ 22189 0
= 22190 1
+ 301 296
+ 281 273
= 22193 1
+ 64 1
+ 64 183
= 22195 22196
= 1 273
subst 20808 6 296 2666 21022
refl 296
law 22200
subst 22198 296 6 22199 22201
+ 58 6
refl 22203
law 22204
subst 22197 6 296 22202 22205
subst 22194 22151 183 22165 22206
mulS 296 1
law 22208
add0 22185
law 22210
subst 22191 22185 22192 22209 22211
subst 22191 22192 183 22207 22212
mp 22187 22188 22213
intro 22214
mp 22178 22184 22215
intro 22216
mp 22181 22182 22217
intro 22218
mp 22123 2666 22219
intro 22220
mp 22125 22173 22221
intro 22222
dne 22223
mp 22123 2666 22224
intro 22225
gen 22226
mp 472 22112 22227
intro 22228
dne 22229
intro 22230
mp 313 2666 2666
intro 22232
intro 22233
mp 475 2666 22234
intro 22235
dne 22236
mp 313 22231 22237
mp 22106 2666 22238
intro 22239
gen 22240
mp 478 2666 22241
intro 22242
dne 22243
intro 22244
gen 22245
mp 22056 22095 22246
gen 22247
mp 481 22044 22248
intro 22249
gen 13545
mp 469 22250 22251
intro 22252
= 5 51
= 17 51
= 274 14178
imp 22256 89
all 22257
imp 22258 89
+ 14183 142
= 127 22260
imp 22261 89
all 22262
imp 22263 89
imp 22264 89
imp 22259 22265
imp 22266 89
imp 14191 3875
imp 22267 22268
= 184 14142
imp 22270 89
all 22271
imp 22272 89
+ 14147 17
= 142 22274
imp 22275 89
all 22276
imp 22277 89
imp 22278 89
imp 22273 22279
imp 22280 89
= 7 14142
imp 22282 89
all 22283
imp 22284 89
+ 14147 5
= 142 22286
imp 22287 89
all 22288
imp 22289 89
imp 22290 89
imp 22285 22291
imp 22292 89
imp 22293 119
imp 22281 22294
all 22295
= 412 364
imp 22297 89
all 22298
imp 22299 89
imp 22300 89
imp 362 22301
imp 22302 89
= 412 376
imp 22304 89
all 22305
imp 22306 89
imp 22307 89
imp 375 22308
imp 22309 89
imp 22310 119
imp 22303 22311
all 22312
all 22313
all 22314
spec 389 5 2666
spec 22315 1 22316
spec 387 0 22317
spec 22296 17 22318
spec 22269 51 22319
mp 448 22320 2666
mp 407 22321 2666
intro 22322
mp 448 2666 2666
intro 22324
intro 22325
mp 450 2666 22326
intro 22327
dne 22328
mp 448 22323 22329
intro 22330
mp 435 2666 2666
intro 22332
intro 22333
mp 450 2666 22334
intro 22335
dne 22336
mp 435 22331 22337
intro 22338
mp 451 2666 2666
intro 22340
intro 22341
mp 453 2666 22342
intro 22343
dne 22344
mp 451 22339 22345
intro 22346
mp 453 2666 14804
intro 22348
dne 22349
mp 407 22347 22350
intro 22351
mp 454 22352 2666
mp 22255 2666 22353
intro 22354
gen 22355
mp 456 2666 22356
intro 22357
dne 22358
mp 22254 2666 22359
intro 22360
gen 22361
mp 459 2666 22362
intro 22363
dne 22364
intro 22365
gen 22366
gen 22367
mp 464 22253 22368
intro 22369
+ 803 17
= 22371 275
imp 22372 89
all 22373
imp 22374 89
imp 22375 89
imp 362 22376
imp 22377 89
+ 16388 127
= 22379 412
imp 22380 89
all 22381
imp 22382 89
imp 22383 89
imp 16224 22384
imp 22385 89
= 7 15608
imp 22387 89
all 22388
imp 22389 89
+ 16388 5
= 22391 412
imp 22392 89
all 22393
imp 22394 89
imp 22395 89
imp 22390 22396
imp 22397 89
imp 22398 1276
imp 22386 22399
+ 16400 17
= 22401 498
imp 22402 89
all 22403
imp 22404 89
imp 22405 89
imp 15639 22406
imp 22407 89
= 7 15635
imp 22409 89
all 22410
imp 22411 89
+ 16400 5
= 22413 498
imp 22414 89
all 22415
imp 22416 89
imp 22417 89
imp 22412 22418
imp 22419 89
imp 22420 119
imp 22408 22421
all 22422
= 302 550
imp 22424 89
all 22425
imp 22426 89
imp 22427 89
imp 300 22428
imp 22429 89
= 314 550
imp 22431 89
all 22432
imp 22433 89
imp 22434 89
imp 313 22435
imp 22436 89
imp 22437 119
imp 22430 22438
all 22439
all 22440
spec 326 142 2666
spec 22441 328 22442
spec 22423 5 22443
spec 22400 1 22444
+ 15613 5
= 412 22446
imp 22447 89
all 22448
imp 22449 89
imp 22450 89
imp 22390 22451
imp 22452 89
imp 22453 22398
+ 16422 5
= 22455 498
imp 22456 89
all 22457
imp 22458 89
imp 22459 89
imp 850 22460
imp 22461 89
imp 859 22462
all 22463
= 550 335
imp 22465 89
all 22466
imp 22467 89
imp 22468 89
imp 333 22469
imp 22470 89
= 344 550
imp 22472 89
all 22473
imp 22474 89
imp 22475 89
imp 333 22476
imp 22477 89
imp 22471 22478
all 22479
all 22480
spec 355 142 2666
spec 22481 127 22482
spec 22464 17 22483
spec 22454 5 22484
mp 371 22485 2666
mp 22378 22445 22486
spec 22454 1 22484
mp 383 22488 2666
mp 21955 22487 22489
intro 22490
intro 22491
gen 22492
gen 22493
gen 22494
gen 22495
gen 22496
mp 390 22370 22497
intro 22498
mp 341 2666 22005
intro 22500
dne 22501
mp 333 2666 22502
spec 22373 1 2666
= 22017 1
subst 22505 335 142 16168 22024
mp 345 22504 22506
intro 22507
mp 22375 2666 22508
intro 22509
gen 22510
mp 338 16161 22511
intro 22512
dne 22513
mp 348 22503 22514
intro 22515
intro 22516
gen 22517
gen 22518
gen 22519
gen 22520
mp 356 22499 22521
intro 22522
imp 286 89
all 22524
= 282 22157
= 8018 3353
= 142 127
imp 22527 22528
spec 12833 17 12834
spec 22529 281 22530
+ 19800 142
= 22532 1
= 412 1
+ 19363 127
+ 19800 127
= 22535 22536
= 436 276
imp 22538 89
all 22539
imp 22540 89
= 274 493
imp 22542 89
all 22543
imp 22544 89
+ 570 127
= 22546 412
+ 19363 142
= 22548 412
imp 22549 219
imp 22547 22550
imp 22545 22551
= 2008 2020
imp 22553 89
all 22554
imp 22555 89
+ 2055 142
= 22557 498
* 493 1
+ 22559 275
= 22560 498
imp 22561 219
imp 22558 22562
imp 22556 22563
all 22564
= 2547 2137
imp 22566 89
all 22567
imp 22568 89
+ 2021 275
= 22570 550
* 2020 1
+ 22572 17
= 22573 550
imp 22574 219
imp 22571 22575
imp 22569 22576
all 22577
all 22578
= 274 2997
imp 22580 89
all 22581
imp 22582 89
+ 2804 127
= 22584 978
* 2137 1
+ 22586 17
= 22587 978
imp 22588 219
imp 22585 22589
imp 22583 22590
all 22591
all 22592
all 22593
all 12764
spec 294 275 2666
spec 22595 142 22596
spec 22594 17 22597
spec 22579 127 22598
spec 22565 1 22599
spec 22552 5 22600
mp 22541 22601 2666
mp 286 22602 2666
mp 283 22603 2666
mp 123 8883 22604
= 2008 493
imp 22606 89
all 22607
imp 22608 89
= 22532 412
= 22535 412
imp 22611 677
imp 22610 22612
imp 22609 22613
= 2547 2020
imp 22615 89
all 22616
imp 22617 89
+ 2055 275
= 22619 498
+ 22559 142
= 22621 498
imp 22622 219
imp 22620 22623
imp 22618 22624
all 22625
= 3100 2137
imp 22627 89
all 22628
imp 22629 89
+ 2021 412
= 22631 550
imp 22632 22575
imp 22630 22633
all 22634
all 22635
spec 22594 127 22597
spec 22636 17 22637
spec 22626 5 22638
spec 22614 1 22639
mp 280 22640 2666
mp 283 22641 2666
mp 286 22642 2666
mp 219 22605 22643
subst 1131 5 1 22644 2693
subst 1151 1 5 22645 3918
refl 22157
law 22647
subst 22537 5 1 22646 22648
= 1 22546
refl 285
law 22651
subst 22650 285 275 2666 22652
subst 22534 285 22157 22649 22653
subst 22533 275 22157 22654 2666
mp 22526 22531 22655
mp 10366 2666 22656
intro 22657
gen 22658
mp 22525 2666 22659
intro 22660
dne 22661
mp 37 2666 22662
intro 22663
gen 22664
mp 305 2666 22665
intro 22666
dne 22667
intro 22668
mp 318 2666 2666
intro 22670
intro 22671
mp 320 2666 22672
intro 22673
dne 22674
mp 318 22669 22675
intro 22676
mp 320 2666 22234
intro 22678
dne 22679
mp 313 22677 22680
intro 22681
mp 321 22682 2666
intro 22683
mp 306 2666 2666
intro 22685
intro 22686
mp 308 2666 22687
intro 22688
dne 22689
mp 306 22684 22690
intro 22691
intro 13712
intro 22693
mp 308 2666 22694
intro 22695
dne 22696
mp 300 22692 22697
intro 22698
mp 309 22699 2666
intro 22700
intro 22701
gen 22702
gen 22703
gen 22704
gen 22705
mp 327 22523 22706
intro 22707
s 22532
+ 22709 1
= 22710 22532
imp 22711 89
all 22712
imp 22713 89
spec 196 282 2666
+ 22546 1
= 22716 22532
imp 22717 89
all 22718
imp 22719 89
= 22710 22546
imp 22721 89
all 22722
imp 22723 89
+ 21833 275
s 22725
+ 22726 1
* 493 17
+ 22728 142
= 22727 22729
imp 22730 89
all 22731
imp 22732 89
+ 22729 1
= 22734 5
imp 22735 89
all 22736
imp 22737 89
= 22727 5
imp 22739 89
all 22740
imp 22741 89
imp 22738 22742
imp 22733 22743
* 2020 142
+ 22745 412
s 22746
+ 22747 1
= 22748 17
imp 22749 89
all 22750
imp 22751 89
= 22748 5
imp 22753 89
all 22754
imp 22755 89
imp 123 22756
imp 22752 22757
all 22758
s 282
spec 140 22760 2666
spec 22759 285 22761
spec 22744 282 22762
+ 19800 276
+ 22764 1
= 22765 22546
imp 22766 89
all 22767
imp 22768 89
= 22710 22764
imp 22770 89
all 22771
imp 22772 89
+ 21833 493
= 22727 22774
imp 22775 89
all 22776
imp 22777 89
+ 22774 1
= 22779 5
imp 22780 89
all 22781
imp 22782 89
imp 22783 22742
imp 22778 22784
spec 22759 22193 22761
spec 22785 285 22786
+ 19800 273
+ 22788 1
= 22789 22764
imp 22790 89
all 22791
imp 22792 89
= 22710 22788
imp 22794 89
all 22795
imp 22796 89
+ 21833 276
= 22727 22798
imp 22799 89
all 22800
imp 22801 89
+ 22798 1
= 22803 5
imp 22804 89
all 22805
imp 22806 89
imp 22807 22742
imp 22802 22808
+ 281 296
spec 22759 22810 22761
spec 22809 22193 22811
= 22760 22810
= 22709 1
imp 22814 22742
spec 125 22760 2666
spec 22815 22810 22816
= 1 22788
addS 281 127
law 22819
refl 22810
law 22821
subst 22818 22810 22760 22820 22822
mp 22813 22817 22823
mp 22797 22812 22824
+ 19800 1
= 22826 19800
imp 22827 89
all 22828
imp 22829 89
+ 21833 1
= 22831 21833
imp 22832 89
all 22833
imp 22834 89
+ 21833 5
= 22803 22836
imp 22837 89
all 22838
imp 22839 89
imp 12897 22840
imp 22835 22841
+ 22745 1
= 22843 22745
imp 22844 89
all 22845
imp 22846 89
+ 22745 17
+ 22848 1
+ 22745 5
= 22849 22850
imp 22851 89
all 22852
imp 22853 89
imp 123 22854
imp 22847 22855
all 22856
+ 14665 1
= 22858 127
imp 22859 89
all 22860
imp 22861 89
+ 14665 17
+ 22863 1
= 22864 150
imp 22865 89
all 22866
imp 22867 89
imp 123 22868
imp 22862 22869
all 22870
all 22871
spec 159 281 2666
spec 22872 281 22873
spec 22857 296 22874
spec 22842 273 22875
spec 107 281 2666
mp 22830 22876 22877
mp 280 22878 2666
mp 22793 22825 22879
mp 22773 22787 22880
+ 570 1
= 22882 22546
imp 22883 89
all 22884
imp 22885 89
= 22765 570
imp 22887 89
all 22888
imp 22889 89
= 22779 22728
imp 22891 89
all 22892
imp 22893 89
+ 22728 1
= 22895 5
imp 22896 89
all 22897
imp 22898 89
imp 22899 22783
imp 22894 22900
+ 22745 2020
+ 22902 1
= 22903 17
imp 22904 89
all 22905
imp 22906 89
= 22903 5
imp 22908 89
all 22909
imp 22910 89
imp 123 22911
imp 22907 22912
all 22913
spec 140 22193 2666
spec 22914 284 22915
spec 22901 285 22916
* 276 183
+ 22918 1
= 22919 570
imp 22920 89
all 22921
imp 22922 89
= 22765 22918
imp 22924 89
all 22925
imp 22926 89
* 493 296
= 22779 22928
imp 22929 89
all 22930
imp 22931 89
+ 22928 1
= 22933 5
imp 22934 89
all 22935
imp 22936 89
imp 22937 22783
imp 22932 22938
spec 22914 22189 22915
spec 22939 284 22940
= 22193 22189
= 22764 1
imp 22943 22783
spec 125 22193 2666
spec 22944 22189 22945
= 1 22918
mulS 273 5
law 22948
refl 22189
law 22950
subst 22947 22189 22193 22949 22951
mp 22942 22946 22952
mp 22927 22941 22953
= 22933 2055
imp 22955 89
all 22956
imp 22957 89
imp 7303 22958
imp 21832 22959
= 3100 2020
imp 22961 89
all 22962
imp 22963 89
* 2020 17
+ 22965 1
= 22966 2021
imp 22967 89
all 22968
imp 22969 89
imp 123 22970
imp 22964 22971
all 22972
= 3128 127
imp 22974 89
all 22975
imp 22976 89
* 2137 17
+ 22978 1
= 22979 163
imp 22980 89
all 22981
imp 22982 89
imp 123 22983
imp 22977 22984
all 22985
all 22986
spec 172 273 2666
spec 22987 273 22988
spec 22973 6 22989
spec 22960 1 22990
mp 21828 22991 21866
mp 201 22992 2666
mp 22923 22954 22993
mp 22890 22917 22994
= 285 285
spec 22884 17 2666
mp 22996 22997 22652
intro 22998
mp 22886 22995 22999
mp 22769 22881 23000
mp 22724 22763 23001
= 285 282
= 22546 1
imp 23004 22738
spec 125 285 2666
spec 23005 282 23006
= 1 22532
refl 282
law 23009
subst 23008 282 275 2666 23010
subst 23004 275 282 23011 2666
mp 23003 23007 23012
mp 22720 23002 23013
mp 22714 22715 23014
intro 23015
mp 201 23016 9503
intro 23017
dne 23018
intro 23019
intro 23020
intro 23021
gen 23022
gen 23023
gen 23024
gen 23025
gen 23026
gen 23027
mp 295 22708 23028
intro 23029
imp 1151 89
spec 224 5 6103
mp 219 23032 13292
spec 20927 1 20928
subst 1151 1 5 2666 3918
mp 119 23034 23035
mp 123 2666 23036
intro 23037
mp 23031 23033 23038
intro 23039
gen 23040
gen 23041
mp 272 23030 23042
intro 23043
mp 257 2666 2666
intro 23045
intro 23046
mp 260 2666 23047
intro 23048
dne 23049
mp 256 23050 2666
intro 23051
intro 23052
gen 23053
gen 23054
gen 23055
mp 265 23044 23056
intro 23057
spec 213 1 2666
mp 207 23059 13519
intro 23060
gen 23061
mp 252 23058 23062
intro 23063
imp 132 89
= 236 235
= 235 6949
imp 23067 7352
imp 19189 23068
= 6949 236
imp 23070 1275
imp 11638 23071
all 23072
spec 241 5 2666
spec 23073 17 23074
spec 23069 1 23075
imp 20770 720
spec 221 17 2666
spec 23077 5 23078
mp 23065 23079 2666
mp 256 23076 23080
* 127 6
= 1 23082
refl 235
law 23084
subst 23083 235 236 2666 23085
mp 23066 23081 23086
subst 1131 5 17 23087 2693
mp 37 2666 23088
intro 23089
= 6949 235
imp 23091 10366
imp 147 23092
* 142 208
= 23094 236
imp 23095 10439
imp 12271 23096
all 23097
spec 241 17 2666
spec 23098 5 23099
spec 23093 1 23100
mp 132 23101 2666
mp 237 23102 2666
mp 37 2666 23103
intro 23104
mp 23065 23090 23105
intro 23106
dne 23107
intro 23108
gen 23109
gen 23110
gen 23111
mp 245 23064 23112
intro 23113
= 20386 0
= 142 143
= 1 11945
refl 3405
law 23118
subst 23117 3405 127 10963 23119
subst 23116 0 1 8916 23120
subst 4046 128 17 2666 23121
intro 23122
= 22195 0
= 17406 0
imp 23125 206
spec 233 64 2666
spec 23126 1 23127
+ 6914 5
= 23129 1
= 1 20779
mulS 1 5
law 23132
refl 20386
law 23134
subst 23131 20386 22195 23133 23135
subst 23130 20386 0 2666 23136
mp 23124 23128 23137
mp 206 23123 23138
intro 23139
+ 23082 20386
+ 23082 0
= 23141 23142
+ 1 20779
= 23144 2721
= 20779 0
imp 23145 23146
+ 1 20784
= 23148 13
= 20784 5
imp 23149 23150
all 23151
spec 46 20386 2666
spec 23152 0 23153
spec 23147 23082 23154
* 142 183
+ 23156 20779
= 23157 1
* 128 6
* 11698 183
= 23160 1
* 17 6
* 127 183
= 23163 1
+ 23156 0
= 1 23165
add0 23082
law 23167
refl 23142
law 23169
subst 23166 23142 23082 23168 23170
= 1 23156
refl 23082
law 23173
subst 23172 23082 23162 2666 23174
subst 23164 23082 23142 23171 23175
= 23160 9366
refl 23159
law 23178
subst 23177 128 17 2666 23179
subst 23161 23162 23142 23176 23180
+ 6683 127
+ 64 23182
+ 1 23183
= 1 23160
* 3353 3345
* 11484 3336
= 23187 1
+ 1 64
+ 23189 23182
+ 19457 1
+ 5 17406
= 23191 23192
spec 22 64 4439
spec 23193 23182 23194
* 1 3345
* 127 3345
+ 23196 23197
* 5 3336
* 142 3336
+ 23199 23200
= 23201 1
+ 23189 23197
+ 19457 23200
= 23204 23191
= 23200 1
+ 127 6683
spec 8019 6683 8020
+ 5894 163
+ 5896 161
= 23210 1
+ 127 163
+ 142 161
= 23213 143
refl 23212
law 23215
subst 23214 163 6683 6997 23216
= 23210 19737
refl 23209
law 23219
subst 23218 5894 127 5902 23220
subst 23211 23212 23207 23217 23221
spec 5914 5 5920
subst 23206 23209 23207 23222 23223
subst 23206 23207 23182 23208 23224
refl 23203
law 23226
subst 23205 23197 23182 23225 23227
+ 1 23200
= 23201 23229
= 23199 1
+ 52 64
+ 3642 6914
+ 1 6914
= 23233 23234
refl 23232
law 23236
subst 23235 52 1 8771 23237
spec 8783 5 8785
subst 23231 23232 23189 23238 23239
refl 23198
law 23241
subst 23230 23196 23189 23240 23242
subst 23202 23203 23190 23228 23243
* 11484 1
+ 59 1234
= 23245 23246
spec 79 127 16863
spec 23247 3345 23248
subst 23188 23198 23190 23244 23249
subst 23188 23190 23184 23195 23250
* 3353 6
* 11484 183
= 23253 23245
refl 23252
law 23255
subst 23254 6 3345 9362 23256
spec 8019 1 8020
subst 23177 128 3353 23258 23179
subst 23161 23252 23186 23257 23259
subst 23161 23186 23184 23251 23260
subst 23185 23159 23184 23261 23179
+ 23182 23189
+ 1859 142
+ 23264 19457
= 23265 1
+ 64 127
+ 1 23267
+ 6683 23268
+ 6914 142
+ 5 23270
+ 1859 23271
= 23272 1
+ 6683 23267
+ 1 23274
+ 1859 23270
+ 5 23276
= 23277 8
+ 1859 17406
+ 6914 18671
= 23279 23280
spec 19629 64 19630
spec 23281 127 23282
refl 23275
law 23284
subst 23278 23274 23183 23283 23285
spec 19629 1 19630
spec 18673 23267 23287
subst 23273 23275 23184 23286 23288
+ 127 23189
+ 6683 23290
+ 142 19457
+ 1859 23292
= 23293 18671
= 23292 1
+ 127 64
+ 1 23296
+ 142 6914
+ 5 23298
= 23299 8
spec 8019 64 8020
refl 23297
law 23302
subst 23300 23296 23267 23301 23303
spec 12082 64 17182
subst 23295 23297 23268 23304 23305
refl 23291
law 23307
subst 23294 23290 23268 23306 23308
+ 23264 1
+ 1859 143
= 23310 23311
+ 1028 5
+ 23313 1
= 23314 19625
all 23315
spec 23 6683 2666
spec 23316 127 23317
spec 23312 23189 23318
subst 23266 23291 23269 23309 23319
subst 23266 23269 23184 23289 23320
+ 23182 20386
+ 23264 20779
= 23323 23310
= 20779 1
= 20779 59
subst 23326 6 3345 9362 23135
subst 23325 23196 23189 23240 23327
refl 23322
law 23329
subst 23324 20386 23189 23328 23330
= 23157 23144
= 23156 1
= 23156 1234
subst 23334 6 3345 9362 23174
subst 23333 23197 23182 23225 23335
refl 23141
law 23337
subst 23332 23082 23182 23336 23338
subst 23158 23322 23263 23331 23339
subst 23158 23263 23184 23321 23340
subst 23158 23184 23159 23262 23341
subst 23158 23159 23142 23181 23342
mp 23143 23155 23343
mp 23115 23140 23344
mp 10366 2666 23345
intro 23346
gen 23347
mp 131 2666 23348
intro 23349
dne 23350
intro 23351
intro 23352
gen 23353
gen 23354
gen 23355
mp 242 23114 23356
intro 23357
+ 5 208
= 23359 0
= 208 0
imp 23360 23361
imp 232 23362
all 23363
= 2721 0
imp 23365 10275
ind 232
mp 23366 23367 10324
= 9 0
nz 8
law 23370
s 18
= 23372 1
+ 17 6
= 1 23374
addS 5 1
law 23376
refl 23359
law 23378
subst 23375 23359 9 23377 23379
subst 23373 23359 0 2666 23380
mp 23369 23371 23381
intro 23382
dne 23383
intro 23384
intro 23385
gen 23386
mp 23364 23368 23387
gen 23388
mp 234 23358 23389
intro 23390
spec 8614 1 8615
spec 7305 5 23392
spec 14488 1 14489
mp 123 23394 2666
mp 202 23395 2666
mp 201 23393 23396
mp 219 23397 2666
mp 8596 8597 23398
intro 23399
dne 23400
intro 23401
intro 23402
gen 23403
gen 23404
mp 230 23391 23405
intro 23406
mp 207 23059 2666
= 274 127
imp 23409 89
all 23410
imp 23411 89
spec 23410 1 2666
+ 273 5
= 23414 1
= 1 148
refl 150
law 23417
subst 23416 150 17 2666 23418
subst 1112 17 150 23419 13070
= 23414 143
+ 51 3353
+ 127 208
+ 142 6
= 1 23424
= 23424 1
+ 127 246
+ 142 3345
= 23428 1
+ 51 11698
= 23430 246
refl 3376
law 23432
subst 23431 128 3353 23258 23433
+ 142 246
+ 51 143
= 23435 23436
spec 17174 51 17175
spec 23437 1 23438
subst 23429 3376 23422 23434 23439
= 23424 143
refl 23423
law 23442
subst 23441 208 246 19235 23443
subst 23426 23427 23422 23440 23444
subst 23425 23423 23422 23445 23443
+ 16929 5
= 23447 1
+ 16929 1
= 23449 23436
spec 3349 127 3350
spec 23450 1 23451
subst 23448 3376 23422 23434 23452
= 23414 13
refl 436
law 23455
subst 23454 296 3361 17732 23456
subst 23415 3375 23422 23453 23457
subst 23415 23422 23423 23446 23458
subst 23421 208 5 13665 23459
subst 23415 150 17 23420 23460
mp 7296 23413 23461
intro 23462
mp 23412 2666 23463
intro 23464
gen 23465
mp 211 23408 23466
intro 23467
dne 23468
mp 7299 2666 23469
intro 23470
= 127 128
subst 23472 0 1 8916 11823
subst 3875 25 5 2666 23473
mp 37 2666 23474
intro 23475
dne 23476
mp 7299 2666 23477
intro 23478
mp 207 23471 23479
intro 23480
dne 23481
mp 7299 2666 23482
intro 23483
gen 23484
mp 122 2666 23485
intro 23486
dne 23487
intro 23488
intro 23489
gen 23490
gen 23491
mp 226 23407 23492
intro 23493
imp 201 89
= 8 183
imp 23496 89
all 23497
imp 23498 89
imp 23495 23499
all 23500
imp 221 23501
all 23502
imp 112 89
imp 23504 1195
all 23505
ind 221
mp 112 2666 12286
intro 23508
dne 23509
intro 23510
gen 23511
mp 23506 23507 23512
spec 190 1 2666
spec 189 17 23514
spec 23077 1 2666
imp 892 12697
spec 190 17 2666
spec 23517 1 23518
mp 136 23519 2666
subst 8611 208 5 13665 23520
mp 7299 2666 23521
intro 23522
mp 685 23516 23523
mp 677 23515 23524
subst 4663 208 5 13665 23525
mp 7207 2666 23526
intro 23527
gen 23528
mp 211 23408 23529
intro 23530
dne 23531
mp 23499 2666 23532
intro 23533
spec 112 6 2666
subst 20703 0 1 8916 23535
mp 23499 2666 23536
intro 23537
mp 207 23534 23538
intro 23539
dne 23540
intro 23541
gen 23542
intro 23543
gen 23544
mp 23503 23513 23545
mp 222 23494 23546
intro 23547
imp 23361 89
= 6 208
imp 23550 89
all 23551
imp 23552 89
imp 23549 23553
imp 213 23554
all 23555
imp 10275 89
= 0 208
imp 23558 89
all 23559
imp 23560 89
imp 23557 23561
ind 213
mp 10275 2666 2788
intro 23564
dne 23565
intro 23566
mp 23562 23563 23567
= 208 208
spec 23551 1 2666
refl 208
law 23571
mp 23569 23570 23572
intro 23573
intro 23574
intro 23575
gen 23576
mp 23556 23568 23577
mp 214 23548 23578
intro 23579
mp 201 23393 2666
spec 125 1 2666
spec 124 5 23582
mp 1151 23583 10936
mp 219 23581 23584
mp 8596 8597 23585
intro 23586
intro 23587
gen 23588
gen 23589
mp 205 23580 23590
intro 23591
nz 1
law 23593
= 23359 4452
+ 1 6
= 23596 2721
= 6 0
imp 23597 23598
+ 1 183
= 23600 13
= 183 5
imp 23601 23602
all 23603
spec 46 208 2666
spec 23604 0 23605
spec 23599 5 23606
= 23374 1
subst 19199 5 4452 11916 2666
+ 17 3345
= 23610 1
spec 9292 1 9297
subst 23611 3347 19196 19206 23612
= 23374 25
subst 23614 208 246 19235 23379
subst 23608 4421 19196 23613 23615
subst 23608 19196 7 19214 23616
subst 23608 7 4452 23609 23617
mp 23595 23607 23618
mp 23361 23594 23619
mp 89 2666 23620
intro 23621
gen 23622
mp 194 2666 23623
intro 23624
dne 23625
intro 23626
gen 23627
mp 197 23592 23628
intro 23629
spec 12720 1 2666
+ 296 5
= 23632 208
subst 1131 5 25 11797 2693
= 23632 1
+ 51 42
s 25
s 150
= 1 23638
= 23638 1
+ 42 51
+ 1379 51
= 23642 1
+ 1 3336
spec 4422 17 4424
+ 1 3364
+ 5 3366
= 23647 8
refl 23646
law 23649
subst 23648 3364 3336 3371 23650
= 11575 9293
spec 22 17 4439
spec 23652 51 23653
subst 23643 23646 23644 23651 23654
subst 23643 23644 23636 23645 23655
s 42
= 1 23642
+ 42 0
s 23659
+ 1379 0
s 23661
= 23662 208
add0 42
law 23664
refl 23660
law 23666
subst 23663 23659 42 23665 23667
addS 42 0
law 23669
subst 23643 23660 23657 23668 23670
refl 23641
law 23672
subst 23658 23641 23657 23671 23673
= 23638 208
refl 23637
law 23676
subst 23675 25 42 11151 23677
subst 23640 23657 23641 23674 23678
subst 23640 23641 23636 23656 23679
subst 23639 23637 23636 23680 23677
+ 3361 5
= 23682 1
+ 51 150
= 23684 246
refl 9291
law 23686
subst 23685 25 42 11151 23687
spec 3377 1 3378
subst 23683 9291 23636 23688 23689
= 23632 13
refl 184
law 23692
subst 23691 183 3336 3419 23693
subst 23635 9302 23636 23690 23694
subst 23635 23636 23637 23681 23695
subst 23633 25 5 23634 23696
mp 185 23631 23697
intro 23698
mp 12722 2666 23699
intro 23700
gen 23701
mp 122 2666 23702
intro 23703
dne 23704
intro 23705
gen 23706
gen 23707
mp 191 23630 23708
intro 23709
spec 145 1 2666
+ 128 5
= 23712 18
= 12098 128
= 11698 127
imp 23714 23715
= 11710 8
= 11709 5
imp 23717 23718
all 23719
spec 40 128 2666
spec 23720 17 23721
spec 23716 5 23722
+ 11698 17
= 23724 1
+ 1 1379
+ 148 5
= 1 23727
= 23727 1
+ 1317 5
= 23730 1
+ 5 3353
spec 32 127 17039
+ 17 11698
= 23734 25
refl 9293
law 23736
subst 23735 128 3353 23258 23737
+ 17 143
= 11584 23739
spec 3629 127 3630
spec 23740 1 23741
subst 23731 9293 23732 23738 23742
subst 23731 23732 23726 23733 23743
= 23727 13
refl 174
law 23746
subst 23745 150 1379 11437 23747
subst 23729 11575 23726 23744 23748
subst 23728 174 23726 23749 23747
+ 3353 5
+ 11484 17
= 23752 1
+ 1 150
+ 5 148
= 23755 8
refl 23754
law 23757
subst 23756 150 1379 11437 23758
+ 11484 1
= 23760 12081
spec 22 127 4439
spec 23761 5 23762
subst 23753 23754 23726 23759 23763
= 23724 42
refl 23712
law 23766
subst 23765 128 3353 23258 23767
subst 23725 23751 23726 23764 23768
subst 23725 23726 174 23750 23769
subst 23725 174 18 2666 23770
mp 23713 23723 23771
mp 129 23711 23772
intro 23773
mp 147 2666 23774
intro 23775
gen 23776
mp 177 2666 23777
intro 23778
dne 23779
intro 23780
gen 23781
gen 23782
gen 23783
mp 182 23710 23784
intro 23785
+ 6953 1
= 23787 161
imp 23788 89
all 23789
imp 23790 89
* 412 142
+ 23792 1
= 23793 6953
imp 23794 89
all 23795
imp 23796 89
+ 6683 1234
+ 6953 23798
= 23799 161
spec 23795 23798 2666
+ 1859 64
+ 23792 23802
= 23803 597
= 1 11722
refl 808
law 23806
subst 23805 808 142 2666 23807
subst 9076 142 808 23808 12841
* 11722 5
+ 1859 23810
+ 23792 23811
* 11722 1
= 23812 23813
= 1 11698
refl 128
law 23816
subst 23815 128 17 2666 23817
subst 1112 17 128 23818 13070
= 23812 1
+ 6683 1028
+ 5309 23821
+ 64 23822
* 808 128
* 11722 11698
= 1 23825
= 23825 1
* 11491 3353
+ 17 412
* 23829 11484
= 23830 1
+ 64 6683
+ 5309 1028
+ 23832 23833
+ 6914 1859
+ 413 6651
+ 23835 23836
= 23837 1
+ 6683 23833
+ 64 23839
+ 1859 23836
+ 6914 23841
= 23842 17406
+ 1859 12076
+ 413 18671
= 23844 23845
spec 19629 5309 19630
spec 23846 1028 23847
refl 23840
law 23849
subst 23843 23839 23822 23848 23850
+ 23835 1
= 23852 23280
spec 17516 6683 17517
spec 23853 23833 23854
subst 23838 23840 23823 23851 23855
* 5 3353
* 275 3353
+ 23857 23858
* 17 11484
* 412 11484
+ 23860 23861
= 23862 1
+ 23832 23858
+ 23835 23861
= 23865 23852
= 23861 1
+ 1321 6953
+ 1476 23792
= 23869 1
+ 5309 6953
+ 413 23792
= 23872 12076
spec 12107 127 12108
refl 23871
law 23875
subst 23873 6953 1028 23874 23876
+ 1 23792
= 23869 23878
refl 23868
law 23880
subst 23879 1321 5309 12109 23881
subst 23870 23871 23833 23877 23882
* 412 8
+ 1476 1478
= 23884 23885
spec 13343 1 13344
spec 23886 127 23887
subst 23867 23868 23833 23883 23888
refl 23864
law 23890
subst 23866 23858 23833 23889 23891
+ 1 23861
= 23862 23893
= 23860 1
+ 59 6683
+ 69 1859
= 23897 19479
refl 23896
law 23899
subst 23898 59 64 18727 23900
spec 3666 1 3667
spec 72 127 23902
subst 23895 23896 23832 23901 23903
refl 23859
law 23905
subst 23894 23857 23832 23904 23906
subst 23863 23864 23834 23892 23907
* 23829 1
+ 70 1478
= 23909 23910
spec 3686 275 3687
spec 23911 3353 23912
subst 23831 23859 23834 23908 23913
subst 23831 23834 23823 23856 23914
* 11491 128
* 23829 11698
= 23917 23909
refl 23916
law 23919
subst 23918 128 3353 23258 23920
* 1 11698
= 23825 23922
spec 11220 5 11221
refl 23824
law 23925
subst 23923 808 11491 23924 23926
subst 23827 23916 23828 23921 23927
subst 23827 23828 23823 23915 23928
subst 23826 23824 23823 23929 23926
+ 5309 6683
+ 64 23931
+ 1028 23932
+ 413 1859
+ 6914 23934
+ 6651 23935
= 23936 1
+ 1028 23931
+ 64 23938
+ 6651 23934
+ 6914 23940
= 23941 17406
= 23940 1
+ 1028 6683
+ 5309 23944
+ 6651 1859
+ 413 23946
= 23947 12076
+ 6651 1
+ 1 6651
= 23949 23950
spec 15 1028 2666
spec 23951 6683 23952
refl 23945
law 23954
subst 23948 23944 23821 23953 23955
+ 6651 12076
+ 413 23949
= 23957 23958
+ 6763 8
+ 6763 1
+ 5 23961
= 23960 23962
all 23963
spec 34 1028 2666
spec 23964 5309 23965
spec 23959 6683 23966
subst 23943 23945 23822 23956 23967
refl 23939
law 23969
subst 23942 23938 23822 23968 23970
+ 6651 17406
+ 6914 23949
= 23972 23973
spec 23964 64 23965
spec 23974 23931 23975
subst 23937 23939 23823 23971 23976
+ 6683 5935
+ 1028 23978
+ 6651 23811
= 23980 23949
= 23811 1
+ 64 5309
+ 6683 23983
+ 6914 413
+ 1859 23985
= 23986 1
+ 6683 5309
+ 64 23988
+ 1859 413
+ 6914 23990
= 23991 17406
spec 19480 5309 19481
refl 23989
law 23994
subst 23992 23988 23931 23993 23995
spec 23281 5309 23282
subst 23987 23989 23932 23996 23997
= 23811 18671
= 23810 1
* 11491 1
* 23829 5
= 24002 1
+ 59 1321
+ 69 1476
= 24005 1
+ 64 1321
+ 6914 1476
= 24008 17406
refl 24007
law 24010
subst 24009 1321 5309 12109 24011
= 24005 13312
refl 24004
law 24014
subst 24013 59 64 18727 24015
subst 24006 24007 23983 24012 24016
spec 23911 1 23912
subst 24003 24004 23983 24017 24018
= 23810 64
refl 5935
law 24021
subst 24020 808 11491 23924 24022
subst 24000 24001 23983 24019 24023
refl 23978
law 24025
subst 23999 5935 23983 24024 24026
subst 23982 23984 23932 23998 24027
refl 23979
law 24029
subst 23981 23978 23932 24028 24030
+ 1 23811
= 23812 24032
+ 6953 23978
refl 24034
law 24035
subst 24033 6953 1028 23874 24036
subst 23820 23979 23933 24031 24037
subst 23820 23933 23823 23977 24038
subst 23820 23823 23824 23930 24039
subst 23814 128 17 23819 24040
subst 23804 808 142 23809 24041
mp 23800 23801 24042
intro 24043
mp 23797 2666 24044
intro 24045
gen 24046
mp 131 2666 24047
intro 24048
dne 24049
mp 23791 2666 24050
intro 24051
gen 24052
mp 146 2666 24053
intro 24054
dne 24055
intro 24056
intro 24057
gen 24058
gen 24059
gen 24060
gen 24061
mp 173 23786 24062
intro 24063
+ 275 127
+ 24065 1
= 24066 148
imp 24067 89
all 24068
imp 24069 89
+ 412 142
+ 24071 1
= 24072 24065
imp 24073 89
all 24074
imp 24075 89
+ 24065 8
= 24077 148
spec 24074 8 2666
+ 24071 18
= 24080 3353
= 24080 11723
= 24080 1
+ 5 12033
+ 1 24084
+ 808 128
+ 11722 11698
= 1 24087
= 24087 1
+ 11491 3353
+ 23829 11484
= 24091 1
+ 1 12033
+ 5 24093
spec 32 12033 17039
+ 275 3353
+ 5 24096
+ 412 11484
+ 17 24098
= 24099 25
= 24098 1
+ 1 24065
+ 5 24071
= 24103 8
spec 11220 127 11221
refl 24102
law 24106
subst 24104 24065 12033 24105 24107
+ 498 8
+ 5 2752
= 24109 24110
all 24111
spec 34 275 2666
spec 24112 1 24113
spec 11108 127 24114
subst 24101 24102 24093 24108 24115
refl 24097
law 24117
subst 24100 24096 24093 24116 24118
+ 23829 1
+ 17 2736
= 24120 24121
spec 3629 275 3630
spec 24122 3353 24123
subst 24092 24097 24094 24119 24124
subst 24092 24094 24085 24095 24125
+ 11491 128
+ 23829 11698
= 24128 24120
refl 24127
law 24130
subst 24129 128 3353 23258 24131
+ 1 11698
= 24087 24133
refl 24086
law 24135
subst 24134 808 11491 23924 24136
subst 24089 24127 24090 24132 24137
subst 24089 24090 24085 24126 24138
subst 24088 24086 24085 24139 24136
+ 12033 13
+ 12043 11556
= 24142 1
+ 1 11491
+ 127 24144
+ 5 23829
+ 142 24146
= 24147 1
+ 127 11491
+ 1 24149
+ 142 23829
+ 5 24151
= 24152 8
+ 142 25
= 24154 23739
spec 17174 5 17175
spec 24155 275 24156
refl 24150
law 24158
subst 24153 24149 24084 24157 24159
spec 12082 11491 17182
subst 24148 24150 24085 24160 24161
+ 275 13
+ 127 24163
+ 412 11556
+ 142 24165
= 24166 143
= 24165 1
+ 1 808
+ 5 11722
= 24170 8
refl 24169
law 24172
subst 24171 808 11491 23924 24173
spec 11108 5 24114
subst 24168 24169 24144 24174 24175
refl 24164
law 24177
subst 24167 24163 24144 24176 24178
+ 12043 1
+ 142 2736
= 24180 24181
spec 5161 275 5162
spec 24182 13 24183
subst 24143 24164 24145 24179 24184
subst 24143 24145 24085 24162 24185
+ 12033 8
+ 12043 18
= 24188 24180
refl 24187
law 24190
subst 24189 8 13 4306 24191
+ 1 18
= 24080 24193
refl 24077
law 24195
subst 24194 24065 12033 24105 24196
subst 24083 24187 24141 24192 24197
subst 24083 24141 24085 24186 24198
subst 24083 24085 24086 24140 24199
subst 24082 128 17 23819 24200
subst 24081 808 142 23809 24201
mp 24078 24079 24202
intro 24203
mp 24076 2666 24204
intro 24205
gen 24206
mp 131 2666 24207
intro 24208
dne 24209
mp 24070 2666 24210
intro 24211
gen 24212
mp 146 2666 24213
intro 24214
dne 24215
intro 24216
intro 24217
gen 24218
gen 24219
gen 24220
gen 24221
mp 160 24064 24222
intro 24223
= 12080 17
spec 12715 8 2666
+ 275 18
= 24227 1
= 24227 13
= 1 11709
subst 24230 11698 127 2666 15181
refl 127
law 24232
subst 7606 127 11698 24231 24233
+ 1 11484
+ 11709 5
= 1 24236
= 24236 1
+ 11596 5
= 24239 1
+ 5 8018
spec 32 142 17039
+ 17 808
= 24243 25
spec 8143 1 8144
refl 12081
law 24246
subst 24244 143 8018 24245 24247
+ 17 2647
= 11597 24249
spec 3629 142 3630
spec 24250 1 24251
subst 24240 12081 24241 24248 24252
subst 24240 24241 24235 24242 24253
= 24236 13
spec 8143 5 8144
refl 12098
law 24257
subst 24255 11698 11484 24256 24258
subst 24238 23760 24235 24254 24259
subst 24237 12098 24235 24260 24258
+ 142 13
+ 275 11556
= 24263 1
+ 5 11709
= 24265 8
refl 24133
law 24267
subst 24266 11698 11484 24256 24268
spec 11109 1 11110
spec 17173 5 24270
subst 24264 24133 24235 24269 24271
= 24227 2647
refl 12080
law 24274
subst 24273 8 13 4306 24275
subst 24228 24262 24235 24272 24276
subst 24228 24235 12098 24261 24277
subst 24229 11698 127 24234 24278
subst 24228 128 17 23819 24279
mp 24225 24226 24280
intro 24281
mp 12717 2666 24282
intro 24283
gen 24284
mp 131 2666 24285
intro 24286
dne 24287
mp 11638 2666 24288
intro 24289
gen 24290
mp 131 2666 24291
intro 24292
dne 24293
intro 24294
intro 24295
gen 24296
gen 24297
gen 24298
mp 141 24224 24299
intro 24300
= 4452 1
spec 121 0 2666
= 3403 1
subst 24304 5 1 2666 4454
mp 24302 24303 24305
intro 24306
intro 24307
gen 24308
gen 24309
mp 126 24301 24310
intro 24311
= 4426 208
spec 115 51 2666
= 1 6
subst 24315 208 246 19235 23572
subst 19221 246 208 24316 4432
mp 24313 24314 24317
intro 24318
gen 24319
mp 118 24312 24320
intro 24321
spec 110 1 2666
mp 3 24323 12534
intro 24324
gen 24325
mp 113 24322 24326
intro 24327
= 2721 1
spec 105 0 2666
mp 24329 24330 19225
intro 24331
gen 24332
mp 108 24328 24333
intro 24334
= 4460 0
spec 100 0 2666
mul0 1
law 24338
mp 24336 24337 24339
intro 24340
gen 24341
mp 103 24335 24342
intro 24343
spec 95 1 2666
mp 56 24345 4308
intro 24346
gen 24347
mp 98 24344 24348
intro 24349
spec 90 51 2666
mp 53 24351 8771
intro 24352
gen 24353
mp 93 24350 24354
intro 24355
* 69 208
* 17 236
= 24357 24358
imp 84 24359
all 24360
* 59 0
* 5 4460
= 24362 24363
ind 84
* 69 0
= 24366 1
= 10331 70
= 1 10327
refl 4460
law 24370
subst 24369 4460 0 24339 24371
refl 10327
law 24373
subst 24368 0 4460 24372 24374
= 1 10331
subst 24376 10327 0 10339 24374
subst 2682 10327 24363 24375 24377
mul0 59
law 24379
subst 24367 0 24363 24378 24380
mp 24364 24365 24381
* 705 6
= 24383 1
+ 82 69
* 705 5
+ 24386 705
= 24387 1
+ 83 69
+ 19871 705
= 24390 1
+ 59 5
* 17 24392
+ 69 17
* 127 24394
= 24395 651
= 1 23162
mulS 5 1
law 24398
refl 236
law 24400
subst 24397 236 24392 24399 24401
refl 24393
law 24403
subst 24396 24392 236 24402 24404
= 1 24395
* 127 1064
+ 19871 651
= 24407 24408
spec 17580 59 17581
spec 24409 5 24410
subst 24406 24393 24389 24411 24404
subst 24391 24393 24358 24405 24412
= 24387 19008
refl 24385
law 24415
subst 24414 82 83 2666 24416
subst 24388 24389 24358 24413 24417
mulS 69 1
law 24419
subst 24384 24385 24358 24418 24420
intro 24421
gen 24422
mp 24361 24382 24423
gen 24424
gen 24425
mp 87 24356 24426
intro 24427
* 1352 5
= 24429 1
* 1 18
* 5 1352
= 24432 1
+ 3553 64
+ 6683 6914
= 24435 1
+ 70 64
+ 163 6914
= 24438 12249
spec 66 1 2666
spec 65 5 24440
refl 24437
law 24442
subst 24439 64 59 24441 24443
= 24435 23234
spec 65 17 24440
refl 24434
law 24447
subst 24445 3553 70 24446 24448
subst 24436 24437 77 24444 24449
* 5 128
+ 6683 59
= 24451 24452
spec 73 17 8784
spec 24453 5 24454
subst 24433 24434 77 24450 24455
* 1352 1
* 1 1352
= 24457 24458
spec 66 18 2666
spec 24459 1 24460
subst 24430 24431 77 24456 24461
gen 24462
gen 24463
gen 24464
mp 81 24428 24465
intro 24466
* 17 23359
+ 69 235
= 24468 24469
imp 72 24470
all 24471
* 5 2721
+ 59 10327
= 24473 24474
ind 72
* 17 4452
= 24477 1
= 69 1
+ 59 0
+ 69 0
= 24481 1064
refl 24480
law 24483
subst 24482 0 10327 24377 24484
= 1 24481
add0 59
law 24487
subst 24486 24480 59 24488 24484
subst 24479 24480 24474 24485 24489
= 24477 70
refl 24473
law 24492
subst 24491 2721 1 19225 24493
subst 24478 59 24474 24490 24494
mp 24475 24476 24495
* 127 23374
= 24497 1
* 17 9
* 127 23372
= 24500 1
+ 68 17
* 127 18
+ 24503 127
= 24504 1
+ 71 17
+ 705 163
+ 24507 127
= 24508 1
+ 70 17
+ 69 24510
+ 163 127
+ 705 24512
= 24513 1085
mulS 17 1
law 24515
subst 23083 235 24510 24516 23085
refl 24511
law 24518
subst 24514 24510 235 24517 24519
+ 24507 1
+ 705 12249
= 24521 24522
+ 8839 1
+ 1260 8
= 24524 24525
all 24526
spec 23 69 2666
spec 24527 70 24528
spec 24523 17 24529
subst 24509 24511 24469 24520 24530
= 24504 3353
refl 24502
law 24533
subst 24532 68 71 2666 24534
subst 24505 24506 24469 24531 24535
mulS 17 8
law 24537
subst 24501 24502 24469 24536 24538
= 24497 651
refl 24468
law 24541
subst 24540 23359 9 23377 24542
subst 24498 24499 24469 24539 24543
intro 24544
gen 24545
mp 24472 24496 24546
gen 24547
gen 24548
mp 75 24467 24549
intro 24550
= 236 21942
imp 65 24552
all 24553
= 4460 48
ind 65
= 10327 1
subst 8935 48 0 8934 8937
subst 24557 0 48 24558 24339
mp 24555 24556 24559
= 23162 1
= 24394 1
+ 64 5
* 6 17
= 1 24564
spec 62 1 2666
spec 61 5 24566
refl 21942
law 24568
subst 24565 21942 24563 24567 24569
= 24394 42
refl 24392
law 24572
subst 24571 59 64 2666 24573
subst 24562 24563 21942 24570 24574
subst 24561 24392 21942 24575 24399
intro 24576
gen 24577
mp 24554 24560 24578
gen 24579
mp 67 24551 24580
intro 24581
* 6 208
+ 236 208
= 24583 24584
imp 61 24585
all 24586
+ 4460 0
= 22077 24588
ind 61
= 22081 1
= 1 10328
add0 4460
law 24593
refl 24588
law 24595
subst 24592 24588 4460 24594 24596
subst 2682 4460 24588 24597 24372
subst 24591 0 24588 24598 22085
mp 24589 24590 24599
* 183 6
= 24601 1
+ 12735 183
= 24603 1
+ 60 6
+ 69 5
+ 24606 183
= 24607 1
+ 60 5
s 24609
+ 24606 17
s 24611
= 24612 1
+ 24392 1
s 24614
+ 24394 5
s 24616
= 24617 1
+ 24392 208
+ 24394 6
= 24620 23596
refl 24619
law 24622
subst 24621 24392 236 24402 24623
= 1 24620
addS 24392 1
law 24626
subst 24625 24619 24615 24627 24623
subst 24618 24619 24584 24624 24628
= 24612 208
+ 24606 1
+ 1064 5
= 24631 24632
+ 791 1
+ 1085 5
= 24634 24635
all 24636
spec 29 59 2666
spec 24637 1 24638
spec 24633 5 24639
refl 24610
law 24641
subst 24630 24609 24614 24640 24642
subst 24613 24615 24584 24629 24643
addS 60 5
law 24645
subst 24608 24610 24584 24644 24646
= 24603 23600
subst 24648 58 60 2666 22205
subst 24604 24605 24584 24647 24649
mulS 6 1
law 24651
subst 24602 22203 24584 24650 24652
intro 24653
gen 24654
mp 24587 24600 24655
gen 24656
mp 63 24582 24657
intro 24658
* 51 208
= 24660 208
imp 56 24661
all 24662
* 51 0
= 24664 0
ind 56
mul0 51
law 24667
mp 24665 24666 24668
* 51 6
= 24670 1
+ 55 51
+ 393 51
= 24673 1
+ 55 0
s 24675
+ 393 0
s 24677
= 24678 1
s 55
= 394 208
refl 24680
law 24682
subst 24681 55 1 2666 24683
= 24678 208
add0 55
law 24686
refl 24676
law 24688
subst 24685 24675 55 24687 24689
subst 24679 24680 208 24684 24690
addS 55 0
law 24692
subst 24674 24676 208 24691 24693
mulS 51 1
law 24695
subst 24671 24672 208 24694 24696
intro 24697
gen 24698
mp 24663 24669 24699
mp 57 24659 24700
intro 24701
= 3642 1
+ 4460 1
+ 10327 5
= 24705 1
= 24705 13
refl 24704
law 24708
subst 24707 4460 0 24339 24709
subst 24706 2 1 12534 24710
mulS 1 0
law 24712
subst 24703 24704 1 24711 24713
gen 24714
mp 54 24702 24715
intro 24716
* 0 208
= 24718 0
imp 49 24719
all 24720
* 0 0
= 24722 0
ind 49
mul0 0
law 24725
mp 24723 24724 24726
* 0 6
= 24728 1
+ 48 0
+ 1427 0
= 24731 1
add0 48
law 24733
subst 24732 48 0 2666 24734
mulS 0 1
law 24736
subst 24729 24730 0 24735 24737
intro 24738
gen 24739
mp 24721 24727 24740
mp 50 24717 24741
intro 24742
= 128 25
imp 24744 10366
= 143 8
imp 24746 10439
all 24747
spec 40 17 2666
spec 24748 5 24749
spec 24745 1 24750
= 1379 1
spec 14 5 4431
subst 24752 13 8 24753 2666
subst 11804 42 8 24754 11151
mp 36 24751 24755
intro 24756
gen 24757
gen 24758
gen 24759
mp 47 24743 24760
intro 24761
+ 17 208
= 24763 23359
imp 24764 37
imp 38 24765
all 24766
= 4452 2721
imp 24768 119
ind 38
subst 24304 2721 1 19225 2666
subst 1276 4452 1 24771 11916
intro 24772
mp 24769 24770 24773
= 23637 9
inj 25 8
law 24776
+ 127 6
= 24778 1
subst 24779 23359 9 23377 2666
= 1 24778
addS 17 1
law 24782
refl 24763
law 24784
subst 24781 24763 23637 24783 24785
subst 23640 24763 9 24780 24786
mp 24775 24777 24787
mp 36 2666 24788
intro 24789
intro 24790
gen 24791
mp 24767 24774 24792
gen 24793
gen 24794
mp 41 24762 24795
intro 24796
+ 127 18
= 24798 1
+ 1352 5
= 24800 1
+ 11556 1
= 1369 17433
spec 3629 17 3630
spec 24803 1 24804
= 24800 13
refl 19
law 24807
subst 24806 18 11556 11561 24808
subst 24801 24802 31 24805 24809
= 1 24800
+ 1352 1
= 24812 17432
spec 12100 5 12101
spec 24813 1 24814
subst 24811 19 20 24815 24808
subst 24799 19 31 24810 24816
gen 24817
gen 24818
gen 24819
mp 35 24797 24820
intro 24821
+ 17 13
+ 150 17
= 1 24824
spec 12100 1 12101
spec 3628 5 24826
refl 26
law 24828
subst 24825 26 24823 24827 24829
= 24798 128
refl 20
law 24832
subst 24831 8 13 4306 24833
subst 24799 24823 26 24830 24834
subst 24801 20 26 24835 24815
gen 24836
gen 24837
gen 24838
mp 30 24822 24839
intro 24840
+ 18 208
+ 17 23359
= 24842 24843
imp 21 24844
all 24845
+ 8 0
+ 5 2721
= 24847 24848
ind 21
+ 18 0
= 24851 1
= 18 25
= 1 4452
refl 2721
law 24855
subst 24854 2721 1 19225 24856
subst 24853 1 2721 24857 11918
add0 8
law 24859
subst 24852 8 24848 24858 24860
mp 24849 24850 24861
+ 1352 6
= 24863 1
s 19
s 24800
= 24866 1
s 20
s 24798
= 24869 1
+ 17 9
+ 127 23372
= 24872 128
refl 24871
law 24874
subst 24873 9 23359 23380 24875
= 1 24872
addS 17 8
law 24878
subst 24877 24871 24868 24879 24875
subst 24870 24871 24843 24876 24880
= 24866 208
refl 24865
law 24883
subst 24882 19 20 2666 24884
subst 24867 24868 24843 24881 24885
addS 18 1
law 24887
subst 24864 24865 24843 24886 24888
intro 24889
gen 24890
mp 24846 24862 24891
gen 24892
gen 24893
mp 24 24841 24894
intro 24895
= 23359 19191
imp 14 24897
all 24898
= 2721 2
ind 14
= 1 13085
refl 2
law 24903
subst 24902 2 1 12534 24904
subst 24302 1 2 24905 19225
mp 24900 24901 24906
s 13
= 1 19194
spec 11 1 2666
spec 10 5 24910
subst 24909 19191 24908 24911 19237
= 23372 208
refl 9
law 24914
subst 24913 8 13 2666 24915
subst 23373 24908 19191 24912 24916
subst 23608 9 19191 24917 23377
intro 24918
gen 24919
mp 24899 24907 24920
gen 24921
mp 16 24896 24922
intro 24923
+ 6 208
s 23359
= 24925 24926
imp 10 24927
all 24928
+ 208 0
= 24930 19222
ind 10
+ 6 0
= 24933 1
subst 23550 1 2721 24857 23572
add0 208
law 24936
subst 24934 208 19222 24935 24937
mp 24931 24932 24938
+ 183 6
= 24940 1
s 7
s 19197
= 24943 1
s 9
s 23372
= 24946 208
refl 24945
law 24948
subst 24947 9 23359 23380 24949
= 24943 208
refl 24942
law 24952
subst 24951 7 9 2666 24953
subst 24944 24945 24926 24950 24954
addS 6 1
law 24956
subst 24941 24942 24926 24955 24957
intro 24958
gen 24959
mp 24929 24939 24960
gen 24961
mp 12 24924 24962
intro 24963
+ 0 208
= 24965 208
imp 3 24966
all 24967
= 10334 0
ind 3
mp 24969 24970 10336
+ 0 6
= 24972 1
s 2
s 13085
= 24975 208
refl 24974
law 24977
subst 24976 2 1 2666 24978
addS 0 1
law 24980
subst 24973 24974 208 24979 24981
intro 24982
gen 24983
mp 24968 24971 24984
mp 4 24964 24985"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3) * n6))) → False)) → False) → False)) → False) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((n2 = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((n3 = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) * n4))) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((n2 = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) * (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))))) → False)) → False)))))) → False)) → False) → False)) → False) → False)) → False) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (n6 = (Nat.succ 0))))) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False))) → False)) → False) → ((∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (n5 = (Nat.succ 0))))) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))) → False)) → False) → False)) → False))))) → ((∀ n3 : Nat, (((n1 * n3) = n2) → False)) → False)))))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n0 = (Nat.succ (Nat.succ 0))) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n1) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (n7 = (Nat.succ 0))))) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n5)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n6 + (n1 * n7)) = ((Nat.succ 0) + (n1 * n8))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n5) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (((∀ n9 : Nat, (((n8 * n9) = n1) → False)) → False) → (((∀ n9 : Nat, (((n8 * n9) = n6) → False)) → False) → (n8 = (Nat.succ 0))))) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n5) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n6)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n6))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((n7 + (n1 * n8)) = ((Nat.succ 0) + (n1 * n9))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n6 : Nat, (((n2 + n6) = n5) → False)) → False))) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n4))))))))))) → ((((∀ n0 : Nat, ((((((Nat.succ 0) = 0) → (n0 = 0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ 0)) → False)) → False) → ((((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (Nat.succ 0)) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n2 + ((Nat.succ 0) * n3)) = ((Nat.succ 0) + ((Nat.succ 0) * n4))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = (Nat.succ 0)) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + ((Nat.succ 0) * n4)) = ((Nat.succ 0) + ((Nat.succ 0) * n5))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False))) → False)) → False)) → False)) → False) → (n0 = (Nat.succ 0)))) → ((∀ n0 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n0 = 0)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n2 + ((Nat.succ (Nat.succ 0)) * n3)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (n4 = (Nat.succ 0))))) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n3 + ((Nat.succ (Nat.succ 0)) * n4)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → False)) → False))))) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False))) → False)) → False)) → False)) → False) → (n0 = (Nat.succ 0)))) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = n0)) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n2))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3) * n6))))) → False)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n0))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n1)))))))) → ((∃ n4 : Nat, (n2 = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (n3 = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) * n4))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, (n2 = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) * (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) ∧ (∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6)))))))))) ∧ (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n3)) ∧ (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n0)) → ((∃ n7 : Nat, ((n6 * n7) = n4)) → (n6 = (Nat.succ 0))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n4)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n4))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((n5 + (n0 * n6)) = ((Nat.succ 0) + (n0 * n7)))))))))) → (∃ n4 : Nat, ((n1 + n4) = n3))))) → ((∀ n3 : Nat, (∀ n4 : Nat, ((∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n3)) → (n5 = (Nat.succ 0))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n3)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n3))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (n0 * n5)) = ((Nat.succ 0) + (n0 * n6))))))))) → (∃ n3 : Nat, ((n1 * n3) = n2))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n0 = (Nat.succ (Nat.succ 0))) → False) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n1) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n1)))))))) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → (((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) ∧ (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n1)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (n7 = (Nat.succ 0))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n5)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n5))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n6)))))))) → (∃ n7 : Nat, (∃ n8 : Nat, ((n6 + (n1 * n7)) = ((Nat.succ 0) + (n1 * n8)))))))))) ∧ (∀ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = n5)) ∧ (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, ((∃ n9 : Nat, ((n8 * n9) = n1)) → ((∃ n9 : Nat, ((n8 * n9) = n6)) → (n8 = (Nat.succ 0))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n5)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n6)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n6))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n5) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n5) * n9))) + n7)))))))) → (∃ n8 : Nat, (∃ n9 : Nat, ((n7 + (n1 * n8)) = ((Nat.succ 0) + (n1 * n9)))))))))) → (∃ n6 : Nat, ((n2 + n6) = n5))))))) → ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (Nat.succ (Nat.succ 0)))) → (n3 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) → (n2 = n4))))))))))) ∧ ((∀ n0 : Nat, (((((Nat.succ 0) = 0) → (n0 = 0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ 0))) → (((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) ∧ (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (Nat.succ 0))) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n2 + ((Nat.succ 0) * n3)) = ((Nat.succ 0) + ((Nat.succ 0) * n4)))))))))) ∧ (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = (Nat.succ 0))) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + ((Nat.succ 0) * n4)) = ((Nat.succ 0) + ((Nat.succ 0) * n5)))))))))) → (∃ n2 : Nat, ((n0 + n2) = n1))))))) → (n0 = (Nat.succ 0)))) ∧ (∀ n0 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n0 = 0)) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = (Nat.succ (Nat.succ 0)))) → (((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) ∧ (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * n1)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * n1))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)))))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n2 + ((Nat.succ (Nat.succ 0)) * n3)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ 0)) * n4)))))))))) ∧ (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) ∧ (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → (n4 = (Nat.succ 0))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (∃ n5 : Nat, ((n3 + ((Nat.succ (Nat.succ 0)) * n4)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ 0)) * n5)))))))))) → (∃ n2 : Nat, ((n0 + n2) = n1))))))) → (n0 = (Nat.succ 0)))))))) :=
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
