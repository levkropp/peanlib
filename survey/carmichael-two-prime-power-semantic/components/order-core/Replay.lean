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
imp 442 9"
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
= 7 17
imp 246 89
all 247
imp 248 89
imp 215 249
all 250
all 251
s 142
+ 253 1
v n5
s 255
= 254 256
imp 257 89
all 258
imp 259 89
* 253 5
+ 261 127
= 262 255
* 253 1
+ 264 17
= 265 255
imp 266 219
imp 263 267
imp 260 268
all 269
all 270
all 271
all 272
all 273
all 274
s 127
= 184 276
imp 277 89
all 278
imp 279 89
* 276 1
+ 281 17
= 282 142
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
= 7 276
imp 290 89
all 291
imp 292 89
+ 281 5
= 294 142
imp 295 89
all 296
imp 297 89
imp 298 89
imp 293 299
imp 300 89
imp 301 119
imp 289 302
all 303
all 304
all 305
all 306
* 183 127
s 308
= 7 309
imp 310 89
all 311
imp 312 89
* 1 309
+ 314 5
= 142 315
imp 316 89
all 317
imp 318 89
imp 319 89
imp 313 320
imp 321 89
* 309 1
+ 323 5
= 324 142
imp 325 89
all 326
imp 327 89
imp 328 89
imp 313 329
imp 330 89
imp 322 331
all 332
all 333
all 334
all 335
* 276 142
s 337
= 184 338
imp 339 89
all 340
imp 341 89
* 1 338
+ 343 17
= 255 344
imp 345 89
all 346
imp 347 89
imp 348 89
imp 342 349
imp 350 89
= 7 338
imp 352 89
all 353
imp 354 89
+ 343 5
= 255 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 355 361
imp 362 89
imp 363 119
imp 351 364
all 365
all 366
all 367
all 368
all 369
s 51
+ 371 1
* 51 5
s 373
= 372 374
imp 375 89
all 376
imp 377 89
* 1 374
+ 379 51
= 17 380
imp 381 89
all 382
imp 383 89
imp 384 89
imp 378 385
imp 386 89
= 184 0
imp 388 89
all 389
imp 390 89
v n6
* 5 392
s 393
+ 394 1
s 183
* 396 127
s 397
= 395 398
imp 399 89
all 400
imp 401 89
* 1 398
+ 403 393
= 142 404
imp 405 89
all 406
imp 407 89
imp 408 89
imp 402 409
imp 410 89
imp 322 411
imp 391 412
all 413
all 414
+ 276 1
= 416 374
imp 417 89
all 418
imp 419 89
+ 379 127
= 17 421
imp 422 89
all 423
imp 424 89
imp 425 89
imp 420 426
imp 427 89
imp 428 89
imp 415 429
imp 430 89
imp 431 89
imp 387 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
= 1 51
imp 440 441
all 442
all 443
+ 51 1
= 445 5
imp 446 89
all 447
imp 448 89
= 25 69
imp 450 89
all 451
imp 452 89
imp 449 453
all 454
all 455
= 70 5
imp 457 89
all 458
imp 459 89
imp 207 123
imp 460 461
all 462
all 463
= 48 5
imp 465 89
all 466
imp 467 89
imp 468 206
all 469
= 59 17
imp 471 89
all 472
imp 473 89
imp 474 119
imp 460 475
all 476
all 477
= 59 51
imp 479 89
all 480
imp 481 89
imp 482 441
all 483
* 5 255
s 485
+ 486 1
= 487 398
imp 488 89
all 489
imp 490 89
+ 403 485
= 142 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 491 497
imp 498 89
imp 322 499
imp 391 500
all 501
all 502
imp 387 89
imp 503 504
imp 505 89
imp 506 89
imp 387 507
imp 508 89
imp 509 89
all 510
imp 511 89
imp 512 89
all 513
imp 514 89
all 515
= 445 6
imp 517 89
all 518
imp 519 89
all 520
= 294 17
imp 522 89
all 523
imp 524 89
imp 525 89
imp 293 526
imp 527 89
imp 528 89
all 529
imp 530 89
all 531
all 532
imp 331 322
all 534
all 535
all 536
all 537
imp 322 89
all 539
imp 540 89
all 541
all 542
all 543
s 392
= 184 545
imp 546 89
all 547
imp 548 89
v n7
* 5 550
s 551
+ 552 1
= 553 398
imp 554 89
all 555
imp 556 89
+ 403 551
= 142 558
imp 559 89
all 560
imp 561 89
imp 562 89
imp 557 563
imp 564 89
imp 322 565
imp 549 566
all 567
all 568
s 253
* 570 5
s 571
= 416 572
imp 573 89
all 574
imp 575 89
* 1 572
+ 577 127
= 17 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 576 583
imp 584 89
imp 585 89
imp 569 586
imp 587 89
imp 588 89
imp 387 589
imp 590 89
imp 591 89
all 592
imp 593 89
imp 594 89
all 595
imp 596 89
= 184 550
imp 598 89
all 599
imp 600 89
v n8
* 5 602
s 603
+ 604 1
= 605 398
imp 606 89
all 607
imp 608 89
+ 403 603
= 142 610
imp 611 89
all 612
imp 613 89
imp 614 89
imp 609 615
imp 616 89
imp 322 617
imp 601 618
all 619
all 620
* 256 5
s 622
= 416 623
imp 624 89
all 625
imp 626 89
* 1 623
+ 628 127
= 17 629
imp 630 89
all 631
imp 632 89
imp 633 89
imp 627 634
imp 635 89
imp 636 89
imp 621 637
imp 638 89
imp 639 89
imp 387 640
imp 641 89
imp 642 89
all 643
imp 644 89
imp 645 89
all 646
imp 647 89
* 1 127
= 5 649
imp 650 89
imp 648 651
imp 652 89
imp 653 89
all 654
imp 655 89
imp 597 656
all 657
all 658
all 659
imp 231 89
all 661
imp 662 89
imp 663 206
all 664
imp 474 474
imp 102 666
all 667
imp 668 89
imp 92 669
imp 670 89
imp 671 89
imp 102 672
imp 673 89
all 674
imp 449 212
all 676
= 7 127
imp 678 89
all 679
imp 680 89
+ 69 1
= 682 127
imp 683 89
imp 681 684
imp 685 89
imp 686 89
all 687
imp 688 89
imp 689 89
all 690
imp 691 89
imp 449 692
all 693
all 694
= 17 0
= 1 127
imp 696 697
= 445 127
imp 699 89
all 700
imp 701 89
* 127 1
+ 703 5
= 704 142
imp 705 89
all 706
imp 707 89
imp 708 89
imp 681 709
imp 710 89
imp 702 711
imp 712 89
imp 698 713
imp 714 89
imp 686 715
all 716
all 717
all 718
all 719
= 5 0
= 1 17
imp 721 722
= 445 17
imp 724 89
all 725
imp 726 89
+ 70 5
= 728 127
imp 729 89
all 730
imp 731 89
imp 732 89
imp 249 733
imp 734 89
imp 727 735
imp 736 89
imp 723 737
imp 738 89
imp 739 89
all 740
imp 741 89
all 742
all 743
imp 188 123
all 745
all 746
= 59 127
imp 748 89
all 749
imp 750 89
= 59 142
imp 752 89
all 753
imp 754 89
imp 751 474
imp 755 756
all 757
imp 758 89
imp 474 759
imp 760 89
imp 761 89
imp 751 762
imp 763 89
imp 755 474
imp 751 765
all 766
imp 767 89
imp 751 768
imp 769 89
imp 770 89
imp 474 771
imp 772 89
imp 764 773
all 774
all 775
all 776
= 703 17
imp 778 89
all 779
imp 780 89
= 703 18
imp 782 89
all 783
imp 784 89
= 703 5
imp 786 89
all 787
imp 788 89
imp 785 789
imp 781 790
all 791
all 792
all 793
imp 785 781
imp 789 795
all 796
all 797
all 798
+ 17 163
+ 0 703
= 800 801
imp 802 89
all 803
imp 804 89
imp 805 89
all 806
imp 807 89
imp 808 460
all 809
all 810
* 255 5
+ 142 812
* 255 1
+ 127 814
= 813 815
imp 816 89
all 817
imp 818 89
imp 819 89
all 820
imp 821 89
+ 127 812
+ 17 814
= 823 824
imp 825 89
all 826
imp 827 89
imp 828 89
all 829
imp 830 89
= 813 824
imp 832 89
all 833
imp 834 89
imp 835 89
all 836
imp 837 89
imp 831 838
imp 822 839
all 840
all 841
all 842
all 843
* 142 5
+ 127 845
* 142 1
+ 17 847
= 846 848
imp 849 89
all 850
imp 851 89
imp 852 89
all 853
imp 854 89
+ 17 845
+ 127 847
= 856 857
imp 858 89
all 859
imp 860 89
imp 861 89
all 862
imp 863 89
imp 855 864
all 865
all 866
all 867
= 847 127
imp 869 89
all 870
imp 871 89
imp 855 831
imp 872 873
all 874
all 875
all 876
all 877
imp 460 808
all 879
all 880
= 59 255
imp 882 89
all 883
imp 884 89
imp 885 474
imp 755 886
all 887
imp 888 89
imp 755 889
imp 890 89
imp 891 89
imp 751 892
imp 893 89
imp 751 886
all 895
imp 896 89
imp 755 897
imp 898 89
imp 899 89
imp 474 900
imp 901 89
imp 894 902
imp 822 903
all 904
all 905
all 906
all 907
imp 696 721
= 7 142
imp 910 89
all 911
imp 912 89
* 127 17
+ 914 1
= 915 142
imp 916 89
imp 913 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 702 922
imp 923 89
imp 909 924
imp 925 89
imp 686 926
all 927
all 928
all 929
all 930
imp 721 206
imp 727 689
imp 933 89
imp 932 934
imp 935 89
imp 936 89
all 937
imp 938 89
all 939
all 940
= 416 255
imp 942 89
all 943
imp 944 89
* 142 127
+ 946 17
= 947 255
imp 948 89
imp 945 949
imp 950 89
= 7 255
imp 952 89
all 953
imp 954 89
+ 845 1
= 956 255
imp 957 89
imp 955 958
imp 959 89
= 127 5
= 17 1
imp 962 89
imp 961 963
imp 964 89
imp 960 965
imp 951 966
all 967
all 968
all 969
all 970
all 971
all 972
imp 715 686
imp 926 974
imp 702 975
all 976
all 977
all 978
all 979
imp 715 683
imp 926 981
all 982
all 983
all 984
all 985
+ 142 703
= 800 987
imp 988 89
all 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 739 994
all 995
all 996
all 997
= 127 0
= 5 17
imp 999 1000
= 445 142
imp 1002 89
all 1003
imp 1004 89
= 184 142
imp 1006 89
all 1007
imp 1008 89
+ 847 17
= 1010 127
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
imp 1009 1015
imp 1016 89
imp 1005 1017
imp 1018 89
imp 1001 1019
imp 1020 89
imp 885 765
all 1022
imp 1023 89
imp 751 1024
imp 1025 89
imp 1026 89
imp 755 1027
imp 1028 89
imp 902 1029
imp 1021 1030
all 1031
all 1032
all 1033
all 1034
= 25 127
imp 1036 89
all 1037
imp 1038 89
imp 764 89
all 1040
imp 1041 89
imp 1039 1042
all 1043
all 1044
all 1045
all 1042
all 1047
imp 460 789
imp 781 1049
all 1050
all 1051
all 1052
* 914 1
= 1054 163
imp 1055 89
all 1056
imp 1057 89
imp 460 1058
all 1059
all 1060
all 1061
imp 696 89
imp 1058 460
imp 1063 1064
all 1065
all 1066
all 1067
= 703 255
imp 1069 89
all 1070
imp 1071 89
= 703 142
imp 1073 89
all 1074
imp 1075 89
= 59 392
imp 1077 89
all 1078
imp 1079 89
imp 885 755
imp 1080 1081
all 1082
imp 1083 89
imp 1076 1084
imp 1085 89
imp 1086 89
imp 1072 1087
imp 1088 89
* 17 255
= 59 1090
imp 1091 89
all 1092
imp 1093 89
* 17 142
= 59 1095
imp 1096 89
all 1097
imp 1098 89
* 17 127
= 59 1100
imp 1101 89
all 1102
imp 1103 89
imp 1099 1104
imp 1094 1105
imp 1089 1106
all 1107
all 1108
all 1109
all 1110
all 1111
imp 119 460
all 1113
all 1114
imp 474 441
imp 751 1116
all 1117
= 55 17
imp 1119 89
all 1120
imp 1121 89
imp 474 482
imp 751 1123
all 1124
imp 1125 89
imp 97 1126
imp 1127 89
imp 1128 89
imp 1122 1129
imp 1130 89
imp 1118 1131
all 1132
all 1133
= 703 69
imp 1135 89
all 1136
imp 1137 89
imp 781 1138
all 1139
all 1140
all 1141
imp 751 441
imp 474 1143
all 1144
= 59 914
imp 1146 89
all 1147
imp 1148 89
imp 1149 751
imp 751 1149
imp 1151 89
imp 1150 1152
imp 1153 89
imp 1145 1154
all 1155
all 1156
all 1157
= 371 0
= 1 5
imp 1159 1160
= 445 371
imp 1162 89
all 1163
imp 1164 89
= 7 371
imp 1166 89
all 1167
imp 1168 89
* 371 1
+ 1170 5
= 1171 17
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1169 1176
imp 1177 89
imp 1165 1178
imp 1179 89
imp 1161 1180
imp 1181 89
imp 207 441
imp 1182 1183
all 1184
all 1185
+ 1 1
= 5 1187
imp 1188 89
all 1189
imp 1190 89
= 1170 5
imp 1192 89
all 1193
imp 1194 89
imp 1191 1195
imp 1195 1191
imp 1197 89
imp 1196 1198
imp 1199 89
all 1200
+ 17 142
+ 1202 812
+ 17 127
+ 1204 814
= 1203 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1212 822
all 1213
all 1214
all 1215
all 1216
imp 822 1212
all 1218
all 1219
all 1220
all 1221
+ 127 17
+ 1223 847
= 846 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1231 789
imp 789 1231
imp 1233 89
imp 1232 1234
imp 1235 89
all 1236
all 1237
all 1238
+ 1204 1
= 1240 5
imp 1241 89
all 1242
imp 1243 89
imp 201 1244
imp 855 1245
all 1246
all 1247
all 1248
+ 5 127
= 184 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 123
imp 855 1255
all 1256
all 1257
all 1258
= 184 127
imp 1260 89
all 1261
imp 1262 89
imp 681 119
imp 1263 1264
imp 855 1265
all 1266
all 1267
all 1268
+ 17 703
= 800 1270
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
all 1277
all 1278
* 0 5
+ 127 1280
+ 17 48
= 1281 1282
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 119
imp 119 1289
imp 1291 89
imp 1290 1292
imp 1293 89
all 1294
all 1295
= 142 0
= 5 127
imp 1297 1298
= 445 255
imp 1300 89
all 1301
imp 1302 89
= 184 255
imp 1304 89
all 1305
imp 1306 89
+ 814 17
= 1308 142
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1307 1313
imp 1314 89
imp 1303 1315
imp 1316 89
imp 1299 1317
imp 1318 89
imp 1297 722
+ 814 5
= 1321 127
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 955 1326
imp 1327 89
imp 1303 1328
imp 1329 89
imp 1320 1330
imp 1331 89
* 392 5
+ 255 1333
* 392 1
+ 142 1335
= 1334 1336
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 1343 119
imp 119 1343
imp 1345 89
imp 1344 1346
imp 1347 89
imp 1332 1348
imp 1319 1349
all 1350
all 1351
all 1352
all 1353
all 1354
imp 696 1298
+ 703 17
= 1357 142
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
imp 1263 1362
imp 1363 89
imp 702 1364
imp 1365 89
imp 1356 1366
imp 1367 89
imp 715 119
imp 1368 1369
all 1370
all 1371
all 1372
all 1373
= 728 0
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
imp 249 1379
imp 1380 89
imp 727 1381
imp 1382 89
imp 932 1383
imp 1384 89
imp 1385 206
all 1386
all 1387
= 70 127
imp 1389 89
all 1390
imp 1391 89
imp 206 1392
imp 1392 206
imp 1394 89
imp 1393 1395
imp 1396 89
imp 739 1397
all 1398
all 1399
all 1400
+ 142 69
+ 127 70
= 1402 1403
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 721 697
= 728 142
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
imp 249 1416
imp 1417 89
imp 727 1418
imp 1419 89
imp 1411 1420
imp 1421 89
imp 1422 722
all 1423
imp 201 1424
imp 1410 1425
all 1426
all 1427
all 1428
imp 1182 206
all 1430
imp 1191 1431
imp 1431 1191
imp 1433 89
imp 1432 1434
imp 1435 89
all 1436
imp 1191 89
imp 1182 441
all 1439
imp 1438 1440
imp 1440 1438
imp 1442 89
imp 1441 1443
imp 1444 89
all 1445
* 371 5
+ 1447 51
= 1170 1448
imp 1449 89
all 1450
all 1451
imp 1451 89
imp 1453 89
all 1454
= 1448 1187
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
+ 1170 51
= 5 1462
imp 1463 89
all 1464
imp 1465 89
imp 1438 1466
imp 1466 1438
imp 1468 89
imp 1467 1469
imp 1470 89
all 1471
imp 1118 1145
all 1473
all 1474
+ 914 51
= 59 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 1116
all 1481
all 1482
all 1483
= 59 371
imp 1485 89
all 1486
imp 1487 89
imp 1488 1116
all 1489
imp 1490 1466
imp 1466 1490
imp 1492 89
imp 1491 1493
imp 1494 89
all 1495
imp 1488 441
imp 474 1497
all 1498
imp 1499 1466
imp 1466 1499
imp 1501 89
imp 1500 1502
imp 1503 89
all 1504
= 445 69
imp 1506 89
all 1507
imp 1508 89
imp 449 1509
imp 727 1510
all 1511
all 1512
= 8 127
imp 1514 89
all 1515
imp 1516 89
imp 1517 474
imp 449 1518
all 1519
imp 136 89
imp 1520 1521
imp 1522 89
imp 1523 89
imp 449 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
all 1529
all 1530
* 5 5
* 5 1532
s 1533
= 58 1534
imp 1535 89
all 1536
imp 1537 89
imp 449 1538
all 1539
* 914 59
* 163 70
= 1541 1542
all 1543
all 1544
all 1545
all 1546
= 8 142
imp 1548 89
all 1549
imp 1550 89
imp 1551 885
imp 449 1552
all 1553
* 183 255
s 1555
* 1556 5
* 276 255
s 1558
* 1559 1
s 1560
= 1557 1561
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 249 1568
imp 1039 1569
imp 1554 1570
imp 1005 1571
all 1572
all 1573
all 1574
all 1575
s 70
* 5 1577
+ 1578 1
* 17 1579
s 1580
s 69
* 1582 1577
= 1581 1583
all 1584
all 1585
all 1586
imp 219 751
imp 449 1588
all 1589
* 6 142
s 1591
* 1592 1
* 338 17
s 1594
= 1593 1595
imp 1596 89
all 1597
imp 1598 89
imp 681 1599
all 1600
imp 1601 89
all 1602
imp 1603 89
imp 1590 1604
imp 727 1605
all 1606
all 1607
s 281
+ 914 5
* 1609 1610
+ 17 1611
* 1 1610
+ 1613 17
* 1614 276
+ 1615 5
= 1612 1616
all 1617
all 1618
all 1619
all 1620
* 338 1
= 1622 5
imp 1623 89
all 1624
imp 1625 89
+ 255 5
= 1627 344
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
imp 342 1632
imp 1633 89
imp 1626 1634
imp 351 1635
all 1636
all 1637
all 1638
all 1639
all 1640
imp 1517 755
imp 449 1642
all 1643
= 5 344
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
imp 342 1649
imp 1650 89
* 183 392
s 1652
= 7 1653
imp 1654 89
all 1655
imp 1656 89
* 1 1653
+ 1658 5
= 550 1659
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
imp 1657 1664
imp 1665 89
= 127 1659
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1657 1671
imp 1672 89
imp 1666 1673
imp 1307 1674
all 1675
all 1676
imp 1677 89
imp 1651 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1517 1683
imp 1644 1684
imp 702 1685
all 1686
all 1687
all 1688
all 1689
imp 322 1551
all 1691
all 1692
all 1693
all 1694
= 143 5
imp 1696 89
all 1697
imp 1698 89
* 183 142
s 1700
= 7 1701
imp 1702 89
all 1703
imp 1704 89
* 1 1701
+ 1706 5
= 127 1707
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 1705 1712
imp 1713 89
imp 1666 1714
imp 1307 1715
all 1716
all 1717
imp 1718 89
all 1719
imp 1720 89
imp 1699 1721
imp 1520 1722
imp 449 1723
all 1724
all 1725
all 1726
all 1727
s 261
= 416 1729
imp 1730 89
all 1731
imp 1732 89
* 1 1729
+ 1734 127
= 17 1735
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 1733 1740
imp 1741 89
= 184 392
imp 1743 89
all 1744
imp 1745 89
* 183 550
s 1747
= 7 1748
imp 1749 89
all 1750
imp 1751 89
* 1 1748
+ 1753 5
= 602 1754
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 1752 1759
imp 1760 89
imp 1761 322
imp 1746 1762
all 1763
all 1764
imp 1765 89
imp 1742 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
all 1774
all 1775
all 1776
all 1777
* 183 602
s 1779
= 7 1780
imp 1781 89
all 1782
imp 1783 89
v n9
* 1 1780
+ 1786 5
= 1785 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1784 1792
imp 1793 89
imp 1794 1666
imp 1307 1795
all 1796
all 1797
= 255 1707
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
imp 1705 1803
imp 1804 89
imp 1805 1666
imp 1263 1806
imp 1798 1807
all 1808
all 1809
all 1810
all 1811
all 1812
all 1813
all 1814
imp 1746 566
all 1816
all 1817
imp 1742 89
imp 1818 1819
imp 1820 89
imp 1821 89
imp 387 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
* 127 255
s 1831
+ 1832 1
= 1833 572
imp 1834 89
all 1835
imp 1836 89
+ 577 1831
= 17 1838
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 1837 1843
imp 1844 89
imp 1845 89
imp 569 1846
imp 1847 89
imp 1848 89
imp 387 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1830 1857
all 1858
all 1859
all 1860
* 5 371
s 1862
+ 1863 1
= 1864 398
imp 1865 89
all 1866
imp 1867 89
+ 403 1862
= 142 1869
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
imp 1868 1874
imp 1875 89
imp 322 1876
imp 601 1877
all 1878
all 1879
= 254 623
imp 1881 89
all 1882
imp 1883 89
+ 628 142
= 17 1885
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1884 1890
imp 1891 89
imp 1892 89
imp 1880 1893
imp 1894 89
imp 1895 89
imp 387 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1307 1877
all 1905
all 1906
* 276 5
s 1908
= 254 1909
imp 1910 89
all 1911
imp 1912 89
* 1 1909
+ 1914 142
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
imp 387 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
imp 1551 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 474 1940
imp 1904 1941
all 1942
all 1943
all 1944
imp 621 1893
imp 1946 89
imp 1947 89
imp 387 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 648 119
imp 1956 1957
all 1958
all 1959
all 1960
all 1961
= 184 51
imp 1963 89
all 1964
imp 1965 89
imp 1966 500
all 1967
all 1968
s 1447
= 416 1970
imp 1971 89
all 1972
imp 1973 89
* 1 1970
+ 1975 127
= 17 1976
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
imp 1974 1981
imp 1982 89
imp 1983 89
imp 1969 1984
imp 1985 89
imp 1986 89
imp 387 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
all 1995
imp 1830 89
all 1997
imp 1998 89
all 1999
all 2000
* 5 1785
s 2002
+ 2003 1
= 2004 398
imp 2005 89
all 2006
imp 2007 89
+ 403 2002
= 142 2009
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
imp 2008 2014
imp 2015 89
imp 322 2016
imp 1746 2017
all 2018
all 2019
imp 2020 1819
imp 2021 89
imp 2022 89
imp 387 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
+ 602 392
= 184 2032
imp 2033 89
all 2034
imp 2035 89
imp 2036 2017
all 2037
all 2038
* 255 127
s 2040
+ 2041 1
+ 392 142
s 2043
* 2044 5
s 2045
= 2042 2046
imp 2047 89
all 2048
imp 2049 89
* 1 2046
+ 2051 2040
= 17 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
imp 2050 2057
imp 2058 89
imp 2059 89
imp 2039 2060
imp 2061 89
imp 2062 89
imp 387 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2031 2071
all 2072
all 2073
imp 1830 2074
all 2075
all 2076
all 2077
s 371
s 2079
* 2080 5
* 2081 1
+ 51 2082
* 2083 2083
s 2080
s 2085
s 2086
s 2087
* 2088 5
* 1 1
* 1447 2090
+ 1 2091
* 2089 2092
+ 51 2093
= 2084 2094
all 2095
all 2096
= 1 1448
* 371 17
* 2099 2090
+ 1 2100
* 17 2090
+ 5 2102
* 371 2103
+ 2104 51
= 2101 2105
imp 2098 2106
all 2107
all 2108
all 2109
* 5 2085
s 2111
+ 2112 1
= 2113 398
imp 2114 89
all 2115
imp 2116 89
+ 403 2111
= 142 2118
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
imp 2117 2123
imp 2124 89
imp 322 2125
imp 1746 2126
all 2127
all 2128
imp 2129 1819
imp 2130 89
imp 2131 89
imp 387 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
* 2080 17
* 2141 1462
+ 51 2142
= 5 2143
imp 2144 89
all 2145
imp 2146 89
imp 2140 2147
imp 1904 2148
all 2149
all 2150
all 2151
imp 1195 89
imp 1466 2153
all 2154
imp 1830 449
all 2156
all 2157
imp 449 2158
all 2159
= 184 602
imp 2161 89
all 2162
imp 2163 89
imp 2164 2017
all 2165
all 2166
* 545 5
s 2168
= 254 2169
imp 2170 89
all 2171
imp 2172 89
* 1 2169
+ 2174 142
= 17 2175
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 2173 2180
imp 2181 89
imp 2182 89
imp 2167 2183
imp 2184 89
imp 2185 89
imp 387 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 601 2017
all 2195
all 2196
imp 2197 637
imp 2198 89
imp 2199 89
imp 387 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2208 460
imp 2194 2209
imp 147 2210
all 2211
all 2212
all 2213
all 2214
all 2215
+ 256 1
= 2217 142
imp 2218 89
all 2219
imp 2220 89
= 184 1785
imp 2222 89
all 2223
imp 2224 89
imp 2225 1877
all 2226
all 2227
s 550
* 2229 5
s 2230
= 2217 2231
imp 2232 89
all 2233
imp 2234 89
* 1 2231
+ 2236 255
= 17 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2235 2242
imp 2243 89
imp 2244 89
imp 2228 2245
imp 2246 89
imp 2247 89
imp 387 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2164 1877
all 2257
all 2258
imp 2259 2183
imp 2260 89
imp 2261 89
imp 387 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 601 2126
all 2271
all 2272
imp 2273 637
imp 2274 89
imp 2275 89
imp 387 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
* 2080 127
* 2285 5
+ 17 2286
* 2285 1
+ 51 2288
= 2287 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 2284 2297
imp 2270 2298
imp 2256 2299
imp 2221 2300
all 2301
all 2302
all 2303
all 2304
all 2305
= 184 371
imp 2307 89
all 2308
imp 2309 89
imp 2310 500
all 2311
all 2312
* 127 127
s 2314
+ 2315 1
* 2079 5
s 2317
= 2316 2318
imp 2319 89
all 2320
imp 2321 89
* 1 2318
+ 2323 2314
= 17 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2322 2329
imp 2330 89
imp 2331 89
imp 2313 2332
imp 2333 89
imp 2334 89
imp 387 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
all 2343
s 602
= 184 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 1877
all 2350
all 2351
s 545
* 2353 5
s 2354
= 2217 2355
imp 2356 89
all 2357
imp 2358 89
* 1 2355
+ 2360 255
= 17 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 2359 2366
imp 2367 89
imp 2368 89
imp 2352 2369
imp 2370 89
imp 2371 89
imp 387 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
= 17 1462
imp 2381 89
all 2382
imp 2383 89
imp 601 412
all 2385
all 2386
imp 2387 637
imp 2388 89
imp 2389 89
imp 387 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
= 5 2289
imp 2399 89
all 2400
imp 2401 89
imp 2398 2402
imp 2384 2403
imp 2380 2404
all 2405
all 2406
all 2407
all 2408
imp 2152 89
imp 2409 2410
imp 2411 89
imp 2412 89
imp 2306 2413
imp 2414 89
hyp
mp 1945 2416 2416
mp 2306 2416 2416
mp 2409 2416 2416
mp 2152 2419 2416
intro 2420
mp 2412 2418 2421
intro 2422
mp 2415 2417 2423
intro 2424
intro 2425
s 2345
= 184 2427
imp 2428 89
all 2429
imp 2430 89
imp 2431 1877
all 2432
all 2433
s 2353
* 2435 5
s 2436
= 2217 2437
imp 2438 89
all 2439
imp 2440 89
* 1 2437
+ 2442 255
= 17 2443
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
imp 2441 2448
imp 2449 89
imp 2450 89
imp 2434 2451
imp 2452 89
imp 2453 89
imp 387 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2462 2404
all 2463
all 2464
all 2465
imp 2408 2466
all 2467
imp 1966 1877
all 2469
all 2470
= 2217 1970
imp 2472 89
all 2473
imp 2474 89
+ 1975 255
= 17 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 2475 2481
imp 2482 89
imp 2483 89
imp 2471 2484
imp 2485 89
imp 2486 89
imp 387 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 2404
all 2496
all 2497
all 2498
ind 2408
= 17 371
= 1 1532
* 2080 142
* 2503 1
+ 51 2504
= 17 2505
imp 2506 89
all 2507
imp 2508 89
spec 1471 1 2416
mp 1467 2416 2416
intro 2511
intro 2512
mp 1470 2510 2513
intro 2514
dne 2515
mp 1438 2516 2416
* 2080 255
* 2518 1
+ 51 2519
= 127 2520
imp 2521 89
all 2522
imp 2523 89
+ 1 51
* 1462 2525
* 2503 2526
+ 51 2527
= 17 2528
spec 2522 2526 2416
+ 5 51
* 1448 2531
* 2518 2532
+ 51 2533
= 1 2534
refl 17
law 2536
subst 697 17 2314 2416 2537
= 2090 2534
= 1 142
refl 127
law 2541
subst 2540 127 1448 2416 2542
* 1462 1462
= 2544 2534
refl 5
law 2546
subst 722 5 1462 2416 2547
* 371 1448
+ 2549 51
* 2550 2550
* 2080 1
* 2552 2532
+ 51 2553
= 2551 2554
= 1 255
refl 142
law 2557
subst 2556 142 371 2416 2558
= 2551 1
+ 2090 2090
+ 2090 2561
+ 2090 2562
+ 2090 2563
+ 2090 2564
+ 2090 2565
+ 2090 2566
+ 2090 2567
+ 2090 2568
+ 2090 2569
+ 2090 2570
+ 2090 2571
+ 2090 2572
+ 2090 2573
+ 2090 2574
+ 1 2575
+ 1 2576
+ 1 2577
+ 1 2578
+ 1 2579
+ 1 2580
+ 1 2581
+ 1 2582
+ 1 2583
+ 1 2584
+ 1 2585
+ 1 2586
+ 1 2587
+ 1 2588
+ 1 2589
+ 1 2590
+ 1 2591
+ 1 2592
+ 1 2593
+ 1 2594
+ 1 2595
+ 1 2596
+ 1 2597
+ 1 2598
+ 51 2599
+ 51 2600
+ 51 2601
+ 51 2602
+ 51 2603
+ 51 2604
+ 51 2605
+ 51 2606
+ 51 2607
* 2080 371
* 2609 2526
+ 51 2610
* 2609 2532
+ 51 2612
= 1 2613
= 2613 445
= 2612 1
+ 51 51
+ 51 2617
+ 51 2618
+ 51 2619
+ 51 2620
+ 51 2621
+ 51 2622
+ 1 2561
+ 1 2624
+ 1 2625
+ 51 2626
* 2623 2627
+ 1532 1532
+ 5 2629
+ 5 2630
+ 5 2631
+ 51 2632
* 2623 2633
= 2634 1
+ 1 2573
+ 1 2636
+ 1 2637
+ 1 2638
+ 1 2639
+ 1 2640
+ 1 2641
+ 1 2642
+ 1 2643
+ 1 2644
+ 1 2645
+ 1 2646
+ 1 2647
+ 1 2648
+ 1 2649
+ 1 2650
+ 1 2651
+ 1 2652
+ 1 2653
+ 1 2654
+ 1 2655
+ 51 2656
+ 51 2657
+ 51 2658
+ 51 2659
+ 51 2660
+ 51 2661
+ 51 2662
+ 2627 2663
+ 1532 2629
+ 1532 2665
+ 1532 2666
+ 1532 2667
+ 1532 2668
+ 1532 2669
+ 1532 2670
+ 1532 2671
+ 1532 2672
+ 1532 2673
+ 1532 2674
+ 1532 2675
+ 5 2676
+ 5 2677
+ 5 2678
+ 5 2679
+ 5 2680
+ 5 2681
+ 5 2682
+ 5 2683
+ 5 2684
+ 5 2685
+ 5 2686
+ 5 2687
+ 5 2688
+ 5 2689
+ 5 2690
+ 5 2691
+ 5 2692
+ 5 2693
+ 5 2694
+ 5 2695
+ 5 2696
+ 51 2697
+ 51 2698
+ 51 2699
+ 51 2700
+ 51 2701
+ 51 2702
+ 51 2703
+ 2633 2704
= 2705 1
+ 2626 2663
+ 51 2707
+ 2632 2704
+ 51 2709
= 2710 445
= 2709 1
+ 51 2598
+ 51 2713
+ 51 2714
+ 51 2715
+ 51 2716
+ 51 2717
+ 51 2718
+ 1 2719
+ 1532 2676
+ 1532 2721
+ 5 2722
+ 5 2723
+ 5 2724
+ 5 2725
+ 5 2726
+ 5 2727
+ 5 2728
+ 5 2729
+ 5 2730
+ 5 2731
+ 5 2732
+ 5 2733
+ 5 2734
+ 5 2735
+ 5 2736
+ 5 2737
+ 5 2738
+ 5 2739
+ 5 2740
+ 5 2741
+ 5 2742
+ 5 2743
+ 5 2744
+ 51 2745
+ 51 2746
+ 51 2747
+ 51 2748
+ 51 2749
+ 51 2750
+ 51 2751
+ 5 2752
= 2753 1
+ 1 2718
+ 51 2755
+ 5 2751
+ 51 2757
= 2758 445
= 2757 1
+ 1 2717
+ 51 2761
+ 5 2750
+ 51 2763
= 2764 445
= 2763 1
+ 1 2716
+ 51 2767
+ 5 2749
+ 51 2769
= 2770 445
= 2769 1
+ 1 2715
+ 51 2773
+ 5 2748
+ 51 2775
= 2776 445
= 2775 1
+ 1 2714
+ 51 2779
+ 5 2747
+ 51 2781
= 2782 445
= 2781 1
+ 1 2713
+ 51 2785
+ 5 2746
+ 51 2787
= 2788 445
+ 5 445
+ 51 8
= 2790 2791
spec 34 1 2416
spec 33 51 2793
spec 2792 2598 2794
refl 2786
law 2796
subst 2789 2785 2600 2795 2797
spec 2792 2713 2794
subst 2784 2786 2601 2798 2799
refl 2780
law 2801
subst 2783 2779 2601 2800 2802
spec 2792 2714 2794
subst 2778 2780 2602 2803 2804
refl 2774
law 2806
subst 2777 2773 2602 2805 2807
spec 2792 2715 2794
subst 2772 2774 2603 2808 2809
refl 2768
law 2811
subst 2771 2767 2603 2810 2812
spec 2792 2716 2794
subst 2766 2768 2604 2813 2814
refl 2762
law 2816
subst 2765 2761 2604 2815 2817
spec 2792 2717 2794
subst 2760 2762 2605 2818 2819
refl 2756
law 2821
subst 2759 2755 2605 2820 2822
spec 2792 2718 2794
subst 2754 2756 2606 2823 2824
+ 2625 2663
+ 1 2826
+ 2631 2704
+ 5 2828
= 2829 8
= 2828 1
+ 51 2597
+ 51 2832
+ 51 2833
+ 51 2834
+ 51 2835
+ 51 2836
+ 51 2837
+ 1 2838
+ 51 2744
+ 51 2840
+ 51 2841
+ 51 2842
+ 51 2843
+ 51 2844
+ 51 2845
+ 5 2846
= 2847 1
+ 1 2837
+ 51 2849
+ 5 2845
+ 51 2851
= 2852 445
= 2851 1
+ 1 2836
+ 51 2855
+ 5 2844
+ 51 2857
= 2858 445
= 2857 1
+ 1 2835
+ 51 2861
+ 5 2843
+ 51 2863
= 2864 445
= 2863 1
+ 1 2834
+ 51 2867
+ 5 2842
+ 51 2869
= 2870 445
= 2869 1
+ 1 2833
+ 51 2873
+ 5 2841
+ 51 2875
= 2876 445
= 2875 1
+ 1 2832
+ 51 2879
+ 5 2840
+ 51 2881
= 2882 445
spec 2792 2597 2794
refl 2880
law 2885
subst 2883 2879 2713 2884 2886
spec 2792 2832 2794
subst 2878 2880 2714 2887 2888
refl 2874
law 2890
subst 2877 2873 2714 2889 2891
spec 2792 2833 2794
subst 2872 2874 2715 2892 2893
refl 2868
law 2895
subst 2871 2867 2715 2894 2896
spec 2792 2834 2794
subst 2866 2868 2716 2897 2898
refl 2862
law 2900
subst 2865 2861 2716 2899 2901
spec 2792 2835 2794
subst 2860 2862 2717 2902 2903
refl 2856
law 2905
subst 2859 2855 2717 2904 2906
spec 2792 2836 2794
subst 2854 2856 2718 2907 2908
refl 2850
law 2910
subst 2853 2849 2718 2909 2911
spec 2792 2837 2794
subst 2848 2850 2719 2912 2913
+ 2624 2663
+ 1 2915
+ 2630 2704
+ 5 2917
= 2918 8
= 2917 1
+ 51 2596
+ 51 2921
+ 51 2922
+ 51 2923
+ 51 2924
+ 51 2925
+ 51 2926
+ 1 2927
+ 51 2743
+ 51 2929
+ 51 2930
+ 51 2931
+ 51 2932
+ 51 2933
+ 51 2934
+ 5 2935
= 2936 1
+ 1 2926
+ 51 2938
+ 5 2934
+ 51 2940
= 2941 445
= 2940 1
+ 1 2925
+ 51 2944
+ 5 2933
+ 51 2946
= 2947 445
= 2946 1
+ 1 2924
+ 51 2950
+ 5 2932
+ 51 2952
= 2953 445
= 2952 1
+ 1 2923
+ 51 2956
+ 5 2931
+ 51 2958
= 2959 445
= 2958 1
+ 1 2922
+ 51 2962
+ 5 2930
+ 51 2964
= 2965 445
= 2964 1
+ 1 2921
+ 51 2968
+ 5 2929
+ 51 2970
= 2971 445
spec 2792 2596 2794
refl 2969
law 2974
subst 2972 2968 2832 2973 2975
spec 2792 2921 2794
subst 2967 2969 2833 2976 2977
refl 2963
law 2979
subst 2966 2962 2833 2978 2980
spec 2792 2922 2794
subst 2961 2963 2834 2981 2982
refl 2957
law 2984
subst 2960 2956 2834 2983 2985
spec 2792 2923 2794
subst 2955 2957 2835 2986 2987
refl 2951
law 2989
subst 2954 2950 2835 2988 2990
spec 2792 2924 2794
subst 2949 2951 2836 2991 2992
refl 2945
law 2994
subst 2948 2944 2836 2993 2995
spec 2792 2925 2794
subst 2943 2945 2837 2996 2997
refl 2939
law 2999
subst 2942 2938 2837 2998 3000
spec 2792 2926 2794
subst 2937 2939 2838 3001 3002
+ 2561 2663
+ 1 3004
+ 2629 2704
+ 5 3006
= 3007 8
= 3006 1
+ 1 2574
+ 1 3010
+ 1 3011
+ 1 3012
+ 1 3013
+ 1 3014
+ 1 3015
+ 1 3016
+ 1 3017
+ 1 3018
+ 1 3019
+ 1 3020
+ 1 3021
+ 1 3022
+ 1 3023
+ 1 3024
+ 1 3025
+ 1 3026
+ 1 3027
+ 1 3028
+ 1 3029
+ 51 3030
+ 51 3031
+ 51 3032
+ 51 3033
+ 51 3034
+ 51 3035
+ 51 3036
+ 2090 3037
+ 5 2721
+ 5 3039
+ 5 3040
+ 5 3041
+ 5 3042
+ 5 3043
+ 5 3044
+ 5 3045
+ 5 3046
+ 5 3047
+ 5 3048
+ 5 3049
+ 5 3050
+ 5 3051
+ 5 3052
+ 5 3053
+ 5 3054
+ 5 3055
+ 5 3056
+ 5 3057
+ 5 3058
+ 51 3059
+ 51 3060
+ 51 3061
+ 51 3062
+ 51 3063
+ 51 3064
+ 51 3065
+ 1532 3066
= 3067 1
+ 2090 3036
+ 51 3069
+ 1532 3065
+ 51 3071
= 3072 445
= 3071 1
+ 2090 3035
+ 51 3075
+ 1532 3064
+ 51 3077
= 3078 445
= 3077 1
+ 2090 3034
+ 51 3081
+ 1532 3063
+ 51 3083
= 3084 445
= 3083 1
+ 2090 3033
+ 51 3087
+ 1532 3062
+ 51 3089
= 3090 445
= 3089 1
+ 2090 3032
+ 51 3093
+ 1532 3061
+ 51 3095
= 3096 445
= 3095 1
+ 2090 3031
+ 51 3099
+ 1532 3060
+ 51 3101
= 3102 445
= 3101 1
+ 2090 3030
+ 51 3105
+ 1532 3059
+ 51 3107
= 3108 445
= 3107 1
+ 2090 3029
+ 1 3111
+ 1532 3058
+ 5 3113
= 3114 8
= 3113 1
+ 2090 3028
+ 1 3117
+ 1532 3057
+ 5 3119
= 3120 8
= 3119 1
+ 2090 3027
+ 1 3123
+ 1532 3056
+ 5 3125
= 3126 8
= 3125 1
+ 2090 3026
+ 1 3129
+ 1532 3055
+ 5 3131
= 3132 8
= 3131 1
+ 2090 3025
+ 1 3135
+ 1532 3054
+ 5 3137
= 3138 8
= 3137 1
+ 2090 3024
+ 1 3141
+ 1532 3053
+ 5 3143
= 3144 8
= 3143 1
+ 2090 3023
+ 1 3147
+ 1532 3052
+ 5 3149
= 3150 8
= 3149 1
+ 2090 3022
+ 1 3153
+ 1532 3051
+ 5 3155
= 3156 8
= 3155 1
+ 2090 3021
+ 1 3159
+ 1532 3050
+ 5 3161
= 3162 8
= 3161 1
+ 2090 3020
+ 1 3165
+ 1532 3049
+ 5 3167
= 3168 8
= 3167 1
+ 2090 3019
+ 1 3171
+ 1532 3048
+ 5 3173
= 3174 8
= 3173 1
+ 2090 3018
+ 1 3177
+ 1532 3047
+ 5 3179
= 3180 8
= 3179 1
+ 2090 3017
+ 1 3183
+ 1532 3046
+ 5 3185
= 3186 8
= 3185 1
+ 2090 3016
+ 1 3189
+ 1532 3045
+ 5 3191
= 3192 8
= 3191 1
+ 2090 3015
+ 1 3195
+ 1532 3044
+ 5 3197
= 3198 8
= 3197 1
+ 2090 3014
+ 1 3201
+ 1532 3043
+ 5 3203
= 3204 8
= 3203 1
+ 2090 3013
+ 1 3207
+ 1532 3042
+ 5 3209
= 3210 8
= 3209 1
+ 2090 3012
+ 1 3213
+ 1532 3041
+ 5 3215
= 3216 8
= 3215 1
+ 2090 3011
+ 1 3219
+ 1532 3040
+ 5 3221
= 3222 8
= 3221 1
+ 2090 3010
+ 1 3225
+ 1532 3039
+ 5 3227
= 3228 8
+ 1532 8
+ 1532 1
+ 5 3231
= 3230 3232
* 17 17
+ 3234 8
+ 3234 1
+ 5 3236
= 3235 3237
all 3238
spec 34 2090 2416
spec 3239 1 3240
spec 3233 2574 3241
refl 3226
law 3243
subst 3229 3225 2576 3242 3244
spec 3233 3010 3241
subst 3224 3226 2577 3245 3246
refl 3220
law 3248
subst 3223 3219 2577 3247 3249
spec 3233 3011 3241
subst 3218 3220 2578 3250 3251
refl 3214
law 3253
subst 3217 3213 2578 3252 3254
spec 3233 3012 3241
subst 3212 3214 2579 3255 3256
refl 3208
law 3258
subst 3211 3207 2579 3257 3259
spec 3233 3013 3241
subst 3206 3208 2580 3260 3261
refl 3202
law 3263
subst 3205 3201 2580 3262 3264
spec 3233 3014 3241
subst 3200 3202 2581 3265 3266
refl 3196
law 3268
subst 3199 3195 2581 3267 3269
spec 3233 3015 3241
subst 3194 3196 2582 3270 3271
refl 3190
law 3273
subst 3193 3189 2582 3272 3274
spec 3233 3016 3241
subst 3188 3190 2583 3275 3276
refl 3184
law 3278
subst 3187 3183 2583 3277 3279
spec 3233 3017 3241
subst 3182 3184 2584 3280 3281
refl 3178
law 3283
subst 3181 3177 2584 3282 3284
spec 3233 3018 3241
subst 3176 3178 2585 3285 3286
refl 3172
law 3288
subst 3175 3171 2585 3287 3289
spec 3233 3019 3241
subst 3170 3172 2586 3290 3291
refl 3166
law 3293
subst 3169 3165 2586 3292 3294
spec 3233 3020 3241
subst 3164 3166 2587 3295 3296
refl 3160
law 3298
subst 3163 3159 2587 3297 3299
spec 3233 3021 3241
subst 3158 3160 2588 3300 3301
refl 3154
law 3303
subst 3157 3153 2588 3302 3304
spec 3233 3022 3241
subst 3152 3154 2589 3305 3306
refl 3148
law 3308
subst 3151 3147 2589 3307 3309
spec 3233 3023 3241
subst 3146 3148 2590 3310 3311
refl 3142
law 3313
subst 3145 3141 2590 3312 3314
spec 3233 3024 3241
subst 3140 3142 2591 3315 3316
refl 3136
law 3318
subst 3139 3135 2591 3317 3319
spec 3233 3025 3241
subst 3134 3136 2592 3320 3321
refl 3130
law 3323
subst 3133 3129 2592 3322 3324
spec 3233 3026 3241
subst 3128 3130 2593 3325 3326
refl 3124
law 3328
subst 3127 3123 2593 3327 3329
spec 3233 3027 3241
subst 3122 3124 2594 3330 3331
refl 3118
law 3333
subst 3121 3117 2594 3332 3334
spec 3233 3028 3241
subst 3116 3118 2595 3335 3336
refl 3112
law 3338
subst 3115 3111 2595 3337 3339
spec 3233 3029 3241
subst 3110 3112 2596 3340 3341
refl 3106
law 3343
subst 3109 3105 2596 3342 3344
+ 1532 445
+ 51 3231
= 3346 3347
spec 3239 51 3240
spec 3348 3030 3349
subst 3104 3106 2921 3345 3350
refl 3100
law 3352
subst 3103 3099 2921 3351 3353
spec 3348 3031 3349
subst 3098 3100 2922 3354 3355
refl 3094
law 3357
subst 3097 3093 2922 3356 3358
spec 3348 3032 3349
subst 3092 3094 2923 3359 3360
refl 3088
law 3362
subst 3091 3087 2923 3361 3363
spec 3348 3033 3349
subst 3086 3088 2924 3364 3365
refl 3082
law 3367
subst 3085 3081 2924 3366 3368
spec 3348 3034 3349
subst 3080 3082 2925 3369 3370
refl 3076
law 3372
subst 3079 3075 2925 3371 3373
spec 3348 3035 3349
subst 3074 3076 2926 3374 3375
refl 3070
law 3377
subst 3073 3069 2926 3376 3378
spec 3348 3036 3349
subst 3068 3070 2927 3379 3380
+ 2090 2663
+ 2090 3382
+ 1532 2704
+ 1532 3384
= 3385 3231
= 3384 1
+ 2090 2662
+ 51 3388
+ 1532 2703
+ 51 3390
= 3391 445
= 3390 1
+ 2090 2661
+ 51 3394
+ 1532 2702
+ 51 3396
= 3397 445
= 3396 1
+ 2090 2660
+ 51 3400
+ 1532 2701
+ 51 3402
= 3403 445
= 3402 1
+ 2090 2659
+ 51 3406
+ 1532 2700
+ 51 3408
= 3409 445
= 3408 1
+ 2090 2658
+ 51 3412
+ 1532 2699
+ 51 3414
= 3415 445
= 3414 1
+ 2090 2657
+ 51 3418
+ 1532 2698
+ 51 3420
= 3421 445
= 3420 1
+ 2090 2656
+ 51 3424
+ 1532 2697
+ 51 3426
= 3427 445
= 3426 1
+ 2090 2655
+ 1 3430
+ 1532 2696
+ 5 3432
= 3433 8
= 3432 1
+ 2090 2654
+ 1 3436
+ 1532 2695
+ 5 3438
= 3439 8
= 3438 1
+ 2090 2653
+ 1 3442
+ 1532 2694
+ 5 3444
= 3445 8
= 3444 1
+ 2090 2652
+ 1 3448
+ 1532 2693
+ 5 3450
= 3451 8
= 3450 1
+ 2090 2651
+ 1 3454
+ 1532 2692
+ 5 3456
= 3457 8
= 3456 1
+ 2090 2650
+ 1 3460
+ 1532 2691
+ 5 3462
= 3463 8
= 3462 1
+ 2090 2649
+ 1 3466
+ 1532 2690
+ 5 3468
= 3469 8
= 3468 1
+ 2090 2648
+ 1 3472
+ 1532 2689
+ 5 3474
= 3475 8
= 3474 1
+ 2090 2647
+ 1 3478
+ 1532 2688
+ 5 3480
= 3481 8
= 3480 1
+ 2090 2646
+ 1 3484
+ 1532 2687
+ 5 3486
= 3487 8
= 3486 1
+ 2090 2645
+ 1 3490
+ 1532 2686
+ 5 3492
= 3493 8
= 3492 1
+ 2090 2644
+ 1 3496
+ 1532 2685
+ 5 3498
= 3499 8
= 3498 1
+ 2090 2643
+ 1 3502
+ 1532 2684
+ 5 3504
= 3505 8
= 3504 1
+ 2090 2642
+ 1 3508
+ 1532 2683
+ 5 3510
= 3511 8
= 3510 1
+ 2090 2641
+ 1 3514
+ 1532 2682
+ 5 3516
= 3517 8
= 3516 1
+ 2090 2640
+ 1 3520
+ 1532 2681
+ 5 3522
= 3523 8
= 3522 1
+ 2090 2639
+ 1 3526
+ 1532 2680
+ 5 3528
= 3529 8
= 3528 1
+ 2090 2638
+ 1 3532
+ 1532 2679
+ 5 3534
= 3535 8
= 3534 1
+ 2090 2637
+ 1 3538
+ 1532 2678
+ 5 3540
= 3541 8
= 3540 1
+ 2090 2636
+ 1 3544
+ 1532 2677
+ 5 3546
= 3547 8
spec 3233 2573 3241
refl 3545
law 3550
subst 3548 3544 3010 3549 3551
spec 3233 2636 3241
subst 3543 3545 3011 3552 3553
refl 3539
law 3555
subst 3542 3538 3011 3554 3556
spec 3233 2637 3241
subst 3537 3539 3012 3557 3558
refl 3533
law 3560
subst 3536 3532 3012 3559 3561
spec 3233 2638 3241
subst 3531 3533 3013 3562 3563
refl 3527
law 3565
subst 3530 3526 3013 3564 3566
spec 3233 2639 3241
subst 3525 3527 3014 3567 3568
refl 3521
law 3570
subst 3524 3520 3014 3569 3571
spec 3233 2640 3241
subst 3519 3521 3015 3572 3573
refl 3515
law 3575
subst 3518 3514 3015 3574 3576
spec 3233 2641 3241
subst 3513 3515 3016 3577 3578
refl 3509
law 3580
subst 3512 3508 3016 3579 3581
spec 3233 2642 3241
subst 3507 3509 3017 3582 3583
refl 3503
law 3585
subst 3506 3502 3017 3584 3586
spec 3233 2643 3241
subst 3501 3503 3018 3587 3588
refl 3497
law 3590
subst 3500 3496 3018 3589 3591
spec 3233 2644 3241
subst 3495 3497 3019 3592 3593
refl 3491
law 3595
subst 3494 3490 3019 3594 3596
spec 3233 2645 3241
subst 3489 3491 3020 3597 3598
refl 3485
law 3600
subst 3488 3484 3020 3599 3601
spec 3233 2646 3241
subst 3483 3485 3021 3602 3603
refl 3479
law 3605
subst 3482 3478 3021 3604 3606
spec 3233 2647 3241
subst 3477 3479 3022 3607 3608
refl 3473
law 3610
subst 3476 3472 3022 3609 3611
spec 3233 2648 3241
subst 3471 3473 3023 3612 3613
refl 3467
law 3615
subst 3470 3466 3023 3614 3616
spec 3233 2649 3241
subst 3465 3467 3024 3617 3618
refl 3461
law 3620
subst 3464 3460 3024 3619 3621
spec 3233 2650 3241
subst 3459 3461 3025 3622 3623
refl 3455
law 3625
subst 3458 3454 3025 3624 3626
spec 3233 2651 3241
subst 3453 3455 3026 3627 3628
refl 3449
law 3630
subst 3452 3448 3026 3629 3631
spec 3233 2652 3241
subst 3447 3449 3027 3632 3633
refl 3443
law 3635
subst 3446 3442 3027 3634 3636
spec 3233 2653 3241
subst 3441 3443 3028 3637 3638
refl 3437
law 3640
subst 3440 3436 3028 3639 3641
spec 3233 2654 3241
subst 3435 3437 3029 3642 3643
refl 3431
law 3645
subst 3434 3430 3029 3644 3646
spec 3233 2655 3241
subst 3429 3431 3030 3647 3648
refl 3425
law 3650
subst 3428 3424 3030 3649 3651
spec 3348 2656 3349
subst 3423 3425 3031 3652 3653
refl 3419
law 3655
subst 3422 3418 3031 3654 3656
spec 3348 2657 3349
subst 3417 3419 3032 3657 3658
refl 3413
law 3660
subst 3416 3412 3032 3659 3661
spec 3348 2658 3349
subst 3411 3413 3033 3662 3663
refl 3407
law 3665
subst 3410 3406 3033 3664 3666
spec 3348 2659 3349
subst 3405 3407 3034 3667 3668
refl 3401
law 3670
subst 3404 3400 3034 3669 3671
spec 3348 2660 3349
subst 3399 3401 3035 3672 3673
refl 3395
law 3675
subst 3398 3394 3035 3674 3676
spec 3348 2661 3349
subst 3393 3395 3036 3677 3678
refl 3389
law 3680
subst 3392 3388 3036 3679 3681
spec 3348 2662 3349
subst 3387 3389 3037 3682 3683
refl 3383
law 3685
subst 3386 3382 3037 3684 3686
+ 2629 1
+ 1532 3231
= 3688 3689
+ 3234 5
+ 3691 1
= 3692 3235
all 3693
spec 23 2090 2416
spec 3694 2090 3695
spec 3690 2663 3696
subst 3009 3383 3038 3687 3697
subst 3009 3038 2927 3381 3698
refl 3005
law 3700
subst 3008 3004 2927 3699 3701
+ 2630 1
+ 5 3688
= 3703 3704
spec 23 1 2416
spec 22 2561 3706
spec 3705 2663 3707
subst 2920 3005 2928 3702 3708
subst 2920 2928 2838 3003 3709
refl 2916
law 3711
subst 2919 2915 2838 3710 3712
+ 2631 1
+ 5 3703
= 3714 3715
spec 22 2624 3706
spec 3716 2663 3717
subst 2831 2916 2839 3713 3718
subst 2831 2839 2719 2914 3719
refl 2827
law 3721
subst 2830 2826 2719 3720 3722
+ 2632 1
+ 5 3714
= 3724 3725
spec 22 2625 3706
spec 3726 2663 3727
subst 2712 2827 2720 3723 3728
subst 2712 2720 2606 2825 3729
refl 2708
law 3731
subst 2711 2707 2606 3730 3732
+ 2633 1
+ 51 3724
= 3734 3735
+ 51 5
+ 3737 1
= 3738 2791
all 3739
spec 23 51 2416
spec 3740 2626 3741
spec 3736 2663 3742
subst 2706 2708 2607 3733 3743
* 51 2627
* 2622 2627
+ 3745 3746
* 51 2633
* 2622 2633
+ 3748 3749
= 3750 1
+ 2627 3746
+ 2633 3749
= 3753 3734
= 3749 1
+ 1 2571
+ 1 3756
+ 1 3757
+ 1 3758
+ 1 3759
+ 1 3760
+ 1 3761
+ 1 3762
+ 1 3763
+ 1 3764
+ 1 3765
+ 1 3766
+ 1 3767
+ 1 3768
+ 1 3769
+ 1 3770
+ 1 3771
+ 1 3772
+ 51 3773
+ 51 3774
+ 51 3775
+ 51 3776
+ 51 3777
+ 51 3778
+ 2627 3779
+ 5 2674
+ 5 3781
+ 5 3782
+ 5 3783
+ 5 3784
+ 5 3785
+ 5 3786
+ 5 3787
+ 5 3788
+ 5 3789
+ 5 3790
+ 5 3791
+ 5 3792
+ 5 3793
+ 5 3794
+ 5 3795
+ 5 3796
+ 5 3797
+ 51 3798
+ 51 3799
+ 51 3800
+ 51 3801
+ 51 3802
+ 51 3803
+ 2633 3804
= 3805 1
+ 2626 3779
+ 51 3807
+ 2632 3804
+ 51 3809
= 3810 445
= 3809 1
+ 51 2655
+ 51 3813
+ 51 3814
+ 51 3815
+ 51 3816
+ 51 3817
+ 1 3818
+ 51 2696
+ 51 3820
+ 51 3821
+ 51 3822
+ 51 3823
+ 51 3824
+ 5 3825
= 3826 1
+ 1 3817
+ 51 3828
+ 5 3824
+ 51 3830
= 3831 445
= 3830 1
+ 1 3816
+ 51 3834
+ 5 3823
+ 51 3836
= 3837 445
= 3836 1
+ 1 3815
+ 51 3840
+ 5 3822
+ 51 3842
= 3843 445
= 3842 1
+ 1 3814
+ 51 3846
+ 5 3821
+ 51 3848
= 3849 445
= 3848 1
+ 1 3813
+ 51 3852
+ 5 3820
+ 51 3854
= 3855 445
spec 2792 2655 2794
refl 3853
law 3858
subst 3856 3852 2657 3857 3859
spec 2792 3813 2794
subst 3851 3853 2658 3860 3861
refl 3847
law 3863
subst 3850 3846 2658 3862 3864
spec 2792 3814 2794
subst 3845 3847 2659 3865 3866
refl 3841
law 3868
subst 3844 3840 2659 3867 3869
spec 2792 3815 2794
subst 3839 3841 2660 3870 3871
refl 3835
law 3873
subst 3838 3834 2660 3872 3874
spec 2792 3816 2794
subst 3833 3835 2661 3875 3876
refl 3829
law 3878
subst 3832 3828 2661 3877 3879
spec 2792 3817 2794
subst 3827 3829 2662 3880 3881
+ 2625 3779
+ 1 3883
+ 2631 3804
+ 5 3885
= 3886 8
= 3885 1
+ 51 2654
+ 51 3889
+ 51 3890
+ 51 3891
+ 51 3892
+ 51 3893
+ 1 3894
+ 51 2695
+ 51 3896
+ 51 3897
+ 51 3898
+ 51 3899
+ 51 3900
+ 5 3901
= 3902 1
+ 1 3893
+ 51 3904
+ 5 3900
+ 51 3906
= 3907 445
= 3906 1
+ 1 3892
+ 51 3910
+ 5 3899
+ 51 3912
= 3913 445
= 3912 1
+ 1 3891
+ 51 3916
+ 5 3898
+ 51 3918
= 3919 445
= 3918 1
+ 1 3890
+ 51 3922
+ 5 3897
+ 51 3924
= 3925 445
= 3924 1
+ 1 3889
+ 51 3928
+ 5 3896
+ 51 3930
= 3931 445
spec 2792 2654 2794
refl 3929
law 3934
subst 3932 3928 3813 3933 3935
spec 2792 3889 2794
subst 3927 3929 3814 3936 3937
refl 3923
law 3939
subst 3926 3922 3814 3938 3940
spec 2792 3890 2794
subst 3921 3923 3815 3941 3942
refl 3917
law 3944
subst 3920 3916 3815 3943 3945
spec 2792 3891 2794
subst 3915 3917 3816 3946 3947
refl 3911
law 3949
subst 3914 3910 3816 3948 3950
spec 2792 3892 2794
subst 3909 3911 3817 3951 3952
refl 3905
law 3954
subst 3908 3904 3817 3953 3955
spec 2792 3893 2794
subst 3903 3905 3818 3956 3957
+ 2624 3779
+ 1 3959
+ 2630 3804
+ 5 3961
= 3962 8
= 3961 1
+ 51 2653
+ 51 3965
+ 51 3966
+ 51 3967
+ 51 3968
+ 51 3969
+ 1 3970
+ 51 2694
+ 51 3972
+ 51 3973
+ 51 3974
+ 51 3975
+ 51 3976
+ 5 3977
= 3978 1
+ 1 3969
+ 51 3980
+ 5 3976
+ 51 3982
= 3983 445
= 3982 1
+ 1 3968
+ 51 3986
+ 5 3975
+ 51 3988
= 3989 445
= 3988 1
+ 1 3967
+ 51 3992
+ 5 3974
+ 51 3994
= 3995 445
= 3994 1
+ 1 3966
+ 51 3998
+ 5 3973
+ 51 4000
= 4001 445
= 4000 1
+ 1 3965
+ 51 4004
+ 5 3972
+ 51 4006
= 4007 445
spec 2792 2653 2794
refl 4005
law 4010
subst 4008 4004 3889 4009 4011
spec 2792 3965 2794
subst 4003 4005 3890 4012 4013
refl 3999
law 4015
subst 4002 3998 3890 4014 4016
spec 2792 3966 2794
subst 3997 3999 3891 4017 4018
refl 3993
law 4020
subst 3996 3992 3891 4019 4021
spec 2792 3967 2794
subst 3991 3993 3892 4022 4023
refl 3987
law 4025
subst 3990 3986 3892 4024 4026
spec 2792 3968 2794
subst 3985 3987 3893 4027 4028
refl 3981
law 4030
subst 3984 3980 3893 4029 4031
spec 2792 3969 2794
subst 3979 3981 3894 4032 4033
+ 2561 3779
+ 1 4035
+ 2629 3804
+ 5 4037
= 4038 8
= 4037 1
+ 1 2572
+ 1 4041
+ 1 4042
+ 1 4043
+ 1 4044
+ 1 4045
+ 1 4046
+ 1 4047
+ 1 4048
+ 1 4049
+ 1 4050
+ 1 4051
+ 1 4052
+ 1 4053
+ 1 4054
+ 1 4055
+ 1 4056
+ 1 4057
+ 51 4058
+ 51 4059
+ 51 4060
+ 51 4061
+ 51 4062
+ 51 4063
+ 2090 4064
+ 5 2675
+ 5 4066
+ 5 4067
+ 5 4068
+ 5 4069
+ 5 4070
+ 5 4071
+ 5 4072
+ 5 4073
+ 5 4074
+ 5 4075
+ 5 4076
+ 5 4077
+ 5 4078
+ 5 4079
+ 5 4080
+ 5 4081
+ 5 4082
+ 51 4083
+ 51 4084
+ 51 4085
+ 51 4086
+ 51 4087
+ 51 4088
+ 1532 4089
= 4090 1
+ 2090 4063
+ 51 4092
+ 1532 4088
+ 51 4094
= 4095 445
= 4094 1
+ 2090 4062
+ 51 4098
+ 1532 4087
+ 51 4100
= 4101 445
= 4100 1
+ 2090 4061
+ 51 4104
+ 1532 4086
+ 51 4106
= 4107 445
= 4106 1
+ 2090 4060
+ 51 4110
+ 1532 4085
+ 51 4112
= 4113 445
= 4112 1
+ 2090 4059
+ 51 4116
+ 1532 4084
+ 51 4118
= 4119 445
= 4118 1
+ 2090 4058
+ 51 4122
+ 1532 4083
+ 51 4124
= 4125 445
= 4124 1
+ 2090 4057
+ 1 4128
+ 1532 4082
+ 5 4130
= 4131 8
= 4130 1
+ 2090 4056
+ 1 4134
+ 1532 4081
+ 5 4136
= 4137 8
= 4136 1
+ 2090 4055
+ 1 4140
+ 1532 4080
+ 5 4142
= 4143 8
= 4142 1
+ 2090 4054
+ 1 4146
+ 1532 4079
+ 5 4148
= 4149 8
= 4148 1
+ 2090 4053
+ 1 4152
+ 1532 4078
+ 5 4154
= 4155 8
= 4154 1
+ 2090 4052
+ 1 4158
+ 1532 4077
+ 5 4160
= 4161 8
= 4160 1
+ 2090 4051
+ 1 4164
+ 1532 4076
+ 5 4166
= 4167 8
= 4166 1
+ 2090 4050
+ 1 4170
+ 1532 4075
+ 5 4172
= 4173 8
= 4172 1
+ 2090 4049
+ 1 4176
+ 1532 4074
+ 5 4178
= 4179 8
= 4178 1
+ 2090 4048
+ 1 4182
+ 1532 4073
+ 5 4184
= 4185 8
= 4184 1
+ 2090 4047
+ 1 4188
+ 1532 4072
+ 5 4190
= 4191 8
= 4190 1
+ 2090 4046
+ 1 4194
+ 1532 4071
+ 5 4196
= 4197 8
= 4196 1
+ 2090 4045
+ 1 4200
+ 1532 4070
+ 5 4202
= 4203 8
= 4202 1
+ 2090 4044
+ 1 4206
+ 1532 4069
+ 5 4208
= 4209 8
= 4208 1
+ 2090 4043
+ 1 4212
+ 1532 4068
+ 5 4214
= 4215 8
= 4214 1
+ 2090 4042
+ 1 4218
+ 1532 4067
+ 5 4220
= 4221 8
= 4220 1
+ 2090 4041
+ 1 4224
+ 1532 4066
+ 5 4226
= 4227 8
spec 3233 2572 3241
refl 4225
law 4230
subst 4228 4224 2636 4229 4231
spec 3233 4041 3241
subst 4223 4225 2637 4232 4233
refl 4219
law 4235
subst 4222 4218 2637 4234 4236
spec 3233 4042 3241
subst 4217 4219 2638 4237 4238
refl 4213
law 4240
subst 4216 4212 2638 4239 4241
spec 3233 4043 3241
subst 4211 4213 2639 4242 4243
refl 4207
law 4245
subst 4210 4206 2639 4244 4246
spec 3233 4044 3241
subst 4205 4207 2640 4247 4248
refl 4201
law 4250
subst 4204 4200 2640 4249 4251
spec 3233 4045 3241
subst 4199 4201 2641 4252 4253
refl 4195
law 4255
subst 4198 4194 2641 4254 4256
spec 3233 4046 3241
subst 4193 4195 2642 4257 4258
refl 4189
law 4260
subst 4192 4188 2642 4259 4261
spec 3233 4047 3241
subst 4187 4189 2643 4262 4263
refl 4183
law 4265
subst 4186 4182 2643 4264 4266
spec 3233 4048 3241
subst 4181 4183 2644 4267 4268
refl 4177
law 4270
subst 4180 4176 2644 4269 4271
spec 3233 4049 3241
subst 4175 4177 2645 4272 4273
refl 4171
law 4275
subst 4174 4170 2645 4274 4276
spec 3233 4050 3241
subst 4169 4171 2646 4277 4278
refl 4165
law 4280
subst 4168 4164 2646 4279 4281
spec 3233 4051 3241
subst 4163 4165 2647 4282 4283
refl 4159
law 4285
subst 4162 4158 2647 4284 4286
spec 3233 4052 3241
subst 4157 4159 2648 4287 4288
refl 4153
law 4290
subst 4156 4152 2648 4289 4291
spec 3233 4053 3241
subst 4151 4153 2649 4292 4293
refl 4147
law 4295
subst 4150 4146 2649 4294 4296
spec 3233 4054 3241
subst 4145 4147 2650 4297 4298
refl 4141
law 4300
subst 4144 4140 2650 4299 4301
spec 3233 4055 3241
subst 4139 4141 2651 4302 4303
refl 4135
law 4305
subst 4138 4134 2651 4304 4306
spec 3233 4056 3241
subst 4133 4135 2652 4307 4308
refl 4129
law 4310
subst 4132 4128 2652 4309 4311
spec 3233 4057 3241
subst 4127 4129 2653 4312 4313
refl 4123
law 4315
subst 4126 4122 2653 4314 4316
spec 3348 4058 3349
subst 4121 4123 3965 4317 4318
refl 4117
law 4320
subst 4120 4116 3965 4319 4321
spec 3348 4059 3349
subst 4115 4117 3966 4322 4323
refl 4111
law 4325
subst 4114 4110 3966 4324 4326
spec 3348 4060 3349
subst 4109 4111 3967 4327 4328
refl 4105
law 4330
subst 4108 4104 3967 4329 4331
spec 3348 4061 3349
subst 4103 4105 3968 4332 4333
refl 4099
law 4335
subst 4102 4098 3968 4334 4336
spec 3348 4062 3349
subst 4097 4099 3969 4337 4338
refl 4093
law 4340
subst 4096 4092 3969 4339 4341
spec 3348 4063 3349
subst 4091 4093 3970 4342 4343
+ 2090 3779
+ 2090 4345
+ 1532 3804
+ 1532 4347
= 4348 3231
= 4347 1
+ 2090 3778
+ 51 4351
+ 1532 3803
+ 51 4353
= 4354 445
= 4353 1
+ 2090 3777
+ 51 4357
+ 1532 3802
+ 51 4359
= 4360 445
= 4359 1
+ 2090 3776
+ 51 4363
+ 1532 3801
+ 51 4365
= 4366 445
= 4365 1
+ 2090 3775
+ 51 4369
+ 1532 3800
+ 51 4371
= 4372 445
= 4371 1
+ 2090 3774
+ 51 4375
+ 1532 3799
+ 51 4377
= 4378 445
= 4377 1
+ 2090 3773
+ 51 4381
+ 1532 3798
+ 51 4383
= 4384 445
= 4383 1
+ 2090 3772
+ 1 4387
+ 1532 3797
+ 5 4389
= 4390 8
= 4389 1
+ 2090 3771
+ 1 4393
+ 1532 3796
+ 5 4395
= 4396 8
= 4395 1
+ 2090 3770
+ 1 4399
+ 1532 3795
+ 5 4401
= 4402 8
= 4401 1
+ 2090 3769
+ 1 4405
+ 1532 3794
+ 5 4407
= 4408 8
= 4407 1
+ 2090 3768
+ 1 4411
+ 1532 3793
+ 5 4413
= 4414 8
= 4413 1
+ 2090 3767
+ 1 4417
+ 1532 3792
+ 5 4419
= 4420 8
= 4419 1
+ 2090 3766
+ 1 4423
+ 1532 3791
+ 5 4425
= 4426 8
= 4425 1
+ 2090 3765
+ 1 4429
+ 1532 3790
+ 5 4431
= 4432 8
= 4431 1
+ 2090 3764
+ 1 4435
+ 1532 3789
+ 5 4437
= 4438 8
= 4437 1
+ 2090 3763
+ 1 4441
+ 1532 3788
+ 5 4443
= 4444 8
= 4443 1
+ 2090 3762
+ 1 4447
+ 1532 3787
+ 5 4449
= 4450 8
= 4449 1
+ 2090 3761
+ 1 4453
+ 1532 3786
+ 5 4455
= 4456 8
= 4455 1
+ 2090 3760
+ 1 4459
+ 1532 3785
+ 5 4461
= 4462 8
= 4461 1
+ 2090 3759
+ 1 4465
+ 1532 3784
+ 5 4467
= 4468 8
= 4467 1
+ 2090 3758
+ 1 4471
+ 1532 3783
+ 5 4473
= 4474 8
= 4473 1
+ 2090 3757
+ 1 4477
+ 1532 3782
+ 5 4479
= 4480 8
= 4479 1
+ 2090 3756
+ 1 4483
+ 1532 3781
+ 5 4485
= 4486 8
spec 3233 2571 3241
refl 4484
law 4489
subst 4487 4483 4041 4488 4490
spec 3233 3756 3241
subst 4482 4484 4042 4491 4492
refl 4478
law 4494
subst 4481 4477 4042 4493 4495
spec 3233 3757 3241
subst 4476 4478 4043 4496 4497
refl 4472
law 4499
subst 4475 4471 4043 4498 4500
spec 3233 3758 3241
subst 4470 4472 4044 4501 4502
refl 4466
law 4504
subst 4469 4465 4044 4503 4505
spec 3233 3759 3241
subst 4464 4466 4045 4506 4507
refl 4460
law 4509
subst 4463 4459 4045 4508 4510
spec 3233 3760 3241
subst 4458 4460 4046 4511 4512
refl 4454
law 4514
subst 4457 4453 4046 4513 4515
spec 3233 3761 3241
subst 4452 4454 4047 4516 4517
refl 4448
law 4519
subst 4451 4447 4047 4518 4520
spec 3233 3762 3241
subst 4446 4448 4048 4521 4522
refl 4442
law 4524
subst 4445 4441 4048 4523 4525
spec 3233 3763 3241
subst 4440 4442 4049 4526 4527
refl 4436
law 4529
subst 4439 4435 4049 4528 4530
spec 3233 3764 3241
subst 4434 4436 4050 4531 4532
refl 4430
law 4534
subst 4433 4429 4050 4533 4535
spec 3233 3765 3241
subst 4428 4430 4051 4536 4537
refl 4424
law 4539
subst 4427 4423 4051 4538 4540
spec 3233 3766 3241
subst 4422 4424 4052 4541 4542
refl 4418
law 4544
subst 4421 4417 4052 4543 4545
spec 3233 3767 3241
subst 4416 4418 4053 4546 4547
refl 4412
law 4549
subst 4415 4411 4053 4548 4550
spec 3233 3768 3241
subst 4410 4412 4054 4551 4552
refl 4406
law 4554
subst 4409 4405 4054 4553 4555
spec 3233 3769 3241
subst 4404 4406 4055 4556 4557
refl 4400
law 4559
subst 4403 4399 4055 4558 4560
spec 3233 3770 3241
subst 4398 4400 4056 4561 4562
refl 4394
law 4564
subst 4397 4393 4056 4563 4565
spec 3233 3771 3241
subst 4392 4394 4057 4566 4567
refl 4388
law 4569
subst 4391 4387 4057 4568 4570
spec 3233 3772 3241
subst 4386 4388 4058 4571 4572
refl 4382
law 4574
subst 4385 4381 4058 4573 4575
spec 3348 3773 3349
subst 4380 4382 4059 4576 4577
refl 4376
law 4579
subst 4379 4375 4059 4578 4580
spec 3348 3774 3349
subst 4374 4376 4060 4581 4582
refl 4370
law 4584
subst 4373 4369 4060 4583 4585
spec 3348 3775 3349
subst 4368 4370 4061 4586 4587
refl 4364
law 4589
subst 4367 4363 4061 4588 4590
spec 3348 3776 3349
subst 4362 4364 4062 4591 4592
refl 4358
law 4594
subst 4361 4357 4062 4593 4595
spec 3348 3777 3349
subst 4356 4358 4063 4596 4597
refl 4352
law 4599
subst 4355 4351 4063 4598 4600
spec 3348 3778 3349
subst 4350 4352 4064 4601 4602
refl 4346
law 4604
subst 4349 4345 4064 4603 4605
spec 3690 3779 3696
subst 4040 4346 4065 4606 4607
subst 4040 4065 3970 4344 4608
refl 4036
law 4610
subst 4039 4035 3970 4609 4611
spec 3705 3779 3707
subst 3964 4036 3971 4612 4613
subst 3964 3971 3894 4034 4614
refl 3960
law 4616
subst 3963 3959 3894 4615 4617
spec 3716 3779 3717
subst 3888 3960 3895 4618 4619
subst 3888 3895 3818 3958 4620
refl 3884
law 4622
subst 3887 3883 3818 4621 4623
spec 3726 3779 3727
subst 3812 3884 3819 4624 4625
subst 3812 3819 2662 3882 4626
refl 3808
law 4628
subst 3811 3807 2662 4627 4629
spec 3736 3779 3742
subst 3806 3808 2663 4630 4631
* 2621 2627
+ 3745 4633
* 2621 2633
+ 3748 4635
= 4636 1
+ 2627 4633
+ 2633 4635
= 4639 3734
= 4635 1
+ 1 2569
+ 1 4642
+ 1 4643
+ 1 4644
+ 1 4645
+ 1 4646
+ 1 4647
+ 1 4648
+ 1 4649
+ 1 4650
+ 1 4651
+ 1 4652
+ 1 4653
+ 1 4654
+ 1 4655
+ 51 4656
+ 51 4657
+ 51 4658
+ 51 4659
+ 51 4660
+ 2627 4661
+ 5 2672
+ 5 4663
+ 5 4664
+ 5 4665
+ 5 4666
+ 5 4667
+ 5 4668
+ 5 4669
+ 5 4670
+ 5 4671
+ 5 4672
+ 5 4673
+ 5 4674
+ 5 4675
+ 5 4676
+ 51 4677
+ 51 4678
+ 51 4679
+ 51 4680
+ 51 4681
+ 2633 4682
= 4683 1
+ 2626 4661
+ 51 4685
+ 2632 4682
+ 51 4687
= 4688 445
= 4687 1
+ 51 3772
+ 51 4691
+ 51 4692
+ 51 4693
+ 51 4694
+ 1 4695
+ 51 3797
+ 51 4697
+ 51 4698
+ 51 4699
+ 51 4700
+ 5 4701
= 4702 1
+ 1 4694
+ 51 4704
+ 5 4700
+ 51 4706
= 4707 445
= 4706 1
+ 1 4693
+ 51 4710
+ 5 4699
+ 51 4712
= 4713 445
= 4712 1
+ 1 4692
+ 51 4716
+ 5 4698
+ 51 4718
= 4719 445
= 4718 1
+ 1 4691
+ 51 4722
+ 5 4697
+ 51 4724
= 4725 445
spec 2792 3772 2794
refl 4723
law 4728
subst 4726 4722 3774 4727 4729
spec 2792 4691 2794
subst 4721 4723 3775 4730 4731
refl 4717
law 4733
subst 4720 4716 3775 4732 4734
spec 2792 4692 2794
subst 4715 4717 3776 4735 4736
refl 4711
law 4738
subst 4714 4710 3776 4737 4739
spec 2792 4693 2794
subst 4709 4711 3777 4740 4741
refl 4705
law 4743
subst 4708 4704 3777 4742 4744
spec 2792 4694 2794
subst 4703 4705 3778 4745 4746
+ 2625 4661
+ 1 4748
+ 2631 4682
+ 5 4750
= 4751 8
= 4750 1
+ 51 3771
+ 51 4754
+ 51 4755
+ 51 4756
+ 51 4757
+ 1 4758
+ 51 3796
+ 51 4760
+ 51 4761
+ 51 4762
+ 51 4763
+ 5 4764
= 4765 1
+ 1 4757
+ 51 4767
+ 5 4763
+ 51 4769
= 4770 445
= 4769 1
+ 1 4756
+ 51 4773
+ 5 4762
+ 51 4775
= 4776 445
= 4775 1
+ 1 4755
+ 51 4779
+ 5 4761
+ 51 4781
= 4782 445
= 4781 1
+ 1 4754
+ 51 4785
+ 5 4760
+ 51 4787
= 4788 445
spec 2792 3771 2794
refl 4786
law 4791
subst 4789 4785 4691 4790 4792
spec 2792 4754 2794
subst 4784 4786 4692 4793 4794
refl 4780
law 4796
subst 4783 4779 4692 4795 4797
spec 2792 4755 2794
subst 4778 4780 4693 4798 4799
refl 4774
law 4801
subst 4777 4773 4693 4800 4802
spec 2792 4756 2794
subst 4772 4774 4694 4803 4804
refl 4768
law 4806
subst 4771 4767 4694 4805 4807
spec 2792 4757 2794
subst 4766 4768 4695 4808 4809
+ 2624 4661
+ 1 4811
+ 2630 4682
+ 5 4813
= 4814 8
= 4813 1
+ 51 3770
+ 51 4817
+ 51 4818
+ 51 4819
+ 51 4820
+ 1 4821
+ 51 3795
+ 51 4823
+ 51 4824
+ 51 4825
+ 51 4826
+ 5 4827
= 4828 1
+ 1 4820
+ 51 4830
+ 5 4826
+ 51 4832
= 4833 445
= 4832 1
+ 1 4819
+ 51 4836
+ 5 4825
+ 51 4838
= 4839 445
= 4838 1
+ 1 4818
+ 51 4842
+ 5 4824
+ 51 4844
= 4845 445
= 4844 1
+ 1 4817
+ 51 4848
+ 5 4823
+ 51 4850
= 4851 445
spec 2792 3770 2794
refl 4849
law 4854
subst 4852 4848 4754 4853 4855
spec 2792 4817 2794
subst 4847 4849 4755 4856 4857
refl 4843
law 4859
subst 4846 4842 4755 4858 4860
spec 2792 4818 2794
subst 4841 4843 4756 4861 4862
refl 4837
law 4864
subst 4840 4836 4756 4863 4865
spec 2792 4819 2794
subst 4835 4837 4757 4866 4867
refl 4831
law 4869
subst 4834 4830 4757 4868 4870
spec 2792 4820 2794
subst 4829 4831 4758 4871 4872
+ 2561 4661
+ 1 4874
+ 2629 4682
+ 5 4876
= 4877 8
= 4876 1
+ 1 2570
+ 1 4880
+ 1 4881
+ 1 4882
+ 1 4883
+ 1 4884
+ 1 4885
+ 1 4886
+ 1 4887
+ 1 4888
+ 1 4889
+ 1 4890
+ 1 4891
+ 1 4892
+ 1 4893
+ 51 4894
+ 51 4895
+ 51 4896
+ 51 4897
+ 51 4898
+ 2090 4899
+ 5 2673
+ 5 4901
+ 5 4902
+ 5 4903
+ 5 4904
+ 5 4905
+ 5 4906
+ 5 4907
+ 5 4908
+ 5 4909
+ 5 4910
+ 5 4911
+ 5 4912
+ 5 4913
+ 5 4914
+ 51 4915
+ 51 4916
+ 51 4917
+ 51 4918
+ 51 4919
+ 1532 4920
= 4921 1
+ 2090 4898
+ 51 4923
+ 1532 4919
+ 51 4925
= 4926 445
= 4925 1
+ 2090 4897
+ 51 4929
+ 1532 4918
+ 51 4931
= 4932 445
= 4931 1
+ 2090 4896
+ 51 4935
+ 1532 4917
+ 51 4937
= 4938 445
= 4937 1
+ 2090 4895
+ 51 4941
+ 1532 4916
+ 51 4943
= 4944 445
= 4943 1
+ 2090 4894
+ 51 4947
+ 1532 4915
+ 51 4949
= 4950 445
= 4949 1
+ 2090 4893
+ 1 4953
+ 1532 4914
+ 5 4955
= 4956 8
= 4955 1
+ 2090 4892
+ 1 4959
+ 1532 4913
+ 5 4961
= 4962 8
= 4961 1
+ 2090 4891
+ 1 4965
+ 1532 4912
+ 5 4967
= 4968 8
= 4967 1
+ 2090 4890
+ 1 4971
+ 1532 4911
+ 5 4973
= 4974 8
= 4973 1
+ 2090 4889
+ 1 4977
+ 1532 4910
+ 5 4979
= 4980 8
= 4979 1
+ 2090 4888
+ 1 4983
+ 1532 4909
+ 5 4985
= 4986 8
= 4985 1
+ 2090 4887
+ 1 4989
+ 1532 4908
+ 5 4991
= 4992 8
= 4991 1
+ 2090 4886
+ 1 4995
+ 1532 4907
+ 5 4997
= 4998 8
= 4997 1
+ 2090 4885
+ 1 5001
+ 1532 4906
+ 5 5003
= 5004 8
= 5003 1
+ 2090 4884
+ 1 5007
+ 1532 4905
+ 5 5009
= 5010 8
= 5009 1
+ 2090 4883
+ 1 5013
+ 1532 4904
+ 5 5015
= 5016 8
= 5015 1
+ 2090 4882
+ 1 5019
+ 1532 4903
+ 5 5021
= 5022 8
= 5021 1
+ 2090 4881
+ 1 5025
+ 1532 4902
+ 5 5027
= 5028 8
= 5027 1
+ 2090 4880
+ 1 5031
+ 1532 4901
+ 5 5033
= 5034 8
spec 3233 2570 3241
refl 5032
law 5037
subst 5035 5031 3756 5036 5038
spec 3233 4880 3241
subst 5030 5032 3757 5039 5040
refl 5026
law 5042
subst 5029 5025 3757 5041 5043
spec 3233 4881 3241
subst 5024 5026 3758 5044 5045
refl 5020
law 5047
subst 5023 5019 3758 5046 5048
spec 3233 4882 3241
subst 5018 5020 3759 5049 5050
refl 5014
law 5052
subst 5017 5013 3759 5051 5053
spec 3233 4883 3241
subst 5012 5014 3760 5054 5055
refl 5008
law 5057
subst 5011 5007 3760 5056 5058
spec 3233 4884 3241
subst 5006 5008 3761 5059 5060
refl 5002
law 5062
subst 5005 5001 3761 5061 5063
spec 3233 4885 3241
subst 5000 5002 3762 5064 5065
refl 4996
law 5067
subst 4999 4995 3762 5066 5068
spec 3233 4886 3241
subst 4994 4996 3763 5069 5070
refl 4990
law 5072
subst 4993 4989 3763 5071 5073
spec 3233 4887 3241
subst 4988 4990 3764 5074 5075
refl 4984
law 5077
subst 4987 4983 3764 5076 5078
spec 3233 4888 3241
subst 4982 4984 3765 5079 5080
refl 4978
law 5082
subst 4981 4977 3765 5081 5083
spec 3233 4889 3241
subst 4976 4978 3766 5084 5085
refl 4972
law 5087
subst 4975 4971 3766 5086 5088
spec 3233 4890 3241
subst 4970 4972 3767 5089 5090
refl 4966
law 5092
subst 4969 4965 3767 5091 5093
spec 3233 4891 3241
subst 4964 4966 3768 5094 5095
refl 4960
law 5097
subst 4963 4959 3768 5096 5098
spec 3233 4892 3241
subst 4958 4960 3769 5099 5100
refl 4954
law 5102
subst 4957 4953 3769 5101 5103
spec 3233 4893 3241
subst 4952 4954 3770 5104 5105
refl 4948
law 5107
subst 4951 4947 3770 5106 5108
spec 3348 4894 3349
subst 4946 4948 4817 5109 5110
refl 4942
law 5112
subst 4945 4941 4817 5111 5113
spec 3348 4895 3349
subst 4940 4942 4818 5114 5115
refl 4936
law 5117
subst 4939 4935 4818 5116 5118
spec 3348 4896 3349
subst 4934 4936 4819 5119 5120
refl 4930
law 5122
subst 4933 4929 4819 5121 5123
spec 3348 4897 3349
subst 4928 4930 4820 5124 5125
refl 4924
law 5127
subst 4927 4923 4820 5126 5128
spec 3348 4898 3349
subst 4922 4924 4821 5129 5130
+ 2090 4661
+ 2090 5132
+ 1532 4682
+ 1532 5134
= 5135 3231
= 5134 1
+ 2090 4660
+ 51 5138
+ 1532 4681
+ 51 5140
= 5141 445
= 5140 1
+ 2090 4659
+ 51 5144
+ 1532 4680
+ 51 5146
= 5147 445
= 5146 1
+ 2090 4658
+ 51 5150
+ 1532 4679
+ 51 5152
= 5153 445
= 5152 1
+ 2090 4657
+ 51 5156
+ 1532 4678
+ 51 5158
= 5159 445
= 5158 1
+ 2090 4656
+ 51 5162
+ 1532 4677
+ 51 5164
= 5165 445
= 5164 1
+ 2090 4655
+ 1 5168
+ 1532 4676
+ 5 5170
= 5171 8
= 5170 1
+ 2090 4654
+ 1 5174
+ 1532 4675
+ 5 5176
= 5177 8
= 5176 1
+ 2090 4653
+ 1 5180
+ 1532 4674
+ 5 5182
= 5183 8
= 5182 1
+ 2090 4652
+ 1 5186
+ 1532 4673
+ 5 5188
= 5189 8
= 5188 1
+ 2090 4651
+ 1 5192
+ 1532 4672
+ 5 5194
= 5195 8
= 5194 1
+ 2090 4650
+ 1 5198
+ 1532 4671
+ 5 5200
= 5201 8
= 5200 1
+ 2090 4649
+ 1 5204
+ 1532 4670
+ 5 5206
= 5207 8
= 5206 1
+ 2090 4648
+ 1 5210
+ 1532 4669
+ 5 5212
= 5213 8
= 5212 1
+ 2090 4647
+ 1 5216
+ 1532 4668
+ 5 5218
= 5219 8
= 5218 1
+ 2090 4646
+ 1 5222
+ 1532 4667
+ 5 5224
= 5225 8
= 5224 1
+ 2090 4645
+ 1 5228
+ 1532 4666
+ 5 5230
= 5231 8
= 5230 1
+ 2090 4644
+ 1 5234
+ 1532 4665
+ 5 5236
= 5237 8
= 5236 1
+ 2090 4643
+ 1 5240
+ 1532 4664
+ 5 5242
= 5243 8
= 5242 1
+ 2090 4642
+ 1 5246
+ 1532 4663
+ 5 5248
= 5249 8
spec 3233 2569 3241
refl 5247
law 5252
subst 5250 5246 4880 5251 5253
spec 3233 4642 3241
subst 5245 5247 4881 5254 5255
refl 5241
law 5257
subst 5244 5240 4881 5256 5258
spec 3233 4643 3241
subst 5239 5241 4882 5259 5260
refl 5235
law 5262
subst 5238 5234 4882 5261 5263
spec 3233 4644 3241
subst 5233 5235 4883 5264 5265
refl 5229
law 5267
subst 5232 5228 4883 5266 5268
spec 3233 4645 3241
subst 5227 5229 4884 5269 5270
refl 5223
law 5272
subst 5226 5222 4884 5271 5273
spec 3233 4646 3241
subst 5221 5223 4885 5274 5275
refl 5217
law 5277
subst 5220 5216 4885 5276 5278
spec 3233 4647 3241
subst 5215 5217 4886 5279 5280
refl 5211
law 5282
subst 5214 5210 4886 5281 5283
spec 3233 4648 3241
subst 5209 5211 4887 5284 5285
refl 5205
law 5287
subst 5208 5204 4887 5286 5288
spec 3233 4649 3241
subst 5203 5205 4888 5289 5290
refl 5199
law 5292
subst 5202 5198 4888 5291 5293
spec 3233 4650 3241
subst 5197 5199 4889 5294 5295
refl 5193
law 5297
subst 5196 5192 4889 5296 5298
spec 3233 4651 3241
subst 5191 5193 4890 5299 5300
refl 5187
law 5302
subst 5190 5186 4890 5301 5303
spec 3233 4652 3241
subst 5185 5187 4891 5304 5305
refl 5181
law 5307
subst 5184 5180 4891 5306 5308
spec 3233 4653 3241
subst 5179 5181 4892 5309 5310
refl 5175
law 5312
subst 5178 5174 4892 5311 5313
spec 3233 4654 3241
subst 5173 5175 4893 5314 5315
refl 5169
law 5317
subst 5172 5168 4893 5316 5318
spec 3233 4655 3241
subst 5167 5169 4894 5319 5320
refl 5163
law 5322
subst 5166 5162 4894 5321 5323
spec 3348 4656 3349
subst 5161 5163 4895 5324 5325
refl 5157
law 5327
subst 5160 5156 4895 5326 5328
spec 3348 4657 3349
subst 5155 5157 4896 5329 5330
refl 5151
law 5332
subst 5154 5150 4896 5331 5333
spec 3348 4658 3349
subst 5149 5151 4897 5334 5335
refl 5145
law 5337
subst 5148 5144 4897 5336 5338
spec 3348 4659 3349
subst 5143 5145 4898 5339 5340
refl 5139
law 5342
subst 5142 5138 4898 5341 5343
spec 3348 4660 3349
subst 5137 5139 4899 5344 5345
refl 5133
law 5347
subst 5136 5132 4899 5346 5348
spec 3690 4661 3696
subst 4879 5133 4900 5349 5350
subst 4879 4900 4821 5131 5351
refl 4875
law 5353
subst 4878 4874 4821 5352 5354
spec 3705 4661 3707
subst 4816 4875 4822 5355 5356
subst 4816 4822 4758 4873 5357
refl 4812
law 5359
subst 4815 4811 4758 5358 5360
spec 3716 4661 3717
subst 4753 4812 4759 5361 5362
subst 4753 4759 4695 4810 5363
refl 4749
law 5365
subst 4752 4748 4695 5364 5366
spec 3726 4661 3727
subst 4690 4749 4696 5367 5368
subst 4690 4696 3778 4747 5369
refl 4686
law 5371
subst 4689 4685 3778 5370 5372
spec 3736 4661 3742
subst 4684 4686 3779 5373 5374
* 2620 2627
+ 3745 5376
* 2620 2633
+ 3748 5378
= 5379 1
+ 2627 5376
+ 2633 5378
= 5382 3734
= 5378 1
+ 1 2567
+ 1 5385
+ 1 5386
+ 1 5387
+ 1 5388
+ 1 5389
+ 1 5390
+ 1 5391
+ 1 5392
+ 1 5393
+ 1 5394
+ 1 5395
+ 51 5396
+ 51 5397
+ 51 5398
+ 51 5399
+ 2627 5400
+ 5 2670
+ 5 5402
+ 5 5403
+ 5 5404
+ 5 5405
+ 5 5406
+ 5 5407
+ 5 5408
+ 5 5409
+ 5 5410
+ 5 5411
+ 5 5412
+ 51 5413
+ 51 5414
+ 51 5415
+ 51 5416
+ 2633 5417
= 5418 1
+ 2626 5400
+ 51 5420
+ 2632 5417
+ 51 5422
= 5423 445
= 5422 1
+ 51 4655
+ 51 5426
+ 51 5427
+ 51 5428
+ 1 5429
+ 51 4676
+ 51 5431
+ 51 5432
+ 51 5433
+ 5 5434
= 5435 1
+ 1 5428
+ 51 5437
+ 5 5433
+ 51 5439
= 5440 445
= 5439 1
+ 1 5427
+ 51 5443
+ 5 5432
+ 51 5445
= 5446 445
= 5445 1
+ 1 5426
+ 51 5449
+ 5 5431
+ 51 5451
= 5452 445
spec 2792 4655 2794
refl 5450
law 5455
subst 5453 5449 4657 5454 5456
spec 2792 5426 2794
subst 5448 5450 4658 5457 5458
refl 5444
law 5460
subst 5447 5443 4658 5459 5461
spec 2792 5427 2794
subst 5442 5444 4659 5462 5463
refl 5438
law 5465
subst 5441 5437 4659 5464 5466
spec 2792 5428 2794
subst 5436 5438 4660 5467 5468
+ 2625 5400
+ 1 5470
+ 2631 5417
+ 5 5472
= 5473 8
= 5472 1
+ 51 4654
+ 51 5476
+ 51 5477
+ 51 5478
+ 1 5479
+ 51 4675
+ 51 5481
+ 51 5482
+ 51 5483
+ 5 5484
= 5485 1
+ 1 5478
+ 51 5487
+ 5 5483
+ 51 5489
= 5490 445
= 5489 1
+ 1 5477
+ 51 5493
+ 5 5482
+ 51 5495
= 5496 445
= 5495 1
+ 1 5476
+ 51 5499
+ 5 5481
+ 51 5501
= 5502 445
spec 2792 4654 2794
refl 5500
law 5505
subst 5503 5499 5426 5504 5506
spec 2792 5476 2794
subst 5498 5500 5427 5507 5508
refl 5494
law 5510
subst 5497 5493 5427 5509 5511
spec 2792 5477 2794
subst 5492 5494 5428 5512 5513
refl 5488
law 5515
subst 5491 5487 5428 5514 5516
spec 2792 5478 2794
subst 5486 5488 5429 5517 5518
+ 2624 5400
+ 1 5520
+ 2630 5417
+ 5 5522
= 5523 8
= 5522 1
+ 51 4653
+ 51 5526
+ 51 5527
+ 51 5528
+ 1 5529
+ 51 4674
+ 51 5531
+ 51 5532
+ 51 5533
+ 5 5534
= 5535 1
+ 1 5528
+ 51 5537
+ 5 5533
+ 51 5539
= 5540 445
= 5539 1
+ 1 5527
+ 51 5543
+ 5 5532
+ 51 5545
= 5546 445
= 5545 1
+ 1 5526
+ 51 5549
+ 5 5531
+ 51 5551
= 5552 445
spec 2792 4653 2794
refl 5550
law 5555
subst 5553 5549 5476 5554 5556
spec 2792 5526 2794
subst 5548 5550 5477 5557 5558
refl 5544
law 5560
subst 5547 5543 5477 5559 5561
spec 2792 5527 2794
subst 5542 5544 5478 5562 5563
refl 5538
law 5565
subst 5541 5537 5478 5564 5566
spec 2792 5528 2794
subst 5536 5538 5479 5567 5568
+ 2561 5400
+ 1 5570
+ 2629 5417
+ 5 5572
= 5573 8
= 5572 1
+ 1 2568
+ 1 5576
+ 1 5577
+ 1 5578
+ 1 5579
+ 1 5580
+ 1 5581
+ 1 5582
+ 1 5583
+ 1 5584
+ 1 5585
+ 1 5586
+ 51 5587
+ 51 5588
+ 51 5589
+ 51 5590
+ 2090 5591
+ 5 2671
+ 5 5593
+ 5 5594
+ 5 5595
+ 5 5596
+ 5 5597
+ 5 5598
+ 5 5599
+ 5 5600
+ 5 5601
+ 5 5602
+ 5 5603
+ 51 5604
+ 51 5605
+ 51 5606
+ 51 5607
+ 1532 5608
= 5609 1
+ 2090 5590
+ 51 5611
+ 1532 5607
+ 51 5613
= 5614 445
= 5613 1
+ 2090 5589
+ 51 5617
+ 1532 5606
+ 51 5619
= 5620 445
= 5619 1
+ 2090 5588
+ 51 5623
+ 1532 5605
+ 51 5625
= 5626 445
= 5625 1
+ 2090 5587
+ 51 5629
+ 1532 5604
+ 51 5631
= 5632 445
= 5631 1
+ 2090 5586
+ 1 5635
+ 1532 5603
+ 5 5637
= 5638 8
= 5637 1
+ 2090 5585
+ 1 5641
+ 1532 5602
+ 5 5643
= 5644 8
= 5643 1
+ 2090 5584
+ 1 5647
+ 1532 5601
+ 5 5649
= 5650 8
= 5649 1
+ 2090 5583
+ 1 5653
+ 1532 5600
+ 5 5655
= 5656 8
= 5655 1
+ 2090 5582
+ 1 5659
+ 1532 5599
+ 5 5661
= 5662 8
= 5661 1
+ 2090 5581
+ 1 5665
+ 1532 5598
+ 5 5667
= 5668 8
= 5667 1
+ 2090 5580
+ 1 5671
+ 1532 5597
+ 5 5673
= 5674 8
= 5673 1
+ 2090 5579
+ 1 5677
+ 1532 5596
+ 5 5679
= 5680 8
= 5679 1
+ 2090 5578
+ 1 5683
+ 1532 5595
+ 5 5685
= 5686 8
= 5685 1
+ 2090 5577
+ 1 5689
+ 1532 5594
+ 5 5691
= 5692 8
= 5691 1
+ 2090 5576
+ 1 5695
+ 1532 5593
+ 5 5697
= 5698 8
spec 3233 2568 3241
refl 5696
law 5701
subst 5699 5695 4642 5700 5702
spec 3233 5576 3241
subst 5694 5696 4643 5703 5704
refl 5690
law 5706
subst 5693 5689 4643 5705 5707
spec 3233 5577 3241
subst 5688 5690 4644 5708 5709
refl 5684
law 5711
subst 5687 5683 4644 5710 5712
spec 3233 5578 3241
subst 5682 5684 4645 5713 5714
refl 5678
law 5716
subst 5681 5677 4645 5715 5717
spec 3233 5579 3241
subst 5676 5678 4646 5718 5719
refl 5672
law 5721
subst 5675 5671 4646 5720 5722
spec 3233 5580 3241
subst 5670 5672 4647 5723 5724
refl 5666
law 5726
subst 5669 5665 4647 5725 5727
spec 3233 5581 3241
subst 5664 5666 4648 5728 5729
refl 5660
law 5731
subst 5663 5659 4648 5730 5732
spec 3233 5582 3241
subst 5658 5660 4649 5733 5734
refl 5654
law 5736
subst 5657 5653 4649 5735 5737
spec 3233 5583 3241
subst 5652 5654 4650 5738 5739
refl 5648
law 5741
subst 5651 5647 4650 5740 5742
spec 3233 5584 3241
subst 5646 5648 4651 5743 5744
refl 5642
law 5746
subst 5645 5641 4651 5745 5747
spec 3233 5585 3241
subst 5640 5642 4652 5748 5749
refl 5636
law 5751
subst 5639 5635 4652 5750 5752
spec 3233 5586 3241
subst 5634 5636 4653 5753 5754
refl 5630
law 5756
subst 5633 5629 4653 5755 5757
spec 3348 5587 3349
subst 5628 5630 5526 5758 5759
refl 5624
law 5761
subst 5627 5623 5526 5760 5762
spec 3348 5588 3349
subst 5622 5624 5527 5763 5764
refl 5618
law 5766
subst 5621 5617 5527 5765 5767
spec 3348 5589 3349
subst 5616 5618 5528 5768 5769
refl 5612
law 5771
subst 5615 5611 5528 5770 5772
spec 3348 5590 3349
subst 5610 5612 5529 5773 5774
+ 2090 5400
+ 2090 5776
+ 1532 5417
+ 1532 5778
= 5779 3231
= 5778 1
+ 2090 5399
+ 51 5782
+ 1532 5416
+ 51 5784
= 5785 445
= 5784 1
+ 2090 5398
+ 51 5788
+ 1532 5415
+ 51 5790
= 5791 445
= 5790 1
+ 2090 5397
+ 51 5794
+ 1532 5414
+ 51 5796
= 5797 445
= 5796 1
+ 2090 5396
+ 51 5800
+ 1532 5413
+ 51 5802
= 5803 445
= 5802 1
+ 2090 5395
+ 1 5806
+ 1532 5412
+ 5 5808
= 5809 8
= 5808 1
+ 2090 5394
+ 1 5812
+ 1532 5411
+ 5 5814
= 5815 8
= 5814 1
+ 2090 5393
+ 1 5818
+ 1532 5410
+ 5 5820
= 5821 8
= 5820 1
+ 2090 5392
+ 1 5824
+ 1532 5409
+ 5 5826
= 5827 8
= 5826 1
+ 2090 5391
+ 1 5830
+ 1532 5408
+ 5 5832
= 5833 8
= 5832 1
+ 2090 5390
+ 1 5836
+ 1532 5407
+ 5 5838
= 5839 8
= 5838 1
+ 2090 5389
+ 1 5842
+ 1532 5406
+ 5 5844
= 5845 8
= 5844 1
+ 2090 5388
+ 1 5848
+ 1532 5405
+ 5 5850
= 5851 8
= 5850 1
+ 2090 5387
+ 1 5854
+ 1532 5404
+ 5 5856
= 5857 8
= 5856 1
+ 2090 5386
+ 1 5860
+ 1532 5403
+ 5 5862
= 5863 8
= 5862 1
+ 2090 5385
+ 1 5866
+ 1532 5402
+ 5 5868
= 5869 8
spec 3233 2567 3241
refl 5867
law 5872
subst 5870 5866 5576 5871 5873
spec 3233 5385 3241
subst 5865 5867 5577 5874 5875
refl 5861
law 5877
subst 5864 5860 5577 5876 5878
spec 3233 5386 3241
subst 5859 5861 5578 5879 5880
refl 5855
law 5882
subst 5858 5854 5578 5881 5883
spec 3233 5387 3241
subst 5853 5855 5579 5884 5885
refl 5849
law 5887
subst 5852 5848 5579 5886 5888
spec 3233 5388 3241
subst 5847 5849 5580 5889 5890
refl 5843
law 5892
subst 5846 5842 5580 5891 5893
spec 3233 5389 3241
subst 5841 5843 5581 5894 5895
refl 5837
law 5897
subst 5840 5836 5581 5896 5898
spec 3233 5390 3241
subst 5835 5837 5582 5899 5900
refl 5831
law 5902
subst 5834 5830 5582 5901 5903
spec 3233 5391 3241
subst 5829 5831 5583 5904 5905
refl 5825
law 5907
subst 5828 5824 5583 5906 5908
spec 3233 5392 3241
subst 5823 5825 5584 5909 5910
refl 5819
law 5912
subst 5822 5818 5584 5911 5913
spec 3233 5393 3241
subst 5817 5819 5585 5914 5915
refl 5813
law 5917
subst 5816 5812 5585 5916 5918
spec 3233 5394 3241
subst 5811 5813 5586 5919 5920
refl 5807
law 5922
subst 5810 5806 5586 5921 5923
spec 3233 5395 3241
subst 5805 5807 5587 5924 5925
refl 5801
law 5927
subst 5804 5800 5587 5926 5928
spec 3348 5396 3349
subst 5799 5801 5588 5929 5930
refl 5795
law 5932
subst 5798 5794 5588 5931 5933
spec 3348 5397 3349
subst 5793 5795 5589 5934 5935
refl 5789
law 5937
subst 5792 5788 5589 5936 5938
spec 3348 5398 3349
subst 5787 5789 5590 5939 5940
refl 5783
law 5942
subst 5786 5782 5590 5941 5943
spec 3348 5399 3349
subst 5781 5783 5591 5944 5945
refl 5777
law 5947
subst 5780 5776 5591 5946 5948
spec 3690 5400 3696
subst 5575 5777 5592 5949 5950
subst 5575 5592 5529 5775 5951
refl 5571
law 5953
subst 5574 5570 5529 5952 5954
spec 3705 5400 3707
subst 5525 5571 5530 5955 5956
subst 5525 5530 5479 5569 5957
refl 5521
law 5959
subst 5524 5520 5479 5958 5960
spec 3716 5400 3717
subst 5475 5521 5480 5961 5962
subst 5475 5480 5429 5519 5963
refl 5471
law 5965
subst 5474 5470 5429 5964 5966
spec 3726 5400 3727
subst 5425 5471 5430 5967 5968
subst 5425 5430 4660 5469 5969
refl 5421
law 5971
subst 5424 5420 4660 5970 5972
spec 3736 5400 3742
subst 5419 5421 4661 5973 5974
* 2619 2627
+ 3745 5976
* 2619 2633
+ 3748 5978
= 5979 1
+ 2627 5976
+ 2633 5978
= 5982 3734
= 5978 1
+ 1 2565
+ 1 5985
+ 1 5986
+ 1 5987
+ 1 5988
+ 1 5989
+ 1 5990
+ 1 5991
+ 1 5992
+ 51 5993
+ 51 5994
+ 51 5995
+ 2627 5996
+ 5 2668
+ 5 5998
+ 5 5999
+ 5 6000
+ 5 6001
+ 5 6002
+ 5 6003
+ 5 6004
+ 5 6005
+ 51 6006
+ 51 6007
+ 51 6008
+ 2633 6009
= 6010 1
+ 2626 5996
+ 51 6012
+ 2632 6009
+ 51 6014
= 6015 445
= 6014 1
+ 51 5395
+ 51 6018
+ 51 6019
+ 1 6020
+ 51 5412
+ 51 6022
+ 51 6023
+ 5 6024
= 6025 1
+ 1 6019
+ 51 6027
+ 5 6023
+ 51 6029
= 6030 445
= 6029 1
+ 1 6018
+ 51 6033
+ 5 6022
+ 51 6035
= 6036 445
spec 2792 5395 2794
refl 6034
law 6039
subst 6037 6033 5397 6038 6040
spec 2792 6018 2794
subst 6032 6034 5398 6041 6042
refl 6028
law 6044
subst 6031 6027 5398 6043 6045
spec 2792 6019 2794
subst 6026 6028 5399 6046 6047
+ 2625 5996
+ 1 6049
+ 2631 6009
+ 5 6051
= 6052 8
= 6051 1
+ 51 5394
+ 51 6055
+ 51 6056
+ 1 6057
+ 51 5411
+ 51 6059
+ 51 6060
+ 5 6061
= 6062 1
+ 1 6056
+ 51 6064
+ 5 6060
+ 51 6066
= 6067 445
= 6066 1
+ 1 6055
+ 51 6070
+ 5 6059
+ 51 6072
= 6073 445
spec 2792 5394 2794
refl 6071
law 6076
subst 6074 6070 6018 6075 6077
spec 2792 6055 2794
subst 6069 6071 6019 6078 6079
refl 6065
law 6081
subst 6068 6064 6019 6080 6082
spec 2792 6056 2794
subst 6063 6065 6020 6083 6084
+ 2624 5996
+ 1 6086
+ 2630 6009
+ 5 6088
= 6089 8
= 6088 1
+ 51 5393
+ 51 6092
+ 51 6093
+ 1 6094
+ 51 5410
+ 51 6096
+ 51 6097
+ 5 6098
= 6099 1
+ 1 6093
+ 51 6101
+ 5 6097
+ 51 6103
= 6104 445
= 6103 1
+ 1 6092
+ 51 6107
+ 5 6096
+ 51 6109
= 6110 445
spec 2792 5393 2794
refl 6108
law 6113
subst 6111 6107 6055 6112 6114
spec 2792 6092 2794
subst 6106 6108 6056 6115 6116
refl 6102
law 6118
subst 6105 6101 6056 6117 6119
spec 2792 6093 2794
subst 6100 6102 6057 6120 6121
+ 2561 5996
+ 1 6123
+ 2629 6009
+ 5 6125
= 6126 8
= 6125 1
+ 1 2566
+ 1 6129
+ 1 6130
+ 1 6131
+ 1 6132
+ 1 6133
+ 1 6134
+ 1 6135
+ 1 6136
+ 51 6137
+ 51 6138
+ 51 6139
+ 2090 6140
+ 5 2669
+ 5 6142
+ 5 6143
+ 5 6144
+ 5 6145
+ 5 6146
+ 5 6147
+ 5 6148
+ 5 6149
+ 51 6150
+ 51 6151
+ 51 6152
+ 1532 6153
= 6154 1
+ 2090 6139
+ 51 6156
+ 1532 6152
+ 51 6158
= 6159 445
= 6158 1
+ 2090 6138
+ 51 6162
+ 1532 6151
+ 51 6164
= 6165 445
= 6164 1
+ 2090 6137
+ 51 6168
+ 1532 6150
+ 51 6170
= 6171 445
= 6170 1
+ 2090 6136
+ 1 6174
+ 1532 6149
+ 5 6176
= 6177 8
= 6176 1
+ 2090 6135
+ 1 6180
+ 1532 6148
+ 5 6182
= 6183 8
= 6182 1
+ 2090 6134
+ 1 6186
+ 1532 6147
+ 5 6188
= 6189 8
= 6188 1
+ 2090 6133
+ 1 6192
+ 1532 6146
+ 5 6194
= 6195 8
= 6194 1
+ 2090 6132
+ 1 6198
+ 1532 6145
+ 5 6200
= 6201 8
= 6200 1
+ 2090 6131
+ 1 6204
+ 1532 6144
+ 5 6206
= 6207 8
= 6206 1
+ 2090 6130
+ 1 6210
+ 1532 6143
+ 5 6212
= 6213 8
= 6212 1
+ 2090 6129
+ 1 6216
+ 1532 6142
+ 5 6218
= 6219 8
spec 3233 2566 3241
refl 6217
law 6222
subst 6220 6216 5385 6221 6223
spec 3233 6129 3241
subst 6215 6217 5386 6224 6225
refl 6211
law 6227
subst 6214 6210 5386 6226 6228
spec 3233 6130 3241
subst 6209 6211 5387 6229 6230
refl 6205
law 6232
subst 6208 6204 5387 6231 6233
spec 3233 6131 3241
subst 6203 6205 5388 6234 6235
refl 6199
law 6237
subst 6202 6198 5388 6236 6238
spec 3233 6132 3241
subst 6197 6199 5389 6239 6240
refl 6193
law 6242
subst 6196 6192 5389 6241 6243
spec 3233 6133 3241
subst 6191 6193 5390 6244 6245
refl 6187
law 6247
subst 6190 6186 5390 6246 6248
spec 3233 6134 3241
subst 6185 6187 5391 6249 6250
refl 6181
law 6252
subst 6184 6180 5391 6251 6253
spec 3233 6135 3241
subst 6179 6181 5392 6254 6255
refl 6175
law 6257
subst 6178 6174 5392 6256 6258
spec 3233 6136 3241
subst 6173 6175 5393 6259 6260
refl 6169
law 6262
subst 6172 6168 5393 6261 6263
spec 3348 6137 3349
subst 6167 6169 6092 6264 6265
refl 6163
law 6267
subst 6166 6162 6092 6266 6268
spec 3348 6138 3349
subst 6161 6163 6093 6269 6270
refl 6157
law 6272
subst 6160 6156 6093 6271 6273
spec 3348 6139 3349
subst 6155 6157 6094 6274 6275
+ 2090 5996
+ 2090 6277
+ 1532 6009
+ 1532 6279
= 6280 3231
= 6279 1
+ 2090 5995
+ 51 6283
+ 1532 6008
+ 51 6285
= 6286 445
= 6285 1
+ 2090 5994
+ 51 6289
+ 1532 6007
+ 51 6291
= 6292 445
= 6291 1
+ 2090 5993
+ 51 6295
+ 1532 6006
+ 51 6297
= 6298 445
= 6297 1
+ 2090 5992
+ 1 6301
+ 1532 6005
+ 5 6303
= 6304 8
= 6303 1
+ 2090 5991
+ 1 6307
+ 1532 6004
+ 5 6309
= 6310 8
= 6309 1
+ 2090 5990
+ 1 6313
+ 1532 6003
+ 5 6315
= 6316 8
= 6315 1
+ 2090 5989
+ 1 6319
+ 1532 6002
+ 5 6321
= 6322 8
= 6321 1
+ 2090 5988
+ 1 6325
+ 1532 6001
+ 5 6327
= 6328 8
= 6327 1
+ 2090 5987
+ 1 6331
+ 1532 6000
+ 5 6333
= 6334 8
= 6333 1
+ 2090 5986
+ 1 6337
+ 1532 5999
+ 5 6339
= 6340 8
= 6339 1
+ 2090 5985
+ 1 6343
+ 1532 5998
+ 5 6345
= 6346 8
spec 3233 2565 3241
refl 6344
law 6349
subst 6347 6343 6129 6348 6350
spec 3233 5985 3241
subst 6342 6344 6130 6351 6352
refl 6338
law 6354
subst 6341 6337 6130 6353 6355
spec 3233 5986 3241
subst 6336 6338 6131 6356 6357
refl 6332
law 6359
subst 6335 6331 6131 6358 6360
spec 3233 5987 3241
subst 6330 6332 6132 6361 6362
refl 6326
law 6364
subst 6329 6325 6132 6363 6365
spec 3233 5988 3241
subst 6324 6326 6133 6366 6367
refl 6320
law 6369
subst 6323 6319 6133 6368 6370
spec 3233 5989 3241
subst 6318 6320 6134 6371 6372
refl 6314
law 6374
subst 6317 6313 6134 6373 6375
spec 3233 5990 3241
subst 6312 6314 6135 6376 6377
refl 6308
law 6379
subst 6311 6307 6135 6378 6380
spec 3233 5991 3241
subst 6306 6308 6136 6381 6382
refl 6302
law 6384
subst 6305 6301 6136 6383 6385
spec 3233 5992 3241
subst 6300 6302 6137 6386 6387
refl 6296
law 6389
subst 6299 6295 6137 6388 6390
spec 3348 5993 3349
subst 6294 6296 6138 6391 6392
refl 6290
law 6394
subst 6293 6289 6138 6393 6395
spec 3348 5994 3349
subst 6288 6290 6139 6396 6397
refl 6284
law 6399
subst 6287 6283 6139 6398 6400
spec 3348 5995 3349
subst 6282 6284 6140 6401 6402
refl 6278
law 6404
subst 6281 6277 6140 6403 6405
spec 3690 5996 3696
subst 6128 6278 6141 6406 6407
subst 6128 6141 6094 6276 6408
refl 6124
law 6410
subst 6127 6123 6094 6409 6411
spec 3705 5996 3707
subst 6091 6124 6095 6412 6413
subst 6091 6095 6057 6122 6414
refl 6087
law 6416
subst 6090 6086 6057 6415 6417
spec 3716 5996 3717
subst 6054 6087 6058 6418 6419
subst 6054 6058 6020 6085 6420
refl 6050
law 6422
subst 6053 6049 6020 6421 6423
spec 3726 5996 3727
subst 6017 6050 6021 6424 6425
subst 6017 6021 5399 6048 6426
refl 6013
law 6428
subst 6016 6012 5399 6427 6429
spec 3736 5996 3742
subst 6011 6013 5400 6430 6431
* 2618 2627
+ 3745 6433
* 2618 2633
+ 3748 6435
= 6436 1
+ 2627 6433
+ 2633 6435
= 6439 3734
= 6435 1
+ 1 2563
+ 1 6442
+ 1 6443
+ 1 6444
+ 1 6445
+ 1 6446
+ 51 6447
+ 51 6448
+ 2627 6449
+ 5 2666
+ 5 6451
+ 5 6452
+ 5 6453
+ 5 6454
+ 5 6455
+ 51 6456
+ 51 6457
+ 2633 6458
= 6459 1
+ 2626 6449
+ 51 6461
+ 2632 6458
+ 51 6463
= 6464 445
= 6463 1
+ 51 5992
+ 51 6467
+ 1 6468
+ 51 6005
+ 51 6470
+ 5 6471
= 6472 1
+ 1 6467
+ 51 6474
+ 5 6470
+ 51 6476
= 6477 445
spec 2792 5992 2794
refl 6475
law 6480
subst 6478 6474 5994 6479 6481
spec 2792 6467 2794
subst 6473 6475 5995 6482 6483
+ 2625 6449
+ 1 6485
+ 2631 6458
+ 5 6487
= 6488 8
= 6487 1
+ 51 5991
+ 51 6491
+ 1 6492
+ 51 6004
+ 51 6494
+ 5 6495
= 6496 1
+ 1 6491
+ 51 6498
+ 5 6494
+ 51 6500
= 6501 445
spec 2792 5991 2794
refl 6499
law 6504
subst 6502 6498 6467 6503 6505
spec 2792 6491 2794
subst 6497 6499 6468 6506 6507
+ 2624 6449
+ 1 6509
+ 2630 6458
+ 5 6511
= 6512 8
= 6511 1
+ 51 5990
+ 51 6515
+ 1 6516
+ 51 6003
+ 51 6518
+ 5 6519
= 6520 1
+ 1 6515
+ 51 6522
+ 5 6518
+ 51 6524
= 6525 445
spec 2792 5990 2794
refl 6523
law 6528
subst 6526 6522 6491 6527 6529
spec 2792 6515 2794
subst 6521 6523 6492 6530 6531
+ 2561 6449
+ 1 6533
+ 2629 6458
+ 5 6535
= 6536 8
= 6535 1
+ 1 2564
+ 1 6539
+ 1 6540
+ 1 6541
+ 1 6542
+ 1 6543
+ 51 6544
+ 51 6545
+ 2090 6546
+ 5 2667
+ 5 6548
+ 5 6549
+ 5 6550
+ 5 6551
+ 5 6552
+ 51 6553
+ 51 6554
+ 1532 6555
= 6556 1
+ 2090 6545
+ 51 6558
+ 1532 6554
+ 51 6560
= 6561 445
= 6560 1
+ 2090 6544
+ 51 6564
+ 1532 6553
+ 51 6566
= 6567 445
= 6566 1
+ 2090 6543
+ 1 6570
+ 1532 6552
+ 5 6572
= 6573 8
= 6572 1
+ 2090 6542
+ 1 6576
+ 1532 6551
+ 5 6578
= 6579 8
= 6578 1
+ 2090 6541
+ 1 6582
+ 1532 6550
+ 5 6584
= 6585 8
= 6584 1
+ 2090 6540
+ 1 6588
+ 1532 6549
+ 5 6590
= 6591 8
= 6590 1
+ 2090 6539
+ 1 6594
+ 1532 6548
+ 5 6596
= 6597 8
spec 3233 2564 3241
refl 6595
law 6600
subst 6598 6594 5985 6599 6601
spec 3233 6539 3241
subst 6593 6595 5986 6602 6603
refl 6589
law 6605
subst 6592 6588 5986 6604 6606
spec 3233 6540 3241
subst 6587 6589 5987 6607 6608
refl 6583
law 6610
subst 6586 6582 5987 6609 6611
spec 3233 6541 3241
subst 6581 6583 5988 6612 6613
refl 6577
law 6615
subst 6580 6576 5988 6614 6616
spec 3233 6542 3241
subst 6575 6577 5989 6617 6618
refl 6571
law 6620
subst 6574 6570 5989 6619 6621
spec 3233 6543 3241
subst 6569 6571 5990 6622 6623
refl 6565
law 6625
subst 6568 6564 5990 6624 6626
spec 3348 6544 3349
subst 6563 6565 6515 6627 6628
refl 6559
law 6630
subst 6562 6558 6515 6629 6631
spec 3348 6545 3349
subst 6557 6559 6516 6632 6633
+ 2090 6449
+ 2090 6635
+ 1532 6458
+ 1532 6637
= 6638 3231
= 6637 1
+ 2090 6448
+ 51 6641
+ 1532 6457
+ 51 6643
= 6644 445
= 6643 1
+ 2090 6447
+ 51 6647
+ 1532 6456
+ 51 6649
= 6650 445
= 6649 1
+ 2090 6446
+ 1 6653
+ 1532 6455
+ 5 6655
= 6656 8
= 6655 1
+ 2090 6445
+ 1 6659
+ 1532 6454
+ 5 6661
= 6662 8
= 6661 1
+ 2090 6444
+ 1 6665
+ 1532 6453
+ 5 6667
= 6668 8
= 6667 1
+ 2090 6443
+ 1 6671
+ 1532 6452
+ 5 6673
= 6674 8
= 6673 1
+ 2090 6442
+ 1 6677
+ 1532 6451
+ 5 6679
= 6680 8
spec 3233 2563 3241
refl 6678
law 6683
subst 6681 6677 6539 6682 6684
spec 3233 6442 3241
subst 6676 6678 6540 6685 6686
refl 6672
law 6688
subst 6675 6671 6540 6687 6689
spec 3233 6443 3241
subst 6670 6672 6541 6690 6691
refl 6666
law 6693
subst 6669 6665 6541 6692 6694
spec 3233 6444 3241
subst 6664 6666 6542 6695 6696
refl 6660
law 6698
subst 6663 6659 6542 6697 6699
spec 3233 6445 3241
subst 6658 6660 6543 6700 6701
refl 6654
law 6703
subst 6657 6653 6543 6702 6704
spec 3233 6446 3241
subst 6652 6654 6544 6705 6706
refl 6648
law 6708
subst 6651 6647 6544 6707 6709
spec 3348 6447 3349
subst 6646 6648 6545 6710 6711
refl 6642
law 6713
subst 6645 6641 6545 6712 6714
spec 3348 6448 3349
subst 6640 6642 6546 6715 6716
refl 6636
law 6718
subst 6639 6635 6546 6717 6719
spec 3690 6449 3696
subst 6538 6636 6547 6720 6721
subst 6538 6547 6516 6634 6722
refl 6534
law 6724
subst 6537 6533 6516 6723 6725
spec 3705 6449 3707
subst 6514 6534 6517 6726 6727
subst 6514 6517 6492 6532 6728
refl 6510
law 6730
subst 6513 6509 6492 6729 6731
spec 3716 6449 3717
subst 6490 6510 6493 6732 6733
subst 6490 6493 6468 6508 6734
refl 6486
law 6736
subst 6489 6485 6468 6735 6737
spec 3726 6449 3727
subst 6466 6486 6469 6738 6739
subst 6466 6469 5995 6484 6740
refl 6462
law 6742
subst 6465 6461 5995 6741 6743
spec 3736 6449 3742
subst 6460 6462 5996 6744 6745
* 2617 2627
+ 3745 6747
* 2617 2633
+ 3748 6749
= 6750 1
+ 2627 6747
+ 2633 6749
= 6753 3734
= 6749 1
+ 2627 2627
+ 2633 2633
= 6757 1
+ 2626 2627
+ 51 6759
+ 2632 2633
+ 51 6761
= 6762 445
= 6761 1
+ 51 6446
+ 1 6765
spec 2792 6446 2794
+ 2625 2627
+ 1 6768
+ 2631 2633
+ 5 6770
= 6771 8
= 6770 1
+ 51 6445
+ 1 6774
spec 2792 6445 2794
+ 2624 2627
+ 1 6777
+ 2630 2633
+ 5 6779
= 6780 8
= 6779 1
+ 51 6444
+ 1 6783
spec 2792 6444 2794
+ 2561 2627
+ 1 6786
+ 2629 2633
+ 5 6788
= 6789 8
= 6788 1
+ 1 2562
+ 1 6792
+ 1 6793
+ 51 6794
+ 2090 6795
+ 5 2665
+ 5 6797
+ 5 6798
+ 51 6799
+ 1532 6800
= 6801 1
+ 2090 6794
+ 51 6803
+ 1532 6799
+ 51 6805
= 6806 445
= 6805 1
+ 2090 6793
+ 1 6809
+ 1532 6798
+ 5 6811
= 6812 8
= 6811 1
+ 2090 6792
+ 1 6815
+ 1532 6797
+ 5 6817
= 6818 8
spec 3233 2562 3241
refl 6816
law 6821
subst 6819 6815 6442 6820 6822
spec 3233 6792 3241
subst 6814 6816 6443 6823 6824
refl 6810
law 6826
subst 6813 6809 6443 6825 6827
spec 3233 6793 3241
subst 6808 6810 6444 6828 6829
refl 6804
law 6831
subst 6807 6803 6444 6830 6832
spec 3348 6794 3349
subst 6802 6804 6783 6833 6834
+ 2090 2627
+ 2090 6836
+ 1532 2633
+ 1532 6838
= 6839 3231
= 6838 1
+ 2090 2626
+ 51 6842
+ 1532 2632
+ 51 6844
= 6845 445
= 6844 1
+ 2090 2625
+ 1 6848
+ 1532 2631
+ 5 6850
= 6851 8
= 6850 1
+ 2090 2624
+ 1 6854
+ 1532 2630
+ 5 6856
= 6857 8
spec 3233 2561 3241
refl 6855
law 6860
subst 6858 6854 6792 6859 6861
spec 3233 2624 3241
subst 6853 6855 6793 6862 6863
refl 6849
law 6865
subst 6852 6848 6793 6864 6866
spec 3233 2625 3241
subst 6847 6849 6794 6867 6868
refl 6843
law 6870
subst 6846 6842 6794 6869 6871
spec 3348 2626 3349
subst 6841 6843 6795 6872 6873
refl 6837
law 6875
subst 6840 6836 6795 6874 6876
spec 3690 2627 3696
subst 6791 6837 6796 6877 6878
subst 6791 6796 6783 6835 6879
refl 6787
law 6881
subst 6790 6786 6783 6880 6882
spec 3705 2627 3707
subst 6782 6787 6784 6883 6884
subst 6782 6784 6774 6785 6885
refl 6778
law 6887
subst 6781 6777 6774 6886 6888
spec 3716 2627 3717
subst 6773 6778 6775 6889 6890
subst 6773 6775 6765 6776 6891
refl 6769
law 6893
subst 6772 6768 6765 6892 6894
spec 3726 2627 3727
subst 6764 6769 6766 6895 6896
subst 6764 6766 6448 6767 6897
refl 6760
law 6899
subst 6763 6759 6448 6898 6900
spec 3736 2627 3742
subst 6758 6760 6449 6901 6902
+ 3745 3745
+ 3748 3748
= 6905 1
+ 2627 3745
+ 2633 3748
= 6908 3734
= 3748 1
* 51 51
* 51 2626
+ 6911 6912
* 51 2632
+ 6911 6914
= 6915 1
+ 51 6912
+ 51 6914
= 6918 445
= 6914 1
* 51 2625
+ 55 6921
* 51 2631
+ 373 6923
= 6924 1
+ 1 6921
+ 5 6923
= 6927 8
= 6923 1
* 51 2624
+ 55 6930
* 51 2630
+ 373 6932
= 6933 1
+ 1 6930
+ 5 6932
= 6936 8
= 6932 1
* 51 2561
+ 55 6939
* 51 2629
+ 373 6941
= 6942 1
+ 1 6939
+ 5 6941
= 6945 8
= 6941 1
* 51 2090
+ 6948 6948
* 51 1532
+ 6950 6950
= 6951 1
+ 2090 6948
+ 1532 6950
= 6954 3231
spec 56 2090 2416
refl 6953
law 6957
subst 6955 6948 2090 6956 6958
+ 1 6950
= 6951 6960
refl 6949
law 6962
subst 6961 6948 2090 6956 6963
subst 6952 6953 2561 6959 6964
* 51 3231
+ 6950 55
= 6966 6967
* 51 8
+ 373 55
= 6969 6970
all 6971
spec 74 51 2416
spec 6972 2090 6973
spec 6968 2090 6974
subst 6947 6949 2561 6965 6975
refl 6944
law 6977
subst 6946 6939 2561 6976 6978
+ 1 6941
= 6942 6980
spec 56 1 2416
refl 6940
law 6983
subst 6981 55 1 6982 6984
subst 6943 6944 2624 6979 6985
spec 6972 1 6973
spec 6971 2561 6987
subst 6938 6940 2624 6986 6988
refl 6935
law 6990
subst 6937 6930 2624 6989 6991
+ 1 6932
= 6933 6993
refl 6931
law 6995
subst 6994 55 1 6982 6996
subst 6934 6935 2625 6992 6997
spec 6971 2624 6987
subst 6929 6931 2625 6998 6999
refl 6926
law 7001
subst 6928 6921 2625 7000 7002
+ 1 6923
= 6924 7004
refl 6922
law 7006
subst 7005 55 1 6982 7007
subst 6925 6926 2626 7003 7008
spec 6971 2625 6987
subst 6920 6922 2626 7009 7010
refl 6917
law 7012
subst 6919 6912 2626 7011 7013
+ 1 6914
= 6915 7015
spec 56 51 2416
refl 6913
law 7018
subst 7016 6911 51 7017 7019
subst 6916 6917 2627 7014 7020
* 51 445
+ 6911 55
= 7022 7023
spec 6972 51 6973
spec 7024 2626 7025
subst 6910 6913 2627 7021 7026
refl 6907
law 7028
subst 6909 3745 2627 7027 7029
+ 1 3748
= 6905 7031
refl 6904
law 7033
subst 7032 3745 2627 7027 7034
subst 6906 6907 6756 7030 7035
* 2617 1
+ 55 55
= 7037 7038
* 3737 1
+ 55 59
= 7040 7041
all 7042
spec 80 51 2416
spec 7043 51 7044
spec 7039 2627 7045
subst 6755 6904 6756 7036 7046
subst 6755 6756 6449 6903 7047
refl 6752
law 7049
subst 6754 6747 6449 7048 7050
+ 1 6749
= 6750 7052
refl 6748
law 7054
subst 7053 3745 2627 7027 7055
subst 6751 6752 6450 7051 7056
* 2618 1
+ 55 7037
= 7058 7059
spec 7043 2617 7044
spec 7060 2627 7061
subst 6441 6748 6450 7057 7062
subst 6441 6450 5996 6746 7063
refl 6438
law 7065
subst 6440 6433 5996 7064 7066
+ 1 6435
= 6436 7068
refl 6434
law 7070
subst 7069 3745 2627 7027 7071
subst 6437 6438 5997 7067 7072
* 2619 1
+ 55 7058
= 7074 7075
spec 7043 2618 7044
spec 7076 2627 7077
subst 5984 6434 5997 7073 7078
subst 5984 5997 5400 6432 7079
refl 5981
law 7081
subst 5983 5976 5400 7080 7082
+ 1 5978
= 5979 7084
refl 5977
law 7086
subst 7085 3745 2627 7027 7087
subst 5980 5981 5401 7083 7088
* 2620 1
+ 55 7074
= 7090 7091
spec 7043 2619 7044
spec 7092 2627 7093
subst 5384 5977 5401 7089 7094
subst 5384 5401 4661 5975 7095
refl 5381
law 7097
subst 5383 5376 4661 7096 7098
+ 1 5378
= 5379 7100
refl 5377
law 7102
subst 7101 3745 2627 7027 7103
subst 5380 5381 4662 7099 7104
* 2621 1
+ 55 7090
= 7106 7107
spec 7043 2620 7044
spec 7108 2627 7109
subst 4641 5377 4662 7105 7110
subst 4641 4662 3779 5375 7111
refl 4638
law 7113
subst 4640 4633 3779 7112 7114
+ 1 4635
= 4636 7116
refl 4634
law 7118
subst 7117 3745 2627 7027 7119
subst 4637 4638 3780 7115 7120
* 2622 1
+ 55 7106
= 7122 7123
spec 7043 2621 7044
spec 7124 2627 7125
subst 3755 4634 3780 7121 7126
subst 3755 3780 2663 4632 7127
refl 3752
law 7129
subst 3754 3746 2663 7128 7130
+ 1 3749
= 3750 7132
refl 3747
law 7134
subst 7133 3745 2627 7027 7135
subst 3751 3752 2664 7131 7136
* 2623 1
+ 55 7122
= 7138 7139
spec 7043 2622 7044
spec 7140 2627 7141
subst 2635 3747 2664 7137 7142
subst 2635 2664 2607 3744 7143
* 2623 2526
* 2623 2532
= 7146 7138
= 2532 1
+ 51 1187
* 7149 445
+ 5 5
+ 51 7151
* 7152 3737
= 7153 1
+ 445 2625
spec 3740 1 3741
spec 3739 2625 7156
* 1187 445
+ 7022 7158
* 51 3737
* 7151 3737
+ 7160 7161
= 7162 1
+ 445 7158
+ 3737 7161
= 7165 3738
= 7161 1
+ 1 2090
+ 7168 7168
+ 5 1532
+ 7170 7170
= 7171 1
+ 2090 7168
+ 1 7173
+ 1532 7170
+ 5 7175
= 7176 8
spec 3233 2090 3241
refl 7174
law 7179
subst 7177 7173 2624 7178 7180
+ 7170 1
= 7182 3232
spec 22 2090 3706
spec 7183 7168 7184
subst 7172 7174 2625 7181 7185
* 1 445
+ 7187 7187
* 5 3737
+ 7189 7189
= 7190 1
+ 7168 7187
+ 7170 7189
= 7193 7182
= 7189 1
+ 52 2090
* 5 51
+ 7197 1532
+ 1 1532
= 7198 7199
spec 53 1 2416
refl 7196
law 7202
subst 7200 52 1 7201 7203
* 5 445
+ 7197 59
= 7205 7206
spec 74 1 2416
spec 73 51 7208
spec 7207 1 7209
subst 7195 7196 7168 7204 7210
refl 7192
law 7212
subst 7194 7187 7168 7211 7213
+ 1 7189
= 7190 7215
refl 7188
law 7217
subst 7216 7187 7168 7211 7218
subst 7191 7192 7169 7214 7219
* 7151 1
+ 59 59
= 7221 7222
spec 80 1 2416
spec 79 1 7224
spec 7223 445 7225
subst 7167 7188 7169 7220 7226
subst 7167 7169 2625 7186 7227
refl 7164
law 7229
subst 7166 7158 2625 7228 7230
+ 1 7161
= 7162 7232
= 7160 1
+ 6911 373
= 7235 1
+ 51 55
+ 51 373
= 7238 445
refl 7237
law 7240
subst 7239 55 1 6982 7241
+ 1 373
= 7235 7243
refl 7023
law 7245
subst 7244 6911 51 7017 7246
subst 7236 7237 445 7242 7247
spec 7024 1 7025
subst 7234 7023 445 7248 7249
refl 7159
law 7251
subst 7233 7022 445 7250 7252
subst 7163 7164 7155 7231 7253
* 7152 1
+ 55 7221
= 7255 7256
spec 7043 1187 7044
spec 7257 445 7258
subst 7154 7159 7155 7254 7259
subst 7154 7155 2627 7157 7260
* 7149 2525
* 7152 2531
= 7263 7255
spec 15 1 2416
spec 14 51 7265
refl 7262
law 7267
subst 7264 2525 445 7266 7268
* 1 2531
= 2532 7270
= 1448 1
+ 1187 51
+ 7151 51
= 7274 1
+ 1 445
spec 2792 1 2794
+ 1 2525
+ 5 2531
= 7279 8
refl 7278
law 7281
subst 7280 2525 445 7266 7282
+ 7151 1
+ 5 8
= 7284 7285
spec 22 1 3706
spec 7286 51 7287
subst 7275 7278 7276 7283 7288
subst 7275 7276 7149 7277 7289
= 1448 2525
= 1447 1
* 2617 5
= 7293 1
+ 373 373
= 7295 1
+ 1 55
+ 5 373
= 7298 8
refl 7297
law 7300
subst 7299 55 1 6982 7301
= 7295 7243
refl 7038
law 7304
subst 7303 55 1 6982 7305
subst 7296 7297 1187 7302 7306
spec 7039 1 7045
subst 7294 7038 1187 7307 7308
= 1447 64
= 1 2617
= 2617 1
+ 51 0
s 7313
= 7314 208
add0 51
law 7316
refl 7314
law 7318
subst 7315 7313 51 7317 7319
addS 51 0
law 7321
subst 7312 7314 371 7320 7322
refl 2617
law 7324
subst 7311 2617 371 7323 7325
refl 1170
law 7327
subst 7310 371 2617 7326 7328
subst 7292 7037 1187 7309 7329
refl 1462
law 7331
subst 7291 1170 1187 7330 7332
subst 7272 7273 7149 7290 7333
refl 2526
law 7335
subst 7271 1462 7149 7334 7336
subst 7148 7262 7150 7269 7337
subst 7148 7150 2627 7261 7338
refl 7145
law 7340
subst 7147 2526 2627 7339 7341
* 1 2532
= 2612 7343
= 2609 1
* 2619 2617
= 7346 1
+ 2617 2621
+ 2617 1
+ 51 445
= 7349 7350
spec 3740 51 3741
spec 7351 2621 7352
* 51 2617
* 2618 2617
+ 7354 7355
= 7356 1
+ 2617 7355
= 7358 7349
= 7355 1
+ 2617 2619
spec 7351 2619 7352
* 2617 2617
+ 7354 7363
= 7364 1
+ 2617 7363
= 7366 7349
= 7363 1
+ 2617 2617
spec 7351 2617 7352
+ 7354 7354
= 7371 1
+ 2617 7354
= 7373 7349
= 7354 1
+ 6911 6911
= 7376 1
+ 51 6911
= 7378 445
refl 7378
law 7380
subst 7379 6911 51 7017 7381
+ 1 6911
= 7376 7383
refl 7376
law 7385
subst 7384 6911 51 7017 7386
subst 7377 7378 2617 7382 7387
spec 7024 51 7025
subst 7375 7376 2617 7388 7389
refl 7373
law 7391
subst 7374 7354 2617 7390 7392
+ 1 7354
= 7371 7394
refl 7371
law 7396
subst 7395 7354 2617 7390 7397
subst 7372 7373 7369 7393 7398
spec 7039 2617 7045
subst 7368 7371 7369 7399 7400
subst 7368 7369 2619 7370 7401
refl 7366
law 7403
subst 7367 7363 2619 7402 7404
+ 1 7363
= 7364 7406
refl 7364
law 7408
subst 7407 7354 2617 7390 7409
subst 7365 7366 7361 7405 7410
spec 7060 2617 7061
subst 7360 7364 7361 7411 7412
subst 7360 7361 2621 7362 7413
refl 7358
law 7415
subst 7359 7355 2621 7414 7416
+ 1 7355
= 7356 7418
refl 7356
law 7420
subst 7419 7354 2617 7390 7421
subst 7357 7358 7348 7417 7422
spec 7076 2617 7077
subst 7347 7356 7348 7423 7424
subst 7347 7348 2623 7353 7425
* 2619 371
= 7427 7074
refl 7427
law 7429
subst 7428 371 2617 7326 7430
* 1 371
= 2609 7432
= 2080 1
+ 2618 51
= 7435 1
+ 2617 51
+ 51 7437
= 7438 445
spec 7351 51 7352
refl 7438
law 7441
subst 7439 7437 2618 7440 7442
+ 2618 1
+ 51 7349
= 7444 7445
spec 3740 2617 3741
spec 7446 51 7447
subst 7436 7438 2619 7443 7448
s 2618
= 1 7435
+ 2618 0
s 7452
= 7453 208
add0 2618
law 7455
refl 7453
law 7457
subst 7454 7452 2618 7456 7458
addS 2618 0
law 7460
subst 7436 7453 7450 7459 7461
refl 7435
law 7463
subst 7451 7435 7450 7462 7464
= 2080 208
= 2079 1
s 2617
= 1 7437
= 7437 1
+ 2617 0
s 7471
= 7472 208
add0 2617
law 7474
refl 7472
law 7476
subst 7473 7471 2617 7475 7477
addS 2617 0
law 7479
subst 7470 7472 7468 7478 7480
refl 7437
law 7482
subst 7469 7437 7468 7481 7483
= 2079 208
refl 2079
law 7486
subst 7485 371 2617 7326 7487
subst 7467 7468 7437 7484 7488
subst 7467 7437 2618 7440 7489
refl 2080
law 7491
subst 7466 2079 2618 7490 7492
subst 7434 7450 7435 7465 7493
subst 7434 7435 2619 7449 7494
refl 2609
law 7496
subst 7433 2080 2619 7495 7497
subst 7345 7427 7346 7431 7498
subst 7345 7346 2623 7426 7499
refl 2610
law 7501
subst 7344 2609 2623 7500 7502
subst 2616 7145 2628 7342 7503
subst 2616 2628 2607 7144 7504
refl 2611
law 7506
subst 2615 2610 2607 7505 7507
subst 2614 2611 2608 7508 7507
+ 1 1187
+ 1 7510
+ 51 7511
+ 51 7512
+ 51 7513
* 7514 7514
+ 5 7151
+ 5 7516
+ 51 7517
+ 51 7518
+ 51 7519
* 7520 7520
= 7521 1
+ 51 2595
+ 51 7523
+ 51 7524
+ 51 7525
+ 51 7526
+ 51 7527
+ 7514 7528
+ 51 2742
+ 51 7530
+ 51 7531
+ 51 7532
+ 51 7533
+ 51 7534
+ 7520 7535
= 7536 1
+ 7513 7528
+ 51 7538
+ 7519 7535
+ 51 7540
= 7541 445
= 7540 1
+ 7512 7528
+ 51 7544
+ 7518 7535
+ 51 7546
= 7547 445
= 7546 1
+ 7511 7528
+ 51 7550
+ 7517 7535
+ 51 7552
= 7553 445
= 7552 1
+ 7510 7528
+ 1 7556
+ 7516 7535
+ 5 7558
= 7559 8
= 7558 1
+ 1187 7528
+ 1 7562
+ 7151 7535
+ 5 7564
= 7565 8
= 7564 1
+ 1 7528
+ 1 7568
+ 5 7535
+ 5 7570
= 7571 8
= 7570 1
+ 1 7527
+ 51 7574
+ 5 7534
+ 51 7576
= 7577 445
= 7576 1
+ 1 7526
+ 51 7580
+ 5 7533
+ 51 7582
= 7583 445
= 7582 1
+ 1 7525
+ 51 7586
+ 5 7532
+ 51 7588
= 7589 445
= 7588 1
+ 1 7524
+ 51 7592
+ 5 7531
+ 51 7594
= 7595 445
= 7594 1
+ 1 7523
+ 51 7598
+ 5 7530
+ 51 7600
= 7601 445
spec 2792 2595 2794
refl 7599
law 7604
subst 7602 7598 2921 7603 7605
spec 2792 7523 2794
subst 7597 7599 2922 7606 7607
refl 7593
law 7609
subst 7596 7592 2922 7608 7610
spec 2792 7524 2794
subst 7591 7593 2923 7611 7612
refl 7587
law 7614
subst 7590 7586 2923 7613 7615
spec 2792 7525 2794
subst 7585 7587 2924 7616 7617
refl 7581
law 7619
subst 7584 7580 2924 7618 7620
spec 2792 7526 2794
subst 7579 7581 2925 7621 7622
refl 7575
law 7624
subst 7578 7574 2925 7623 7625
spec 2792 7527 2794
subst 7573 7575 2926 7626 7627
refl 7569
law 7629
subst 7572 7568 2926 7628 7630
spec 7286 7528 7287
subst 7567 7569 2938 7631 7632
subst 7567 2938 2837 2998 7633
refl 7563
law 7635
subst 7566 7562 2837 7634 7636
+ 7516 1
+ 5 7284
= 7638 7639
spec 22 1187 3706
spec 7640 7528 7641
subst 7561 7563 2849 7637 7642
subst 7561 2849 2718 2909 7643
refl 7557
law 7645
subst 7560 7556 2718 7644 7646
+ 7517 1
+ 5 7638
= 7648 7649
spec 22 7510 3706
spec 7650 7528 7651
subst 7555 7557 2755 7647 7652
subst 7555 2755 2605 2820 7653
refl 7551
law 7655
subst 7554 7550 2605 7654 7656
+ 7518 1
+ 51 7648
= 7658 7659
spec 3740 7511 3741
spec 7660 7528 7661
subst 7549 7551 2606 7657 7662
refl 7545
law 7664
subst 7548 7544 2606 7663 7665
+ 7519 1
+ 51 7658
= 7667 7668
spec 3740 7512 3741
spec 7669 7528 7670
subst 7543 7545 2607 7666 7671
refl 7539
law 7673
subst 7542 7538 2607 7672 7674
+ 7520 1
+ 51 7667
= 7676 7677
spec 3740 7513 3741
spec 7678 7528 7679
subst 7537 7539 2608 7675 7680
* 51 7514
* 7513 7514
+ 7682 7683
* 51 7520
* 7519 7520
+ 7685 7686
= 7687 1
+ 7514 7683
+ 7520 7686
= 7690 7676
= 7686 1
+ 51 2591
+ 51 7693
+ 51 7694
+ 7514 7695
+ 51 2738
+ 51 7697
+ 51 7698
+ 7520 7699
= 7700 1
+ 7513 7695
+ 51 7702
+ 7519 7699
+ 51 7704
= 7705 445
= 7704 1
+ 7512 7695
+ 51 7708
+ 7518 7699
+ 51 7710
= 7711 445
= 7710 1
+ 7511 7695
+ 51 7714
+ 7517 7699
+ 51 7716
= 7717 445
= 7716 1
+ 51 2594
+ 51 7720
+ 51 7721
+ 1 7722
+ 51 2741
+ 51 7724
+ 51 7725
+ 5 7726
= 7727 1
+ 1 7721
+ 51 7729
+ 5 7725
+ 51 7731
= 7732 445
= 7731 1
+ 1 7720
+ 51 7735
+ 5 7724
+ 51 7737
= 7738 445
spec 2792 2594 2794
refl 7736
law 7741
subst 7739 7735 7523 7740 7742
spec 2792 7720 2794
subst 7734 7736 7524 7743 7744
refl 7730
law 7746
subst 7733 7729 7524 7745 7747
spec 2792 7721 2794
subst 7728 7730 7525 7748 7749
+ 7510 7695
+ 1 7751
+ 7516 7699
+ 5 7753
= 7754 8
= 7753 1
+ 51 2593
+ 51 7757
+ 51 7758
+ 1 7759
+ 51 2740
+ 51 7761
+ 51 7762
+ 5 7763
= 7764 1
+ 1 7758
+ 51 7766
+ 5 7762
+ 51 7768
= 7769 445
= 7768 1
+ 1 7757
+ 51 7772
+ 5 7761
+ 51 7774
= 7775 445
spec 2792 2593 2794
refl 7773
law 7778
subst 7776 7772 7720 7777 7779
spec 2792 7757 2794
subst 7771 7773 7721 7780 7781
refl 7767
law 7783
subst 7770 7766 7721 7782 7784
spec 2792 7758 2794
subst 7765 7767 7722 7785 7786
+ 1187 7695
+ 1 7788
+ 7151 7699
+ 5 7790
= 7791 8
= 7790 1
+ 51 2592
+ 51 7794
+ 51 7795
+ 1 7796
+ 51 2739
+ 51 7798
+ 51 7799
+ 5 7800
= 7801 1
+ 1 7795
+ 51 7803
+ 5 7799
+ 51 7805
= 7806 445
= 7805 1
+ 1 7794
+ 51 7809
+ 5 7798
+ 51 7811
= 7812 445
spec 2792 2592 2794
refl 7810
law 7815
subst 7813 7809 7757 7814 7816
spec 2792 7794 2794
subst 7808 7810 7758 7817 7818
refl 7804
law 7820
subst 7807 7803 7758 7819 7821
spec 2792 7795 2794
subst 7802 7804 7759 7822 7823
+ 1 7695
+ 1 7825
+ 5 7699
+ 5 7827
= 7828 8
= 7827 1
+ 1 7694
+ 51 7831
+ 5 7698
+ 51 7833
= 7834 445
= 7833 1
+ 1 7693
+ 51 7837
+ 5 7697
+ 51 7839
= 7840 445
spec 2792 2591 2794
refl 7838
law 7843
subst 7841 7837 7794 7842 7844
spec 2792 7693 2794
subst 7836 7838 7795 7845 7846
refl 7832
law 7848
subst 7835 7831 7795 7847 7849
spec 2792 7694 2794
subst 7830 7832 7796 7850 7851
refl 7826
law 7853
subst 7829 7825 7796 7852 7854
spec 7286 7695 7287
subst 7793 7826 7797 7855 7856
subst 7793 7797 7759 7824 7857
refl 7789
law 7859
subst 7792 7788 7759 7858 7860
spec 7640 7695 7641
subst 7756 7789 7760 7861 7862
subst 7756 7760 7722 7787 7863
refl 7752
law 7865
subst 7755 7751 7722 7864 7866
spec 7650 7695 7651
subst 7719 7752 7723 7867 7868
subst 7719 7723 7525 7750 7869
refl 7715
law 7871
subst 7718 7714 7525 7870 7872
spec 7660 7695 7661
subst 7713 7715 7526 7873 7874
refl 7709
law 7876
subst 7712 7708 7526 7875 7877
spec 7669 7695 7670
subst 7707 7709 7527 7878 7879
refl 7703
law 7881
subst 7706 7702 7527 7880 7882
spec 7678 7695 7679
subst 7701 7703 7528 7883 7884
* 7512 7514
+ 7682 7886
* 7518 7520
+ 7685 7888
= 7889 1
+ 7514 7886
+ 7520 7888
= 7892 7676
= 7888 1
+ 7514 2587
+ 7520 2734
= 7896 1
+ 7513 2587
+ 51 7898
+ 7519 2734
+ 51 7900
= 7901 445
= 7900 1
+ 7512 2587
+ 51 7904
+ 7518 2734
+ 51 7906
= 7907 445
= 7906 1
+ 7511 2587
+ 51 7910
+ 7517 2734
+ 51 7912
= 7913 445
= 7912 1
+ 7510 2587
+ 1 7916
+ 7516 2734
+ 5 7918
= 7919 8
= 7918 1
+ 1187 2587
+ 1 7922
+ 7151 2734
+ 5 7924
= 7925 8
spec 7286 2587 7287
refl 7923
law 7928
subst 7926 7922 2589 7927 7929
spec 7640 2587 7641
subst 7921 7923 2590 7930 7931
refl 7917
law 7933
subst 7920 7916 2590 7932 7934
spec 7650 2587 7651
subst 7915 7917 2591 7935 7936
refl 7911
law 7938
subst 7914 7910 2591 7937 7939
spec 7660 2587 7661
subst 7909 7911 7693 7940 7941
refl 7905
law 7943
subst 7908 7904 7693 7942 7944
spec 7669 2587 7670
subst 7903 7905 7694 7945 7946
refl 7899
law 7948
subst 7902 7898 7694 7947 7949
spec 7678 2587 7679
subst 7897 7899 7695 7950 7951
* 7511 7514
+ 7682 7953
* 7517 7520
+ 7685 7955
= 7956 1
+ 7514 7953
+ 7520 7955
= 7959 7676
= 7955 1
+ 6444 3764
+ 6453 3789
= 7963 1
+ 6443 3764
+ 1 7965
+ 6452 3789
+ 5 7967
= 7968 8
= 7967 1
+ 6442 3764
+ 1 7971
+ 6451 3789
+ 5 7973
= 7974 8
= 7973 1
+ 2563 3764
+ 1 7977
+ 2666 3789
+ 5 7979
= 7980 8
= 7979 1
+ 2562 3764
+ 2090 7983
+ 2665 3789
+ 1532 7985
= 7986 3231
= 7985 1
+ 2561 3764
+ 2090 7989
+ 2629 3789
+ 1532 7991
= 7992 3231
= 7991 1
+ 2090 4435
+ 1532 4437
= 7996 3231
refl 7995
law 7998
subst 7997 4435 4049 4528 7999
spec 3690 3764 3696
subst 7994 7995 4176 8000 8001
subst 7994 4176 2644 4269 8002
refl 7990
law 8004
subst 7993 7989 2644 8003 8005
+ 2665 1
+ 1532 3688
= 8007 8008
spec 3694 2561 3695
spec 8009 3764 8010
subst 7988 7990 3496 8006 8011
subst 7988 3496 3018 3589 8012
refl 7984
law 8014
subst 7987 7983 3018 8013 8015
+ 2666 1
+ 1532 8007
= 8017 8018
spec 3694 2562 3695
spec 8019 3764 8020
subst 7982 7984 3177 8016 8021
subst 7982 3177 2584 3282 8022
refl 7978
law 8024
subst 7981 7977 2584 8023 8025
+ 6451 1
+ 5 8017
= 8027 8028
spec 22 2563 3706
spec 8029 3764 8030
subst 7976 7978 2585 8026 8031
refl 7972
law 8033
subst 7975 7971 2585 8032 8034
+ 6452 1
+ 5 8027
= 8036 8037
spec 22 6442 3706
spec 8038 3764 8039
subst 7970 7972 2586 8035 8040
refl 7966
law 8042
subst 7969 7965 2586 8041 8043
+ 6453 1
+ 5 8036
= 8045 8046
spec 22 6443 3706
spec 8047 3764 8048
subst 7964 7966 2587 8044 8049
* 1 7514
* 7510 7514
+ 8051 8052
* 5 7520
* 7516 7520
+ 8054 8055
= 8056 1
+ 6444 8052
+ 6453 8055
= 8059 8045
= 8055 1
+ 6444 5390
+ 6453 5407
= 8063 1
+ 6443 5390
+ 1 8065
+ 6452 5407
+ 5 8067
= 8068 8
= 8067 1
+ 6442 5390
+ 1 8071
+ 6451 5407
+ 5 8073
= 8074 8
= 8073 1
+ 2563 5390
+ 1 8077
+ 2666 5407
+ 5 8079
= 8080 8
= 8079 1
+ 2562 5390
+ 2090 8083
+ 2665 5407
+ 1532 8085
= 8086 3231
= 8085 1
+ 2561 5390
+ 2090 8089
+ 2629 5407
+ 1532 8091
= 8092 3231
= 8091 1
+ 2090 5836
+ 1532 5838
= 8096 3231
refl 8095
law 8098
subst 8097 5836 5581 5896 8099
spec 3690 5390 3696
subst 8094 8095 5665 8100 8101
subst 8094 5665 4647 5725 8102
refl 8090
law 8104
subst 8093 8089 4647 8103 8105
spec 8009 5390 8010
subst 8088 8090 5216 8106 8107
subst 8088 5216 4885 5276 8108
refl 8084
law 8110
subst 8087 8083 4885 8109 8111
spec 8019 5390 8020
subst 8082 8084 5001 8112 8113
subst 8082 5001 3761 5061 8114
refl 8078
law 8116
subst 8081 8077 3761 8115 8117
spec 8029 5390 8030
subst 8076 8078 3762 8118 8119
refl 8072
law 8121
subst 8075 8071 3762 8120 8122
spec 8038 5390 8039
subst 8070 8072 3763 8123 8124
refl 8066
law 8126
subst 8069 8065 3763 8125 8127
spec 8047 5390 8048
subst 8064 8066 3764 8128 8129
* 1187 7514
+ 8051 8131
* 7151 7520
+ 8054 8133
= 8134 1
+ 6444 8131
+ 6453 8133
= 8137 8045
= 8133 1
+ 6444 6444
+ 6453 6453
= 8141 1
+ 6443 6444
+ 1 8143
+ 6452 6453
+ 5 8145
= 8146 8
= 8145 1
+ 6442 6444
+ 1 8149
+ 6451 6453
+ 5 8151
= 8152 8
= 8151 1
+ 2563 6444
+ 1 8155
+ 2666 6453
+ 5 8157
= 8158 8
= 8157 1
+ 2562 6444
+ 2090 8161
+ 2665 6453
+ 1532 8163
= 8164 3231
= 8163 1
+ 2561 6444
+ 2090 8167
+ 2629 6453
+ 1532 8169
= 8170 3231
= 8169 1
+ 2090 6665
+ 1532 6667
= 8174 3231
refl 8173
law 8176
subst 8175 6665 6541 6692 8177
spec 3690 6444 3696
subst 8172 8173 6582 8178 8179
subst 8172 6582 5987 6609 8180
refl 8168
law 8182
subst 8171 8167 5987 8181 8183
spec 8009 6444 8010
subst 8166 8168 6331 8184 8185
subst 8166 6331 6131 6358 8186
refl 8162
law 8188
subst 8165 8161 6131 8187 8189
spec 8019 6444 8020
subst 8160 8162 6204 8190 8191
subst 8160 6204 5387 6231 8192
refl 8156
law 8194
subst 8159 8155 5387 8193 8195
spec 8029 6444 8030
subst 8154 8156 5388 8196 8197
refl 8150
law 8199
subst 8153 8149 5388 8198 8200
spec 8038 6444 8039
subst 8148 8150 5389 8201 8202
refl 8144
law 8204
subst 8147 8143 5389 8203 8205
spec 8047 6444 8048
subst 8142 8144 5390 8206 8207
+ 8051 8051
+ 8054 8054
= 8210 1
+ 6444 8051
+ 6453 8054
= 8213 8045
= 8054 1
* 1 7513
+ 52 8216
* 5 7519
+ 7197 8218
= 8219 1
+ 1 8216
+ 5 8218
= 8222 8
= 8218 1
* 1 7512
+ 52 8225
* 5 7518
+ 7197 8227
= 8228 1
+ 1 8225
+ 5 8227
= 8231 8
= 8227 1
* 1 7511
+ 52 8234
* 5 7517
+ 7197 8236
= 8237 1
+ 1 8234
+ 5 8236
= 8240 8
= 8236 1
* 1 7510
+ 2090 8243
* 5 7516
+ 1532 8245
= 8246 3231
= 8245 1
* 1 1187
+ 2090 8249
* 5 7151
+ 1532 8251
= 8252 3231
* 5 8
+ 1532 59
= 8254 8255
spec 73 1 7208
spec 8256 1 8257
refl 8250
law 8259
subst 8253 8249 2561 8258 8260
spec 8256 1187 8257
subst 8248 8250 2562 8261 8262
refl 8244
law 8264
subst 8247 8243 2562 8263 8265
spec 8256 7510 8257
subst 8242 8244 2563 8266 8267
refl 8239
law 8269
subst 8241 8234 2563 8268 8270
+ 1 8236
= 8237 8272
refl 8235
law 8274
subst 8273 52 1 7201 8275
subst 8238 8239 6442 8271 8276
spec 7207 7511 7209
subst 8233 8235 6442 8277 8278
refl 8230
law 8280
subst 8232 8225 6442 8279 8281
+ 1 8227
= 8228 8283
refl 8226
law 8285
subst 8284 52 1 7201 8286
subst 8229 8230 6443 8282 8287
spec 7207 7512 7209
subst 8224 8226 6443 8288 8289
refl 8221
law 8291
subst 8223 8216 6443 8290 8292
+ 1 8218
= 8219 8294
refl 8217
law 8296
subst 8295 52 1 7201 8297
subst 8220 8221 6444 8293 8298
spec 7207 7513 7209
subst 8215 8217 6444 8299 8300
refl 8212
law 8302
subst 8214 8051 6444 8301 8303
+ 1 8054
= 8210 8305
refl 8209
law 8307
subst 8306 8051 6444 8301 8308
subst 8211 8212 8140 8304 8309
spec 7223 7514 7225
subst 8139 8209 8140 8310 8311
subst 8139 8140 5390 8208 8312
refl 8136
law 8314
subst 8138 8131 5390 8313 8315
+ 1 8133
= 8134 8317
refl 8132
law 8319
subst 8318 8051 6444 8301 8320
subst 8135 8136 8062 8316 8321
* 7516 1
+ 59 7221
= 8323 8324
spec 79 1187 7224
spec 8325 7514 8326
subst 8061 8132 8062 8322 8327
subst 8061 8062 3764 8130 8328
refl 8058
law 8330
subst 8060 8052 3764 8329 8331
+ 1 8055
= 8056 8333
refl 8053
law 8335
subst 8334 8051 6444 8301 8336
subst 8057 8058 7962 8332 8337
* 7517 1
+ 59 8323
= 8339 8340
spec 79 7510 7224
spec 8341 7514 8342
subst 7961 8053 7962 8338 8343
subst 7961 7962 2587 8050 8344
refl 7958
law 8346
subst 7960 7953 2587 8345 8347
+ 1 7955
= 7956 8349
= 7685 1
* 51 7513
+ 6911 8352
* 51 7519
+ 6911 8354
= 8355 1
+ 51 8352
+ 51 8354
= 8358 445
= 8354 1
* 51 7512
+ 6911 8361
* 51 7518
+ 6911 8363
= 8364 1
+ 51 8361
+ 51 8363
= 8367 445
= 8363 1
* 51 7511
+ 6911 8370
* 51 7517
+ 6911 8372
= 8373 1
+ 51 8370
+ 51 8372
= 8376 445
= 8372 1
* 51 7510
+ 55 8379
* 51 7516
+ 373 8381
= 8382 1
+ 1 8379
+ 5 8381
= 8385 8
= 8381 1
* 51 1187
+ 55 8388
* 51 7151
+ 373 8390
= 8391 1
+ 1 8388
+ 5 8390
= 8394 8
= 8390 1
spec 6971 1 6987
subst 8396 7038 1187 7307 8397
refl 8393
law 8399
subst 8395 8388 1187 8398 8400
+ 1 8390
= 8391 8402
refl 8389
law 8404
subst 8403 55 1 6982 8405
subst 8392 8393 7510 8401 8406
spec 6971 1187 6987
subst 8387 8389 7510 8407 8408
refl 8384
law 8410
subst 8386 8379 7510 8409 8411
+ 1 8381
= 8382 8413
refl 8380
law 8415
subst 8414 55 1 6982 8416
subst 8383 8384 7511 8412 8417
spec 6971 7510 6987
subst 8378 8380 7511 8418 8419
refl 8375
law 8421
subst 8377 8370 7511 8420 8422
+ 1 8372
= 8373 8424
refl 8371
law 8426
subst 8425 6911 51 7017 8427
subst 8374 8375 7512 8423 8428
spec 7024 7511 7025
subst 8369 8371 7512 8429 8430
refl 8366
law 8432
subst 8368 8361 7512 8431 8433
+ 1 8363
= 8364 8435
refl 8362
law 8437
subst 8436 6911 51 7017 8438
subst 8365 8366 7513 8434 8439
spec 7024 7512 7025
subst 8360 8362 7513 8440 8441
refl 8357
law 8443
subst 8359 8352 7513 8442 8444
+ 1 8354
= 8355 8446
refl 8353
law 8448
subst 8447 6911 51 7017 8449
subst 8356 8357 7514 8445 8450
spec 7024 7513 7025
subst 8351 8353 7514 8451 8452
refl 7954
law 8454
subst 8350 7682 7514 8453 8455
subst 7957 7958 7895 8348 8456
* 7518 1
+ 55 8339
= 8458 8459
spec 7043 7511 7044
spec 8460 7514 8461
subst 7894 7954 7895 8457 8462
subst 7894 7895 7695 7952 8463
refl 7891
law 8465
subst 7893 7886 7695 8464 8466
+ 1 7888
= 7889 8468
refl 7887
law 8470
subst 8469 7682 7514 8453 8471
subst 7890 7891 7696 8467 8472
* 7519 1
+ 55 8458
= 8474 8475
spec 7043 7512 7044
spec 8476 7514 8477
subst 7692 7887 7696 8473 8478
subst 7692 7696 7528 7885 8479
refl 7689
law 8481
subst 7691 7683 7528 8480 8482
+ 1 7686
= 7687 8484
refl 7684
law 8486
subst 8485 7682 7514 8453 8487
subst 7688 7689 7529 8483 8488
* 7520 1
+ 55 8474
= 8490 8491
spec 7043 7513 7044
spec 8492 7514 8493
subst 7522 7684 7529 8489 8494
subst 7522 7529 2608 7681 8495
* 371 1462
+ 8497 51
* 7514 8498
* 7520 2550
= 8500 8490
= 2550 1
+ 7513 51
+ 7519 51
= 8504 1
+ 7512 51
+ 51 8506
+ 7518 51
+ 51 8508
= 8509 445
= 8508 1
+ 7511 51
+ 51 8512
+ 7517 51
+ 51 8514
= 8515 445
= 8514 1
+ 51 7510
+ 1 8518
spec 2792 7510 2794
+ 7510 51
+ 1 8521
+ 7516 51
+ 5 8523
= 8524 8
= 8523 1
+ 1 7149
spec 2792 1187 2794
+ 1 7273
+ 5 7274
= 8530 8
refl 8529
law 8532
subst 8531 7273 7149 7290 8533
spec 7640 51 7641
subst 8526 8529 8527 8534 8535
subst 8526 8527 8518 8528 8536
refl 8522
law 8538
subst 8525 8521 8518 8537 8539
spec 7650 51 7651
subst 8517 8522 8519 8540 8541
subst 8517 8519 7512 8520 8542
refl 8513
law 8544
subst 8516 8512 7512 8543 8545
spec 7660 51 7661
subst 8511 8513 7513 8546 8547
refl 8507
law 8549
subst 8510 8506 7513 8548 8550
spec 7669 51 7670
subst 8505 8507 7514 8551 8552
= 2550 2525
= 2549 1
* 2617 7149
* 2617 7152
= 8557 1
+ 7149 7149
+ 7152 7152
= 8560 1
+ 1187 7149
+ 51 8562
+ 7151 7152
+ 51 8564
= 8565 445
= 8564 1
+ 1 8527
+ 5 7152
+ 5 8569
= 8570 8
refl 8568
law 8572
subst 8571 8527 8518 8528 8573
spec 7286 7149 7287
subst 8567 8568 8519 8574 8575
subst 8567 8519 7512 8520 8576
refl 8563
law 8578
subst 8566 8562 7512 8577 8579
+ 7152 1
+ 51 7284
= 8581 8582
spec 3740 1187 3741
spec 8583 7149 8584
subst 8561 8563 7513 8580 8585
* 51 7149
+ 8587 8587
* 51 7152
+ 8589 8589
= 8590 1
+ 7149 8587
+ 7152 8589
= 8593 8581
= 8589 1
+ 6911 8388
+ 6911 8390
= 8597 1
+ 51 8388
+ 51 8390
= 8600 445
refl 8599
law 8602
subst 8601 8388 1187 8398 8603
= 8597 8402
refl 8596
law 8606
subst 8605 6911 51 7017 8607
subst 8598 8599 7149 8604 8608
spec 7024 1187 7025
subst 8595 8596 7149 8609 8610
refl 8592
law 8612
subst 8594 8587 7149 8611 8613
+ 1 8589
= 8590 8615
refl 8588
law 8617
subst 8616 8587 7149 8611 8618
subst 8591 8592 8559 8614 8619
spec 7039 7149 7045
subst 8558 8588 8559 8620 8621
subst 8558 8559 7513 8586 8622
* 2617 1462
* 2617 1448
= 8625 7037
refl 8624
law 8627
subst 8626 1462 7149 7334 8628
* 1 1448
= 2549 8630
refl 8497
law 8632
subst 8631 371 2617 7326 8633
subst 8555 8624 8556 8629 8634
subst 8555 8556 7513 8623 8635
refl 8498
law 8637
subst 8554 8497 7513 8636 8638
subst 8502 8503 7514 8553 8639
refl 8499
law 8641
subst 8501 8498 7514 8640 8642
* 1 2550
= 2551 8644
* 8498 8498
refl 8646
law 8647
subst 8645 8498 7514 8640 8648
subst 2560 8499 7515 8643 8649
subst 2560 7515 2608 8496 8650
subst 2560 2608 2611 7509 8651
subst 2555 371 142 2559 8652
subst 2545 1462 5 2548 8653
subst 2539 1448 127 2543 8654
subst 2535 2314 17 2538 8655
mp 2529 2530 8656
intro 8657
mp 2524 2416 8658
intro 8659
gen 8660
mp 1465 2517 8661
intro 8662
dne 8663
mp 2509 2416 8664
intro 8665
* 1 1462
* 2503 8667
+ 51 8668
= 17 8669
spec 2522 8667 2416
* 5 1448
* 2518 8672
+ 51 8673
= 1 8674
= 2090 8674
= 2544 8674
subst 722 5 1187 2416 2547
* 371 7151
+ 8679 51
* 8680 8680
* 2552 8672
+ 51 8682
= 8681 8683
= 8681 1
+ 51 2583
* 2609 8667
+ 51 8687
* 2609 8672
+ 51 8689
= 1 8690
= 8690 445
= 8689 1
* 2623 2624
* 2623 2630
= 8695 1
+ 2624 2642
+ 2630 2683
= 8698 1
+ 2561 2642
+ 1 8700
+ 2629 2683
+ 5 8702
= 8703 8
= 8702 1
+ 2090 3508
+ 1532 3510
= 8707 3231
refl 8706
law 8709
subst 8708 3508 3016 3579 8710
spec 3690 2642 3696
subst 8705 8706 3189 8711 8712
subst 8705 3189 2582 3272 8713
refl 8701
law 8715
subst 8704 8700 2582 8714 8716
spec 3705 2642 3707
subst 8699 8701 2583 8717 8718
* 2622 2624
+ 6930 8720
* 2622 2630
+ 6932 8722
= 8723 1
+ 2624 8720
+ 2630 8722
= 8726 3703
= 8722 1
+ 2624 3761
+ 2630 3786
= 8730 1
+ 2561 3761
+ 1 8732
+ 2629 3786
+ 5 8734
= 8735 8
= 8734 1
+ 2090 4453
+ 1532 4455
= 8739 3231
refl 8738
law 8741
subst 8740 4453 4046 4513 8742
spec 3690 3761 3696
subst 8737 8738 4194 8743 8744
subst 8737 4194 2641 4254 8745
refl 8733
law 8747
subst 8736 8732 2641 8746 8748
spec 3705 3761 3707
subst 8731 8733 2642 8749 8750
* 2621 2624
+ 6930 8752
* 2621 2630
+ 6932 8754
= 8755 1
+ 2624 8752
+ 2630 8754
= 8758 3703
= 8754 1
+ 2624 4646
+ 2630 4667
= 8762 1
+ 2561 4646
+ 1 8764
+ 2629 4667
+ 5 8766
= 8767 8
= 8766 1
+ 2090 5222
+ 1532 5224
= 8771 3231
refl 8770
law 8773
subst 8772 5222 4884 5271 8774
spec 3690 4646 3696
subst 8769 8770 5007 8775 8776
subst 8769 5007 3760 5056 8777
refl 8765
law 8779
subst 8768 8764 3760 8778 8780
spec 3705 4646 3707
subst 8763 8765 3761 8781 8782
* 2620 2624
+ 6930 8784
* 2620 2630
+ 6932 8786
= 8787 1
+ 2624 8784
+ 2630 8786
= 8790 3703
= 8786 1
+ 2624 5388
+ 2630 5405
= 8794 1
+ 2561 5388
+ 1 8796
+ 2629 5405
+ 5 8798
= 8799 8
= 8798 1
+ 2090 5848
+ 1532 5850
= 8803 3231
refl 8802
law 8805
subst 8804 5848 5579 5886 8806
spec 3690 5388 3696
subst 8801 8802 5677 8807 8808
subst 8801 5677 4645 5715 8809
refl 8797
law 8811
subst 8800 8796 4645 8810 8812
spec 3705 5388 3707
subst 8795 8797 4646 8813 8814
* 2619 2624
+ 6930 8816
* 2619 2630
+ 6932 8818
= 8819 1
+ 2624 8816
+ 2630 8818
= 8822 3703
= 8818 1
+ 2624 5987
+ 2630 6000
= 8826 1
+ 2561 5987
+ 1 8828
+ 2629 6000
+ 5 8830
= 8831 8
= 8830 1
+ 2090 6331
+ 1532 6333
= 8835 3231
refl 8834
law 8837
subst 8836 6331 6131 6358 8838
spec 3690 5987 3696
subst 8833 8834 6204 8839 8840
subst 8833 6204 5387 6231 8841
refl 8829
law 8843
subst 8832 8828 5387 8842 8844
spec 3705 5987 3707
subst 8827 8829 5388 8845 8846
* 2618 2624
+ 6930 8848
* 2618 2630
+ 6932 8850
= 8851 1
+ 2624 8848
+ 2630 8850
= 8854 3703
= 8850 1
+ 2624 6443
+ 2630 6452
= 8858 1
+ 2561 6443
+ 1 8860
+ 2629 6452
+ 5 8862
= 8863 8
= 8862 1
+ 2090 6671
+ 1532 6673
= 8867 3231
refl 8866
law 8869
subst 8868 6671 6540 6687 8870
spec 3690 6443 3696
subst 8865 8866 6588 8871 8872
subst 8865 6588 5986 6604 8873
refl 8861
law 8875
subst 8864 8860 5986 8874 8876
spec 3705 6443 3707
subst 8859 8861 5987 8877 8878
* 2617 2624
+ 6930 8880
* 2617 2630
+ 6932 8882
= 8883 1
+ 2624 8880
+ 2630 8882
= 8886 3703
= 8882 1
+ 2624 2624
+ 2630 2630
= 8890 1
+ 2561 2624
+ 1 8892
+ 2629 2630
+ 5 8894
= 8895 8
= 8894 1
+ 2090 6854
+ 1532 6856
= 8899 3231
refl 8898
law 8901
subst 8900 6854 6792 6859 8902
spec 3690 2624 3696
subst 8897 8898 6815 8903 8904
subst 8897 6815 6442 6820 8905
refl 8893
law 8907
subst 8896 8892 6442 8906 8908
spec 3705 2624 3707
subst 8891 8893 6443 8909 8910
+ 6930 6930
+ 6932 6932
= 8913 1
+ 2624 6930
+ 2630 6932
= 8916 3703
refl 8915
law 8918
subst 8917 6930 2624 6989 8919
= 8913 6993
refl 8912
law 8922
subst 8921 6930 2624 6989 8923
subst 8914 8915 8889 8920 8924
spec 7039 2624 7045
subst 8888 8912 8889 8925 8926
subst 8888 8889 6443 8911 8927
refl 8885
law 8929
subst 8887 8880 6443 8928 8930
+ 1 8882
= 8883 8932
refl 8881
law 8934
subst 8933 6930 2624 6989 8935
subst 8884 8885 8857 8931 8936
spec 7060 2624 7061
subst 8856 8881 8857 8937 8938
subst 8856 8857 5987 8879 8939
refl 8853
law 8941
subst 8855 8848 5987 8940 8942
+ 1 8850
= 8851 8944
refl 8849
law 8946
subst 8945 6930 2624 6989 8947
subst 8852 8853 8825 8943 8948
spec 7076 2624 7077
subst 8824 8849 8825 8949 8950
subst 8824 8825 5388 8847 8951
refl 8821
law 8953
subst 8823 8816 5388 8952 8954
+ 1 8818
= 8819 8956
refl 8817
law 8958
subst 8957 6930 2624 6989 8959
subst 8820 8821 8793 8955 8960
spec 7092 2624 7093
subst 8792 8817 8793 8961 8962
subst 8792 8793 4646 8815 8963
refl 8789
law 8965
subst 8791 8784 4646 8964 8966
+ 1 8786
= 8787 8968
refl 8785
law 8970
subst 8969 6930 2624 6989 8971
subst 8788 8789 8761 8967 8972
spec 7108 2624 7109
subst 8760 8785 8761 8973 8974
subst 8760 8761 3761 8783 8975
refl 8757
law 8977
subst 8759 8752 3761 8976 8978
+ 1 8754
= 8755 8980
refl 8753
law 8982
subst 8981 6930 2624 6989 8983
subst 8756 8757 8729 8979 8984
spec 7124 2624 7125
subst 8728 8753 8729 8985 8986
subst 8728 8729 2642 8751 8987
refl 8725
law 8989
subst 8727 8720 2642 8988 8990
+ 1 8722
= 8723 8992
refl 8721
law 8994
subst 8993 6930 2624 6989 8995
subst 8724 8725 8697 8991 8996
spec 7140 2624 7141
subst 8696 8721 8697 8997 8998
subst 8696 8697 2583 8719 8999
* 2623 8667
* 2623 8672
= 9002 7138
= 8672 1
* 1 7149
* 5 7152
= 9006 1
+ 52 8249
+ 7197 8251
= 9009 1
+ 1 8249
+ 5 8251
= 9012 8
refl 9011
law 9014
subst 9013 8249 2561 8258 9015
+ 1 8251
= 9009 9017
refl 9008
law 9019
subst 9018 52 1 7201 9020
subst 9010 9011 2624 9016 9021
spec 7207 1187 7209
subst 9007 9008 2624 9022 9023
= 8672 59
refl 8667
law 9026
subst 9025 1462 7149 7334 9027
subst 9004 9005 2624 9024 9028
refl 9001
law 9030
subst 9003 8667 2624 9029 9031
* 1 8672
= 8689 9033
refl 8687
law 9035
subst 9034 2609 2623 7500 9036
subst 8693 9001 8694 9032 9037
subst 8693 8694 2583 9000 9038
refl 8688
law 9040
subst 8692 8687 2583 9039 9041
subst 8691 8688 8686 9042 9041
* 7512 7512
* 7518 7518
= 9045 1
+ 7512 2579
+ 7518 2726
= 9048 1
+ 7511 2579
+ 51 9050
+ 7517 2726
+ 51 9052
= 9053 445
= 9052 1
+ 7510 2579
+ 1 9056
+ 7516 2726
+ 5 9058
= 9059 8
= 9058 1
+ 1187 2579
+ 1 9062
+ 7151 2726
+ 5 9064
= 9065 8
spec 7286 2579 7287
refl 9063
law 9068
subst 9066 9062 2581 9067 9069
spec 7640 2579 7641
subst 9061 9063 2582 9070 9071
refl 9057
law 9073
subst 9060 9056 2582 9072 9074
spec 7650 2579 7651
subst 9055 9057 2583 9075 9076
refl 9051
law 9078
subst 9054 9050 2583 9077 9079
spec 7660 2579 7661
subst 9049 9051 8686 9080 9081
* 7511 7512
+ 8361 9083
* 7517 7518
+ 8363 9085
= 9086 1
+ 7512 9083
+ 7518 9085
= 9089 7658
= 9085 1
+ 6442 3758
+ 6451 3783
= 9093 1
+ 2563 3758
+ 1 9095
+ 2666 3783
+ 5 9097
= 9098 8
= 9097 1
+ 2562 3758
+ 2090 9101
+ 2665 3783
+ 1532 9103
= 9104 3231
= 9103 1
+ 2561 3758
+ 2090 9107
+ 2629 3783
+ 1532 9109
= 9110 3231
= 9109 1
+ 2090 4471
+ 1532 4473
= 9114 3231
refl 9113
law 9116
subst 9115 4471 4043 4498 9117
spec 3690 3758 3696
subst 9112 9113 4212 9118 9119
subst 9112 4212 2638 4239 9120
refl 9108
law 9122
subst 9111 9107 2638 9121 9123
spec 8009 3758 8010
subst 9106 9108 3532 9124 9125
subst 9106 3532 3012 3559 9126
refl 9102
law 9128
subst 9105 9101 3012 9127 9129
spec 8019 3758 8020
subst 9100 9102 3213 9130 9131
subst 9100 3213 2578 3252 9132
refl 9096
law 9134
subst 9099 9095 2578 9133 9135
spec 8029 3758 8030
subst 9094 9096 2579 9136 9137
* 7510 7512
+ 8225 9139
* 7516 7518
+ 8227 9141
= 9142 1
+ 6442 9139
+ 6451 9141
= 9145 8027
= 9141 1
+ 6442 5386
+ 6451 5403
= 9149 1
+ 2563 5386
+ 1 9151
+ 2666 5403
+ 5 9153
= 9154 8
= 9153 1
+ 2562 5386
+ 2090 9157
+ 2665 5403
+ 1532 9159
= 9160 3231
= 9159 1
+ 2561 5386
+ 2090 9163
+ 2629 5403
+ 1532 9165
= 9166 3231
= 9165 1
+ 2090 5860
+ 1532 5862
= 9170 3231
refl 9169
law 9172
subst 9171 5860 5577 5876 9173
spec 3690 5386 3696
subst 9168 9169 5689 9174 9175
subst 9168 5689 4643 5705 9176
refl 9164
law 9178
subst 9167 9163 4643 9177 9179
spec 8009 5386 8010
subst 9162 9164 5240 9180 9181
subst 9162 5240 4881 5256 9182
refl 9158
law 9184
subst 9161 9157 4881 9183 9185
spec 8019 5386 8020
subst 9156 9158 5025 9186 9187
subst 9156 5025 3757 5041 9188
refl 9152
law 9190
subst 9155 9151 3757 9189 9191
spec 8029 5386 8030
subst 9150 9152 3758 9192 9193
* 1187 7512
+ 8225 9195
* 7151 7518
+ 8227 9197
= 9198 1
+ 6442 9195
+ 6451 9197
= 9201 8027
= 9197 1
+ 6442 6442
+ 6451 6451
= 9205 1
+ 2563 6442
+ 1 9207
+ 2666 6451
+ 5 9209
= 9210 8
= 9209 1
+ 2562 6442
+ 2090 9213
+ 2665 6451
+ 1532 9215
= 9216 3231
= 9215 1
+ 2561 6442
+ 2090 9219
+ 2629 6451
+ 1532 9221
= 9222 3231
= 9221 1
+ 2090 6677
+ 1532 6679
= 9226 3231
refl 9225
law 9228
subst 9227 6677 6539 6682 9229
spec 3690 6442 3696
subst 9224 9225 6594 9230 9231
subst 9224 6594 5985 6599 9232
refl 9220
law 9234
subst 9223 9219 5985 9233 9235
spec 8009 6442 8010
subst 9218 9220 6343 9236 9237
subst 9218 6343 6129 6348 9238
refl 9214
law 9240
subst 9217 9213 6129 9239 9241
spec 8019 6442 8020
subst 9212 9214 6216 9242 9243
subst 9212 6216 5385 6221 9244
refl 9208
law 9246
subst 9211 9207 5385 9245 9247
spec 8029 6442 8030
subst 9206 9208 5386 9248 9249
+ 8225 8225
+ 8227 8227
= 9252 1
+ 6442 8225
+ 6451 8227
= 9255 8027
refl 9254
law 9257
subst 9256 8225 6442 8279 9258
= 9252 8283
refl 9251
law 9261
subst 9260 8225 6442 8279 9262
subst 9253 9254 9204 9259 9263
spec 7223 7512 7225
subst 9203 9251 9204 9264 9265
subst 9203 9204 5386 9250 9266
refl 9200
law 9268
subst 9202 9195 5386 9267 9269
+ 1 9197
= 9198 9271
refl 9196
law 9273
subst 9272 8225 6442 8279 9274
subst 9199 9200 9148 9270 9275
spec 8325 7512 8326
subst 9147 9196 9148 9276 9277
subst 9147 9148 3758 9194 9278
refl 9144
law 9280
subst 9146 9139 3758 9279 9281
+ 1 9141
= 9142 9283
refl 9140
law 9285
subst 9284 8225 6442 8279 9286
subst 9143 9144 9092 9282 9287
spec 8341 7512 8342
subst 9091 9140 9092 9288 9289
subst 9091 9092 2579 9138 9290
refl 9088
law 9292
subst 9090 9083 2579 9291 9293
+ 1 9085
= 9086 9295
refl 9084
law 9297
subst 9296 8361 7512 8431 9298
subst 9087 9088 9047 9294 9299
spec 8460 7512 8461
subst 9046 9084 9047 9300 9301
subst 9046 9047 8686 9082 9302
* 371 1187
+ 9304 51
* 7512 9305
* 7518 8680
= 9307 8458
= 8680 1
= 8680 2525
= 8679 1
* 2617 1187
* 2617 7151
= 9313 1
+ 1187 1187
spec 7286 1187 7287
+ 8388 8388
+ 8390 8390
= 9318 1
+ 1187 8388
+ 7151 8390
= 9321 7284
refl 9320
law 9323
subst 9322 8388 1187 8398 9324
= 9318 8402
refl 9317
law 9327
subst 9326 8388 1187 8398 9328
subst 9319 9320 9315 9325 9329
spec 7039 1187 7045
subst 9314 9317 9315 9330 9331
subst 9314 9315 7511 9316 9332
* 1 7151
= 8679 9334
refl 9304
law 9336
subst 9335 371 2617 7326 9337
subst 9311 9312 7511 9333 9338
refl 9305
law 9340
subst 9310 9304 7511 9339 9341
subst 9309 8512 7512 8543 9342
refl 9306
law 9344
subst 9308 9305 7512 9343 9345
* 1 8680
= 8681 9347
* 9305 9305
refl 9349
law 9350
subst 9348 9305 7512 9343 9351
subst 8685 9306 9044 9346 9352
subst 8685 9044 8686 9303 9353
subst 8685 8686 8688 9043 9354
subst 8684 371 142 2559 9355
subst 8677 1187 5 8678 9356
subst 8676 1448 127 2543 9357
subst 8675 2314 17 2538 9358
mp 8670 8671 9359
intro 9360
mp 2524 2416 9361
intro 9362
gen 9363
mp 1190 2416 9364
intro 9365
dne 9366
mp 2509 2416 9367
intro 9368
mp 1438 8666 9369
intro 9370
dne 9371
mp 2509 2416 9372
intro 9373
gen 9374
mp 2383 2416 9375
intro 9376
dne 9377
intro 9378
* 142 142
s 9380
+ 9381 1
= 9382 623
imp 9383 89
all 9384
imp 9385 89
+ 628 9380
= 17 9387
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
imp 9386 9392
imp 9393 89
imp 9394 89
imp 2387 9395
imp 9396 89
imp 9397 89
imp 387 9398
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
imp 9403 89
all 9404
imp 9405 89
imp 2164 566
all 9407
all 9408
imp 9409 2183
imp 9410 89
imp 9411 89
imp 387 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
= 416 2169
imp 9421 89
all 9422
imp 9423 89
+ 2174 127
= 17 9425
imp 9426 89
all 9427
imp 9428 89
imp 9429 89
imp 9424 9430
imp 9431 89
imp 9432 89
imp 9409 9433
imp 9434 89
imp 9435 89
imp 387 9436
imp 9437 89
imp 9438 89
all 9439
imp 9440 89
imp 9441 89
all 9442
imp 9443 89
imp 9444 119
imp 9420 9445
imp 2225 618
all 9447
all 9448
= 254 2231
imp 9450 89
all 9451
imp 9452 89
+ 2236 142
= 17 9454
imp 9455 89
all 9456
imp 9457 89
imp 9458 89
imp 9453 9459
imp 9460 89
imp 9461 89
imp 9449 9462
imp 9463 89
imp 9464 89
imp 387 9465
imp 9466 89
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
= 416 2231
imp 9474 89
all 9475
imp 9476 89
+ 2236 127
= 17 9478
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
imp 9477 9483
imp 9484 89
imp 9485 89
imp 9449 9486
imp 9487 89
imp 9488 89
imp 387 9489
imp 9490 89
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
imp 9497 119
imp 9473 9498
all 9499
imp 2197 1893
imp 9501 89
imp 9502 89
imp 387 9503
imp 9504 89
imp 9505 89
all 9506
imp 9507 89
imp 9508 89
all 9509
imp 9510 89
imp 2208 119
imp 9511 9512
all 9513
all 9514
spec 1961 5 2416
spec 9515 17 9516
spec 9500 1 9517
spec 9446 1532 9518
mp 2398 9519 2416
imp 1307 566
all 9521
all 9522
* 255 255
s 9524
+ 9525 1
= 9526 1909
imp 9527 89
all 9528
imp 9529 89
+ 1914 9524
= 17 9531
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
imp 9530 9536
imp 9537 89
imp 9538 89
imp 9523 9539
imp 9540 89
imp 9541 89
imp 387 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
subst 697 17 371 2416 2537
spec 2343 5 2416
subst 9550 371 17 9551 9552
mp 9406 9520 9553
mp 2502 9379 9554
intro 9555
+ 2079 1
= 9557 1970
imp 9558 89
all 9559
imp 9560 89
+ 1975 371
= 17 9562
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
imp 9561 9567
imp 9568 89
imp 9569 89
imp 2471 9570
imp 9571 89
imp 9572 89
imp 387 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
+ 545 1
= 9582 1970
imp 9583 89
all 9584
imp 9585 89
+ 1975 392
= 17 9587
imp 9588 89
all 9589
imp 9590 89
imp 9591 89
imp 9586 9592
imp 9593 89
imp 9594 89
imp 2471 9595
imp 9596 89
imp 9597 89
imp 387 9598
imp 9599 89
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 2471 1984
imp 9607 89
imp 9608 89
imp 387 9609
imp 9610 89
imp 9611 89
all 9612
imp 9613 89
imp 9614 89
all 9615
imp 9616 89
= 127 1
imp 9617 9618
imp 9606 9619
= 254 1970
imp 9621 89
all 9622
imp 9623 89
+ 1975 142
= 17 9625
imp 9626 89
all 9627
imp 9628 89
imp 9629 89
imp 9624 9630
imp 9631 89
imp 9632 89
imp 2471 9633
imp 9634 89
imp 9635 89
imp 387 9636
imp 9637 89
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
imp 9617 119
imp 9644 9645
all 9646
imp 1880 637
imp 9648 89
imp 9649 89
imp 387 9650
imp 9651 89
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
imp 9658 119
imp 1904 9659
all 9660
all 9661
spec 1961 371 2416
spec 9662 51 9663
spec 9647 17 9664
spec 9620 371 9665
mp 2495 9666 2416
spec 1995 371 2416
mp 9581 9667 9668
mp 2501 9556 9669
intro 9670
intro 9671
intro 9672
gen 9673
gen 9674
gen 9675
mp 2499 2500 9676
s 1785
= 184 9678
imp 9679 89
all 9680
imp 9681 89
imp 9682 1877
all 9683
all 9684
s 2229
* 9686 5
s 9687
= 416 9688
imp 9689 89
all 9690
imp 9691 89
* 1 9688
+ 9693 127
= 17 9694
imp 9695 89
all 9696
imp 9697 89
imp 9698 89
imp 9692 9699
imp 9700 89
imp 9701 89
imp 9685 9702
imp 9703 89
imp 9704 89
imp 387 9705
imp 9706 89
imp 9707 89
all 9708
imp 9709 89
imp 9710 89
all 9711
imp 9712 89
= 127 7432
imp 9714 89
imp 9713 9715
imp 9716 89
imp 9717 89
all 9718
s 9678
= 184 9720
imp 9721 89
all 9722
imp 9723 89
imp 9724 1877
all 9725
all 9726
s 9686
* 9728 5
s 9729
= 416 9730
imp 9731 89
all 9732
imp 9733 89
* 1 9730
+ 9735 127
= 17 9736
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
imp 9734 9741
imp 9742 89
imp 9743 89
imp 9727 9744
imp 9745 89
imp 9746 89
imp 387 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
imp 9752 89
all 9753
imp 9754 89
v n10
s 9756
= 184 9757
imp 9758 89
all 9759
imp 9760 89
imp 9761 1877
all 9762
all 9763
* 2427 5
s 9765
= 416 9766
imp 9767 89
all 9768
imp 9769 89
* 1 9766
+ 9771 127
= 17 9772
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
imp 9770 9777
imp 9778 89
imp 9779 89
imp 9764 9780
imp 9781 89
imp 9782 89
imp 387 9783
imp 9784 89
imp 9785 89
all 9786
imp 9787 89
imp 9788 89
all 9789
imp 9790 89
= 5 7432
imp 9792 89
imp 9791 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 9755 9798
imp 549 1877
all 9800
all 9801
imp 9802 586
imp 9803 89
imp 9804 89
imp 387 9805
imp 9806 89
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
all 9811
imp 9812 89
imp 9658 9793
imp 9814 89
imp 9815 89
all 9816
imp 9817 89
imp 9813 9818
all 9819
spec 659 371 2416
spec 9820 276 9821
spec 9799 17 9822
mp 2462 9823 2416
imp 1746 618
all 9825
all 9826
imp 9827 1819
imp 9828 89
imp 9829 89
imp 387 9830
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
all 9839
imp 2031 89
all 9841
imp 9842 89
spec 2000 17 2416
spec 9843 1 9844
= 17 2090
* 2141 1
+ 51 9847
= 5 9848
imp 9849 89
all 9850
= 142 1462
imp 9852 89
all 9853
imp 9854 89
= 254 9766
imp 9856 89
all 9857
imp 9858 89
+ 9771 142
= 17 9860
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
imp 9859 9865
imp 9866 89
imp 9867 89
imp 9764 9868
imp 9869 89
imp 9870 89
imp 387 9871
imp 9872 89
imp 9873 89
all 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
v n11
s 9880
= 184 9881
imp 9882 89
all 9883
imp 9884 89
imp 9885 1877
all 9886
all 9887
* 9720 5
s 9889
= 2217 9890
imp 9891 89
all 9892
imp 9893 89
* 1 9890
+ 9895 255
= 17 9896
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
imp 9894 9901
imp 9902 89
imp 9903 89
imp 9888 9904
imp 9905 89
imp 9906 89
imp 387 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
= 255 1462
imp 9916 89
all 9917
imp 9918 89
imp 2208 2402
imp 9919 9920
imp 9915 9921
v n12
s 9923
= 184 9924
imp 9925 89
all 9926
imp 9927 89
imp 9928 1877
all 9929
all 9930
s 9757
* 9932 5
s 9933
= 9582 9934
imp 9935 89
all 9936
imp 9937 89
* 1 9934
+ 9939 392
= 17 9940
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 9938 9945
imp 9946 89
imp 9947 89
imp 9931 9948
imp 9949 89
imp 9950 89
imp 387 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 2164 412
all 9960
all 9961
imp 9962 9433
imp 9963 89
imp 9964 89
imp 387 9965
imp 9966 89
imp 9967 89
all 9968
imp 9969 89
imp 9970 89
all 9971
imp 9972 89
= 5 2505
imp 9974 89
all 9975
imp 9976 89
imp 9973 9977
imp 2384 9978
imp 9959 9979
all 9980
v n13
s 9982
= 184 9983
imp 9984 89
all 9985
imp 9986 89
imp 9987 1877
all 9988
all 9989
s 9881
* 9991 5
s 9992
= 2217 9993
imp 9994 89
all 9995
imp 9996 89
* 1 9993
+ 9998 255
= 17 9999
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
imp 9997 10004
imp 10005 89
imp 10006 89
imp 9990 10007
imp 10008 89
imp 10009 89
imp 387 10010
imp 10011 89
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
all 10016
imp 10017 89
imp 10018 2404
all 10019
all 10020
spec 10021 5 2416
spec 9981 127 10022
spec 9922 1 10023
mp 9879 10024 2416
mp 9855 10025 2416
mp 9838 10026 2416
* 2080 392
* 10028 1
+ 51 10029
= 142 10030
imp 10031 89
all 10032
imp 10033 89
* 2518 2101
+ 51 10035
= 127 10036
spec 10032 2101 2416
* 371 127
* 10039 1532
+ 5 10040
* 10028 10041
+ 51 10042
= 1 10043
subst 2540 127 1532 2416 2542
= 2090 10043
subst 722 5 9848 2416 2547
+ 51 2286
* 10048 10048
* 2552 10041
+ 51 10050
= 10049 10051
* 17 371
= 1 392
refl 255
law 10055
subst 10054 255 10053 2416 10056
= 10049 1
* 1 3234
* 1 10059
* 1 17
+ 10061 10061
+ 10061 10062
+ 10061 10063
+ 10061 10064
+ 10061 10065
+ 10061 10066
+ 10061 10067
+ 10060 10068
+ 10060 10069
+ 10060 10070
+ 10060 10071
+ 10060 10072
+ 10060 10073
+ 10060 10074
+ 10060 10075
+ 10060 10076
+ 10060 10077
+ 10060 10078
+ 10060 10079
+ 10060 10080
+ 10060 10081
+ 10060 10082
+ 10060 10083
+ 51 10084
* 2080 10053
* 10086 2101
+ 51 10087
* 127 371
* 2080 10089
* 10090 10041
+ 51 10091
= 1 10092
= 10092 445
= 10091 1
+ 17 17
+ 17 10096
+ 17 10097
+ 17 10098
+ 17 10099
+ 17 10100
+ 17 10101
* 1 10061
+ 10103 10103
+ 1 10104
* 10102 10105
+ 127 127
+ 127 10107
+ 127 10108
+ 127 10109
+ 127 10110
+ 127 10111
+ 127 10112
* 5 127
* 5 10114
+ 10115 10115
+ 5 10116
* 10113 10117
= 10118 1
+ 10060 10061
+ 10060 10120
+ 10060 10067
+ 10060 10122
+ 10060 10123
+ 10060 10124
+ 10060 10125
+ 10060 10126
+ 10060 10127
+ 10060 10128
+ 10060 10129
+ 10060 10130
+ 10060 10131
+ 10060 10132
+ 10060 10133
+ 10060 10134
+ 10121 10135
* 5 2314
* 5 10137
+ 10138 10114
+ 10138 10139
+ 10114 10114
+ 10114 10141
+ 10114 10142
+ 10114 10143
+ 10114 10144
+ 10114 10145
+ 10138 10146
+ 10138 10147
+ 10138 10148
+ 10138 10149
+ 10138 10150
+ 10138 10151
+ 10138 10152
+ 10138 10153
+ 10138 10154
+ 10138 10155
+ 10138 10156
+ 10138 10157
+ 10138 10158
+ 10138 10159
+ 10140 10160
= 10161 1
+ 10120 10135
+ 10060 10163
+ 10139 10160
+ 10138 10165
+ 10138 1
= 10166 10167
= 10165 1
+ 10061 10135
+ 10060 10170
+ 10114 10160
+ 10138 10172
= 10173 10167
= 10172 1
+ 10061 10134
+ 10060 10176
+ 10114 10159
+ 10138 10178
= 10179 10167
= 10178 1
+ 10061 10133
+ 10060 10182
+ 10114 10158
+ 10138 10184
= 10185 10167
= 10184 1
+ 10061 10132
+ 10060 10188
+ 10114 10157
+ 10138 10190
= 10191 10167
= 10190 1
+ 10061 10131
+ 10060 10194
+ 10114 10156
+ 10138 10196
= 10197 10167
= 10196 1
+ 10061 10130
+ 10060 10200
+ 10114 10155
+ 10138 10202
= 10203 10167
= 10202 1
+ 10061 10129
+ 10060 10206
+ 10114 10154
+ 10138 10208
= 10209 10167
= 10208 1
+ 10061 10128
+ 10060 10212
+ 10114 10153
+ 10138 10214
= 10215 10167
= 10214 1
+ 10061 10127
+ 10060 10218
+ 10114 10152
+ 10138 10220
= 10221 10167
= 10220 1
+ 10061 10126
+ 10060 10224
+ 10114 10151
+ 10138 10226
= 10227 10167
= 10226 1
+ 10061 10125
+ 10060 10230
+ 10114 10150
+ 10138 10232
= 10233 10167
= 10232 1
+ 10061 10124
+ 10060 10236
+ 10114 10149
+ 10138 10238
= 10239 10167
= 10238 1
+ 10061 10123
+ 10060 10242
+ 10114 10148
+ 10138 10244
= 10245 10167
= 10244 1
+ 10061 10122
+ 10060 10248
+ 10114 10147
+ 10138 10250
= 10251 10167
+ 10114 10167
+ 10114 1
+ 10138 10254
= 10253 10255
+ 1095 8
+ 1095 1
+ 5 10258
= 10257 10259
all 10260
spec 34 10061 2416
spec 10261 10060 10262
spec 10256 10067 10263
refl 10249
law 10265
subst 10252 10248 10069 10264 10266
spec 10256 10122 10263
subst 10247 10249 10070 10267 10268
refl 10243
law 10270
subst 10246 10242 10070 10269 10271
spec 10256 10123 10263
subst 10241 10243 10071 10272 10273
refl 10237
law 10275
subst 10240 10236 10071 10274 10276
spec 10256 10124 10263
subst 10235 10237 10072 10277 10278
refl 10231
law 10280
subst 10234 10230 10072 10279 10281
spec 10256 10125 10263
subst 10229 10231 10073 10282 10283
refl 10225
law 10285
subst 10228 10224 10073 10284 10286
spec 10256 10126 10263
subst 10223 10225 10074 10287 10288
refl 10219
law 10290
subst 10222 10218 10074 10289 10291
spec 10256 10127 10263
subst 10217 10219 10075 10292 10293
refl 10213
law 10295
subst 10216 10212 10075 10294 10296
spec 10256 10128 10263
subst 10211 10213 10076 10297 10298
refl 10207
law 10300
subst 10210 10206 10076 10299 10301
spec 10256 10129 10263
subst 10205 10207 10077 10302 10303
refl 10201
law 10305
subst 10204 10200 10077 10304 10306
spec 10256 10130 10263
subst 10199 10201 10078 10307 10308
refl 10195
law 10310
subst 10198 10194 10078 10309 10311
spec 10256 10131 10263
subst 10193 10195 10079 10312 10313
refl 10189
law 10315
subst 10192 10188 10079 10314 10316
spec 10256 10132 10263
subst 10187 10189 10080 10317 10318
refl 10183
law 10320
subst 10186 10182 10080 10319 10321
spec 10256 10133 10263
subst 10181 10183 10081 10322 10323
refl 10177
law 10325
subst 10180 10176 10081 10324 10326
spec 10256 10134 10263
subst 10175 10177 10082 10327 10328
refl 10171
law 10330
subst 10174 10170 10082 10329 10331
+ 10139 1
= 10333 10255
* 17 9380
* 17 10335
+ 10336 5
+ 10337 1
+ 10336 8
= 10338 10339
all 10340
spec 23 10060 2416
spec 10341 10061 10342
spec 10334 10135 10343
subst 10169 10171 10083 10332 10344
refl 10164
law 10346
subst 10168 10163 10083 10345 10347
+ 10140 1
+ 10138 10333
= 10349 10350
spec 10341 10120 10342
spec 10351 10135 10352
subst 10162 10164 10084 10348 10353
* 17 10105
* 10101 10105
+ 10355 10356
* 127 10117
* 10112 10117
+ 10358 10359
= 10360 1
+ 10121 10356
+ 10140 10359
= 10363 10349
= 10359 1
+ 10060 10066
+ 10060 10366
+ 10060 10367
+ 10060 10368
+ 10060 10369
+ 10060 10370
+ 10060 10371
+ 10060 10372
+ 10060 10373
+ 10060 10374
+ 10060 10375
+ 10060 10376
+ 10121 10377
+ 10138 10145
+ 10138 10379
+ 10138 10380
+ 10138 10381
+ 10138 10382
+ 10138 10383
+ 10138 10384
+ 10138 10385
+ 10138 10386
+ 10138 10387
+ 10138 10388
+ 10138 10389
+ 10140 10390
= 10391 1
+ 10120 10377
+ 10060 10393
+ 10139 10390
+ 10138 10395
= 10396 10167
= 10395 1
+ 10061 10377
+ 10060 10399
+ 10114 10390
+ 10138 10401
= 10402 10167
= 10401 1
+ 10061 10376
+ 10060 10405
+ 10114 10389
+ 10138 10407
= 10408 10167
= 10407 1
+ 10061 10375
+ 10060 10411
+ 10114 10388
+ 10138 10413
= 10414 10167
= 10413 1
+ 10061 10374
+ 10060 10417
+ 10114 10387
+ 10138 10419
= 10420 10167
= 10419 1
+ 10061 10373
+ 10060 10423
+ 10114 10386
+ 10138 10425
= 10426 10167
= 10425 1
+ 10061 10372
+ 10060 10429
+ 10114 10385
+ 10138 10431
= 10432 10167
= 10431 1
+ 10061 10371
+ 10060 10435
+ 10114 10384
+ 10138 10437
= 10438 10167
= 10437 1
+ 10061 10370
+ 10060 10441
+ 10114 10383
+ 10138 10443
= 10444 10167
= 10443 1
+ 10061 10369
+ 10060 10447
+ 10114 10382
+ 10138 10449
= 10450 10167
= 10449 1
+ 10061 10368
+ 10060 10453
+ 10114 10381
+ 10138 10455
= 10456 10167
= 10455 1
+ 10061 10367
+ 10060 10459
+ 10114 10380
+ 10138 10461
= 10462 10167
= 10461 1
+ 10061 10366
+ 10060 10465
+ 10114 10379
+ 10138 10467
= 10468 10167
spec 10256 10066 10263
refl 10466
law 10471
subst 10469 10465 10122 10470 10472
spec 10256 10366 10263
subst 10464 10466 10123 10473 10474
refl 10460
law 10476
subst 10463 10459 10123 10475 10477
spec 10256 10367 10263
subst 10458 10460 10124 10478 10479
refl 10454
law 10481
subst 10457 10453 10124 10480 10482
spec 10256 10368 10263
subst 10452 10454 10125 10483 10484
refl 10448
law 10486
subst 10451 10447 10125 10485 10487
spec 10256 10369 10263
subst 10446 10448 10126 10488 10489
refl 10442
law 10491
subst 10445 10441 10126 10490 10492
spec 10256 10370 10263
subst 10440 10442 10127 10493 10494
refl 10436
law 10496
subst 10439 10435 10127 10495 10497
spec 10256 10371 10263
subst 10434 10436 10128 10498 10499
refl 10430
law 10501
subst 10433 10429 10128 10500 10502
spec 10256 10372 10263
subst 10428 10430 10129 10503 10504
refl 10424
law 10506
subst 10427 10423 10129 10505 10507
spec 10256 10373 10263
subst 10422 10424 10130 10508 10509
refl 10418
law 10511
subst 10421 10417 10130 10510 10512
spec 10256 10374 10263
subst 10416 10418 10131 10513 10514
refl 10412
law 10516
subst 10415 10411 10131 10515 10517
spec 10256 10375 10263
subst 10410 10412 10132 10518 10519
refl 10406
law 10521
subst 10409 10405 10132 10520 10522
spec 10256 10376 10263
subst 10404 10406 10133 10523 10524
refl 10400
law 10526
subst 10403 10399 10133 10525 10527
spec 10334 10377 10343
subst 10398 10400 10134 10528 10529
refl 10394
law 10531
subst 10397 10393 10134 10530 10532
spec 10351 10377 10352
subst 10392 10394 10135 10533 10534
* 10100 10105
+ 10355 10536
* 10111 10117
+ 10358 10538
= 10539 1
+ 10121 10536
+ 10140 10538
= 10542 10349
= 10538 1
+ 10060 10065
+ 10060 10545
+ 10060 10546
+ 10060 10547
+ 10060 10548
+ 10060 10549
+ 10060 10550
+ 10060 10551
+ 10060 10552
+ 10060 10553
+ 10121 10554
+ 10138 10144
+ 10138 10556
+ 10138 10557
+ 10138 10558
+ 10138 10559
+ 10138 10560
+ 10138 10561
+ 10138 10562
+ 10138 10563
+ 10138 10564
+ 10140 10565
= 10566 1
+ 10120 10554
+ 10060 10568
+ 10139 10565
+ 10138 10570
= 10571 10167
= 10570 1
+ 10061 10554
+ 10060 10574
+ 10114 10565
+ 10138 10576
= 10577 10167
= 10576 1
+ 10061 10553
+ 10060 10580
+ 10114 10564
+ 10138 10582
= 10583 10167
= 10582 1
+ 10061 10552
+ 10060 10586
+ 10114 10563
+ 10138 10588
= 10589 10167
= 10588 1
+ 10061 10551
+ 10060 10592
+ 10114 10562
+ 10138 10594
= 10595 10167
= 10594 1
+ 10061 10550
+ 10060 10598
+ 10114 10561
+ 10138 10600
= 10601 10167
= 10600 1
+ 10061 10549
+ 10060 10604
+ 10114 10560
+ 10138 10606
= 10607 10167
= 10606 1
+ 10061 10548
+ 10060 10610
+ 10114 10559
+ 10138 10612
= 10613 10167
= 10612 1
+ 10061 10547
+ 10060 10616
+ 10114 10558
+ 10138 10618
= 10619 10167
= 10618 1
+ 10061 10546
+ 10060 10622
+ 10114 10557
+ 10138 10624
= 10625 10167
= 10624 1
+ 10061 10545
+ 10060 10628
+ 10114 10556
+ 10138 10630
= 10631 10167
spec 10256 10065 10263
refl 10629
law 10634
subst 10632 10628 10366 10633 10635
spec 10256 10545 10263
subst 10627 10629 10367 10636 10637
refl 10623
law 10639
subst 10626 10622 10367 10638 10640
spec 10256 10546 10263
subst 10621 10623 10368 10641 10642
refl 10617
law 10644
subst 10620 10616 10368 10643 10645
spec 10256 10547 10263
subst 10615 10617 10369 10646 10647
refl 10611
law 10649
subst 10614 10610 10369 10648 10650
spec 10256 10548 10263
subst 10609 10611 10370 10651 10652
refl 10605
law 10654
subst 10608 10604 10370 10653 10655
spec 10256 10549 10263
subst 10603 10605 10371 10656 10657
refl 10599
law 10659
subst 10602 10598 10371 10658 10660
spec 10256 10550 10263
subst 10597 10599 10372 10661 10662
refl 10593
law 10664
subst 10596 10592 10372 10663 10665
spec 10256 10551 10263
subst 10591 10593 10373 10666 10667
refl 10587
law 10669
subst 10590 10586 10373 10668 10670
spec 10256 10552 10263
subst 10585 10587 10374 10671 10672
refl 10581
law 10674
subst 10584 10580 10374 10673 10675
spec 10256 10553 10263
subst 10579 10581 10375 10676 10677
refl 10575
law 10679
subst 10578 10574 10375 10678 10680
spec 10334 10554 10343
subst 10573 10575 10376 10681 10682
refl 10569
law 10684
subst 10572 10568 10376 10683 10685
spec 10351 10554 10352
subst 10567 10569 10377 10686 10687
* 10099 10105
+ 10355 10689
* 10110 10117
+ 10358 10691
= 10692 1
+ 10121 10689
+ 10140 10691
= 10695 10349
= 10691 1
+ 10060 10064
+ 10060 10698
+ 10060 10699
+ 10060 10700
+ 10060 10701
+ 10060 10702
+ 10060 10703
+ 10060 10704
+ 10121 10705
+ 10138 10143
+ 10138 10707
+ 10138 10708
+ 10138 10709
+ 10138 10710
+ 10138 10711
+ 10138 10712
+ 10138 10713
+ 10140 10714
= 10715 1
+ 10120 10705
+ 10060 10717
+ 10139 10714
+ 10138 10719
= 10720 10167
= 10719 1
+ 10061 10705
+ 10060 10723
+ 10114 10714
+ 10138 10725
= 10726 10167
= 10725 1
+ 10061 10704
+ 10060 10729
+ 10114 10713
+ 10138 10731
= 10732 10167
= 10731 1
+ 10061 10703
+ 10060 10735
+ 10114 10712
+ 10138 10737
= 10738 10167
= 10737 1
+ 10061 10702
+ 10060 10741
+ 10114 10711
+ 10138 10743
= 10744 10167
= 10743 1
+ 10061 10701
+ 10060 10747
+ 10114 10710
+ 10138 10749
= 10750 10167
= 10749 1
+ 10061 10700
+ 10060 10753
+ 10114 10709
+ 10138 10755
= 10756 10167
= 10755 1
+ 10061 10699
+ 10060 10759
+ 10114 10708
+ 10138 10761
= 10762 10167
= 10761 1
+ 10061 10698
+ 10060 10765
+ 10114 10707
+ 10138 10767
= 10768 10167
spec 10256 10064 10263
refl 10766
law 10771
subst 10769 10765 10545 10770 10772
spec 10256 10698 10263
subst 10764 10766 10546 10773 10774
refl 10760
law 10776
subst 10763 10759 10546 10775 10777
spec 10256 10699 10263
subst 10758 10760 10547 10778 10779
refl 10754
law 10781
subst 10757 10753 10547 10780 10782
spec 10256 10700 10263
subst 10752 10754 10548 10783 10784
refl 10748
law 10786
subst 10751 10747 10548 10785 10787
spec 10256 10701 10263
subst 10746 10748 10549 10788 10789
refl 10742
law 10791
subst 10745 10741 10549 10790 10792
spec 10256 10702 10263
subst 10740 10742 10550 10793 10794
refl 10736
law 10796
subst 10739 10735 10550 10795 10797
spec 10256 10703 10263
subst 10734 10736 10551 10798 10799
refl 10730
law 10801
subst 10733 10729 10551 10800 10802
spec 10256 10704 10263
subst 10728 10730 10552 10803 10804
refl 10724
law 10806
subst 10727 10723 10552 10805 10807
spec 10334 10705 10343
subst 10722 10724 10553 10808 10809
refl 10718
law 10811
subst 10721 10717 10553 10810 10812
spec 10351 10705 10352
subst 10716 10718 10554 10813 10814
* 10098 10105
+ 10355 10816
* 10109 10117
+ 10358 10818
= 10819 1
+ 10121 10816
+ 10140 10818
= 10822 10349
= 10818 1
+ 10060 10063
+ 10060 10825
+ 10060 10826
+ 10060 10827
+ 10060 10828
+ 10060 10829
+ 10121 10830
+ 10138 10142
+ 10138 10832
+ 10138 10833
+ 10138 10834
+ 10138 10835
+ 10138 10836
+ 10140 10837
= 10838 1
+ 10120 10830
+ 10060 10840
+ 10139 10837
+ 10138 10842
= 10843 10167
= 10842 1
+ 10061 10830
+ 10060 10846
+ 10114 10837
+ 10138 10848
= 10849 10167
= 10848 1
+ 10061 10829
+ 10060 10852
+ 10114 10836
+ 10138 10854
= 10855 10167
= 10854 1
+ 10061 10828
+ 10060 10858
+ 10114 10835
+ 10138 10860
= 10861 10167
= 10860 1
+ 10061 10827
+ 10060 10864
+ 10114 10834
+ 10138 10866
= 10867 10167
= 10866 1
+ 10061 10826
+ 10060 10870
+ 10114 10833
+ 10138 10872
= 10873 10167
= 10872 1
+ 10061 10825
+ 10060 10876
+ 10114 10832
+ 10138 10878
= 10879 10167
spec 10256 10063 10263
refl 10877
law 10882
subst 10880 10876 10698 10881 10883
spec 10256 10825 10263
subst 10875 10877 10699 10884 10885
refl 10871
law 10887
subst 10874 10870 10699 10886 10888
spec 10256 10826 10263
subst 10869 10871 10700 10889 10890
refl 10865
law 10892
subst 10868 10864 10700 10891 10893
spec 10256 10827 10263
subst 10863 10865 10701 10894 10895
refl 10859
law 10897
subst 10862 10858 10701 10896 10898
spec 10256 10828 10263
subst 10857 10859 10702 10899 10900
refl 10853
law 10902
subst 10856 10852 10702 10901 10903
spec 10256 10829 10263
subst 10851 10853 10703 10904 10905
refl 10847
law 10907
subst 10850 10846 10703 10906 10908
spec 10334 10830 10343
subst 10845 10847 10704 10909 10910
refl 10841
law 10912
subst 10844 10840 10704 10911 10913
spec 10351 10830 10352
subst 10839 10841 10705 10914 10915
* 10097 10105
+ 10355 10917
* 10108 10117
+ 10358 10919
= 10920 1
+ 10121 10917
+ 10140 10919
= 10923 10349
= 10919 1
+ 10060 10062
+ 10060 10926
+ 10060 10927
+ 10060 10928
+ 10121 10929
+ 10138 10141
+ 10138 10931
+ 10138 10932
+ 10138 10933
+ 10140 10934
= 10935 1
+ 10120 10929
+ 10060 10937
+ 10139 10934
+ 10138 10939
= 10940 10167
= 10939 1
+ 10061 10929
+ 10060 10943
+ 10114 10934
+ 10138 10945
= 10946 10167
= 10945 1
+ 10061 10928
+ 10060 10949
+ 10114 10933
+ 10138 10951
= 10952 10167
= 10951 1
+ 10061 10927
+ 10060 10955
+ 10114 10932
+ 10138 10957
= 10958 10167
= 10957 1
+ 10061 10926
+ 10060 10961
+ 10114 10931
+ 10138 10963
= 10964 10167
spec 10256 10062 10263
refl 10962
law 10967
subst 10965 10961 10825 10966 10968
spec 10256 10926 10263
subst 10960 10962 10826 10969 10970
refl 10956
law 10972
subst 10959 10955 10826 10971 10973
spec 10256 10927 10263
subst 10954 10956 10827 10974 10975
refl 10950
law 10977
subst 10953 10949 10827 10976 10978
spec 10256 10928 10263
subst 10948 10950 10828 10979 10980
refl 10944
law 10982
subst 10947 10943 10828 10981 10983
spec 10334 10929 10343
subst 10942 10944 10829 10984 10985
refl 10938
law 10987
subst 10941 10937 10829 10986 10988
spec 10351 10929 10352
subst 10936 10938 10830 10989 10990
* 10096 10105
+ 10355 10992
* 10107 10117
+ 10358 10994
= 10995 1
+ 10121 10992
+ 10140 10994
= 10998 10349
= 10994 1
+ 10121 10121
+ 10140 10140
= 11002 1
+ 10120 10121
+ 10060 11004
+ 10139 10140
+ 10138 11006
= 11007 10167
= 11006 1
+ 10061 10121
+ 10060 11010
+ 10114 10140
+ 10138 11012
= 11013 10167
= 11012 1
+ 10061 10120
+ 10060 11016
+ 10114 10139
+ 10138 11018
= 11019 10167
spec 10256 10061 10263
refl 11017
law 11022
subst 11020 11016 10926 11021 11023
spec 10256 10120 10263
subst 11015 11017 10927 11024 11025
refl 11011
law 11027
subst 11014 11010 10927 11026 11028
spec 10334 10121 10343
subst 11009 11011 10928 11029 11030
refl 11005
law 11032
subst 11008 11004 10928 11031 11033
spec 10351 10121 10352
subst 11003 11005 10929 11034 11035
+ 10355 10355
+ 10358 10358
= 11038 1
+ 10121 10355
+ 10140 10358
= 11041 10349
= 10358 1
+ 10060 10060
+ 10061 11044
+ 10138 10138
+ 10114 11046
= 11047 1
+ 10061 10060
+ 10060 11049
+ 10114 10138
+ 10138 11051
= 11052 10167
+ 1 10114
= 10254 11054
spec 15 10061 2416
spec 11055 10060 11056
refl 11050
law 11058
subst 11053 11049 10120 11057 11059
spec 10256 10060 10263
subst 11048 11050 10121 11060 11061
* 17 10104
+ 70 11063
* 127 10116
+ 163 11065
= 11066 1
+ 10061 11063
+ 10114 11065
= 11069 10254
= 11065 1
* 17 10103
+ 11072 11072
* 127 10115
+ 11074 11074
= 11075 1
+ 10060 11072
+ 10138 11074
= 11078 10167
= 11074 1
* 17 10061
* 1 11081
* 127 10114
* 5 11083
= 11084 59
= 11083 1
* 10061 17
* 10114 1
* 5 703
= 11088 11089
spec 86 1 2416
spec 85 17 11091
spec 11090 17 11092
* 70 17
* 163 127
= 11095 649
= 703 649
spec 66 17 2416
spec 11097 1 11098
refl 11094
law 11100
subst 11096 70 10061 11099 11101
= 1 11095
* 163 1
* 127 59
= 11104 11105
* 845 1
* 142 59
= 11107 11108
all 11109
spec 86 17 2416
spec 11110 1 11111
spec 11106 17 11112
subst 11103 11094 11081 11113 11101
subst 11086 11094 11087 11102 11114
subst 11086 11087 10059 11093 11115
refl 11082
law 11117
subst 11085 11081 10059 11116 11118
* 10061 10061
spec 11090 10061 11092
* 70 10061
* 163 10114
* 1 10114
= 11123 11124
refl 11122
law 11126
subst 11125 70 10061 11099 11127
= 1 11123
spec 11106 10061 11112
subst 11129 11122 11072 11130 11127
subst 11080 11122 11120 11128 11131
subst 11080 11120 11082 11121 11132
subst 11080 11082 10060 11119 11133
refl 11077
law 11135
subst 11079 11072 10060 11134 11136
+ 1 11074
= 11075 11138
refl 11073
law 11140
subst 11139 11072 10060 11134 11141
subst 11076 11077 11044 11137 11142
+ 10115 1
* 127 11144
+ 11074 703
= 11145 11146
* 142 8
+ 845 847
= 11148 11149
all 11150
spec 74 17 2416
spec 11151 10103 11152
spec 11147 10103 11153
subst 11071 11073 11044 11143 11154
refl 11068
law 11156
subst 11070 11063 11044 11155 11157
+ 1 11065
= 11066 11159
refl 11064
law 11161
subst 11160 70 10061 11099 11162
subst 11067 11068 11045 11158 11163
* 127 8
+ 163 703
= 11165 11166
spec 11151 1 11152
spec 11167 10104 11168
subst 11043 11064 11045 11164 11169
subst 11043 11045 10121 11062 11170
refl 11040
law 11172
subst 11042 10355 10121 11171 11173
+ 1 10358
= 11038 11175
refl 11037
law 11177
subst 11176 10355 10121 11171 11178
subst 11039 11040 11001 11174 11179
* 10107 1
+ 703 703
= 11181 11182
+ 142 5
* 11184 1
+ 847 59
= 11185 11186
all 11187
spec 80 17 2416
spec 11188 17 11189
spec 11183 10105 11190
subst 11000 11037 11001 11180 11191
subst 11000 11001 10929 11036 11192
refl 10997
law 11194
subst 10999 10992 10929 11193 11195
+ 1 10994
= 10995 11197
refl 10993
law 11199
subst 11198 10355 10121 11171 11200
subst 10996 10997 10930 11196 11201
* 10108 1
+ 703 11181
= 11203 11204
spec 11188 10096 11189
spec 11205 10105 11206
subst 10925 10993 10930 11202 11207
subst 10925 10930 10830 10991 11208
refl 10922
law 11210
subst 10924 10917 10830 11209 11211
+ 1 10919
= 10920 11213
refl 10918
law 11215
subst 11214 10355 10121 11171 11216
subst 10921 10922 10831 11212 11217
* 10109 1
+ 703 11203
= 11219 11220
spec 11188 10097 11189
spec 11221 10105 11222
subst 10824 10918 10831 11218 11223
subst 10824 10831 10705 10916 11224
refl 10821
law 11226
subst 10823 10816 10705 11225 11227
+ 1 10818
= 10819 11229
refl 10817
law 11231
subst 11230 10355 10121 11171 11232
subst 10820 10821 10706 11228 11233
* 10110 1
+ 703 11219
= 11235 11236
spec 11188 10098 11189
spec 11237 10105 11238
subst 10697 10817 10706 11234 11239
subst 10697 10706 10554 10815 11240
refl 10694
law 11242
subst 10696 10689 10554 11241 11243
+ 1 10691
= 10692 11245
refl 10690
law 11247
subst 11246 10355 10121 11171 11248
subst 10693 10694 10555 11244 11249
* 10111 1
+ 703 11235
= 11251 11252
spec 11188 10099 11189
spec 11253 10105 11254
subst 10544 10690 10555 11250 11255
subst 10544 10555 10377 10688 11256
refl 10541
law 11258
subst 10543 10536 10377 11257 11259
+ 1 10538
= 10539 11261
refl 10537
law 11263
subst 11262 10355 10121 11171 11264
subst 10540 10541 10378 11260 11265
* 10112 1
+ 703 11251
= 11267 11268
spec 11188 10100 11189
spec 11269 10105 11270
subst 10365 10537 10378 11266 11271
subst 10365 10378 10135 10535 11272
refl 10362
law 11274
subst 10364 10356 10135 11273 11275
+ 1 10359
= 10360 11277
refl 10357
law 11279
subst 11278 10355 10121 11171 11280
subst 10361 10362 10136 11276 11281
* 10113 1
+ 703 11267
= 11283 11284
spec 11188 10101 11189
spec 11285 10105 11286
subst 10119 10357 10136 11282 11287
subst 10119 10136 10084 10354 11288
* 10102 2101
* 10113 10041
= 11291 11283
= 10041 8
= 10040 1
* 10096 2090
* 10107 1532
= 11296 1
+ 2102 2102
* 127 1532
+ 11299 11299
= 11300 1
+ 10103 2102
+ 10115 11299
= 11303 11144
= 11299 1
* 1 70
* 5 163
= 11307 59
refl 11306
law 11309
subst 11308 70 10061 11099 11310
* 10061 1
spec 11090 1 11092
* 70 1
* 163 5
= 11315 64
refl 11314
law 11317
subst 11316 70 10061 11099 11318
= 1 11315
spec 11106 1 11112
subst 11320 11314 2102 11321 11318
subst 11305 11314 11312 11319 11322
subst 11305 11312 11306 11313 11323
subst 11305 11306 10103 11311 11324
refl 11302
law 11326
subst 11304 2102 10103 11325 11327
+ 1 11299
= 11300 11329
refl 11298
law 11331
subst 11330 2102 10103 11325 11332
subst 11301 11302 10104 11328 11333
spec 11183 2090 11190
subst 11297 11298 10104 11334 11335
* 1 1532
= 10040 11337
= 10039 1
* 2617 17
* 2617 127
= 11341 1
* 51 17
+ 11343 11343
* 51 127
+ 11345 11345
= 11346 1
+ 17 11343
+ 127 11345
= 11349 128
spec 56 17 2416
refl 11348
law 11352
subst 11350 11343 17 11351 11353
+ 1 11345
= 11346 11355
refl 11344
law 11357
subst 11356 11343 17 11351 11358
subst 11347 11348 10096 11354 11359
spec 7039 17 7045
subst 11342 11344 10096 11360 11361
= 10039 649
refl 2099
law 11364
subst 11363 371 2617 7326 11365
subst 11339 11340 10096 11362 11366
refl 2100
law 11368
subst 11338 2099 10096 11367 11369
subst 11294 11295 10104 11336 11370
refl 2101
law 11372
subst 11293 2100 10104 11371 11373
refl 11290
law 11375
subst 11292 2101 10105 11374 11376
* 1 10041
= 10091 11378
= 10090 1
* 2619 10096
* 2619 10107
= 11382 1
+ 10096 10100
+ 10107 1
+ 127 128
= 11385 11386
+ 11184 1
+ 142 8
= 11388 11389
all 11390
spec 23 17 2416
spec 11391 17 11392
spec 11387 10100 11393
* 51 10096
* 2618 10096
+ 11395 11396
* 51 10107
* 2618 10107
+ 11398 11399
= 11400 1
+ 10096 11396
+ 10107 11399
= 11403 11385
= 11399 1
+ 10096 10098
spec 11387 10098 11393
* 2617 10096
+ 11395 11408
* 2617 10107
+ 11398 11410
= 11411 1
+ 10096 11408
+ 10107 11410
= 11414 11385
= 11410 1
+ 10096 10096
spec 11387 10096 11393
+ 11395 11395
+ 11398 11398
= 11420 1
+ 10096 11395
+ 10107 11398
= 11423 11385
= 11398 1
* 51 128
+ 11345 55
= 11426 11427
spec 6972 17 6973
spec 11428 17 11429
subst 11425 11344 10096 11360 11430
refl 11422
law 11432
subst 11424 11395 10096 11431 11433
+ 1 11398
= 11420 11435
refl 11419
law 11437
subst 11436 11395 10096 11431 11438
subst 11421 11422 11417 11434 11439
spec 7039 10096 7045
subst 11416 11419 11417 11440 11441
subst 11416 11417 10098 11418 11442
refl 11413
law 11444
subst 11415 11408 10098 11443 11445
+ 1 11410
= 11411 11447
refl 11409
law 11449
subst 11448 11395 10096 11431 11450
subst 11412 11413 11406 11446 11451
spec 7060 10096 7061
subst 11405 11409 11406 11452 11453
subst 11405 11406 10100 11407 11454
refl 11402
law 11456
subst 11404 11396 10100 11455 11457
+ 1 11399
= 11400 11459
refl 11397
law 11461
subst 11460 11395 10096 11431 11462
subst 11401 11402 11384 11458 11463
spec 7076 10096 7077
subst 11383 11397 11384 11464 11465
subst 11383 11384 10102 11394 11466
* 2619 10053
* 2619 10089
= 11469 7074
= 10089 1
* 17 2617
* 127 2617
= 11473 1
* 17 51
+ 11475 11475
* 127 51
+ 11477 11477
= 11478 1
+ 17 11475
+ 127 11477
= 11481 128
spec 53 17 2416
refl 11480
law 11484
subst 11482 11475 17 11483 11485
+ 1 11477
= 11478 11487
refl 11476
law 11489
subst 11488 11475 17 11483 11490
subst 11479 11480 10096 11486 11491
* 127 445
+ 11477 703
= 11493 11494
spec 11151 51 11152
spec 11495 51 11496
subst 11474 11476 10096 11492 11497
= 10089 703
refl 10053
law 11500
subst 11499 371 2617 7326 11501
subst 11471 11472 10096 11498 11502
refl 11468
law 11504
subst 11470 10053 10096 11503 11505
* 1 10089
= 10090 11507
refl 10086
law 11509
subst 11508 2080 2619 7495 11510
subst 11380 11468 11381 11506 11511
subst 11380 11381 10102 11467 11512
refl 10087
law 11514
subst 11379 10086 10102 11513 11515
subst 10095 11290 10106 11377 11516
subst 10095 10106 10084 11289 11517
refl 10088
law 11519
subst 10094 10087 10084 11518 11520
subst 10093 10088 10085 11521 11520
+ 51 10064
* 11523 11523
+ 51 10143
* 11525 11525
= 11526 1
+ 10060 10705
+ 10060 11528
+ 10060 11529
+ 10060 11530
+ 10060 11531
+ 10060 11532
+ 10060 11533
+ 10060 11534
+ 11523 11535
+ 10138 10714
+ 10138 11537
+ 10138 11538
+ 10138 11539
+ 10138 11540
+ 10138 11541
+ 10138 11542
+ 10138 11543
+ 11525 11544
= 11545 1
+ 10064 11535
+ 51 11547
+ 10143 11544
+ 51 11549
= 11550 445
= 11549 1
+ 10060 10135
+ 10060 11553
+ 10061 11554
+ 10138 10160
+ 10138 11556
+ 10114 11557
= 11558 1
+ 10061 11553
+ 10060 11560
+ 10114 11556
+ 10138 11562
= 11563 10167
= 11562 1
spec 10256 10135 10263
subst 11565 10171 10083 10332 11566
refl 11561
law 11568
subst 11564 11560 10083 11567 11569
spec 10256 11553 10263
subst 11559 11561 10084 11570 11571
+ 10063 11535
+ 10061 11573
+ 10142 11544
+ 10114 11575
= 11576 10254
= 11575 1
+ 10060 10377
+ 10060 11579
+ 10060 11580
+ 10060 11581
+ 10061 11582
+ 10138 10390
+ 10138 11584
+ 10138 11585
+ 10138 11586
+ 10114 11587
= 11588 1
+ 10061 11581
+ 10060 11590
+ 10114 11586
+ 10138 11592
= 11593 10167
= 11592 1
+ 10061 11580
+ 10060 11596
+ 10114 11585
+ 10138 11598
= 11599 10167
= 11598 1
+ 10061 11579
+ 10060 11602
+ 10114 11584
+ 10138 11604
= 11605 10167
= 11604 1
spec 10256 10377 10263
subst 11607 10400 10134 10528 11608
refl 11603
law 11610
subst 11606 11602 10134 11609 11611
spec 10256 11579 10263
subst 11601 11603 10135 11612 11613
refl 11597
law 11615
subst 11600 11596 10135 11614 11616
spec 10256 11580 10263
subst 11595 11597 11553 11617 11618
refl 11591
law 11620
subst 11594 11590 11553 11619 11621
spec 10256 11581 10263
subst 11589 11591 11554 11622 11623
+ 10062 11535
+ 10061 11625
+ 10141 11544
+ 10114 11627
= 11628 10254
= 11627 1
+ 10060 10554
+ 10060 11631
+ 10060 11632
+ 10060 11633
+ 10060 11634
+ 10060 11635
+ 10061 11636
+ 10138 10565
+ 10138 11638
+ 10138 11639
+ 10138 11640
+ 10138 11641
+ 10138 11642
+ 10114 11643
= 11644 1
+ 10061 11635
+ 10060 11646
+ 10114 11642
+ 10138 11648
= 11649 10167
= 11648 1
+ 10061 11634
+ 10060 11652
+ 10114 11641
+ 10138 11654
= 11655 10167
= 11654 1
+ 10061 11633
+ 10060 11658
+ 10114 11640
+ 10138 11660
= 11661 10167
= 11660 1
+ 10061 11632
+ 10060 11664
+ 10114 11639
+ 10138 11666
= 11667 10167
= 11666 1
+ 10061 11631
+ 10060 11670
+ 10114 11638
+ 10138 11672
= 11673 10167
= 11672 1
spec 10256 10554 10263
subst 11675 10575 10376 10681 11676
refl 11671
law 11678
subst 11674 11670 10376 11677 11679
spec 10256 11631 10263
subst 11669 11671 10377 11680 11681
refl 11665
law 11683
subst 11668 11664 10377 11682 11684
spec 10256 11632 10263
subst 11663 11665 11579 11685 11686
refl 11659
law 11688
subst 11662 11658 11579 11687 11689
spec 10256 11633 10263
subst 11657 11659 11580 11690 11691
refl 11653
law 11693
subst 11656 11652 11580 11692 11694
spec 10256 11634 10263
subst 11651 11653 11581 11695 11696
refl 11647
law 11698
subst 11650 11646 11581 11697 11699
spec 10256 11635 10263
subst 11645 11647 11582 11700 11701
+ 10061 11535
+ 10061 11703
+ 10114 11544
+ 10114 11705
= 11706 10254
= 11705 1
+ 10061 11534
+ 10060 11709
+ 10114 11543
+ 10138 11711
= 11712 10167
= 11711 1
+ 10061 11533
+ 10060 11715
+ 10114 11542
+ 10138 11717
= 11718 10167
= 11717 1
+ 10061 11532
+ 10060 11721
+ 10114 11541
+ 10138 11723
= 11724 10167
= 11723 1
+ 10061 11531
+ 10060 11727
+ 10114 11540
+ 10138 11729
= 11730 10167
= 11729 1
+ 10061 11530
+ 10060 11733
+ 10114 11539
+ 10138 11735
= 11736 10167
= 11735 1
+ 10061 11529
+ 10060 11739
+ 10114 11538
+ 10138 11741
= 11742 10167
= 11741 1
+ 10061 11528
+ 10060 11745
+ 10114 11537
+ 10138 11747
= 11748 10167
= 11747 1
spec 10256 10705 10263
subst 11750 10724 10553 10808 11751
refl 11746
law 11753
subst 11749 11745 10553 11752 11754
spec 10256 11528 10263
subst 11744 11746 10554 11755 11756
refl 11740
law 11758
subst 11743 11739 10554 11757 11759
spec 10256 11529 10263
subst 11738 11740 11631 11760 11761
refl 11734
law 11763
subst 11737 11733 11631 11762 11764
spec 10256 11530 10263
subst 11732 11734 11632 11765 11766
refl 11728
law 11768
subst 11731 11727 11632 11767 11769
spec 10256 11531 10263
subst 11726 11728 11633 11770 11771
refl 11722
law 11773
subst 11725 11721 11633 11772 11774
spec 10256 11532 10263
subst 11720 11722 11634 11775 11776
refl 11716
law 11778
subst 11719 11715 11634 11777 11779
spec 10256 11533 10263
subst 11714 11716 11635 11780 11781
refl 11710
law 11783
subst 11713 11709 11635 11782 11784
spec 10256 11534 10263
subst 11708 11710 11636 11785 11786
refl 11704
law 11788
subst 11707 11703 11636 11787 11789
+ 10141 1
+ 10114 10254
= 11791 11792
+ 1095 5
+ 11794 1
= 11795 10257
all 11796
spec 23 10061 2416
spec 11797 10061 11798
spec 11793 11535 11799
subst 11630 11704 11637 11790 11800
subst 11630 11637 11582 11702 11801
refl 11626
law 11803
subst 11629 11625 11582 11802 11804
+ 10142 1
+ 10114 11791
= 11806 11807
spec 11797 10062 11798
spec 11808 11535 11809
subst 11578 11626 11583 11805 11810
subst 11578 11583 11554 11624 11811
refl 11574
law 11813
subst 11577 11573 11554 11812 11814
+ 10143 1
+ 10114 11806
= 11816 11817
spec 11797 10063 11798
spec 11818 11535 11819
subst 11552 11574 11555 11815 11820
subst 11552 11555 10084 11572 11821
refl 11548
law 11823
subst 11551 11547 10084 11822 11824
+ 11525 1
+ 51 11816
= 11826 11827
spec 3740 10064 3741
spec 11828 11535 11829
subst 11546 11548 10085 11825 11830
* 51 11523
* 10064 11523
+ 11832 11833
* 51 11525
* 10143 11525
+ 11835 11836
= 11837 1
+ 11523 11833
+ 11525 11836
= 11840 11826
= 11836 1
+ 10060 10121
+ 10060 11843
+ 10060 10830
+ 10060 11845
+ 10060 11846
+ 10060 11847
+ 10060 11848
+ 10060 11849
+ 11844 11850
+ 10138 10140
+ 10138 11852
+ 10138 10837
+ 10138 11854
+ 10138 11855
+ 10138 11856
+ 10138 11857
+ 10138 11858
+ 11853 11859
= 11860 1
+ 11843 11850
+ 10060 11862
+ 11852 11859
+ 10138 11864
= 11865 10167
= 11864 1
+ 10121 11850
+ 10060 11868
+ 10140 11859
+ 10138 11870
= 11871 10167
= 11870 1
+ 10120 11850
+ 10060 11874
+ 10139 11859
+ 10138 11876
= 11877 10167
= 11876 1
+ 10061 11850
+ 10060 11880
+ 10114 11859
+ 10138 11882
= 11883 10167
= 11882 1
+ 10061 11849
+ 10060 11886
+ 10114 11858
+ 10138 11888
= 11889 10167
= 11888 1
+ 10061 11848
+ 10060 11892
+ 10114 11857
+ 10138 11894
= 11895 10167
= 11894 1
+ 10061 11847
+ 10060 11898
+ 10114 11856
+ 10138 11900
= 11901 10167
= 11900 1
+ 10061 11846
+ 10060 11904
+ 10114 11855
+ 10138 11906
= 11907 10167
= 11906 1
+ 10061 11845
+ 10060 11910
+ 10114 11854
+ 10138 11912
= 11913 10167
= 11912 1
spec 10256 10830 10263
subst 11915 10847 10704 10909 11916
refl 11911
law 11918
subst 11914 11910 10704 11917 11919
spec 10256 11845 10263
subst 11909 11911 10705 11920 11921
refl 11905
law 11923
subst 11908 11904 10705 11922 11924
spec 10256 11846 10263
subst 11903 11905 11528 11925 11926
refl 11899
law 11928
subst 11902 11898 11528 11927 11929
spec 10256 11847 10263
subst 11897 11899 11529 11930 11931
refl 11893
law 11933
subst 11896 11892 11529 11932 11934
spec 10256 11848 10263
subst 11891 11893 11530 11935 11936
refl 11887
law 11938
subst 11890 11886 11530 11937 11939
spec 10256 11849 10263
subst 11885 11887 11531 11940 11941
refl 11881
law 11943
subst 11884 11880 11531 11942 11944
spec 10334 11850 10343
subst 11879 11881 11532 11945 11946
refl 11875
law 11948
subst 11878 11874 11532 11947 11949
spec 10351 11850 10352
subst 11873 11875 11533 11950 11951
refl 11869
law 11953
subst 11872 11868 11533 11952 11954
+ 11852 1
+ 10138 10349
= 11956 11957
spec 10341 10121 10342
spec 11958 11850 11959
subst 11867 11869 11534 11955 11960
refl 11863
law 11962
subst 11866 11862 11534 11961 11963
+ 11853 1
+ 10138 11956
= 11965 11966
spec 10341 11843 10342
spec 11967 11850 11968
subst 11861 11863 11535 11964 11969
* 10061 11523
* 10063 11523
+ 11971 11972
* 10114 11525
* 10142 11525
+ 11974 11975
= 11976 1
+ 11844 11972
+ 11853 11975
= 11979 11965
= 11975 1
+ 10060 10929
+ 10060 11982
+ 10060 11983
+ 10060 11984
+ 11844 11985
+ 10138 10934
+ 10138 11987
+ 10138 11988
+ 10138 11989
+ 11853 11990
= 11991 1
+ 11843 11985
+ 10060 11993
+ 11852 11990
+ 10138 11995
= 11996 10167
= 11995 1
+ 10121 11985
+ 10060 11999
+ 10140 11990
+ 10138 12001
= 12002 10167
= 12001 1
+ 10120 11985
+ 10060 12005
+ 10139 11990
+ 10138 12007
= 12008 10167
= 12007 1
+ 10061 11985
+ 10060 12011
+ 10114 11990
+ 10138 12013
= 12014 10167
= 12013 1
+ 10061 11984
+ 10060 12017
+ 10114 11989
+ 10138 12019
= 12020 10167
= 12019 1
+ 10061 11983
+ 10060 12023
+ 10114 11988
+ 10138 12025
= 12026 10167
= 12025 1
+ 10061 11982
+ 10060 12029
+ 10114 11987
+ 10138 12031
= 12032 10167
= 12031 1
spec 10256 10929 10263
subst 12034 10944 10829 10984 12035
refl 12030
law 12037
subst 12033 12029 10829 12036 12038
spec 10256 11982 10263
subst 12028 12030 10830 12039 12040
refl 12024
law 12042
subst 12027 12023 10830 12041 12043
spec 10256 11983 10263
subst 12022 12024 11845 12044 12045
refl 12018
law 12047
subst 12021 12017 11845 12046 12048
spec 10256 11984 10263
subst 12016 12018 11846 12049 12050
refl 12012
law 12052
subst 12015 12011 11846 12051 12053
spec 10334 11985 10343
subst 12010 12012 11847 12054 12055
refl 12006
law 12057
subst 12009 12005 11847 12056 12058
spec 10351 11985 10352
subst 12004 12006 11848 12059 12060
refl 12000
law 12062
subst 12003 11999 11848 12061 12063
spec 11958 11985 11959
subst 11998 12000 11849 12064 12065
refl 11994
law 12067
subst 11997 11993 11849 12066 12068
spec 11967 11985 11968
subst 11992 11994 11850 12069 12070
* 10062 11523
+ 11971 12072
* 10141 11525
+ 11974 12074
= 12075 1
+ 11844 12072
+ 11853 12074
= 12078 11965
= 12074 1
+ 11844 11844
+ 11853 11853
= 12082 1
+ 11843 11844
+ 10060 12084
+ 11852 11853
+ 10138 12086
= 12087 10167
= 12086 1
+ 10121 11844
+ 10060 12090
+ 10140 11853
+ 10138 12092
= 12093 10167
= 12092 1
+ 10120 11844
+ 10060 12096
+ 10139 11853
+ 10138 12098
= 12099 10167
= 12098 1
+ 10061 11844
+ 10060 12102
+ 10114 11853
+ 10138 12104
= 12105 10167
= 12104 1
+ 10061 11843
+ 10060 12108
+ 10114 11852
+ 10138 12110
= 12111 10167
= 12110 1
spec 10256 10121 10263
subst 12113 11011 10928 11029 12114
refl 12109
law 12116
subst 12112 12108 10928 12115 12117
spec 10256 11843 10263
subst 12107 12109 10929 12118 12119
refl 12103
law 12121
subst 12106 12102 10929 12120 12122
spec 10334 11844 10343
subst 12101 12103 11982 12123 12124
refl 12097
law 12126
subst 12100 12096 11982 12125 12127
spec 10351 11844 10352
subst 12095 12097 11983 12128 12129
refl 12091
law 12131
subst 12094 12090 11983 12130 12132
spec 11958 11844 11959
subst 12089 12091 11984 12133 12134
refl 12085
law 12136
subst 12088 12084 11984 12135 12137
spec 11967 11844 11968
subst 12083 12085 11985 12138 12139
+ 11971 11971
+ 11974 11974
= 12142 1
+ 11844 11971
+ 11853 11974
= 12145 11965
= 11974 1
+ 10060 11044
+ 10060 12148
+ 10061 12149
+ 10138 11046
+ 10138 12151
+ 10114 12152
= 12153 1
+ 10061 12148
+ 10060 12155
+ 10114 12151
+ 10138 12157
= 12158 10167
= 12157 1
+ 10060 11045
+ 10138 11047
= 12162 10167
refl 12161
law 12164
subst 12163 11045 10121 11062 12165
spec 10256 11044 10263
subst 12160 12161 11843 12166 12167
refl 12156
law 12169
subst 12159 12155 11843 12168 12170
spec 10256 12148 10263
subst 12154 12156 11844 12171 12172
* 10061 51
* 10061 10064
+ 12174 12175
* 10114 51
* 10114 10143
+ 12177 12178
= 12179 1
+ 10061 12175
+ 10114 12178
= 12182 10254
= 12178 1
* 10061 10063
+ 11120 12185
* 10114 10114
* 10114 10142
+ 12187 12188
= 12189 1
+ 10060 12185
+ 10138 12188
= 12192 10167
= 12188 1
* 10061 10062
+ 11120 12195
* 10114 10141
+ 12187 12197
= 12198 1
+ 10060 12195
+ 10138 12197
= 12201 10167
= 12197 1
+ 11120 11120
+ 12187 12187
= 12205 1
+ 10060 11120
+ 10138 12187
= 12208 10167
= 12187 1
subst 12210 11082 10060 11119 11121
refl 12207
law 12212
subst 12209 11120 10060 12211 12213
+ 1 12187
= 12205 12215
refl 12204
law 12217
subst 12216 11120 10060 12211 12218
subst 12206 12207 11044 12214 12219
* 10114 10254
+ 12187 11088
= 12221 12222
* 1095 8
* 1095 5
* 1095 1
+ 12225 12226
= 12224 12227
all 12228
spec 74 10061 2416
spec 12229 10061 12230
spec 12223 10061 12231
subst 12203 12204 11044 12220 12232
refl 12200
law 12234
subst 12202 12195 11044 12233 12235
+ 1 12197
= 12198 12237
refl 12196
law 12239
subst 12238 11120 10060 12211 12240
subst 12199 12200 12148 12236 12241
spec 12223 10062 12231
subst 12194 12196 12148 12242 12243
refl 12191
law 12245
subst 12193 12185 12148 12244 12246
+ 1 12188
= 12189 12248
refl 12186
law 12250
subst 12249 11120 10060 12211 12251
subst 12190 12191 12149 12247 12252
spec 12223 10063 12231
subst 12184 12186 12149 12253 12254
refl 12181
law 12256
subst 12183 12175 12149 12255 12257
+ 1 12178
= 12179 12259
spec 53 10061 2416
refl 12176
law 12262
subst 12260 12174 10061 12261 12263
subst 12180 12181 12150 12258 12264
* 10114 445
+ 12177 11088
= 12266 12267
spec 12229 51 12230
spec 12268 10064 12269
subst 12147 12176 12150 12265 12270
subst 12147 12150 11844 12173 12271
refl 12144
law 12273
subst 12146 11971 11844 12272 12274
+ 1 11974
= 12142 12276
refl 12141
law 12278
subst 12277 11971 11844 12272 12279
subst 12143 12144 12081 12275 12280
* 10141 1
+ 11088 11088
= 12282 12283
* 11794 1
+ 12226 59
= 12285 12286
all 12287
spec 80 10061 2416
spec 12288 10061 12289
spec 12284 11523 12290
subst 12080 12141 12081 12281 12291
subst 12080 12081 11985 12140 12292
refl 12077
law 12294
subst 12079 12072 11985 12293 12295
+ 1 12074
= 12075 12297
refl 12073
law 12299
subst 12298 11971 11844 12272 12300
subst 12076 12077 11986 12296 12301
* 10142 1
+ 11088 12282
= 12303 12304
spec 12288 10062 12289
spec 12305 11523 12306
subst 11981 12073 11986 12302 12307
subst 11981 11986 11850 12071 12308
refl 11978
law 12310
subst 11980 11972 11850 12309 12311
+ 1 11975
= 11976 12313
refl 11973
law 12315
subst 12314 11971 11844 12272 12316
subst 11977 11978 11851 12312 12317
* 10143 1
+ 11088 12303
= 12319 12320
spec 12288 10063 12289
spec 12321 11523 12322
subst 11842 11973 11851 12318 12323
subst 11842 11851 11535 11970 12324
refl 11839
law 12326
subst 11841 11833 11535 12325 12327
+ 1 11836
= 11837 12329
= 11835 1
* 51 10064
+ 6911 12332
* 51 10143
+ 6911 12334
= 12335 1
+ 51 12332
+ 51 12334
= 12338 445
= 12334 1
* 51 10061
* 51 10063
+ 12341 12342
* 51 10114
* 51 10142
+ 12344 12345
= 12346 1
+ 10061 12342
+ 10114 12345
= 12349 10254
= 12345 1
* 51 10062
+ 12341 12352
* 51 10141
+ 12344 12354
= 12355 1
+ 10061 12352
+ 10114 12354
= 12358 10254
= 12354 1
+ 12341 12341
+ 12344 12344
= 12362 1
+ 10061 12341
+ 10114 12344
= 12365 10254
spec 56 10061 2416
refl 12364
law 12368
subst 12366 12341 10061 12367 12369
+ 1 12344
= 12362 12371
refl 12361
law 12373
subst 12372 12341 10061 12367 12374
subst 12363 12364 10062 12370 12375
* 51 10254
+ 12344 55
= 12377 12378
spec 6972 10061 6973
spec 12379 10061 12380
subst 12360 12361 10062 12376 12381
refl 12357
law 12383
subst 12359 12352 10062 12382 12384
+ 1 12354
= 12355 12386
refl 12353
law 12388
subst 12387 12341 10061 12367 12389
subst 12356 12357 10063 12385 12390
spec 12379 10062 12380
subst 12351 12353 10063 12391 12392
refl 12348
law 12394
subst 12350 12342 10063 12393 12395
+ 1 12345
= 12346 12397
refl 12343
law 12399
subst 12398 12341 10061 12367 12400
subst 12347 12348 10064 12396 12401
spec 12379 10063 12380
subst 12340 12343 10064 12402 12403
refl 12337
law 12405
subst 12339 12332 10064 12404 12406
+ 1 12334
= 12335 12408
refl 12333
law 12410
subst 12409 6911 51 7017 12411
subst 12336 12337 11523 12407 12412
spec 7024 10064 7025
subst 12331 12333 11523 12413 12414
refl 11834
law 12416
subst 12330 11832 11523 12415 12417
subst 11838 11839 11536 12328 12418
* 11525 1
+ 55 12319
= 12420 12421
spec 7043 10064 7044
spec 12422 11523 12423
subst 11527 11834 11536 12419 12424
subst 11527 11536 10085 11831 12425
* 11523 9848
* 11525 10048
= 12428 12420
= 10048 445
= 2286 1
* 10098 1
* 10109 5
= 12433 1
* 10097 1
+ 70 12435
* 10108 5
+ 163 12437
= 12438 1
+ 10061 12435
+ 10114 12437
= 12441 10254
= 12437 1
* 10096 1
+ 70 12444
* 10107 5
+ 163 12446
= 12447 1
+ 10061 12444
+ 10114 12446
= 12450 10254
= 12446 1
+ 70 70
+ 163 163
= 12454 1
+ 10061 70
+ 10114 163
= 12457 10254
refl 12456
law 12459
subst 12458 70 10061 11099 12460
+ 1 163
= 12454 12462
refl 12453
law 12464
subst 12463 70 10061 11099 12465
subst 12455 12456 10062 12461 12466
spec 11183 1 11190
subst 12452 12453 10062 12467 12468
refl 12449
law 12470
subst 12451 12444 10062 12469 12471
+ 1 12446
= 12447 12473
refl 12445
law 12475
subst 12474 70 10061 11099 12476
subst 12448 12449 10063 12472 12477
spec 11205 1 11206
subst 12443 12445 10063 12478 12479
refl 12440
law 12481
subst 12442 12435 10063 12480 12482
+ 1 12437
= 12438 12484
refl 12436
law 12486
subst 12485 70 10061 11099 12487
subst 12439 12440 10064 12483 12488
spec 11221 1 11222
subst 12434 12436 10064 12489 12490
= 2286 64
= 2285 1
* 2619 17
* 2619 127
= 12495 1
* 2618 17
+ 11343 12497
* 2618 127
+ 11345 12499
= 12500 1
+ 17 12497
+ 127 12499
= 12503 128
= 12499 1
+ 11343 11340
+ 11345 11341
= 12507 1
+ 17 11340
+ 127 11341
= 12510 128
refl 12509
law 12512
subst 12511 11340 10096 11362 12513
+ 1 11341
= 12507 12515
refl 12506
law 12517
subst 12516 11343 17 11351 12518
subst 12508 12509 10097 12514 12519
spec 7060 17 7061
subst 12505 12506 10097 12520 12521
refl 12502
law 12523
subst 12504 12497 10097 12522 12524
+ 1 12499
= 12500 12526
refl 12498
law 12528
subst 12527 11343 17 11351 12529
subst 12501 12502 10098 12525 12530
spec 7076 17 7077
subst 12496 12498 10098 12531 12532
= 2285 649
refl 2141
law 12535
subst 12534 2080 2619 7495 12536
subst 12493 12494 10098 12533 12537
refl 9847
law 12539
subst 12492 2141 10098 12538 12540
subst 12431 12432 10064 12491 12541
refl 9848
law 12543
subst 12430 9847 10064 12542 12544
refl 12427
law 12546
subst 12429 9848 11523 12545 12547
* 1 10048
= 10049 12549
* 9848 9848
refl 12551
law 12552
subst 12550 9848 11523 12545 12553
subst 10058 12427 11524 12548 12554
subst 10058 11524 10085 12426 12555
subst 10058 10085 10088 11522 12556
subst 10052 10053 255 10057 12557
subst 10046 9848 5 10047 12558
subst 10044 1532 127 10045 12559
mp 10037 10038 12560
intro 12561
mp 10034 2416 12562
intro 12563
gen 12564
mp 9851 10027 12565
intro 12566
dne 12567
intro 12568
= 2316 2231
imp 12570 89
all 12571
imp 12572 89
+ 2236 2314
= 17 12574
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
imp 12573 12579
imp 12580 89
imp 12581 89
imp 9449 12582
imp 12583 89
imp 12584 89
imp 387 12585
imp 12586 89
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
all 12591
imp 12592 89
imp 9449 2245
imp 12594 89
imp 12595 89
imp 387 12596
imp 12597 89
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
all 12602
imp 12603 89
= 184 9756
imp 12605 89
all 12606
imp 12607 89
imp 12608 2017
all 12609
all 12610
* 2345 5
s 12612
= 9582 12613
imp 12614 89
all 12615
imp 12616 89
* 1 12613
+ 12618 392
= 17 12619
imp 12620 89
all 12621
imp 12622 89
imp 12623 89
imp 12617 12624
imp 12625 89
imp 12626 89
imp 12611 12627
imp 12628 89
imp 12629 89
imp 387 12630
imp 12631 89
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
all 12636
imp 12637 89
= 416 12613
imp 12639 89
all 12640
imp 12641 89
+ 12618 127
= 17 12643
imp 12644 89
all 12645
imp 12646 89
imp 12647 89
imp 12642 12648
imp 12649 89
imp 12650 89
imp 12611 12651
imp 12652 89
imp 12653 89
imp 387 12654
imp 12655 89
imp 12656 89
all 12657
imp 12658 89
imp 12659 89
all 12660
imp 12661 89
imp 12662 9618
imp 12638 12663
= 184 9880
imp 12665 89
all 12666
imp 12667 89
* 5 9756
s 12669
+ 12670 1
= 12671 398
imp 12672 89
all 12673
imp 12674 89
+ 403 12669
= 142 12676
imp 12677 89
all 12678
imp 12679 89
imp 12680 89
imp 12675 12681
imp 12682 89
imp 322 12683
imp 12668 12684
all 12685
all 12686
* 9678 5
s 12688
= 254 12689
imp 12690 89
all 12691
imp 12692 89
* 1 12689
+ 12694 142
= 17 12695
imp 12696 89
all 12697
imp 12698 89
imp 12699 89
imp 12693 12700
imp 12701 89
imp 12702 89
imp 12687 12703
imp 12704 89
imp 12705 89
imp 387 12706
imp 12707 89
imp 12708 89
all 12709
imp 12710 89
imp 12711 89
all 12712
imp 12713 89
= 416 12689
imp 12715 89
all 12716
imp 12717 89
+ 12694 127
= 17 12719
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
imp 12718 12724
imp 12725 89
imp 12726 89
imp 12687 12727
imp 12728 89
imp 12729 89
imp 387 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
imp 12735 89
all 12736
imp 12737 89
imp 12738 119
imp 12714 12739
all 12740
* 5 9880
s 12742
+ 12743 1
= 12744 398
imp 12745 89
all 12746
imp 12747 89
+ 403 12742
= 142 12749
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
imp 12748 12754
imp 12755 89
imp 322 12756
imp 601 12757
all 12758
all 12759
imp 12760 1893
imp 12761 89
imp 12762 89
imp 387 12763
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
imp 12768 89
all 12769
imp 12770 89
imp 12760 637
imp 12772 89
imp 12773 89
imp 387 12774
imp 12775 89
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
all 12780
imp 12781 89
imp 12782 119
imp 12771 12783
all 12784
all 12785
spec 1961 127 2416
spec 12786 142 12787
spec 12741 17 12788
spec 12664 2090 12789
mp 12604 12790 2416
imp 1307 2017
all 12792
all 12793
= 9382 1909
imp 12795 89
all 12796
imp 12797 89
+ 1914 9380
= 17 12799
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
imp 12798 12804
imp 12805 89
imp 12806 89
imp 12794 12807
imp 12808 89
imp 12809 89
imp 387 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
all 12816
imp 12817 89
= 10096 1
subst 2556 142 1862 2416 2558
= 1 10053
= 10053 1
* 5 2617
= 11472 1
+ 7197 7197
= 11476 1
+ 5 7197
= 11480 25
spec 53 5 2416
refl 12827
law 12830
subst 12828 7197 5 12829 12831
+ 1 11475
= 11476 12833
refl 12825
law 12835
subst 12834 7197 5 12829 12836
subst 12826 12827 7151 12832 12837
* 17 445
+ 11475 70
= 12839 12840
all 11167
spec 74 5 2416
spec 12842 51 12843
spec 12841 51 12844
subst 12824 12825 7151 12838 12845
= 10053 70
refl 1862
law 12848
subst 12847 371 2617 7326 12849
subst 12822 12823 7151 12846 12850
subst 12821 1862 7151 12851 12849
subst 12819 1862 142 12820 12852
+ 550 550
= 184 12854
imp 12855 89
all 12856
imp 12857 89
imp 12858 2017
all 12859
all 12860
s 946
+ 12862 1
+ 255 255
s 12864
* 12865 5
s 12866
= 12863 12867
imp 12868 89
all 12869
imp 12870 89
* 1 12867
+ 12872 946
= 17 12873
imp 12874 89
all 12875
imp 12876 89
imp 12877 89
imp 12871 12878
imp 12879 89
imp 12880 89
imp 12861 12881
imp 12882 89
imp 12883 89
imp 387 12884
imp 12885 89
imp 12886 89
all 12887
imp 12888 89
imp 12889 89
all 12890
imp 12891 89
imp 2208 12892
imp 1746 12684
all 12894
all 12895
imp 12896 1819
imp 12897 89
imp 12898 89
imp 387 12899
imp 12900 89
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
imp 2036 12684
all 12908
all 12909
imp 12910 2060
imp 12911 89
imp 12912 89
imp 387 12913
imp 12914 89
imp 12915 89
all 12916
imp 12917 89
imp 12918 89
all 12919
imp 12920 89
imp 12907 12921
all 12922
imp 1746 12757
all 12924
all 12925
imp 12926 1819
imp 12927 89
imp 12928 89
imp 387 12929
imp 12930 89
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
all 12935
imp 12936 89
+ 1785 392
= 184 12938
imp 12939 89
all 12940
imp 12941 89
imp 12942 12757
all 12943
all 12944
+ 550 142
s 12946
* 12947 5
s 12948
= 2042 12949
imp 12950 89
all 12951
imp 12952 89
* 1 12949
+ 12954 2040
= 17 12955
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
imp 12953 12960
imp 12961 89
imp 12962 89
imp 12945 12963
imp 12964 89
imp 12965 89
imp 387 12966
imp 12967 89
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
all 12972
imp 12973 89
imp 12937 12974
all 12975
all 12976
imp 2208 12977
* 5 9923
s 12979
+ 12980 1
= 12981 398
imp 12982 89
all 12983
imp 12984 89
+ 403 12979
= 142 12986
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
imp 12985 12991
imp 12992 89
imp 322 12993
imp 1746 12994
all 12995
all 12996
imp 12997 1819
imp 12998 89
imp 12999 89
imp 387 13000
imp 13001 89
imp 13002 89
all 13003
imp 13004 89
imp 13005 89
all 13006
imp 13007 89
imp 2036 12994
all 13009
all 13010
imp 13011 2060
imp 13012 89
imp 13013 89
imp 387 13014
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
imp 13019 89
all 13020
imp 13021 89
imp 13008 13022
all 13023
all 13024
imp 12907 13025
all 13026
spec 2077 127 2416
spec 13027 5 13028
spec 12978 1 13029
mp 9838 13030 2416
spec 12923 5 13031
spec 12893 1 13032
mp 9838 13033 2416
subst 12818 7151 142 12853 13034
mp 12593 12791 13035
mp 9846 12569 13036
mp 2524 2416 13037
intro 13038
gen 13039
mp 9840 9845 13040
intro 13041
dne 13042
intro 13043
mp 9714 2416 2416
intro 13045
intro 13046
mp 9716 2416 13047
intro 13048
dne 13049
mp 9714 13044 13050
intro 13051
mp 9713 2416 2416
intro 13053
intro 13054
mp 9716 2416 13055
intro 13056
dne 13057
mp 9713 13052 13058
intro 13059
mp 9717 13060 2416
mp 2509 2416 13061
intro 13062
gen 13063
mp 9719 9824 13064
intro 13065
dne 13066
intro 13067
intro 13068
intro 13069
gen 13070
gen 13071
gen 13072
intro 13073
gen 13074
mp 2468 9677 13075
mp 2409 2426 13076
intro 13077
imp 1966 412
all 13079
all 13080
imp 13081 1984
imp 13082 89
imp 13083 89
imp 387 13084
imp 13085 89
imp 13086 89
all 13087
imp 13088 89
imp 13089 89
all 13090
imp 13091 89
imp 2310 412
all 13093
all 13094
* 127 142
s 13096
+ 13097 1
= 13098 2318
imp 13099 89
all 13100
imp 13101 89
+ 2323 13096
= 17 13103
imp 13104 89
all 13105
imp 13106 89
imp 13107 89
imp 13102 13108
imp 13109 89
imp 13110 89
imp 13095 13111
imp 13112 89
imp 13113 89
imp 387 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
imp 13119 89
all 13120
imp 13121 89
imp 13092 13122
spec 1860 1 2416
spec 1859 51 13124
spec 13123 1 13125
spec 1995 1 2416
mp 1995 13126 13127
gen 13128
mp 2344 13078 13129
intro 13130
* 2285 1462
+ 51 13132
= 5 13133
imp 13134 89
all 13135
imp 12608 1877
all 13137
all 13138
imp 13139 12627
imp 13140 89
imp 13141 89
imp 387 13142
imp 13143 89
imp 13144 89
all 13145
imp 13146 89
imp 13147 89
all 13148
imp 13149 89
imp 2164 2126
all 13151
all 13152
imp 13153 9433
imp 13154 89
imp 13155 89
imp 387 13156
imp 13157 89
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
all 13162
imp 13163 89
* 2503 1462
+ 51 13165
= 5 13166
imp 13167 89
all 13168
imp 13169 89
imp 13164 13170
imp 13150 13171
imp 12668 1877
all 13173
all 13174
imp 13175 12703
imp 13176 89
imp 13177 89
imp 387 13178
imp 13179 89
imp 13180 89
all 13181
imp 13182 89
imp 13183 89
all 13184
imp 13185 89
imp 13186 2148
all 13187
spec 2151 142 2416
spec 13188 17 13189
spec 13172 1 13190
mp 2256 13191 2416
mp 2284 13192 2416
= 1448 1462
imp 13194 89
all 13195
imp 13196 89
spec 2154 1462 2416
= 1462 1462
spec 13195 1 2416
mp 13199 13200 7332
intro 13201
mp 13197 13198 13202
* 2503 371
* 13204 1
* 2503 1448
= 13205 13206
imp 13207 89
all 13208
imp 13209 89
= 2285 0
imp 13211 89
= 2503 0
imp 13213 89
* 2518 371
* 13215 1
* 2518 5
= 13216 13217
imp 13218 89
all 13219
imp 13220 89
imp 13221 1195
imp 13214 13222
= 2518 0
imp 13224 89
* 10028 17
* 13226 1
* 10028 5
= 13227 13228
imp 13229 89
all 13230
imp 13231 89
imp 13232 460
imp 13225 13233
all 13234
spec 1067 2285 2416
spec 13235 371 13236
spec 13223 1462 13237
= 0 2285
= 445 2503
imp 13240 89
all 13241
imp 13242 89
= 0 1
imp 13244 89
imp 449 13245
spec 204 0 2416
spec 13246 2285 13247
= 445 2080
imp 13249 89
all 13250
imp 13251 89
= 445 2081
imp 13253 89
all 13254
imp 13255 89
imp 449 13256
imp 13252 13257
spec 1512 2080 2416
spec 13258 127 13259
= 445 51
imp 13261 89
all 13262
imp 13263 89
imp 449 449
imp 13264 13265
imp 123 449
imp 727 13267
all 13268
spec 140 51 2416
spec 13269 51 13270
spec 13266 2080 13271
spec 520 0 2416
mp 13264 13272 13273
+ 51 2079
= 13275 2080
spec 13250 2079 2416
= 13275 1
= 1 2080
subst 13279 2080 2619 7495 7492
= 13275 445
refl 13275
law 13282
subst 13281 2079 2618 7490 13283
subst 13278 2619 2080 13280 13284
mp 13276 13277 13285
intro 13286
mp 13252 13274 13287
mp 13252 13260 13288
imp 13175 12727
imp 13290 89
imp 13291 89
imp 387 13292
imp 13293 89
imp 13294 89
all 13295
imp 13296 89
imp 13297 89
all 13298
imp 13299 89
imp 13300 449
imp 1746 1877
all 13302
all 13303
imp 13304 1819
imp 13305 89
imp 13306 89
imp 387 13307
imp 13308 89
imp 13309 89
all 13310
imp 13311 89
imp 13312 89
all 13313
imp 13314 89
imp 13315 449
all 13316
spec 2159 371 2416
spec 520 51 2416
mp 1165 13318 13319
spec 13317 255 13320
spec 13301 127 13321
mp 13150 13322 2416
mp 1005 13289 13323
mp 13243 13248 13324
= 1 2503
refl 2285
law 13327
subst 13326 2285 0 2416 13328
mp 13239 13325 13329
intro 13330
mp 13212 13238 13331
+ 2099 51
* 2518 13333
* 13215 5
+ 13334 13335
+ 0 13216
= 13336 13337
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
all 13342
imp 13343 89
* 10028 371
* 13345 5
+ 17 13346
* 13345 1
+ 0 13348
= 13347 13349
imp 13350 89
all 13351
imp 13352 89
imp 13353 89
all 13354
imp 13355 89
= 13216 5
imp 13357 89
all 13358
imp 13359 89
imp 13356 13360
* 2285 371
spec 810 13362 2416
spec 13361 13132 13363
+ 51 13334
+ 13365 13335
+ 7313 13216
= 13366 13367
imp 13368 89
all 13369
imp 13370 89
imp 13371 89
all 13372
imp 13373 89
+ 10039 51
* 10028 13375
+ 17 13376
+ 13377 13346
+ 17 0
+ 13379 13348
= 13378 13380
imp 13381 89
all 13382
imp 13383 89
imp 13384 89
all 13385
imp 13386 89
+ 13376 13346
= 13388 13349
imp 13389 89
all 13390
imp 13391 89
imp 13392 89
all 13393
imp 13394 89
imp 13387 13395
* 2080 550
* 371 142
+ 13398 51
* 13397 13399
+ 17 13400
* 13397 371
* 13402 5
+ 13401 13403
* 13402 1
+ 1204 13405
= 13404 13406
imp 13407 89
all 13408
imp 13409 89
imp 13410 89
all 13411
imp 13412 89
+ 13400 13403
+ 127 13405
= 13414 13415
imp 13416 89
all 13417
imp 13418 89
imp 13419 89
all 13420
imp 13421 89
imp 13413 13422
all 13423
* 2080 602
* 13425 371
* 13426 5
+ 1202 13427
* 13426 1
+ 1204 13429
= 13428 13430
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
all 13435
imp 13436 89
+ 142 13427
+ 127 13429
= 13438 13439
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
all 13444
imp 13445 89
imp 13437 13446
all 13447
all 13448
spec 1216 13362 2416
spec 13449 13132 13450
spec 13424 0 13451
spec 13396 51 13452
+ 51 13376
+ 13454 13346
+ 17 13348
= 13455 13456
imp 13457 89
all 13458
imp 13459 89
imp 13460 89
all 13461
imp 13462 89
= 1 7313
refl 7313
law 13465
subst 13464 7313 51 7317 13466
+ 51 13348
= 13347 13468
imp 13469 89
all 13470
imp 13471 89
imp 13472 89
all 13473
imp 13474 89
* 2503 5
+ 127 13476
= 13477 2505
imp 13478 89
all 13479
imp 13480 89
imp 13481 89
all 13482
imp 13483 89
= 13205 2285
imp 13485 89
all 13486
imp 13487 89
= 13216 2503
imp 13489 89
all 13490
imp 13491 89
+ 142 13217
+ 17 2519
= 13493 13494
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
all 13499
imp 13500 89
+ 142 13346
= 13502 13456
imp 13503 89
all 13504
imp 13505 89
imp 13506 89
all 13507
imp 13508 89
imp 13501 13509
imp 13492 13510
= 13348 2518
imp 13512 89
all 13513
imp 13514 89
+ 127 13228
+ 17 10029
= 13516 13517
imp 13518 89
all 13519
imp 13520 89
imp 13521 89
all 13522
imp 13523 89
+ 127 13403
+ 17 13405
= 13525 13526
imp 13527 89
all 13528
imp 13529 89
imp 13530 89
all 13531
imp 13532 89
imp 13524 13533
imp 13515 13534
all 13535
= 13405 127
imp 13537 89
all 13538
imp 13539 89
+ 127 13427
+ 17 13429
= 13541 13542
imp 13543 89
all 13544
imp 13545 89
imp 13546 89
all 13547
imp 13548 89
imp 855 13549
imp 13540 13550
all 13551
all 13552
spec 877 13362 2416
spec 13553 2141 13554
spec 13536 5 13555
spec 13511 51 13556
= 59 2503
imp 13558 89
all 13559
imp 13560 89
* 142 371
* 2080 13562
= 13563 1
= 1 13204
= 13204 1
* 10109 2617
+ 142 142
+ 142 13568
+ 142 13569
* 13570 2617
= 13571 1
+ 10107 10111
+ 13568 1
+ 142 143
= 13574 13575
+ 1627 1
+ 255 8
= 13577 13578
all 13579
spec 23 127 2416
spec 13580 127 13581
spec 13576 10111 13582
* 10108 2617
+ 11473 13584
* 142 2617
* 13569 2617
+ 13586 13587
= 13588 1
+ 10107 13584
+ 13568 13587
= 13591 13574
= 13587 1
+ 10107 10109
spec 13576 10109 13582
* 10107 2617
+ 11473 13596
* 13568 2617
+ 13586 13598
= 13599 1
+ 10107 13596
+ 13568 13598
= 13602 13574
= 13598 1
+ 10107 10107
spec 13576 10107 13582
+ 11473 11473
+ 13586 13586
= 13608 1
+ 10107 11473
+ 13568 13586
= 13611 13574
= 13586 1
* 142 51
+ 13614 13614
= 13615 1
+ 142 13614
= 13617 143
spec 53 127 2416
refl 11481
law 13620
subst 13618 11477 127 13619 13621
+ 1 13614
= 13615 13623
refl 11478
law 13625
subst 13624 11477 127 13619 13626
subst 13616 11481 10107 13622 13627
* 142 445
+ 13614 847
= 13629 13630
* 255 8
+ 812 814
= 13632 13633
all 13634
spec 74 127 2416
spec 13635 51 13636
spec 13631 51 13637
subst 13613 11478 10107 13628 13638
refl 13610
law 13640
subst 13612 11473 10107 13639 13641
+ 1 13586
= 13608 13643
refl 13607
law 13645
subst 13644 11473 10107 13639 13646
subst 13609 13610 13605 13642 13647
* 13568 1
+ 847 847
= 13649 13650
* 1627 1
+ 814 59
= 13652 13653
all 13654
spec 80 127 2416
spec 13655 127 13656
spec 13651 2617 13657
subst 13604 13607 13605 13648 13658
subst 13604 13605 10109 13606 13659
refl 13601
law 13661
subst 13603 13596 10109 13660 13662
+ 1 13598
= 13599 13664
refl 13597
law 13666
subst 13665 11473 10107 13639 13667
subst 13600 13601 13594 13663 13668
* 13569 1
+ 847 13649
= 13670 13671
spec 13655 10107 13656
spec 13672 2617 13673
subst 13593 13597 13594 13669 13674
subst 13593 13594 10111 13595 13675
refl 13590
law 13677
subst 13592 13584 10111 13676 13678
+ 1 13587
= 13588 13680
refl 13585
law 13682
subst 13681 11473 10107 13639 13683
subst 13589 13590 13573 13679 13684
* 13570 1
+ 847 13670
= 13686 13687
spec 13655 10108 13656
spec 13688 2617 13689
subst 13572 13585 13573 13685 13690
subst 13572 13573 10113 13583 13691
* 10109 371
* 13570 371
= 13694 13686
refl 13693
law 13696
subst 13695 371 2617 7326 13697
= 13204 7432
= 2503 1
* 2619 142
= 13701 1
* 51 142
* 2618 142
+ 13703 13704
= 13705 1
+ 142 13704
= 13707 143
= 13704 1
* 2617 142
+ 13703 13710
= 13711 1
+ 142 13710
= 13713 143
= 13710 1
+ 13703 13703
= 13716 1
+ 142 13703
= 13718 143
spec 56 127 2416
refl 11349
law 13721
subst 13719 11345 127 13720 13722
+ 1 13703
= 13716 13724
refl 11346
law 13726
subst 13725 11345 127 13720 13727
subst 13717 11349 10107 13723 13728
spec 7039 127 7045
subst 13715 11346 10107 13729 13730
refl 12510
law 13732
subst 13714 11341 10107 13731 13733
+ 1 13710
= 13711 13735
refl 12507
law 13737
subst 13736 11345 127 13720 13738
subst 13712 12510 10108 13734 13739
spec 7060 127 7061
subst 13709 12507 10108 13740 13741
refl 12503
law 13743
subst 13708 12499 10108 13742 13744
+ 1 13704
= 13705 13746
refl 12500
law 13748
subst 13747 11345 127 13720 13749
subst 13706 12503 10109 13745 13750
spec 7076 127 7077
subst 13702 12500 10109 13751 13752
* 1 142
= 2503 13754
subst 13755 2080 2619 7495 13328
subst 13700 12495 10109 13753 13756
refl 13362
law 13758
subst 13699 2285 10109 13757 13759
subst 13566 13693 13567 13698 13760
subst 13566 13567 10113 13692 13761
subst 13565 13362 10113 13762 13759
* 2619 13568
= 13764 1
* 51 13568
* 2618 13568
+ 13766 13767
= 13768 1
+ 13568 13767
= 13770 13574
= 13767 1
* 2617 13568
+ 13766 13773
= 13774 1
+ 13568 13773
= 13776 13574
= 13773 1
+ 13766 13766
= 13779 1
+ 13568 13766
= 13781 13574
= 13766 1
* 51 143
+ 13703 55
= 13784 13785
spec 6972 127 6973
spec 13786 127 13787
subst 13783 11346 10107 13729 13788
refl 11423
law 13790
subst 13782 11398 10107 13789 13791
+ 1 13766
= 13779 13793
refl 11420
law 13795
subst 13794 11398 10107 13789 13796
subst 13780 11423 13605 13792 13797
spec 7039 10107 7045
subst 13778 11420 13605 13798 13799
subst 13778 13605 10109 13606 13800
refl 11414
law 13802
subst 13777 11410 10109 13801 13803
+ 1 13773
= 13774 13805
refl 11411
law 13807
subst 13806 11398 10107 13789 13808
subst 13775 11414 13594 13804 13809
spec 7060 10107 7061
subst 13772 11411 13594 13810 13811
subst 13772 13594 10111 13595 13812
refl 11403
law 13814
subst 13771 11399 10111 13813 13815
+ 1 13767
= 13768 13817
refl 11400
law 13819
subst 13818 11398 10107 13789 13820
subst 13769 11403 13573 13816 13821
spec 7076 10107 7077
subst 13765 11400 13573 13822 13823
subst 13765 13573 10113 13583 13824
* 2619 13562
= 13826 7074
= 13562 1
= 13562 847
refl 10089
law 13830
subst 13829 371 2617 7326 13831
subst 13828 11473 10107 13639 13832
refl 11469
law 13834
subst 13827 10089 10107 13833 13835
* 1 13562
= 13563 13837
refl 10090
law 13839
subst 13838 2080 2619 7495 13840
subst 13564 11469 11382 13836 13841
subst 13564 11382 10113 13825 13842
subst 13564 10113 13362 13763 13843
* 13562 1
= 13845 127
imp 13846 89
all 13847
imp 13848 89
* 255 371
* 13850 1
= 13851 5
imp 13852 89
all 13853
imp 13854 89
* 2080 13850
* 13856 1
= 13857 2081
imp 13858 89
all 13859
imp 13860 89
imp 13855 13861
= 9847 2081
imp 13863 89
all 13864
imp 13865 89
imp 460 13866
all 13867
spec 1061 2080 2416
spec 13868 10089 13869
spec 13862 17 13870
* 392 371
s 13872
+ 13873 1
= 13874 9766
imp 13875 89
all 13876
imp 13877 89
+ 9771 13872
= 17 13879
imp 13880 89
all 13881
imp 13882 89
imp 13883 89
imp 13878 13884
imp 13885 89
imp 13886 89
imp 9764 13887
imp 13888 89
imp 13889 89
imp 387 13890
imp 13891 89
imp 13892 89
all 13893
imp 13894 89
imp 13895 89
all 13896
imp 13897 89
= 9582 255
imp 13899 89
all 13900
imp 13901 89
+ 2229 1
= 13903 392
imp 13904 89
all 13905
imp 13906 89
* 550 371
s 13908
+ 13909 1
= 13910 9890
imp 13911 89
all 13912
imp 13913 89
+ 9895 13908
= 17 13915
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
imp 13914 13920
imp 13921 89
imp 13922 89
imp 9888 13923
imp 13924 89
imp 13925 89
imp 387 13926
imp 13927 89
imp 13928 89
all 13929
imp 13930 89
imp 13931 89
all 13932
imp 13933 89
imp 13139 12651
imp 13935 89
imp 13936 89
imp 387 13937
imp 13938 89
imp 13939 89
all 13940
imp 13941 89
imp 13942 89
all 13943
imp 13944 89
imp 13945 13855
imp 13934 13946
imp 13907 13947
+ 2345 1
= 13949 550
imp 13950 89
all 13951
imp 13952 89
= 254 9934
imp 13954 89
all 13955
imp 13956 89
+ 9939 142
= 17 13958
imp 13959 89
all 13960
imp 13961 89
imp 13962 89
imp 13957 13963
imp 13964 89
imp 13965 89
imp 9931 13966
imp 13967 89
imp 13968 89
imp 387 13969
imp 13970 89
imp 13971 89
all 13972
imp 13973 89
imp 13974 89
all 13975
imp 13976 89
imp 13300 460
imp 13977 13978
imp 13953 13979
all 13980
+ 9678 1
= 13982 127
imp 13983 89
all 13984
imp 13985 89
= 254 9993
imp 13987 89
all 13988
imp 13989 89
+ 9998 142
= 17 13991
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
imp 13990 13996
imp 13997 89
imp 13998 89
imp 9990 13999
imp 14000 89
imp 14001 89
imp 387 14002
imp 14003 89
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
all 14008
imp 14009 89
imp 9658 460
imp 14010 14011
imp 13986 14012
all 14013
all 14014
imp 2270 14011
imp 147 14016
all 14017
all 14018
all 14019
spec 2215 371 2416
spec 14020 256 14021
spec 14015 142 14022
spec 13981 10089 14023
spec 13948 17 14024
mp 13902 14025 2416
s 10089
+ 14027 1
= 14028 9890
imp 14029 89
all 14030
imp 14031 89
+ 9895 10089
= 17 14033
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
imp 14032 14038
imp 14039 89
imp 14040 89
imp 9888 14041
imp 14042 89
imp 14043 89
imp 387 14044
imp 14045 89
imp 14046 89
all 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
imp 13300 14052
= 14028 572
imp 14054 89
all 14055
imp 14056 89
+ 577 10089
= 17 14058
imp 14059 89
all 14060
imp 14061 89
imp 14062 89
imp 14057 14063
imp 14064 89
imp 14065 89
imp 9802 14066
imp 14067 89
imp 14068 89
imp 387 14069
imp 14070 89
imp 14071 89
all 14072
imp 14073 89
imp 14074 89
all 14075
imp 14076 89
imp 13315 14077
all 14078
spec 1860 371 2416
spec 14079 255 14080
spec 14053 127 14081
mp 13150 14082 2416
mp 13898 14026 14083
mp 2256 14084 2416
mp 13849 13871 14085
subst 13561 10090 13362 13844 14086
mp 13488 13557 14087
mp 13484 14088 2416
subst 13475 5 13133 2416 14089
subst 13463 51 7313 13467 14090
mp 13374 13453 14091
mp 13344 13364 14092
mp 13210 13332 14093
mp 1453 13203 14094
mp 89 2416 14095
intro 14096
gen 14097
mp 13136 13193 14098
intro 14099
dne 14100
intro 14101
intro 14102
intro 14103
intro 14104
intro 14105
gen 14106
gen 14107
gen 14108
gen 14109
gen 14110
mp 2306 13131 14111
intro 14112
imp 12937 89
all 14114
imp 13008 89
all 14116
imp 14117 89
spec 2000 255 2416
spec 14118 1 14119
= 814 5
imp 14121 89
all 14122
imp 14123 89
imp 2225 12757
all 14125
all 14126
imp 14127 2245
imp 14128 89
imp 14129 89
imp 387 14130
imp 14131 89
imp 14132 89
all 14133
imp 14134 89
imp 14135 89
all 14136
imp 14137 89
* 392 127
s 14139
+ 14140 1
= 14141 2231
imp 14142 89
all 14143
imp 14144 89
+ 2236 14139
= 17 14146
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
imp 14145 14151
imp 14152 89
imp 14153 89
imp 14127 14154
imp 14155 89
imp 14156 89
imp 387 14157
imp 14158 89
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
all 14163
imp 14164 89
imp 12608 12994
all 14166
all 14167
* 550 142
s 14169
+ 14170 1
= 14171 12613
imp 14172 89
all 14173
imp 14174 89
+ 12618 14169
= 17 14176
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
imp 14175 14181
imp 14182 89
imp 14183 89
imp 14168 14184
imp 14185 89
imp 14186 89
imp 387 14187
imp 14188 89
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
all 14193
imp 14194 89
imp 14168 12651
imp 14196 89
imp 14197 89
imp 387 14198
imp 14199 89
imp 14200 89
all 14201
imp 14202 89
imp 14203 89
all 14204
imp 14205 89
= 845 1
imp 14206 14207
imp 14195 14208
* 5 9982
s 14210
+ 14211 1
= 14212 398
imp 14213 89
all 14214
imp 14215 89
+ 403 14210
= 142 14217
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
imp 14216 14222
imp 14223 89
imp 322 14224
imp 12668 14225
all 14226
all 14227
imp 14228 12703
imp 14229 89
imp 14230 89
imp 387 14231
imp 14232 89
imp 14233 89
all 14234
imp 14235 89
imp 14236 89
all 14237
imp 14238 89
imp 14228 12727
imp 14240 89
imp 14241 89
imp 387 14242
imp 14243 89
imp 14244 89
all 14245
imp 14246 89
imp 14247 89
all 14248
imp 14249 89
imp 14250 119
imp 14239 14251
all 14252
v n14
* 5 14254
s 14255
+ 14256 1
= 14257 398
imp 14258 89
all 14259
imp 14260 89
+ 403 14255
= 142 14262
imp 14263 89
all 14264
imp 14265 89
imp 14266 89
imp 14261 14267
imp 14268 89
imp 322 14269
imp 601 14270
all 14271
all 14272
imp 14273 1893
imp 14274 89
imp 14275 89
imp 387 14276
imp 14277 89
imp 14278 89
all 14279
imp 14280 89
imp 14281 89
all 14282
imp 14283 89
imp 14273 637
imp 14285 89
imp 14286 89
imp 387 14287
imp 14288 89
imp 14289 89
all 14290
imp 14291 89
imp 14292 89
all 14293
imp 14294 89
imp 14295 119
imp 14284 14296
all 14297
all 14298
spec 1961 392 2416
spec 14299 142 14300
spec 14253 703 14301
spec 14209 17 14302
imp 1307 12994
all 14304
all 14305
= 14171 1909
imp 14307 89
all 14308
imp 14309 89
+ 1914 14169
= 17 14311
imp 14312 89
all 14313
imp 14314 89
imp 14315 89
imp 14310 14316
imp 14317 89
imp 14318 89
imp 14306 14319
imp 14320 89
imp 14321 89
imp 387 14322
imp 14323 89
imp 14324 89
all 14325
imp 14326 89
imp 14327 89
all 14328
imp 14329 89
imp 601 12994
all 14331
all 14332
imp 14333 637
imp 14334 89
imp 14335 89
imp 387 14336
imp 14337 89
imp 14338 89
all 14339
imp 14340 89
imp 14341 89
all 14342
imp 14343 89
+ 9880 550
= 184 14345
imp 14346 89
all 14347
imp 14348 89
imp 14349 12994
all 14350
all 14351
* 550 127
s 14353
+ 14354 1
+ 1785 255
s 14356
* 14357 5
s 14358
= 14355 14359
imp 14360 89
all 14361
imp 14362 89
* 1 14359
+ 14364 14353
= 17 14365
imp 14366 89
all 14367
imp 14368 89
imp 14369 89
imp 14363 14370
imp 14371 89
imp 14372 89
imp 14352 14373
imp 14374 89
imp 14375 89
imp 387 14376
imp 14377 89
imp 14378 89
all 14379
imp 14380 89
imp 14381 89
all 14382
imp 14383 89
imp 14344 14384
imp 1746 14225
all 14386
all 14387
imp 14388 1819
imp 14389 89
imp 14390 89
imp 387 14391
imp 14392 89
imp 14393 89
all 14394
imp 14395 89
imp 14396 89
all 14397
imp 14398 89
+ 9923 392
= 184 14400
imp 14401 89
all 14402
imp 14403 89
imp 14404 14225
all 14405
all 14406
* 602 127
s 14408
+ 14409 1
+ 9756 142
s 14411
* 14412 5
s 14413
= 14410 14414
imp 14415 89
all 14416
imp 14417 89
* 1 14414
+ 14419 14408
= 17 14420
imp 14421 89
all 14422
imp 14423 89
imp 14424 89
imp 14418 14425
imp 14426 89
imp 14427 89
imp 14407 14428
imp 14429 89
imp 14430 89
imp 387 14431
imp 14432 89
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
all 14437
imp 14438 89
imp 14399 14439
all 14440
imp 12608 12757
all 14442
all 14443
imp 14444 12627
imp 14445 89
imp 14446 89
imp 387 14447
imp 14448 89
imp 14449 89
all 14450
imp 14451 89
imp 14452 89
all 14453
imp 14454 89
imp 12668 12994
all 14456
all 14457
imp 14458 12727
imp 14459 89
imp 14460 89
imp 387 14461
imp 14462 89
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
all 14467
imp 14468 89
imp 1746 14270
all 14470
all 14471
imp 14472 1819
imp 14473 89
imp 14474 89
imp 387 14475
imp 14476 89
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
all 14481
imp 14482 89
+ 9982 392
= 184 14484
imp 14485 89
all 14486
imp 14487 89
imp 14488 14270
all 14489
all 14490
+ 9880 142
s 14492
* 14493 5
s 14494
= 2042 14495
imp 14496 89
all 14497
imp 14498 89
* 1 14495
+ 14500 2040
= 17 14501
imp 14502 89
all 14503
imp 14504 89
imp 14505 89
imp 14499 14506
imp 14507 89
imp 14508 89
imp 14491 14509
imp 14510 89
imp 14511 89
imp 387 14512
imp 14513 89
imp 14514 89
all 14515
imp 14516 89
imp 14517 89
all 14518
imp 14519 89
imp 14483 14520
all 14521
all 14522
imp 14469 14523
v n15
* 5 14525
s 14526
+ 14527 1
= 14528 398
imp 14529 89
all 14530
imp 14531 89
+ 403 14526
= 142 14533
imp 14534 89
all 14535
imp 14536 89
imp 14537 89
imp 14532 14538
imp 14539 89
imp 322 14540
imp 1746 14541
all 14542
all 14543
imp 14544 1819
imp 14545 89
imp 14546 89
imp 387 14547
imp 14548 89
imp 14549 89
all 14550
imp 14551 89
imp 14552 89
all 14553
imp 14554 89
imp 2036 14541
all 14556
all 14557
imp 14558 2060
imp 14559 89
imp 14560 89
imp 387 14561
imp 14562 89
imp 14563 89
all 14564
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
imp 14555 14569
all 14570
all 14571
imp 14399 14572
all 14573
spec 2077 392 2416
spec 14574 255 14575
spec 14524 127 14576
mp 14455 14577 2416
spec 14441 5 14578
spec 14385 1 14579
mp 12937 14580 2416
subst 14330 1627 142 2416 14581
mp 14165 14303 14582
mp 14138 14583 2416
= 703 703
= 847 845
imp 14586 89
spec 14587 1 2416
refl 703
law 14589
mp 14585 14588 14590
intro 14591
subst 14124 703 17 14584 14592
mp 872 2416 14593
intro 14594
gen 14595
mp 14115 14120 14596
intro 14597
dne 14598
mp 781 2416 14599
intro 14600
gen 14601
mp 146 2416 14602
intro 14603
dne 14604
intro 14605
intro 14606
intro 14607
gen 14608
gen 14609
gen 14610
gen 14611
gen 14612
mp 2216 14113 14613
intro 14614
imp 597 449
all 14616
imp 2157 14617
all 14618
imp 440 449
all 14620
ind 2157
imp 391 566
all 14623
all 14624
imp 14625 429
imp 14626 89
imp 14627 89
imp 387 14628
imp 14629 89
imp 14630 89
all 14631
imp 14632 89
imp 14633 89
all 14634
imp 14635 89
imp 14636 441
spec 443 5 2416
spec 14637 1 14638
mp 440 14639 2416
refl 1
law 14641
subst 1160 1 51 14640 14642
spec 107 51 2416
subst 449 51 1 14643 14644
intro 14645
gen 14646
mp 14621 14622 14647
= 184 2229
imp 14649 89
all 14650
imp 14651 89
imp 14652 618
all 14653
all 14654
s 256
* 14656 5
s 14657
= 416 14658
imp 14659 89
all 14660
imp 14661 89
* 1 14658
+ 14663 127
= 17 14664
imp 14665 89
all 14666
imp 14667 89
imp 14668 89
imp 14662 14669
imp 14670 89
imp 14671 89
imp 14655 14672
imp 14673 89
imp 14674 89
imp 387 14675
imp 14676 89
imp 14677 89
all 14678
imp 14679 89
imp 14680 89
all 14681
imp 14682 89
imp 2167 9433
imp 14684 89
imp 14685 89
imp 387 14686
imp 14687 89
imp 14688 89
all 14689
imp 14690 89
imp 14691 89
all 14692
imp 14693 89
= 5 13754
imp 14695 89
imp 14694 14696
imp 14697 89
imp 14698 89
all 14699
imp 14700 89
imp 14683 14701
imp 549 2017
all 14703
all 14704
imp 14705 586
imp 14706 89
imp 14707 89
imp 387 14708
imp 14709 89
imp 14710 89
all 14711
imp 14712 89
imp 14713 89
all 14714
imp 14715 89
imp 601 12684
all 14717
all 14718
imp 14719 637
imp 14720 89
imp 14721 89
imp 387 14722
imp 14723 89
imp 14724 89
all 14725
imp 14726 89
imp 14727 89
all 14728
imp 14729 89
* 1 255
= 5 14731
imp 14732 89
imp 14730 14733
imp 14734 89
imp 14735 89
all 14736
imp 14737 89
imp 14716 14738
all 14739
spec 659 17 2416
spec 14740 5 14741
spec 14702 1 14742
mp 597 14743 2416
mp 650 2416 2416
intro 14745
intro 14746
mp 652 2416 14747
intro 14748
dne 14749
subst 722 5 649 14750 2547
spec 1512 1 2416
spec 1511 127 14752
imp 14694 449
spec 14754 1 2416
mp 648 2416 2416
intro 14756
intro 14757
mp 652 2416 14758
intro 14759
dne 14760
mp 648 14755 14761
mp 449 14753 14762
mp 1005 14763 2416
subst 449 649 5 14751 14764
mp 727 2416 14765
intro 14766
gen 14767
mp 655 14744 14768
intro 14769
dne 14770
intro 14771
gen 14772
intro 14773
gen 14774
mp 14619 14648 14775
intro 14776
gen 14777
mp 2160 14615 14778
intro 14779
mp 1468 2416 2416
intro 14781
intro 14782
mp 1470 2510 14783
intro 14784
dne 14785
mp 1466 14786 2416
spec 1200 1 2416
mp 1197 2416 2416
intro 14789
intro 14790
mp 1199 14788 14791
intro 14792
dne 14793
mp 1195 14794 2416
mp 1191 14787 14795
intro 14796
intro 14797
gen 14798
mp 2155 14780 14799
intro 14800
imp 14652 1877
all 14802
all 14803
= 254 14658
imp 14805 89
all 14806
imp 14807 89
+ 14663 142
= 17 14809
imp 14810 89
all 14811
imp 14812 89
imp 14813 89
imp 14808 14814
imp 14815 89
imp 14816 89
imp 14804 14817
imp 14818 89
imp 14819 89
imp 387 14820
imp 14821 89
imp 14822 89
all 14823
imp 14824 89
imp 14825 89
all 14826
imp 14827 89
imp 14828 2148
all 14829
all 14830
imp 2151 14831
all 14832
imp 391 1877
all 14834
all 14835
= 254 374
imp 14837 89
all 14838
imp 14839 89
+ 379 142
= 17 14841
imp 14842 89
all 14843
imp 14844 89
imp 14845 89
imp 14840 14846
imp 14847 89
imp 14848 89
imp 14836 14849
imp 14850 89
imp 14851 89
imp 387 14852
imp 14853 89
imp 14854 89
all 14855
imp 14856 89
imp 14857 89
all 14858
imp 14859 89
imp 14860 2148
all 14861
all 14862
ind 2151
= 5 51
= 1 2085
* 371 0
+ 14867 51
* 2081 14868
+ 51 14869
= 1 14870
spec 2145 0 2416
* 2141 14868
+ 51 14873
= 1 14874
subst 1160 1 2085 2416 14642
* 2552 14868
+ 51 14877
= 2085 14878
subst 722 5 51 2416 2547
= 2085 1
* 2080 51
* 14882 14868
+ 51 14883
= 1 14884
= 14884 445
= 14883 1
* 2619 51
= 14888 1
* 2618 51
+ 6911 14890
= 14891 1
+ 51 14890
= 14893 445
= 14890 1
* 2617 51
+ 6911 14896
= 14897 1
+ 51 14896
= 14899 445
= 14896 1
spec 7039 51 7045
subst 14901 7376 2617 7388 14902
refl 14899
law 14904
subst 14900 14896 2617 14903 14905
+ 1 14896
= 14897 14907
refl 14897
law 14909
subst 14908 6911 51 7017 14910
subst 14898 14899 2618 14906 14911
spec 7060 51 7061
subst 14895 14897 2618 14912 14913
refl 14893
law 14915
subst 14894 14890 2618 14914 14916
+ 1 14890
= 14891 14918
refl 14891
law 14920
subst 14919 6911 51 7017 14921
subst 14892 14893 2619 14917 14922
spec 7076 51 7077
subst 14889 14891 2619 14923 14924
* 2619 14868
= 14926 7074
= 14868 1
+ 0 51
spec 3 51 2416
= 14868 2525
= 14867 1
* 2617 0
mul0 2617
law 14934
* 1 0
= 14867 14936
refl 14867
law 14938
subst 14937 371 2617 7326 14939
subst 14932 14933 0 14935 14940
refl 14868
law 14942
subst 14931 14867 0 14941 14943
subst 14928 14929 51 14930 14944
refl 14926
law 14946
subst 14927 14868 51 14945 14947
* 1 14868
= 14883 14949
= 14882 1
= 14882 52
refl 14882
law 14953
subst 14952 2080 2619 7495 14954
subst 14951 14888 2619 14925 14955
refl 14883
law 14957
subst 14950 14882 2619 14956 14958
subst 14887 14926 14888 14948 14959
subst 14887 14888 2619 14925 14960
refl 14884
law 14962
subst 14886 14883 2619 14961 14963
subst 14885 14884 2620 14964 14963
+ 2619 51
= 14966 1
+ 51 7435
= 14968 445
refl 14968
law 14970
subst 14969 7435 2619 7449 14971
+ 2619 1
+ 51 7444
= 14973 14974
spec 3740 2618 3741
spec 14975 51 14976
subst 14967 14968 2620 14972 14977
s 2619
= 1 14966
+ 2619 0
s 14981
= 14982 208
add0 2619
law 14984
refl 14982
law 14986
subst 14983 14981 2619 14985 14987
addS 2619 0
law 14989
subst 14967 14982 14979 14988 14990
refl 14966
law 14992
subst 14980 14966 14979 14991 14993
= 2085 208
refl 2085
law 14996
subst 14995 2080 2619 7495 14997
subst 14881 14979 14966 14994 14998
subst 14881 14966 2620 14978 14999
subst 14881 2620 14884 14965 15000
subst 14879 51 5 14880 15001
subst 14875 2085 1 14876 15002
mp 14871 14872 15003
intro 15004
intro 15005
+ 2086 1
= 15007 1729
imp 15008 89
all 15009
imp 15010 89
+ 1734 2085
= 17 15012
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
imp 15011 15017
imp 15018 89
imp 15019 89
imp 2129 15020
imp 15021 89
imp 15022 89
imp 387 15023
imp 15024 89
imp 15025 89
all 15026
imp 15027 89
imp 15028 89
all 15029
imp 15030 89
imp 2273 1893
imp 15032 89
imp 15033 89
imp 387 15034
imp 15035 89
imp 15036 89
all 15037
imp 15038 89
imp 15039 89
all 15040
imp 15041 89
imp 2284 119
imp 15042 15043
imp 13153 2183
imp 15045 89
imp 15046 89
imp 387 15047
imp 15048 89
imp 15049 89
all 15050
imp 15051 89
imp 15052 89
all 15053
imp 15054 89
imp 13164 119
imp 15055 15056
all 15057
all 15044
all 15059
spec 1961 2085 2416
spec 15060 5 15061
spec 15058 1 15062
spec 15044 2085 15063
mp 2140 15064 2416
imp 1307 2126
all 15066
all 15067
= 15007 1909
imp 15069 89
all 15070
imp 15071 89
+ 1914 2085
= 17 15073
imp 15074 89
all 15075
imp 15076 89
imp 15077 89
imp 15072 15078
imp 15079 89
imp 15080 89
imp 15068 15081
imp 15082 89
imp 15083 89
imp 387 15084
imp 15085 89
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
all 15090
imp 15091 89
spec 1995 2085 2416
subst 15092 51 5 14880 15093
mp 15031 15065 15094
mp 14866 15006 15095
intro 15096
imp 14836 429
imp 15098 89
imp 15099 89
imp 387 15100
imp 15101 89
imp 15102 89
all 15103
imp 15104 89
imp 15105 89
all 15106
imp 15107 89
imp 15108 441
spec 443 371 2416
spec 15109 5 15110
mp 14860 15111 2416
mp 14865 15097 15112
intro 15113
intro 15114
gen 15115
gen 15116
mp 14863 14864 15117
imp 2259 9433
imp 15119 89
imp 15120 89
imp 387 15121
imp 15122 89
imp 15123 89
all 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
= 17 7432
imp 15130 89
imp 15129 15131
imp 15132 89
imp 15133 89
all 15134
= 416 2355
imp 15136 89
all 15137
imp 15138 89
+ 2360 127
= 17 15140
imp 15141 89
all 15142
imp 15143 89
imp 15144 89
imp 15139 15145
imp 15146 89
imp 15147 89
imp 2352 15148
imp 15149 89
imp 15150 89
imp 387 15151
imp 15152 89
imp 15153 89
all 15154
imp 15155 89
imp 15156 89
all 15157
imp 15158 89
imp 2228 9486
imp 15160 89
imp 15161 89
imp 387 15162
imp 15163 89
imp 15164 89
all 15165
imp 15166 89
imp 15167 89
all 15168
imp 15169 89
imp 15170 9793
imp 15171 89
imp 15172 89
all 15173
imp 15174 89
imp 15159 15175
spec 9820 17 9821
spec 15176 5 15177
mp 14828 15178 2416
= 17 13133
imp 15180 89
all 15181
imp 15182 89
imp 2140 89
all 15184
imp 15185 89
spec 2000 2085 2416
spec 15186 1 15187
= 127 13166
imp 15189 89
all 15190
imp 15191 89
imp 2228 9462
imp 15193 89
imp 15194 89
imp 387 15195
imp 15196 89
imp 15197 89
all 15198
imp 15199 89
imp 15200 89
all 15201
imp 15202 89
= 2217 12613
imp 15204 89
all 15205
imp 15206 89
+ 12618 255
= 17 15208
imp 15209 89
all 15210
imp 15211 89
imp 15212 89
imp 15207 15213
imp 15214 89
imp 15215 89
imp 13139 15216
imp 15217 89
imp 15218 89
imp 387 15219
imp 15220 89
imp 15221 89
all 15222
imp 15223 89
imp 15224 89
all 15225
imp 15226 89
imp 13136 89
imp 2284 15228
imp 15227 15229
spec 13188 5 2416
spec 15230 1 15231
mp 15203 15232 2416
mp 2140 15233 2416
* 2518 1462
+ 51 15235
= 142 15236
imp 15237 89
all 15238
imp 15239 89
* 17 2544
+ 1 15241
* 371 15242
+ 15243 51
* 2503 15244
+ 51 15245
= 127 15246
spec 15238 15242 2416
* 1448 1448
* 127 15249
+ 5 15250
* 371 15251
+ 15252 51
* 2518 15253
+ 51 15254
= 1 15255
= 2090 15255
subst 722 5 2143 2416 2547
* 2285 1448
+ 51 15259
* 15260 15260
* 2552 15253
+ 51 15262
= 15261 15263
subst 2556 142 10053 2416 2558
= 15261 1
* 2088 17
* 2099 2544
+ 1462 15268
* 15267 15269
+ 51 15270
* 10086 15244
+ 51 15272
* 2088 127
* 10039 15249
+ 1448 15275
* 15274 15276
+ 51 15277
= 15278 1
* 15267 15244
+ 51 15280
* 15274 15253
+ 51 15282
= 15283 1
refl 15273
law 15285
* 1 15253
+ 51 15287
= 15283 15288
= 15274 1
= 1 10090
subst 15291 10086 10102 11513 11510
* 2623 17
* 2623 127
= 15294 1
* 2622 17
+ 11343 15296
* 2622 127
+ 11345 15298
= 15299 1
+ 17 15296
+ 127 15298
= 15302 128
= 15298 1
* 2621 17
+ 11343 15305
* 2621 127
+ 11345 15307
= 15308 1
+ 17 15305
+ 127 15307
= 15311 128
= 15307 1
* 2620 17
+ 11343 15314
* 2620 127
+ 11345 15316
= 15317 1
+ 17 15314
+ 127 15316
= 15320 128
= 15316 1
+ 11343 12494
+ 11345 12495
= 15324 1
+ 17 12494
+ 127 12495
= 15327 128
refl 15326
law 15329
subst 15328 12494 10098 12533 15330
+ 1 12495
= 15324 15332
refl 15323
law 15334
subst 15333 11343 17 11351 15335
subst 15325 15326 10099 15331 15336
spec 7092 17 7093
subst 15322 15323 10099 15337 15338
refl 15319
law 15340
subst 15321 15314 10099 15339 15341
+ 1 15316
= 15317 15343
refl 15315
law 15345
subst 15344 11343 17 11351 15346
subst 15318 15319 10100 15342 15347
spec 7108 17 7109
subst 15313 15315 10100 15348 15349
refl 15310
law 15351
subst 15312 15305 10100 15350 15352
+ 1 15307
= 15308 15354
refl 15306
law 15356
subst 15355 11343 17 11351 15357
subst 15309 15310 10101 15353 15358
spec 7124 17 7125
subst 15304 15306 10101 15359 15360
refl 15301
law 15362
subst 15303 15296 10101 15361 15363
+ 1 15298
= 15299 15365
refl 15297
law 15367
subst 15366 11343 17 11351 15368
subst 15300 15301 10102 15364 15369
spec 7140 17 7141
subst 15295 15297 10102 15370 15371
= 15274 649
= 2088 1
+ 2622 51
= 15375 1
+ 2621 51
+ 51 15377
= 15378 445
= 15377 1
+ 2620 51
+ 51 15381
= 15382 445
= 15381 1
+ 51 14966
= 15385 445
refl 15385
law 15387
subst 15386 14966 2620 14978 15388
+ 2620 1
+ 51 14973
= 15390 15391
spec 3740 2619 3741
spec 15392 51 15393
subst 15384 15385 2621 15389 15394
refl 15382
law 15396
subst 15383 15381 2621 15395 15397
+ 2621 1
+ 51 15390
= 15399 15400
spec 3740 2620 3741
spec 15401 51 15402
subst 15380 15382 2622 15398 15403
refl 15378
law 15405
subst 15379 15377 2622 15404 15406
+ 2622 1
+ 51 15399
= 15408 15409
spec 3740 2621 3741
spec 15410 51 15411
subst 15376 15378 2623 15407 15412
s 2622
= 1 15375
+ 2622 0
s 15416
= 15417 208
add0 2622
law 15419
refl 15417
law 15421
subst 15418 15416 2622 15420 15422
addS 2622 0
law 15424
subst 15376 15417 15414 15423 15425
refl 15375
law 15427
subst 15415 15375 15414 15426 15428
= 2088 208
= 2087 1
s 2621
= 1 15377
+ 2621 0
s 15434
= 15435 208
add0 2621
law 15437
refl 15435
law 15439
subst 15436 15434 2621 15438 15440
addS 2621 0
law 15442
subst 15380 15435 15432 15441 15443
refl 15377
law 15445
subst 15433 15377 15432 15444 15446
= 2087 208
= 2086 1
s 2620
= 1 15381
+ 2620 0
s 15452
= 15453 208
add0 2620
law 15455
refl 15453
law 15457
subst 15454 15452 2620 15456 15458
addS 2620 0
law 15460
subst 15384 15453 15450 15459 15461
refl 15381
law 15463
subst 15451 15381 15450 15462 15464
= 2086 208
refl 2086
law 15467
subst 15466 2085 2620 15000 15468
subst 15449 15450 15381 15465 15469
subst 15449 15381 2621 15395 15470
refl 2087
law 15472
subst 15448 2086 2621 15471 15473
subst 15431 15432 15377 15447 15474
subst 15431 15377 2622 15404 15475
refl 2088
law 15477
subst 15430 2087 2622 15476 15478
subst 15374 15414 15375 15429 15479
subst 15374 15375 2623 15413 15480
refl 15267
law 15482
subst 15373 2088 2623 15481 15483
subst 15290 15293 10102 15372 15484
subst 15290 10102 10086 15292 15485
refl 15281
law 15487
subst 15289 15267 10086 15486 15488
subst 15284 15273 15273 15286 15489
* 15274 1
+ 51 15491
= 15278 15492
* 10039 2090
+ 1 15494
* 127 2090
+ 5 15496
* 371 15497
+ 15498 51
= 15495 15499
imp 2098 15500
* 13398 2090
+ 1 15502
* 142 2090
+ 5 15504
* 371 15505
+ 15506 51
= 15503 15507
imp 2098 15508
all 15509
spec 2109 17 2416
spec 15510 1 15511
spec 15501 1462 15512
mp 13199 15513 7332
refl 15271
law 15515
subst 15493 15269 15244 15514 15516
subst 15279 15281 15273 15490 15517
* 2289 2289
* 15274 15495
+ 51 15520
= 15519 15521
spec 2096 17 2416
spec 15522 1462 15523
subst 15266 15271 15273 15518 15524
subst 15264 10053 142 15265 15525
subst 15257 2143 5 15258 15526
subst 15256 1532 127 10045 15527
mp 15247 15248 15528
intro 15529
mp 15240 2416 15530
intro 15531
gen 15532
mp 2146 15234 15533
intro 15534
dne 15535
intro 15536
= 2316 2169
imp 15538 89
all 15539
imp 15540 89
+ 2174 2314
= 17 15542
imp 15543 89
all 15544
imp 15545 89
imp 15546 89
imp 15541 15547
imp 15548 89
imp 15549 89
imp 13153 15550
imp 15551 89
imp 15552 89
imp 387 15553
imp 15554 89
imp 15555 89
all 15556
imp 15557 89
imp 15558 89
all 15559
imp 15560 89
= 2217 2169
imp 15562 89
all 15563
imp 15564 89
+ 2174 255
= 17 15566
imp 15567 89
all 15568
imp 15569 89
imp 15570 89
imp 15565 15571
imp 15572 89
imp 15573 89
imp 13153 15574
imp 15575 89
imp 15576 89
imp 387 15577
imp 15578 89
imp 15579 89
all 15580
imp 15581 89
imp 15582 89
all 15583
imp 15584 89
imp 2225 2126
all 15586
all 15587
= 9582 2231
imp 15589 89
all 15590
imp 15591 89
+ 2236 392
= 17 15593
imp 15594 89
all 15595
imp 15596 89
imp 15597 89
imp 15592 15598
imp 15599 89
imp 15600 89
imp 15588 15601
imp 15602 89
imp 15603 89
imp 387 15604
imp 15605 89
imp 15606 89
all 15607
imp 15608 89
imp 15609 89
all 15610
imp 15611 89
imp 15588 9486
imp 15613 89
imp 15614 89
imp 387 15615
imp 15616 89
imp 15617 89
all 15618
imp 15619 89
imp 15620 89
all 15621
imp 15622 89
imp 15623 9618
imp 15612 15624
imp 12608 2126
all 15626
all 15627
= 254 12613
imp 15629 89
all 15630
imp 15631 89
+ 12618 142
= 17 15633
imp 15634 89
all 15635
imp 15636 89
imp 15637 89
imp 15632 15638
imp 15639 89
imp 15640 89
imp 15628 15641
imp 15642 89
imp 15643 89
imp 387 15644
imp 15645 89
imp 15646 89
all 15647
imp 15648 89
imp 15649 89
all 15650
imp 15651 89
imp 15628 12651
imp 15653 89
imp 15654 89
imp 387 15655
imp 15656 89
imp 15657 89
all 15658
imp 15659 89
imp 15660 89
all 15661
imp 15662 89
imp 15663 119
imp 15652 15664
all 15665
spec 15060 127 15061
spec 15666 17 15667
spec 15625 2090 15668
mp 15585 15669 2416
imp 15068 12807
imp 15671 89
imp 15672 89
imp 387 15673
imp 15674 89
imp 15675 89
all 15676
imp 15677 89
imp 15678 89
all 15679
imp 15680 89
subst 2540 127 1862 2416 2542
subst 12819 1862 127 15682 12852
imp 12858 2126
all 15684
all 15685
imp 15686 12881
imp 15687 89
imp 15688 89
imp 387 15689
imp 15690 89
imp 15691 89
all 15692
imp 15693 89
imp 15694 89
all 15695
imp 15696 89
imp 2284 15697
imp 2036 2126
all 15699
all 15700
imp 15701 2060
imp 15702 89
imp 15703 89
imp 387 15704
imp 15705 89
imp 15706 89
all 15707
imp 15708 89
imp 15709 89
all 15710
imp 15711 89
imp 2140 15712
all 15713
imp 12942 2126
all 15715
all 15716
imp 15717 12963
imp 15718 89
imp 15719 89
imp 387 15720
imp 15721 89
imp 15722 89
all 15723
imp 15724 89
imp 15725 89
all 15726
imp 15727 89
imp 2140 15728
all 15729
all 15730
imp 2284 15731
all 15714
imp 2140 15733
all 15734
spec 2077 2085 2416
spec 15735 5 15736
spec 15732 1 15737
mp 2140 15738 2416
spec 15714 5 15739
spec 15698 1 15740
mp 2140 15741 2416
subst 15681 7151 127 15683 15742
mp 15561 15670 15743
mp 9846 15537 15744
mp 15192 2416 15745
intro 15746
gen 15747
mp 15185 15188 15748
intro 15749
dne 15750
intro 15751
mp 15130 2416 2416
intro 15753
intro 15754
mp 15132 2416 15755
intro 15756
dne 15757
mp 15130 15752 15758
intro 15759
mp 15129 2416 2416
intro 15761
intro 15762
mp 15132 2416 15763
intro 15764
dne 15765
mp 15129 15760 15766
intro 15767
mp 15133 15768 2416
mp 15183 2416 15769
intro 15770
gen 15771
mp 15135 15179 15772
intro 15773
dne 15774
intro 15775
intro 15776
gen 15777
gen 15778
intro 15779
gen 15780
mp 14833 15118 15781
mp 2152 14801 15782
intro 15783
= 10041 1
+ 1448 2100
+ 13333 10040
= 15787 1
+ 10103 7151
+ 10103 15789
+ 51 15790
+ 17 11299
* 371 15792
+ 15793 51
= 1 15794
= 15794 1
+ 15790 51
+ 10115 10096
+ 10115 15798
+ 15799 51
= 15800 1
+ 51 15789
+ 10103 15802
+ 10115 445
+ 51 11144
= 15804 15805
* 17 1095
+ 15807 8
+ 15807 1
+ 5 15809
= 15808 15810
all 15811
spec 34 10103 2416
spec 15812 51 15813
spec 15806 15789 15814
+ 15789 51
+ 10103 15816
+ 15798 51
+ 10115 15818
= 15819 11144
= 15818 1
+ 10103 7152
spec 15806 7151 15814
+ 10103 7274
+ 10096 51
+ 10115 15825
= 15826 11144
= 15825 1
+ 5 3737
+ 17 445
+ 51 25
= 15830 15831
+ 127 8
+ 5 128
= 15833 15834
all 15835
spec 34 5 2416
spec 15836 51 15837
spec 15832 5 15838
+ 17 51
+ 17 15840
= 15841 25
= 25 42
spec 15 5 2416
spec 15843 51 15844
refl 7279
law 15846
subst 15842 2531 3737 15845 15847
+ 10096 1
+ 17 25
= 15849 15850
= 174 15833
all 15852
spec 23 5 2416
spec 15853 5 15854
spec 15851 51 15855
subst 15828 7279 15829 15848 15856
subst 15828 15829 7152 15839 15857
refl 15824
law 15859
subst 15827 7274 7152 15858 15860
+ 15798 1
+ 10115 15849
= 15862 15863
+ 15807 5
+ 15865 1
= 15866 15808
all 15867
spec 23 10103 2416
spec 15868 7151 15869
spec 15864 51 15870
subst 15821 15824 15822 15861 15871
subst 15821 15822 15802 15823 15872
refl 15817
law 15874
subst 15820 15816 15802 15873 15875
+ 15799 1
+ 10115 15862
= 15877 15878
spec 15868 15789 15869
spec 15879 51 15880
subst 15801 15817 15803 15876 15881
subst 15801 15803 15791 15815 15882
= 15794 2525
= 15793 1
+ 10103 5
* 2617 15886
+ 10115 17
* 2617 15888
= 15889 1
+ 15886 15886
+ 15888 15888
= 15892 1
+ 5 15886
+ 10103 15894
+ 17 15888
+ 10115 15896
= 15897 11144
+ 17 11144
+ 10115 25
= 15899 15900
spec 15836 10103 15837
spec 15901 5 15902
refl 15895
law 15904
subst 15898 15894 15789 15903 15905
+ 15888 1
= 15907 15900
spec 15868 5 15869
spec 15908 15886 15909
subst 15893 15895 15790 15906 15910
* 51 15886
+ 15912 15912
* 51 15888
+ 15914 15914
= 15915 1
+ 15886 15912
+ 15888 15914
= 15918 15907
= 15914 1
* 51 10103
+ 15921 373
* 51 10115
+ 15923 11343
= 15924 1
+ 10103 373
+ 10115 11343
= 15927 11144
spec 56 5 2416
refl 15926
law 15930
subst 15928 373 5 15929 15931
+ 1 11343
= 15924 15933
spec 56 10103 2416
refl 15922
law 15936
subst 15934 15921 10103 15935 15937
subst 15925 15926 15886 15932 15938
* 51 11144
+ 15923 55
= 15940 15941
spec 6972 10103 6973
spec 15942 5 15943
subst 15920 15922 15886 15939 15944
refl 15917
law 15946
subst 15919 15912 15886 15945 15947
+ 1 15914
= 15915 15949
refl 15913
law 15951
subst 15950 15912 15886 15945 15952
subst 15916 15917 15891 15948 15953
spec 7039 15886 7045
subst 15890 15913 15891 15954 15955
subst 15890 15891 15790 15911 15956
* 2617 2103
* 2617 15792
= 15959 7037
= 15792 1
+ 5 10103
spec 15843 10103 15844
= 15792 25
refl 2103
law 15965
subst 15964 2102 10103 11325 15966
subst 15961 15962 15886 15963 15967
refl 15958
law 15969
subst 15960 2103 15886 15968 15970
* 1 15792
= 15793 15972
refl 2104
law 15974
subst 15973 371 2617 7326 15975
subst 15885 15958 15887 15971 15976
subst 15885 15887 15790 15957 15977
refl 2105
law 15979
subst 15884 2104 15790 15978 15980
subst 15796 15797 15791 15883 15981
subst 15795 2105 15791 15982 15980
+ 7152 10104
+ 51 10096
+ 15985 10116
= 15986 1
+ 7151 10104
+ 51 15988
+ 10096 10116
+ 51 15990
= 15991 445
= 15990 1
+ 10103 15886
+ 5 15994
+ 10115 15888
+ 17 15996
= 15997 1
spec 15901 15886 15902
subst 15998 15895 15790 15906 15999
+ 5 10104
+ 5 16001
+ 17 10116
+ 17 16003
= 16004 25
= 16003 1
+ 10103 15962
+ 17 10115
+ 10115 16008
= 16009 11144
refl 16007
law 16011
subst 16010 15962 15886 15963 16012
spec 15901 10103 15902
subst 16006 16007 15994 16013 16014
refl 16002
law 16016
subst 16005 16001 15994 16015 16017
spec 15851 10104 15855
subst 15993 16002 15995 16018 16019
subst 15993 15995 15790 16000 16020
refl 15989
law 16022
subst 15992 15988 15790 16021 16023
+ 15985 1
+ 51 15849
= 16025 16026
spec 3740 7151 3741
spec 16027 10104 16028
subst 15987 15989 15791 16024 16029
+ 7152 2100
+ 15985 10040
= 16032 16025
refl 16031
law 16034
subst 16033 2100 10104 11371 16035
+ 1 10040
= 15787 16037
= 13333 1
= 13333 2525
= 2099 1
= 11340 1
= 11344 1
= 11348 25
refl 7298
law 16045
subst 16044 373 5 15929 16046
= 11344 15933
refl 7295
law 16049
subst 16048 373 5 15929 16050
subst 16043 7298 7151 16047 16051
spec 7039 5 7045
subst 16042 7295 7151 16052 16053
= 2099 10061
refl 1447
law 16056
subst 16055 371 2617 7326 16057
subst 16041 7293 7151 16054 16058
refl 1448
law 16060
subst 16040 1447 7151 16059 16061
subst 16039 7274 7152 15858 16062
refl 15786
law 16064
subst 16038 1448 7152 16063 16065
subst 15788 16031 15984 16036 16066
subst 15788 15984 15791 16030 16067
subst 15788 15791 2105 15983 16068
= 10041 16037
subst 16070 1 1448 2416 11373
subst 15785 15786 2105 16069 16071
intro 16072
gen 16073
gen 16074
gen 16075
mp 2110 15784 16076
intro 16077
* 2141 5
+ 51 16079
* 16080 16080
= 16081 1
* 1 11337
+ 64 64
+ 64 16084
+ 64 16085
+ 64 16086
+ 64 16087
+ 64 16088
+ 64 16089
+ 16083 16090
+ 16083 16091
+ 16083 16092
+ 16083 16093
+ 16083 16094
+ 16083 16095
+ 16083 16096
+ 16083 16097
+ 16083 16098
+ 16083 16099
+ 16083 16100
+ 16083 16101
+ 16083 16102
+ 16083 16103
+ 16083 16104
+ 16083 16105
+ 51 16106
* 2099 1532
+ 5 16108
* 15267 16109
+ 51 16110
= 1 16111
= 16111 445
= 16110 1
+ 5 7517
+ 5 16115
+ 5 16116
+ 5 16117
* 1 64
+ 16119 16119
+ 1 16120
* 16118 16121
* 5 17
* 5 16123
+ 16124 16124
+ 5 16125
* 10102 16126
= 16127 1
+ 16083 64
+ 16083 16129
+ 16083 16089
+ 16083 16131
+ 16083 16132
+ 16083 16133
+ 16083 16134
+ 16083 16135
+ 16083 16136
+ 16083 16137
+ 16083 16138
+ 16083 16139
+ 16083 16140
+ 16083 16141
+ 16083 16142
+ 16083 16143
+ 16130 16144
* 5 3234
* 5 16146
+ 16147 16123
+ 16147 16148
+ 16123 16123
+ 16123 16150
+ 16123 16151
+ 16123 16152
+ 16123 16153
+ 16123 16154
+ 16147 16155
+ 16147 16156
+ 16147 16157
+ 16147 16158
+ 16147 16159
+ 16147 16160
+ 16147 16161
+ 16147 16162
+ 16147 16163
+ 16147 16164
+ 16147 16165
+ 16147 16166
+ 16147 16167
+ 16147 16168
+ 16149 16169
= 16170 1
+ 16129 16144
+ 16083 16172
+ 16148 16169
+ 16147 16174
+ 16147 1
= 16175 16176
= 16174 1
+ 64 16144
+ 16083 16179
+ 16123 16169
+ 16147 16181
= 16182 16176
= 16181 1
+ 64 16143
+ 16083 16185
+ 16123 16168
+ 16147 16187
= 16188 16176
= 16187 1
+ 64 16142
+ 16083 16191
+ 16123 16167
+ 16147 16193
= 16194 16176
= 16193 1
+ 64 16141
+ 16083 16197
+ 16123 16166
+ 16147 16199
= 16200 16176
= 16199 1
+ 64 16140
+ 16083 16203
+ 16123 16165
+ 16147 16205
= 16206 16176
= 16205 1
+ 64 16139
+ 16083 16209
+ 16123 16164
+ 16147 16211
= 16212 16176
= 16211 1
+ 64 16138
+ 16083 16215
+ 16123 16163
+ 16147 16217
= 16218 16176
= 16217 1
+ 64 16137
+ 16083 16221
+ 16123 16162
+ 16147 16223
= 16224 16176
= 16223 1
+ 64 16136
+ 16083 16227
+ 16123 16161
+ 16147 16229
= 16230 16176
= 16229 1
+ 64 16135
+ 16083 16233
+ 16123 16160
+ 16147 16235
= 16236 16176
= 16235 1
+ 64 16134
+ 16083 16239
+ 16123 16159
+ 16147 16241
= 16242 16176
= 16241 1
+ 64 16133
+ 16083 16245
+ 16123 16158
+ 16147 16247
= 16248 16176
= 16247 1
+ 64 16132
+ 16083 16251
+ 16123 16157
+ 16147 16253
= 16254 16176
= 16253 1
+ 64 16131
+ 16083 16257
+ 16123 16156
+ 16147 16259
= 16260 16176
+ 16123 16176
+ 16123 1
+ 16147 16263
= 16262 16264
+ 1100 8
+ 1100 1
+ 5 16267
= 16266 16268
all 16269
spec 34 64 2416
spec 16270 16083 16271
spec 16265 16089 16272
refl 16258
law 16274
subst 16261 16257 16091 16273 16275
spec 16265 16131 16272
subst 16256 16258 16092 16276 16277
refl 16252
law 16279
subst 16255 16251 16092 16278 16280
spec 16265 16132 16272
subst 16250 16252 16093 16281 16282
refl 16246
law 16284
subst 16249 16245 16093 16283 16285
spec 16265 16133 16272
subst 16244 16246 16094 16286 16287
refl 16240
law 16289
subst 16243 16239 16094 16288 16290
spec 16265 16134 16272
subst 16238 16240 16095 16291 16292
refl 16234
law 16294
subst 16237 16233 16095 16293 16295
spec 16265 16135 16272
subst 16232 16234 16096 16296 16297
refl 16228
law 16299
subst 16231 16227 16096 16298 16300
spec 16265 16136 16272
subst 16226 16228 16097 16301 16302
refl 16222
law 16304
subst 16225 16221 16097 16303 16305
spec 16265 16137 16272
subst 16220 16222 16098 16306 16307
refl 16216
law 16309
subst 16219 16215 16098 16308 16310
spec 16265 16138 16272
subst 16214 16216 16099 16311 16312
refl 16210
law 16314
subst 16213 16209 16099 16313 16315
spec 16265 16139 16272
subst 16208 16210 16100 16316 16317
refl 16204
law 16319
subst 16207 16203 16100 16318 16320
spec 16265 16140 16272
subst 16202 16204 16101 16321 16322
refl 16198
law 16324
subst 16201 16197 16101 16323 16325
spec 16265 16141 16272
subst 16196 16198 16102 16326 16327
refl 16192
law 16329
subst 16195 16191 16102 16328 16330
spec 16265 16142 16272
subst 16190 16192 16103 16331 16332
refl 16186
law 16334
subst 16189 16185 16103 16333 16335
spec 16265 16143 16272
subst 16184 16186 16104 16336 16337
refl 16180
law 16339
subst 16183 16179 16104 16338 16340
+ 16148 1
= 16342 16264
* 17 2314
* 17 16344
+ 16345 5
+ 16346 1
+ 16345 8
= 16347 16348
all 16349
spec 23 16083 2416
spec 16350 64 16351
spec 16343 16144 16352
subst 16178 16180 16105 16341 16353
refl 16173
law 16355
subst 16177 16172 16105 16354 16356
+ 16149 1
+ 16147 16342
= 16358 16359
spec 16350 16129 16351
spec 16360 16144 16361
subst 16171 16173 16106 16357 16362
* 5 16121
* 16117 16121
+ 16364 16365
* 17 16126
* 10101 16126
+ 16367 16368
= 16369 1
+ 16130 16365
+ 16149 16368
= 16372 16358
= 16368 1
+ 16083 16088
+ 16083 16375
+ 16083 16376
+ 16083 16377
+ 16083 16378
+ 16083 16379
+ 16083 16380
+ 16083 16381
+ 16083 16382
+ 16083 16383
+ 16083 16384
+ 16083 16385
+ 16130 16386
+ 16147 16154
+ 16147 16388
+ 16147 16389
+ 16147 16390
+ 16147 16391
+ 16147 16392
+ 16147 16393
+ 16147 16394
+ 16147 16395
+ 16147 16396
+ 16147 16397
+ 16147 16398
+ 16149 16399
= 16400 1
+ 16129 16386
+ 16083 16402
+ 16148 16399
+ 16147 16404
= 16405 16176
= 16404 1
+ 64 16386
+ 16083 16408
+ 16123 16399
+ 16147 16410
= 16411 16176
= 16410 1
+ 64 16385
+ 16083 16414
+ 16123 16398
+ 16147 16416
= 16417 16176
= 16416 1
+ 64 16384
+ 16083 16420
+ 16123 16397
+ 16147 16422
= 16423 16176
= 16422 1
+ 64 16383
+ 16083 16426
+ 16123 16396
+ 16147 16428
= 16429 16176
= 16428 1
+ 64 16382
+ 16083 16432
+ 16123 16395
+ 16147 16434
= 16435 16176
= 16434 1
+ 64 16381
+ 16083 16438
+ 16123 16394
+ 16147 16440
= 16441 16176
= 16440 1
+ 64 16380
+ 16083 16444
+ 16123 16393
+ 16147 16446
= 16447 16176
= 16446 1
+ 64 16379
+ 16083 16450
+ 16123 16392
+ 16147 16452
= 16453 16176
= 16452 1
+ 64 16378
+ 16083 16456
+ 16123 16391
+ 16147 16458
= 16459 16176
= 16458 1
+ 64 16377
+ 16083 16462
+ 16123 16390
+ 16147 16464
= 16465 16176
= 16464 1
+ 64 16376
+ 16083 16468
+ 16123 16389
+ 16147 16470
= 16471 16176
= 16470 1
+ 64 16375
+ 16083 16474
+ 16123 16388
+ 16147 16476
= 16477 16176
spec 16265 16088 16272
refl 16475
law 16480
subst 16478 16474 16131 16479 16481
spec 16265 16375 16272
subst 16473 16475 16132 16482 16483
refl 16469
law 16485
subst 16472 16468 16132 16484 16486
spec 16265 16376 16272
subst 16467 16469 16133 16487 16488
refl 16463
law 16490
subst 16466 16462 16133 16489 16491
spec 16265 16377 16272
subst 16461 16463 16134 16492 16493
refl 16457
law 16495
subst 16460 16456 16134 16494 16496
spec 16265 16378 16272
subst 16455 16457 16135 16497 16498
refl 16451
law 16500
subst 16454 16450 16135 16499 16501
spec 16265 16379 16272
subst 16449 16451 16136 16502 16503
refl 16445
law 16505
subst 16448 16444 16136 16504 16506
spec 16265 16380 16272
subst 16443 16445 16137 16507 16508
refl 16439
law 16510
subst 16442 16438 16137 16509 16511
spec 16265 16381 16272
subst 16437 16439 16138 16512 16513
refl 16433
law 16515
subst 16436 16432 16138 16514 16516
spec 16265 16382 16272
subst 16431 16433 16139 16517 16518
refl 16427
law 16520
subst 16430 16426 16139 16519 16521
spec 16265 16383 16272
subst 16425 16427 16140 16522 16523
refl 16421
law 16525
subst 16424 16420 16140 16524 16526
spec 16265 16384 16272
subst 16419 16421 16141 16527 16528
refl 16415
law 16530
subst 16418 16414 16141 16529 16531
spec 16265 16385 16272
subst 16413 16415 16142 16532 16533
refl 16409
law 16535
subst 16412 16408 16142 16534 16536
spec 16343 16386 16352
subst 16407 16409 16143 16537 16538
refl 16403
law 16540
subst 16406 16402 16143 16539 16541
spec 16360 16386 16361
subst 16401 16403 16144 16542 16543
* 16116 16121
+ 16364 16545
* 10100 16126
+ 16367 16547
= 16548 1
+ 16130 16545
+ 16149 16547
= 16551 16358
= 16547 1
+ 16083 16087
+ 16083 16554
+ 16083 16555
+ 16083 16556
+ 16083 16557
+ 16083 16558
+ 16083 16559
+ 16083 16560
+ 16083 16561
+ 16083 16562
+ 16130 16563
+ 16147 16153
+ 16147 16565
+ 16147 16566
+ 16147 16567
+ 16147 16568
+ 16147 16569
+ 16147 16570
+ 16147 16571
+ 16147 16572
+ 16147 16573
+ 16149 16574
= 16575 1
+ 16129 16563
+ 16083 16577
+ 16148 16574
+ 16147 16579
= 16580 16176
= 16579 1
+ 64 16563
+ 16083 16583
+ 16123 16574
+ 16147 16585
= 16586 16176
= 16585 1
+ 64 16562
+ 16083 16589
+ 16123 16573
+ 16147 16591
= 16592 16176
= 16591 1
+ 64 16561
+ 16083 16595
+ 16123 16572
+ 16147 16597
= 16598 16176
= 16597 1
+ 64 16560
+ 16083 16601
+ 16123 16571
+ 16147 16603
= 16604 16176
= 16603 1
+ 64 16559
+ 16083 16607
+ 16123 16570
+ 16147 16609
= 16610 16176
= 16609 1
+ 64 16558
+ 16083 16613
+ 16123 16569
+ 16147 16615
= 16616 16176
= 16615 1
+ 64 16557
+ 16083 16619
+ 16123 16568
+ 16147 16621
= 16622 16176
= 16621 1
+ 64 16556
+ 16083 16625
+ 16123 16567
+ 16147 16627
= 16628 16176
= 16627 1
+ 64 16555
+ 16083 16631
+ 16123 16566
+ 16147 16633
= 16634 16176
= 16633 1
+ 64 16554
+ 16083 16637
+ 16123 16565
+ 16147 16639
= 16640 16176
spec 16265 16087 16272
refl 16638
law 16643
subst 16641 16637 16375 16642 16644
spec 16265 16554 16272
subst 16636 16638 16376 16645 16646
refl 16632
law 16648
subst 16635 16631 16376 16647 16649
spec 16265 16555 16272
subst 16630 16632 16377 16650 16651
refl 16626
law 16653
subst 16629 16625 16377 16652 16654
spec 16265 16556 16272
subst 16624 16626 16378 16655 16656
refl 16620
law 16658
subst 16623 16619 16378 16657 16659
spec 16265 16557 16272
subst 16618 16620 16379 16660 16661
refl 16614
law 16663
subst 16617 16613 16379 16662 16664
spec 16265 16558 16272
subst 16612 16614 16380 16665 16666
refl 16608
law 16668
subst 16611 16607 16380 16667 16669
spec 16265 16559 16272
subst 16606 16608 16381 16670 16671
refl 16602
law 16673
subst 16605 16601 16381 16672 16674
spec 16265 16560 16272
subst 16600 16602 16382 16675 16676
refl 16596
law 16678
subst 16599 16595 16382 16677 16679
spec 16265 16561 16272
subst 16594 16596 16383 16680 16681
refl 16590
law 16683
subst 16593 16589 16383 16682 16684
spec 16265 16562 16272
subst 16588 16590 16384 16685 16686
refl 16584
law 16688
subst 16587 16583 16384 16687 16689
spec 16343 16563 16352
subst 16582 16584 16385 16690 16691
refl 16578
law 16693
subst 16581 16577 16385 16692 16694
spec 16360 16563 16361
subst 16576 16578 16386 16695 16696
* 16115 16121
+ 16364 16698
* 10099 16126
+ 16367 16700
= 16701 1
+ 16130 16698
+ 16149 16700
= 16704 16358
= 16700 1
+ 16083 16086
+ 16083 16707
+ 16083 16708
+ 16083 16709
+ 16083 16710
+ 16083 16711
+ 16083 16712
+ 16083 16713
+ 16130 16714
+ 16147 16152
+ 16147 16716
+ 16147 16717
+ 16147 16718
+ 16147 16719
+ 16147 16720
+ 16147 16721
+ 16147 16722
+ 16149 16723
= 16724 1
+ 16129 16714
+ 16083 16726
+ 16148 16723
+ 16147 16728
= 16729 16176
= 16728 1
+ 64 16714
+ 16083 16732
+ 16123 16723
+ 16147 16734
= 16735 16176
= 16734 1
+ 64 16713
+ 16083 16738
+ 16123 16722
+ 16147 16740
= 16741 16176
= 16740 1
+ 64 16712
+ 16083 16744
+ 16123 16721
+ 16147 16746
= 16747 16176
= 16746 1
+ 64 16711
+ 16083 16750
+ 16123 16720
+ 16147 16752
= 16753 16176
= 16752 1
+ 64 16710
+ 16083 16756
+ 16123 16719
+ 16147 16758
= 16759 16176
= 16758 1
+ 64 16709
+ 16083 16762
+ 16123 16718
+ 16147 16764
= 16765 16176
= 16764 1
+ 64 16708
+ 16083 16768
+ 16123 16717
+ 16147 16770
= 16771 16176
= 16770 1
+ 64 16707
+ 16083 16774
+ 16123 16716
+ 16147 16776
= 16777 16176
spec 16265 16086 16272
refl 16775
law 16780
subst 16778 16774 16554 16779 16781
spec 16265 16707 16272
subst 16773 16775 16555 16782 16783
refl 16769
law 16785
subst 16772 16768 16555 16784 16786
spec 16265 16708 16272
subst 16767 16769 16556 16787 16788
refl 16763
law 16790
subst 16766 16762 16556 16789 16791
spec 16265 16709 16272
subst 16761 16763 16557 16792 16793
refl 16757
law 16795
subst 16760 16756 16557 16794 16796
spec 16265 16710 16272
subst 16755 16757 16558 16797 16798
refl 16751
law 16800
subst 16754 16750 16558 16799 16801
spec 16265 16711 16272
subst 16749 16751 16559 16802 16803
refl 16745
law 16805
subst 16748 16744 16559 16804 16806
spec 16265 16712 16272
subst 16743 16745 16560 16807 16808
refl 16739
law 16810
subst 16742 16738 16560 16809 16811
spec 16265 16713 16272
subst 16737 16739 16561 16812 16813
refl 16733
law 16815
subst 16736 16732 16561 16814 16816
spec 16343 16714 16352
subst 16731 16733 16562 16817 16818
refl 16727
law 16820
subst 16730 16726 16562 16819 16821
spec 16360 16714 16361
subst 16725 16727 16563 16822 16823
* 7517 16121
+ 16364 16825
* 10098 16126
+ 16367 16827
= 16828 1
+ 16130 16825
+ 16149 16827
= 16831 16358
= 16827 1
+ 16083 16085
+ 16083 16834
+ 16083 16835
+ 16083 16836
+ 16083 16837
+ 16083 16838
+ 16130 16839
+ 16147 16151
+ 16147 16841
+ 16147 16842
+ 16147 16843
+ 16147 16844
+ 16147 16845
+ 16149 16846
= 16847 1
+ 16129 16839
+ 16083 16849
+ 16148 16846
+ 16147 16851
= 16852 16176
= 16851 1
+ 64 16839
+ 16083 16855
+ 16123 16846
+ 16147 16857
= 16858 16176
= 16857 1
+ 64 16838
+ 16083 16861
+ 16123 16845
+ 16147 16863
= 16864 16176
= 16863 1
+ 64 16837
+ 16083 16867
+ 16123 16844
+ 16147 16869
= 16870 16176
= 16869 1
+ 64 16836
+ 16083 16873
+ 16123 16843
+ 16147 16875
= 16876 16176
= 16875 1
+ 64 16835
+ 16083 16879
+ 16123 16842
+ 16147 16881
= 16882 16176
= 16881 1
+ 64 16834
+ 16083 16885
+ 16123 16841
+ 16147 16887
= 16888 16176
spec 16265 16085 16272
refl 16886
law 16891
subst 16889 16885 16707 16890 16892
spec 16265 16834 16272
subst 16884 16886 16708 16893 16894
refl 16880
law 16896
subst 16883 16879 16708 16895 16897
spec 16265 16835 16272
subst 16878 16880 16709 16898 16899
refl 16874
law 16901
subst 16877 16873 16709 16900 16902
spec 16265 16836 16272
subst 16872 16874 16710 16903 16904
refl 16868
law 16906
subst 16871 16867 16710 16905 16907
spec 16265 16837 16272
subst 16866 16868 16711 16908 16909
refl 16862
law 16911
subst 16865 16861 16711 16910 16912
spec 16265 16838 16272
subst 16860 16862 16712 16913 16914
refl 16856
law 16916
subst 16859 16855 16712 16915 16917
spec 16343 16839 16352
subst 16854 16856 16713 16918 16919
refl 16850
law 16921
subst 16853 16849 16713 16920 16922
spec 16360 16839 16361
subst 16848 16850 16714 16923 16924
* 7516 16121
+ 16364 16926
* 10097 16126
+ 16367 16928
= 16929 1
+ 16130 16926
+ 16149 16928
= 16932 16358
= 16928 1
+ 16083 16084
+ 16083 16935
+ 16083 16936
+ 16083 16937
+ 16130 16938
+ 16147 16150
+ 16147 16940
+ 16147 16941
+ 16147 16942
+ 16149 16943
= 16944 1
+ 16129 16938
+ 16083 16946
+ 16148 16943
+ 16147 16948
= 16949 16176
= 16948 1
+ 64 16938
+ 16083 16952
+ 16123 16943
+ 16147 16954
= 16955 16176
= 16954 1
+ 64 16937
+ 16083 16958
+ 16123 16942
+ 16147 16960
= 16961 16176
= 16960 1
+ 64 16936
+ 16083 16964
+ 16123 16941
+ 16147 16966
= 16967 16176
= 16966 1
+ 64 16935
+ 16083 16970
+ 16123 16940
+ 16147 16972
= 16973 16176
spec 16265 16084 16272
refl 16971
law 16976
subst 16974 16970 16834 16975 16977
spec 16265 16935 16272
subst 16969 16971 16835 16978 16979
refl 16965
law 16981
subst 16968 16964 16835 16980 16982
spec 16265 16936 16272
subst 16963 16965 16836 16983 16984
refl 16959
law 16986
subst 16962 16958 16836 16985 16987
spec 16265 16937 16272
subst 16957 16959 16837 16988 16989
refl 16953
law 16991
subst 16956 16952 16837 16990 16992
spec 16343 16938 16352
subst 16951 16953 16838 16993 16994
refl 16947
law 16996
subst 16950 16946 16838 16995 16997
spec 16360 16938 16361
subst 16945 16947 16839 16998 16999
* 7151 16121
+ 16364 17001
* 10096 16126
+ 16367 17003
= 17004 1
+ 16130 17001
+ 16149 17003
= 17007 16358
= 17003 1
+ 16130 16130
+ 16149 16149
= 17011 1
+ 16129 16130
+ 16083 17013
+ 16148 16149
+ 16147 17015
= 17016 16176
= 17015 1
+ 64 16130
+ 16083 17019
+ 16123 16149
+ 16147 17021
= 17022 16176
= 17021 1
+ 64 16129
+ 16083 17025
+ 16123 16148
+ 16147 17027
= 17028 16176
spec 16265 64 16272
refl 17026
law 17031
subst 17029 17025 16935 17030 17032
spec 16265 16129 16272
subst 17024 17026 16936 17033 17034
refl 17020
law 17036
subst 17023 17019 16936 17035 17037
spec 16343 16130 16352
subst 17018 17020 16937 17038 17039
refl 17014
law 17041
subst 17017 17013 16937 17040 17042
spec 16360 16130 16361
subst 17012 17014 16938 17043 17044
+ 16364 16364
+ 16367 16367
= 17047 1
+ 16130 16364
+ 16149 16367
= 17050 16358
= 16367 1
+ 16083 16083
+ 64 17053
+ 16147 16147
+ 16123 17055
= 17056 1
+ 64 16083
+ 16083 17058
+ 16123 16147
+ 16147 17060
= 17061 16176
+ 1 16123
= 16263 17063
spec 15 64 2416
spec 17064 16083 17065
refl 17059
law 17067
subst 17062 17058 16129 17066 17068
spec 16265 16083 16272
subst 17057 17059 16130 17069 17070
* 5 16120
+ 59 17072
* 17 16125
+ 69 17074
= 17075 1
+ 64 17072
+ 16123 17074
= 17078 16263
= 17074 1
* 5 16119
+ 17081 17081
* 17 16124
+ 17083 17083
= 17084 1
+ 16083 17081
+ 16147 17083
= 17087 16176
= 17083 1
* 5 64
* 1 17090
* 17 16123
* 5 17092
= 17093 59
= 17092 1
* 64 5
* 16123 1
* 5 70
= 17097 17098
spec 85 5 11091
spec 17099 5 17100
* 59 5
* 69 17
= 17103 10061
= 70 10061
spec 66 5 2416
spec 17105 1 17106
refl 17102
law 17108
subst 17104 59 64 17107 17109
= 1 17103
all 11106
spec 86 5 2416
spec 17112 1 17113
spec 84 5 17114
subst 17111 17102 17090 17115 17109
subst 17095 17102 17096 17110 17116
subst 17095 17096 11337 17101 17117
refl 17091
law 17119
subst 17094 17090 11337 17118 17120
* 64 64
spec 17099 64 17100
* 59 64
* 69 16123
* 1 16123
= 17125 17126
refl 17124
law 17128
subst 17127 59 64 17107 17129
= 1 17125
spec 84 64 17114
subst 17131 17124 17081 17132 17129
subst 17089 17124 17122 17130 17133
subst 17089 17122 17091 17123 17134
subst 17089 17091 16083 17121 17135
refl 17086
law 17137
subst 17088 17081 16083 17136 17138
+ 1 17083
= 17084 17140
refl 17082
law 17142
subst 17141 17081 16083 17136 17143
subst 17085 17086 17053 17139 17144
+ 16124 1
* 17 17146
+ 17083 70
= 17147 17148
spec 12842 16119 12843
spec 17149 16119 17150
subst 17080 17082 17053 17145 17151
refl 17077
law 17153
subst 17079 17072 17053 17152 17154
+ 1 17074
= 17075 17156
refl 17073
law 17158
subst 17157 59 64 17107 17159
subst 17076 17077 17054 17155 17160
spec 12842 1 12843
spec 72 16120 17162
subst 17052 17073 17054 17161 17163
subst 17052 17054 16130 17071 17164
refl 17049
law 17166
subst 17051 16364 16130 17165 17167
+ 1 16367
= 17047 17169
refl 17046
law 17171
subst 17170 16364 16130 17165 17172
subst 17048 17049 17010 17168 17173
= 12444 12453
* 150 1
+ 703 59
= 17176 17177
all 17178
spec 80 5 2416
spec 17179 5 17180
spec 17175 16121 17181
subst 17009 17046 17010 17174 17182
subst 17009 17010 16938 17045 17183
refl 17006
law 17185
subst 17008 17001 16938 17184 17186
+ 1 17003
= 17004 17188
refl 17002
law 17190
subst 17189 16364 16130 17165 17191
subst 17005 17006 16939 17187 17192
= 12435 12445
spec 17179 7151 17180
spec 17194 16121 17195
subst 16934 17002 16939 17193 17196
subst 16934 16939 16839 17000 17197
refl 16931
law 17199
subst 16933 16926 16839 17198 17200
+ 1 16928
= 16929 17202
refl 16927
law 17204
subst 17203 16364 16130 17165 17205
subst 16930 16931 16840 17201 17206
= 12432 12436
spec 17179 7516 17180
spec 17208 16121 17209
subst 16833 16927 16840 17207 17210
subst 16833 16840 16714 16925 17211
refl 16830
law 17213
subst 16832 16825 16714 17212 17214
+ 1 16827
= 16828 17216
refl 16826
law 17218
subst 17217 16364 16130 17165 17219
subst 16829 16830 16715 17215 17220
* 10099 1
+ 70 12432
= 17222 17223
spec 17179 7517 17180
spec 17224 16121 17225
subst 16706 16826 16715 17221 17226
subst 16706 16715 16563 16824 17227
refl 16703
law 17229
subst 16705 16698 16563 17228 17230
+ 1 16700
= 16701 17232
refl 16699
law 17234
subst 17233 16364 16130 17165 17235
subst 16702 16703 16564 17231 17236
* 10100 1
+ 70 17222
= 17238 17239
spec 17179 16115 17180
spec 17240 16121 17241
subst 16553 16699 16564 17237 17242
subst 16553 16564 16386 16697 17243
refl 16550
law 17245
subst 16552 16545 16386 17244 17246
+ 1 16547
= 16548 17248
refl 16546
law 17250
subst 17249 16364 16130 17165 17251
subst 16549 16550 16387 17247 17252
* 10101 1
+ 70 17238
= 17254 17255
spec 17179 16116 17180
spec 17256 16121 17257
subst 16374 16546 16387 17253 17258
subst 16374 16387 16144 16544 17259
refl 16371
law 17261
subst 16373 16365 16144 17260 17262
+ 1 16368
= 16369 17264
refl 16366
law 17266
subst 17265 16364 16130 17165 17267
subst 16370 16371 16145 17263 17268
* 10102 1
+ 70 17254
= 17270 17271
spec 17179 16117 17180
spec 17272 16121 17273
subst 16128 16366 16145 17269 17274
subst 16128 16145 16106 16363 17275
* 16118 2092
* 10102 16109
= 17278 17270
= 16109 8
= 16108 1
* 7151 2090
* 10096 1532
= 17283 1
* 5 2090
+ 17285 17285
* 17 1532
+ 17287 17287
= 17288 1
+ 16119 17285
+ 16124 17287
= 17291 17146
= 17287 1
* 1 59
* 5 69
= 17295 59
refl 17294
law 17297
subst 17296 59 64 17107 17298
* 64 1
spec 17099 1 17100
* 59 1
* 69 5
= 17303 64
refl 17302
law 17305
subst 17304 59 64 17107 17306
= 1 17303
spec 84 1 17114
subst 17308 17302 17285 17309 17306
subst 17293 17302 17300 17307 17310
subst 17293 17300 17294 17301 17311
subst 17293 17294 16119 17299 17312
refl 17290
law 17314
subst 17292 17285 16119 17313 17315
+ 1 17287
= 17288 17317
refl 17286
law 17319
subst 17318 17285 16119 17313 17320
subst 17289 17290 16120 17316 17321
spec 17175 2090 17181
subst 17284 17286 16120 17322 17323
= 16108 11337
refl 2091
law 17326
subst 17325 1447 7151 16059 17327
subst 17281 17282 16120 17324 17328
refl 2092
law 17330
subst 17280 2091 16120 17329 17331
refl 17277
law 17333
subst 17279 2092 16121 17332 17334
* 1 16109
= 16110 17336
= 15267 1
* 2623 5
= 15293 1
* 2622 5
+ 373 17341
= 15297 1
+ 5 17341
= 15301 25
= 15296 1
* 2621 5
+ 373 17347
= 15306 1
+ 5 17347
= 15310 25
= 15305 1
* 2620 5
+ 373 17353
= 15315 1
+ 5 17353
= 15319 25
= 15314 1
* 2619 5
+ 373 17359
= 15323 1
+ 5 17359
= 15326 25
= 12494 1
* 2618 5
+ 373 17365
= 12498 1
+ 5 17365
= 12502 25
= 12497 1
+ 373 7293
= 12506 1
+ 5 7293
= 12509 25
refl 17373
law 17375
subst 17374 7293 7151 16054 17376
+ 1 11340
= 12506 17378
refl 17371
law 17380
subst 17379 373 5 15929 17381
subst 17372 17373 7516 17377 17382
spec 7060 5 7061
subst 17370 17371 7516 17383 17384
refl 17368
law 17386
subst 17369 17365 7516 17385 17387
+ 1 12497
= 12498 17389
refl 17366
law 17391
subst 17390 373 5 15929 17392
subst 17367 17368 7517 17388 17393
spec 7076 5 7077
subst 17364 17366 7517 17394 17395
refl 17362
law 17397
subst 17363 17359 7517 17396 17398
+ 1 12494
= 15323 17400
refl 17360
law 17402
subst 17401 373 5 15929 17403
subst 17361 17362 16115 17399 17404
spec 7092 5 7093
subst 17358 17360 16115 17405 17406
refl 17356
law 17408
subst 17357 17353 16115 17407 17409
+ 1 15314
= 15315 17411
refl 17354
law 17413
subst 17412 373 5 15929 17414
subst 17355 17356 16116 17410 17415
spec 7108 5 7109
subst 17352 17354 16116 17416 17417
refl 17350
law 17419
subst 17351 17347 16116 17418 17420
+ 1 15305
= 15306 17422
refl 17348
law 17424
subst 17423 373 5 15929 17425
subst 17349 17350 16117 17421 17426
spec 7124 5 7125
subst 17346 17348 16117 17427 17428
refl 17344
law 17430
subst 17345 17341 16117 17429 17431
+ 1 15296
= 15297 17433
refl 17342
law 17435
subst 17434 373 5 15929 17436
subst 17343 17344 16118 17432 17437
spec 7140 5 7141
subst 17340 17342 16118 17438 17439
= 15267 10061
refl 2089
law 17442
subst 17441 2088 2623 15481 17443
subst 17338 17339 16118 17440 17444
refl 2093
law 17446
subst 17337 2089 16118 17445 17447
subst 16114 17277 16122 17335 17448
subst 16114 16122 16106 17276 17449
refl 2094
law 17451
subst 16113 2093 16106 17450 17452
subst 16112 2094 16107 17453 17452
+ 51 16086
* 17455 17455
+ 51 16152
* 17457 17457
= 17458 1
+ 16083 16714
+ 16083 17460
+ 16083 17461
+ 16083 17462
+ 16083 17463
+ 16083 17464
+ 16083 17465
+ 16083 17466
+ 17455 17467
+ 16147 16723
+ 16147 17469
+ 16147 17470
+ 16147 17471
+ 16147 17472
+ 16147 17473
+ 16147 17474
+ 16147 17475
+ 17457 17476
= 17477 1
+ 16086 17467
+ 51 17479
+ 16152 17476
+ 51 17481
= 17482 445
= 17481 1
+ 16083 16144
+ 16083 17485
+ 64 17486
+ 16147 16169
+ 16147 17488
+ 16123 17489
= 17490 1
+ 64 17485
+ 16083 17492
+ 16123 17488
+ 16147 17494
= 17495 16176
= 17494 1
spec 16265 16144 16272
subst 17497 16180 16105 16341 17498
refl 17493
law 17500
subst 17496 17492 16105 17499 17501
spec 16265 17485 16272
subst 17491 17493 16106 17502 17503
+ 16085 17467
+ 64 17505
+ 16151 17476
+ 16123 17507
= 17508 16263
= 17507 1
+ 16083 16386
+ 16083 17511
+ 16083 17512
+ 16083 17513
+ 64 17514
+ 16147 16399
+ 16147 17516
+ 16147 17517
+ 16147 17518
+ 16123 17519
= 17520 1
+ 64 17513
+ 16083 17522
+ 16123 17518
+ 16147 17524
= 17525 16176
= 17524 1
+ 64 17512
+ 16083 17528
+ 16123 17517
+ 16147 17530
= 17531 16176
= 17530 1
+ 64 17511
+ 16083 17534
+ 16123 17516
+ 16147 17536
= 17537 16176
= 17536 1
spec 16265 16386 16272
subst 17539 16409 16143 16537 17540
refl 17535
law 17542
subst 17538 17534 16143 17541 17543
spec 16265 17511 16272
subst 17533 17535 16144 17544 17545
refl 17529
law 17547
subst 17532 17528 16144 17546 17548
spec 16265 17512 16272
subst 17527 17529 17485 17549 17550
refl 17523
law 17552
subst 17526 17522 17485 17551 17553
spec 16265 17513 16272
subst 17521 17523 17486 17554 17555
+ 16084 17467
+ 64 17557
+ 16150 17476
+ 16123 17559
= 17560 16263
= 17559 1
+ 16083 16563
+ 16083 17563
+ 16083 17564
+ 16083 17565
+ 16083 17566
+ 16083 17567
+ 64 17568
+ 16147 16574
+ 16147 17570
+ 16147 17571
+ 16147 17572
+ 16147 17573
+ 16147 17574
+ 16123 17575
= 17576 1
+ 64 17567
+ 16083 17578
+ 16123 17574
+ 16147 17580
= 17581 16176
= 17580 1
+ 64 17566
+ 16083 17584
+ 16123 17573
+ 16147 17586
= 17587 16176
= 17586 1
+ 64 17565
+ 16083 17590
+ 16123 17572
+ 16147 17592
= 17593 16176
= 17592 1
+ 64 17564
+ 16083 17596
+ 16123 17571
+ 16147 17598
= 17599 16176
= 17598 1
+ 64 17563
+ 16083 17602
+ 16123 17570
+ 16147 17604
= 17605 16176
= 17604 1
spec 16265 16563 16272
subst 17607 16584 16385 16690 17608
refl 17603
law 17610
subst 17606 17602 16385 17609 17611
spec 16265 17563 16272
subst 17601 17603 16386 17612 17613
refl 17597
law 17615
subst 17600 17596 16386 17614 17616
spec 16265 17564 16272
subst 17595 17597 17511 17617 17618
refl 17591
law 17620
subst 17594 17590 17511 17619 17621
spec 16265 17565 16272
subst 17589 17591 17512 17622 17623
refl 17585
law 17625
subst 17588 17584 17512 17624 17626
spec 16265 17566 16272
subst 17583 17585 17513 17627 17628
refl 17579
law 17630
subst 17582 17578 17513 17629 17631
spec 16265 17567 16272
subst 17577 17579 17514 17632 17633
+ 64 17467
+ 64 17635
+ 16123 17476
+ 16123 17637
= 17638 16263
= 17637 1
+ 64 17466
+ 16083 17641
+ 16123 17475
+ 16147 17643
= 17644 16176
= 17643 1
+ 64 17465
+ 16083 17647
+ 16123 17474
+ 16147 17649
= 17650 16176
= 17649 1
+ 64 17464
+ 16083 17653
+ 16123 17473
+ 16147 17655
= 17656 16176
= 17655 1
+ 64 17463
+ 16083 17659
+ 16123 17472
+ 16147 17661
= 17662 16176
= 17661 1
+ 64 17462
+ 16083 17665
+ 16123 17471
+ 16147 17667
= 17668 16176
= 17667 1
+ 64 17461
+ 16083 17671
+ 16123 17470
+ 16147 17673
= 17674 16176
= 17673 1
+ 64 17460
+ 16083 17677
+ 16123 17469
+ 16147 17679
= 17680 16176
= 17679 1
spec 16265 16714 16272
subst 17682 16733 16562 16817 17683
refl 17678
law 17685
subst 17681 17677 16562 17684 17686
spec 16265 17460 16272
subst 17676 17678 16563 17687 17688
refl 17672
law 17690
subst 17675 17671 16563 17689 17691
spec 16265 17461 16272
subst 17670 17672 17563 17692 17693
refl 17666
law 17695
subst 17669 17665 17563 17694 17696
spec 16265 17462 16272
subst 17664 17666 17564 17697 17698
refl 17660
law 17700
subst 17663 17659 17564 17699 17701
spec 16265 17463 16272
subst 17658 17660 17565 17702 17703
refl 17654
law 17705
subst 17657 17653 17565 17704 17706
spec 16265 17464 16272
subst 17652 17654 17566 17707 17708
refl 17648
law 17710
subst 17651 17647 17566 17709 17711
spec 16265 17465 16272
subst 17646 17648 17567 17712 17713
refl 17642
law 17715
subst 17645 17641 17567 17714 17716
spec 16265 17466 16272
subst 17640 17642 17568 17717 17718
refl 17636
law 17720
subst 17639 17635 17568 17719 17721
+ 16150 1
+ 16123 16263
= 17723 17724
+ 1100 5
+ 17726 1
= 17727 16266
all 17728
spec 23 64 2416
spec 17729 64 17730
spec 17725 17467 17731
subst 17562 17636 17569 17722 17732
subst 17562 17569 17514 17634 17733
refl 17558
law 17735
subst 17561 17557 17514 17734 17736
+ 16151 1
+ 16123 17723
= 17738 17739
spec 17729 16084 17730
spec 17740 17467 17741
subst 17510 17558 17515 17737 17742
subst 17510 17515 17486 17556 17743
refl 17506
law 17745
subst 17509 17505 17486 17744 17746
+ 16152 1
+ 16123 17738
= 17748 17749
spec 17729 16085 17730
spec 17750 17467 17751
subst 17484 17506 17487 17747 17752
subst 17484 17487 16106 17504 17753
refl 17480
law 17755
subst 17483 17479 16106 17754 17756
+ 17457 1
+ 51 17748
= 17758 17759
spec 3740 16086 3741
spec 17760 17467 17761
subst 17478 17480 16107 17757 17762
* 51 17455
* 16086 17455
+ 17764 17765
* 51 17457
* 16152 17457
+ 17767 17768
= 17769 1
+ 17455 17765
+ 17457 17768
= 17772 17758
= 17768 1
+ 16083 16130
+ 16083 17775
+ 16083 16839
+ 16083 17777
+ 16083 17778
+ 16083 17779
+ 16083 17780
+ 16083 17781
+ 17776 17782
+ 16147 16149
+ 16147 17784
+ 16147 16846
+ 16147 17786
+ 16147 17787
+ 16147 17788
+ 16147 17789
+ 16147 17790
+ 17785 17791
= 17792 1
+ 17775 17782
+ 16083 17794
+ 17784 17791
+ 16147 17796
= 17797 16176
= 17796 1
+ 16130 17782
+ 16083 17800
+ 16149 17791
+ 16147 17802
= 17803 16176
= 17802 1
+ 16129 17782
+ 16083 17806
+ 16148 17791
+ 16147 17808
= 17809 16176
= 17808 1
+ 64 17782
+ 16083 17812
+ 16123 17791
+ 16147 17814
= 17815 16176
= 17814 1
+ 64 17781
+ 16083 17818
+ 16123 17790
+ 16147 17820
= 17821 16176
= 17820 1
+ 64 17780
+ 16083 17824
+ 16123 17789
+ 16147 17826
= 17827 16176
= 17826 1
+ 64 17779
+ 16083 17830
+ 16123 17788
+ 16147 17832
= 17833 16176
= 17832 1
+ 64 17778
+ 16083 17836
+ 16123 17787
+ 16147 17838
= 17839 16176
= 17838 1
+ 64 17777
+ 16083 17842
+ 16123 17786
+ 16147 17844
= 17845 16176
= 17844 1
spec 16265 16839 16272
subst 17847 16856 16713 16918 17848
refl 17843
law 17850
subst 17846 17842 16713 17849 17851
spec 16265 17777 16272
subst 17841 17843 16714 17852 17853
refl 17837
law 17855
subst 17840 17836 16714 17854 17856
spec 16265 17778 16272
subst 17835 17837 17460 17857 17858
refl 17831
law 17860
subst 17834 17830 17460 17859 17861
spec 16265 17779 16272
subst 17829 17831 17461 17862 17863
refl 17825
law 17865
subst 17828 17824 17461 17864 17866
spec 16265 17780 16272
subst 17823 17825 17462 17867 17868
refl 17819
law 17870
subst 17822 17818 17462 17869 17871
spec 16265 17781 16272
subst 17817 17819 17463 17872 17873
refl 17813
law 17875
subst 17816 17812 17463 17874 17876
spec 16343 17782 16352
subst 17811 17813 17464 17877 17878
refl 17807
law 17880
subst 17810 17806 17464 17879 17881
spec 16360 17782 16361
subst 17805 17807 17465 17882 17883
refl 17801
law 17885
subst 17804 17800 17465 17884 17886
+ 17784 1
+ 16147 16358
= 17888 17889
spec 16350 16130 16351
spec 17890 17782 17891
subst 17799 17801 17466 17887 17892
refl 17795
law 17894
subst 17798 17794 17466 17893 17895
+ 17785 1
+ 16147 17888
= 17897 17898
spec 16350 17775 16351
spec 17899 17782 17900
subst 17793 17795 17467 17896 17901
* 64 17455
* 16085 17455
+ 17903 17904
* 16123 17457
* 16151 17457
+ 17906 17907
= 17908 1
+ 17776 17904
+ 17785 17907
= 17911 17897
= 17907 1
+ 16083 16938
+ 16083 17914
+ 16083 17915
+ 16083 17916
+ 17776 17917
+ 16147 16943
+ 16147 17919
+ 16147 17920
+ 16147 17921
+ 17785 17922
= 17923 1
+ 17775 17917
+ 16083 17925
+ 17784 17922
+ 16147 17927
= 17928 16176
= 17927 1
+ 16130 17917
+ 16083 17931
+ 16149 17922
+ 16147 17933
= 17934 16176
= 17933 1
+ 16129 17917
+ 16083 17937
+ 16148 17922
+ 16147 17939
= 17940 16176
= 17939 1
+ 64 17917
+ 16083 17943
+ 16123 17922
+ 16147 17945
= 17946 16176
= 17945 1
+ 64 17916
+ 16083 17949
+ 16123 17921
+ 16147 17951
= 17952 16176
= 17951 1
+ 64 17915
+ 16083 17955
+ 16123 17920
+ 16147 17957
= 17958 16176
= 17957 1
+ 64 17914
+ 16083 17961
+ 16123 17919
+ 16147 17963
= 17964 16176
= 17963 1
spec 16265 16938 16272
subst 17966 16953 16838 16993 17967
refl 17962
law 17969
subst 17965 17961 16838 17968 17970
spec 16265 17914 16272
subst 17960 17962 16839 17971 17972
refl 17956
law 17974
subst 17959 17955 16839 17973 17975
spec 16265 17915 16272
subst 17954 17956 17777 17976 17977
refl 17950
law 17979
subst 17953 17949 17777 17978 17980
spec 16265 17916 16272
subst 17948 17950 17778 17981 17982
refl 17944
law 17984
subst 17947 17943 17778 17983 17985
spec 16343 17917 16352
subst 17942 17944 17779 17986 17987
refl 17938
law 17989
subst 17941 17937 17779 17988 17990
spec 16360 17917 16361
subst 17936 17938 17780 17991 17992
refl 17932
law 17994
subst 17935 17931 17780 17993 17995
spec 17890 17917 17891
subst 17930 17932 17781 17996 17997
refl 17926
law 17999
subst 17929 17925 17781 17998 18000
spec 17899 17917 17900
subst 17924 17926 17782 18001 18002
* 16084 17455
+ 17903 18004
* 16150 17457
+ 17906 18006
= 18007 1
+ 17776 18004
+ 17785 18006
= 18010 17897
= 18006 1
+ 17776 17776
+ 17785 17785
= 18014 1
+ 17775 17776
+ 16083 18016
+ 17784 17785
+ 16147 18018
= 18019 16176
= 18018 1
+ 16130 17776
+ 16083 18022
+ 16149 17785
+ 16147 18024
= 18025 16176
= 18024 1
+ 16129 17776
+ 16083 18028
+ 16148 17785
+ 16147 18030
= 18031 16176
= 18030 1
+ 64 17776
+ 16083 18034
+ 16123 17785
+ 16147 18036
= 18037 16176
= 18036 1
+ 64 17775
+ 16083 18040
+ 16123 17784
+ 16147 18042
= 18043 16176
= 18042 1
spec 16265 16130 16272
subst 18045 17020 16937 17038 18046
refl 18041
law 18048
subst 18044 18040 16937 18047 18049
spec 16265 17775 16272
subst 18039 18041 16938 18050 18051
refl 18035
law 18053
subst 18038 18034 16938 18052 18054
spec 16343 17776 16352
subst 18033 18035 17914 18055 18056
refl 18029
law 18058
subst 18032 18028 17914 18057 18059
spec 16360 17776 16361
subst 18027 18029 17915 18060 18061
refl 18023
law 18063
subst 18026 18022 17915 18062 18064
spec 17890 17776 17891
subst 18021 18023 17916 18065 18066
refl 18017
law 18068
subst 18020 18016 17916 18067 18069
spec 17899 17776 17900
subst 18015 18017 17917 18070 18071
+ 17903 17903
+ 17906 17906
= 18074 1
+ 17776 17903
+ 17785 17906
= 18077 17897
= 17906 1
+ 16083 17053
+ 16083 18080
+ 64 18081
+ 16147 17055
+ 16147 18083
+ 16123 18084
= 18085 1
+ 64 18080
+ 16083 18087
+ 16123 18083
+ 16147 18089
= 18090 16176
= 18089 1
+ 16083 17054
+ 16147 17056
= 18094 16176
refl 18093
law 18096
subst 18095 17054 16130 17071 18097
spec 16265 17053 16272
subst 18092 18093 17775 18098 18099
refl 18088
law 18101
subst 18091 18087 17775 18100 18102
spec 16265 18080 16272
subst 18086 18088 17776 18103 18104
* 64 51
* 64 16086
+ 18106 18107
* 16123 51
* 16123 16152
+ 18109 18110
= 18111 1
+ 64 18107
+ 16123 18110
= 18114 16263
= 18110 1
* 64 16085
+ 17122 18117
* 16123 16123
* 16123 16151
+ 18119 18120
= 18121 1
+ 16083 18117
+ 16147 18120
= 18124 16176
= 18120 1
* 64 16084
+ 17122 18127
* 16123 16150
+ 18119 18129
= 18130 1
+ 16083 18127
+ 16147 18129
= 18133 16176
= 18129 1
+ 17122 17122
+ 18119 18119
= 18137 1
+ 16083 17122
+ 16147 18119
= 18140 16176
= 18119 1
subst 18142 17091 16083 17121 17123
refl 18139
law 18144
subst 18141 17122 16083 18143 18145
+ 1 18119
= 18137 18147
refl 18136
law 18149
subst 18148 17122 16083 18143 18150
subst 18138 18139 17053 18146 18151
* 16123 16263
+ 18119 17097
= 18153 18154
* 1100 8
* 1100 5
* 1100 1
+ 18157 18158
= 18156 18159
all 18160
spec 74 64 2416
spec 18161 64 18162
spec 18155 64 18163
subst 18135 18136 17053 18152 18164
refl 18132
law 18166
subst 18134 18127 17053 18165 18167
+ 1 18129
= 18130 18169
refl 18128
law 18171
subst 18170 17122 16083 18143 18172
subst 18131 18132 18080 18168 18173
spec 18155 16084 18163
subst 18126 18128 18080 18174 18175
refl 18123
law 18177
subst 18125 18117 18080 18176 18178
+ 1 18120
= 18121 18180
refl 18118
law 18182
subst 18181 17122 16083 18143 18183
subst 18122 18123 18081 18179 18184
spec 18155 16085 18163
subst 18116 18118 18081 18185 18186
refl 18113
law 18188
subst 18115 18107 18081 18187 18189
+ 1 18110
= 18111 18191
spec 53 64 2416
refl 18108
law 18194
subst 18192 18106 64 18193 18195
subst 18112 18113 18082 18190 18196
* 16123 445
+ 18109 17097
= 18198 18199
spec 18161 51 18162
spec 18200 16086 18201
subst 18079 18108 18082 18197 18202
subst 18079 18082 17776 18105 18203
refl 18076
law 18205
subst 18078 17903 17776 18204 18206
+ 1 17906
= 18074 18208
refl 18073
law 18210
subst 18209 17903 17776 18204 18211
subst 18075 18076 18013 18207 18212
* 16150 1
+ 17097 17097
= 18214 18215
* 17726 1
+ 18158 59
= 18217 18218
all 18219
spec 80 64 2416
spec 18220 64 18221
spec 18216 17455 18222
subst 18012 18073 18013 18213 18223
subst 18012 18013 17917 18072 18224
refl 18009
law 18226
subst 18011 18004 17917 18225 18227
+ 1 18006
= 18007 18229
refl 18005
law 18231
subst 18230 17903 17776 18204 18232
subst 18008 18009 17918 18228 18233
* 16151 1
+ 17097 18214
= 18235 18236
spec 18220 16084 18221
spec 18237 17455 18238
subst 17913 18005 17918 18234 18239
subst 17913 17918 17782 18003 18240
refl 17910
law 18242
subst 17912 17904 17782 18241 18243
+ 1 17907
= 17908 18245
refl 17905
law 18247
subst 18246 17903 17776 18204 18248
subst 17909 17910 17783 18244 18249
* 16152 1
+ 17097 18235
= 18251 18252
spec 18220 16085 18221
spec 18253 17455 18254
subst 17774 17905 17783 18250 18255
subst 17774 17783 17467 17902 18256
refl 17771
law 18258
subst 17773 17765 17467 18257 18259
+ 1 17768
= 17769 18261
= 17767 1
* 51 16086
+ 6911 18264
* 51 16152
+ 6911 18266
= 18267 1
+ 51 18264
+ 51 18266
= 18270 445
= 18266 1
* 51 64
* 51 16085
+ 18273 18274
* 51 16123
* 51 16151
+ 18276 18277
= 18278 1
+ 64 18274
+ 16123 18277
= 18281 16263
= 18277 1
* 51 16084
+ 18273 18284
* 51 16150
+ 18276 18286
= 18287 1
+ 64 18284
+ 16123 18286
= 18290 16263
= 18286 1
+ 18273 18273
+ 18276 18276
= 18294 1
+ 64 18273
+ 16123 18276
= 18297 16263
spec 56 64 2416
refl 18296
law 18300
subst 18298 18273 64 18299 18301
+ 1 18276
= 18294 18303
refl 18293
law 18305
subst 18304 18273 64 18299 18306
subst 18295 18296 16084 18302 18307
* 51 16263
+ 18276 55
= 18309 18310
spec 6972 64 6973
spec 18311 64 18312
subst 18292 18293 16084 18308 18313
refl 18289
law 18315
subst 18291 18284 16084 18314 18316
+ 1 18286
= 18287 18318
refl 18285
law 18320
subst 18319 18273 64 18299 18321
subst 18288 18289 16085 18317 18322
spec 18311 16084 18312
subst 18283 18285 16085 18323 18324
refl 18280
law 18326
subst 18282 18274 16085 18325 18327
+ 1 18277
= 18278 18329
refl 18275
law 18331
subst 18330 18273 64 18299 18332
subst 18279 18280 16086 18328 18333
spec 18311 16085 18312
subst 18272 18275 16086 18334 18335
refl 18269
law 18337
subst 18271 18264 16086 18336 18338
+ 1 18266
= 18267 18340
refl 18265
law 18342
subst 18341 6911 51 7017 18343
subst 18268 18269 17455 18339 18344
spec 7024 16086 7025
subst 18263 18265 17455 18345 18346
refl 17766
law 18348
subst 18262 17764 17455 18347 18349
subst 17770 17771 17468 18260 18350
* 17457 1
+ 55 18251
= 18352 18353
spec 7043 16086 7044
spec 18354 17455 18355
subst 17459 17766 17468 18351 18356
subst 17459 17468 16107 17763 18357
* 17455 2083
* 17457 16080
= 18360 18352
= 16080 445
= 16079 1
* 10098 5
= 18364 1
* 10097 5
+ 69 18366
= 18367 1
+ 64 8323
+ 16123 18366
= 18370 16263
= 18366 1
* 10096 5
+ 69 18373
= 18374 1
+ 64 7221
+ 16123 18373
= 18377 16263
= 18373 1
+ 69 69
= 18380 1
+ 64 59
+ 16123 69
= 18383 16263
refl 18382
law 18385
subst 18384 59 64 17107 18386
+ 1 69
= 18380 18388
refl 7222
law 18390
subst 18389 59 64 17107 18391
subst 18381 18382 16084 18387 18392
spec 17175 1 17181
subst 18379 7222 16084 18393 18394
refl 18376
law 18396
subst 18378 7221 16084 18395 18397
+ 1 18373
= 18374 18399
refl 8324
law 18401
subst 18400 59 64 17107 18402
subst 18375 18376 16085 18398 18403
spec 17194 1 17195
subst 18372 8324 16085 18404 18405
refl 18369
law 18407
subst 18371 8323 16085 18406 18408
+ 1 18366
= 18367 18410
refl 8340
law 18412
subst 18411 59 64 17107 18413
subst 18368 18369 16086 18409 18414
spec 17208 1 17209
subst 18365 8340 16086 18415 18416
= 16079 64
= 2141 1
= 2141 10061
refl 2081
law 18421
subst 18420 2080 2619 7495 18422
subst 18419 17359 7517 17396 18423
refl 2082
law 18425
subst 18418 2081 7517 18424 18426
subst 18363 8339 16086 18417 18427
refl 2083
law 18429
subst 18362 2082 16086 18428 18430
refl 18359
law 18432
subst 18361 2083 17455 18431 18433
* 1 16080
= 16081 18435
refl 2084
law 18437
subst 18436 2083 17455 18431 18438
subst 16082 18359 17456 18434 18439
subst 16082 17456 16107 18358 18440
subst 16082 16107 2094 17454 18441
gen 18442
gen 18443
mp 2097 16078 18444
intro 18445
+ 602 545
= 184 18447
imp 18448 89
all 18449
imp 18450 89
imp 18451 2017
all 18452
all 18453
+ 392 253
s 18455
* 18456 5
s 18457
= 2042 18458
imp 18459 89
all 18460
imp 18461 89
* 1 18458
+ 18463 2040
= 17 18464
imp 18465 89
all 18466
imp 18467 89
imp 18468 89
imp 18462 18469
imp 18470 89
imp 18471 89
imp 18454 18472
imp 18473 89
imp 18474 89
imp 387 18475
imp 18476 89
imp 18477 89
all 18478
imp 18479 89
imp 18480 89
all 18481
imp 18482 89
imp 14716 18483
all 18484
imp 2073 18485
all 18486
imp 391 618
all 18488
all 18489
imp 18490 429
imp 18491 89
imp 18492 89
imp 387 18493
imp 18494 89
imp 18495 89
all 18496
imp 18497 89
imp 18498 89
all 18499
imp 18500 89
+ 550 0
= 184 18502
imp 18503 89
all 18504
imp 18505 89
imp 18506 618
all 18507
all 18508
+ 255 0
s 18510
* 18511 5
s 18512
= 12863 18513
imp 18514 89
all 18515
imp 18516 89
* 1 18513
+ 18518 946
= 17 18519
imp 18520 89
all 18521
imp 18522 89
imp 18523 89
imp 18517 18524
imp 18525 89
imp 18526 89
imp 18509 18527
imp 18528 89
imp 18529 89
imp 387 18530
imp 18531 89
imp 18532 89
all 18533
imp 18534 89
imp 18535 89
all 18536
imp 18537 89
imp 18501 18538
all 18539
ind 2073
+ 602 0
= 184 18542
imp 18543 89
all 18544
imp 18545 89
imp 18546 2017
all 18547
all 18548
+ 392 0
s 18550
* 18551 5
s 18552
= 416 18553
imp 18554 89
all 18555
imp 18556 89
* 1 18553
+ 18558 127
= 17 18559
imp 18560 89
all 18561
imp 18562 89
imp 18563 89
imp 18557 18564
imp 18565 89
imp 18566 89
imp 18549 18567
imp 18568 89
imp 18569 89
imp 387 18570
imp 18571 89
imp 18572 89
all 18573
imp 18574 89
imp 18575 89
all 18576
imp 18577 89
= 1 69
= 70 17
imp 391 2017
all 18581
all 18582
imp 18583 429
imp 18584 89
imp 18585 89
imp 387 18586
imp 18587 89
imp 18588 89
all 18589
imp 18590 89
imp 18591 89
all 18592
imp 18593 89
imp 18594 441
spec 443 127 2416
spec 18595 1 18596
mp 18501 18597 2416
subst 1160 1 51 18598 14642
subst 18580 51 1 18599 12829
refl 59
law 18601
subst 18579 59 5 18600 18602
= 2217 1909
imp 18604 89
all 18605
imp 18606 89
+ 1914 255
= 17 18608
imp 18609 89
all 18610
imp 18611 89
imp 18612 89
imp 18607 18613
imp 18614 89
imp 18615 89
imp 12794 18616
imp 18617 89
imp 18618 89
imp 387 18619
imp 18620 89
imp 18621 89
all 18622
imp 18623 89
imp 18624 89
all 18625
imp 18626 89
+ 127 0
= 1 18628
add0 17
law 18630
refl 13379
law 18632
subst 18629 13379 17 18631 18633
subst 18627 17 13379 18634 2416
subst 18578 5 59 18603 18635
intro 18636
gen 18637
mp 18540 18541 18638
imp 14652 12684
all 18640
all 18641
imp 18642 14672
imp 18643 89
imp 18644 89
imp 387 18645
imp 18646 89
imp 18647 89
all 18648
imp 18649 89
imp 18650 89
all 18651
imp 18652 89
imp 2164 12757
all 18654
all 18655
imp 18656 9433
imp 18657 89
imp 18658 89
imp 387 18659
imp 18660 89
imp 18661 89
all 18662
imp 18663 89
imp 18664 89
all 18665
imp 18666 89
* 1 392
= 5 18668
imp 18669 89
imp 18667 18670
imp 18671 89
imp 18672 89
all 18673
imp 18674 89
imp 18653 18675
imp 549 12757
all 18677
all 18678
imp 18679 586
imp 18680 89
imp 18681 89
imp 387 18682
imp 18683 89
imp 18684 89
all 18685
imp 18686 89
imp 18687 89
all 18688
imp 18689 89
* 1 550
= 5 18691
imp 18692 89
imp 14344 18693
imp 18694 89
imp 18695 89
all 18696
imp 18697 89
imp 18690 18698
all 18699
spec 659 142 2416
spec 18700 5 18701
spec 18676 1 18702
mp 14716 18703 2416
+ 1785 2229
= 184 18705
imp 18706 89
all 18707
imp 18708 89
imp 18709 12684
all 18710
all 18711
* 392 142
s 18713
+ 18714 1
+ 550 256
s 18716
* 18717 5
s 18718
= 18715 18719
imp 18720 89
all 18721
imp 18722 89
* 1 18719
+ 18724 18713
= 17 18725
imp 18726 89
all 18727
imp 18728 89
imp 18729 89
imp 18723 18730
imp 18731 89
imp 18732 89
imp 18712 18733
imp 18734 89
imp 18735 89
imp 387 18736
imp 18737 89
imp 18738 89
all 18739
imp 18740 89
imp 18741 89
all 18742
imp 18743 89
+ 9756 2345
= 184 18745
imp 18746 89
all 18747
imp 18748 89
imp 18749 12757
all 18750
all 18751
s 18447
* 18753 5
s 18754
= 416 18755
imp 18756 89
all 18757
imp 18758 89
* 1 18755
+ 18760 127
= 17 18761
imp 18762 89
all 18763
imp 18764 89
imp 18765 89
imp 18759 18766
imp 18767 89
imp 18768 89
imp 18752 18769
imp 18770 89
imp 18771 89
imp 387 18772
imp 18773 89
imp 18774 89
all 18775
imp 18776 89
imp 18777 89
all 18778
imp 18779 89
* 703 255
* 845 392
= 18782 1
* 127 14731
* 142 393
= 18785 847
subst 722 5 14731 2416 2547
refl 18784
law 18788
subst 18786 14731 5 18787 18789
* 1 1831
= 1 18785
= 18785 1
* 649 255
* 5 142
* 18795 1
* 5 847
= 18796 18797
spec 85 127 11091
spec 18798 255 18799
= 18782 18668
= 847 13754
spec 66 127 2416
spec 18802 1 18803
refl 18781
law 18805
subst 18801 703 649 18804 18806
= 1 18782
* 812 1
* 255 59
= 18809 18810
all 18811
spec 86 127 2416
spec 18812 1 18813
spec 11109 255 18814
subst 18808 18781 18784 18815 18806
subst 18793 18781 18794 18807 18816
subst 18793 18794 18791 18800 18817
subst 18792 18784 18791 18818 18789
subst 18783 18794 18791 18800 18807
subst 18783 18791 18784 18819 18820
subst 18783 18784 163 18790 18821
imp 1307 12757
all 18823
all 18824
* 14169 1785
s 18826
+ 18827 1
= 18828 1909
imp 18829 89
all 18830
imp 18831 89
+ 1914 18826
= 17 18833
imp 18834 89
all 18835
imp 18836 89
imp 18837 89
imp 18832 18838
imp 18839 89
imp 18840 89
imp 18825 18841
imp 18842 89
imp 18843 89
imp 387 18844
imp 18845 89
imp 18846 89
all 18847
imp 18848 89
imp 18849 89
all 18850
imp 18851 89
s 148
+ 142 183
+ 255 127
s 18855
= 18856 1
+ 51 1202
+ 255 276
= 1 18859
= 18859 1
+ 51 17
+ 142 18862
+ 51 127
+ 255 18864
= 18865 1
+ 51 148
+ 51 18855
= 18868 445
+ 255 1
+ 1 255
= 18870 18871
spec 15 142 2416
spec 18872 17 18873
refl 18867
law 18875
subst 18869 148 1202 18874 18876
+ 255 445
+ 51 18870
= 18878 18879
+ 392 8
+ 392 1
+ 5 18882
= 18881 18883
all 18884
spec 34 142 2416
spec 18885 51 18886
spec 18880 17 18887
subst 18866 18867 18858 18877 18888
= 18859 18870
= 276 1
+ 1 127
= 128 18892
spec 15 17 2416
spec 18893 51 18894
+ 127 51
= 1 18896
= 18896 1
s 13379
s 18628
= 18900 208
refl 18899
law 18902
subst 18901 13379 17 18631 18903
addS 17 0
law 18905
subst 18898 18899 183 18904 18906
refl 15840
law 18908
subst 18897 15840 183 18907 18909
subst 18891 15840 18862 18895 18910
refl 18854
law 18912
subst 18890 183 18862 18911 18913
subst 18861 18863 18858 18889 18914
subst 18860 18854 18858 18915 18913
+ 1202 51
+ 127 255
+ 18918 51
= 18919 1
+ 51 142
+ 17 18921
+ 127 445
+ 51 128
= 18923 18924
+ 5 143
= 11389 18926
all 18927
spec 34 17 2416
spec 18928 51 18929
spec 18925 142 18930
+ 142 51
+ 17 18932
+ 255 51
+ 127 18934
= 18935 128
spec 18872 51 18873
refl 18933
law 18938
subst 18936 18932 18921 18937 18939
+ 18918 1
+ 127 18870
= 18941 18942
spec 11391 142 11392
spec 18943 51 18944
subst 18920 18933 18922 18940 18945
subst 18920 18922 18858 18931 18946
s 1202
= 1 18919
+ 1202 0
s 18950
+ 18918 0
s 18952
= 18953 208
add0 1202
law 18955
refl 18951
law 18957
subst 18954 18950 1202 18956 18958
addS 1202 0
law 18960
subst 18920 18951 18948 18959 18961
refl 18917
law 18963
subst 18949 18917 18948 18962 18964
= 18856 208
refl 18853
law 18967
subst 18966 148 1202 18874 18968
subst 18857 18948 18917 18965 18969
subst 18857 18917 18858 18947 18970
subst 18857 18858 18854 18916 18971
+ 1785 550
= 184 18973
imp 18974 89
all 18975
imp 18976 89
imp 18977 12684
all 18978
all 18979
+ 550 255
s 18981
* 18982 5
s 18983
= 14141 18984
imp 18985 89
all 18986
imp 18987 89
* 1 18984
+ 18989 14139
= 17 18990
imp 18991 89
all 18992
imp 18993 89
imp 18994 89
imp 18988 18995
imp 18996 89
imp 18997 89
imp 18980 18998
imp 18999 89
imp 19000 89
imp 387 19001
imp 19002 89
imp 19003 89
all 19004
imp 19005 89
imp 19006 89
all 19007
imp 19008 89
+ 9756 602
= 184 19010
imp 19011 89
all 19012
imp 19013 89
imp 19014 12757
all 19015
all 19016
s 2032
* 19018 5
s 19019
= 416 19020
imp 19021 89
all 19022
imp 19023 89
* 1 19020
+ 19025 127
= 17 19026
imp 19027 89
all 19028
imp 19029 89
imp 19030 89
imp 19024 19031
imp 19032 89
imp 19033 89
imp 19017 19034
imp 19035 89
imp 19036 89
imp 387 19037
imp 19038 89
imp 19039 89
all 19040
imp 19041 89
imp 19042 89
all 19043
imp 19044 89
s 19010
= 184 19046
imp 19047 89
all 19048
imp 19049 89
imp 19050 12757
all 19051
all 19052
* 127 1785
s 19054
+ 19055 1
s 19018
* 19057 5
s 19058
= 19056 19059
imp 19060 89
all 19061
imp 19062 89
* 1 19059
+ 19064 19054
= 17 19065
imp 19066 89
all 19067
imp 19068 89
imp 19069 89
imp 19063 19070
imp 19071 89
imp 19072 89
imp 19053 19073
imp 19074 89
imp 19075 89
imp 387 19076
imp 19077 89
imp 19078 89
all 19079
imp 19080 89
imp 19081 89
all 19082
imp 19083 89
imp 19045 19084
imp 549 12994
all 19086
all 19087
* 127 9756
s 19089
+ 19090 1
= 19091 572
imp 19092 89
all 19093
imp 19094 89
+ 577 19089
= 17 19096
imp 19097 89
all 19098
imp 19099 89
imp 19100 89
imp 19095 19101
imp 19102 89
imp 19103 89
imp 19088 19104
imp 19105 89
imp 19106 89
imp 387 19107
imp 19108 89
imp 19109 89
all 19110
imp 19111 89
imp 19112 89
all 19113
imp 19114 89
imp 13008 19115
all 19116
spec 1860 255 2416
spec 19117 148 19118
spec 19085 703 19119
= 14355 19020
imp 19121 89
all 19122
imp 19123 89
+ 19025 14353
= 17 19125
imp 19126 89
all 19127
imp 19128 89
imp 19129 89
imp 19124 19130
imp 19131 89
imp 19132 89
imp 19017 19133
imp 19134 89
imp 19135 89
imp 387 19136
imp 19137 89
imp 19138 89
all 19139
imp 19140 89
imp 19141 89
all 19142
imp 19143 89
imp 18667 19144
spec 19145 1 2416
mp 14730 19146 2416
mp 19009 19120 19147
subst 18852 18853 18854 18972 19148
subst 18780 18781 163 18822 19149
intro 19150
mp 14732 2416 2416
intro 19152
intro 19153
mp 14734 2416 19154
intro 19155
dne 19156
mp 14732 19151 19157
intro 19158
mp 14730 2416 2416
intro 19160
intro 19161
mp 14734 2416 19162
intro 19163
dne 19164
mp 14730 19159 19165
intro 19166
mp 14735 19167 2416
mp 18744 2416 19168
intro 19169
gen 19170
mp 14737 18704 19171
intro 19172
dne 19173
intro 19174
gen 19175
intro 19176
gen 19177
mp 18487 18639 19178
intro 19179
gen 19180
gen 19181
gen 19182
mp 2078 18446 19183
intro 19184
imp 597 89
all 19186
imp 19187 89
imp 1999 19188
all 19189
imp 440 89
all 19191
imp 19192 89
ind 1999
spec 19191 51 2416
spec 515 1 2416
mp 515 19195 19196
intro 19197
mp 19193 19194 19198
imp 14683 89
all 19200
imp 19201 89
spec 19200 10061 2416
* 127 392
s 19204
+ 19205 1
= 19206 14658
imp 19207 89
all 19208
imp 19209 89
+ 14663 19204
= 17 19211
imp 19212 89
all 19213
imp 19214 89
imp 19215 89
imp 19210 19216
imp 19217 89
imp 19218 89
imp 14655 19219
imp 19220 89
imp 19221 89
imp 387 19222
imp 19223 89
imp 19224 89
all 19225
imp 19226 89
imp 19227 89
all 19228
imp 19229 89
imp 648 19230
* 127 550
s 19232
+ 19233 1
= 19234 572
imp 19235 89
all 19236
imp 19237 89
+ 577 19232
= 17 19239
imp 19240 89
all 19241
imp 19242 89
imp 19243 89
imp 19238 19244
imp 19245 89
imp 19246 89
imp 14705 19247
imp 19248 89
imp 19249 89
imp 387 19250
imp 19251 89
imp 19252 89
all 19253
imp 19254 89
imp 19255 89
all 19256
imp 19257 89
imp 2031 19258
all 19259
spec 1860 17 2416
spec 19260 5 19261
spec 19231 1 19262
mp 1830 19263 2416
mp 1857 19203 19264
intro 19265
mp 19202 2416 19266
intro 19267
gen 19268
mp 1998 2416 19269
intro 19270
dne 19271
intro 19272
gen 19273
mp 19190 19199 19274
gen 19275
mp 2001 19185 19276
intro 19277
= 13098 1970
imp 19279 89
all 19280
imp 19281 89
+ 1975 13096
= 17 19283
imp 19284 89
all 19285
imp 19286 89
imp 19287 89
imp 19282 19288
imp 19289 89
imp 19290 89
imp 13081 19291
imp 19292 89
imp 19293 89
imp 387 19294
imp 19295 89
imp 19296 89
all 19297
imp 19298 89
imp 19299 89
all 19300
imp 19301 89
imp 440 19302
spec 1859 0 13124
spec 19303 51 19304
mp 515 19305 19196
subst 13092 55 1 6982 19306
gen 19307
mp 1996 19278 19308
intro 19309
imp 14655 14817
imp 19311 89
imp 19312 89
imp 387 19313
imp 19314 89
imp 19315 89
all 19316
imp 19317 89
imp 19318 89
all 19319
imp 19320 89
imp 14683 119
imp 19321 19322
all 19323
all 19324
imp 1960 19325
all 19326
imp 14625 14849
imp 19328 89
imp 19329 89
imp 387 19330
imp 19331 89
imp 19332 89
all 19333
imp 19334 89
imp 19335 89
all 19336
imp 19337 89
imp 14636 119
imp 19338 19339
all 19340
all 19341
ind 1960
imp 18501 441
spec 443 17 2416
spec 19344 1 19345
mp 14636 19346 2416
subst 1160 1 51 19347 14642
spec 19344 5 19345
mp 19338 19349 2416
subst 962 51 1 19348 19350
intro 19351
intro 19352
gen 19353
gen 19354
mp 19342 19343 19355
= 17 13754
imp 19357 89
imp 14694 19358
imp 19359 89
imp 19360 89
all 19361
imp 2349 2017
all 19363
all 19364
imp 19365 15148
imp 19366 89
imp 19367 89
imp 387 19368
imp 19369 89
imp 19370 89
all 19371
imp 19372 89
imp 19373 89
all 19374
imp 19375 89
imp 2225 12684
all 19377
all 19378
imp 19379 9486
imp 19380 89
imp 19381 89
imp 387 19382
imp 19383 89
imp 19384 89
all 19385
imp 19386 89
imp 19387 89
all 19388
imp 19389 89
imp 19390 14733
imp 19391 89
imp 19392 89
all 19393
imp 19394 89
imp 19376 19395
imp 549 12684
all 19397
all 19398
imp 19399 586
imp 19400 89
imp 19401 89
imp 387 19402
imp 19403 89
imp 19404 89
all 19405
imp 19406 89
imp 19407 89
all 19408
imp 19409 89
imp 12782 18670
imp 19411 89
imp 19412 89
all 19413
imp 19414 89
imp 19410 19415
all 19416
spec 659 127 2416
spec 19417 17 19418
spec 19396 5 19419
mp 19321 19420 2416
= 17 14731
imp 19422 89
imp 19390 19423
imp 19424 89
imp 19425 89
all 19426
= 254 2355
imp 19428 89
all 19429
imp 19430 89
+ 2360 142
= 17 19432
imp 19433 89
all 19434
imp 19435 89
imp 19436 89
imp 19431 19437
imp 19438 89
imp 19439 89
imp 19365 19440
imp 19441 89
imp 19442 89
imp 387 19443
imp 19444 89
imp 19445 89
all 19446
imp 19447 89
imp 19448 89
all 19449
imp 19450 89
imp 9682 12684
all 19452
all 19453
imp 19454 9702
imp 19455 89
imp 19456 89
imp 387 19457
imp 19458 89
imp 19459 89
all 19460
imp 19461 89
imp 19462 89
all 19463
imp 19464 89
imp 14444 12651
imp 19466 89
imp 19467 89
imp 387 19468
imp 19469 89
imp 19470 89
all 19471
imp 19472 89
imp 19473 89
all 19474
imp 19475 89
imp 19476 18670
imp 19477 89
imp 19478 89
all 19479
imp 19480 89
imp 19465 19481
spec 18700 127 18701
spec 19482 5 19483
mp 19451 19484 2416
= 127 17
= 142 1
* 17 392
= 19488 1
mp 19422 2416 2416
intro 19490
intro 19491
mp 19424 2416 19492
intro 19493
dne 19494
subst 697 17 14731 19495 2537
= 19488 18668
imp 19379 9462
imp 19498 89
imp 19499 89
imp 387 19500
imp 19501 89
imp 19502 89
all 19503
imp 19504 89
imp 19505 89
all 19506
imp 19507 89
imp 14444 15216
imp 19509 89
imp 19510 89
imp 387 19511
imp 19512 89
imp 19513 89
all 19514
imp 19515 89
imp 19516 89
all 19517
imp 19518 89
imp 19476 962
imp 19519 19520
imp 14458 12703
imp 19522 89
imp 19523 89
imp 387 19524
imp 19525 89
imp 19526 89
all 19527
imp 19528 89
imp 19529 89
all 19530
imp 19531 89
imp 14469 119
imp 19532 19533
all 19534
spec 19535 5 2416
spec 19521 1 19536
= 127 485
imp 19538 89
imp 19508 19539
mp 19508 2416 2416
intro 19541
intro 19542
mp 19540 2416 19543
intro 19544
dne 19545
mp 19508 19537 19546
mp 19390 2416 2416
intro 19548
intro 19549
mp 19424 2416 19550
intro 19551
dne 19552
mp 19390 19547 19553
refl 485
law 19555
subst 19497 5 1 19554 19556
subst 19489 14731 17 19496 19557
mp 19538 2416 2416
intro 19559
intro 19560
mp 19540 2416 19561
intro 19562
dne 19563
subst 19487 485 17 19558 19564
mp 19486 2416 19565
intro 19566
gen 19567
mp 19427 19485 19568
intro 19569
dne 19570
mp 37 2416 19571
intro 19572
gen 19573
mp 19362 19421 19574
intro 19575
dne 19576
intro 19577
intro 19578
gen 19579
gen 19580
intro 19581
gen 19582
mp 19327 19356 19583
gen 19584
mp 1962 19310 19585
intro 19586
= 8 253
imp 19588 89
all 19589
imp 19590 89
imp 19591 1935
imp 19592 89
imp 19593 89
all 19594
imp 19595 89
imp 474 19596
imp 14828 19597
all 19598
all 19599
imp 1944 19600
all 19601
imp 663 1935
imp 19603 89
imp 19604 89
all 19605
imp 19606 89
imp 474 19607
imp 14860 19608
all 19609
all 19610
ind 1944
= 2 0
imp 19613 89
all 19614
imp 19615 89
imp 15108 89
imp 19616 19617
imp 19618 89
spec 19605 0 2416
spec 107 0 2416
mp 19616 2416 19621
subst 1160 1 51 2416 14642
spec 515 371 2416
subst 15108 51 1 19623 19624
mp 15108 19622 19625
intro 19626
mp 19619 19620 19627
intro 19628
intro 19629
spec 483 1 2416
subst 460 5 51 2416 2416
mp 482 19631 19632
mp 441 19630 19633
intro 19634
mp 14865 19635 15112
intro 19636
intro 19637
gen 19638
gen 19639
mp 19611 19612 19640
= 8 256
imp 19642 89
all 19643
imp 19644 89
imp 1907 18616
imp 19646 89
imp 19647 89
imp 387 19648
imp 19649 89
imp 19650 89
all 19651
imp 19652 89
imp 19653 89
all 19654
imp 19655 89
imp 19656 89
imp 19645 19657
imp 19658 89
imp 19659 89
all 19660
imp 19661 89
= 17 1187
imp 19663 89
all 19664
imp 19665 89
imp 19666 89
= 8 255
imp 19668 89
all 19669
imp 19670 89
imp 19671 19657
imp 19672 89
imp 19673 89
all 19674
= 8 392
imp 19676 89
all 19677
imp 19678 89
imp 19679 1935
imp 19680 89
imp 19681 89
all 19682
imp 19683 89
imp 474 19684
imp 15203 19685
imp 13139 15641
imp 19687 89
imp 19688 89
imp 387 19689
imp 19690 89
imp 19691 89
all 19692
imp 19693 89
imp 19694 89
all 19695
imp 19696 89
= 8 550
imp 19698 89
all 19699
imp 19700 89
imp 19701 1935
imp 19702 89
imp 19703 89
all 19704
imp 19705 89
imp 474 19706
imp 19697 19707
all 19708
spec 19709 1 2416
spec 19686 5 19710
mp 15129 19711 2416
= 70 1862
imp 19713 89
all 19714
imp 19715 89
imp 19716 460
imp 460 19716
imp 19718 89
imp 19717 19719
imp 751 1497
all 19721
= 59 10053
imp 19723 89
all 19724
imp 19725 89
imp 19726 474
imp 474 19726
imp 19728 89
imp 19727 19729
imp 19730 89
imp 1499 19731
spec 1157 1 2416
spec 1156 371 19733
spec 19732 5 19734
imp 19722 2384
imp 2384 19722
imp 19737 89
imp 19736 19738
spec 1504 5 2416
mp 19737 2416 2416
intro 19741
intro 19742
mp 19739 19740 19743
intro 19744
dne 19745
imp 19667 2384
imp 2384 19667
imp 19748 89
imp 19747 19749
spec 1471 5 2416
mp 19747 2416 2416
intro 19752
intro 19753
mp 19750 19751 19754
intro 19755
dne 19756
mp 19667 19757 2416
mp 2384 19746 19758
mp 19722 19735 19759
mp 19717 2416 2416
intro 19761
intro 19762
mp 19720 19760 19763
intro 19764
dne 19765
subst 789 17 7432 2416 2416
mp 19716 19766 19767
mp 460 19712 19768
= 8 545
imp 19770 89
all 19771
imp 19772 89
= 9582 1909
imp 19774 89
all 19775
imp 19776 89
+ 1914 392
= 17 19778
imp 19779 89
all 19780
imp 19781 89
imp 19782 89
imp 19777 19783
imp 19784 89
imp 19785 89
imp 1907 19786
imp 19787 89
imp 19788 89
imp 387 19789
imp 19790 89
imp 19791 89
all 19792
imp 19793 89
imp 19794 89
all 19795
imp 19796 89
imp 19797 89
imp 19773 19798
imp 19799 89
imp 19800 89
all 19801
imp 19802 89
spec 19801 1 2416
= 18870 256
imp 19805 89
all 19806
imp 19807 89
= 25 392
imp 19809 89
all 19810
imp 19811 89
= 18882 5
imp 19813 89
all 19814
imp 19815 89
imp 19816 123
imp 19812 19817
spec 140 1 2416
spec 139 142 19819
spec 19818 253 19820
mp 19671 19821 2416
spec 117 142 2416
mp 19808 19822 19823
mp 19645 2416 19824
mp 19656 19825 2416
intro 19826
mp 19659 19804 19827
intro 19828
intro 19829
mp 19656 2416 2416
intro 19831
intro 19832
mp 19672 2416 19833
intro 19834
dne 19835
mp 19656 19830 19836
intro 19837
mp 19671 2416 2416
intro 19839
intro 19840
mp 19672 2416 19841
intro 19842
dne 19843
mp 19671 19838 19844
intro 19845
mp 19673 19846 2416
mp 19803 2416 19847
intro 19848
gen 19849
mp 19675 19769 19850
intro 19851
dne 19852
mp 19662 2416 19853
intro 19854
imp 751 19706
imp 15227 19856
= 8 602
imp 19858 89
all 19859
imp 19860 89
imp 19861 1935
imp 19862 89
imp 19863 89
all 19864
imp 19865 89
imp 474 19866
imp 13186 19867
all 19868
spec 19869 5 2416
spec 19857 1 19870
mp 15203 19871 2416
* 1447 1
= 19873 2099
imp 19874 89
all 19875
imp 19876 89
imp 1159 89
* 2099 1
= 19879 1447
imp 19880 89
all 19881
imp 19882 89
imp 19883 460
imp 19878 19884
all 19885
spec 1067 371 2416
spec 19886 1 19887
spec 19885 5 19888
= 0 371
spec 13246 371 13247
mp 1165 19891 13319
= 1 371
refl 371
law 19894
subst 19893 371 0 2416 19895
mp 19890 19892 19896
intro 19897
mp 19878 19889 19898
= 19879 5
imp 19900 89
all 19901
imp 19902 89
= 1 2099
subst 19904 1447 7151 16059 16057
subst 12822 7151 1447 19905 12851
subst 19487 1862 1447 19906 2416
= 1 1447
subst 19908 1170 1187 7330 7328
subst 9618 1187 1170 19909 2416
subst 885 17 1170 19910 2416
subst 19903 127 1447 19907 19911
mp 19877 19899 19912
mp 474 19872 19913
= 8 2229
imp 19915 89
all 19916
imp 19917 89
= 13903 1909
imp 19919 89
all 19920
imp 19921 89
+ 1914 550
= 17 19923
imp 19924 89
all 19925
imp 19926 89
imp 19927 89
imp 19922 19928
imp 19929 89
imp 19930 89
imp 1907 19931
imp 19932 89
imp 19933 89
imp 387 19934
imp 19935 89
imp 19936 89
all 19937
imp 19938 89
imp 19939 89
all 19940
imp 19941 89
imp 19942 89
imp 19918 19943
imp 19944 89
imp 19945 89
all 19946
imp 19947 89
= 7 545
imp 19949 89
all 19950
imp 19951 89
= 184 256
imp 19953 89
all 19954
imp 19955 89
imp 19956 1877
all 19957
all 19958
s 276
* 19960 5
s 19961
= 9582 19962
imp 19963 89
all 19964
imp 19965 89
* 1 19962
+ 19967 392
= 17 19968
imp 19969 89
all 19970
imp 19971 89
imp 19972 89
imp 19966 19973
imp 19974 89
imp 19975 89
imp 19959 19976
imp 19977 89
imp 19978 89
imp 387 19979
imp 19980 89
imp 19981 89
all 19982
imp 19983 89
imp 19984 89
all 19985
imp 19986 89
imp 19987 89
imp 19952 19988
imp 19989 89
spec 19946 208 2416
spec 190 1 2416
spec 189 255 19992
mp 19679 19993 2416
mp 19952 2416 19994
subst 2540 127 7151 2416 2542
subst 12822 7151 127 19996 12851
spec 14079 1 14080
spec 14078 5 19998
mp 1934 19999 2416
subst 9813 1862 127 19997 20000
mp 19987 19995 20001
intro 20002
mp 19990 19991 20003
intro 20004
intro 20005
mp 1934 2416 2416
intro 20007
intro 20008
mp 19680 2416 20009
intro 20010
dne 20011
mp 1934 20006 20012
intro 20013
mp 19679 2416 2416
intro 20015
intro 20016
mp 19680 2416 20017
intro 20018
dne 20019
mp 19679 20014 20020
intro 20021
mp 19681 20022 2416
mp 19948 2416 20023
intro 20024
gen 20025
mp 19683 19914 20026
intro 20027
dne 20028
mp 19803 2416 20029
intro 20030
gen 20031
mp 19665 2416 20032
intro 20033
dne 20034
mp 19662 2416 20035
intro 20036
mp 19667 19855 20037
intro 20038
dne 20039
intro 20040
mp 15130 20041 15758
intro 20042
mp 15129 20043 15766
intro 20044
mp 15133 20045 2416
mp 19662 2416 20046
intro 20047
gen 20048
mp 15135 15179 20049
intro 20050
dne 20051
intro 20052
intro 20053
gen 20054
gen 20055
intro 20056
gen 20057
mp 19602 19641 20058
mp 1945 19587 20059
intro 20060
* 142 392
s 20062
+ 20063 1
= 20064 14658
imp 20065 89
all 20066
imp 20067 89
+ 14663 20062
= 17 20069
imp 20070 89
all 20071
imp 20072 89
imp 20073 89
imp 20068 20074
imp 20075 89
imp 20076 89
imp 14655 20077
imp 20078 89
imp 20079 89
imp 387 20080
imp 20081 89
imp 20082 89
all 20083
imp 20084 89
imp 20085 89
all 20086
imp 20087 89
* 255 550
s 20089
+ 20090 1
= 20091 2355
imp 20092 89
all 20093
imp 20094 89
+ 2360 20089
= 17 20096
imp 20097 89
all 20098
imp 20099 89
imp 20100 89
imp 20095 20101
imp 20102 89
imp 20103 89
imp 19365 20104
imp 20105 89
imp 20106 89
imp 387 20107
imp 20108 89
imp 20109 89
all 20110
imp 20111 89
imp 20112 89
all 20113
imp 20114 89
= 7 1556
imp 20116 89
all 20117
imp 20118 89
* 1 1556
+ 20120 5
= 392 20121
imp 20122 89
all 20123
imp 20124 89
imp 20125 89
imp 20119 20126
imp 20127 89
imp 20128 322
imp 2349 20129
all 20130
all 20131
imp 20132 89
imp 20103 20133
imp 20134 89
imp 20135 89
all 20136
imp 20137 89
imp 20138 89
all 20139
imp 1666 322
imp 9682 20141
all 20142
all 20143
imp 20144 89
imp 9701 20145
imp 20146 89
imp 20147 89
all 20148
imp 20149 89
imp 20150 89
all 20151
imp 20152 89
= 1785 1754
imp 20154 89
all 20155
imp 20156 89
imp 20157 89
imp 1752 20158
imp 20159 89
imp 20160 322
imp 1746 20161
all 20162
all 20163
imp 20164 89
imp 1742 20165
imp 20166 89
imp 20167 89
all 20168
imp 20169 89
imp 20170 89
all 20171
imp 20172 89
all 20173
all 20174
spec 1777 5 2416
spec 20175 1 20176
spec 1775 276 20177
spec 20153 1095 20178
* 392 602
s 20180
+ 20181 1
= 20182 9688
imp 20183 89
all 20184
imp 20185 89
+ 9693 20180
= 17 20187
imp 20188 89
all 20189
imp 20190 89
imp 20191 89
imp 20186 20192
imp 20193 89
imp 20194 89
imp 19454 20195
imp 20196 89
imp 20197 89
imp 387 20198
imp 20199 89
imp 20200 89
all 20201
imp 20202 89
imp 20203 89
all 20204
imp 20205 89
imp 9761 12757
all 20207
all 20208
* 550 1785
s 20210
+ 20211 1
= 20212 9766
imp 20213 89
all 20214
imp 20215 89
+ 9771 20210
= 17 20217
imp 20218 89
all 20219
imp 20220 89
imp 20221 89
imp 20216 20222
imp 20223 89
imp 20224 89
imp 20209 20225
imp 20226 89
imp 20227 89
imp 387 20228
imp 20229 89
imp 20230 89
all 20231
imp 20232 89
imp 20233 89
all 20234
imp 20235 89
= 127 380
imp 20237 89
all 20238
imp 20239 89
imp 20240 89
imp 378 20241
imp 20242 89
= 255 315
imp 20244 89
all 20245
imp 20246 89
imp 20247 89
imp 313 20248
imp 20249 89
= 255 12676
imp 20251 89
all 20252
imp 20253 89
imp 20254 89
imp 12675 20255
imp 20256 89
imp 20250 20257
imp 9682 20258
all 20259
all 20260
= 127 20187
imp 20262 89
all 20263
imp 20264 89
imp 20265 89
imp 20186 20266
imp 20267 89
imp 20268 89
imp 20261 20269
imp 20270 89
imp 20271 89
imp 20243 20272
imp 20273 89
imp 20274 89
all 20275
imp 20276 89
spec 20234 5 2416
spec 20275 1 2416
s 11345
= 372 20280
imp 20281 89
all 20282
imp 20283 89
* 1 20280
+ 20285 51
= 142 20286
imp 20287 89
all 20288
imp 20289 89
imp 20290 89
imp 20284 20291
imp 20292 89
= 445 545
imp 20294 89
all 20295
imp 20296 89
= 445 2229
imp 20298 89
all 20299
imp 20300 89
s 13703
= 7 20302
imp 20303 89
all 20304
imp 20305 89
* 1 20302
+ 20307 5
= 255 20308
imp 20309 89
all 20310
imp 20311 89
imp 20312 89
imp 20306 20313
imp 20314 89
s 11343
= 7 20316
imp 20317 89
all 20318
imp 20319 89
* 1 20316
+ 20321 5
= 127 20322
imp 20323 89
all 20324
imp 20325 89
imp 20326 89
imp 20320 20327
imp 20328 89
imp 20315 20329
imp 20301 20330
spec 20131 0 2416
spec 20331 51 20332
spec 520 255 2416
mp 20297 20333 20334
mp 20293 20335 2416
mp 387 2416 20336
= 5 550
imp 20338 89
* 396 255
s 20340
= 2004 20341
imp 20342 89
all 20343
imp 20344 89
* 1 20341
+ 20346 2002
= 392 20347
imp 20348 89
all 20349
imp 20350 89
imp 20351 89
imp 20345 20352
imp 20353 89
+ 396 1
= 20355 2345
imp 20356 89
all 20357
imp 20358 89
+ 19960 1
= 20360 9678
imp 20361 89
all 20362
imp 20363 89
* 19960 392
s 20365
= 7 20366
imp 20367 89
all 20368
imp 20369 89
* 1 20366
+ 20371 5
= 550 20372
imp 20373 89
all 20374
imp 20375 89
imp 20376 89
imp 20370 20377
imp 20378 89
* 19960 142
s 20380
= 7 20381
imp 20382 89
all 20383
imp 20384 89
* 1 20381
+ 20386 5
= 255 20387
imp 20388 89
all 20389
imp 20390 89
imp 20391 89
imp 20385 20392
imp 20393 89
imp 20379 20394
imp 20364 20395
* 1 602
imp 1761 20128
imp 9761 20398
all 20399
spec 20400 6 2416
spec 20396 20397 20401
= 416 5
imp 20403 89
all 20404
imp 20405 89
= 20360 6
imp 20407 89
all 20408
imp 20409 89
imp 20406 20410
spec 190 6 2416
spec 20411 550 20412
mp 2164 20413 2416
mp 20359 20402 20414
= 416 1785
imp 20416 89
all 20417
imp 20418 89
* 276 392
s 20420
= 7 20421
imp 20422 89
all 20423
imp 20424 89
* 1 20421
+ 20426 5
= 550 20427
imp 20428 89
all 20429
imp 20430 89
imp 20431 89
imp 20425 20432
imp 20433 89
= 12671 20366
imp 20435 89
all 20436
imp 20437 89
+ 20371 12669
= 550 20439
imp 20440 89
all 20441
imp 20442 89
imp 20443 89
imp 20438 20444
imp 20445 89
imp 20434 20446
imp 20419 20447
* 396 550
s 20449
= 12744 20450
imp 20451 89
all 20452
imp 20453 89
* 1 20450
+ 20455 12742
= 602 20456
imp 20457 89
all 20458
imp 20459 89
imp 20460 89
imp 20454 20461
imp 20462 89
imp 1761 20463
imp 12608 20464
all 20465
spec 20466 5 2416
spec 20448 1 20467
mp 2164 20468 2416
all 20400
imp 9885 1795
all 20471
all 20472
= 416 9678
imp 20474 89
all 20475
imp 20476 89
imp 363 20434
imp 20477 20478
imp 20473 20479
* 183 1785
s 20481
= 7 20482
imp 20483 89
all 20484
imp 20485 89
* 1 20482
+ 20487 5
= 9756 20488
imp 20489 89
all 20490
imp 20491 89
imp 20492 89
imp 20486 20493
imp 20494 89
imp 20495 1761
imp 9928 20496
all 20497
all 20498
imp 20128 1761
imp 9761 20500
imp 20499 20501
all 20502
* 183 9756
s 20504
= 7 20505
imp 20506 89
all 20507
imp 20508 89
* 1 20505
+ 20510 5
= 9880 20511
imp 20512 89
all 20513
imp 20514 89
imp 20515 89
imp 20509 20516
imp 20517 89
imp 20518 1794
imp 1307 20519
all 20520
all 20521
imp 1666 1794
imp 1263 20523
imp 20522 20524
all 20525
all 20526
* 183 9880
s 20528
= 7 20529
imp 20530 89
all 20531
imp 20532 89
* 1 20529
+ 20534 5
= 9923 20535
imp 20536 89
all 20537
imp 20538 89
imp 20539 89
imp 20533 20540
imp 20541 89
= 9756 1659
imp 20543 89
all 20544
imp 20545 89
imp 20546 89
imp 1657 20547
imp 20548 89
imp 20542 20549
imp 1307 20550
all 20551
all 20552
= 602 1707
imp 20554 89
all 20555
imp 20556 89
imp 20557 89
imp 1705 20558
imp 20559 89
imp 20560 20495
imp 1263 20561
imp 20553 20562
all 20563
all 20564
all 20565
* 183 9923
s 20567
= 7 20568
imp 20569 89
all 20570
imp 20571 89
* 1 20568
+ 20573 5
= 9982 20574
imp 20575 89
all 20576
imp 20577 89
imp 20578 89
imp 20572 20579
imp 20580 89
imp 20581 1666
imp 1307 20582
all 20583
all 20584
imp 1805 20518
imp 1263 20586
imp 20585 20587
all 20588
all 20589
all 20590
all 20591
= 14254 1787
imp 20593 89
all 20594
imp 20595 89
imp 20596 89
imp 1784 20597
imp 20598 89
imp 20599 1666
imp 1307 20600
all 20601
all 20602
= 9923 1659
imp 20604 89
all 20605
imp 20606 89
imp 20607 89
imp 1657 20608
imp 20609 89
imp 1805 20610
imp 1263 20611
imp 20603 20612
all 20613
all 20614
all 20615
all 20616
all 20617
spec 1814 255 2416
spec 20618 142 20619
spec 20592 127 20620
spec 20566 17 20621
spec 20527 2229 20622
spec 20503 5 20623
spec 20480 1 20624
mp 20470 20625 2416
mp 2349 20626 2416
mp 322 20627 2416
mp 20128 20469 20628
mp 20354 20415 20629
intro 20630
= 25 602
imp 20632 89
all 20633
imp 20634 89
imp 963 20406
imp 136 20636
spec 225 5 2416
spec 20637 550 20638
= 416 6
imp 20640 89
all 20641
imp 20642 89
imp 20643 136
spec 746 5 2416
spec 20644 550 20645
mp 2349 20646 2416
mp 20635 20639 20647
mp 20339 20648 2416
mp 2164 20631 20649
mp 2016 2416 20650
intro 20651
* 17 9756
s 20653
+ 20654 1
s 6
* 20656 142
s 20657
= 20655 20658
imp 20659 89
all 20660
imp 20661 89
* 1 20658
+ 20663 20653
= 255 20664
imp 20665 89
all 20666
imp 20667 89
imp 20668 89
imp 20662 20669
imp 20670 89
subst 722 5 550 2416 2547
* 9720 142
s 20673
= 12671 20674
imp 20675 89
all 20676
imp 20677 89
* 1 20674
+ 20679 12669
= 255 20680
imp 20681 89
all 20682
imp 20683 89
imp 20684 89
imp 20678 20685
imp 20686 89
* 2345 127
s 20688
= 7 20689
imp 20690 89
all 20691
imp 20692 89
* 1 20689
+ 20694 5
= 142 20695
imp 20696 89
all 20697
imp 20698 89
imp 20699 89
imp 20693 20700
imp 20701 89
= 13903 20689
imp 20703 89
all 20704
imp 20705 89
+ 20694 550
= 142 20707
imp 20708 89
all 20709
imp 20710 89
imp 20711 89
imp 20706 20712
imp 20713 89
* 9678 142
s 20715
= 13949 20716
imp 20717 89
all 20718
imp 20719 89
* 1 20716
+ 20721 602
= 255 20722
imp 20723 89
all 20724
imp 20725 89
imp 20726 89
imp 20720 20727
imp 20728 89
= 7 20716
imp 20730 89
all 20731
imp 20732 89
+ 20721 5
= 255 20734
imp 20735 89
all 20736
imp 20737 89
imp 20738 89
imp 20733 20739
imp 20740 89
= 550 1
imp 20741 20742
imp 20729 20743
* 9757 255
s 20745
= 184 20746
imp 20747 89
all 20748
imp 20749 89
* 1 20746
+ 20751 17
= 392 20752
imp 20753 89
all 20754
imp 20755 89
imp 20756 89
imp 20750 20757
imp 20758 89
= 7 20746
imp 20760 89
all 20761
imp 20762 89
+ 20751 5
= 392 20764
imp 20765 89
all 20766
imp 20767 89
imp 20768 89
imp 20763 20769
imp 20770 89
imp 20771 119
imp 20759 20772
all 20773
= 184 20421
imp 20775 89
all 20776
imp 20777 89
+ 20426 17
= 550 20779
imp 20780 89
all 20781
imp 20782 89
imp 20783 89
imp 20778 20784
imp 20785 89
imp 20434 119
imp 20786 20787
all 20788
all 20789
= 602 344
imp 20791 89
all 20792
imp 20793 89
imp 20794 89
imp 342 20795
imp 20796 89
= 602 356
imp 20798 89
all 20799
imp 20800 89
imp 20801 89
imp 355 20802
imp 20803 89
imp 20804 119
imp 20797 20805
all 20806
all 20807
all 20808
spec 369 127 2416
spec 20809 17 20810
spec 20790 550 20811
spec 20774 392 20812
spec 20744 1 20813
* 2345 255
s 20815
= 13903 20816
imp 20817 89
all 20818
imp 20819 89
* 1 20816
+ 20821 550
= 392 20822
imp 20823 89
all 20824
imp 20825 89
imp 20826 89
imp 20820 20827
imp 20828 89
= 13949 2345
imp 20830 89
all 20831
imp 20832 89
= 13982 9678
imp 20834 89
all 20835
imp 20836 89
* 9678 392
s 20838
= 7 20839
imp 20840 89
all 20841
imp 20842 89
* 1 20839
+ 20844 5
= 550 20845
imp 20846 89
all 20847
imp 20848 89
imp 20849 89
imp 20843 20850
imp 20851 89
imp 20852 20741
imp 20837 20853
spec 20400 550 2416
spec 20854 392 20855
spec 107 2229 2416
mp 20833 20856 20857
mp 20829 20858 2416
mp 20714 20814 20859
= 184 1592
imp 20861 89
all 20862
imp 20863 89
* 1 1592
+ 20865 17
= 255 20866
imp 20867 89
all 20868
imp 20869 89
imp 20870 89
imp 20864 20871
imp 20872 89
subst 20873 5 550 2416 2416
mp 20702 20860 20874
subst 20687 392 1 20875 2416
subst 20671 550 5 20672 20876
mp 2016 2416 20877
intro 20878
mp 20339 20652 20879
intro 20880
dne 20881
intro 20882
intro 20883
gen 20884
gen 20885
mp 19365 2416 20886
mp 20103 20887 2416
intro 20888
mp 20106 20337 20889
intro 20890
mp 20109 20279 20891
intro 20892
mp 20277 20278 20893
intro 20894
intro 20895
mp 20132 2416 2416
intro 20897
intro 20898
mp 20134 2416 20899
intro 20900
dne 20901
mp 20132 20896 20902
intro 20903
mp 20103 2416 2416
intro 20905
intro 20906
mp 20134 2416 20907
intro 20908
dne 20909
mp 20103 20904 20910
intro 20911
mp 20135 20912 2416
mp 20236 2416 20913
intro 20914
gen 20915
mp 20137 2416 20916
intro 20917
dne 20918
mp 20206 2416 20919
intro 20920
gen 20921
mp 20140 20179 20922
intro 20923
dne 20924
intro 20925
mp 1742 2416 2416
intro 20927
intro 20928
mp 1820 2416 20929
intro 20930
dne 20931
mp 1742 20926 20932
intro 20933
mp 1818 2416 2416
intro 20935
intro 20936
mp 1820 2416 20937
intro 20938
dne 20939
mp 1818 20934 20940
intro 20941
mp 1821 2416 2416
intro 20943
intro 20944
mp 1823 2416 20945
intro 20946
dne 20947
mp 1821 20942 20948
intro 20949
mp 387 2416 2416
intro 20951
intro 20952
mp 1823 2416 20953
intro 20954
dne 20955
mp 387 20950 20956
intro 20957
mp 1824 20958 2416
mp 20115 2416 20959
intro 20960
gen 20961
mp 1826 2416 20962
intro 20963
dne 20964
mp 20088 2416 20965
intro 20966
gen 20967
mp 1829 2416 20968
intro 20969
dne 20970
intro 20971
gen 20972
gen 20973
gen 20974
mp 1861 20061 20975
intro 20976
* 276 550
s 20978
= 7 20979
imp 20980 89
all 20981
imp 20982 89
* 1 20979
+ 20984 5
= 602 20985
imp 20986 89
all 20987
imp 20988 89
imp 20989 89
imp 20983 20990
imp 20991 89
imp 20992 89
all 20993
imp 1794 89
all 20995
imp 20996 89
= 9756 315
imp 20998 89
all 20999
imp 21000 89
imp 21001 89
imp 313 21002
imp 21003 89
imp 21004 89
all 21005
imp 21006 89
all 21007
spec 543 392 2416
spec 21008 255 21009
spec 20997 5 21010
= 184 20979
imp 21012 89
all 21013
imp 21014 89
+ 20984 17
= 602 21016
imp 21017 89
all 21018
imp 21019 89
imp 21020 89
imp 21015 21021
imp 21022 89
* 253 602
s 21024
= 7 21025
imp 21026 89
all 21027
imp 21028 89
* 1 21025
+ 21030 5
= 1785 21031
imp 21032 89
all 21033
imp 21034 89
imp 21035 89
imp 21029 21036
imp 21037 89
= 184 1559
imp 21039 89
all 21040
imp 21041 89
* 1 1559
+ 21043 17
= 392 21044
imp 21045 89
all 21046
imp 21047 89
imp 21048 89
imp 21042 21049
imp 21050 89
= 7 1559
imp 21052 89
all 21053
imp 21054 89
+ 21043 5
= 392 21056
imp 21057 89
all 21058
imp 21059 89
imp 21060 89
imp 21055 21061
imp 21062 89
* 253 392
s 21064
= 184 21065
imp 21066 89
all 21067
imp 21068 89
* 1 21065
+ 21070 17
= 550 21071
imp 21072 89
all 21073
imp 21074 89
imp 21075 89
imp 21069 21076
imp 21077 89
= 7 21065
imp 21079 89
all 21080
imp 21081 89
+ 21070 5
= 550 21083
imp 21084 89
all 21085
imp 21086 89
imp 21087 89
imp 21082 21088
imp 21089 89
imp 21090 119
imp 21078 21091
* 256 550
s 21093
= 184 21094
imp 21095 89
all 21096
imp 21097 89
* 1 21094
+ 21099 17
= 602 21100
imp 21101 89
all 21102
imp 21103 89
imp 21104 89
imp 21098 21105
imp 21106 89
= 7 21094
imp 21108 89
all 21109
imp 21110 89
+ 21099 5
= 602 21112
imp 21113 89
all 21114
imp 21115 89
imp 21116 89
imp 21111 21117
imp 21118 89
imp 21119 119
imp 21107 21120
all 21121
* 276 602
s 21123
= 184 21124
imp 21125 89
all 21126
imp 21127 89
* 1 21124
+ 21129 17
= 1785 21130
imp 21131 89
all 21132
imp 21133 89
imp 21134 89
imp 21128 21135
imp 21136 89
= 7 21124
imp 21138 89
all 21139
imp 21140 89
+ 21129 5
= 1785 21142
imp 21143 89
all 21144
imp 21145 89
imp 21146 89
imp 21141 21147
imp 21148 89
imp 21149 119
imp 21137 21150
all 21151
all 21152
= 9756 344
imp 21154 89
all 21155
imp 21156 89
imp 21157 89
imp 342 21158
imp 21159 89
= 9756 356
imp 21161 89
all 21162
imp 21163 89
imp 21164 89
imp 355 21165
imp 21166 89
imp 21167 119
imp 21160 21168
all 21169
all 21170
all 21171
spec 369 255 2416
spec 21172 142 21173
spec 21153 17 21174
spec 21122 1 21175
spec 21092 5 21176
= 416 142
imp 21178 89
all 21179
imp 21180 89
= 254 255
imp 21182 89
all 21183
imp 21184 89
imp 21038 21090
imp 21185 21186
imp 1746 20496
all 21188
spec 21189 17 2416
spec 21187 1 21190
mp 21181 21191 2416
mp 20992 21192 2416
mp 21063 21177 21193
mp 21051 21194 2416
subst 21038 1 5 21195 2416
mp 21023 2416 21196
intro 21197
gen 21198
mp 20994 21011 21199
intro 21200
dne 21201
intro 21202
intro 21203
intro 21204
gen 21205
gen 21206
gen 21207
gen 21208
gen 21209
gen 21210
gen 21211
mp 1815 20977 21212
intro 21213
imp 1551 474
imp 449 21215
all 21216
+ 255 17
+ 21218 1
= 21219 5
imp 21220 89
all 21221
imp 21222 89
imp 21223 89
imp 21217 21224
imp 21225 89
imp 21226 89
imp 449 21227
imp 21228 89
imp 21229 89
all 21230
+ 392 127
+ 21232 1
= 21233 5
imp 21234 89
all 21235
imp 21236 89
imp 21237 89
imp 1520 21238
imp 21239 89
imp 21240 89
imp 449 21241
imp 21242 89
imp 21243 89
all 21244
imp 21245 89
spec 1530 128 2416
spec 21246 5 21247
imp 1794 322
imp 601 21249
all 21250
all 21251
imp 21252 89
imp 1892 21253
imp 21254 89
imp 21255 89
all 21256
imp 21257 89
imp 21258 89
all 21259
imp 21260 89
imp 1761 1714
imp 1746 21262
all 21263
all 21264
imp 21265 89
all 21266
= 18870 5
imp 21268 89
all 21269
imp 21270 89
imp 19671 474
imp 449 21272
all 21273
imp 1794 1714
imp 601 21275
all 21276
all 21277
imp 21278 89
all 21279
imp 21280 89
imp 19816 21281
imp 21274 21282
imp 449 21283
+ 550 1
= 21285 5
imp 21286 89
all 21287
imp 21288 89
imp 20495 1714
imp 1307 21290
all 21291
all 21292
imp 21293 89
all 21294
imp 21295 89
imp 21289 21296
imp 1520 21297
imp 449 21298
all 21299
+ 602 1
= 21301 5
imp 21302 89
all 21303
imp 21304 89
= 9880 1659
imp 21306 89
all 21307
imp 21308 89
imp 21309 89
imp 1657 21310
imp 21311 89
imp 21312 1714
imp 1307 21313
all 21314
all 21315
imp 21316 89
all 21317
imp 21318 89
imp 21305 21319
imp 1520 21320
imp 449 21321
all 21322
all 21323
spec 1727 142 2416
spec 21324 127 21325
spec 21300 17 21326
spec 21284 1 21327
mp 449 21328 2416
mp 21217 21329 2416
= 18870 21218
imp 21331 89
all 21332
imp 21333 89
= 18882 21232
imp 21335 89
all 21336
imp 21337 89
imp 21237 19816
imp 21338 21339
= 21285 17
imp 21341 89
all 21342
imp 21343 89
imp 123 21289
imp 21344 21345
all 21346
spec 140 142 2416
spec 21347 11184 21348
spec 21340 1 21349
= 11184 11184
spec 21332 5 2416
refl 11184
law 21353
mp 21351 21352 21354
intro 21355
mp 21334 21350 21356
mp 21223 21357 2416
mp 21271 21330 21358
imp 20495 322
imp 2164 21360
all 21361
all 21362
imp 21363 89
imp 15573 21364
imp 21365 89
imp 21366 89
all 21367
imp 21368 89
imp 21369 89
all 21370
imp 21371 89
* 256 127
s 21373
= 254 21374
imp 21375 89
all 21376
imp 21377 89
* 1 21374
+ 21379 142
= 5 21380
imp 21381 89
all 21382
imp 21383 89
imp 21384 89
imp 21378 21385
imp 21386 89
= 142 20121
imp 21388 89
all 21389
imp 21390 89
imp 21391 89
imp 20119 21392
imp 21393 89
= 127 20121
imp 21395 89
all 21396
imp 21397 89
imp 21398 89
imp 20119 21399
imp 21400 89
imp 21394 21401
imp 601 21402
all 21403
all 21404
imp 21405 89
imp 21387 21406
imp 21407 89
imp 21408 89
all 21409
imp 19671 751
imp 449 21411
all 21412
imp 19679 755
imp 449 21414
all 21415
* 545 142
s 21417
= 184 21418
imp 21419 89
all 21420
imp 21421 89
* 1 21418
+ 21423 17
= 5 21424
imp 21425 89
all 21426
imp 21427 89
imp 21428 89
imp 21422 21429
imp 21430 89
= 255 1659
imp 21432 89
all 21433
imp 21434 89
imp 21435 89
imp 1657 21436
imp 21437 89
imp 21438 1673
imp 2164 21439
all 21440
all 21441
imp 21442 89
imp 21431 21443
imp 21444 89
imp 21445 89
all 21446
imp 21447 89
imp 1517 21448
imp 21416 21449
imp 702 21450
imp 1517 885
imp 449 21452
all 21453
= 5 21044
imp 21455 89
all 21456
imp 21457 89
imp 21458 89
imp 21042 21459
imp 21460 89
= 392 1754
imp 21462 89
all 21463
imp 21464 89
imp 21465 89
imp 1752 21466
imp 21467 89
= 127 1754
imp 21469 89
all 21470
imp 21471 89
imp 21472 89
imp 1752 21473
imp 21474 89
imp 21468 21475
imp 1307 21476
all 21477
all 21478
imp 21479 89
imp 21461 21480
imp 21481 89
imp 21482 89
all 21483
imp 21484 89
imp 1551 21485
imp 21454 21486
imp 1005 21487
all 21488
spec 1689 1 2416
spec 1688 5 21490
spec 21489 127 21491
spec 21451 17 21492
mp 727 21493 2416
mp 21413 21494 2416
= 21233 17
imp 21496 89
all 21497
imp 21498 89
= 128 21232
imp 21500 89
all 21501
imp 21502 89
= 143 12946
imp 21504 89
all 21505
imp 21506 89
+ 12946 1
= 21508 5
imp 21509 89
all 21510
imp 21511 89
imp 21512 1699
imp 21507 21513
= 18870 17
imp 21515 89
all 21516
imp 21517 89
imp 123 21271
imp 21518 21519
all 21520
spec 140 17 2416
spec 21521 21218 21522
spec 21514 5 21523
+ 17 255
= 21525 21218
spec 21501 255 2416
spec 18893 255 18894
mp 21526 21527 21528
intro 21529
mp 21503 21524 21530
mp 21499 21531 2416
mp 132 21495 21532
imp 20518 322
imp 2225 21534
all 21535
all 21536
imp 21537 89
imp 15600 21538
imp 21539 89
imp 21540 89
all 21541
imp 21542 89
imp 21543 89
all 21544
imp 21545 89
spec 21544 1 2416
imp 1794 21401
imp 601 21548
all 21549
all 21550
imp 21551 89
imp 21387 21552
imp 21553 89
spec 21367 17 2416
mp 21387 2416 2416
= 416 602
imp 21557 89
all 21558
imp 21559 89
= 255 20427
imp 21561 89
all 21562
imp 21563 89
imp 21564 89
imp 20425 21565
imp 21566 89
= 142 20427
imp 21568 89
all 21569
imp 21570 89
imp 21571 89
imp 20425 21572
imp 21573 89
imp 21567 21574
imp 21560 21575
= 255 1754
imp 21577 89
all 21578
imp 21579 89
imp 21580 89
imp 1752 21581
imp 21582 89
imp 21468 21583
imp 2225 21584
all 21585
spec 21586 5 2416
spec 21576 1 21587
mp 601 21588 2416
* 276 1785
s 21590
= 7 21591
imp 21592 89
all 21593
imp 21594 89
* 1 21591
+ 21596 5
= 9756 21597
imp 21598 89
all 21599
imp 21600 89
imp 21601 89
imp 21595 21602
imp 21603 89
imp 21604 21567
imp 21560 21605
imp 20518 21468
imp 2225 21607
all 21608
spec 21609 5 2416
spec 21606 1 21610
mp 601 21611 2416
mp 1794 21612 2416
mp 21394 21589 21613
intro 21614
intro 21615
gen 21616
gen 21617
mp 21551 21556 21618
intro 21619
mp 21554 21555 21620
intro 21621
mp 21369 21547 21622
intro 21623
intro 21624
mp 21405 2416 2416
intro 21626
intro 21627
mp 21407 2416 21628
intro 21629
dne 21630
mp 21405 21625 21631
intro 21632
intro 21556
intro 21634
mp 21407 2416 21635
intro 21636
dne 21637
mp 21387 21633 21638
intro 21639
mp 21408 21640 2416
mp 21546 2416 21641
intro 21642
gen 21643
mp 21410 21533 21644
intro 21645
dne 21646
mp 21372 2416 21647
intro 21648
gen 21649
mp 21267 21359 21650
intro 21651
dne 21652
intro 21653
mp 21223 2416 2416
intro 21655
intro 21656
mp 21225 2416 21657
intro 21658
dne 21659
mp 21223 21654 21660
intro 21661
mp 21217 2416 2416
intro 21663
intro 21664
mp 21225 2416 21665
intro 21666
dne 21667
mp 21217 21662 21668
intro 21669
mp 21226 2416 2416
intro 21671
intro 21672
mp 21228 2416 21673
intro 21674
dne 21675
mp 21226 21670 21676
intro 21677
mp 449 2416 2416
intro 21679
intro 21680
mp 21228 2416 21681
intro 21682
dne 21683
mp 449 21678 21684
intro 21685
mp 21229 21686 2416
mp 21261 2416 21687
intro 21688
gen 21689
mp 21231 21248 21690
intro 21691
dne 21692
gen 21693
gen 21694
gen 21695
gen 21696
mp 1778 21214 21697
intro 21698
imp 1761 21401
imp 1009 21700
all 21701
all 21702
imp 21703 89
all 21704
imp 21705 89
imp 1517 21706
all 21707
= 25 17
imp 21709 89
all 21710
imp 21711 89
spec 21707 5 2416
spec 107 5 2416
mp 21712 21713 21714
intro 21715
= 184 253
imp 21717 89
all 21718
imp 21719 89
imp 21720 21700
all 21721
all 21722
imp 21723 89
all 21724
imp 21725 89
imp 681 21726
imp 21707 21727
all 21728
= 2 17
imp 21730 89
all 21731
imp 21732 89
imp 391 1715
all 21734
all 21735
imp 21736 89
all 21737
imp 21738 89
imp 21733 21739
ind 21707
= 0 315
imp 21742 89
all 21743
imp 21744 89
imp 21745 89
imp 313 21746
imp 21747 89
imp 20128 21748
imp 391 21749
all 21750
all 21751
spec 21737 0 2416
= 184 17
imp 21754 89
all 21755
imp 21756 89
spec 196 5 2416
= 416 0
imp 21759 89
all 21760
imp 21761 89
imp 112 20406
imp 21762 21763
= 254 17
imp 21765 89
all 21766
imp 21767 89
= 254 5
imp 21769 89
all 21770
imp 21771 89
imp 123 21772
imp 21768 21773
all 21774
spec 140 6 2416
spec 21775 0 21776
spec 21764 5 21777
mp 391 21778 2416
spec 112 5 2416
mp 21733 21779 21780
mp 21757 21758 21781
intro 21782
dne 21783
intro 21784
intro 21785
gen 21786
gen 21787
mp 21752 21753 21788
intro 21789
intro 21790
mp 21740 21741 21791
mp 1517 2416 2416
imp 1794 1673
imp 19956 21794
all 21795
all 21796
imp 21797 89
all 21798
imp 21799 89
imp 20434 89
all 21801
imp 1761 89
all 21803
imp 21804 89
= 1785 315
imp 21806 89
all 21807
imp 21808 89
imp 21809 89
imp 313 21810
imp 21811 89
imp 21812 89
all 21813
imp 21814 89
all 21815
spec 543 255 2416
spec 21816 142 21817
spec 21805 5 21818
imp 20495 21475
imp 549 21820
all 21821
all 21822
imp 21823 89
all 21824
imp 21825 89
* 253 255
s 21827
= 184 21828
imp 21829 89
all 21830
imp 21831 89
* 1 21828
+ 21833 17
= 5 21834
imp 21835 89
all 21836
imp 21837 89
imp 21838 89
imp 21832 21839
imp 21840 89
imp 21583 21475
imp 1746 21842
all 21843
all 21844
imp 21845 89
imp 21841 21846
imp 21847 89
imp 21848 89
all 21849
imp 19671 1080
imp 449 21851
all 21852
* 256 392
s 21854
= 184 21855
imp 21856 89
all 21857
imp 21858 89
* 1 21855
+ 21860 17
= 5 21861
imp 21862 89
all 21863
imp 21864 89
imp 21865 89
imp 21859 21866
imp 21867 89
= 392 1787
imp 21869 89
all 21870
imp 21871 89
imp 21872 89
imp 1784 21873
imp 21874 89
= 127 1787
imp 21876 89
all 21877
imp 21878 89
imp 21879 89
imp 1784 21880
imp 21881 89
imp 21875 21882
imp 601 21883
all 21884
all 21885
imp 21886 89
imp 21868 21887
imp 21888 89
imp 21889 89
all 21890
imp 21891 89
imp 19671 21892
imp 21853 21893
imp 1303 21894
= 445 392
imp 21896 89
all 21897
imp 21898 89
= 59 550
imp 21900 89
all 21901
imp 21902 89
imp 1517 21903
imp 449 21904
all 21905
= 5 21016
imp 21907 89
all 21908
imp 21909 89
imp 21910 89
imp 21015 21911
imp 21912 89
= 550 20488
imp 21914 89
all 21915
imp 21916 89
imp 21917 89
imp 20486 21918
imp 21919 89
= 127 20488
imp 21921 89
all 21922
imp 21923 89
imp 21924 89
imp 20486 21925
imp 21926 89
imp 21920 21927
imp 1307 21928
all 21929
all 21930
imp 21931 89
imp 21913 21932
imp 21933 89
imp 21934 89
all 21935
imp 21936 89
imp 19679 21937
imp 21906 21938
imp 21899 21939
all 21940
= 602 1659
imp 21942 89
all 21943
imp 21944 89
imp 21945 89
imp 1657 21946
imp 21947 89
imp 21948 1673
imp 1307 21949
all 21950
all 21951
imp 21952 89
imp 1651 21953
imp 21954 89
imp 21955 89
all 21956
imp 21957 89
imp 1517 21958
imp 1644 21959
imp 702 21960
all 21961
all 21962
spec 1689 5 2416
spec 21963 127 21964
spec 21941 17 21965
spec 21895 1 21966
mp 1005 21967 2416
imp 19701 1080
imp 449 21969
spec 21970 1 2416
mp 449 21971 2416
= 143 392
imp 21973 89
all 21974
imp 21975 89
= 25 255
imp 21977 89
all 21978
imp 21979 89
imp 21271 123
imp 21980 21981
spec 139 127 19819
spec 21982 255 21983
mp 1551 21984 2416
mp 21976 21985 2416
mp 19679 21972 21986
intro 21987
intro 21988
gen 21989
mp 1554 21968 21990
= 21285 142
imp 21992 89
all 21993
imp 21994 89
imp 21305 123
imp 20635 21996
spec 139 392 19819
spec 21997 127 21998
* 253 550
s 22000
= 7 22001
imp 22002 89
all 22003
imp 22004 89
* 1 22001
+ 22006 5
= 602 22007
imp 22008 89
all 22009
imp 22010 89
imp 22011 89
imp 22005 22012
imp 22013 89
imp 22014 19861
= 8 1785
imp 22016 89
all 22017
imp 22018 89
imp 1794 22019
all 22020
= 8 9756
imp 22022 89
all 22023
imp 22024 89
imp 21004 22025
all 22026
all 22027
spec 1694 392 2416
spec 22028 255 22029
spec 22021 17 22030
spec 22015 1 22031
mp 20434 22032 2416
mp 19701 21999 22033
mp 21995 22034 2416
mp 1551 21991 22035
imp 20518 21882
imp 14652 22037
all 22038
all 22039
imp 22040 89
all 22041
imp 22042 89
spec 22041 1 2416
= 5 255
imp 22045 89
= 416 550
imp 22047 89
all 22048
imp 22049 89
= 392 21142
imp 22051 89
all 22052
imp 22053 89
imp 22054 89
imp 21141 22055
imp 22056 89
= 142 21142
imp 22058 89
all 22059
imp 22060 89
imp 22061 89
imp 21141 22062
imp 22063 89
imp 22057 22064
imp 22050 22065
= 255 20488
imp 22067 89
all 22068
imp 22069 89
imp 22070 89
imp 20486 22071
imp 22072 89
imp 21920 22073
imp 2164 22074
all 22075
spec 22076 5 2416
spec 22066 1 22077
mp 1746 22078 2416
* 276 9756
s 22080
= 7 22081
imp 22082 89
all 22083
imp 22084 89
* 1 22081
+ 22086 5
= 9880 22087
imp 22088 89
all 22089
imp 22090 89
imp 22091 89
imp 22085 22092
imp 22093 89
imp 22094 22057
imp 22050 22095
imp 20542 21920
imp 2164 22097
all 22098
spec 22099 5 2416
spec 22096 1 22100
mp 1746 22101 2416
mp 20495 22102 2416
mp 21583 22079 22103
intro 22104
spec 20637 255 20638
spec 20644 255 20645
mp 549 22107 2416
mp 19812 22106 22108
mp 22046 22109 2416
mp 1746 22105 22110
mp 21475 2416 22111
intro 22112
* 6 602
s 22114
= 184 22115
imp 22116 89
all 22117
imp 22118 89
* 1 22115
+ 22120 17
= 142 22121
imp 22122 89
all 22123
imp 22124 89
imp 22125 89
imp 22119 22126
imp 22127 89
subst 722 5 255 2416 2547
* 545 1785
s 22130
= 7 22131
imp 22132 89
all 22133
imp 22134 89
* 1 22131
+ 22136 5
= 9756 22137
imp 22138 89
all 22139
imp 22140 89
imp 22141 89
imp 22135 22142
imp 22143 89
* 2229 602
s 22145
= 7 22146
imp 22147 89
all 22148
imp 22149 89
* 1 22146
+ 22151 5
= 142 22152
imp 22153 89
all 22154
imp 22155 89
imp 22156 89
imp 22150 22157
imp 22158 89
= 254 22131
imp 22160 89
all 22161
imp 22162 89
+ 22136 142
= 9756 22164
imp 22165 89
all 22166
imp 22167 89
imp 22168 89
imp 22163 22169
imp 22170 89
* 2229 9756
s 22172
= 2217 22173
imp 22174 89
all 22175
imp 22176 89
* 1 22173
+ 22178 255
= 9880 22179
imp 22180 89
all 22181
imp 22182 89
imp 22183 89
imp 22177 22184
imp 22185 89
= 7 22173
imp 22187 89
all 22188
imp 22189 89
+ 22178 5
= 9880 22191
imp 22192 89
all 22193
imp 22194 89
imp 22195 89
imp 22190 22196
imp 22197 89
imp 22198 19487
imp 22186 22199
* 2345 9880
s 22201
= 184 22202
imp 22203 89
all 22204
imp 22205 89
* 1 22202
+ 22207 17
= 9923 22208
imp 22209 89
all 22210
imp 22211 89
imp 22212 89
imp 22206 22213
imp 22214 89
= 7 22202
imp 22216 89
all 22217
imp 22218 89
+ 22207 5
= 9923 22220
imp 22221 89
all 22222
imp 22223 89
imp 22224 89
imp 22219 22225
imp 22226 89
imp 22227 119
imp 22215 22228
all 22229
* 276 9923
s 22231
= 184 22232
imp 22233 89
all 22234
imp 22235 89
* 1 22232
+ 22237 17
= 9982 22238
imp 22239 89
all 22240
imp 22241 89
imp 22242 89
imp 22236 22243
imp 22244 89
= 7 22232
imp 22246 89
all 22247
imp 22248 89
+ 22237 5
= 9982 22250
imp 22251 89
all 22252
imp 22253 89
imp 22254 89
imp 22249 22255
imp 22256 89
imp 22257 119
imp 22245 22258
all 22259
all 22260
= 14254 344
imp 22262 89
all 22263
imp 22264 89
imp 22265 89
imp 342 22266
imp 22267 89
= 14254 356
imp 22269 89
all 22270
imp 22271 89
imp 22272 89
imp 355 22273
imp 22274 89
imp 22275 119
imp 22268 22276
all 22277
all 22278
all 22279
spec 369 1785 2416
spec 22280 602 22281
spec 22261 255 22282
spec 22230 127 22283
spec 22200 1 22284
mp 22171 22285 2416
mp 22144 22286 2416
subst 22159 127 1 22287 2416
intro 22288
* 6 9756
s 22290
= 184 22291
imp 22292 89
all 22293
imp 22294 89
* 1 22291
+ 22296 17
= 9880 22297
imp 22298 89
all 22299
imp 22300 89
imp 22301 89
imp 22295 22302
imp 22303 89
subst 10054 255 5 22129 10056
subst 22304 5 255 22305 2416
mp 22144 22289 22306
subst 22128 255 5 22129 22307
mp 21475 2416 22308
intro 22309
mp 22046 22113 22310
intro 22311
dne 22312
intro 22313
intro 22314
gen 22315
gen 22316
mp 21823 22044 22317
intro 22318
intro 22319
mp 21845 2416 2416
intro 22321
intro 22322
mp 21847 2416 22323
intro 22324
dne 22325
mp 21845 22320 22326
intro 22327
mp 21841 2416 2416
intro 22329
intro 22330
mp 21847 2416 22331
intro 22332
dne 22333
mp 21841 22328 22334
intro 22335
mp 21848 22336 2416
mp 22043 2416 22337
intro 22338
gen 22339
mp 21850 22036 22340
intro 22341
dne 22342
mp 21826 2416 22343
intro 22344
gen 22345
mp 21802 21819 22346
intro 22347
dne 22348
mp 21800 2416 22349
intro 22350
gen 22351
mp 21705 21793 22352
intro 22353
dne 22354
intro 22355
= 25 183
imp 22357 89
all 22358
imp 22359 89
imp 201 123
imp 22360 22361
spec 139 208 19819
spec 22362 17 22363
spec 117 1 2416
mp 117 22364 22365
mp 681 22366 2416
mp 1517 22356 22367
intro 22368
intro 22369
gen 22370
mp 21729 21792 22371
mp 21708 21716 22372
intro 22373
intro 22374
intro 22375
gen 22376
gen 22377
gen 22378
gen 22379
mp 1728 21699 22380
intro 22381
mp 319 2416 2416
intro 22383
intro 22384
mp 321 2416 22385
intro 22386
dne 22387
+ 5 314
= 22389 142
spec 21978 314 2416
* 5 338
+ 17 22392
= 22393 1
subst 2556 142 315 2416 2558
spec 15843 314 15844
subst 22394 315 142 22395 22396
mp 22390 22391 22397
intro 22398
mp 21980 2416 22399
intro 22400
gen 22401
mp 318 22388 22402
intro 22403
dne 22404
intro 22405
gen 22406
gen 22407
gen 22408
gen 22409
mp 1695 22382 22410
intro 22411
* 6 255
s 22413
* 22414 1
* 21828 17
s 22416
= 22415 22417
imp 22418 89
all 22419
imp 22420 89
imp 913 22421
all 22422
imp 22423 89
all 22424
imp 219 885
imp 449 22426
all 22427
* 6 392
s 22429
* 22430 1
* 20421 17
s 22432
= 22431 22433
imp 22434 89
all 22435
imp 22436 89
imp 681 22437
all 22438
imp 22439 89
all 22440
imp 22441 89
imp 22428 22442
imp 1005 22443
spec 1607 17 2416
spec 22444 5 22445
mp 702 22446 2416
mp 1644 22447 2416
= 416 21828
imp 22449 89
all 22450
imp 22451 89
+ 21833 127
= 5 22453
imp 22454 89
all 22455
imp 22456 89
imp 22457 89
imp 22452 22458
imp 22459 89
imp 1761 21475
imp 1746 22461
all 22462
all 22463
imp 22464 89
imp 22460 22465
imp 22466 89
imp 22467 89
all 22468
imp 22469 89
* 338 5
s 22471
* 337 255
+ 22473 17
* 22472 22474
+ 255 22475
= 22476 344
imp 22477 89
all 22478
imp 22479 89
imp 22480 89
imp 342 22481
imp 22482 89
* 21855 127
s 22484
* 21854 550
+ 22486 142
* 22485 22487
+ 550 22488
= 22489 1659
imp 22490 89
all 22491
imp 22492 89
imp 22493 89
imp 1657 22494
imp 22495 89
imp 1666 22496
imp 1307 22497
all 22498
all 22499
imp 22500 89
imp 22483 22501
imp 22502 89
s 323
* 308 142
+ 22505 5
* 22504 22506
+ 142 22507
spec 22468 22508 2416
= 25 337
imp 22510 89
all 22511
imp 22512 89
imp 136 20643
spec 190 5 2416
spec 22514 308 22515
= 143 337
imp 22517 89
all 22518
imp 22519 89
= 25 142
imp 22521 89
all 22522
imp 22523 89
= 128 255
imp 22525 89
all 22526
imp 22527 89
imp 21271 136
imp 22528 22529
= 143 17
imp 22531 89
all 22532
imp 22533 89
imp 123 1699
imp 22534 22535
all 22536
spec 140 5 2416
spec 22537 127 22538
spec 22530 308 22539
mp 22524 22540 2416
+ 13703 1
= 22542 337
imp 22543 89
all 22544
imp 22545 89
= 143 13703
imp 22547 89
all 22548
imp 22549 89
* 51 255
= 18870 22551
imp 22552 89
all 22553
imp 22554 89
+ 22551 1
= 22556 5
imp 22557 89
all 22558
imp 22559 89
imp 22560 21271
imp 22555 22561
= 18882 17
imp 22563 89
all 22564
imp 22565 89
imp 123 19816
imp 22566 22567
all 22568
spec 140 127 2416
spec 22569 11345 22570
spec 22562 308 22571
= 127 11345
imp 19487 21271
spec 125 127 2416
spec 22574 11345 22575
= 1 13703
refl 11345
law 22578
subst 22577 11345 127 13720 22579
mp 22573 22576 22580
mp 22550 22572 22581
= 143 142
imp 22583 89
all 22584
imp 22585 89
= 445 276
imp 22587 89
all 22588
imp 22589 89
= 445 253
imp 22591 89
all 22592
imp 22593 89
= 22556 261
imp 22595 89
all 22596
imp 22597 89
imp 21271 22598
imp 22594 22599
= 445 256
imp 22601 89
all 22602
imp 22603 89
+ 11343 1
= 22605 622
imp 22606 89
all 22607
imp 22608 89
imp 123 22609
imp 22604 22610
all 22611
= 22605 163
imp 22613 89
all 22614
imp 22615 89
imp 123 22616
imp 702 22617
all 22618
all 22619
spec 172 51 2416
spec 22620 183 22621
spec 22612 127 22622
spec 22600 127 22623
spec 520 17 2416
mp 22590 22624 22625
spec 107 127 2416
mp 22586 22626 22627
mp 22546 22582 22628
mp 22520 22541 22629
mp 22513 22516 22630
mp 342 2416 22631
* 1 22506
+ 22633 142
* 22634 309
+ 22635 5
= 22508 22636
spec 22478 22634 2416
s 1622
* 22639 22474
+ 255 22640
* 1 22474
+ 22642 255
* 22643 338
+ 22644 17
= 22641 22645
* 21828 1
s 22647
* 21827 392
+ 22649 5
* 22648 22650
+ 392 22651
* 1 22650
+ 22653 392
* 22654 21828
+ 22655 5
= 22652 22656
all 22657
* 21855 1
s 22659
* 21854 17
+ 22661 5
* 22660 22662
+ 17 22663
* 1 22662
+ 22665 17
* 22666 21855
+ 22667 5
= 22664 22668
all 22669
all 22670
spec 1620 308 2416
spec 22671 142 22672
spec 22658 5 22673
spec 22646 1 22674
mp 22637 22638 22675
intro 22676
mp 22480 22632 22677
intro 22678
mp 22483 2416 22679
* 1653 1
= 22681 22488
imp 22682 89
all 22683
imp 22684 89
* 20979 1
= 22686 5
imp 22687 89
all 22688
imp 22689 89
+ 602 5
= 22691 21016
imp 22692 89
all 22693
imp 22694 89
imp 22695 89
imp 21015 22696
imp 22697 89
imp 22690 22698
imp 21023 22699
+ 22649 127
* 22417 22701
= 184 21025
imp 22703 89
all 22704
imp 22705 89
+ 21030 17
= 1785 22707
imp 22708 89
all 22709
imp 22710 89
imp 22711 89
imp 22706 22712
imp 22713 89
* 21025 1
= 22715 5
imp 22716 89
all 22717
imp 22718 89
+ 1785 5
= 22720 22707
imp 22721 89
all 22722
imp 22723 89
imp 22724 89
imp 22706 22725
imp 22726 89
imp 22719 22727
imp 22714 22728
all 22729
= 184 21591
imp 22731 89
all 22732
imp 22733 89
+ 21596 17
= 9756 22735
imp 22736 89
all 22737
imp 22738 89
imp 22739 89
imp 22734 22740
imp 22741 89
* 21591 1
= 22743 5
imp 22744 89
all 22745
imp 22746 89
+ 9756 5
= 22748 22735
imp 22749 89
all 22750
imp 22751 89
imp 22752 89
imp 22734 22753
imp 22754 89
imp 22747 22755
imp 22742 22756
all 22757
all 22758
= 9880 344
imp 22760 89
all 22761
imp 22762 89
imp 22763 89
imp 342 22764
imp 22765 89
+ 9880 5
= 22767 344
imp 22768 89
all 22769
imp 22770 89
imp 22771 89
imp 342 22772
imp 22773 89
imp 1626 22774
imp 22766 22775
all 22776
all 22777
all 22778
spec 1640 392 2416
spec 22779 255 22780
spec 22759 5 22781
spec 22730 1 22782
spec 22700 22702 22783
mp 1666 22784 2416
= 22681 22485
imp 22786 89
all 22787
imp 22788 89
* 545 550
s 22790
* 22791 142
s 22792
= 22686 22793
imp 22794 89
all 22795
imp 22796 89
* 22793 5
= 22686 22798
imp 22799 89
all 22800
imp 22801 89
imp 22797 22802
= 22715 17
imp 22804 89
all 22805
imp 22806 89
= 22715 69
imp 22808 89
all 22809
imp 22810 89
imp 22807 22811
all 22812
spec 1141 22414 2416
spec 22813 22417 22814
spec 22803 22701 22815
= 7 392
imp 22817 89
all 22818
imp 22819 89
* 6 550
s 22821
* 22822 1
= 22823 22793
imp 22824 89
all 22825
imp 22826 89
imp 22820 22827
spec 22828 5 2416
mp 1307 22829 2416
mp 22789 22816 22830
mp 22685 22785 22831
intro 22832
intro 22833
gen 22834
gen 22835
mp 22500 22680 22836
intro 22837
mp 22503 22509 22838
intro 22839
mp 22470 2416 22840
intro 22841
gen 22842
mp 22425 22448 22843
intro 22844
dne 22845
intro 22846
intro 22847
intro 22848
gen 22849
gen 22850
gen 22851
gen 22852
mp 1690 22412 22853
intro 22854
mp 342 2416 2416
intro 22856
intro 22857
mp 350 2416 22858
intro 22859
dne 22860
mp 342 2416 22861
mp 348 2416 2416
intro 22863
intro 22864
mp 350 2416 22865
intro 22866
dne 22867
+ 392 17
= 22869 22453
imp 22870 89
all 22871
imp 22872 89
= 22647 17
imp 22874 89
all 22875
+ 550 127
+ 21860 142
= 22877 22878
imp 22879 89
all 22880
imp 22881 89
* 8 21828
+ 22883 127
= 22869 22884
spec 22880 8 2416
* 18 21855
+ 22887 142
= 18892 22888
* 5 21828
+ 22890 127
= 1 550
refl 392
law 22893
subst 22892 392 22891 2416 22894
* 17 21855
+ 22896 142
+ 22897 1
= 22898 22888
* 21855 5
= 1 22900
refl 22647
law 22902
subst 22901 22647 17 2416 22903
subst 697 17 22647 22904 2537
+ 22897 22900
= 22906 1
* 142 255
* 1 22908
* 5 22908
+ 485 127
+ 22910 22911
+ 5 22912
+ 14731 22913
+ 22909 22914
+ 1 22915
= 1 22888
= 22888 1
+ 22910 485
+ 5 22919
+ 14731 22920
+ 22909 22921
+ 1 22922
+ 22923 127
* 255 392
* 5 22925
* 17 22925
+ 22927 19488
+ 17 22928
+ 393 22929
+ 22926 22930
+ 5 22931
+ 22932 142
= 22933 1
+ 22922 127
+ 1 22935
+ 22931 142
+ 5 22937
= 22938 8
= 22937 1
+ 22921 127
+ 22909 22941
+ 22930 142
+ 22926 22943
+ 22926 1
= 22944 22945
= 22943 1
+ 22920 127
+ 14731 22948
+ 22929 142
+ 393 22950
+ 393 1
= 22951 22952
= 22950 1
+ 22919 127
+ 5 22955
+ 22928 142
+ 17 22957
= 22958 25
+ 22928 1
+ 19488 1
+ 22927 22961
= 22960 22962
* 392 550
* 127 22964
+ 22965 5
+ 22966 1
+ 22965 8
= 22967 22968
all 22969
spec 23 22910 2416
spec 22970 485 22971
spec 22963 127 22972
refl 22956
law 22974
subst 22959 22955 22912 22973 22975
+ 22929 1
+ 17 22960
= 22977 22978
spec 15853 22919 15854
spec 22979 127 22980
subst 22954 22956 22913 22976 22981
refl 22949
law 22983
subst 22953 22948 22913 22982 22984
+ 22930 1
+ 393 22977
= 22986 22987
* 17 550
+ 22989 5
+ 22990 1
+ 22989 8
= 22991 22992
all 22993
spec 23 14731 2416
spec 22994 22920 22995
spec 22988 127 22996
subst 22947 22949 22914 22985 22997
refl 22942
law 22999
subst 22946 22941 22914 22998 23000
+ 22931 1
+ 22926 22986
= 23002 23003
* 17 22964
+ 23005 5
+ 23006 1
+ 23005 8
= 23007 23008
all 23009
spec 23 22909 2416
spec 23010 22921 23011
spec 23004 127 23012
subst 22940 22942 22915 23001 23013
refl 22936
law 23015
subst 22939 22935 22915 23014 23016
+ 22932 1
+ 5 23002
= 23018 23019
spec 22 22922 3706
spec 23020 127 23021
subst 22934 22936 22916 23017 23022
+ 1 142
= 22888 23024
= 22887 1
+ 22908 255
+ 51 23027
* 13 23028
+ 5 17
+ 22925 392
+ 51 23031
* 23030 23032
= 23033 1
+ 22909 14731
+ 1 23035
+ 23036 22920
+ 22926 393
+ 5 23038
+ 23039 22929
= 23040 1
+ 23035 22920
+ 1 23042
+ 23038 22929
+ 5 23044
= 23045 8
+ 23038 1
+ 22926 22952
= 23047 23048
spec 23010 14731 23011
spec 23049 22920 23050
refl 23043
law 23052
subst 23046 23042 22922 23051 23053
+ 23039 1
+ 5 23047
= 23055 23056
spec 22 23035 3706
spec 23057 22920 23058
subst 23041 23043 22923 23054 23059
* 1 23028
* 5 23028
+ 23061 23062
* 5 23032
* 17 23032
+ 23064 23065
= 23066 1
+ 23036 23062
+ 23039 23065
= 23069 23055
= 23065 1
* 5 23027
+ 7197 23072
* 17 23031
+ 11475 23074
= 23075 1
+ 5 23072
+ 17 23074
= 23078 25
+ 22925 1
* 17 23080
+ 22927 70
= 23081 23082
spec 12842 22908 12843
spec 23083 255 23084
refl 23077
law 23086
subst 23079 23072 22919 23085 23087
+ 1 23074
= 23075 23089
refl 23073
law 23091
subst 23090 7197 5 12829 23092
subst 23076 23077 22920 23088 23093
spec 12841 23027 12844
subst 23071 23073 22920 23094 23095
refl 23068
law 23097
subst 23070 23062 22920 23096 23098
+ 1 23065
= 23066 23100
= 23064 1
* 1 23027
+ 52 23103
* 5 23031
+ 7197 23105
= 23106 1
+ 1 23103
+ 5 23105
= 23109 8
* 5 23080
+ 22926 59
= 23111 23112
spec 73 22908 7208
spec 23113 255 23114
refl 23108
law 23116
subst 23110 23103 23035 23115 23117
+ 1 23105
= 23106 23119
refl 23104
law 23121
subst 23120 52 1 7201 23122
subst 23107 23108 23036 23118 23123
spec 7207 23027 7209
subst 23102 23104 23036 23124 23125
refl 23063
law 23127
subst 23101 23061 23036 23126 23128
subst 23067 23068 23037 23099 23129
* 23030 1
+ 59 70
= 23131 23132
spec 79 5 7224
spec 23133 23028 23134
subst 23034 23063 23037 23130 23135
subst 23034 23037 22923 23060 23136
* 13 21828
* 23030 21855
= 23139 23131
= 21855 1
+ 23027 51
+ 23031 51
= 23143 1
+ 51 255
+ 22908 23145
+ 22925 445
+ 51 23080
= 23147 23148
+ 22964 8
+ 22964 1
+ 5 23151
= 23150 23152
all 23153
spec 34 22908 2416
spec 23154 51 23155
spec 23149 255 23156
+ 22908 18934
+ 392 51
+ 22925 23159
= 23160 23080
+ 1 392
= 18882 23162
spec 15 255 2416
spec 23163 51 23164
refl 23158
law 23166
subst 23161 18934 23145 23165 23167
+ 23031 1
+ 22925 18882
= 23169 23170
+ 22964 5
+ 23172 1
= 23173 23150
all 23174
spec 23 22908 2416
spec 23175 255 23176
spec 23171 51 23177
subst 23144 23158 23146 23168 23178
subst 23144 23146 23028 23157 23179
s 23027
= 1 23143
+ 23027 0
s 23183
+ 23031 0
s 23185
= 23186 208
add0 23027
law 23188
refl 23184
law 23190
subst 23187 23183 23027 23189 23191
addS 23027 0
law 23193
subst 23144 23184 23181 23192 23194
refl 23142
law 23196
subst 23182 23142 23181 23195 23197
= 21855 208
= 21854 1
* 18921 255
* 23145 392
= 23202 1
+ 255 22908
spec 23163 22908 23164
+ 22551 22908
* 51 392
+ 23207 22925
+ 1 22925
= 23208 23209
spec 56 255 2416
refl 23206
law 23212
subst 23210 22551 255 23211 23213
* 23145 1
+ 55 814
= 23215 23216
spec 7043 142 7044
spec 23217 255 23218
subst 23203 23206 23204 23214 23219
subst 23203 23204 23027 23205 23220
= 21854 18668
= 256 1
= 1 18934
= 18934 1
+ 142 0
s 23226
= 18511 208
add0 142
law 23229
refl 23227
law 23231
subst 23228 23226 142 23230 23232
addS 142 0
law 23234
subst 23225 23227 253 23233 23235
refl 18932
law 23237
subst 23224 18932 253 23236 23238
subst 23223 18932 18921 18937 23239
refl 21827
law 23241
subst 23222 253 18921 23240 23242
subst 23200 23201 23027 23221 23243
refl 21828
law 23245
subst 23199 21827 23027 23244 23246
subst 23141 23181 23142 23198 23247
subst 23141 23142 23028 23180 23248
refl 23138
law 23250
subst 23140 21828 23028 23249 23251
= 22887 21860
spec 15843 1 15844
refl 22883
law 23255
subst 23253 8 13 23254 23256
subst 23026 23138 23029 23252 23257
subst 23026 23029 22923 23137 23258
refl 22884
law 23260
subst 23025 22883 22923 23259 23261
subst 22918 22924 22916 23023 23262
subst 22917 22884 22916 23263 23261
+ 22913 23036
+ 19488 142
+ 22927 23266
+ 17 23267
+ 23268 23039
= 23269 1
+ 14731 22912
+ 22909 23271
+ 1 23272
+ 5 23273
+ 393 23267
+ 22926 23275
+ 5 23276
+ 17 23277
= 23278 1
+ 5 23272
+ 1 23280
+ 17 23276
+ 5 23282
= 23283 8
= 23282 1
+ 5 23271
+ 22909 23286
+ 17 23275
+ 22926 23288
= 23289 22945
+ 17 22952
+ 393 25
= 23291 23292
spec 15836 14731 15837
spec 23293 22912 23294
refl 23287
law 23296
subst 23290 23286 22914 23295 23297
+ 17 22945
+ 22926 25
= 23299 23300
spec 15836 22909 15837
spec 23301 23271 23302
subst 23285 23287 22915 23298 23303
refl 23281
law 23305
subst 23284 23280 22915 23304 23306
spec 15836 1 15837
spec 32 23272 23308
subst 23279 23281 22916 23307 23309
+ 22912 23036
+ 5 23311
+ 23267 23039
+ 17 23313
= 23314 25
= 23313 1
+ 14731 22911
+ 22909 23317
+ 1 23318
+ 22910 23319
+ 393 23266
+ 22926 23321
+ 5 23322
+ 22927 23323
= 23324 1
+ 22910 23318
+ 1 23326
+ 22927 23322
+ 5 23328
= 23329 8
= 23328 1
+ 22910 23317
+ 22909 23332
+ 22927 23321
+ 22926 23334
= 23335 22945
+ 22927 22952
+ 22927 1
+ 393 23338
= 23337 23339
+ 22965 1
+ 5 23341
= 22968 23342
all 23343
spec 34 22910 2416
spec 23344 14731 23345
spec 23340 22911 23346
refl 23333
law 23348
subst 23336 23332 23271 23347 23349
+ 22927 22945
+ 22926 23338
= 23351 23352
spec 23344 22909 23345
spec 23353 23317 23354
subst 23331 23333 23272 23350 23355
refl 23327
law 23357
subst 23330 23326 23272 23356 23358
+ 22927 8
+ 5 23338
= 23360 23361
spec 23344 1 23345
spec 23362 23318 23363
subst 23325 23327 23273 23359 23364
+ 22911 23036
+ 22910 23366
+ 23266 23039
+ 22927 23368
= 23369 23338
= 23368 1
+ 14731 127
+ 22909 23372
+ 1 23373
+ 485 23374
+ 393 142
+ 22926 23376
+ 5 23377
+ 19488 23378
= 23379 1
+ 485 23373
+ 1 23381
+ 19488 23377
+ 5 23383
= 23384 8
= 23383 1
+ 485 23372
+ 22909 23387
+ 19488 23376
+ 22926 23389
= 23390 22945
+ 19488 22952
+ 393 22961
= 23392 23393
+ 19232 8
+ 19232 1
+ 5 23396
= 23395 23397
all 23398
spec 34 485 2416
spec 23399 14731 23400
spec 23394 127 23401
refl 23388
law 23403
subst 23391 23387 23317 23402 23404
+ 19488 22945
+ 22926 22961
= 23406 23407
spec 23399 22909 23400
spec 23408 23372 23409
subst 23386 23388 23318 23405 23410
refl 23382
law 23412
subst 23385 23381 23318 23411 23413
+ 19488 8
+ 5 22961
= 23415 23416
spec 23399 1 23400
spec 23417 23373 23418
subst 23380 23382 23319 23414 23419
+ 127 23036
+ 485 23421
+ 142 23039
+ 19488 23423
= 23424 22961
= 23423 1
+ 127 23035
+ 1 23427
+ 142 23038
+ 5 23429
= 23430 8
= 23429 1
+ 127 14731
+ 22909 23433
+ 142 393
+ 22926 23435
= 23436 22945
= 143 23024
spec 15 127 2416
spec 23438 14731 23439
refl 23434
law 23441
subst 23437 23433 23372 23440 23442
+ 142 22945
+ 22926 143
= 23444 23445
+ 5 18870
= 13578 23447
all 23448
spec 34 127 2416
spec 23449 22909 23450
spec 23446 14731 23451
subst 23432 23434 23373 23443 23452
refl 23428
law 23454
subst 23431 23427 23373 23453 23455
spec 23449 1 23450
spec 18927 23035 23457
subst 23426 23428 23374 23456 23458
refl 23422
law 23460
subst 23425 23421 23374 23459 23461
+ 23266 1
+ 19488 143
= 23463 23464
+ 19232 5
+ 23466 1
= 23467 23395
all 23468
spec 23 485 2416
spec 23469 127 23470
spec 23465 23036 23471
subst 23371 23422 23375 23462 23472
subst 23371 23375 23319 23420 23473
refl 23367
law 23475
subst 23370 23366 23319 23474 23476
+ 23267 1
+ 22927 23463
= 23478 23479
spec 22970 22911 22971
spec 23480 23036 23481
subst 23316 23367 23320 23477 23482
subst 23316 23320 23273 23365 23483
refl 23312
law 23485
subst 23315 23311 23273 23484 23486
+ 23268 1
+ 17 23478
= 23488 23489
spec 15853 22912 15854
spec 23490 23036 23491
subst 23270 23312 23274 23487 23492
subst 23270 23274 22916 23310 23493
+ 22913 22647
+ 23268 22900
= 23496 23488
= 22900 1
* 23028 1
* 23032 5
= 23500 1
* 23027 1
+ 55 23502
* 23031 5
+ 373 23504
= 23505 1
+ 1 23502
+ 5 23504
= 23508 8
= 23504 1
* 22908 1
+ 23511 814
* 22925 5
+ 23513 1333
= 23514 1
+ 22909 814
+ 22926 1333
= 23517 22945
= 1335 18668
spec 66 255 2416
spec 23519 1 23520
refl 23516
law 23522
subst 23518 814 14731 23521 23523
+ 1 1333
= 23514 23525
= 23513 1
* 142 14731
* 255 393
= 23529 1
* 13754 255
* 485 1
* 5 814
= 23532 23533
spec 85 142 11091
spec 23534 255 23535
* 847 255
* 812 392
= 23538 18668
= 814 14731
spec 66 142 2416
spec 23540 1 23541
refl 23537
law 23543
subst 23539 847 13754 23542 23544
= 1 23538
* 1333 1
* 392 59
= 23547 23548
all 23549
spec 86 142 2416
spec 23550 1 23551
spec 18811 255 23552
subst 23546 23537 23528 23553 23544
subst 23530 23537 23531 23545 23554
subst 23530 23531 22909 23536 23555
* 142 814
* 255 1333
= 23558 814
refl 23557
law 23560
subst 23559 814 14731 23521 23561
* 22925 1
* 255 1335
= 23563 23564
spec 23550 255 23551
spec 23565 1 23566
subst 23527 23557 23528 23562 23567
subst 23527 23528 22909 23556 23568
refl 23512
law 23570
subst 23526 23511 22909 23569 23571
subst 23515 23516 23035 23524 23572
* 23031 1
+ 23563 1335
= 23574 23575
* 23172 1
* 22964 1
+ 23578 59
= 23577 23579
all 23580
spec 80 22908 2416
spec 23581 255 23582
spec 23576 1 23583
subst 23510 23512 23035 23573 23584
refl 23507
law 23586
subst 23509 23502 23035 23585 23587
+ 1 23504
= 23505 23589
refl 23503
law 23591
subst 23590 55 1 6982 23592
subst 23506 23507 23036 23588 23593
* 23032 1
+ 55 23574
= 23595 23596
spec 7043 23027 7044
spec 23597 1 23598
subst 23501 23503 23036 23594 23599
= 22900 64
subst 23601 21828 23028 23249 22903
subst 23498 23499 23036 23600 23602
refl 23495
law 23604
subst 23497 22647 23036 23603 23605
+ 1 22900
= 22906 23607
= 22897 1
= 22897 23024
= 22896 1
= 22896 70
refl 22890
law 23613
subst 23612 21828 23028 23249 23614
subst 23611 23062 22920 23096 23615
refl 22891
law 23617
subst 23610 22890 22920 23616 23618
subst 23609 22948 22913 22982 23619
+ 22891 22647
refl 23621
law 23622
subst 23608 22891 22913 23620 23623
subst 22907 23495 23265 23606 23624
subst 22907 23265 22916 23494 23625
subst 22907 22916 22884 23264 23626
subst 22899 22647 17 22905 23627
subst 22889 22891 392 22895 23628
mp 22885 22886 23629
intro 23630
mp 22882 2416 23631
intro 23632
gen 23633
mp 22876 2416 23634
intro 23635
dne 23636
mp 22873 2416 23637
intro 23638
gen 23639
mp 347 22868 23640
intro 23641
dne 23642
mp 1631 22862 23643
intro 23644
intro 23645
intro 23646
gen 23647
gen 23648
gen 23649
gen 23650
gen 23651
mp 1641 22855 23652
intro 23653
* 1729 947
+ 127 23655
= 23656 1
* 1 1100
* 1 16344
+ 17 1100
+ 5 23660
+ 23659 23661
+ 23658 23662
+ 11124 23663
+ 64 23664
* 5 947
+ 23666 127
* 23667 253
+ 23668 17
= 1 23669
= 23669 1
+ 23659 23660
+ 23658 23672
+ 11124 23673
+ 64 23674
+ 23675 5
* 5 1095
* 5 13096
* 127 9380
* 5 23679
+ 127 13096
+ 23680 23681
+ 23678 23682
+ 23677 23683
+ 16123 23684
+ 23685 17
= 23686 1
+ 23674 5
+ 64 23688
+ 23684 17
+ 16123 23690
= 23691 16263
= 23690 1
+ 23673 5
+ 11124 23694
+ 23683 17
+ 23677 23696
+ 23677 1
= 23697 23698
= 23696 1
+ 23672 5
+ 23658 23701
+ 23682 17
+ 23678 23703
+ 23678 1
= 23704 23705
= 23703 1
+ 23660 5
+ 23659 23708
+ 23681 17
+ 23680 23710
+ 23680 1
= 23711 23712
= 23710 1
+ 5 1100
+ 17 23715
+ 127 25
+ 17 128
= 23717 23718
spec 18928 5 18929
spec 23719 1100 23720
+ 17 17726
+ 13096 17
+ 127 23723
= 23724 128
+ 13096 1
+ 1 13096
= 23726 23727
spec 15 1100 2416
spec 23728 5 23729
refl 23722
law 23731
subst 23725 17726 23715 23730 23732
+ 23681 1
+ 127 23726
= 23734 23735
spec 11391 1100 11392
spec 23736 5 23737
subst 23714 23722 23716 23733 23738
subst 23714 23716 23661 23721 23739
refl 23709
law 23741
subst 23713 23708 23661 23740 23742
+ 23682 1
+ 23680 23734
= 23744 23745
* 142 9524
* 17 23747
+ 23748 5
+ 23749 1
+ 23748 8
= 23750 23751
all 23752
spec 23 23659 2416
spec 23753 23660 23754
spec 23746 5 23755
subst 23707 23709 23662 23743 23756
refl 23702
law 23758
subst 23706 23701 23662 23757 23759
+ 23683 1
+ 23678 23744
= 23761 23762
* 17 22908
+ 23764 5
+ 23765 1
+ 23764 8
= 23766 23767
all 23768
spec 23 23658 2416
spec 23769 23672 23770
spec 23763 5 23771
subst 23700 23702 23663 23760 23772
refl 23695
law 23774
subst 23699 23694 23663 23773 23775
+ 23684 1
+ 23677 23761
= 23777 23778
* 17 1831
+ 23780 5
+ 23781 1
+ 23780 8
= 23782 23783
all 23784
spec 23 11124 2416
spec 23785 23673 23786
spec 23779 5 23787
subst 23693 23695 23664 23776 23788
refl 23689
law 23790
subst 23692 23688 23664 23789 23791
+ 23685 1
+ 16123 23777
= 23793 23794
spec 17729 23674 17730
spec 23795 5 23796
subst 23687 23689 23665 23792 23797
= 23669 42
= 23668 1
+ 23658 17
+ 64 23801
* 23802 18864
+ 23678 127
+ 16123 23804
* 23805 18921
= 23806 1
+ 64 11124
+ 23808 23673
+ 16123 23677
+ 23810 1
+ 16123 23698
= 23811 23812
spec 17729 11124 17730
spec 23813 23673 23814
* 64 18864
* 23801 18864
+ 23816 23817
* 16123 18921
* 23804 18921
+ 23819 23820
= 23821 1
+ 23808 23817
+ 23810 23820
= 23824 23811
= 23820 1
+ 23658 23659
+ 23827 23660
+ 23678 23680
+ 23829 1
+ 23678 23712
= 23830 23831
spec 23769 23659 23770
spec 23832 23660 23833
* 23658 18864
* 17 18864
+ 23835 23836
* 23678 18921
* 127 18921
+ 23838 23839
= 23840 1
+ 23827 23836
+ 23829 23839
= 23843 23830
= 23839 1
+ 11475 1100
+ 11477 13096
= 23847 23727
refl 23846
law 23849
subst 23848 11475 17 11483 23850
spec 11495 127 11496
subst 23845 23846 23660 23851 23852
refl 23842
law 23854
subst 23844 23836 23660 23853 23855
+ 1 23839
= 23840 23857
= 23838 1
* 23658 51
* 23658 127
+ 23860 23861
* 23678 51
* 23678 142
+ 23863 23864
= 23865 1
+ 23658 23861
+ 23678 23864
= 23868 23705
= 23864 1
* 1100 127
* 1 23871
* 13096 142
* 5 23873
= 23874 59
* 13096 1
* 127 847
= 23876 23877
spec 11110 127 11111
spec 23878 127 23879
refl 23872
law 23881
subst 23875 23871 16344 23880 23882
* 23678 1
* 5 23876
= 23884 23885
spec 85 1100 11091
spec 23886 127 23887
subst 23870 23872 23659 23883 23888
refl 23867
law 23890
subst 23869 23861 23659 23889 23891
+ 1 23864
= 23865 23893
spec 53 23658 2416
refl 23862
law 23896
subst 23894 23860 23658 23895 23897
subst 23866 23867 23827 23892 23898
* 23678 445
+ 23863 23884
= 23900 23901
* 23764 8
* 23764 5
* 23764 1
+ 23904 23905
= 23903 23906
all 23907
spec 74 23658 2416
spec 23908 51 23909
spec 23902 127 23910
subst 23859 23862 23827 23899 23911
refl 23837
law 23913
subst 23858 23835 23827 23912 23914
subst 23841 23842 23828 23856 23915
* 23804 1
+ 23884 703
= 23917 23918
* 23765 1
+ 23905 59
= 23920 23921
all 23922
spec 80 23658 2416
spec 23923 17 23924
spec 23919 18864 23925
subst 23826 23837 23828 23916 23926
subst 23826 23828 23673 23834 23927
refl 23823
law 23929
subst 23825 23817 23673 23928 23930
+ 1 23820
= 23821 23932
= 23819 1
* 64 127
+ 18106 23935
* 16123 142
+ 18109 23937
= 23938 1
+ 64 23935
+ 16123 23937
= 23941 16263
spec 17099 127 17100
refl 23940
law 23944
subst 23942 23935 11124 23943 23945
+ 1 23937
= 23938 23947
refl 23936
law 23949
subst 23948 18106 64 18193 23950
subst 23939 23940 23808 23946 23951
spec 18200 127 18201
subst 23934 23936 23808 23952 23953
refl 23818
law 23955
subst 23933 23816 23808 23954 23956
subst 23822 23823 23809 23931 23957
* 23805 1
+ 17097 23917
= 23959 23960
spec 18220 23801 18221
spec 23961 18864 23962
subst 23807 23818 23809 23958 23963
subst 23807 23809 23675 23815 23964
* 23802 276
* 23805 253
= 23967 23959
= 253 1
spec 23438 51 23439
= 1 18932
= 18932 1
= 23227 208
add0 127
law 23974
refl 18900
law 23976
subst 23973 18628 127 23975 23977
addS 127 0
law 23979
subst 23972 18900 276 23978 23980
refl 18896
law 23982
subst 23971 18896 276 23981 23983
subst 23969 18896 18864 23970 23984
refl 23966
law 23986
subst 23968 276 18864 23985 23987
* 1 253
= 23668 23989
= 23667 1
+ 64 23658
+ 23992 17
+ 16123 23678
+ 23994 1
+ 16123 23705
= 23995 23996
spec 17729 23658 17730
spec 23997 17 23998
= 23667 18892
= 23666 1
* 1 23715
* 5 25
+ 16123 59
= 24003 24004
spec 73 5 7208
spec 24005 1100 24006
= 23666 59
= 947 1
= 947 42
spec 18802 17 18803
refl 1610
law 24012
subst 24010 914 1100 24011 24013
subst 24009 17726 23715 23730 24014
refl 1613
law 24016
subst 24008 1610 23715 24015 24017
subst 24001 24002 23992 24007 24018
refl 1614
law 24020
subst 24000 1613 23992 24019 24021
subst 23991 23993 23802 23999 24022
refl 1615
law 24024
subst 23990 1614 23802 24023 24025
subst 23800 23966 23803 23988 24026
subst 23800 23803 23675 23965 24027
refl 1616
law 24029
subst 23799 1615 23675 24028 24030
subst 23671 23676 23665 23798 24031
subst 23670 1616 23665 24032 24030
+ 23659 23715
+ 23658 24034
+ 11124 24035
+ 64 24036
+ 17 24037
+ 17 13096
+ 23680 24039
+ 23678 24040
+ 23677 24041
+ 16123 24042
+ 127 24043
= 24044 1
+ 17 24036
+ 64 24046
+ 127 24042
+ 16123 24048
= 24049 16263
= 24048 1
+ 17 24035
+ 11124 24052
+ 127 24041
+ 23677 24054
= 24055 23698
= 24054 1
+ 17 24034
+ 23658 24058
+ 127 24040
+ 23678 24060
= 24061 23705
= 24060 1
+ 23659 23716
+ 127 24039
+ 23680 24065
= 24066 23712
refl 24064
law 24068
subst 24067 23716 23661 23721 24069
+ 127 23712
+ 23680 128
= 24071 24072
spec 18928 23659 18929
spec 24073 23715 24074
subst 24063 24064 23662 24070 24075
refl 24059
law 24077
subst 24062 24058 23662 24076 24078
+ 127 23705
+ 23678 128
= 24080 24081
spec 18928 23658 18929
spec 24082 24034 24083
subst 24057 24059 23663 24079 24084
refl 24053
law 24086
subst 24056 24052 23663 24085 24087
+ 127 23698
+ 23677 128
= 24089 24090
spec 18928 11124 18929
spec 24091 24035 24092
subst 24051 24053 23664 24088 24093
refl 24047
law 24095
subst 24050 24046 23664 24094 24096
+ 127 16263
+ 16123 128
= 24098 24099
spec 18928 64 18929
spec 24100 24036 24101
subst 24045 24047 23665 24097 24102
= 23656 128
= 23655 1
+ 1 649
+ 51 24106
* 24107 23715
+ 5 18795
+ 51 24109
* 24110 24039
= 24111 1
+ 11124 23827
+ 64 24113
+ 23715 24114
+ 23677 23829
+ 16123 24116
+ 24039 24117
= 24118 1
+ 23659 1100
+ 23658 24120
+ 11124 24121
+ 64 24122
+ 5 24123
+ 23680 13096
+ 23678 24125
+ 23677 24126
+ 16123 24127
+ 17 24128
= 24129 1
+ 5 24122
+ 64 24131
+ 17 24127
+ 16123 24133
= 24134 16263
= 24133 1
+ 5 24121
+ 11124 24137
+ 17 24126
+ 23677 24139
= 24140 23698
= 24139 1
+ 5 24120
+ 23658 24143
+ 17 24125
+ 23678 24145
= 24146 23705
+ 17 23712
+ 23680 25
= 24148 24149
spec 15836 23659 15837
spec 24150 1100 24151
refl 24144
law 24153
subst 24147 24143 24034 24152 24154
+ 17 23705
+ 23678 25
= 24156 24157
spec 15836 23658 15837
spec 24158 24120 24159
subst 24142 24144 24035 24155 24160
refl 24138
law 24162
subst 24141 24137 24035 24161 24163
+ 17 23698
+ 23677 25
= 24165 24166
spec 15836 11124 15837
spec 24167 24121 24168
subst 24136 24138 24036 24164 24169
refl 24132
law 24171
subst 24135 24131 24036 24170 24172
+ 17 16263
+ 16123 25
= 24174 24175
spec 15836 64 15837
spec 24176 24122 24177
subst 24130 24132 24037 24173 24178
+ 1100 24114
+ 5 24180
+ 13096 24117
+ 17 24182
= 24183 25
= 24182 1
+ 1100 24113
+ 64 24186
+ 13096 24116
+ 16123 24188
= 24189 16263
= 24188 1
+ 1100 23827
+ 11124 24192
+ 13096 23829
+ 23677 24194
= 24195 23698
= 24194 1
+ 1100 23659
+ 23658 24198
+ 13096 23680
+ 23678 24200
= 24201 23705
spec 23728 23659 23729
refl 24199
law 24204
subst 24202 24198 24120 24203 24205
+ 13096 23705
+ 23678 23726
= 24207 24208
+ 22908 8
+ 22908 1
+ 5 24211
= 24210 24212
all 24213
spec 34 1100 2416
spec 24214 23658 24215
spec 24209 23659 24216
subst 24197 24199 24121 24206 24217
refl 24193
law 24219
subst 24196 24192 24121 24218 24220
+ 13096 23698
+ 23677 23726
= 24222 24223
spec 24214 11124 24215
spec 24224 23827 24225
subst 24191 24193 24122 24221 24226
refl 24187
law 24228
subst 24190 24186 24122 24227 24229
+ 13096 16263
+ 16123 23726
= 24231 24232
spec 24214 64 24215
spec 24233 24113 24234
subst 24185 24187 24123 24230 24235
refl 24181
law 24237
subst 24184 24180 24123 24236 24238
+ 24039 1
+ 17 23726
= 24240 24241
spec 15853 1100 15854
spec 24242 24114 24243
subst 24119 24181 24124 24239 24244
subst 24119 24124 24037 24179 24245
* 51 23715
* 24106 23715
+ 24247 24248
* 51 24039
* 24109 24039
+ 24250 24251
= 24252 1
+ 23715 24248
+ 24039 24251
= 24255 24240
= 24251 1
+ 11124 23659
+ 23992 24258
+ 23677 23680
+ 23994 24260
= 24261 1
+ 23658 24258
+ 64 24263
+ 23678 24260
+ 16123 24265
= 24266 16263
+ 23678 23698
+ 23677 23705
= 24268 24269
+ 23764 1
+ 5 24271
= 23767 24272
all 24273
spec 34 23658 2416
spec 24274 11124 24275
spec 24270 23659 24276
refl 24264
law 24278
subst 24267 24263 24113 24277 24279
spec 23997 24258 23998
subst 24262 24264 24114 24280 24281
* 649 23715
+ 24002 24283
* 5 24039
* 18795 24039
+ 24285 24286
= 24287 1
+ 23992 24283
+ 23994 24286
= 24290 23995
= 24286 1
* 649 5
* 649 1100
+ 24293 24294
* 18795 17
* 18795 13096
+ 24296 24297
= 24298 1
+ 11124 24294
+ 23677 24297
= 24301 23698
= 24297 1
* 127 1100
* 1 24304
* 142 13096
* 5 24306
= 24307 59
= 24306 1
* 914 127
* 946 142
= 24311 13754
refl 24310
law 24313
subst 24312 914 1100 24011 24314
= 1 24311
* 946 1
* 142 703
= 24317 24318
spec 18812 17 18813
spec 24319 127 24320
subst 24316 24310 24304 24321 24314
subst 24309 24310 23871 24315 24322
subst 24309 23871 16344 23880 24323
refl 24305
law 24325
subst 24308 24304 16344 24324 24326
spec 18798 1100 18799
subst 24303 24305 23659 24327 24328
refl 24300
law 24330
subst 24302 24294 23659 24329 24331
+ 1 24297
= 24298 24333
= 24296 1
* 1 163
* 5 161
= 24337 59
spec 18802 5 18803
refl 24336
law 24340
subst 24338 163 10114 24339 24341
spec 18798 5 18799
subst 24335 24336 11124 24342 24343
refl 24295
law 24345
subst 24334 24293 11124 24344 24346
subst 24299 24300 24258 24332 24347
* 18795 25
+ 24296 18796
= 24349 24350
* 1090 8
* 1090 5
* 1090 1
+ 24353 24354
= 24352 24355
all 24356
spec 74 649 2416
spec 24357 5 24358
spec 24351 1100 24359
subst 24292 24295 24258 24348 24360
refl 24289
law 24362
subst 24291 24283 24258 24361 24363
+ 1 24286
= 24287 24365
refl 24284
law 24367
subst 24366 24002 23992 24007 24368
subst 24288 24289 24259 24364 24369
* 24109 1
+ 59 18796
= 24371 24372
spec 79 649 7224
spec 24373 23715 24374
subst 24257 24284 24259 24370 24375
subst 24257 24259 24114 24282 24376
refl 24254
law 24378
subst 24256 24248 24114 24377 24379
+ 1 24251
= 24252 24381
= 24250 1
* 51 1100
+ 373 24384
* 51 13096
+ 11343 24386
= 24387 1
+ 5 24384
+ 17 24386
= 24390 25
spec 56 1100 2416
refl 24389
law 24393
subst 24391 24384 1100 24392 24394
+ 1 24386
= 24387 24396
refl 24385
law 24398
subst 24397 373 5 15929 24399
subst 24388 24389 23715 24395 24400
* 51 25
+ 11343 55
= 24402 24403
spec 6972 5 6973
spec 24404 1100 24405
subst 24383 24385 23715 24401 24406
refl 24249
law 24408
subst 24382 24247 23715 24407 24409
subst 24253 24254 24115 24380 24410
* 24110 1
+ 55 24371
= 24412 24413
spec 7043 24106 7044
spec 24414 23715 24415
subst 24112 24249 24115 24411 24416
subst 24112 24115 24037 24246 24417
* 24107 1610
* 24110 947
= 24420 24412
refl 24419
law 24422
subst 24421 1610 23715 24015 24423
* 1 947
= 23655 24425
= 1729 1
+ 24106 51
+ 24109 51
= 24429 1
+ 51 649
+ 1 24431
spec 2792 649 2794
+ 649 51
+ 1 24434
+ 18795 51
+ 5 24436
= 24437 8
+ 18795 1
+ 1 18795
= 24439 24440
spec 15 649 2416
spec 24441 51 24442
refl 24435
law 24444
subst 24438 24434 24431 24443 24445
+ 24109 1
+ 5 24439
= 24447 24448
spec 22 649 3706
spec 24449 51 24450
subst 24430 24435 24432 24446 24451
subst 24430 24432 24107 24433 24452
s 24106
= 1 24429
+ 24106 0
s 24456
+ 24109 0
s 24458
= 24459 208
add0 24106
law 24461
refl 24457
law 24463
subst 24460 24456 24106 24462 24464
addS 24106 0
law 24466
subst 24430 24457 24454 24465 24467
refl 24428
law 24469
subst 24455 24428 24454 24468 24470
= 1729 208
= 261 1
* 18864 1
* 18921 5
= 24475 1
+ 55 703
+ 373 845
= 24478 1
+ 1 703
+ 5 845
= 24481 8
refl 24480
law 24483
subst 24482 703 649 18804 24484
+ 1 845
= 24478 24486
refl 24477
law 24488
subst 24487 55 1 6982 24489
subst 24479 24480 24106 24485 24490
* 18921 1
+ 55 847
= 24492 24493
spec 7043 127 7044
spec 24494 1 24495
subst 24476 24477 24106 24491 24496
= 261 64
refl 281
law 24499
subst 24498 276 18864 23985 24500
subst 24473 24474 24106 24497 24501
refl 1609
law 24503
subst 24472 281 24106 24502 24504
subst 24427 24454 24428 24471 24505
subst 24427 24428 24107 24453 24506
refl 1611
law 24508
subst 24426 1609 24107 24507 24509
subst 24105 24419 24108 24424 24510
subst 24105 24108 24037 24418 24511
refl 1612
law 24513
subst 24104 1611 24037 24512 24514
subst 23657 24038 23665 24103 24515
subst 23657 23665 1616 24033 24516
gen 24517
gen 24518
gen 24519
gen 24520
mp 1621 23654 24521
intro 24522
imp 681 22421
all 24524
imp 24525 89
all 24526
imp 24527 89
imp 219 24528
all 24529
spec 24529 1 2416
spec 107 1 2416
mp 107 24531 24532
intro 24533
imp 293 22421
all 24535
imp 24536 89
all 24537
imp 24538 89
imp 249 24539
imp 24529 24540
all 24541
= 7 0
imp 24543 89
all 24544
imp 24545 89
imp 24546 1599
all 24547
imp 24548 89
all 24549
imp 24550 89
imp 112 24551
ind 24529
* 6 127
s 24554
* 24555 1
* 309 0
s 24557
= 24556 24558
imp 24559 89
all 24560
imp 24561 89
imp 24546 24562
all 24563
spec 24549 0 2416
spec 196 1 2416
imp 112 201
imp 391 24567
= 416 17
imp 24569 89
all 24570
imp 24571 89
imp 123 20406
imp 24572 24573
all 24574
spec 140 208 2416
spec 24575 0 24576
spec 24568 1 24577
mp 24546 24578 2416
spec 112 1 2416
mp 112 24579 24580
mp 195 24566 24581
intro 24582
dne 24583
intro 24584
gen 24585
mp 24564 24565 24586
intro 24587
intro 24588
mp 24552 24553 24589
spec 22362 5 22363
mp 117 24591 22365
mp 249 24592 2416
mp 219 2416 24593
= 7 253
imp 24595 89
all 24596
imp 24597 89
* 21855 17
s 24599
= 22431 24600
imp 24601 89
all 24602
imp 24603 89
imp 24598 24604
all 24605
imp 24606 89
all 24607
imp 24608 89
* 1559 5
= 24610 22648
imp 24611 89
all 24612
imp 24613 89
imp 24614 89
all 24615
= 128 127
imp 24617 89
all 24618
imp 24619 89
* 1653 5
= 24621 22660
imp 24622 89
all 24623
imp 24624 89
imp 24625 89
all 24626
imp 24627 89
imp 913 24628
imp 22586 24629
imp 21853 24630
imp 1303 24631
imp 19679 21903
imp 449 24633
all 24634
* 1748 5
s 22686
= 24636 24637
imp 24638 89
all 24639
imp 24640 89
imp 24641 89
all 24642
imp 24643 89
imp 249 24644
imp 21980 24645
imp 24635 24646
imp 21899 24647
all 24648
= 445 550
imp 24650 89
all 24651
imp 24652 89
= 59 602
imp 24654 89
all 24655
imp 24656 89
imp 1551 24657
imp 449 24658
all 24659
* 1780 5
* 21124 1
s 24662
= 24661 24663
imp 24664 89
all 24665
imp 24666 89
imp 24667 89
all 24668
imp 24669 89
imp 249 24670
imp 1039 24671
imp 24660 24672
imp 24653 24673
all 24674
all 24675
spec 1575 127 2416
spec 24676 17 24677
spec 24649 17 24678
spec 24632 5 24679
mp 1005 24680 2416
mp 1554 24681 2416
spec 107 17 2416
mp 24620 24682 24683
mp 1263 24684 2416
= 7 256
imp 24686 89
all 24687
imp 24688 89
* 22791 17
s 24690
= 22823 24691
imp 24692 89
all 24693
imp 24694 89
imp 24689 24695
all 24696
imp 24697 89
all 24698
imp 24699 89
* 22115 1
* 22146 17
s 24702
= 24701 24703
imp 24704 89
all 24705
imp 24706 89
imp 19952 24707
all 24708
imp 24709 89
all 24710
imp 24711 89
* 142 24691
+ 24713 17
* 22791 24714
s 24715
= 22823 24716
imp 24717 89
all 24718
imp 24719 89
imp 24689 24720
all 24721
* 17 22648
+ 24723 1
spec 24710 24724 2416
* 1780 1
= 24726 5
imp 24727 89
all 24728
imp 24729 89
s 22900
* 22485 24731
* 127 24731
+ 24733 5
* 21855 24734
s 24735
= 1 24716
* 22791 1
s 24738
* 142 24739
+ 24740 1
* 22791 24741
s 24742
* 22793 24739
= 24743 24744
* 22146 1
s 24746
* 5 24747
+ 24748 1
* 22146 24749
s 24750
* 22146 5
s 24752
* 24753 24747
= 24751 24754
all 24755
spec 1586 21855 2416
spec 24756 127 24757
spec 24745 5 24758
refl 24736
law 24760
subst 24737 24736 24732 24759 24761
imp 2540 89
* 22793 24691
= 22823 24764
imp 24765 89
all 24766
imp 24767 89
* 22146 255
s 24769
= 24726 24770
imp 24771 89
all 24772
imp 24773 89
* 24770 5
= 24726 24775
imp 24776 89
all 24777
imp 24778 89
imp 24774 24779
= 22743 17
imp 24781 89
all 24782
imp 24783 89
= 22743 69
imp 24785 89
all 24786
imp 24787 89
imp 24784 24788
all 24789
* 208 392
s 24791
spec 1141 24792 2416
spec 24790 22485 24793
spec 24780 24731 24794
= 24701 24770
imp 24796 89
all 24797
imp 24798 89
imp 22820 24799
spec 24800 1 2416
spec 225 1 2416
spec 224 142 24802
spec 746 1 2416
spec 745 142 24804
mp 24689 24805 2416
mp 19671 24803 24806
mp 24763 24807 2416
mp 955 24801 24808
mp 22827 24795 24809
mp 24768 2416 24810
intro 24811
* 22146 127
s 24813
* 24770 24814
= 24701 24815
imp 24816 89
all 24817
imp 24818 89
subst 1160 1 142 2416 14642
* 545 602
s 24821
* 24822 1
= 24823 5
imp 24824 89
all 24825
imp 24826 89
* 24731 22485
= 1 24764
* 22793 1
* 1 22793
= 24830 24831
spec 66 22485 2416
spec 24832 24731 24833
refl 24732
law 24835
subst 24829 24732 24828 24834 24836
* 21094 1
= 24838 24691
imp 24839 89
all 24840
imp 24841 89
= 24823 24814
imp 24843 89
all 24844
imp 24845 89
* 24814 5
= 24823 24847
imp 24848 89
all 24849
imp 24850 89
imp 24846 24851
* 2229 1785
s 24853
* 24854 1
= 24855 17
imp 24856 89
all 24857
imp 24858 89
= 24855 69
imp 24860 89
all 24861
imp 24862 89
imp 24859 24863
all 24864
spec 1141 21065 2416
spec 24865 24731 24866
spec 24852 22485 24867
* 21065 17
= 24869 24731
spec 24840 17 2416
mp 24870 24871 2416
intro 24872
mp 24842 24868 24873
subst 24827 24828 24732 24837 24874
subst 24819 142 1 24820 24875
mp 24768 2416 24876
intro 24877
mp 24763 24812 24878
intro 24879
dne 24880
subst 24730 24732 24736 24762 24881
intro 24882
gen 24883
mp 24722 24725 24884
intro 24885
mp 24712 2416 24886
intro 24887
gen 24888
mp 24613 2416 24889
intro 24890
dne 24891
mp 24700 2416 24892
intro 24893
gen 24894
mp 24616 24685 24895
intro 24896
dne 24897
mp 24609 2416 24898
intro 24899
gen 24900
mp 24527 24594 24901
intro 24902
dne 24903
intro 24904
intro 24905
gen 24906
mp 24542 24590 24907
mp 24530 24534 24908
intro 24909
intro 24910
gen 24911
gen 24912
mp 1608 24523 24913
intro 24914
s 163
* 17 24916
+ 24917 5
* 127 24918
s 24919
= 24920 1
* 1 16146
+ 10061 16123
+ 24922 24923
+ 51 24924
s 914
* 24926 24916
= 1 24927
= 24927 1
+ 51 16123
+ 51 10061
* 24930 24931
+ 51 1100
+ 51 10114
* 24933 24934
= 24935 1
+ 24922 16123
+ 24931 24937
* 5 16344
+ 24939 1100
+ 24934 24940
= 24941 1
+ 10061 24937
+ 51 24943
+ 10114 24940
+ 51 24945
= 24946 445
+ 24939 1
+ 10114 24948
+ 24939 10254
= 24949 24950
spec 10261 24922 10262
spec 24951 16123 24952
refl 24944
law 24954
subst 24947 24943 24924 24953 24955
+ 24934 1
+ 51 10254
= 24957 24958
spec 3740 10061 3741
spec 24959 24937 24960
subst 24942 24944 24925 24956 24961
* 51 24931
* 16123 24931
+ 24963 24964
* 51 24934
* 1100 24934
+ 24966 24967
= 24968 1
+ 24931 24964
+ 24934 24967
= 24971 24957
= 24967 1
+ 16123 24922
+ 1 1100
= 16267 24975
spec 15 16123 2416
spec 24976 24922 24977
* 16123 10061
+ 18109 24979
* 1100 51
* 1100 10114
+ 24981 24982
= 24983 1
+ 16123 24979
+ 1100 24982
= 24986 16267
= 24982 1
* 5 10059
* 17 10137
= 24990 1
* 64 3234
spec 17099 3234 17100
* 59 3234
* 69 2314
* 1 2314
= 24995 24996
refl 24994
law 24998
subst 24997 59 64 17107 24999
= 1 24995
spec 84 3234 17114
subst 25001 24994 24989 25002 24999
subst 24991 24994 24992 25000 25003
subst 24991 24992 24922 24993 25004
* 5 11081
* 17 11083
= 25007 70
refl 25006
law 25009
subst 25008 11081 10059 11116 25010
* 17 703
= 18158 25012
spec 17112 17 17113
spec 25013 10061 25014
subst 24988 25006 24989 25011 25015
subst 24988 24989 24922 25005 25016
refl 24985
law 25018
subst 24987 24979 24922 25017 25019
+ 1 24982
= 24983 25021
spec 53 16123 2416
refl 24980
law 25024
subst 25022 18109 16123 25023 25025
subst 24984 24985 24974 25020 25026
* 1100 445
+ 24981 18158
= 25028 25029
* 13096 8
* 13096 5
+ 25032 23876
= 25031 25033
all 25034
spec 74 16123 2416
spec 25035 51 25036
spec 25030 10061 25037
subst 24973 24980 24974 25027 25038
subst 24973 24974 24937 24978 25039
refl 24970
law 25041
subst 24972 24964 24937 25040 25042
+ 1 24967
= 24968 25044
= 24966 1
+ 6911 12341
+ 6911 12344
= 25048 1
+ 51 12341
+ 51 12344
= 25051 445
refl 25050
law 25053
subst 25052 12341 10061 12367 25054
= 25048 12371
refl 25047
law 25057
subst 25056 6911 51 7017 25058
subst 25049 25050 24931 25055 25059
spec 7024 10061 7025
subst 25046 25047 24931 25060 25061
refl 24965
law 25063
subst 25045 24963 24931 25062 25064
subst 24969 24970 24938 25043 25065
* 24933 1
+ 55 18158
= 25067 25068
spec 7043 16123 7044
spec 25069 24931 25070
subst 24936 24965 24938 25066 25071
subst 24936 24938 24925 24962 25072
* 24930 1577
* 24933 24916
= 25075 25067
= 24916 1
+ 10061 51
spec 11055 51 11056
s 10061
+ 10114 51
= 1 25081
= 25081 1
+ 10061 0
s 25084
+ 10114 0
s 25086
= 25087 208
add0 10061
law 25089
refl 25085
law 25091
subst 25088 25084 10061 25090 25092
addS 10061 0
law 25094
subst 25083 25085 25080 25093 25095
refl 25078
law 25097
subst 25082 25078 25080 25096 25098
= 24916 208
refl 1577
law 25101
subst 25100 70 10061 11099 25102
subst 25077 25080 25078 25099 25103
subst 25077 25078 24931 25079 25104
refl 25074
law 25106
subst 25076 1577 24931 25105 25107
* 1 24916
= 24927 25109
= 24926 1
+ 16123 51
spec 24976 51 24977
s 16123
+ 1100 51
= 1 25115
= 25115 1
+ 16123 0
s 25118
+ 1100 0
s 25120
= 25121 208
add0 16123
law 25123
refl 25119
law 25125
subst 25122 25118 16123 25124 25126
addS 16123 0
law 25128
subst 25117 25119 25114 25127 25129
refl 25112
law 25131
subst 25116 25112 25114 25130 25132
= 24926 208
spec 11097 5 11098
refl 1582
law 25136
subst 25134 69 16123 25135 25137
subst 25111 25114 25112 25133 25138
subst 25111 25112 24930 25113 25139
refl 1583
law 25141
subst 25110 1582 24930 25140 25142
subst 24929 25074 24932 25108 25143
subst 24929 24932 24925 25073 25144
subst 24928 1583 24925 25145 25142
+ 24924 51
+ 10114 1100
+ 24939 25148
+ 25149 51
= 25150 1
+ 51 24923
+ 24922 25152
+ 24939 445
+ 51 24948
= 25154 25155
* 17 23679
+ 25157 8
+ 25157 1
+ 5 25159
= 25158 25160
all 25161
spec 34 24922 2416
spec 25162 51 25163
spec 25156 24923 25164
+ 24923 51
+ 24922 25166
+ 25148 51
+ 24939 25168
= 25169 24948
= 25168 1
+ 10061 24930
+ 10114 445
= 25173 24958
spec 10261 51 10262
spec 25174 16123 25175
+ 10061 25112
+ 10114 25115
= 25178 10254
refl 25177
law 25180
subst 25179 25112 24930 25113 25181
+ 25148 1
+ 10114 16267
= 25183 25184
spec 11797 16123 11798
spec 25185 51 25186
subst 25171 25177 25172 25182 25187
subst 25171 25172 25152 25176 25188
refl 25167
law 25190
subst 25170 25166 25152 25189 25191
+ 25149 1
+ 24939 25183
= 25193 25194
+ 25157 5
+ 25196 1
= 25197 25158
all 25198
spec 23 24922 2416
spec 25199 24923 25200
spec 25195 51 25201
subst 25151 25167 25153 25192 25202
subst 25151 25153 24925 25165 25203
s 24924
= 1 25150
+ 24924 0
s 25207
+ 25149 0
s 25209
= 25210 208
add0 24924
law 25212
refl 25208
law 25214
subst 25211 25207 24924 25213 25215
addS 24924 0
law 25217
subst 25151 25208 25205 25216 25218
refl 25147
law 25220
subst 25206 25147 25205 25219 25221
= 24920 208
= 24919 1
+ 17126 5
+ 1 25225
* 17 25226
* 5 1100
+ 25228 17
+ 5 25229
* 127 25230
= 25231 1
* 17 25225
+ 70 25233
* 127 25229
+ 163 25235
= 25236 1
+ 10061 25233
+ 10114 25235
= 25239 10254
= 25235 1
* 17 17126
+ 25242 69
* 127 25228
+ 25244 914
= 25245 1
+ 24922 69
+ 24939 914
= 25248 24948
refl 25247
law 25250
subst 25249 69 16123 25135 25251
+ 1 914
= 25245 25253
= 25244 1
* 1 17092
* 5 24304
= 25257 59
= 24304 1
* 16123 17
spec 25013 17 25014
= 24310 649
refl 17103
law 25263
subst 25262 69 16123 25135 25264
= 1 24310
* 127 70
= 1054 25267
spec 11110 5 11111
spec 25268 17 25269
subst 25266 17103 17092 25270 25264
subst 25259 17103 25260 25265 25271
subst 25259 25260 16146 25261 25272
refl 25256
law 25274
subst 25258 17092 16146 25273 25275
* 10061 16123
spec 11090 16123 11092
* 70 16123
* 163 1100
= 25280 23658
refl 25279
law 25282
subst 25281 70 10061 11099 25283
= 1 25280
spec 11106 16123 11112
subst 25285 25279 25242 25286 25283
subst 25255 25279 25277 25284 25287
subst 25255 25277 25256 25278 25288
subst 25255 25256 24922 25276 25289
refl 25243
law 25291
subst 25254 25242 24922 25290 25292
subst 25246 25247 24937 25252 25293
+ 25228 1
* 127 25295
+ 25244 703
= 25296 25297
spec 11151 17126 11152
spec 25298 5 25299
subst 25241 25243 24937 25294 25300
refl 25238
law 25302
subst 25240 25233 24937 25301 25303
+ 1 25235
= 25236 25305
refl 25234
law 25307
subst 25306 70 10061 11099 25308
subst 25237 25238 24943 25304 25309
spec 11167 25225 11168
subst 25232 25234 24943 25310 25311
subst 25232 24943 24924 24953 25312
= 24919 703
= 24918 1
+ 25225 1
+ 25229 5
= 25317 1
+ 17126 13
+ 25228 8
+ 5 25295
= 25320 25321
* 17 13096
+ 25323 8
+ 25323 1
+ 5 25325
= 25324 25326
all 25327
spec 34 17126 2416
spec 25328 1 25329
spec 25322 5 25330
+ 17126 8
+ 25228 18
= 25333 25295
refl 25332
law 25335
subst 25334 8 13 23254 25336
+ 25229 1
+ 25228 25
= 25338 25339
+ 25323 5
+ 25341 1
= 25342 25324
all 25343
spec 23 17126 2416
spec 25344 5 25345
spec 25340 1 25346
subst 25318 25332 25319 25337 25347
subst 25318 25319 25226 25331 25348
= 24918 13
= 24917 1
* 5 24931
* 17 24934
= 25353 1
+ 5 17126
spec 15843 17126 15844
* 5 10061
+ 7197 25357
* 17 10114
+ 11475 25359
= 25360 1
+ 5 25357
+ 17 25359
= 25363 25
= 25359 1
* 64 17
spec 17099 17 17100
* 59 17
* 69 127
= 25369 649
refl 25368
law 25371
subst 25370 59 64 17107 25372
= 1 25369
spec 84 17 17114
subst 25374 25368 25357 25375 25372
subst 25365 25368 25366 25373 25376
subst 25365 25366 17126 25367 25377
refl 25362
law 25379
subst 25364 25357 17126 25378 25380
+ 1 25359
= 25360 25382
refl 25358
law 25384
subst 25383 7197 5 12829 25385
subst 25361 25362 25355 25381 25386
spec 12841 10061 12844
subst 25354 25358 25355 25387 25388
subst 25354 25355 25225 25356 25389
= 24917 70
refl 1578
law 25392
subst 25391 1577 24931 25105 25393
subst 25351 25352 25225 25390 25394
refl 1579
law 25396
subst 25350 1578 25225 25395 25397
subst 25315 25316 25226 25349 25398
refl 1580
law 25400
subst 25314 1579 25226 25399 25401
subst 25224 25227 24924 25313 25402
refl 1581
law 25404
subst 25223 1580 24924 25403 25405
subst 24921 25205 25147 25222 25406
subst 24921 25147 24925 25204 25407
subst 24921 24925 1583 25146 25408
gen 25409
gen 25410
gen 25411
mp 1587 24915 25412
intro 25413
* 20421 5
* 21065 1
s 25416
= 25415 25417
imp 25418 89
all 25419
imp 25420 89
imp 25421 89
all 25422
imp 25423 89
= 58 255
imp 25425 89
all 25426
spec 21852 208 2416
spec 520 1 2416
mp 520 25428 25429
= 128 142
imp 25431 89
all 25432
imp 25433 89
imp 1699 201
imp 1009 25435
spec 24575 17 24576
spec 25436 127 25437
+ 208 5
= 25439 17
spec 679 5 2416
+ 6 17
= 25442 1
+ 51 13
+ 183 5
= 1 25445
= 25445 1
+ 18862 5
= 25448 1
+ 51 18
= 25450 445
refl 2791
law 25452
subst 25451 8 13 23254 25453
+ 18862 1
= 25455 15831
spec 3740 5 3741
spec 25456 1 25457
subst 25449 2791 25444 25454 25458
= 25445 13
= 183 1
= 1 15840
= 15840 1
+ 5 0
s 25464
= 18899 208
add0 5
law 25467
refl 25465
law 25469
subst 25466 25464 5 25468 25470
addS 5 0
law 25472
subst 25463 25465 6 25471 25473
refl 2531
law 25475
subst 25462 2531 6 25474 25476
subst 25461 2531 3737 15845 25477
refl 7
law 25479
subst 25460 6 3737 25478 25480
subst 25447 3738 25444 25459 25481
subst 25446 7 25444 25482 25480
+ 445 5
spec 3739 5 7156
= 25442 42
= 6 1
= 1 2531
= 2531 1
+ 1 0
s 25490
= 25465 208
add0 1
law 25493
refl 25491
law 25495
subst 25492 25490 1 25494 25496
addS 1 0
law 25498
subst 25489 25491 208 25497 25499
refl 2525
law 25501
subst 25488 2525 208 25500 25502
subst 25487 2525 445 7266 25503
refl 25439
law 25505
subst 25486 208 445 25504 25506
subst 25443 25484 25444 25485 25507
subst 25443 25444 7 25483 25508
subst 25443 7 17 2416 25509
mp 25440 25441 25510
intro 25511
mp 681 25438 25512
mp 25434 25513 2416
mp 913 25430 25514
* 22001 5
s 24838
= 25516 25517
imp 25518 89
all 25519
imp 25520 89
imp 25521 89
all 25522
imp 25523 89
* 20421 1
* 20420 20420
* 20420 25526
s 25527
= 25525 25528
imp 25529 89
all 25530
= 445 20420
imp 25532 89
all 25533
imp 25534 89
spec 1539 1555 2416
= 445 261
imp 25537 89
all 25538
imp 25539 89
imp 449 25540
imp 22594 25541
spec 1512 183 2416
spec 25542 255 25543
mp 22590 25544 22625
mp 21899 25545 2416
mp 25535 25536 25546
* 256 602
s 25548
* 25549 5
s 24823
= 25550 25551
imp 25552 89
all 25553
imp 25554 89
imp 25555 89
all 25556
imp 25557 89
* 253 17
* 253 22000
* 25559 25560
+ 25561 5
* 22001 25562
= 25563 25517
imp 25564 89
all 25565
imp 25566 89
* 276 20420
* 1908 25568
+ 25569 1
spec 25556 25570 2416
* 20421 25570
* 21065 25569
s 25573
= 25572 25574
spec 25565 25569 2416
= 25563 1
* 20421 25569
+ 25578 25525
* 22001 25561
+ 25580 25516
= 25581 1
+ 25578 25528
* 22000 22000
* 22000 25584
s 25585
+ 25580 25586
= 25587 1
* 1652 25569
s 25589
+ 25578 25590
* 20978 25561
s 25592
+ 25580 25593
= 25594 1
+ 20421 1652
* 25596 25569
s 25597
+ 22001 20978
* 25599 25561
s 25600
* 1 25561
s 25602
= 25601 25603
= 1 21094
= 21094 1
+ 276 183
* 25607 392
s 25608
+ 253 276
* 25610 550
s 25611
= 25612 1
+ 20420 1652
s 25614
= 1 25599
+ 22001 1
+ 22000 1
s 25618
= 25617 25619
spec 11 20420 2416
spec 25620 1652 25621
refl 25596
law 25623
subst 25616 25596 25615 25622 25624
= 25612 208
* 25610 1
+ 264 281
= 25627 25628
+ 256 5
* 25630 1
* 256 1
+ 25632 59
= 25631 25633
all 25634
spec 80 276 2416
spec 25635 183 25636
spec 25629 392 25637
refl 25609
law 25639
subst 25626 25608 25614 25638 25640
subst 25613 25615 25596 25625 25641
s 18691
= 21094 25643
+ 276 17
s 25645
= 1 25610
addS 276 17
law 25648
refl 25607
law 25650
subst 25647 25607 25646 25649 25651
= 256 208
+ 253 127
= 1 25654
refl 25645
law 25656
subst 25655 25645 142 2416 25657
refl 253
law 25659
subst 25653 142 25645 25658 25660
subst 23223 25646 25607 25652 25661
refl 21065
law 25663
subst 25644 253 25607 25662 25664
subst 25606 25609 25596 25642 25665
subst 25605 21065 25596 25666 25664
refl 25598
law 25668
subst 25604 25596 21065 25667 25669
+ 25578 25589
s 25671
+ 25580 25592
s 25673
= 25674 208
= 1 25600
* 25599 1
* 22001 1
* 20978 1
+ 25678 25679
= 25677 25680
+ 25549 5
* 25682 1
* 25549 1
+ 25684 59
= 25683 25685
all 25686
spec 80 20421 2416
spec 25687 1652 25688
spec 25681 25569 25689
refl 25597
law 25691
subst 25676 25597 25671 25690 25692
refl 25672
law 25694
subst 25675 25671 25597 25693 25695
addS 25578 25589
law 25697
subst 25595 25672 25598 25696 25698
subst 25595 25598 25574 25670 25699
+ 25580 208
= 25587 25701
= 1 25592
= 25592 1
* 183 1908
* 392 25568
* 25705 25706
* 550 25560
* 1 25708
= 25709 25585
* 276 25559
= 1 25711
= 25711 1
* 183 5
* 276 25714
* 276 17
* 253 25716
= 25717 264
refl 25715
law 25719
subst 25718 25714 392 2416 25720
+ 25228 10114
+ 16123 25722
+ 5 25723
= 1 25717
= 25717 1
+ 5 16123
* 18864 25727
* 18921 23660
= 25729 1
+ 25727 25722
+ 23660 1
+ 17 16267
= 25732 25733
spec 15853 16123 15854
spec 25734 25722 25735
* 51 25727
* 127 25727
+ 25737 25738
* 51 23660
* 142 23660
+ 25740 25741
= 25742 1
+ 25727 25738
+ 23660 25741
= 25745 25732
= 25741 1
+ 10114 25228
+ 1 1095
= 10258 25749
spec 15 10114 2416
spec 25750 25228 25751
* 127 16123
+ 163 25753
* 142 1100
+ 161 25755
= 25756 1
+ 10114 25753
+ 1095 25755
= 25759 10258
= 25755 1
* 5 914
* 17 946
= 25763 70
refl 25762
law 25765
subst 25764 914 1100 24011 25766
* 10114 17
* 17 847
= 12226 25769
spec 17112 127 17113
spec 25770 17 25771
* 163 17
* 161 127
= 25774 649
refl 25773
law 25776
subst 25775 163 10114 24339 25777
= 1 25774
* 161 1
* 142 70
= 25780 25781
spec 18812 5 18813
spec 25782 17 25783
subst 25779 25773 25753 25784 25777
subst 25761 25773 25768 25778 25785
subst 25761 25768 25762 25772 25786
subst 25761 25762 25228 25767 25787
refl 25758
law 25789
subst 25760 25753 25228 25788 25790
+ 1 25755
= 25756 25792
refl 25754
law 25794
subst 25793 163 10114 24339 25795
subst 25757 25758 25748 25791 25796
* 142 25
+ 161 847
= 25798 25799
spec 13635 5 13636
spec 25800 16123 25801
subst 25747 25754 25748 25797 25802
subst 25747 25748 25722 25752 25803
refl 25744
law 25805
subst 25746 25738 25722 25804 25806
+ 1 25741
= 25742 25808
= 25740 1
+ 373 18276
+ 11343 24384
= 25812 1
+ 5 18276
+ 17 24384
= 25815 25
spec 56 16123 2416
refl 25814
law 25818
subst 25816 18276 16123 25817 25819
+ 1 24384
= 25812 25821
refl 25811
law 25823
subst 25822 373 5 15929 25824
subst 25813 25814 25727 25820 25825
spec 24404 16123 24405
subst 25810 25811 25727 25826 25827
refl 25739
law 25829
subst 25809 25737 25727 25828 25830
subst 25743 25744 25731 25807 25831
spec 24494 25727 24495
subst 25730 25739 25731 25832 25833
subst 25730 25731 25724 25736 25834
* 18864 25714
* 18921 25716
= 25837 24492
= 25716 1
* 18862 5
* 18864 17
= 25841 1
+ 373 69
+ 11343 914
= 25844 1
+ 5 69
+ 17 914
= 25847 25
refl 25846
law 25849
subst 25848 69 16123 25135 25850
= 25844 25253
refl 25843
law 25853
subst 25852 373 5 15929 25854
subst 25845 25846 25727 25851 25855
= 24474 24477
spec 7043 17 7044
spec 25857 5 25858
subst 25842 25843 25727 25856 25859
= 25716 10061
refl 25714
law 25862
subst 25861 183 18862 18911 25863
subst 25839 25840 25727 25860 25864
refl 25836
law 25866
subst 25838 25714 25727 25865 25867
* 1 25716
= 25717 25869
subst 25870 276 18864 23985 25720
subst 25726 25836 25728 25868 25871
subst 25726 25728 25724 25835 25872
subst 25725 25715 25724 25873 25720
+ 5 10114
* 18862 25875
+ 17 1095
* 18864 25877
= 25878 1
+ 16123 25228
+ 25875 25880
+ 1100 25323
+ 25877 25882
= 25883 1
+ 10114 25880
+ 5 25885
+ 1095 25882
+ 17 25887
= 25888 25
= 25887 1
+ 16123 25748
+ 1095 25323
+ 1100 25892
= 25893 16267
refl 25891
law 25895
subst 25894 25748 25722 25752 25896
+ 1095 16267
+ 1100 10258
= 25898 25899
+ 1831 8
+ 1831 1
+ 5 25902
= 25901 25903
all 25904
spec 34 10114 2416
spec 25905 16123 25906
spec 25900 25228 25907
subst 25890 25891 25723 25897 25908
refl 25886
law 25910
subst 25889 25885 25723 25909 25911
+ 25877 1
+ 17 10258
= 25913 25914
spec 15853 10114 15854
spec 25915 25880 25916
subst 25884 25886 25724 25912 25917
* 51 25875
* 17 25875
+ 25919 25920
* 51 25877
* 127 25877
+ 25922 25923
= 25924 1
+ 25875 25920
+ 25877 25923
= 25927 25913
= 25923 1
+ 69 25359
* 127 1095
+ 914 25931
= 25932 1
+ 16123 25359
+ 1100 25931
= 25935 16267
= 25931 1
* 16123 127
spec 25013 127 25014
* 914 142
= 25940 13754
refl 25369
law 25942
subst 25941 69 16123 25135 25943
= 1 25940
spec 25268 127 25269
subst 25945 25369 25359 25946 25943
subst 25937 25369 25938 25944 25947
subst 25937 25938 25228 25939 25948
refl 25934
law 25950
subst 25936 25359 25228 25949 25951
+ 1 25931
= 25932 25953
refl 25930
law 25955
subst 25954 69 16123 25135 25956
subst 25933 25934 25880 25952 25957
* 127 25
+ 914 703
= 25959 25960
spec 11151 5 11152
spec 25961 10114 25962
subst 25929 25930 25880 25958 25963
refl 25926
law 25965
subst 25928 25920 25880 25964 25966
+ 1 25923
= 25924 25968
= 25922 1
+ 373 12344
* 51 1095
+ 11343 25972
= 25973 1
+ 5 12344
+ 17 25972
= 25976 25
spec 56 10114 2416
refl 25975
law 25979
subst 25977 12344 10114 25978 25980
+ 1 25972
= 25973 25982
refl 25971
law 25984
subst 25983 373 5 15929 25985
subst 25974 25975 25875 25981 25986
spec 24404 10114 24405
subst 25970 25971 25875 25987 25988
refl 25921
law 25990
subst 25969 25919 25875 25989 25991
subst 25925 25926 25881 25967 25992
spec 25857 25875 25858
subst 25879 25921 25881 25993 25994
subst 25879 25881 25724 25918 25995
* 18862 1908
* 18864 25559
= 25998 24474
= 25559 1
* 18864 5
* 18921 17
= 26002 1
+ 373 163
+ 11343 161
= 26005 1
+ 5 163
+ 17 161
= 26008 25
refl 26007
law 26010
subst 26009 163 10114 24339 26011
+ 1 161
= 26005 26013
refl 26004
law 26015
subst 26014 373 5 15929 26016
subst 26006 26007 25875 26012 26017
spec 24494 5 24495
subst 26003 26004 25875 26018 26019
= 25559 10061
refl 1908
law 26022
subst 26021 276 18864 23985 26023
subst 26000 26001 25875 26020 26024
refl 25997
law 26026
subst 25999 1908 25875 26025 26027
* 1 25559
= 25711 26029
refl 25705
law 26031
subst 26030 183 18862 18911 26032
subst 25713 25997 25876 26028 26033
subst 25713 25876 25724 25996 26034
subst 25713 25724 25715 25874 26035
subst 25713 25715 20420 25721 26036
subst 25712 25705 20420 26037 26032
* 22000 1
= 26039 25585
= 1 25708
= 25708 1
* 392 276
* 26043 20420
* 550 253
* 26045 22000
* 1 22000
= 26046 26047
* 550 1
= 26049 18691
spec 66 392 2416
spec 26050 276 26051
refl 26044
law 26053
subst 26048 26043 20420 26052 26054
= 1 26046
* 26045 1
* 550 264
= 26057 26058
* 602 5
* 26060 1
* 602 59
= 26061 26062
all 26063
spec 86 392 2416
spec 26064 276 26065
spec 26059 20420 26066
subst 26056 26044 25706 26067 26054
subst 26042 26044 25526 26055 26068
refl 25706
law 26070
subst 26041 25706 25526 26069 26071
refl 25527
law 26073
subst 26040 25526 25706 26072 26074
subst 25710 20420 25705 26038 26075
* 25559 1
* 20978 26077
* 25711 26049
= 26078 26079
* 21024 59
* 602 1
* 261 26082
= 26081 26083
all 26084
* 256 17
* 26086 59
* 622 70
= 26087 26088
all 26089
all 26090
spec 1546 183 2416
spec 26091 392 26092
spec 26085 1908 26093
spec 26080 25568 26094
subst 25704 25707 25527 26076 26095
refl 25589
law 26097
subst 25703 25589 25527 26096 26098
refl 25583
law 26100
subst 25702 25527 25589 26099 26101
subst 25588 25591 25574 25700 26102
+ 25580 1
= 25581 26104
refl 25579
law 26106
subst 26105 25525 25528 2416 26107
subst 25582 25583 25574 26103 26108
+ 25561 1
* 22001 26110
+ 25580 25678
= 26111 26112
* 25549 8
+ 25550 25684
= 26114 26115
all 26116
spec 74 20421 2416
spec 26117 25569 26118
spec 26113 1 26119
subst 25577 25579 25574 26109 26120
mp 25575 25576 26121
intro 26122
mp 25567 25571 26123
intro 26124
mp 25558 2416 26125
intro 26126
gen 26127
mp 25531 25547 26128
intro 26129
dne 26130
mp 25524 2416 26131
intro 26132
gen 26133
mp 25427 25515 26134
intro 26135
dne 26136
mp 25424 2416 26137
intro 26138
gen 26139
mp 248 2416 26140
intro 26141
dne 26142
intro 26143
intro 26144
intro 26145
intro 26146
gen 26147
gen 26148
gen 26149
gen 26150
mp 1576 25414 26151
intro 26152
* 946 69
= 26154 1
* 127 83
* 127 69
* 142 26157
= 26158 1
* 127 17098
* 161 163
= 1 26161
spec 25782 70 25783
refl 1542
law 26164
subst 26162 1542 26160 26163 26165
= 26158 847
= 26157 1
* 17 163
= 1 26169
= 26169 1
= 26169 70
refl 17098
law 26173
subst 26172 70 10061 11099 26174
subst 26171 25357 17126 25378 26175
subst 26170 17098 17126 26176 26174
* 17 64
= 25753 1
* 1 69
= 25762 59
refl 26180
law 26182
subst 26181 69 16123 25135 26183
* 10061 5
spec 11090 5 11092
* 70 5
= 25773 10061
refl 26187
law 26189
subst 26188 70 10061 11099 26190
= 1 25773
spec 11106 5 11112
subst 26192 26187 26178 26193 26190
subst 26179 26187 26185 26191 26194
subst 26179 26185 26180 26186 26195
subst 26179 26180 17126 26184 26196
= 26157 703
refl 83
law 26199
subst 26198 59 64 17107 26200
subst 26168 26178 17126 26197 26201
subst 26168 17126 17098 26177 26202
refl 26156
law 26204
subst 26167 83 17098 26203 26205
subst 26159 26160 1542 26166 26206
spec 24319 59 24320
subst 26155 26156 1542 26207 26208
gen 26209
gen 26210
gen 26211
gen 26212
mp 1547 26153 26213
intro 26214
spec 676 1 2416
mp 449 26216 2416
* 183 1
* 17 3234
s 26219
= 26218 26220
imp 26221 89
all 26222
imp 26223 89
s 59
* 6 26225
= 26226 1534
spec 26222 26225 2416
s 64
* 208 26229
* 1 2090
s 26231
= 26230 26232
subst 722 5 208 2416 2547
* 6 5
s 26235
* 20656 26236
= 26237 1
+ 2090 26231
+ 2090 26239
+ 2090 26240
+ 1 26241
+ 1 26242
+ 1 26243
+ 51 26244
+ 51 26245
* 208 208
* 208 26247
s 26248
* 6 6
* 6 26250
s 26251
= 1 26252
= 26252 1
+ 26245 51
+ 1532 1533
+ 1532 26256
+ 1532 26257
+ 5 26258
+ 5 26259
+ 5 26260
+ 51 26261
+ 26262 51
= 26263 1
+ 26244 51
+ 51 26265
+ 26261 51
+ 51 26267
= 26268 445
= 26267 1
+ 51 26243
+ 1 26271
spec 2792 26243 2794
+ 26243 51
+ 1 26274
+ 26260 51
+ 5 26276
= 26277 8
= 26276 1
+ 51 26242
+ 1 26280
spec 2792 26242 2794
+ 26242 51
+ 1 26283
+ 26259 51
+ 5 26285
= 26286 8
= 26285 1
+ 51 26241
+ 1 26289
spec 2792 26241 2794
+ 26241 51
+ 1 26292
+ 26258 51
+ 5 26294
= 26295 8
= 26294 1
+ 51 26240
+ 2090 26298
spec 3348 26240 3349
+ 26240 51
+ 2090 26301
+ 26257 51
+ 1532 26303
= 26304 3231
= 26303 1
+ 51 26239
+ 2090 26307
spec 3348 26239 3349
+ 26239 51
+ 2090 26310
+ 26256 51
+ 1532 26312
= 26313 3231
= 26312 1
+ 51 26231
+ 2090 26316
spec 3348 26231 3349
+ 26231 51
+ 2090 26319
+ 1533 51
+ 1532 26321
= 26322 3231
+ 1533 1
+ 1 1533
= 26324 26325
spec 15 26231 2416
spec 26326 51 26327
refl 26320
law 26329
subst 26323 26319 26316 26328 26330
+ 26256 1
+ 1532 26324
= 26332 26333
spec 3694 26231 3695
spec 26334 51 26335
subst 26315 26320 26317 26331 26336
subst 26315 26317 26307 26318 26337
refl 26311
law 26339
subst 26314 26310 26307 26338 26340
+ 26257 1
+ 1532 26332
= 26342 26343
spec 3694 26239 3695
spec 26344 51 26345
subst 26306 26311 26308 26341 26346
subst 26306 26308 26298 26309 26347
refl 26302
law 26349
subst 26305 26301 26298 26348 26350
+ 26258 1
+ 1532 26342
= 26352 26353
spec 3694 26240 3695
spec 26354 51 26355
subst 26297 26302 26299 26351 26356
subst 26297 26299 26289 26300 26357
refl 26293
law 26359
subst 26296 26292 26289 26358 26360
+ 26259 1
+ 5 26352
= 26362 26363
spec 22 26241 3706
spec 26364 51 26365
subst 26288 26293 26290 26361 26366
subst 26288 26290 26280 26291 26367
refl 26284
law 26369
subst 26287 26283 26280 26368 26370
+ 26260 1
+ 5 26362
= 26372 26373
spec 22 26242 3706
spec 26374 51 26375
subst 26279 26284 26281 26371 26376
subst 26279 26281 26271 26282 26377
refl 26275
law 26379
subst 26278 26274 26271 26378 26380
+ 26261 1
+ 5 26372
= 26382 26383
spec 22 26243 3706
spec 26384 51 26385
subst 26270 26275 26272 26381 26386
subst 26270 26272 26245 26273 26387
refl 26266
law 26389
subst 26269 26265 26245 26388 26390
+ 26262 1
+ 51 26382
= 26392 26393
spec 3740 26244 3741
spec 26394 51 26395
subst 26264 26266 26246 26391 26396
s 26245
= 1 26263
+ 26245 0
s 26400
+ 26262 0
s 26402
= 26403 208
add0 26245
law 26405
refl 26401
law 26407
subst 26404 26400 26245 26406 26408
addS 26245 0
law 26410
subst 26264 26401 26398 26409 26411
refl 26255
law 26413
subst 26399 26255 26398 26412 26414
= 26252 208
= 26251 1
+ 1 7168
+ 51 26418
* 445 26419
+ 5 7170
+ 51 26421
* 3737 26422
= 26423 1
+ 1 26240
+ 26419 26425
+ 5 26257
+ 26422 26427
= 26428 1
+ 26418 26425
+ 51 26430
+ 26421 26427
+ 51 26432
= 26433 445
= 26432 1
+ 7168 26425
+ 1 26436
+ 7170 26427
+ 5 26438
= 26439 8
= 26438 1
+ 2090 26425
+ 1 26442
+ 1532 26427
+ 5 26444
= 26445 8
spec 3233 26240 3241
refl 26443
law 26448
subst 26446 26442 26242 26447 26449
spec 7183 26425 7184
subst 26441 26443 26243 26450 26451
refl 26437
law 26453
subst 26440 26436 26243 26452 26454
+ 26421 1
+ 5 7182
= 26456 26457
spec 22 7168 3706
spec 26458 26425 26459
subst 26435 26437 26244 26455 26460
refl 26431
law 26462
subst 26434 26430 26244 26461 26463
+ 26422 1
+ 51 26456
= 26465 26466
spec 3740 26418 3741
spec 26467 26425 26468
subst 26429 26431 26245 26464 26469
* 51 26419
* 1 26419
+ 26471 26472
* 51 26422
* 5 26422
+ 26474 26475
= 26476 1
+ 26419 26472
+ 26422 26475
= 26479 26465
= 26475 1
* 1 26418
+ 52 26482
* 5 26421
+ 7197 26484
= 26485 1
+ 1 26482
+ 5 26484
= 26488 8
= 26484 1
* 1 7168
+ 2090 26491
* 5 7170
+ 1532 26493
= 26494 3231
spec 8256 2090 8257
refl 26492
law 26497
subst 26495 26491 26239 26496 26498
spec 8256 7168 8257
subst 26490 26492 26240 26499 26500
refl 26487
law 26502
subst 26489 26482 26240 26501 26503
+ 1 26484
= 26485 26505
refl 26483
law 26507
subst 26506 52 1 7201 26508
subst 26486 26487 26425 26504 26509
spec 7207 26418 7209
subst 26481 26483 26425 26510 26511
refl 26478
law 26513
subst 26480 26472 26425 26512 26514
+ 1 26475
= 26476 26516
= 26474 1
* 51 26418
+ 6911 26519
* 51 26421
+ 6911 26521
= 26522 1
+ 51 26519
+ 51 26521
= 26525 445
= 26521 1
* 51 7168
+ 55 26528
* 51 7170
+ 373 26530
= 26531 1
+ 1 26528
+ 5 26530
= 26534 8
= 26530 1
+ 55 6948
+ 373 6950
= 26538 1
+ 1 6948
+ 5 6950
= 26541 8
refl 26540
law 26543
subst 26542 6948 2090 6956 26544
= 26538 6960
refl 26537
law 26547
subst 26546 55 1 6982 26548
subst 26539 26540 7168 26545 26549
spec 6971 2090 6987
subst 26536 26537 7168 26550 26551
refl 26533
law 26553
subst 26535 26528 7168 26552 26554
+ 1 26530
= 26531 26556
refl 26529
law 26558
subst 26557 55 1 6982 26559
subst 26532 26533 26418 26555 26560
spec 6971 7168 6987
subst 26527 26529 26418 26561 26562
refl 26524
law 26564
subst 26526 26519 26418 26563 26565
+ 1 26521
= 26522 26567
refl 26520
law 26569
subst 26568 6911 51 7017 26570
subst 26523 26524 26419 26566 26571
spec 7024 26418 7025
subst 26518 26520 26419 26572 26573
refl 26473
law 26575
subst 26517 26471 26419 26574 26576
subst 26477 26478 26426 26515 26577
spec 7043 1 7044
spec 7042 26419 26579
subst 26424 26473 26426 26578 26580
subst 26424 26426 26245 26470 26581
* 445 26247
* 3737 26250
= 26584 7040
= 26250 1
* 445 445
* 3737 3737
= 26588 1
+ 445 7168
spec 3739 7168 7156
+ 7022 7187
+ 7160 7189
= 26593 1
+ 445 7187
+ 3737 7189
= 26596 3738
refl 26595
law 26598
subst 26597 7187 7168 7211 26599
= 26593 7215
refl 26592
law 26602
subst 26601 7022 445 7250 26603
subst 26594 26595 26590 26600 26604
spec 7042 445 26579
subst 26589 26592 26590 26605 26606
subst 26589 26590 26419 26591 26607
* 445 208
* 3737 6
= 26610 7040
refl 26609
law 26612
subst 26611 208 445 25504 26613
* 1 6
= 26250 26615
refl 26247
law 26617
subst 26616 208 445 25504 26618
subst 26586 26609 26587 26614 26619
subst 26586 26587 26419 26608 26620
refl 26583
law 26622
subst 26585 26247 26419 26621 26623
* 1 26250
= 26251 26625
refl 26248
law 26627
subst 26626 208 445 25504 26628
subst 26417 26583 26420 26624 26629
subst 26417 26420 26245 26582 26630
refl 26249
law 26632
subst 26416 26248 26245 26631 26633
subst 26254 26398 26255 26415 26634
subst 26254 26255 26246 26397 26635
subst 26253 26249 26246 26636 26633
+ 51 7168
* 7350 26638
+ 51 3737
+ 51 7170
* 26640 26641
= 26642 1
+ 1 26425
+ 51 26644
+ 26638 26645
+ 5 26427
+ 51 26647
+ 26641 26648
= 26649 1
+ 7168 26645
+ 51 26651
+ 7170 26648
+ 51 26653
= 26654 445
= 26653 1
+ 2090 26645
+ 1 26657
+ 1532 26648
+ 5 26659
= 26660 8
= 26659 1
+ 2090 26644
+ 51 26663
+ 1532 26647
+ 51 26665
= 26666 445
= 26665 1
spec 3233 26425 3241
subst 26668 26443 26243 26450 26669
refl 26664
law 26671
subst 26667 26663 26243 26670 26672
spec 3348 26644 3349
subst 26662 26664 26271 26673 26674
refl 26658
law 26676
subst 26661 26657 26271 26675 26677
spec 7183 26645 7184
subst 26656 26658 26272 26678 26679
subst 26656 26272 26245 26273 26680
refl 26652
law 26682
subst 26655 26651 26245 26681 26683
+ 26641 1
+ 51 7182
= 26685 26686
spec 3740 7168 3741
spec 26687 26645 26688
subst 26650 26652 26246 26684 26689
* 51 26638
* 445 26638
+ 26691 26692
* 51 26641
* 3737 26641
+ 26694 26695
= 26696 1
+ 26638 26692
+ 26641 26695
= 26699 26685
= 26695 1
+ 1 26239
+ 26638 26702
+ 5 26256
+ 26641 26704
= 26705 1
+ 7168 26702
+ 51 26707
+ 7170 26704
+ 51 26709
= 26710 445
= 26709 1
+ 2090 26702
+ 1 26713
+ 1532 26704
+ 5 26715
= 26716 8
spec 3233 26239 3241
refl 26714
law 26719
subst 26717 26713 26425 26718 26720
spec 7183 26702 7184
subst 26712 26714 26644 26721 26722
refl 26708
law 26724
subst 26711 26707 26644 26723 26725
spec 26687 26702 26688
subst 26706 26708 26645 26726 26727
* 1 26638
+ 26691 26729
* 5 26641
+ 26694 26731
= 26732 1
+ 26638 26729
+ 26641 26731
= 26735 26685
= 26731 1
+ 52 26491
+ 7197 26493
= 26739 1
+ 1 26491
+ 5 26493
= 26742 8
refl 26741
law 26744
subst 26743 26491 26239 26496 26745
+ 1 26493
= 26739 26747
refl 26738
law 26749
subst 26748 52 1 7201 26750
subst 26740 26741 26702 26746 26751
spec 7207 7168 7209
subst 26737 26738 26702 26752 26753
refl 26734
law 26755
subst 26736 26729 26702 26754 26756
+ 1 26731
= 26732 26758
= 26694 1
+ 6911 26528
+ 6911 26530
= 26762 1
+ 51 26528
+ 51 26530
= 26765 445
refl 26764
law 26767
subst 26766 26528 7168 26552 26768
= 26762 26556
refl 26761
law 26771
subst 26770 6911 51 7017 26772
subst 26763 26764 26638 26769 26773
spec 7024 7168 7025
subst 26760 26761 26638 26774 26775
refl 26730
law 26777
subst 26759 26691 26638 26776 26778
subst 26733 26734 26703 26757 26779
spec 7042 26638 26579
subst 26701 26730 26703 26780 26781
subst 26701 26703 26645 26728 26782
refl 26698
law 26784
subst 26700 26692 26645 26783 26785
+ 1 26695
= 26696 26787
refl 26693
law 26789
subst 26788 26691 26638 26776 26790
subst 26697 26698 26646 26786 26791
* 26640 1
+ 55 7040
= 26793 26794
spec 7043 445 7044
spec 26795 26638 26796
subst 26643 26693 26646 26792 26797
subst 26643 26646 26246 26690 26798
* 208 1
s 26800
* 7350 26801
* 26640 26236
= 26803 26793
= 26236 1
+ 7168 51
+ 7170 51
= 26807 1
+ 51 2090
+ 1 26809
spec 2792 2090 2794
+ 2090 51
+ 1 26812
+ 1532 51
+ 5 26814
= 26815 8
= 3231 7199
spec 15 2090 2416
spec 26817 51 26818
refl 26813
law 26820
subst 26816 26812 26809 26819 26821
spec 7183 51 7184
subst 26808 26813 26810 26822 26823
subst 26808 26810 26638 26811 26824
s 7168
= 1 26807
+ 7168 0
s 26828
+ 7170 0
s 26830
= 26831 208
add0 7168
law 26833
refl 26829
law 26835
subst 26832 26828 7168 26834 26836
addS 7168 0
law 26838
subst 26808 26829 26826 26837 26839
refl 26806
law 26841
subst 26827 26806 26826 26840 26842
= 26236 208
= 26235 1
* 445 1
* 3737 5
= 26847 1
+ 55 2090
+ 373 1532
= 26850 7199
refl 26849
law 26852
subst 26851 55 1 6982 26853
spec 7042 1 26579
subst 26848 26849 7168 26854 26855
= 26235 64
refl 26800
law 26858
subst 26857 208 445 25504 26859
subst 26845 26846 7168 26856 26860
refl 26801
law 26862
subst 26844 26800 7168 26861 26863
subst 26805 26826 26806 26843 26864
subst 26805 26806 26638 26825 26865
refl 26802
law 26867
subst 26804 26801 26638 26866 26868
* 1 26236
= 26237 26870
s 208
= 20656 1
+ 445 51
+ 3737 51
= 26875 1
+ 51 2525
+ 51 2531
= 26878 445
refl 26877
law 26880
subst 26879 2525 445 7266 26881
spec 3739 51 7156
subst 26876 26877 7350 26882 26883
s 445
= 1 26875
+ 445 0
s 26887
+ 3737 0
s 26889
= 26890 208
add0 445
law 26892
refl 26888
law 26894
subst 26891 26887 445 26893 26895
addS 445 0
law 26897
subst 26876 26888 26885 26896 26898
refl 26874
law 26900
subst 26886 26874 26885 26899 26901
= 20656 208
refl 26872
law 26904
subst 26903 208 445 25504 26905
subst 26873 26885 26874 26902 26906
subst 26873 26874 7350 26884 26907
* 26872 26801
refl 26909
law 26910
subst 26871 26872 7350 26908 26911
subst 26238 26802 26639 26869 26912
subst 26238 26639 26246 26799 26913
subst 26238 26246 26249 26637 26914
subst 26233 208 5 26234 26915
mp 26227 26228 26916
intro 26917
mp 26224 2416 26918
intro 26919
gen 26920
mp 211 26217 26921
intro 26922
dne 26923
intro 26924
gen 26925
mp 1540 26215 26926
intro 26927
= 8 276
imp 26929 89
all 26930
imp 26931 89
imp 26932 474
imp 449 26933
all 26934
imp 26935 1521
imp 26936 89
imp 26937 89
imp 449 26938
imp 26939 89
imp 26940 89
all 26941
imp 26942 89
imp 1529 26943
all 26944
imp 663 474
imp 449 26946
all 26947
imp 26948 215
imp 26949 89
imp 26950 89
imp 449 26951
imp 26952 89
imp 26953 89
all 26954
imp 26955 89
ind 1529
= 59 183
imp 26958 89
all 26959
imp 26960 89
imp 663 26961
imp 449 26962
all 26963
imp 117 89
imp 26964 26965
imp 26966 89
imp 26967 89
imp 520 26968
imp 26969 89
spec 26954 208 2416
mp 520 2416 25429
= 445 0
imp 26973 89
all 26974
imp 26975 89
spec 196 0 2416
spec 13269 1 13270
spec 13268 0 26978
mp 449 26979 2416
mp 663 26980 2416
mp 26976 26977 26981
intro 26982
dne 26983
intro 26984
intro 26985
gen 26986
mp 26964 2416 26987
mp 117 26988 22365
intro 26989
mp 26967 26972 26990
intro 26991
mp 26970 26971 26992
intro 26993
mp 26956 26957 26994
imp 19591 474
imp 449 26996
all 26997
imp 1699 89
imp 26998 26999
imp 27000 89
imp 27001 89
imp 449 27002
imp 27003 89
imp 27004 89
all 27005
imp 27006 89
* 5 183
= 445 27008
imp 27009 89
all 27010
imp 27011 89
* 17 276
= 59 27013
imp 27014 89
all 27015
imp 27016 89
imp 26932 27017
imp 449 27018
all 27019
= 128 27008
imp 27021 89
all 27022
imp 27023 89
imp 27024 89
imp 27020 27025
imp 27026 89
imp 27027 89
imp 27012 27028
imp 27029 89
spec 27005 26615 2416
= 445 183
imp 27032 89
all 27033
imp 27034 89
spec 1511 6 14752
mp 449 27036 2416
spec 520 5 2416
mp 27035 27037 27038
mp 27012 2416 27039
= 1 183
imp 27041 89
= 70 163
imp 27043 89
all 27044
imp 27045 89
imp 1392 27046
spec 1141 1 2416
spec 1140 5 27048
spec 27047 183 27049
imp 1551 751
imp 449 27051
spec 27052 1 2416
mp 449 27053 2416
spec 745 17 24804
spec 224 183 24802
mp 26932 27056 2416
mp 27042 27057 2416
mp 293 27055 27058
mp 1517 27054 27059
mp 474 27050 27060
mp 27017 2416 27061
intro 27062
= 64 27008
spec 27015 5 2416
= 10061 27013
subst 1160 1 183 2416 14642
* 1 276
= 281 27068
spec 66 183 2416
spec 27069 5 27070
subst 27066 183 1 27067 27071
mp 27064 27065 27072
intro 27073
mp 27017 2416 27074
intro 27075
mp 27042 27063 27076
intro 27077
dne 27078
intro 27079
intro 27080
gen 27081
mp 27020 2416 27082
= 8 27008
imp 27084 89
all 27085
imp 27086 89
spec 21521 1 21522
spec 22536 26615 27088
mp 136 27089 2416
spec 455 1 2416
spec 454 6 27091
mp 27035 27092 27038
mp 27087 27090 27093
mp 27024 27083 27094
intro 27095
mp 27027 27040 27096
intro 27097
mp 27030 27031 27098
intro 27099
intro 27100
mp 136 2416 2416
intro 27102
intro 27103
mp 1522 2416 27104
intro 27105
dne 27106
mp 136 27101 27107
intro 27108
mp 1520 2416 2416
intro 27110
intro 27111
mp 1522 2416 27112
intro 27113
dne 27114
mp 1520 27109 27115
intro 27116
mp 1523 2416 2416
intro 27118
intro 27119
mp 1525 2416 27120
intro 27121
dne 27122
mp 1523 27117 27123
intro 27124
mp 1525 2416 21681
intro 27126
dne 27127
mp 449 27125 27128
intro 27129
mp 1526 27130 2416
mp 27007 2416 27131
intro 27132
gen 27133
mp 1528 2416 27134
intro 27135
dne 27136
intro 27137
gen 27138
mp 26945 26995 27139
gen 27140
mp 1531 26928 27141
intro 27142
+ 6911 1
= 27144 69
imp 27145 89
all 27146
imp 27147 89
= 445 6911
imp 27149 89
all 27150
imp 27151 89
= 27144 5
imp 27153 89
all 27154
imp 27155 89
imp 27156 449
imp 27152 27157
spec 13269 6911 13270
spec 27158 59 27159
= 51 6911
= 51 1
imp 27162 449
spec 125 51 2416
spec 27163 6911 27164
= 1 6911
refl 6911
law 27167
subst 27166 6911 51 7017 27168
mp 27161 27165 27169
mp 27152 27160 27170
= 27144 163
imp 27172 89
all 27173
imp 27174 89
imp 449 27175
imp 702 27176
= 22605 845
imp 27178 89
all 27179
imp 27180 89
imp 123 27181
imp 1005 27182
all 27183
spec 22620 5 22621
spec 27184 51 27185
spec 27177 1 27186
mp 727 27187 2416
mp 449 27188 2416
mp 27148 27171 27189
intro 27190
intro 27191
gen 27192
gen 27193
mp 1513 27143 27194
intro 27195
spec 1495 1 2416
mp 1491 2416 2416
intro 27198
intro 27199
mp 1494 27197 27200
intro 27201
dne 27202
spec 1474 1 2416
spec 1473 371 27204
mp 1499 27205 2416
mp 1490 27203 27206
intro 27207
mp 1500 2416 27208
imp 1490 1499
spec 1474 371 2416
spec 27210 1 27211
mp 1492 2416 2416
intro 27213
intro 27214
mp 1494 27197 27215
intro 27216
dne 27217
mp 1466 27218 2416
mp 1490 27212 27219
intro 27220
mp 1501 27209 27221
intro 27222
gen 27223
mp 1505 27196 27224
intro 27225
= 51 371
= 372 371
imp 27228 89
all 27229
imp 27230 89
= 372 5
imp 27232 89
all 27233
imp 27234 89
imp 27162 89
imp 27235 27236
spec 204 51 2416
spec 27237 371 27238
+ 371 0
= 27240 371
spec 27229 0 2416
= 27240 1
subst 19893 371 2617 7326 19895
= 27240 25490
refl 27240
law 27246
subst 27245 371 2617 7326 27247
subst 27243 7471 2617 7475 27248
subst 27243 2617 371 27244 27249
mp 27241 27242 27250
intro 27251
mp 27231 27239 27252
= 1170 371
imp 27254 89
all 27255
imp 27256 89
spec 1489 371 2416
spec 92 371 2416
mp 27257 27258 27259
mp 1196 2416 2416
intro 27261
intro 27262
mp 1199 14788 27263
intro 27264
dne 27265
mp 1191 27266 2416
mp 1195 27260 27267
subst 19893 371 51 27268 19895
mp 27227 27253 27269
intro 27270
mp 1438 2516 27271
intro 27272
mp 1491 2416 27273
imp 1488 1143
all 27275
+ 7432 51
+ 1862 51
= 27278 1
subst 2098 1462 7149 7334 7332
= 27278 2525
= 1862 1
* 1 2617
= 12823 1
+ 52 52
= 12825 1
+ 1 52
= 12827 8
refl 27287
law 27289
subst 27288 52 1 7201 27290
+ 1 7197
= 12825 27292
refl 27285
law 27294
subst 27293 52 1 7201 27295
subst 27286 27287 1187 27291 27296
spec 7207 51 7209
subst 27284 27285 1187 27297 27298
= 1862 59
refl 7432
law 27301
subst 27300 371 2617 7326 27302
subst 27282 27283 1187 27299 27303
refl 27277
law 27305
subst 27281 7432 1187 27304 27306
subst 27279 7273 7149 7290 27307
subst 27279 7149 1462 27280 27308
subst 27279 1462 5 2548 27309
+ 10053 51
= 59 27311
imp 27312 89
all 27313
imp 27314 89
imp 27315 1497
all 27316
+ 10089 51
= 59 27318
imp 27319 89
all 27320
imp 27321 89
imp 27322 1116
all 27323
imp 27322 441
imp 474 27325
all 27326
imp 27324 27327
spec 1474 27277 2416
spec 27328 371 27329
spec 1483 1 2416
spec 1482 371 27331
mp 27317 27330 27332
subst 1490 27277 5 27310 27333
mp 27276 2416 27334
intro 27335
gen 27336
mp 1465 2416 27337
intro 27338
dne 27339
intro 27340
mp 1492 27274 27341
intro 27342
gen 27343
mp 1496 27226 27344
intro 27345
= 70 946
imp 27347 89
all 27348
imp 27349 89
+ 946 5
= 70 27351
imp 27352 89
all 27353
imp 27354 89
imp 27355 460
imp 27350 27356
spec 793 1 2416
spec 792 69 27358
spec 27357 51 27359
= 1 914
refl 69
law 27362
subst 27361 69 16123 25135 27363
spec 27047 17 27049
mp 474 27365 2416
subst 460 16123 69 27364 27366
mp 1149 27360 27367
mp 1480 27368 2416
mp 482 19631 27369
intro 27370
intro 27371
gen 27372
gen 27373
gen 27374
mp 1484 27346 27375
intro 27376
imp 755 1143
spec 27378 1 2416
mp 751 27379 2416
mp 474 27380 2416
intro 27381
intro 27382
gen 27383
intro 27384
gen 27385
gen 27386
mp 1475 27377 27387
intro 27388
imp 1159 206
+ 1447 1
= 27391 17
imp 27392 89
imp 1169 27393
imp 27394 89
imp 27395 89
all 27396
imp 27397 89
imp 1165 27398
imp 27399 89
imp 27390 27400
imp 27401 89
imp 27402 89
all 27403
spec 940 1 2416
spec 939 371 27405
imp 1159 722
= 1171 127
imp 27408 89
all 27409
imp 27410 89
imp 27411 89
imp 1169 27412
imp 27413 89
imp 1165 27414
imp 27415 89
imp 27407 27416
imp 27417 89
imp 27418 89
all 27419
imp 1422 89
all 27421
imp 27422 89
spec 743 5 2416
spec 27423 371 27424
= 127 1462
imp 27426 89
all 27427
imp 27428 89
= 17 1448
spec 27427 5 2416
= 1 13333
imp 1159 721
+ 2099 1
= 27434 127
imp 27435 89
imp 1169 27436
imp 27437 89
imp 27438 89
all 27439
imp 27440 89
imp 1165 27441
imp 27442 89
imp 27433 27443
imp 27444 89
imp 1159 696
+ 10039 1
= 27447 142
imp 27448 89
imp 1169 27449
imp 27450 89
imp 27451 89
all 27452
imp 27453 89
imp 1165 27454
imp 27455 89
imp 27446 27456
imp 27457 89
imp 1159 697
= 1171 142
imp 27460 89
all 27461
imp 27462 89
imp 27463 89
imp 1169 27464
imp 27465 89
imp 1165 27466
imp 27467 89
imp 27459 27468
imp 27469 89
imp 27470 27435
imp 27458 27471
= 27434 255
imp 27473 89
imp 1169 27474
imp 27475 89
imp 27476 89
all 27477
imp 27478 89
imp 1165 27479
imp 27480 89
imp 27433 27481
imp 27482 89
imp 1159 2540
= 1171 255
imp 27485 89
all 27486
imp 27487 89
imp 27488 89
imp 1169 27489
imp 27490 89
imp 1165 27491
imp 27492 89
imp 27484 27493
imp 27494 89
= 27391 142
imp 27495 27496
imp 27483 27497
all 27498
= 915 392
imp 27500 89
imp 913 27501
imp 27502 89
imp 27503 89
all 27504
imp 27505 89
imp 702 27506
imp 27507 89
imp 909 27508
imp 27509 89
imp 696 2556
= 704 392
imp 27512 89
all 27513
imp 27514 89
imp 27515 89
imp 681 27516
imp 27517 89
imp 702 27518
imp 27519 89
imp 27511 27520
imp 27521 89
= 682 255
imp 27522 27523
imp 27510 27524
all 27525
all 27526
spec 985 17 2416
spec 27527 371 27528
spec 27499 5 27529
spec 27472 1 27530
mp 27445 27531 2416
mp 27418 27532 2416
= 13333 27434
imp 27470 441
= 127 1187
imp 27536 89
all 27537
imp 27538 89
imp 27539 89
all 27535
imp 27540 27541
imp 27541 27540
imp 27543 89
imp 27542 27544
spec 1445 17 2416
mp 27542 2416 2416
intro 27547
intro 27548
mp 27545 27546 27549
intro 27550
dne 27551
mp 27540 27552 2416
spec 27535 1 27553
mp 27418 27554 2416
subst 1160 1 51 27555 14642
subst 27534 51 1 27556 16061
subst 16039 27391 17 27533 27557
subst 27432 1448 17 27558 16061
mp 27430 27431 27559
intro 27560
mp 27429 2416 27561
intro 27562
gen 27563
mp 27420 27425 27564
intro 27565
dne 27566
mp 2384 2416 27567
intro 27568
gen 27569
mp 27404 27406 27570
intro 27571
dne 27572
intro 27573
mp 1467 2416 27574
spec 1460 1 2416
subst 1438 1462 5 2548 27576
mp 19667 2416 27577
intro 27578
gen 27579
mp 1465 2416 27580
intro 27581
dne 27582
intro 27583
mp 1468 27575 27584
intro 27585
gen 27586
mp 1472 27389 27587
intro 27588
spec 1454 1 2416
imp 1459 1453
imp 1453 1459
imp 27592 89
imp 27591 27593
spec 1200 1462 2416
mp 27591 2416 2416
intro 27596
intro 27597
mp 27594 27595 27598
intro 27599
dne 27600
mp 1459 27601 2416
mp 1453 27590 27602
intro 27603
gen 27604
mp 1461 27589 27605
intro 27606
= 1170 13333
imp 27608 89
spec 1451 5 2416
spec 27609 1 27610
mp 1449 27611 2416
mp 89 2416 27612
intro 27613
gen 27614
mp 1451 2416 27615
intro 27616
dne 27617
intro 27618
gen 27619
mp 1455 27607 27620
intro 27621
imp 219 89
s 13333
+ 27624 1
= 27625 13333
imp 27626 89
all 27627
imp 27628 89
spec 196 1448 2416
+ 13333 1
= 27631 13333
imp 27632 89
all 27633
imp 27634 89
s 13375
+ 27636 1
= 27637 13375
imp 27638 89
all 27639
imp 27640 89
+ 13375 1
= 27642 5
imp 27643 89
all 27644
imp 27645 89
= 27637 5
imp 27647 89
all 27648
imp 27649 89
imp 27646 27650
imp 27641 27651
s 13399
+ 27653 1
= 27654 17
imp 27655 89
all 27656
imp 27657 89
= 27654 5
imp 27659 89
all 27660
imp 27661 89
imp 123 27662
imp 27658 27663
all 27664
s 1448
spec 140 27666 2416
spec 27665 1448 27667
spec 27652 1448 27668
* 371 183
+ 27670 1
= 27671 13333
imp 27672 89
all 27673
imp 27674 89
= 27625 27670
imp 27676 89
all 27677
imp 27678 89
* 371 276
= 27637 27680
imp 27681 89
all 27682
imp 27683 89
+ 27680 1
= 27685 5
imp 27686 89
all 27687
imp 27688 89
imp 27689 27650
imp 27684 27690
* 371 6
spec 27665 27692 27667
spec 27691 1448 27693
= 27666 27692
= 27624 1
imp 27696 27650
spec 125 27666 2416
spec 27697 27692 27698
+ 51 7152
= 1 27670
= 27670 1
* 2617 3737
* 2617 18862
= 27704 1
+ 3737 3737
+ 18862 18862
= 27707 1
+ 51 15829
+ 17 18862
+ 51 27710
= 27711 445
refl 27709
law 27713
subst 27712 15829 7152 15839 27714
spec 25456 3737 25457
subst 27708 27709 27700 27715 27716
+ 7160 7160
* 51 18862
+ 27719 27719
= 27720 1
+ 3737 7160
+ 18862 27719
= 27723 25455
= 27719 1
+ 6911 11343
= 27726 1
+ 51 11343
= 27728 445
refl 7238
law 27730
subst 27729 373 5 15929 27731
= 27726 15933
refl 7235
law 27734
subst 27733 6911 51 7017 27735
subst 27727 7238 3737 27732 27736
spec 7024 5 7025
subst 27725 7235 3737 27737 27738
refl 27722
law 27740
subst 27724 7160 3737 27739 27741
+ 1 27719
= 27720 27743
refl 27718
law 27745
subst 27744 7160 3737 27739 27746
subst 27721 27722 27706 27742 27747
spec 7039 3737 7045
subst 27705 27718 27706 27748 27749
subst 27705 27706 27700 27717 27750
* 2617 6
* 2617 183
= 27753 7037
refl 27752
law 27755
subst 27754 6 3737 25478 27756
* 1 183
= 27670 27758
refl 27692
law 27760
subst 27759 371 2617 7326 27761
subst 27702 27752 27703 27757 27762
subst 27702 27703 27700 27751 27763
subst 27701 27692 27700 27764 27761
+ 7152 51
+ 15985 51
= 27767 1
+ 51 7274
+ 51 15825
= 27770 445
refl 27769
law 27772
subst 27771 7274 7152 15858 27773
spec 16027 51 16028
subst 27768 27769 27700 27774 27775
s 7152
= 1 27767
+ 7152 0
s 27779
+ 15985 0
s 27781
= 27782 208
add0 7152
law 27784
refl 27780
law 27786
subst 27783 27779 7152 27785 27787
addS 7152 0
law 27789
subst 27768 27780 27777 27788 27790
refl 27766
law 27792
subst 27778 27766 27777 27791 27793
= 27624 208
refl 27666
law 27796
subst 27795 1448 7152 16063 27797
subst 27696 27777 27766 27794 27798
subst 27696 27766 27700 27776 27799
subst 27696 27700 27692 27765 27800
mp 27695 27699 27801
mp 27679 27694 27802
= 27391 13333
imp 27804 89
all 27805
imp 27806 89
= 27671 1447
imp 27808 89
all 27809
imp 27810 89
= 27685 2099
imp 27812 89
all 27813
imp 27814 89
= 27434 5
imp 27816 89
all 27817
imp 27818 89
imp 27819 27689
imp 27815 27820
* 371 253
+ 27822 1
= 27823 17
imp 27824 89
all 27825
imp 27826 89
= 27823 5
imp 27828 89
all 27829
imp 27830 89
imp 123 27831
imp 27827 27832
all 27833
spec 140 27692 2416
spec 27834 1170 27835
spec 27821 1448 27836
= 27685 1447
imp 27838 89
all 27839
imp 27840 89
imp 20406 27841
imp 27231 27842
= 27434 1447
imp 27844 89
all 27845
imp 27846 89
imp 123 27847
imp 27231 27848
all 27849
= 372 127
imp 27851 89
all 27852
imp 27853 89
= 27434 163
imp 27855 89
all 27856
imp 27857 89
imp 123 27858
imp 27854 27859
all 27860
all 27861
spec 172 371 2416
spec 27862 371 27863
spec 27850 6 27864
spec 27843 1 27865
spec 107 371 2416
mp 27231 27866 27867
spec 251 1 2416
spec 250 5 27869
mp 27623 27870 2416
mp 201 27868 27871
mp 27811 27837 27872
imp 7292 27819
spec 125 1170 2416
spec 27874 1448 27875
mp 1449 27876 2416
mp 27807 27873 27877
mp 27675 27803 27878
mp 27629 27669 27879
spec 107 1448 2416
mp 27635 27880 27881
mp 27629 27630 27882
mp 89 2416 27883
intro 27884
s 2099
+ 27886 1
= 27887 2099
imp 27888 89
all 27889
imp 27890 89
spec 196 1447 2416
= 27434 2099
imp 27893 89
all 27894
imp 27895 89
s 10039
+ 27897 1
= 27898 10039
imp 27899 89
all 27900
imp 27901 89
= 27447 5
imp 27903 89
all 27904
imp 27905 89
= 27898 5
imp 27907 89
all 27908
imp 27909 89
imp 27906 27910
imp 27902 27911
s 13398
+ 27913 1
= 27914 17
imp 27915 89
all 27916
imp 27917 89
= 27914 5
imp 27919 89
all 27920
imp 27921 89
imp 123 27922
imp 27918 27923
all 27924
spec 140 1970 2416
spec 27925 1447 27926
spec 27912 1447 27927
= 27391 2099
imp 27929 89
all 27930
imp 27931 89
= 27887 1447
imp 27933 89
all 27934
imp 27935 89
= 27898 2099
imp 27937 89
all 27938
imp 27939 89
imp 27819 27910
imp 27940 27941
spec 27925 1170 27926
spec 27942 1447 27943
= 1970 1170
= 27886 1
imp 27946 27910
spec 125 1970 2416
spec 27947 1170 27948
subst 19908 1170 1448 2416 7328
subst 27432 1448 7152 16063 16061
s 7151
= 1 15825
+ 7151 0
s 27954
+ 10096 0
s 27956
= 27957 208
add0 7151
law 27959
refl 27955
law 27961
subst 27958 27954 7151 27960 27962
addS 7151 0
law 27964
subst 15828 27955 27952 27963 27965
refl 7274
law 27967
subst 27953 7274 27952 27966 27968
= 27886 208
refl 1970
law 27971
subst 27970 1447 7151 16059 27972
subst 27946 27952 7274 27969 27973
subst 27946 7274 7152 15858 27974
subst 27946 7152 1448 27951 27975
subst 27946 1448 1170 27950 27976
mp 27945 27949 27977
mp 27936 27944 27978
spec 27850 1 27864
spec 27849 5 27980
mp 27231 27981 27867
mp 219 27982 2416
mp 27932 27979 27983
mp 27891 27928 27984
spec 107 1447 2416
mp 27896 27985 27986
mp 27891 27892 27987
mp 89 2416 27988
intro 27989
mp 27623 27885 27990
intro 27991
dne 27992
intro 27993
gen 27994
gen 27995
mp 1452 27622 27996
intro 27997
imp 27418 1183
spec 1185 5 2416
spec 27999 1 28000
mp 1182 28001 2416
= 1170 17
imp 28003 89
all 28004
imp 28005 89
imp 19666 28006
imp 28006 19666
imp 28008 89
imp 28007 28009
spec 1200 5 2416
mp 28008 2416 2416
intro 28012
intro 28013
mp 28010 28011 28014
intro 28015
dne 28016
imp 206 28006
imp 28006 206
imp 28019 89
imp 28018 28020
= 1170 127
imp 28022 89
all 28023
imp 28024 89
imp 206 28025
imp 28025 206
imp 28027 89
imp 28026 28028
imp 28029 89
imp 27418 28030
= 70 142
imp 28032 89
all 28033
imp 28034 89
imp 206 28035
imp 28035 206
imp 28037 89
imp 28036 28038
imp 28039 89
imp 1422 28040
all 28041
spec 1400 5 2416
spec 28042 371 28043
spec 28031 1 28044
mp 1182 28045 2416
mp 28018 2416 2416
intro 28047
intro 28048
mp 28021 28046 28049
intro 28050
dne 28051
mp 206 28052 2416
mp 28006 28017 28053
mp 19666 2416 28054
intro 28055
mp 207 28002 28056
intro 28057
gen 28058
intro 28059
mp 1441 2416 28060
imp 1182 89
all 28062
spec 743 1 2416
spec 742 371 28064
= 0 51
spec 13246 51 13247
mp 13264 28067 13273
imp 27418 441
spec 28069 1 2416
mp 1182 28070 2416
imp 27418 206
all 28072
imp 19666 28073
imp 28073 19666
imp 28075 89
imp 28074 28076
spec 1436 5 2416
mp 28074 2416 2416
intro 28079
intro 28080
mp 28077 28078 28081
intro 28082
dne 28083
mp 19666 28084 2416
spec 28072 1 28085
mp 1182 28086 2416
subst 1160 1 0 28087 14642
subst 13244 1 51 28071 28088
mp 28066 28068 28089
mp 89 2416 28090
intro 28091
gen 28092
mp 28063 28065 28093
intro 28094
dne 28095
intro 28096
intro 28097
mp 1442 28061 28098
intro 28099
gen 28100
mp 1446 27998 28101
intro 28102
+ 17 1447
+ 0 1170
= 28104 28105
imp 28106 89
all 28107
imp 28108 89
imp 28109 89
all 28110
imp 28111 89
+ 127 69
+ 0 70
= 28113 28114
imp 28115 89
all 28116
imp 28117 89
imp 28118 89
all 28119
imp 28120 89
imp 739 206
all 28122
imp 449 28123
imp 28121 28124
spec 1428 1 2416
spec 1427 0 28126
spec 28125 371 28127
imp 1195 28112
spec 880 371 2416
spec 28129 1 28130
mp 1195 28131 27267
mp 28112 28128 28132
= 2617 371
spec 1163 51 2416
mp 28134 28135 27244
intro 28136
mp 1165 28133 28137
intro 28138
mp 1432 2416 28139
imp 28112 1195
spec 810 371 2416
spec 28141 1 28142
+ 127 1447
= 28144 28105
imp 28145 89
all 28146
imp 28147 89
imp 28148 89
all 28149
imp 28150 89
+ 142 1447
+ 17 1170
= 28152 28153
imp 28154 89
all 28155
imp 28156 89
imp 28157 89
all 28158
imp 28159 89
spec 28072 1 2416
mp 1182 28161 2416
+ 127 1170
= 28104 28163
imp 28164 89
all 28165
imp 28166 89
imp 28167 89
all 28168
imp 28169 89
= 28144 28153
imp 28171 89
all 28172
imp 28173 89
imp 28174 89
all 28175
imp 28176 89
imp 28177 28170
all 28178
spec 867 371 2416
spec 28179 1 28180
spec 28178 5 28181
+ 142 1170
= 28104 28183
imp 28184 89
all 28185
imp 28186 89
imp 28187 89
all 28188
imp 28189 89
imp 27418 28190
+ 255 703
= 800 28192
imp 28193 89
all 28194
imp 28195 89
imp 28196 89
all 28197
imp 28198 89
imp 1422 28199
all 28200
spec 997 5 2416
spec 28201 371 28202
spec 28191 1 28203
mp 1182 28204 2416
mp 28170 28182 28205
subst 28160 1 0 28162 28206
mp 28151 2416 28207
intro 28208
gen 28209
mp 28063 28065 28210
intro 28211
dne 28212
mp 28112 28143 28213
mp 1195 14794 28214
intro 28215
mp 1433 28140 28216
intro 28217
gen 28218
mp 1437 28103 28219
intro 28220
imp 913 119
imp 1009 28222
imp 831 28223
all 28224
spec 1268 5 2416
spec 28225 1 28226
spec 1266 17 28227
+ 255 163
= 28229 987
imp 28230 89
all 28231
imp 28232 89
imp 28233 89
all 28234
imp 28235 89
+ 392 847
= 846 28237
imp 28238 89
all 28239
imp 28240 89
imp 28241 89
all 28242
imp 28243 89
+ 392 845
= 28245 848
imp 28246 89
all 28247
imp 28248 89
imp 28249 89
all 28250
imp 28251 89
imp 28252 855
imp 28244 28253
+ 142 1333
+ 127 1335
= 28255 28256
imp 28257 89
all 28258
imp 28259 89
imp 28260 89
all 28261
imp 28262 89
+ 127 1333
+ 17 1335
= 28264 28265
imp 28266 89
all 28267
imp 28268 89
imp 28269 89
all 28270
imp 28271 89
= 28255 28265
imp 28273 89
all 28274
imp 28275 89
imp 28276 89
all 28277
imp 28278 89
imp 28272 28279
imp 28263 28280
all 28281
all 28282
spec 843 5 2416
spec 28283 1 28284
spec 841 127 28285
spec 28254 17 28286
imp 696 2540
= 704 255
imp 28289 89
all 28290
imp 28291 89
imp 28292 89
imp 681 28293
imp 28294 89
imp 702 28295
imp 28296 89
imp 28288 28297
imp 28298 89
= 856 28237
imp 28300 89
all 28301
imp 28302 89
imp 28303 89
all 28304
imp 28305 89
imp 28299 28306
imp 721 2556
= 728 392
imp 28309 89
all 28310
imp 28311 89
imp 28312 89
imp 249 28313
imp 28314 89
imp 727 28315
imp 28316 89
imp 28308 28317
imp 28318 89
+ 550 703
= 800 28320
imp 28321 89
all 28322
imp 28323 89
imp 28324 89
all 28325
imp 28326 89
imp 28319 28327
all 28328
spec 997 127 2416
spec 28329 5 28330
spec 28307 1 28331
mp 1422 28332 2416
mp 28199 28287 28333
mp 28236 28334 2416
mp 994 28228 28335
mp 1419 2416 2416
intro 28337
intro 28338
mp 1421 2416 28339
intro 28340
dne 28341
imp 21772 449
imp 22594 28343
spec 13269 183 13270
spec 28344 5 28345
= 2 127
imp 28347 89
all 28348
imp 28349 89
imp 112 520
spec 190 0 2416
spec 28351 17 28352
spec 112 17 2416
mp 28350 28353 28354
mp 22590 28346 28355
mp 24572 28356 2416
mp 727 28342 28357
mp 249 2416 2416
intro 28359
intro 28360
mp 1417 28358 28361
intro 28362
dne 28363
mp 249 28336 28364
mp 24572 28365 2416
intro 28366
gen 28367
intro 28368
intro 28369
gen 28370
gen 28371
gen 28372
mp 1429 28221 28373
intro 28374
+ 142 163
= 28376 801
imp 28377 89
all 28378
imp 28379 89
imp 28380 89
all 28381
imp 28382 89
+ 0 847
= 856 28384
imp 28385 89
all 28386
imp 28387 89
imp 28388 89
all 28389
imp 28390 89
imp 28391 789
spec 810 5 2416
spec 28392 17 28393
+ 255 845
= 28395 848
imp 28396 89
all 28397
imp 28398 89
imp 28399 89
all 28400
imp 28401 89
+ 17 812
= 28403 815
imp 28404 89
all 28405
imp 28406 89
imp 28407 89
all 28408
imp 28409 89
imp 831 28410
all 28411
spec 867 5 2416
spec 28412 1 28413
spec 865 17 28414
+ 255 847
= 856 28416
imp 28417 89
all 28418
imp 28419 89
imp 28420 89
all 28421
imp 28422 89
imp 715 28423
imp 721 2540
= 728 255
imp 28426 89
all 28427
imp 28428 89
imp 28429 89
imp 249 28430
imp 28431 89
imp 727 28432
imp 28433 89
imp 28425 28434
imp 28435 89
+ 392 703
= 800 28437
imp 28438 89
all 28439
imp 28440 89
imp 28441 89
all 28442
imp 28443 89
imp 28436 28444
all 28445
spec 997 17 2416
spec 28446 5 28447
spec 28424 1 28448
mp 739 28449 2416
mp 994 28415 28450
subst 28402 1 0 2416 28451
mp 28383 28394 28452
intro 28453
mp 1393 2416 28454
imp 696 206
= 704 0
imp 28457 89
all 28458
imp 28459 89
imp 28460 89
imp 681 28461
imp 28462 89
imp 702 28463
imp 28464 89
imp 28456 28465
imp 28466 89
imp 28467 89
all 28468
imp 1385 89
all 28470
imp 28471 89
spec 743 0 2416
spec 28472 5 28473
imp 999 206
+ 847 5
= 28476 0
imp 28477 89
all 28478
imp 28479 89
imp 28480 89
imp 913 28481
imp 28482 89
imp 1005 28483
imp 28484 89
imp 28475 28485
imp 28486 89
imp 28487 206
spec 1387 17 2416
spec 28488 1 28489
mp 28467 28490 2416
= 28395 28384
imp 28492 89
all 28493
imp 28494 89
imp 28495 89
all 28496
imp 28497 89
imp 28498 119
imp 119 28498
imp 28500 89
imp 28499 28501
= 17 142
imp 999 28503
+ 847 127
= 28505 255
imp 28506 89
all 28507
imp 28508 89
imp 28509 89
imp 21181 28510
imp 28511 89
imp 1005 28512
imp 28513 89
imp 28504 28514
imp 28515 89
+ 392 812
+ 0 814
= 28517 28518
imp 28519 89
all 28520
imp 28521 89
imp 28522 89
all 28523
imp 28524 89
imp 28525 962
imp 962 28525
imp 28527 89
imp 28526 28528
imp 28529 89
imp 28487 28530
imp 28516 28531
imp 1297 22045
= 1308 392
imp 28534 89
all 28535
imp 28536 89
imp 28537 89
imp 1307 28538
imp 28539 89
imp 1303 28540
imp 28541 89
imp 28533 28542
imp 28543 89
imp 1297 206
= 1321 0
imp 28546 89
all 28547
imp 28548 89
imp 28549 89
imp 955 28550
imp 28551 89
imp 1303 28552
imp 28553 89
imp 28545 28554
imp 28555 89
+ 550 1333
+ 0 1335
= 28557 28558
imp 28559 89
all 28560
imp 28561 89
imp 28562 89
all 28563
imp 28564 89
imp 28565 119
imp 119 28565
imp 28567 89
imp 28566 28568
imp 28569 89
imp 28556 28570
imp 28544 28571
all 28572
= 255 0
= 5 392
imp 28574 28575
+ 1335 17
= 28577 550
imp 28578 89
all 28579
imp 28580 89
imp 28581 89
imp 1746 28582
imp 28583 89
imp 21899 28584
imp 28585 89
imp 28576 28586
imp 28587 89
imp 28574 722
+ 1335 5
= 28590 127
imp 28591 89
all 28592
imp 28593 89
imp 28594 89
imp 22820 28595
imp 28596 89
imp 21899 28597
imp 28598 89
imp 28589 28599
imp 28600 89
* 550 5
+ 602 28602
+ 142 26049
= 28603 28604
imp 28605 89
all 28606
imp 28607 89
imp 28608 89
all 28609
imp 28610 89
imp 28611 119
imp 119 28611
imp 28613 89
imp 28612 28614
imp 28615 89
imp 28601 28616
imp 28588 28617
all 28618
all 28619
= 392 0
imp 28621 1298
+ 26049 17
= 28623 142
imp 28624 89
all 28625
imp 28626 89
imp 28627 89
imp 601 28628
imp 28629 89
imp 24653 28630
imp 28631 89
imp 28622 28632
imp 28633 89
imp 28621 722
= 7 550
imp 28636 89
all 28637
imp 28638 89
+ 26049 5
= 28640 127
imp 28641 89
all 28642
imp 28643 89
imp 28644 89
imp 28639 28645
imp 28646 89
imp 24653 28647
imp 28648 89
imp 28635 28649
imp 28650 89
+ 255 26060
+ 142 26082
= 28652 28653
imp 28654 89
all 28655
imp 28656 89
imp 28657 89
all 28658
imp 28659 89
imp 28660 119
imp 119 28660
imp 28662 89
imp 28661 28663
imp 28664 89
imp 28651 28665
imp 28634 28666
all 28667
all 28668
all 28669
spec 1354 17 2416
spec 28670 127 28671
spec 28620 0 28672
spec 28573 5 28673
spec 28532 1 28674
mp 1368 28675 2416
mp 28467 28676 2416
mp 28499 2416 2416
intro 28678
intro 28679
mp 28502 28677 28680
intro 28681
dne 28682
= 847 5
imp 28684 89
all 28685
imp 28686 89
= 28403 28518
imp 28688 89
all 28689
imp 28690 89
imp 28691 89
all 28692
imp 28693 89
imp 28687 28694
spec 880 17 2416
spec 28695 127 28696
mp 1076 28697 2416
mp 28498 28683 28698
subst 962 1 0 28491 28699
mp 721 2416 28700
intro 28701
gen 28702
mp 28469 28474 28703
intro 28704
dne 28705
intro 28706
mp 1394 28455 28707
intro 28708
intro 28709
gen 28710
gen 28711
gen 28712
mp 1401 28375 28713
intro 28714
= 0 0
imp 721 28716
+ 70 0
= 28718 0
imp 28719 89
all 28720
imp 28721 89
imp 28722 89
imp 727 28723
imp 28724 89
imp 727 28725
imp 28726 89
imp 28717 28727
imp 28728 89
= 1357 0
imp 28730 89
all 28731
imp 28732 89
imp 28733 89
imp 1263 28734
imp 28735 89
imp 702 28736
imp 28737 89
imp 909 28738
imp 28739 89
imp 28467 119
imp 28740 28741
imp 999 721
= 1010 0
imp 28744 89
all 28745
imp 28746 89
imp 28747 89
imp 1009 28748
imp 28749 89
imp 1005 28750
imp 28751 89
imp 28743 28752
imp 28753 89
imp 28487 119
imp 28754 28755
all 28756
all 28742
all 28758
spec 1373 0 2416
spec 28759 5 28760
spec 28757 1 28761
spec 28742 0 28762
mp 1385 28763 2416
refl 0
law 28765
intro 28766
mp 28717 2416 28767
mp 727 2416 2416
* 5 0
+ 28770 0
= 28771 0
spec 28720 0 2416
* 17 0
+ 28774 0
= 28775 1
+ 0 0
add0 0
law 28778
= 28775 25490
mul0 5
law 28781
refl 28771
law 28783
subst 28780 28770 0 28782 28784
subst 28776 28777 0 28779 28785
mp 28772 28773 28786
intro 28787
mp 28722 28769 28788
intro 28789
intro 28790
mp 28726 28768 28791
intro 28792
mp 28729 28764 28793
intro 28794
gen 28795
gen 28796
mp 1388 28715 28797
intro 28798
imp 21181 1359
imp 28800 89
= 1010 255
imp 28802 89
all 28803
imp 28804 89
imp 28805 89
imp 1009 28806
imp 28807 89
imp 945 28803
imp 28809 89
imp 19486 89
imp 119 28811
+ 845 127
= 28813 255
imp 28814 89
imp 21185 28815
imp 28816 89
= 2217 392
imp 28818 89
all 28819
imp 28820 89
* 255 17
+ 28822 142
= 28823 392
imp 28824 89
imp 28821 28825
imp 28826 89
+ 812 1
= 28828 392
imp 28829 89
imp 22820 28830
imp 28831 89
imp 19487 89
imp 37 28833
imp 28834 89
imp 28832 28835
imp 28827 28836
= 9582 550
imp 28838 89
all 28839
imp 28840 89
+ 14139 255
= 28842 550
imp 28843 89
imp 28841 28844
imp 28845 89
+ 1333 1
= 28847 550
imp 28848 89
imp 28639 28849
imp 28850 89
= 255 1
imp 28852 89
imp 961 28853
imp 28854 89
imp 28851 28855
imp 28846 28856
all 28857
+ 14169 17
= 28859 602
imp 28860 89
imp 21560 28861
imp 28862 89
= 7 602
imp 28864 89
all 28865
imp 28866 89
+ 28602 1
= 28868 602
imp 28869 89
imp 28867 28870
imp 28871 89
= 142 5
imp 28873 963
imp 28874 89
imp 28872 28875
imp 28863 28876
all 28877
all 28878
+ 14408 17
= 28880 1785
imp 28881 89
imp 20419 28882
imp 28883 89
= 7 1785
imp 28885 89
all 28886
imp 28887 89
+ 26060 1
= 28889 1785
imp 28890 89
imp 28888 28891
imp 28892 89
imp 28893 965
imp 28884 28894
all 28895
all 28896
all 28897
= 947 9756
imp 28899 89
imp 945 28900
imp 28901 89
= 956 9756
imp 28903 89
imp 955 28904
imp 28905 89
imp 28906 965
imp 28902 28907
all 28908
all 28909
all 28910
all 28911
spec 972 255 2416
spec 28912 142 28913
spec 28898 5 28914
spec 28879 127 28915
spec 28858 1 28916
spec 28837 17 28917
mp 28817 28918 2416
mp 28810 28919 2416
mp 19486 2416 2416
intro 28921
intro 28922
mp 28812 28920 28923
intro 28924
dne 28925
intro 28926
mp 945 2416 2416
mp 28802 28928 2416
intro 28929
mp 28810 28927 28930
mp 19486 2416 28931
intro 28932
gen 28933
mp 28804 2416 28934
intro 28935
dne 28936
intro 28937
mp 28805 2416 2416
intro 28939
intro 28940
mp 28807 2416 28941
intro 28942
dne 28943
mp 28805 28938 28944
intro 28945
mp 1009 2416 2416
intro 28947
intro 28948
mp 28807 2416 28949
intro 28950
dne 28951
mp 1009 28946 28952
intro 28953
= 5 142
imp 999 28955
imp 1005 28808
imp 28957 89
imp 28956 28958
mp 28957 2416 2416
intro 28960
intro 28961
mp 28959 2416 28962
intro 28963
dne 28964
= 0 127
imp 28966 89
= 2 142
imp 28968 89
all 28969
imp 28970 89
imp 13245 449
imp 112 28972
spec 225 0 2416
spec 28973 127 28974
spec 112 127 2416
mp 28971 28975 28976
subst 206 0 127 2416 28766
mp 999 2416 28978
intro 28979
mp 28967 28977 28980
mp 1005 28965 28981
mp 28808 28954 28982
intro 28983
mp 21181 2416 2416
mp 1358 28985 2416
intro 28986
mp 28801 28984 28987
mp 37 2416 28988
intro 28989
gen 28990
mp 1360 2416 28991
intro 28992
dne 28993
intro 28994
mp 1361 2416 2416
intro 28996
intro 28997
mp 1363 2416 28998
intro 28999
dne 29000
mp 1361 28995 29001
intro 29002
mp 1263 2416 2416
intro 29004
intro 29005
mp 1363 2416 29006
intro 29007
dne 29008
mp 1263 29003 29009
intro 29010
mp 1365 2416 2416
intro 29012
intro 29013
mp 1367 2416 29014
intro 29015
dne 29016
= 0 17
imp 29018 89
spec 28973 17 28974
mp 28350 29020 28354
subst 206 0 17 2416 28766
mp 696 2416 29022
intro 29023
mp 29019 29021 29024
mp 702 29017 29025
mp 1364 29011 29026
mp 119 2416 29027
intro 29028
mp 698 2416 2416
intro 29030
intro 29031
mp 714 2416 29032
intro 29033
dne 29034
mp 696 29035 2416
subst 1160 1 127 29036 14642
mp 1356 2416 2416
intro 29038
intro 29039
mp 1367 2416 29040
intro 29041
dne 29042
mp 696 29043 2416
subst 962 127 1 29037 29044
mp 119 2416 29045
intro 29046
mp 1063 29029 29047
intro 29048
dne 29049
intro 29050
intro 29051
gen 29052
gen 29053
gen 29054
gen 29055
mp 1374 28799 29056
intro 29057
imp 1297 89
+ 142 28602
+ 17 26049
= 29060 29061
imp 29062 89
all 29063
imp 29064 89
imp 29065 89
all 29066
imp 29067 89
= 416 392
imp 29069 89
all 29070
imp 29071 89
imp 22820 962
imp 29072 29073
imp 29068 29074
+ 127 26060
+ 17 26082
= 29076 29077
imp 29078 89
all 29079
imp 29080 89
imp 29081 89
all 29082
imp 29083 89
imp 28639 119
imp 601 29085
imp 29084 29086
all 29087
spec 1268 142 2416
spec 29088 5 29089
spec 29075 1 29090
= 1334 28265
imp 29092 89
all 29093
imp 29094 89
imp 29095 89
all 29096
imp 29097 89
+ 255 1335
= 28264 29099
imp 29100 89
all 29101
imp 29102 89
imp 29103 89
all 29104
imp 29105 89
+ 392 26049
= 29060 29107
imp 29108 89
all 29109
imp 29110 89
imp 29111 89
all 29112
imp 29113 89
+ 392 28602
= 29115 29061
imp 29116 89
all 29117
imp 29118 89
imp 29119 89
all 29120
imp 29121 89
imp 29122 29068
imp 29114 29123
+ 127 26082
= 28652 29125
imp 29126 89
all 29127
imp 29128 89
imp 29129 89
all 29130
imp 29131 89
= 28652 29077
imp 29133 89
all 29134
imp 29135 89
imp 29136 89
all 29137
imp 29138 89
imp 29084 29139
imp 29132 29140
all 29141
* 1785 5
+ 142 29143
* 1785 1
+ 127 29145
= 29144 29146
imp 29147 89
all 29148
imp 29149 89
imp 29150 89
all 29151
imp 29152 89
+ 127 29143
+ 17 29145
= 29154 29155
imp 29156 89
all 29157
imp 29158 89
imp 29159 89
all 29160
imp 29161 89
= 29144 29155
imp 29163 89
all 29164
imp 29165 89
imp 29166 89
all 29167
imp 29168 89
imp 29162 29169
imp 29153 29170
all 29171
all 29172
spec 843 142 2416
spec 29173 5 29174
spec 29142 127 29175
spec 29124 1 29176
imp 28574 2540
= 28590 255
imp 29179 89
all 29180
imp 29181 89
imp 29182 89
imp 22820 29183
imp 29184 89
imp 21899 29185
imp 29186 89
imp 29178 29187
imp 29188 89
+ 17 28602
= 29190 29107
imp 29191 89
all 29192
imp 29193 89
imp 29194 89
all 29195
imp 29196 89
imp 29189 29197
spec 28329 142 28330
spec 29198 5 29199
mp 1319 29200 2416
mp 29106 29177 29201
+ 255 26049
= 29115 29203
imp 29204 89
all 29205
imp 29206 89
imp 29207 89
all 29208
imp 29209 89
+ 255 28602
= 29211 29061
imp 29212 89
all 29213
imp 29214 89
imp 29215 89
all 29216
imp 29217 89
imp 29218 29122
imp 29210 29219
+ 550 26060
= 29221 29125
imp 29222 89
all 29223
imp 29224 89
imp 29225 89
all 29226
imp 29227 89
= 29221 29077
imp 29229 89
all 29230
imp 29231 89
imp 29232 89
all 29233
imp 29234 89
imp 29084 29235
imp 29228 29236
all 29237
spec 29173 127 29174
spec 29238 17 29239
spec 29220 1 29240
mp 1343 29241 2416
+ 17 1333
= 29243 1336
imp 29244 89
all 29245
imp 29246 89
imp 29247 89
all 29248
imp 29249 89
+ 127 28602
= 29251 29061
imp 29252 89
all 29253
imp 29254 89
imp 29255 89
all 29256
imp 29257 89
+ 127 26049
= 29190 29259
imp 29260 89
all 29261
imp 29262 89
imp 29263 89
all 29264
imp 29265 89
imp 29258 29266
+ 17 26060
= 29268 29125
imp 29269 89
all 29270
imp 29271 89
imp 29272 89
all 29273
imp 29274 89
imp 29084 29275
all 29276
spec 867 142 2416
spec 29277 1 29278
spec 29267 17 29279
imp 28574 697
= 28590 142
imp 29282 89
all 29283
imp 29284 89
imp 29285 89
imp 22820 29286
imp 29287 89
imp 21899 29288
imp 29289 89
imp 29281 29290
imp 29291 89
= 29190 29203
imp 29293 89
all 29294
imp 29295 89
imp 29296 89
all 29297
imp 29298 89
imp 29292 29299
spec 28446 142 28447
spec 29300 1 29301
mp 1332 29302 2416
mp 29250 29280 29303
mp 28279 29242 29304
mp 29098 29202 29305
mp 28272 29091 29306
mp 1316 2416 2416
intro 29308
intro 29309
mp 1318 2416 29310
intro 29311
dne 29312
= 0 142
imp 29314 89
= 2 255
imp 29316 89
all 29317
imp 29318 89
spec 28973 142 28974
spec 112 142 2416
mp 29319 29320 29321
subst 206 0 142 2416 28766
mp 1297 2416 29323
intro 29324
mp 29315 29322 29325
mp 1303 29313 29326
mp 1307 2416 2416
intro 29328
intro 29329
mp 1314 29327 29330
intro 29331
dne 29332
mp 1307 29307 29333
mp 1329 2416 2416
intro 29335
intro 29336
mp 1331 2416 29337
intro 29338
dne 29339
mp 1303 29340 29326
mp 955 2416 2416
intro 29342
intro 29343
mp 1327 29341 29344
intro 29345
dne 29346
mp 955 29334 29347
mp 119 2416 29348
intro 29349
mp 1320 2416 2416
intro 29351
intro 29352
mp 1331 2416 29353
intro 29354
dne 29355
mp 1297 29356 2416
subst 1160 1 17 29357 14642
+ 255 1280
+ 142 48
= 29359 29360
imp 29361 89
all 29362
imp 29363 89
imp 29364 89
all 29365
imp 29366 89
imp 29367 19486
imp 19486 29367
imp 29369 89
imp 29368 29370
+ 392 1280
= 29372 1282
imp 29373 89
all 29374
imp 29375 89
imp 29376 89
all 29377
imp 29378 89
imp 29379 19487
imp 19487 29379
imp 29381 89
imp 29380 29382
imp 29383 89
spec 1295 127 2416
spec 29384 17 29385
mp 29368 2416 2416
intro 29387
intro 29388
mp 29371 29386 29389
intro 29390
dne 29391
+ 392 69
+ 255 70
= 29393 29394
imp 29395 89
all 29396
imp 29397 89
imp 29398 89
all 29399
imp 29400 89
subst 29401 142 0 2416 2416
mp 29367 29392 29402
subst 19487 17 1 29358 29403
mp 1299 2416 2416
intro 29405
intro 29406
mp 1318 2416 29407
intro 29408
dne 29409
mp 1297 29410 2416
subst 962 127 1 29404 29411
mp 119 2416 29412
intro 29413
mp 29059 29350 29414
intro 29415
dne 29416
intro 29417
mp 1344 2416 29418
= 28264 1336
imp 29420 89
all 29421
imp 29422 89
imp 29423 89
all 29424
imp 29425 89
= 1334 28256
imp 29427 89
all 29428
imp 29429 89
imp 29430 89
all 29431
imp 29432 89
= 29115 28604
imp 29434 89
all 29435
imp 29436 89
imp 29437 89
all 29438
imp 29439 89
imp 29068 29122
imp 29440 29441
spec 29238 5 29239
spec 29442 17 29443
= 29190 28604
imp 29445 89
all 29446
imp 29447 89
imp 29448 89
all 29449
imp 29450 89
imp 29068 29451
spec 29277 5 29278
spec 29452 127 29453
mp 29106 29454 29201
mp 29433 29444 29455
subst 722 5 1 2416 2547
subst 29299 1 5 29457 29303
mp 29426 29456 29458
intro 29459
mp 1345 29419 29460
intro 29461
intro 29462
intro 29463
gen 29464
gen 29465
gen 29466
gen 29467
gen 29468
mp 1355 29058 29469
intro 29470
* 0 17
+ 142 29472
= 29473 1
= 1281 1
= 1281 128
spec 49 1 2416
refl 1282
law 29478
subst 29476 48 0 29477 29479
subst 29475 13379 17 18631 29480
subst 29474 1282 17 29481 2416
= 1 29473
= 29473 143
spec 49 5 2416
refl 1281
law 29486
subst 29484 1280 0 29485 29487
subst 29474 18628 127 23975 29488
subst 29483 1281 127 29489 29487
subst 19487 1281 17 29482 29490
mp 19486 2416 29491
intro 29492
gen 29493
mp 1285 2416 29494
intro 29495
dne 29496
mp 37 2416 29497
intro 29498
gen 29499
mp 1288 2416 29500
intro 29501
dne 29502
intro 29503
mp 1290 2416 29504
+ 142 1280
= 29506 1282
imp 29507 89
all 29508
imp 29509 89
imp 29510 89
all 29511
imp 29512 89
+ 17 1280
= 29514 1282
imp 29515 89
all 29516
imp 29517 89
imp 29518 89
all 29519
imp 29520 89
spec 1278 0 2416
spec 29521 5 29522
subst 29513 5 1 2416 29523
intro 29524
mp 1291 29505 29525
intro 29526
gen 29527
gen 29528
mp 1296 29471 29529
intro 29530
+ 5 28774
+ 5 70
= 29532 29533
imp 29534 89
all 29535
imp 29536 89
spec 1275 0 2416
+ 1 28770
= 29539 29539
spec 29535 0 2416
refl 29539
law 29542
mp 29540 29541 29543
intro 29544
mp 29537 29538 29545
intro 29546
gen 29547
gen 29548
mp 1279 29531 29549
intro 29550
imp 1517 962
imp 136 29552
spec 229 5 2416
spec 29553 1 29554
+ 5 142
= 416 29556
imp 29557 89
all 29558
imp 29559 89
imp 29560 136
imp 838 29561
+ 5 255
= 184 29563
imp 29564 89
all 29565
imp 29566 89
imp 29567 123
imp 28272 29568
all 29569
spec 1258 17 2416
spec 29570 5 29571
spec 29562 1 29572
mp 855 29573 2416
= 128 1250
imp 29575 89
all 29576
imp 29577 89
imp 1699 20406
imp 21181 29579
spec 21775 17 21776
spec 29580 42 29581
mp 1263 29582 2416
spec 29576 1 2416
spec 18893 1 18894
mp 15843 29584 29585
intro 29586
mp 29578 29583 29587
mp 1254 29574 29588
mp 123 29555 29589
= 7 1204
imp 29591 89
all 29592
imp 29593 89
= 184 29556
imp 29595 89
all 29596
imp 29597 89
imp 29598 123
imp 831 29599
spec 29570 1 29571
spec 29600 5 29601
+ 142 814
= 28403 29603
imp 29604 89
all 29605
imp 29606 89
imp 29607 89
all 29608
imp 29609 89
imp 838 29610
= 29243 28256
imp 29612 89
all 29613
imp 29614 89
imp 29615 89
all 29616
imp 29617 89
imp 28272 29618
all 29619
spec 867 17 2416
spec 29620 5 29621
spec 29611 1 29622
mp 855 29623 2416
mp 864 29602 29624
= 128 1204
imp 29626 89
all 29627
imp 29628 89
spec 25436 23030 25437
mp 681 29630 2416
= 18 23030
spec 29627 5 2416
spec 18893 5 18894
mp 29632 29633 29634
intro 29635
mp 29629 29631 29636
mp 29594 29625 29637
mp 219 29590 29638
intro 29639
intro 29640
intro 29641
gen 29642
gen 29643
gen 29644
mp 1269 29551 29645
intro 29646
+ 1250 1
= 29648 17
imp 29649 89
all 29650
imp 29651 89
= 416 1202
imp 29653 89
all 29654
imp 29655 89
+ 1202 1
= 29657 5
imp 29658 89
all 29659
imp 29660 89
imp 29661 20406
imp 29656 29662
spec 21775 42 21776
spec 29663 5 29664
mp 1254 29665 2416
imp 201 29661
imp 831 29667
+ 21525 1
= 29669 5
imp 29670 89
all 29671
imp 29672 89
imp 201 29673
imp 28272 29674
all 29675
spec 1248 17 2416
spec 29676 1 29677
spec 29668 5 29678
mp 864 29679 29624
imp 1521 681
spec 251 5 2416
spec 29681 1 29682
mp 215 29683 2416
mp 249 29680 29684
mp 29652 29666 29685
mp 21757 21758 29686
intro 29687
dne 29688
intro 29689
intro 29690
gen 29691
gen 29692
gen 29693
mp 1259 29647 29694
intro 29695
= 128 276
imp 29697 89
all 29698
imp 29699 89
imp 20406 136
imp 29700 29701
spec 22537 6 22538
spec 29702 1 29703
spec 117 5 2416
mp 22360 29704 29705
mp 201 29706 2416
+ 127 142
+ 29708 1
= 29709 17
imp 29710 89
all 29711
imp 29712 89
= 174 17
imp 29714 89
all 29715
imp 29716 89
= 29709 150
imp 29718 89
all 29719
imp 29720 89
+ 142 255
+ 29722 1
= 29723 148
imp 29724 89
all 29725
imp 29726 89
= 149 5
imp 29728 89
all 29729
imp 29730 89
= 29723 5
imp 29732 89
all 29733
imp 29734 89
imp 29731 29735
imp 29727 29736
+ 255 392
+ 29738 1
= 29739 17
imp 29740 89
all 29741
imp 29742 89
= 29739 5
imp 29744 89
all 29745
imp 29746 89
imp 123 29747
imp 29743 29748
all 29749
spec 140 1204 2416
spec 29750 25 29751
spec 29737 5 29752
= 29723 11184
imp 29754 89
all 29755
imp 29756 89
imp 21271 29757
imp 22586 29758
= 18870 255
imp 29760 89
all 29761
imp 29762 89
= 21219 1627
imp 29764 89
all 29765
imp 29766 89
imp 123 29767
imp 29763 29768
all 29769
= 18882 127
imp 29771 89
all 29772
imp 29773 89
+ 22869 1
= 29775 150
imp 29776 89
all 29777
imp 29778 89
imp 123 29779
imp 29774 29780
all 29781
all 29782
spec 159 17 2416
spec 29783 17 29784
spec 29770 127 29785
spec 29759 1 29786
mp 24620 29787 24683
imp 207 21271
imp 14124 29789
spec 463 127 2416
spec 29790 1 29791
+ 148 814
= 813 29793
imp 29794 89
all 29795
imp 29796 89
imp 29797 89
all 29798
imp 29799 89
imp 29800 28687
imp 28687 29800
imp 29802 89
imp 29801 29803
+ 21218 1335
= 1334 29805
imp 29806 89
all 29807
imp 29808 89
imp 29809 89
all 29810
imp 29811 89
imp 29812 14124
imp 14124 29812
imp 29814 89
imp 29813 29815
imp 29816 89
+ 1223 26049
= 29251 29818
imp 29819 89
all 29820
imp 29821 89
imp 29822 89
all 29823
imp 29824 89
= 1335 5
imp 29826 89
all 29827
imp 29828 89
imp 29825 29829
imp 29829 29825
imp 29831 89
imp 29830 29832
imp 29833 89
all 29834
spec 1238 127 2416
spec 29835 17 29836
spec 29817 1 29837
mp 29801 2416 2416
intro 29839
intro 29840
mp 29804 29838 29841
intro 29842
dne 29843
= 1 150
refl 25
law 29846
subst 29845 25 5 2416 29847
subst 29098 5 25 29848 2416
mp 29800 29844 29849
mp 28687 29792 29850
mp 207 29851 2416
mp 1699 29788 29852
mp 29721 29753 29853
= 150 1
imp 29855 29731
spec 125 25 2416
spec 29856 5 29857
mp 120 29858 2416
mp 29717 29854 29859
intro 29860
imp 9618 89
imp 21772 29862
spec 204 17 2416
spec 29863 5 29864
mp 24572 29865 2416
= 18628 1
= 18628 128
subst 1160 1 0 2416 14642
subst 29868 0 1 29869 18633
subst 29867 25 5 2416 29870
subst 9618 13379 5 29871 18634
mp 37 29866 29872
intro 29873
mp 207 29861 29874
mp 29713 2416 29875
intro 29876
gen 29877
mp 122 29707 29878
intro 29879
dne 29880
intro 29881
intro 29882
gen 29883
gen 29884
gen 29885
mp 1249 29696 29886
intro 29887
imp 28694 28687
spec 810 17 2416
spec 29889 1 29890
+ 1223 845
+ 18628 847
= 29892 29893
imp 29894 89
all 29895
imp 29896 89
imp 29897 89
all 29898
imp 29899 89
+ 1204 812
+ 13379 814
= 29901 29902
imp 29903 89
all 29904
imp 29905 89
imp 29906 89
all 29907
imp 29908 89
= 823 28518
imp 29910 89
all 29911
imp 29912 89
imp 29913 89
all 29914
imp 29915 89
imp 29909 29916
+ 1202 1333
+ 1204 1335
= 29918 29919
imp 29920 89
all 29921
imp 29922 89
imp 29923 89
all 29924
imp 29925 89
imp 29926 28263
all 29927
+ 1202 28602
+ 1204 26049
= 29929 29930
imp 29931 89
all 29932
imp 29933 89
imp 29934 89
all 29935
imp 29936 89
= 29060 29259
imp 29938 89
all 29939
imp 29940 89
imp 29941 89
all 29942
imp 29943 89
imp 29937 29944
all 29945
all 29946
spec 1216 17 2416
spec 29947 1 29948
spec 29928 0 29949
spec 29917 5 29950
+ 142 127
+ 29952 812
= 29953 824
imp 29954 89
all 29955
imp 29956 89
imp 29957 89
all 29958
imp 29959 89
= 1 13379
refl 25464
law 29962
subst 29961 25464 5 25468 29963
refl 8
law 29965
spec 29611 8 29622
mp 1231 29967 2416
subst 29610 8 8 29966 29968
subst 29960 5 25464 29964 29969
mp 29900 29951 29970
mp 28391 29891 29971
intro 29972
mp 1232 2416 29973
= 29892 857
imp 29975 89
all 29976
imp 29977 89
imp 29978 89
all 29979
imp 29980 89
+ 29952 814
= 28403 29982
imp 29983 89
all 29984
imp 29985 89
imp 29986 89
all 29987
imp 29988 89
imp 29960 29989
spec 29620 8 29621
spec 29990 5 29991
+ 23226 814
= 28403 29993
imp 29994 89
all 29995
imp 29996 89
imp 29997 89
all 29998
imp 29999 89
imp 29916 29909
imp 28263 29926
all 30002
imp 29944 29937
all 30004
all 30005
spec 1221 17 2416
spec 30006 1 30007
spec 30003 0 30008
spec 30001 5 30009
spec 28695 1 28696
mp 789 30011 2416
mp 28391 30010 30012
subst 30000 8 8 29966 30013
subst 29960 25464 5 25468 30014
mp 29981 29992 30015
intro 30016
mp 1233 29974 30017
intro 30018
gen 30019
gen 30020
gen 30021
mp 1239 29888 30022
intro 30023
+ 18918 1333
+ 29708 1335
= 30025 30026
imp 30027 89
all 30028
imp 30029 89
imp 30030 89
all 30031
imp 30032 89
+ 142 392
+ 30034 28602
+ 29722 26049
= 30035 30036
imp 30037 89
all 30038
imp 30039 89
imp 30040 89
all 30041
imp 30042 89
* 392 17
+ 18918 30044
= 30045 30026
imp 30046 89
all 30047
imp 30048 89
spec 30041 5 2416
spec 30047 1 2416
= 30045 1
+ 17 813
+ 255 30044
+ 127 30054
= 30055 1
+ 17 815
+ 127 28255
= 30058 1
+ 14731 1204
+ 29708 1333
= 1 30061
= 30061 1
+ 1204 14731
+ 29708 393
= 30065 1
+ 17 23372
+ 127 22952
+ 393 128
= 30068 30069
spec 18928 14731 18929
spec 30070 127 30071
+ 17 23433
+ 127 23435
= 30074 128
refl 30073
law 30076
subst 30075 23433 23372 23440 30077
+ 127 143
= 29709 30079
spec 11391 127 11392
spec 30080 14731 30081
subst 30066 30073 30067 30078 30082
subst 30066 30067 30060 30072 30083
= 30061 29709
refl 1205
law 30086
subst 30085 814 14731 23521 30087
subst 30063 30064 30060 30084 30088
subst 30062 1205 30060 30089 30087
= 30058 128
= 28255 1
= 28255 143
refl 815
law 30094
subst 30093 814 14731 23521 30095
subst 30092 23433 23372 23440 30096
refl 30057
law 30098
subst 30091 815 23372 30097 30099
subst 30059 30067 30060 30072 30100
subst 30059 30060 1205 30090 30101
= 30055 128
refl 30053
law 30104
subst 30103 813 815 2416 30105
subst 30056 30057 1205 30102 30106
+ 485 1202
= 1 30055
+ 485 142
+ 17 30110
+ 127 22961
+ 19488 128
= 30112 30113
spec 18928 485 18929
spec 30114 142 30115
= 30054 1
+ 142 485
spec 18872 485 18873
= 30054 18870
spec 23519 5 23520
refl 813
law 30122
subst 30120 812 485 30121 30123
subst 30117 30118 30110 30119 30124
subst 30103 813 30110 30125 30105
subst 30056 30111 30108 30116 30126
subst 30109 30053 30108 30127 30105
+ 1202 485
+ 18918 19488
= 30130 1
+ 17 30118
+ 255 19488
+ 127 30133
= 30134 128
refl 30132
law 30136
subst 30135 30118 30110 30119 30137
spec 18943 485 18944
subst 30131 30132 30111 30138 30139
subst 30131 30111 30108 30116 30140
= 30045 18941
refl 1203
law 30143
subst 30142 812 485 30121 30144
subst 30052 30129 30108 30141 30145
subst 30052 30108 30053 30128 30146
subst 30052 30053 1205 30107 30147
mp 1206 30051 30148
intro 30149
mp 30049 30050 30150
intro 30151
mp 30043 2416 30152
intro 30153
gen 30154
mp 818 2416 30155
intro 30156
dne 30157
mp 30033 2416 30158
intro 30159
gen 30160
mp 821 2416 30161
intro 30162
dne 30163
intro 30164
gen 30165
gen 30166
gen 30167
gen 30168
mp 1222 30024 30169
intro 30170
= 30054 1336
imp 30172 89
all 30173
imp 30174 89
spec 29208 5 2416
spec 30173 1 2416
= 30053 30057
+ 1 30054
+ 1 28255
= 30179 30180
= 30054 28255
imp 30181 30182
+ 392 14353
+ 1 30184
= 30185 13
= 30184 5
imp 30186 30187
all 30188
spec 46 813 2416
spec 30189 815 30190
spec 30183 17 30191
= 1 30058
subst 30193 30057 30060 30101 30099
subst 30063 30060 30057 30194 30089
subst 30052 1205 30057 30195 2416
= 1 30045
subst 30197 1203 30108 30146 30144
subst 30056 30108 1203 30198 30127
subst 30056 1203 30057 30196 30199
mp 30178 30192 30200
mp 816 30177 30201
intro 30202
mp 30175 30176 30203
intro 30204
mp 29210 2416 30205
intro 30206
gen 30207
mp 1208 2416 30208
intro 30209
dne 30210
mp 1343 2416 30211
intro 30212
gen 30213
mp 1211 2416 30214
intro 30215
dne 30216
intro 30217
gen 30218
gen 30219
gen 30220
gen 30221
mp 1217 30171 30222
intro 30223
spec 28004 1 2416
subst 7292 1187 5 8678 7330
mp 1192 30225 30226
intro 30227
mp 28006 2416 30228
intro 30229
gen 30230
mp 1190 2416 30231
intro 30232
dne 30233
intro 30234
mp 1196 2416 30235
spec 19664 1 2416
subst 19908 1170 5 2416 7328
subst 962 1170 1187 7330 30238
mp 1188 30237 30239
intro 30240
mp 19666 2416 30241
intro 30242
gen 30243
mp 1194 2416 30244
intro 30245
dne 30246
intro 30247
mp 1197 30236 30248
intro 30249
gen 30250
mp 1201 30224 30251
intro 30252
= 8 51
imp 30254 89
all 30255
imp 30256 89
spec 229 1 2416
spec 228 51 30258
spec 745 51 24804
mp 1179 2416 2416
intro 30261
intro 30262
mp 1181 2416 30263
intro 30264
dne 30265
mp 1165 30266 13319
mp 1169 2416 2416
intro 30268
intro 30269
mp 1177 30267 30270
intro 30271
dne 30272
mp 1169 30260 30273
mp 30257 30259 30274
spec 28973 1 28974
mp 112 30276 24580
subst 206 0 1 2416 28766
mp 206 2416 30278
intro 30279
mp 13245 30277 30280
mp 449 30275 30281
intro 30282
intro 30283
gen 30284
gen 30285
mp 1186 30253 30286
intro 30287
= 59 163
imp 30289 89
all 30290
imp 30291 89
imp 751 482
imp 474 30293
all 30294
imp 30295 89
imp 1122 30296
imp 30297 89
imp 30298 89
imp 97 30299
imp 30300 89
= 55 127
imp 30302 89
all 30303
imp 30304 89
imp 755 482
imp 751 30306
all 30307
imp 30308 89
imp 30305 30309
imp 30310 89
imp 30311 89
imp 1122 30312
imp 30313 89
= 59 161
imp 30315 89
all 30316
imp 30317 89
= 59 946
imp 30319 89
all 30320
imp 30321 89
= 59 13614
imp 30323 89
all 30324
imp 30325 89
imp 30322 30326
imp 30318 30327
imp 30314 30328
= 55 142
imp 30330 89
all 30331
imp 30332 89
imp 885 482
imp 755 30334
all 30335
imp 30336 89
imp 30333 30337
imp 30338 89
imp 30339 89
imp 30305 30340
imp 30341 89
= 59 11475
imp 30343 89
all 30344
imp 30345 89
imp 1099 30346
imp 1104 30347
imp 30342 30348
all 30349
imp 1080 755
imp 885 30351
all 30352
imp 30353 89
imp 1072 30354
imp 30355 89
imp 30356 89
imp 1076 30357
imp 30358 89
imp 1094 1104
imp 1099 30360
imp 30359 30361
all 30362
all 30363
spec 1111 1 2416
spec 1110 5 30365
spec 30364 51 30366
spec 30350 17 30367
spec 30329 1 30368
spec 1133 1 2416
spec 1132 5 30370
mp 1145 30371 2416
mp 30301 30369 30372
= 10061 70
spec 30290 17 2416
= 1 163
refl 70
law 30377
subst 30376 70 10061 11099 30378
mp 30374 30375 30379
intro 30380
mp 30292 30373 30381
mp 1149 30382 2416
subst 460 11475 17 11483 30383
intro 30384
mp 1150 2416 30385
= 70 845
imp 30387 89
all 30388
imp 30389 89
imp 28035 30390
spec 1140 17 27048
spec 30391 5 30392
mp 751 30393 2416
intro 30394
mp 1151 30386 30395
intro 30396
intro 30397
gen 30398
gen 30399
gen 30400
mp 1158 30288 30401
intro 30402
= 847 914
imp 30404 89
all 30405
imp 30406 89
* 127 64
= 30408 69
spec 30405 64 2416
* 142 16123
= 30411 1
* 703 5
* 845 17
= 30414 10061
refl 30413
law 30416
subst 30415 703 17 2416 30417
= 1 30414
spec 11109 5 18814
subst 30419 30413 30408 30420 30417
subst 30412 30413 69 30418 30421
mp 30409 30410 30422
intro 30423
mp 30407 2416 30424
intro 30425
gen 30426
mp 780 2416 30427
intro 30428
dne 30429
intro 30430
gen 30431
gen 30432
gen 30433
mp 1142 30403 30434
intro 30435
spec 97 5 2416
mp 1122 2416 30437
spec 97 1 2416
mp 97 2416 30439
spec 1114 1 2416
spec 1113 51 30441
mp 441 30442 27381
intro 30443
intro 30444
gen 30445
mp 1125 30440 30446
intro 30447
mp 1128 30438 30448
intro 30449
intro 30450
gen 30451
gen 30452
mp 1134 30436 30453
intro 30454
spec 92 5 2416
subst 789 5 1 2416 30456
intro 30457
gen 30458
gen 30459
mp 1115 30455 30460
intro 30461
imp 721 89
= 59 19204
imp 30464 89
all 30465
imp 30466 89
= 59 1831
imp 30468 89
all 30469
imp 30470 89
* 142 550
= 59 30472
imp 30473 89
all 30474
imp 30475 89
= 59 20062
imp 30477 89
all 30478
imp 30479 89
imp 30480 474
imp 30476 30481
all 30482
imp 30483 89
imp 30471 30484
imp 30485 89
imp 30486 89
imp 30467 30487
imp 30488 89
imp 30489 89
all 30490
* 255 602
= 59 30492
imp 30493 89
all 30494
imp 30495 89
imp 30496 756
all 30497
imp 30498 89
imp 474 30499
imp 30500 89
imp 30501 89
imp 30476 30502
imp 30503 89
imp 30504 89
all 30505
imp 30506 89
spec 1047 18795 2416
spec 30507 10114 30508
= 70 13096
imp 30510 89
all 30511
imp 30512 89
= 703 1831
imp 30514 89
all 30515
imp 30516 89
= 703 19204
imp 30518 89
all 30519
imp 30520 89
mp 30486 2416 2416
intro 30522
intro 30523
mp 30488 2416 30524
intro 30525
dne 30526
mp 30483 2416 2416
intro 30528
intro 30529
mp 30485 30527 30530
intro 30531
dne 30532
spec 30482 17 30533
= 1090 1090
spec 30519 255 2416
refl 1090
law 30537
mp 30535 30536 30538
intro 30539
mp 30521 30534 30540
= 1095 1095
spec 30515 142 2416
refl 1095
law 30544
mp 30542 30543 30545
intro 30546
mp 30517 30541 30547
= 703 22908
imp 30549 89
all 30550
imp 30551 89
= 70 22908
imp 30553 89
all 30554
imp 30555 89
imp 789 28687
imp 872 30557
= 814 17
imp 30559 89
all 30560
imp 30561 89
imp 460 14124
imp 30562 30563
all 30564
spec 1052 17 2416
spec 30565 5 30566
spec 30558 13096 30567
= 703 20062
imp 30569 89
all 30570
imp 30571 89
= 703 30472
imp 30573 89
all 30574
imp 30575 89
= 59 20089
imp 30577 89
all 30578
imp 30579 89
imp 30580 751
imp 30496 30581
= 70 20062
imp 30583 89
all 30584
imp 30585 89
all 30582
imp 30587 89
imp 30586 30588
= 70 30472
imp 30590 89
all 30591
imp 30592 89
imp 30589 89
imp 30594 89
imp 30593 30595
mp 30594 2416 2416
intro 30597
intro 30598
mp 30596 2416 30599
intro 30600
dne 30601
mp 30587 2416 2416
intro 30603
intro 30604
mp 30589 30602 30605
intro 30606
dne 30607
spec 30582 17 30608
mp 30576 30609 2416
mp 30572 30610 2416
mp 781 30568 30611
= 59 22925
imp 30613 89
all 30614
imp 30615 89
* 28822 1
= 30617 812
imp 30618 89
all 30619
imp 30620 89
imp 460 30621
* 30044 1
= 30623 1333
imp 30624 89
all 30625
imp 30626 89
imp 460 30627
all 30628
spec 1061 127 2416
spec 30629 1 30630
spec 30622 142 30631
imp 21903 1080
imp 24657 30633
= 814 392
imp 30635 89
all 30636
imp 30637 89
all 30634
imp 30639 89
imp 30638 30640
= 814 550
imp 30642 89
all 30643
imp 30644 89
imp 30641 89
imp 30646 89
imp 30645 30647
mp 30646 2416 2416
intro 30649
intro 30650
mp 30648 2416 30651
intro 30652
dne 30653
mp 30639 2416 2416
intro 30655
intro 30656
mp 30641 30654 30657
intro 30658
dne 30659
spec 30634 1 30660
= 11107 30472
imp 30662 89
all 30663
imp 30664 89
imp 999 89
imp 30621 460
imp 29059 30667
imp 28574 89
imp 30627 460
imp 30669 30670
all 30671
spec 1067 127 2416
spec 30672 1 30673
spec 30668 392 30674
mp 30666 30675 2416
= 1 845
subst 30677 703 5 2416 14590
mp 30593 2416 2416
intro 30679
intro 30680
mp 30596 2416 30681
intro 30682
dne 30683
subst 30496 5 703 30678 30684
mp 30665 30676 30685
mp 21903 30661 30686
= 11107 20062
imp 30688 89
all 30689
imp 30690 89
spec 30668 255 30674
mp 30666 30692 2416
mp 30586 2416 2416
intro 30694
intro 30695
mp 30589 30602 30696
intro 30697
dne 30698
subst 30580 5 703 30678 30699
mp 30691 30693 30700
mp 1080 30687 30701
mp 885 30632 30702
subst 30616 703 5 2416 30703
mp 30556 30612 30704
mp 30552 2416 30705
intro 30706
gen 30707
mp 788 30548 30708
intro 30709
dne 30710
mp 30513 2416 30711
intro 30712
gen 30713
mp 30491 30509 30714
intro 30715
dne 30716
mp 1104 2416 30717
intro 30718
= 1 1100
= 649 0
subst 722 5 0 2416 2547
spec 49 17 2416
subst 30721 0 5 30722 30723
refl 16123
law 30725
subst 30720 16123 0 30724 30726
spec 102 1 2416
subst 460 0 16123 30727 30728
mp 1104 2416 30729
intro 30730
mp 30463 30719 30731
intro 30732
dne 30733
intro 30734
intro 30735
intro 30736
gen 30737
gen 30738
gen 30739
gen 30740
gen 30741
mp 1112 30462 30742
intro 30743
spec 779 1 2416
= 142 208
imp 30746 89
all 30747
spec 213 127 2416
mp 30666 30749 2416
= 163 17
* 163 208
= 30752 235
* 161 208
* 127 208
= 30754 30755
= 161 127
imp 30756 30757
* 2040 208
= 30759 236
= 2040 5
imp 30760 30761
all 30762
spec 244 163 2416
spec 30763 17 30764
spec 30758 1 30765
= 25780 703
* 161 255
= 30768 1
* 946 5
* 255 142
* 30771 17
= 30772 1
spec 23540 17 23541
subst 30773 161 1095 30774 2416
= 1 30772
* 22908 17
= 30777 1
* 127 18795
* 142 1090
= 30780 1
* 10114 142
spec 25770 142 25771
* 163 142
= 30768 14731
refl 30784
law 30786
subst 30785 163 10114 24339 30787
= 1 30768
spec 25782 142 25783
subst 30789 30784 30779 30790 30787
subst 30781 30784 30782 30788 30791
subst 30781 30782 23678 30783 30792
* 127 845
* 142 28822
= 30795 847
spec 23540 5 23541
refl 30794
law 30798
subst 30796 845 18795 30797 30799
= 23511 23557
spec 18812 142 18813
spec 30801 5 30802
subst 30778 30794 30779 30800 30803
subst 30778 30779 23678 30793 30804
= 30772 10061
spec 23540 127 23541
refl 30770
law 30808
subst 30806 946 13096 30807 30809
subst 30773 25032 23678 30805 30810
subst 30776 30770 23678 30811 30809
subst 30769 30782 23678 30783 30788
subst 30769 23678 30770 30812 30813
subst 30769 30770 1095 30775 30814
subst 30767 142 208 2416 30815
mp 30753 30766 30816
mp 30751 2416 30817
intro 30818
gen 30819
mp 30748 30750 30820
intro 30821
dne 30822
mp 457 30745 30823
intro 30824
mp 781 2416 30825
intro 30826
gen 30827
mp 1057 2416 30828
intro 30829
dne 30830
intro 30831
intro 30832
gen 30833
gen 30834
gen 30835
mp 1068 30744 30836
intro 30837
= 24317 161
imp 30839 89
all 30840
imp 30841 89
spec 30840 1 2416
= 30770 1
* 142 163
= 30845 847
refl 25267
law 30847
subst 30846 70 5 2416 30848
= 1 30845
= 30845 1
* 127 10061
* 142 10114
= 30853 1
* 1 914
* 5 946
= 30856 59
refl 30855
law 30858
subst 30857 914 1100 24011 30859
* 649 17
spec 18798 17 18799
* 703 17
* 845 127
= 30864 649
refl 30863
law 30866
subst 30865 703 649 18804 30867
= 1 30864
spec 11109 17 18814
subst 30869 30863 30852 30870 30867
subst 30854 30863 30861 30868 30871
subst 30854 30861 30855 30862 30872
subst 30854 30855 23658 30860 30873
subst 30846 70 10061 11099 30848
subst 30851 30852 23658 30874 30875
subst 30850 25267 23658 30876 30848
= 25032 1
* 17 649
= 30779 1
* 10061 127
spec 11090 127 11092
* 70 127
= 30784 13754
refl 30883
law 30885
subst 30884 70 10061 11099 30886
= 1 30784
spec 11106 127 11112
subst 30888 30883 30879 30889 30886
subst 30880 30883 30881 30887 30890
subst 30880 30881 23658 30882 30891
= 30794 703
refl 25012
law 30894
subst 30893 703 649 18804 30895
spec 23878 1 23879
subst 30878 25012 30879 30896 30897
subst 30878 30879 23658 30892 30898
= 30770 64
refl 1054
law 30901
subst 30900 914 1100 24011 30902
subst 30844 18158 23658 30899 30903
subst 30844 23658 25267 30877 30904
subst 30844 25267 163 30849 30905
mp 1055 30843 30906
intro 30907
mp 30842 2416 30908
intro 30909
gen 30910
mp 459 2416 30911
intro 30912
dne 30913
intro 30914
gen 30915
gen 30916
gen 30917
mp 1062 30838 30918
intro 30919
= 847 17
imp 30921 89
all 30922
imp 30923 89
= 814 127
imp 30925 89
all 30926
imp 30927 89
= 11108 17
spec 30926 59 2416
* 255 69
= 30931 1
* 28822 5
= 30933 1
= 30933 64
refl 11107
law 30936
subst 30935 845 127 2416 30937
subst 30934 703 17 2416 30938
= 1 30933
* 255 70
= 30617 30941
spec 23550 5 23551
spec 30942 1 30943
subst 30940 11107 11108 30944 30937
subst 30932 11107 17 30939 30945
mp 30929 30930 30946
intro 30947
mp 30928 2416 30948
intro 30949
gen 30950
mp 780 2416 30951
intro 30952
dne 30953
mp 30924 2416 30954
intro 30955
gen 30956
mp 780 2416 30957
intro 30958
dne 30959
intro 30960
intro 30961
gen 30962
gen 30963
gen 30964
mp 1053 30920 30965
intro 30966
imp 885 756
all 30968
imp 30969 89
imp 474 30970
imp 30971 89
imp 30972 89
imp 755 30973
imp 30974 89
imp 30975 89
all 30976
imp 30977 89
imp 24620 30978
imp 22524 1042
all 30980
spec 1045 5 2416
spec 30981 5 30982
spec 30979 1 30983
mp 21712 30984 21714
gen 30985
gen 30986
mp 1048 30967 30987
intro 30988
= 25 276
imp 30990 89
all 30991
imp 30992 89
imp 30993 1042
all 30994
all 30995
imp 1045 30996
all 30997
= 25 0
imp 30999 89
all 31000
imp 31001 89
imp 31002 1042
all 31003
all 31004
ind 1045
imp 751 666
all 31007
imp 31008 89
imp 92 31009
imp 31010 89
imp 31011 89
imp 474 31012
imp 31013 89
spec 1040 1 2416
imp 18580 89
all 31016
imp 31017 89
imp 751 751
imp 474 31019
all 31020
imp 31021 89
imp 31018 31022
imp 31023 89
imp 31024 89
imp 460 31025
imp 31026 89
spec 664 5 2416
mp 31002 31028 2416
subst 722 5 0 31029 2547
spec 674 1 2416
subst 31027 0 5 31030 31031
mp 31014 31015 31032
intro 31033
intro 31034
gen 31035
gen 31036
mp 31005 31006 31037
imp 696 1160
= 704 17
imp 31040 89
all 31041
imp 31042 89
imp 31043 89
imp 681 31044
imp 31045 89
imp 702 31046
imp 31047 89
imp 31039 31048
imp 31049 89
imp 31050 89
all 31051
spec 742 5 28064
imp 1029 89
all 31054
imp 31055 89
imp 902 89
all 31057
imp 21980 1042
imp 19812 1042
all 31060
spec 31061 1 2416
spec 31059 17 31062
spec 745 127 24804
= 128 253
imp 31065 89
all 31066
imp 31067 89
spec 25436 276 25437
mp 31047 2416 2416
intro 31070
intro 31071
mp 31049 2416 31072
intro 31073
dne 31074
mp 702 31075 29025
mp 681 2416 2416
intro 31077
intro 31078
mp 31045 31076 31079
intro 31080
dne 31081
mp 681 31069 31082
mp 31068 31083 2416
mp 24598 31064 31084
mp 1551 31063 31085
imp 1080 886
all 31087
imp 31088 89
imp 755 31089
imp 31090 89
imp 31091 89
imp 885 31092
imp 31093 89
imp 31094 89
all 31095
imp 31096 89
spec 31095 1 2416
= 17 127
imp 1297 31099
+ 814 127
= 31101 142
imp 31102 89
all 31103
imp 31104 89
imp 31105 89
imp 945 31106
imp 31107 89
imp 1303 31108
imp 31109 89
imp 31100 31110
imp 31111 89
imp 1080 474
imp 755 31113
all 31114
imp 31115 89
imp 885 31116
imp 31117 89
imp 31118 89
imp 751 31119
imp 31120 89
imp 31121 31094
imp 31112 31122
imp 28574 28955
= 28577 255
imp 31125 89
all 31126
imp 31127 89
imp 31128 89
imp 1746 31129
imp 31130 89
imp 21899 31131
imp 31132 89
imp 31124 31133
imp 31134 89
imp 21903 474
imp 751 31136
all 31137
imp 31138 89
imp 1080 31139
imp 31140 89
imp 31141 89
imp 474 31142
imp 31143 89
imp 21903 31113
all 31145
imp 31146 89
imp 885 31147
imp 31148 89
imp 31149 89
imp 1080 31150
imp 31151 89
imp 31144 31152
imp 31135 31153
all 31154
imp 28621 1000
= 28623 127
imp 31157 89
all 31158
imp 31159 89
imp 31160 89
imp 601 31161
imp 31162 89
imp 24653 31163
imp 31164 89
imp 31156 31165
imp 31166 89
imp 24657 474
imp 751 31168
all 31169
imp 31170 89
imp 21903 31171
imp 31172 89
imp 31173 89
imp 474 31174
imp 31175 89
imp 24657 765
all 31177
imp 31178 89
imp 751 31179
imp 31180 89
imp 31181 89
imp 21903 31182
imp 31183 89
imp 31176 31184
imp 31167 31185
all 31186
all 31187
spec 1034 127 2416
spec 31188 17 31189
spec 31155 5 31190
spec 31123 1 31191
mp 1021 31192 2416
mp 902 31193 2416
mp 1029 31098 31194
intro 31195
mp 31097 2416 31196
intro 31197
gen 31198
mp 31058 31086 31199
intro 31200
dne 31201
mp 31056 2416 31202
intro 31203
gen 31204
mp 31052 31053 31205
intro 31206
dne 31207
mp 1042 2416 31208
intro 31209
subst 31027 0 5 30722 31031
mp 31014 31015 31211
intro 31212
mp 1042 2416 31213
intro 31214
mp 30463 31210 31215
intro 31216
dne 31217
intro 31218
gen 31219
gen 31220
intro 31221
gen 31222
mp 30998 31038 31223
mp 1046 30989 31224
intro 31225
imp 885 31113
all 31227
imp 31228 89
imp 885 31229
imp 31230 89
imp 31231 89
imp 755 31232
imp 31233 89
imp 31234 31094
imp 1080 756
all 31236
imp 31237 89
imp 474 31238
imp 31239 89
imp 31240 89
imp 885 31241
imp 31242 89
imp 751 31113
all 31244
imp 31245 89
imp 885 31246
imp 31247 89
imp 31248 89
imp 474 31249
imp 31250 89
imp 31243 31251
all 31252
spec 776 17 2416
spec 31253 127 31254
spec 31235 1 31255
= 823 29603
imp 31257 89
all 31258
imp 31259 89
imp 31260 89
all 31261
imp 31262 89
= 28255 29099
imp 31264 89
all 31265
imp 31266 89
imp 31267 89
all 31268
imp 31269 89
imp 31121 31234
imp 31270 31271
= 29211 29259
imp 31273 89
all 31274
imp 31275 89
imp 31276 89
all 31277
imp 31278 89
imp 885 31136
all 31280
imp 31281 89
imp 1080 31282
imp 31283 89
imp 31284 89
imp 755 31285
imp 31286 89
imp 31287 31144
imp 31279 31288
all 31289
+ 142 26060
= 31291 29125
imp 31292 89
all 31293
imp 31294 89
imp 31295 89
all 31296
imp 31297 89
imp 755 31168
all 31299
imp 31300 89
imp 21903 31301
imp 31302 89
imp 31303 89
imp 751 31304
imp 31305 89
imp 31306 31176
imp 31298 31307
all 31308
all 31309
spec 907 127 2416
spec 31310 5 31311
spec 31290 17 31312
spec 31272 1 31313
imp 1297 697
= 1321 142
imp 31316 89
all 31317
imp 31318 89
imp 31319 89
imp 955 31320
imp 31321 89
imp 1303 31322
imp 31323 89
imp 31315 31324
imp 31325 89
= 29243 29099
imp 31327 89
all 31328
imp 31329 89
imp 31330 89
all 31331
imp 31332 89
imp 31326 31333
spec 28446 127 28447
spec 31334 5 31335
mp 1021 31336 2416
mp 31263 31314 31337
mp 902 31338 2416
mp 894 31256 31339
intro 31340
intro 31341
gen 31342
gen 31343
gen 31344
gen 31345
mp 1035 31226 31346
intro 31347
+ 163 1
= 31349 142
imp 31350 89
imp 913 31351
imp 31352 89
imp 31353 89
all 31354
imp 31355 89
imp 702 31356
imp 31357 89
imp 28456 31358
imp 31359 89
imp 31360 89
all 31361
imp 27523 89
imp 681 31363
imp 31364 89
imp 31365 89
all 31366
imp 31367 89
imp 727 31368
imp 31369 89
imp 932 31370
imp 31371 89
imp 31372 89
all 31373
imp 31374 89
spec 940 17 2416
spec 31375 5 31376
= 846 28416
imp 31378 89
all 31379
imp 31380 89
imp 31381 89
all 31382
imp 31383 89
spec 31382 1 2416
+ 127 28774
= 29533 31386
spec 989 0 2416
= 800 1
+ 163 17
= 31390 1
* 127 0
+ 142 31392
= 1 31393
= 31393 1
= 31393 143
mul0 17
law 31397
refl 31386
law 31399
subst 31396 28774 0 31398 31400
subst 31395 18628 127 23975 31401
subst 31394 31386 127 31402 31400
= 162 255
imp 31404 89
imp 955 31405
imp 31406 89
imp 31407 89
all 31408
imp 31409 89
imp 1005 31410
imp 31411 89
imp 28743 31412
imp 31413 89
imp 999 2540
= 28476 255
imp 31416 89
all 31417
imp 31418 89
imp 31419 89
imp 913 31420
imp 31421 89
imp 1005 31422
imp 31423 89
imp 31415 31424
imp 31425 89
imp 31426 31350
imp 31414 31427
imp 1297 721
+ 28822 1
= 31430 392
imp 31431 89
imp 22820 31432
imp 31433 89
imp 31434 89
all 31435
imp 31436 89
imp 1303 31437
imp 31438 89
imp 31429 31439
imp 31440 89
imp 1297 2556
= 1321 392
imp 31443 89
all 31444
imp 31445 89
imp 31446 89
imp 955 31447
imp 31448 89
imp 1303 31449
imp 31450 89
imp 31442 31451
imp 31452 89
imp 31453 957
imp 31441 31454
all 31455
= 915 550
imp 31457 89
imp 913 31458
imp 31459 89
imp 31460 89
all 31461
imp 31462 89
imp 702 31463
imp 31464 89
imp 909 31465
imp 31466 89
imp 696 10054
= 704 550
imp 31469 89
all 31470
imp 31471 89
imp 31472 89
imp 681 31473
imp 31474 89
imp 702 31475
imp 31476 89
imp 31468 31477
imp 31478 89
= 682 392
imp 31479 31480
imp 31467 31481
all 31482
all 31483
spec 985 127 2416
spec 31484 17 31485
spec 31456 1 31486
spec 31428 5 31487
mp 31360 31488 2416
mp 1368 31489 2416
subst 31391 127 31386 31403 31490
+ 10061 5
= 1 31390
= 31390 42
refl 728
law 31495
subst 31494 70 10061 11099 31496
subst 31493 728 31492 31497 31496
+ 5 10061
spec 15843 10061 15844
= 800 25
refl 29533
law 31502
subst 31501 70 10061 11099 31503
subst 31389 31499 31492 31500 31504
subst 31389 31492 728 31498 31505
subst 31389 728 31386 31491 31506
mp 31387 31388 31507
intro 31508
mp 991 31385 31509
intro 31510
mp 31384 2416 31511
intro 31512
gen 31513
mp 31362 31377 31514
intro 31515
dne 31516
intro 31517
gen 31518
gen 31519
gen 31520
mp 998 31348 31521
intro 31522
imp 999 696
+ 946 1
= 31525 255
imp 31526 89
imp 955 31527
imp 31528 89
imp 31529 89
all 31530
imp 31531 89
imp 1005 31532
imp 31533 89
imp 31524 31534
imp 31535 89
imp 31426 919
imp 31536 31537
imp 1005 31538
imp 31453 960
imp 31441 31540
imp 1303 31541
all 31542
imp 31480 89
imp 681 31544
imp 31545 89
imp 31479 31546
imp 31467 31547
imp 702 31548
all 31549
all 31550
spec 979 127 2416
spec 31551 17 31552
spec 31543 5 31553
spec 31539 1 31554
mp 702 31555 29025
mp 926 31556 2416
mp 715 31557 2416
mp 683 2416 2416
intro 31559
intro 31560
mp 685 31558 31561
intro 31562
dne 31563
mp 683 2416 31564
intro 31565
= 1610 1
spec 3 1 2416
= 1610 13
= 914 1
= 914 10061
subst 31571 17 0 2416 27363
subst 31570 1280 0 29485 31572
refl 682
law 31574
subst 31569 69 0 31573 31575
subst 31567 2 1 31568 31576
subst 31567 1 127 29036 31577
mp 683 2416 31578
intro 31579
mp 1063 31566 31580
intro 31581
dne 31582
intro 31583
intro 31584
gen 31585
gen 31586
gen 31587
gen 31588
mp 986 31523 31589
intro 31590
mp 923 2416 2416
intro 31592
intro 31593
mp 925 2416 31594
intro 31595
dne 31596
mp 702 31597 2416
= 1610 142
imp 31599 89
imp 1009 31600
imp 31601 89
+ 30771 1
= 31603 392
imp 31604 89
imp 22820 31605
imp 31606 89
imp 1000 89
imp 9618 31608
= 27351 255
imp 31610 89
imp 1307 31611
imp 31612 89
+ 30771 17
= 31614 392
imp 31615 89
imp 29072 31616
imp 31617 89
imp 28832 28875
imp 31618 31619
= 254 550
imp 31621 89
all 31622
imp 31623 89
* 392 255
+ 31625 127
= 31626 550
imp 31627 89
imp 31624 31628
imp 31629 89
= 255 5
imp 31631 29862
imp 31632 89
imp 28851 31633
imp 31630 31634
all 31635
* 550 392
+ 31637 17
= 31638 602
imp 31639 89
imp 21560 31640
imp 31641 89
= 392 5
imp 31643 963
imp 31644 89
imp 28872 31645
imp 31642 31646
all 31647
all 31648
spec 28898 127 28914
spec 31649 5 31650
spec 31636 1 31651
spec 31620 17 31652
mp 31613 31653 2416
mp 28810 31654 2416
mp 1000 2416 2416
intro 31656
intro 31657
mp 31609 31655 31658
intro 31659
dne 31660
subst 31607 5 17 31661 2416
intro 31662
mp 28810 31663 28930
mp 951 2416 31664
intro 31665
gen 31666
mp 28804 2416 31667
intro 31668
dne 31669
intro 31670
mp 28805 31671 28944
intro 31672
mp 1009 31673 28952
intro 31674
mp 1005 28965 2416
mp 28808 31675 31676
intro 31677
mp 916 2416 2416
intro 31679
intro 31680
mp 918 2416 31681
intro 31682
dne 31683
mp 916 31678 31684
intro 31685
mp 913 2416 2416
intro 31687
intro 31688
mp 918 2416 31689
intro 31690
dne 31691
mp 913 31686 31692
intro 31693
mp 919 31694 2416
mp 31602 2416 31695
intro 31696
gen 31697
mp 921 31598 31698
intro 31699
dne 31700
intro 31701
intro 31702
intro 31703
gen 31704
gen 31705
gen 31706
gen 31707
mp 980 31591 31708
intro 31709
= 255 208
imp 31711 89
all 31712
spec 676 142 2416
spec 28344 142 28345
mp 22590 31715 28355
intro 28928
intro 31717
mp 950 2416 31718
intro 31719
dne 31720
mp 945 31716 31721
mp 1303 31714 31722
= 142 17
imp 961 89
imp 31724 31725
imp 31726 89
= 254 6
imp 31728 89
all 31729
imp 31730 89
* 208 142
+ 31732 127
= 31733 392
imp 31734 89
imp 31731 31735
imp 31736 89
* 208 17
+ 31738 5
= 31739 392
imp 31740 89
imp 188 31741
imp 31742 89
= 18870 127
imp 31744 89
all 31745
imp 31746 89
imp 19679 28852
imp 19816 31748
spec 229 142 2416
spec 31749 17 31750
= 416 183
imp 31752 89
all 31753
imp 31754 89
+ 24554 17
= 31756 550
+ 58 142
= 31758 550
imp 31759 1551
imp 31757 31760
imp 31755 31761
= 254 276
imp 31763 89
all 31764
imp 31765 89
+ 25714 127
= 31767 602
+ 26218 255
= 31769 602
imp 31770 219
imp 31768 31771
imp 31766 31772
all 31773
= 2217 253
imp 31775 89
all 31776
imp 31777 89
+ 1908 142
= 31779 1785
= 282 1785
imp 31781 219
imp 31780 31782
imp 31778 31783
all 31784
all 31785
= 262 9756
= 265 9756
imp 31788 219
imp 31787 31789
imp 260 31790
all 31791
all 31792
all 31793
= 262 9880
= 265 9880
imp 31796 219
imp 31795 31797
imp 260 31798
all 31799
all 31800
all 31801
all 31802
spec 274 392 2416
spec 31803 1 31804
spec 31794 5 31805
spec 31786 127 31806
spec 31774 17 31807
spec 31762 142 31808
mp 188 31809 2416
mp 31740 31810 2416
mp 31734 31811 2416
mp 31747 31751 31812
= 2217 183
imp 31814 89
all 31815
imp 31816 89
+ 22413 142
= 31818 550
+ 58 17
= 31820 550
imp 31821 19679
imp 31819 31822
imp 31817 31823
= 9582 276
imp 31825 89
all 31826
imp 31827 89
+ 25714 255
= 31829 602
+ 26218 127
= 31831 602
imp 31832 219
imp 31830 31833
imp 31828 31834
all 31835
= 13903 253
imp 31837 89
all 31838
imp 31839 89
+ 1908 392
= 31841 1785
imp 31842 31782
imp 31840 31843
all 31844
all 31845
spec 31794 127 31805
spec 31846 5 31847
spec 31836 142 31848
spec 31824 17 31849
mp 31731 31850 2416
mp 31734 31851 2416
mp 31740 31852 2416
mp 22528 31813 31853
mp 31724 2416 31854
+ 31732 5
= 31733 31856
= 23024 42
imp 31858 31724
= 18871 13
imp 31860 31631
all 31861
spec 46 127 2416
spec 31862 5 31863
spec 31859 31732 31864
= 31818 1
= 31756 31820
subst 2556 142 17 31854 2558
refl 31739
law 31869
subst 31867 17 142 31868 31870
= 1 31756
subst 31872 31739 392 2416 31870
subst 20742 31739 31856 31871 31873
subst 31866 392 31856 31874 2416
mp 31857 31865 31875
mp 961 31855 31876
intro 31877
intro 31878
mp 31740 2416 2416
intro 31880
intro 31881
mp 31742 2416 31882
intro 31883
dne 31884
mp 31740 31879 31885
intro 31886
mp 188 2416 2416
intro 31888
intro 31889
mp 31742 2416 31890
intro 31891
dne 31892
mp 188 31887 31893
intro 31894
+ 649 17
= 31896 550
imp 31897 89
imp 20406 31898
imp 31899 89
subst 31900 255 208 2416 2416
mp 31743 31895 31901
intro 31902
mp 31734 2416 2416
intro 31904
intro 31905
mp 31736 2416 31906
intro 31907
dne 31908
mp 31734 31903 31909
intro 31910
mp 31731 2416 2416
intro 31912
intro 31913
mp 31736 2416 31914
intro 31915
dne 31916
mp 31731 31911 31917
intro 31918
= 2217 5
imp 31920 89
all 31921
imp 31922 89
+ 14731 142
= 31924 550
imp 31925 89
imp 31923 31926
imp 31927 89
subst 31928 255 208 2416 2416
mp 31737 31919 31929
mp 31727 2416 31930
intro 31931
gen 31932
mp 31713 31723 31933
intro 31934
dne 31935
intro 31936
intro 31937
gen 31938
gen 31939
gen 31940
gen 31941
gen 31942
gen 31943
mp 973 31710 31944
intro 31945
= 682 142
imp 31947 89
imp 681 31948
imp 31949 89
imp 31950 89
all 31951
imp 31952 89
imp 31953 89
all 31954
imp 31955 89
imp 449 31956
spec 694 5 2416
spec 31957 1 31958
mp 449 31959 30281
imp 31362 89
imp 960 89
all 31962
imp 31963 89
imp 1005 31964
imp 31965 89
imp 28475 31966
imp 31967 89
imp 31968 89
all 31969
imp 31970 89
spec 31969 5 2416
imp 919 31536
imp 960 31441
all 31974
imp 31546 31467
all 31976
all 31977
spec 930 127 2416
spec 31978 17 31979
spec 31975 5 31980
spec 31973 1 31981
mp 686 31982 2416
mp 926 31972 31983
intro 31984
mp 31971 2416 31985
intro 31986
gen 31987
mp 688 2416 31988
intro 31989
dne 31990
mp 31961 2416 31991
intro 31992
gen 31993
mp 691 31960 31994
intro 31995
dne 31996
mp 939 2416 31997
intro 31998
imp 206 28716
+ 28770 1
= 32001 17
imp 32002 89
imp 249 32003
imp 32004 89
imp 32005 89
all 32006
imp 32007 89
imp 449 32008
imp 32009 89
imp 32000 32010
imp 32011 89
spec 937 0 2416
mp 32000 2416 28767
spec 13246 1 13247
mp 449 32015 2416
mp 13244 32016 29869
intro 32017
dne 32018
intro 32019
mp 32009 32014 32020
intro 32021
mp 32012 32013 32022
intro 32023
mp 939 2416 32024
intro 32025
mp 207 31999 32026
intro 32027
dne 32028
gen 32029
gen 32030
mp 941 31946 32031
intro 32032
spec 13246 17 13247
imp 201 449
imp 27035 32035
spec 13269 208 13270
spec 32036 17 32037
spec 28351 1 28352
mp 112 32039 24580
mp 520 32038 32040
mp 685 2416 31079
intro 32042
dne 32043
mp 681 32041 32044
mp 702 32034 32045
subst 697 17 0 2416 2537
mp 29018 32046 32047
intro 32048
dne 32049
intro 32050
mp 909 2416 32051
spec 920 1 2416
mp 686 32053 2416
intro 32054
intro 32055
mp 923 32052 32056
intro 32057
intro 32058
gen 32059
gen 32060
gen 32061
gen 32062
mp 931 32033 32063
intro 32064
spec 810 1 2416
spec 809 5 32066
= 1402 28114
imp 32068 89
all 32069
imp 32070 89
imp 32071 89
all 32072
imp 32073 89
+ 142 70
= 28113 32075
imp 32076 89
all 32077
imp 32078 89
imp 32079 89
all 32080
imp 32081 89
= 28376 28192
imp 32083 89
all 32084
imp 32085 89
imp 32086 89
all 32087
imp 32088 89
= 28229 1270
imp 32090 89
all 32091
imp 32092 89
imp 32093 89
all 32094
imp 32095 89
= 28376 1270
imp 32097 89
all 32098
imp 32099 89
imp 32100 89
all 32101
imp 32102 89
imp 32096 32103
imp 32089 32104
= 28395 857
imp 32106 89
all 32107
imp 32108 89
imp 32109 89
all 32110
imp 32111 89
imp 855 28402
imp 32112 32113
all 32114
spec 843 1 2416
spec 842 5 32116
spec 32115 17 32117
spec 32105 0 32118
imp 32096 28199
spec 867 1 2416
spec 866 17 32121
spec 32120 5 32122
= 70 255
imp 32124 89
all 32125
imp 32126 89
imp 29098 32096
imp 32127 32128
= 703 392
imp 32130 89
all 32131
imp 32132 89
imp 29258 855
imp 32133 32134
all 32135
spec 877 1 2416
spec 876 127 32137
spec 32136 17 32138
spec 32129 5 32139
mp 891 2416 2416
intro 32141
intro 32142
mp 893 2416 32143
intro 32144
dne 32145
mp 755 2416 2416
intro 32147
intro 32148
mp 890 32146 32149
intro 32150
dne 32151
mp 755 32140 32152
mp 822 32153 2416
mp 1410 32123 32154
mp 32082 32119 32155
spec 880 1 2416
spec 879 17 32157
mp 751 2416 2416
intro 32159
intro 32160
mp 893 2416 32161
intro 32162
dne 32163
mp 751 32158 32164
mp 32074 32156 32165
mp 28121 32067 32166
mp 474 2416 32167
mp 755 2416 32152
imp 1080 751
imp 885 32170
all 32171
imp 32172 89
imp 32127 32173
imp 32174 89
imp 32175 89
imp 28035 32176
mp 32175 2416 2416
intro 32178
intro 32179
mp 32177 2416 32180
intro 32181
dne 32182
mp 32172 2416 2416
intro 32184
intro 32185
mp 32174 32183 32186
intro 32187
dne 32188
spec 32171 1 32189
+ 255 69
= 32191 28114
imp 32192 89
all 32193
imp 32194 89
imp 32195 89
all 32196
imp 32197 89
spec 809 127 32066
= 32191 32075
imp 32200 89
all 32201
imp 32202 89
imp 32203 89
all 32204
imp 32205 89
+ 392 163
= 32207 28192
imp 32208 89
all 32209
imp 32210 89
imp 32211 89
all 32212
imp 32213 89
= 32207 1270
imp 32215 89
all 32216
imp 32217 89
imp 32218 89
all 32219
imp 32220 89
imp 32096 32221
imp 32214 32222
+ 550 845
= 32224 857
imp 32225 89
all 32226
imp 32227 89
imp 32228 89
all 32229
imp 32230 89
= 32224 848
imp 32232 89
all 32233
imp 32234 89
imp 32235 89
all 32236
imp 32237 89
imp 855 32238
imp 32231 32239
all 32240
spec 842 127 32116
spec 32241 17 32242
spec 32223 0 32243
= 1402 29394
imp 32245 89
all 32246
imp 32247 89
imp 32248 89
all 32249
imp 32250 89
spec 32120 127 32122
= 70 392
imp 32253 89
all 32254
imp 32255 89
imp 29218 32096
imp 32256 32257
= 703 550
imp 32259 89
all 32260
imp 32261 89
imp 29084 855
imp 32262 32263
all 32264
spec 876 142 32137
spec 32265 17 32266
spec 32258 127 32267
mp 885 32268 2416
imp 29122 29197
spec 29277 127 29278
spec 32270 17 32271
mp 1343 32272 2416
mp 31270 32269 32273
mp 32251 32252 32274
mp 32206 32244 32275
mp 751 32158 2416
mp 32074 32276 32277
mp 32198 32199 32278
mp 755 32190 32279
mp 885 32280 2416
intro 32281
intro 32282
gen 32283
mp 896 32169 32284
intro 32285
mp 899 32168 32286
intro 32287
intro 32288
intro 32289
gen 32290
gen 32291
gen 32292
gen 32293
mp 908 32065 32294
intro 32295
= 846 28384
imp 32297 89
all 32298
imp 32299 89
imp 32300 89
all 32301
imp 32302 89
+ 17 31392
= 32304 801
imp 32305 89
all 32306
imp 32307 89
spec 32301 0 2416
= 29532 28114
spec 32306 1 2416
= 32304 1
= 163 1
+ 0 163
= 1 32314
= 32314 1
+ 0 10061
spec 3 10061 2416
= 32314 2
refl 28114
law 32320
subst 32319 70 10061 11099 32321
subst 32316 32317 10061 32318 32322
subst 32315 28114 10061 32323 32321
subst 32313 10061 28114 32324 11099
subst 30376 70 5 2416 30378
subst 962 70 28114 32325 32326
= 32304 25
refl 29532
law 32329
subst 32328 28774 0 31398 32330
subst 32312 25464 5 25468 32331
subst 32312 5 28114 32327 32332
mp 32310 32311 32333
intro 32334
mp 32308 32309 32335
intro 32336
mp 32303 2416 32337
intro 32338
gen 32339
mp 459 2416 32340
intro 32341
dne 32342
intro 32343
gen 32344
gen 32345
mp 881 32296 32346
intro 32347
= 29211 28604
imp 32349 89
all 32350
imp 32351 89
imp 32352 89
all 32353
imp 32354 89
+ 392 26060
+ 255 26082
= 32356 32357
imp 32358 89
all 32359
imp 32360 89
imp 32361 89
all 32362
imp 32363 89
* 550 914
+ 255 32365
= 32366 28604
imp 32367 89
all 32368
imp 32369 89
spec 32362 69 2416
* 392 69
+ 142 32372
* 392 70
+ 127 32374
= 32373 32375
spec 32368 70 2416
= 32366 1
* 30044 5
+ 142 32379
* 14353 17
+ 255 32381
= 32382 1
+ 127 30623
* 14353 5
+ 142 32385
= 32386 1
* 1 19488
+ 32388 127
* 550 163
+ 142 32390
= 1 32391
= 32391 1
+ 127 32388
spec 23438 32388 23439
= 32391 143
= 32390 1
* 392 10061
* 550 10114
= 32399 1
* 1 30044
* 5 14353
= 32402 59
spec 26050 17 26051
refl 32401
law 32405
subst 32403 30044 19488 32404 32406
* 18668 17
* 551 1
* 5 26049
= 32409 32410
spec 85 392 11091
spec 32411 17 32412
* 1335 17
* 28602 127
= 32415 649
spec 26050 1 26051
refl 32414
law 32418
subst 32416 1335 18668 32417 32419
= 1 32415
* 28602 1
* 550 59
= 32422 32423
spec 26064 1 26065
spec 32424 17 32425
subst 32421 32414 32398 32426 32419
subst 32400 32414 32408 32420 32427
subst 32400 32408 32401 32413 32428
subst 32400 32401 32388 32407 32429
= 32390 26049
refl 32374
law 32432
subst 32431 70 10061 11099 32433
subst 32397 32398 32388 32430 32434
refl 32375
law 32436
subst 32396 32374 32388 32435 32437
subst 32393 32394 32389 32395 32438
subst 32392 32375 32389 32439 32437
= 32386 143
= 32385 1
* 19488 1
* 19232 5
= 32444 1
* 17 18668
* 127 551
= 32447 1
* 10061 392
spec 11090 392 11092
* 70 392
* 163 550
= 32452 18691
refl 32451
law 32454
subst 32453 70 10061 11099 32455
= 1 32452
spec 11106 392 11112
subst 32457 32451 32446 32458 32455
subst 32448 32451 32449 32456 32459
subst 32448 32449 32388 32450 32460
* 17 1335
* 127 28602
= 32463 703
refl 32462
law 32465
subst 32464 1335 18668 32417 32466
* 19232 1
* 127 26049
= 32468 32469
spec 11110 392 11111
spec 32470 1 32471
subst 32445 32462 32446 32467 32472
subst 32445 32446 32388 32461 32473
= 32385 64
refl 30623
law 32476
subst 32475 30044 19488 32404 32477
subst 32442 32443 32388 32474 32478
refl 32384
law 32480
subst 32441 30623 32388 32479 32481
subst 32387 32394 32389 32395 32482
subst 32387 32389 32375 32440 32483
+ 142 64
= 28255 32485
= 1 14353
refl 30044
law 32488
subst 32487 30044 255 2416 32489
subst 32486 255 30044 32490 30095
subst 30092 32384 32375 32484 32491
subst 30117 815 32375 32492 2416
+ 255 10061
= 32382 32494
refl 32380
law 32496
subst 32495 30044 255 2416 32497
subst 32383 813 32375 32493 32498
* 5 19488
+ 32500 142
= 1 32382
+ 142 32500
spec 18872 32500 18873
= 32382 18870
= 32381 1
* 19488 5
* 19232 17
= 32508 1
* 17 393
* 127 22989
= 32511 1
* 16123 392
spec 25013 392 25014
* 69 392
* 914 550
= 32516 18691
refl 32515
law 32518
subst 32517 69 16123 25135 32519
= 1 32516
spec 25268 392 25269
subst 32521 32515 32510 32522 32519
subst 32512 32515 32513 32520 32523
subst 32512 32513 32500 32514 32524
* 17 1333
* 550 17
* 127 32527
= 32528 703
spec 26050 5 26051
refl 32526
law 32531
subst 32529 1333 393 32530 32532
spec 32470 5 32471
subst 32509 32526 32510 32533 32534
subst 32509 32510 32500 32525 32535
= 32381 10061
refl 32379
law 32538
subst 32537 30044 19488 32404 32539
subst 32506 32507 32500 32536 32540
subst 32505 32379 32500 32541 32497
subst 32383 32503 32501 32504 32542
subst 32502 32380 32501 32543 32497
= 32366 18870
= 32365 1
* 392 16123
* 550 1100
= 32548 1
* 5 30044
* 17 14353
= 32551 70
refl 32550
law 32553
subst 32552 30044 19488 32404 32554
* 393 17
* 22989 1
* 17 26049
= 32557 32558
spec 17112 392 17113
spec 32559 17 32560
* 1333 17
* 32527 127
= 32563 649
refl 32562
law 32565
subst 32564 1333 393 32530 32566
= 1 32563
* 32527 1
* 550 70
= 32569 32570
spec 26064 5 26065
spec 32571 17 32572
subst 32568 32562 32547 32573 32566
subst 32549 32562 32556 32567 32574
subst 32549 32556 32550 32561 32575
subst 32549 32550 32500 32555 32576
= 32365 26049
refl 32372
law 32579
subst 32578 69 16123 25135 32580
subst 32546 32547 32500 32577 32581
refl 32373
law 32583
subst 32545 32372 32500 32582 32584
subst 32378 32503 32501 32504 32585
subst 32378 32501 32380 32544 32586
subst 32378 32380 32375 32499 32587
mp 32376 32377 32588
intro 32589
mp 32370 32371 32590
intro 32591
mp 32364 2416 32592
intro 32593
gen 32594
mp 818 2416 32595
intro 32596
dne 32597
mp 32355 2416 32598
intro 32599
gen 32600
mp 821 2416 32601
intro 32602
dne 32603
mp 28263 2416 32604
intro 32605
gen 32606
mp 871 2416 32607
intro 32608
dne 32609
intro 32610
intro 32611
gen 32612
gen 32613
gen 32614
gen 32615
mp 878 32348 32616
intro 32617
spec 31268 1 2416
= 848 846
spec 31258 5 2416
+ 142 28822
= 1 32622
refl 846
law 32624
subst 32623 846 848 2416 32625
mp 32620 32621 32626
intro 32627
mp 31260 32619 32628
intro 32629
mp 31270 2416 32630
intro 32631
gen 32632
mp 851 2416 32633
intro 32634
dne 32635
mp 31263 2416 32636
intro 32637
gen 32638
mp 854 2416 32639
intro 32640
dne 32641
intro 32642
gen 32643
gen 32644
gen 32645
mp 868 32618 32646
intro 32647
= 29221 32357
imp 32649 89
all 32650
imp 32651 89
imp 32652 89
all 32653
imp 32654 89
+ 602 29143
+ 392 29145
= 32656 32657
imp 32658 89
all 32659
imp 32660 89
imp 32661 89
all 32662
imp 32663 89
* 602 148
+ 550 32665
= 32666 32357
imp 32667 89
all 32668
imp 32669 89
spec 32662 150 2416
* 550 150
+ 392 32672
* 550 25
+ 142 32674
= 32673 32675
spec 32668 25 2416
= 32666 1
+ 30184 28602
* 602 142
+ 550 32680
* 602 17
+ 32681 32682
= 32683 1
+ 255 32527
+ 32685 28602
+ 392 14408
+ 32687 32682
= 32688 1
+ 29211 32527
+ 392 32682
+ 32691 14408
= 32692 1
+ 28604 32527
+ 28652 14408
= 32695 1
+ 22989 142
+ 18691 32697
* 602 150
+ 255 32699
= 1 32700
= 32700 1
+ 18691 22989
+ 142 32703
* 127 602
+ 603 32705
+ 255 32706
= 32707 1
+ 142 22989
+ 18691 32709
+ 255 32705
+ 603 32711
+ 603 1
= 32712 32713
spec 18872 22989 18873
refl 32710
law 32716
subst 32714 32709 32697 32715 32717
+ 255 32713
+ 603 18870
= 32719 32720
spec 18885 18691 18886
spec 32721 22989 32722
subst 32708 32710 32698 32718 32723
= 32700 18870
= 32699 1
* 550 42
* 602 1250
= 32728 1
+ 26049 32527
+ 26060 14408
= 32731 1
+ 18691 32527
+ 603 14408
= 32734 32713
= 26082 20397
spec 66 550 2416
spec 32736 17 32737
refl 32733
law 32739
subst 32735 32527 22989 32738 32740
+ 1 14408
= 32731 32742
spec 32736 1 32737
refl 32730
law 32745
subst 32743 26049 18691 32744 32746
subst 32732 32733 32703 32741 32747
* 602 8
+ 26060 26082
= 32749 32750
* 1785 8
+ 29143 29145
= 32752 32753
all 32754
spec 74 550 2416
spec 32755 1 32756
spec 32751 17 32757
subst 32729 32730 32703 32748 32758
= 32699 26082
refl 32674
law 32761
subst 32760 25 42 29585 32762
subst 32726 32727 32703 32759 32763
refl 32675
law 32765
subst 32725 32674 32703 32764 32766
subst 32702 32704 32698 32724 32767
subst 32701 32675 32698 32768 32766
+ 18691 142
+ 32770 22989
+ 603 255
+ 32772 32705
= 32773 1
+ 32772 1
= 32775 32720
* 17 1785
+ 32777 5
+ 32778 1
+ 32777 8
= 32779 32780
all 32781
spec 23 18691 2416
spec 32782 142 32783
spec 32776 22989 32784
subst 32774 32710 32698 32718 32785
+ 32770 32527
+ 32772 14408
= 32788 32775
refl 32787
law 32790
subst 32789 32527 22989 32738 32791
= 32695 32742
= 28652 1
+ 142 18691
spec 18872 18691 18873
= 28652 18870
refl 28604
law 32798
subst 32797 26049 18691 32744 32799
subst 32794 32795 32770 32796 32800
refl 32694
law 32802
subst 32793 28604 32770 32801 32803
subst 32696 32787 32771 32792 32804
subst 32696 32771 32698 32786 32805
subst 32696 32698 32675 32769 32806
= 32692 32742
refl 32690
law 32809
subst 32808 29211 28604 2416 32810
subst 32693 32694 32675 32807 32811
+ 22989 255
+ 551 32813
= 1 32692
+ 551 255
+ 32816 22989
* 17 602
+ 32818 392
+ 32819 32705
= 32820 1
+ 255 22989
+ 551 32822
+ 392 32705
+ 32818 32824
+ 32818 1
= 32825 32826
spec 23163 22989 23164
refl 32823
law 32829
subst 32827 32822 32813 32828 32830
+ 32819 1
+ 32818 18882
= 32832 32833
+ 19054 5
+ 32835 1
+ 19054 8
= 32836 32837
all 32838
spec 23 551 2416
spec 32839 255 32840
spec 32834 22989 32841
subst 32821 32823 32814 32831 32842
+ 32816 32527
+ 32819 14408
= 32845 32832
refl 32844
law 32847
subst 32846 32527 22989 32738 32848
= 32691 1
+ 255 551
spec 23163 551 23164
= 32691 18882
spec 32736 5 32737
refl 29211
law 32855
subst 32853 28602 551 32854 32856
subst 32850 32851 32816 32852 32857
subst 32808 29211 32816 32858 32810
subst 32693 32844 32817 32849 32859
subst 32693 32817 32814 32843 32860
subst 32815 32690 32814 32861 32810
+ 32813 551
+ 32705 392
+ 32864 32818
= 32865 1
+ 22989 32816
+ 32705 32826
+ 32705 1
+ 32818 32869
= 32868 32870
* 142 1785
+ 32872 8
+ 32872 1
+ 5 32874
= 32873 32875
all 32876
spec 34 22989 2416
spec 32877 551 32878
spec 32871 255 32879
+ 22989 32851
+ 392 32818
+ 32705 32882
= 32883 32869
refl 32881
law 32885
subst 32884 32851 32816 32852 32886
+ 32864 1
+ 32705 18882
= 32888 32889
+ 32872 5
+ 32891 1
= 32892 32873
all 32893
spec 23 22989 2416
spec 32894 255 32895
spec 32890 551 32896
subst 32866 32881 32867 32887 32897
subst 32866 32867 32814 32880 32898
+ 32813 28602
+ 32864 32682
= 32901 32888
refl 32900
law 32903
subst 32902 28602 551 32854 32904
+ 1 32682
= 32688 32906
= 32687 1
= 32687 18882
refl 32685
law 32910
subst 32909 32527 22989 32738 32911
subst 32908 32822 32813 32828 32912
refl 32686
law 32914
subst 32907 32685 32813 32913 32915
subst 32689 32900 32863 32905 32916
subst 32689 32863 32814 32899 32917
subst 32689 32814 32690 32862 32918
subst 32689 32690 32675 32812 32919
= 32683 32906
refl 32679
law 32922
subst 32921 30184 32685 2416 32923
subst 32684 32686 32675 32920 32924
+ 19232 392
+ 551 32926
= 1 32683
+ 32926 551
* 142 602
+ 32930 550
+ 32931 32818
= 32932 1
+ 551 392
+ 19232 32934
+ 32930 32826
+ 32930 1
+ 32818 32937
= 32936 32938
* 255 1785
+ 32940 8
+ 32940 1
+ 5 32942
= 32941 32943
all 32944
spec 34 19232 2416
spec 32945 551 32946
spec 32939 392 32947
+ 392 551
+ 19232 32949
+ 550 32818
+ 32930 32951
= 32952 32937
+ 1 550
= 21285 32954
spec 15 392 2416
spec 32955 551 32956
refl 32950
law 32958
subst 32953 32949 32934 32957 32959
+ 32931 1
+ 32930 21285
= 32961 32962
+ 32940 5
+ 32964 1
= 32965 32941
all 32966
spec 23 19232 2416
spec 32967 392 32968
spec 32963 551 32969
subst 32933 32950 32935 32960 32970
subst 32933 32935 32927 32948 32971
+ 32926 28602
+ 32931 32682
= 32974 32961
refl 32973
law 32976
subst 32975 28602 551 32854 32977
= 32681 1
+ 392 19232
spec 32955 19232 32956
= 32681 21285
spec 32736 127 32737
refl 30184
law 32984
subst 32982 14353 19232 32983 32985
subst 32979 32980 32926 32981 32986
subst 32921 30184 32926 32987 32923
subst 32684 32973 32929 32978 32988
subst 32684 32929 32927 32972 32989
subst 32928 32679 32927 32990 32923
+ 551 19232
+ 392 32992
+ 32818 32930
+ 550 32994
= 32995 1
+ 551 32980
+ 550 32930
+ 32818 32998
= 32999 32826
refl 32997
law 33001
subst 33000 32980 32926 32981 33002
+ 550 32826
+ 32818 21285
= 33004 33005
+ 602 8
+ 5 21301
= 33007 33008
all 33009
spec 34 392 2416
spec 33010 551 33011
spec 33006 19232 33012
subst 32996 32997 32927 33003 33013
= 32666 21285
= 32665 1
* 550 1250
* 602 1202
= 33018 1
+ 28602 14353
+ 32682 32680
= 33021 1
+ 551 14353
+ 32818 32680
= 33024 32826
refl 33023
law 33026
subst 33025 14353 19232 32983 33027
+ 1 32680
= 33021 33029
refl 33020
law 33031
subst 33030 28602 551 32854 33032
subst 33022 33023 32992 33028 33033
* 602 25
+ 32682 26082
= 33035 33036
spec 32755 5 32756
spec 33037 127 33038
subst 33019 33020 32992 33034 33039
= 32665 26082
spec 23438 5 23439
refl 32672
law 33043
subst 33041 150 1250 33042 33044
subst 33016 33017 32992 33040 33045
refl 32673
law 33047
subst 33015 32672 32992 33046 33048
subst 32678 32993 32927 33014 33049
subst 32678 32927 32679 32991 33050
subst 32678 32679 32675 32925 33051
mp 32676 32677 33052
intro 33053
mp 32670 32671 33054
intro 33055
mp 32664 2416 33056
intro 33057
gen 33058
mp 32351 2416 33059
intro 33060
dne 33061
mp 32655 2416 33062
intro 33063
gen 33064
mp 32354 2416 33065
intro 33066
dne 33067
mp 29440 2416 33068
intro 33069
gen 33070
mp 818 2416 33071
intro 33072
dne 33073
mp 29433 2416 33074
intro 33075
gen 33076
mp 821 2416 33077
intro 33078
dne 33079
intro 33080
intro 33081
gen 33082
gen 33083
gen 33084
gen 33085
mp 844 32648 33086
intro 33087
+ 127 161
= 847 33089
imp 33090 89
all 33091
imp 33092 89
= 847 161
imp 33094 89
all 33095
imp 33096 89
= 814 11184
imp 33098 89
all 33099
imp 33100 89
= 814 142
imp 33102 89
all 33103
imp 33104 89
imp 33101 33105
imp 14124 33106
= 1335 18
imp 33108 89
all 33109
imp 33110 89
= 1335 17
imp 33112 89
all 33113
imp 33114 89
imp 33111 33115
imp 29829 33116
all 33117
spec 798 127 2416
spec 33118 17 33119
spec 33107 163 33120
= 163 163
spec 33095 5 2416
refl 163
law 33124
mp 33122 33123 33125
intro 33126
mp 33097 33121 33127
= 703 800
spec 33091 1 2416
= 1 33089
refl 800
law 33132
subst 33131 800 801 2416 33133
+ 0 845
= 1 33135
= 33135 1
+ 0 649
spec 3 649 2416
= 33135 2
refl 801
law 33141
subst 33140 703 649 18804 33142
subst 33137 33138 649 33139 33143
subst 33136 801 649 33144 33142
subst 14207 649 801 33145 18804
subst 14207 801 800 33134 33146
mp 33129 33130 33147
intro 33148
mp 33093 33128 33149
mp 872 2416 33150
intro 33151
gen 33152
mp 804 2416 33153
intro 33154
dne 33155
mp 781 2416 33156
intro 33157
gen 33158
mp 807 2416 33159
intro 33160
dne 33161
intro 33162
gen 33163
gen 33164
mp 811 33088 33165
intro 33166
= 703 23030
imp 33168 89
all 33169
imp 33170 89
= 847 18
imp 33172 89
all 33173
imp 33174 89
imp 33175 28687
imp 30924 33176
= 814 18
imp 33178 89
all 33179
imp 33180 89
imp 33181 14124
imp 30562 33182
all 33183
spec 793 17 2416
spec 33184 1 33185
spec 33177 5 33186
mp 789 33187 2416
subst 28687 8 13 23254 2416
mp 33171 33188 33189
intro 33190
intro 33191
gen 33192
gen 33193
gen 33194
mp 799 33167 33195
intro 33196
= 847 1223
imp 33198 89
all 33199
+ 29952 1
= 33201 142
imp 33202 89
all 33203
imp 33204 89
spec 102 142 2416
subst 29829 0 17 32047 33206
intro 33207
= 128 0
imp 33209 89
all 33210
imp 33211 89
spec 664 17 2416
+ 0 142
= 29709 33214
imp 33215 89
all 33216
imp 33217 89
+ 0 5
= 11388 33219
imp 33220 89
all 33221
imp 33222 89
= 143 0
imp 33224 89
all 33225
imp 33226 89
imp 33223 33227
= 13577 18
imp 33229 89
all 33230
imp 33231 89
imp 33232 21518
all 33233
spec 181 17 2416
spec 33234 0 33235
spec 33228 127 33236
= 33201 33214
imp 33238 89
all 33239
imp 33240 89
= 29709 29952
imp 33242 89
all 33243
imp 33244 89
+ 255 142
= 29723 33246
imp 33247 89
all 33248
imp 33249 89
+ 33246 1
= 33251 5
imp 33252 89
all 33253
imp 33254 89
imp 33255 29735
imp 33250 33256
+ 0 127
spec 29750 1223 29751
spec 33257 33258 33259
= 1204 1223
= 29708 1
imp 33262 29735
spec 125 1204 2416
spec 33263 1223 33264
= 1 29952
spec 23438 17 23439
refl 1223
law 33268
subst 33266 1223 1204 33267 33269
mp 33261 33265 33270
mp 33245 33260 33271
= 143 33214
imp 33273 89
all 33274
imp 33275 89
= 33251 255
imp 33277 89
all 33278
imp 33279 89
imp 21271 33255
imp 33280 33281
+ 392 255
+ 33283 1
= 33284 17
imp 33285 89
all 33286
imp 33287 89
= 33284 5
imp 33289 89
all 33290
imp 33291 89
imp 123 33292
imp 33288 33293
all 33294
spec 140 1223 2416
spec 33295 127 33296
spec 33282 33258 33297
mp 33205 33298 2416
= 127 33258
spec 22574 33258 22575
= 1 33214
spec 3 127 2416
refl 33258
law 33304
subst 33302 33258 127 33303 33305
mp 33300 33301 33306
mp 33276 33299 33307
mp 33241 33272 33308
mp 33218 33237 33309
mp 33212 33213 33310
mp 696 33208 33311
intro 33312
= 28828 142
imp 33314 89
all 33315
imp 33316 89
= 33201 812
imp 33318 89
all 33319
imp 33320 89
= 33251 30044
imp 33322 89
all 33323
imp 33324 89
+ 30044 1
= 33326 5
imp 33327 89
all 33328
imp 33329 89
imp 33330 33255
imp 33325 33331
spec 33295 847 33296
spec 33332 127 33333
= 1223 847
= 29952 1
imp 33336 33255
spec 125 1223 2416
spec 33337 847 33338
= 1 812
refl 847
law 33341
subst 33340 847 1223 2416 33342
mp 33335 33339 33343
mp 33321 33334 33344
= 31430 142
imp 33346 89
all 33347
imp 33348 89
= 28828 28822
imp 33350 89
all 33351
imp 33352 89
= 33326 14139
imp 33354 89
all 33355
imp 33356 89
+ 14139 1
= 33358 5
imp 33359 89
all 33360
imp 33361 89
imp 33362 33330
imp 33357 33363
+ 14353 1
= 33365 17
imp 33366 89
all 33367
imp 33368 89
= 33365 5
imp 33370 89
all 33371
imp 33372 89
imp 123 33373
imp 33369 33374
all 33375
spec 140 847 2416
spec 33376 845 33377
spec 33364 127 33378
= 18882 392
imp 33380 89
all 33381
imp 33382 89
= 33326 1333
imp 33384 89
all 33385
imp 33386 89
imp 123 33387
imp 33383 33388
= 21285 550
imp 33390 89
all 33391
imp 33392 89
+ 32527 1
= 33394 28602
imp 33395 89
all 33396
imp 33397 89
imp 123 33398
imp 33393 33399
all 33400
= 21301 127
imp 33402 89
all 33403
imp 33404 89
+ 32682 1
= 33406 163
imp 33407 89
all 33408
imp 33409 89
imp 123 33410
imp 33405 33411
all 33412
all 33413
spec 172 142 2416
spec 33414 142 33415
spec 33401 1 33416
spec 33389 5 33417
spec 107 142 2416
mp 29763 33418 33419
imp 1521 1517
spec 221 5 2416
spec 33421 1 33422
mp 215 33423 2416
mp 219 33420 33424
mp 33353 33379 33425
= 845 127
= 28822 1
imp 33428 33362
spec 125 845 2416
spec 33429 127 33430
mp 33427 33431 2416
mp 33349 33426 33432
mp 33317 33345 33433
mp 33205 33313 33434
mp 30928 2416 33435
intro 33436
= 1335 142
imp 33438 89
all 33439
imp 33440 89
spec 33439 1 2416
= 29603 29952
= 23525 23024
= 1333 142
imp 33444 33445
+ 1 32527
= 33447 13
= 32527 5
imp 33448 33449
all 33450
spec 46 814 2416
spec 33451 127 33452
spec 33446 142 33453
= 1334 1
+ 28822 814
+ 14139 1333
= 33457 1
* 255 25
* 392 150
= 33460 1
= 33460 1335
refl 33459
law 33463
subst 33462 25 5 2416 33464
subst 33461 812 29952 2416 33465
= 1 33460
* 392 128
+ 14139 1335
= 33468 33469
* 550 8
+ 28602 26049
= 33471 33472
all 33473
spec 74 255 2416
spec 33474 17 33475
spec 33470 1 33476
subst 33467 33459 33456 33477 33464
subst 33458 33459 29952 33466 33478
= 1334 23525
= 1 14139
refl 28822
law 33482
subst 33481 28822 142 2416 33483
refl 29603
law 33485
subst 33480 142 28822 33484 33486
subst 33455 33456 29952 33479 33487
mp 33443 33454 33488
mp 30925 33442 33489
intro 33490
mp 33441 2416 33491
intro 33492
gen 33493
mp 122 2416 33494
intro 33495
dne 33496
mp 30928 2416 33497
intro 33498
mp 215 33437 33499
intro 33500
dne 33501
mp 30928 2416 33502
intro 33503
gen 33504
mp 33200 2416 33505
intro 33506
dne 33507
mp 30924 2416 33508
intro 33509
gen 33510
mp 780 2416 33511
intro 33512
dne 33513
intro 33514
intro 33515
gen 33516
gen 33517
gen 33518
mp 794 33197 33519
intro 33520
mp 761 2416 2416
intro 33522
intro 33523
mp 763 2416 33524
intro 33525
dne 33526
mp 474 2416 2416
intro 33528
intro 33529
mp 760 33527 33530
intro 33531
dne 33532
mp 474 2416 33533
mp 763 2416 32161
intro 33535
dne 33536
mp 751 2416 33537
imp 755 751
imp 885 33539
all 33540
imp 33541 89
imp 1392 33542
imp 33543 89
imp 33544 89
imp 28035 33545
mp 33544 2416 2416
intro 33547
intro 33548
mp 33546 2416 33549
intro 33550
dne 33551
mp 33541 2416 2416
intro 33553
intro 33554
mp 33543 33552 33555
intro 33556
dne 33557
spec 33540 1 33558
mp 755 33559 2416
mp 751 33560 2416
intro 33561
intro 33562
gen 33563
mp 767 33538 33564
intro 33565
mp 770 33534 33566
intro 33567
intro 33568
gen 33569
gen 33570
gen 33571
mp 777 33521 33572
intro 33573
+ 15840 1
= 33575 2531
imp 33576 89
all 33577
imp 33578 89
= 11388 18
imp 33580 89
all 33581
imp 33582 89
imp 33583 22534
all 33584
spec 181 5 2416
spec 33585 1 33586
spec 179 51 33587
= 184 2531
imp 33589 89
all 33590
imp 33591 89
= 33575 183
imp 33593 89
all 33594
imp 33595 89
+ 18896 1
= 33597 276
imp 33598 89
all 33599
imp 33600 89
= 33597 5
imp 33602 89
all 33603
imp 33604 89
imp 20406 33605
imp 33601 33606
+ 18932 1
= 33608 17
imp 33609 89
all 33610
imp 33611 89
= 33608 5
imp 33613 89
all 33614
imp 33615 89
imp 123 33616
imp 33612 33617
all 33618
spec 140 2531 2416
spec 33619 6 33620
spec 33607 2525 33621
= 2531 6
imp 25463 33605
spec 125 2531 2416
spec 33624 6 33625
refl 6
law 33627
subst 27041 6 3737 25478 33628
subst 25463 3737 6 33629 15845
mp 33623 33626 33630
mp 33596 33622 33631
= 7 2531
imp 33633 89
all 33634
imp 33635 89
imp 201 20406
imp 31755 33637
spec 21775 208 21776
spec 33638 2525 33639
mp 188 33640 2416
= 208 2525
imp 25487 201
spec 125 208 2416
spec 33643 2525 33644
subst 25488 2525 445 7266 25502
subst 25487 445 2525 33646 25504
mp 33642 33645 33647
mp 33636 33641 33648
mp 33592 33632 33649
mp 33579 33588 33650
intro 33651
gen 33652
gen 33653
mp 747 33574 33654
intro 33655
imp 715 89
all 33657
imp 33658 89
imp 31426 89
all 33660
imp 33661 89
spec 33660 1 2416
imp 919 31426
imp 960 31453
all 33665
imp 31546 31479
all 33667
all 33668
spec 719 127 2416
spec 33669 17 33670
spec 33666 5 33671
spec 33664 1 33672
mp 686 33673 2416
mp 715 33663 33674
intro 33675
mp 33662 2416 33676
intro 33677
gen 33678
mp 688 2416 33679
intro 33680
dne 33681
mp 33659 2416 33682
intro 33683
gen 33684
mp 691 31960 33685
intro 33686
dne 33687
mp 742 2416 33688
intro 33689
= 5 5
imp 206 33691
+ 59 17
= 33693 17
imp 33694 89
all 33695
imp 33696 89
imp 33697 89
imp 201 33698
imp 33699 89
imp 449 33700
imp 33701 89
imp 33692 33702
imp 33703 89
spec 740 5 2416
intro 2547
mp 33692 2416 33706
mp 33701 33707 32020
intro 33708
mp 33704 33705 33709
intro 33710
mp 742 2416 33711
intro 33712
mp 207 33690 33713
intro 33714
dne 33715
gen 33716
gen 33717
mp 744 33656 33718
intro 33719
mp 698 2416 32051
mp 681 2416 32044
spec 706 5 2416
mp 685 2416 31561
intro 33724
dne 33725
mp 683 33723 33726
intro 33727
mp 708 33722 33728
intro 33729
intro 33730
mp 712 33721 33731
intro 33732
intro 33733
gen 33734
gen 33735
gen 33736
gen 33737
mp 720 33720 33738
intro 33739
imp 31356 89
all 33741
imp 33742 89
imp 31368 89
all 33744
imp 33745 89
= 7 183
imp 33747 89
all 33748
imp 33749 89
+ 26218 5
= 33751 142
imp 33752 89
all 33753
imp 33754 89
imp 33755 89
imp 33750 33756
imp 33757 89
imp 33758 89
all 33759
spec 532 1 2416
spec 531 17 33761
+ 1908 1
= 33763 255
imp 33764 89
imp 24598 33765
imp 33766 89
imp 33767 89
all 33768
imp 33769 89
imp 33770 89
all 33771
imp 33772 89
+ 261 1
= 33774 392
imp 33775 89
imp 24689 33776
imp 33777 89
imp 33778 89
all 33779
imp 33780 89
imp 33781 89
all 33782
imp 33783 89
spec 33782 1 2416
imp 280 33753
imp 33786 89
spec 33768 5 2416
mp 280 2416 2416
mp 33752 33789 2416
intro 33790
mp 33787 33788 33791
intro 33792
mp 33770 33785 33793
intro 33794
mp 33784 2416 33795
intro 33796
gen 33797
mp 33754 2416 33798
intro 33799
dne 33800
intro 33801
mp 33755 2416 2416
intro 33803
intro 33804
mp 33757 2416 33805
intro 33806
dne 33807
mp 33755 33802 33808
intro 33809
mp 33750 2416 2416
intro 33811
intro 33812
mp 33757 2416 33813
intro 33814
dne 33815
mp 33750 33810 33816
intro 33817
mp 33758 33818 2416
mp 33773 2416 33819
intro 33820
gen 33821
mp 33760 33762 33822
intro 33823
dne 33824
subst 33746 208 5 26234 33825
mp 33743 2416 33826
intro 33827
gen 33828
mp 211 26217 33829
intro 33830
dne 33831
intro 33832
gen 33833
gen 33834
mp 695 33740 33835
intro 33836
spec 213 1 2416
mp 207 33838 32018
intro 33839
gen 33840
mp 677 33837 33841
intro 33842
mp 102 2416 30728
spec 92 1 2416
mp 92 2416 33845
intro 2416
intro 33847
gen 33848
mp 668 33846 33849
intro 33850
mp 671 33844 33851
intro 33852
gen 33853
mp 675 33843 33854
intro 33855
spec 228 0 30258
mp 663 33857 2416
mp 112 33858 24580
intro 33859
gen 33860
mp 665 33856 33861
intro 33862
imp 19362 89
= 127 14731
imp 33865 89
imp 19390 33866
imp 33867 89
imp 33868 89
all 33869
imp 33870 89
s 26086
= 7 33872
imp 33873 89
all 33874
imp 33875 89
* 1 33872
+ 33877 5
= 127 33878
imp 33879 89
all 33880
imp 33881 89
imp 33882 89
imp 33876 33883
imp 33884 89
imp 33885 89
all 33886
imp 20250 89
all 33888
imp 33889 89
all 33890
spec 543 5 2416
spec 33891 1 33892
spec 541 127 33893
= 142 18668
imp 33895 89
imp 19476 33896
imp 33897 89
imp 33898 89
all 33899
imp 33900 89
spec 33899 1 2416
= 142 380
imp 33903 89
all 33904
imp 33905 89
imp 33906 89
imp 378 33907
imp 33908 89
= 392 315
imp 33910 89
all 33911
imp 33912 89
imp 33913 89
imp 313 33914
imp 33915 89
= 392 2009
imp 33917 89
all 33918
imp 33919 89
imp 33920 89
imp 2008 33921
imp 33922 89
imp 33916 33923
imp 2164 33924
all 33925
all 33926
= 184 2169
imp 33928 89
all 33929
imp 33930 89
+ 2174 17
= 142 33932
imp 33933 89
all 33934
imp 33935 89
imp 33936 89
imp 33931 33937
imp 33938 89
imp 33939 89
imp 33927 33940
imp 33941 89
imp 33942 89
imp 33909 33943
imp 33944 89
imp 33945 89
all 33946
imp 33947 89
spec 19388 17 2416
= 372 20316
imp 33950 89
all 33951
imp 33952 89
+ 20321 51
= 127 33954
imp 33955 89
all 33956
imp 33957 89
imp 33958 89
imp 33953 33959
imp 33960 89
* 396 142
s 33962
= 605 33963
imp 33964 89
all 33965
imp 33966 89
* 1 33963
+ 33968 603
= 255 33969
imp 33970 89
all 33971
imp 33972 89
imp 33973 89
imp 33967 33974
imp 33975 89
imp 1805 33976
imp 601 33977
all 33978
all 33979
imp 33980 33886
imp 33981 89
imp 33982 89
imp 33961 33983
imp 33984 89
spec 33946 5 2416
mp 33961 2416 2416
= 416 2345
imp 33988 89
all 33989
imp 33990 89
* 19960 255
s 33992
= 2004 33993
imp 33994 89
all 33995
imp 33996 89
* 1 33993
+ 33998 2002
= 392 33999
imp 34000 89
all 34001
imp 34002 89
imp 34003 89
imp 33997 34004
imp 34005 89
imp 21063 34006
imp 33991 34007
* 396 392
s 34009
= 12671 34010
imp 34011 89
all 34012
imp 34013 89
* 1 34010
+ 34015 12669
= 550 34016
imp 34017 89
all 34018
imp 34019 89
imp 34020 89
imp 34014 34021
imp 34022 89
imp 1666 34023
imp 9682 34024
all 34025
spec 34026 5 2416
spec 34008 1 34027
= 21285 2229
imp 34029 89
all 34030
imp 34031 89
imp 21305 20406
imp 21560 34033
spec 21775 392 21776
spec 34034 545 34035
mp 601 34036 2416
spec 117 392 2416
mp 34032 34037 34038
mp 14652 34028 34039
mp 1805 34040 2416
intro 34041
intro 34042
gen 34043
gen 34044
mp 33980 2416 34045
mp 33885 34046 2416
intro 34047
mp 33982 33987 34048
intro 34049
mp 33985 33986 34050
intro 34051
mp 33948 33949 34052
intro 34053
mp 19390 2416 34054
* 14656 17
s 34056
= 395 34057
imp 34058 89
all 34059
imp 34060 89
* 1 34057
+ 34062 393
= 127 34063
imp 34064 89
all 34065
imp 34066 89
imp 34067 89
imp 34061 34068
imp 34069 89
= 254 34057
imp 34071 89
all 34072
imp 34073 89
+ 34062 142
= 127 34075
imp 34076 89
all 34077
imp 34078 89
imp 34079 89
imp 34074 34080
imp 34081 89
* 2353 127
s 34083
= 2217 34084
imp 34085 89
all 34086
imp 34087 89
* 1 34084
+ 34089 255
= 142 34090
imp 34091 89
all 34092
imp 34093 89
imp 34094 89
imp 34088 34095
imp 34096 89
= 7 34084
imp 34098 89
all 34099
imp 34100 89
+ 34089 5
= 142 34102
imp 34103 89
all 34104
imp 34105 89
imp 34106 89
imp 34101 34107
imp 34108 89
imp 34109 19487
imp 34097 34110
* 9686 142
s 34112
= 184 34113
imp 34114 89
all 34115
imp 34116 89
* 1 34113
+ 34118 17
= 255 34119
imp 34120 89
all 34121
imp 34122 89
imp 34123 89
imp 34117 34124
imp 34125 89
= 7 34113
imp 34127 89
all 34128
imp 34129 89
+ 34118 5
= 255 34131
imp 34132 89
all 34133
imp 34134 89
imp 34135 89
imp 34130 34136
imp 34137 89
imp 34138 119
imp 34126 34139
all 34140
imp 21063 119
imp 21051 34142
all 34143
all 34144
= 550 344
imp 34146 89
all 34147
imp 34148 89
imp 34149 89
imp 342 34150
imp 34151 89
= 550 356
imp 34153 89
all 34154
imp 34155 89
imp 34156 89
imp 355 34157
imp 34158 89
imp 34159 119
imp 34152 34160
all 34161
all 34162
all 34163
spec 369 17 2416
spec 34164 5 34165
spec 34145 253 34166
spec 34141 127 34167
spec 34111 14731 34168
mp 34082 34169 2416
= 2217 256
imp 34171 89
all 34172
imp 34173 89
= 9582 545
imp 34175 89
all 34176
imp 34177 89
* 545 127
s 34179
= 7 34180
imp 34181 89
all 34182
imp 34183 89
* 1 34180
+ 34185 5
= 142 34186
imp 34187 89
all 34188
imp 34189 89
imp 34190 89
imp 34184 34191
imp 34192 89
= 553 34084
imp 34194 89
all 34195
imp 34196 89
+ 34089 551
= 142 34198
imp 34199 89
all 34200
imp 34201 89
imp 34202 89
imp 34197 34203
imp 34204 89
imp 34193 34205
imp 34178 34206
imp 14652 33977
all 34208
spec 34209 142 2416
spec 34207 1 34210
spec 107 253 2416
mp 34174 34211 34212
mp 33885 34213 2416
mp 34070 34170 34214
mp 33865 34055 34215
intro 34216
mp 33868 33902 34217
intro 34218
mp 33901 2416 34219
intro 34220
gen 34221
mp 33887 33894 34222
intro 34223
dne 34224
intro 34225
mp 585 2416 2416
intro 34227
intro 34228
mp 587 2416 34229
intro 34230
dne 34231
mp 585 34226 34232
intro 34233
mp 569 2416 2416
intro 34235
intro 34236
mp 587 2416 34237
intro 34238
dne 34239
mp 569 34234 34240
intro 34241
mp 588 2416 2416
intro 34243
intro 34244
mp 590 2416 34245
intro 34246
dne 34247
mp 588 34242 34248
intro 34249
mp 590 2416 20953
intro 34251
dne 34252
mp 387 34250 34253
intro 34254
mp 591 34255 2416
mp 33871 2416 34256
intro 34257
gen 34258
mp 593 2416 34259
intro 34260
dne 34261
mp 33864 2416 34262
intro 34263
gen 34264
mp 596 2416 34265
intro 34266
dne 34267
intro 34268
gen 34269
gen 34270
gen 34271
mp 660 33863 34272
intro 34273
imp 331 89
all 34275
+ 1622 5
= 34277 17
imp 34278 89
all 34279
imp 34280 89
imp 34281 89
imp 355 34282
imp 34283 89
imp 34284 89
all 34285
imp 34286 89
* 208 5
spec 532 34288 2416
spec 34287 17 34289
imp 363 89
all 34291
imp 34292 89
spec 34291 1 2416
= 34277 255
imp 34295 89
all 34296
imp 34297 89
imp 34298 89
imp 355 34299
imp 34300 89
imp 34301 363
* 1556 1
+ 34303 5
= 34304 392
imp 34305 89
all 34306
imp 34307 89
imp 34308 89
imp 20119 34309
imp 34310 89
imp 34311 20128
all 34312
= 324 550
imp 34314 89
all 34315
imp 34316 89
imp 34317 89
imp 313 34318
imp 34319 89
= 550 315
imp 34321 89
all 34322
imp 34323 89
imp 34324 89
imp 313 34325
imp 34326 89
imp 34320 34327
all 34328
all 34329
spec 537 127 2416
spec 34330 17 34331
spec 34313 5 34332
spec 34302 1 34333
mp 331 34334 2416
mp 322 34294 34335
intro 34336
mp 34293 2416 34337
intro 34338
gen 34339
mp 34276 34290 34340
intro 34341
dne 34342
gen 34343
gen 34344
gen 34345
mp 544 34274 34346
intro 34347
mp 313 2416 2416
intro 34349
intro 34350
mp 330 2416 34351
intro 34352
dne 34353
mp 313 2416 34354
mp 328 2416 2416
intro 34356
intro 34357
mp 330 2416 34358
intro 34359
dne 34360
spec 346 1 2416
+ 22471 17
= 34363 42
= 1622 343
spec 66 309 2416
spec 34365 1 34366
refl 324
law 34368
subst 34364 323 314 34367 34369
= 1 34363
subst 34371 324 142 2416 34369
subst 28852 324 315 34370 34372
mp 316 34362 34373
intro 34374
mp 348 2416 34375
intro 34376
gen 34377
mp 327 34361 34378
intro 34379
dne 34380
mp 319 34355 34381
intro 34382
intro 34383
gen 34384
gen 34385
gen 34386
gen 34387
mp 538 34348 34388
intro 34389
= 294 183
imp 34391 89
all 34392
imp 34393 89
imp 34394 89
imp 293 34395
imp 34396 89
imp 34397 89
all 34398
imp 34399 89
imp 531 34400
all 34401
= 33751 0
imp 34403 89
all 34404
imp 34405 89
imp 34406 89
imp 33750 34407
imp 34408 89
imp 34409 89
all 34410
imp 34411 89
ind 531
+ 58 0
= 34414 0
imp 34415 89
all 34416
imp 34417 89
imp 34418 89
imp 520 34419
imp 34420 89
spec 34410 0 2416
* 208 0
+ 34423 0
= 34424 0
spec 34416 0 2416
* 6 0
+ 34427 0
= 34428 1
mul0 208
law 34430
add0 34423
law 34432
subst 34429 34423 0 34431 34433
mp 34425 34426 34434
intro 34435
mp 34418 26972 34436
intro 34437
mp 34421 34422 34438
intro 34439
mp 34412 34413 34440
+ 264 5
= 34442 276
imp 34443 89
all 34444
imp 34445 89
imp 34446 89
imp 24598 34447
imp 34448 89
imp 34449 89
all 34450
imp 34451 89
mp 525 2416 2416
intro 34453
intro 34454
mp 527 2416 34455
intro 34456
dne 34457
+ 25632 5
= 34459 253
imp 34460 89
all 34461
imp 34462 89
imp 34463 89
imp 24689 34464
imp 34465 89
imp 34466 89
all 34467
imp 34468 89
= 6 276
imp 34470 89
= 20355 253
imp 34472 89
all 34473
imp 34474 89
+ 264 183
= 34476 276
imp 34477 89
all 34478
imp 34479 89
imp 34480 89
imp 34475 34481
imp 34482 89
spec 34467 6 2416
imp 25461 89
= 20360 5
imp 34486 89
all 34487
imp 34488 89
imp 34485 34489
imp 20406 34490
spec 225 6 2416
spec 34491 276 34492
mp 21720 34493 2416
mp 34471 34494 2416
mp 34475 2416 34495
+ 281 6
= 34497 183
spec 34478 1 2416
+ 261 183
= 34500 1
s 294
+ 261 17
s 34503
= 34504 208
refl 34502
law 34506
subst 34505 294 17 2416 34507
addS 281 5
law 34509
subst 34501 34502 183 34508 34510
mp 34498 34499 34511
intro 34512
mp 34480 34496 34513
intro 34514
mp 34483 34484 34515
intro 34516
mp 34469 2416 34517
intro 34518
+ 264 0
= 34520 276
imp 34521 89
all 34522
imp 34523 89
imp 34524 89
imp 22594 34525
imp 34526 89
spec 34467 0 2416
spec 520 127 2416
mp 22594 2416 34529
* 276 208
+ 34531 0
= 34532 183
spec 34522 208 2416
* 253 6
+ 34535 0
= 34536 1
+ 281 276
+ 261 253
= 34539 1
+ 64 1
+ 64 183
= 34541 34542
= 1 253
subst 27041 6 276 2416 33628
refl 276
law 34546
subst 34544 276 6 34545 34547
+ 58 6
refl 34549
law 34550
subst 34543 6 276 34548 34551
subst 34540 34497 183 34511 34552
mulS 276 1
law 34554
add0 34531
law 34556
subst 34537 34531 34538 34555 34557
subst 34537 34538 183 34553 34558
mp 34533 34534 34559
intro 34560
mp 34524 34530 34561
intro 34562
mp 34527 34528 34563
intro 34564
mp 34469 2416 34565
intro 34566
mp 34471 34519 34567
intro 34568
dne 34569
mp 34469 2416 34570
intro 34571
gen 34572
mp 524 34458 34573
intro 34574
dne 34575
intro 34576
mp 293 2416 2416
intro 34578
intro 34579
mp 527 2416 34580
intro 34581
dne 34582
mp 293 34577 34583
mp 34452 2416 34584
intro 34585
gen 34586
mp 530 2416 34587
intro 34588
dne 34589
intro 34590
gen 34591
mp 34402 34441 34592
gen 34593
mp 533 34390 34594
intro 34595
gen 32040
mp 521 34596 34597
intro 34598
= 51 380
imp 34600 89
all 34601
imp 34602 89
imp 34603 89
imp 378 34604
imp 34605 89
= 51 315
imp 34607 89
all 34608
imp 34609 89
imp 34610 89
imp 313 34611
imp 34612 89
s 18795
+ 34614 1
= 34615 398
imp 34616 89
all 34617
imp 34618 89
+ 403 18795
= 51 34620
imp 34621 89
all 34622
imp 34623 89
imp 34624 89
imp 34619 34625
imp 34626 89
imp 34613 34627
imp 391 34628
all 34629
all 34630
imp 34606 89
imp 34631 34632
imp 34633 89
imp 34634 89
imp 34606 34635
imp 34636 89
imp 34637 89
all 34638
imp 34639 89
spec 513 51 2416
s 6911
= 372 34642
imp 34643 89
all 34644
imp 34645 89
* 1 34642
+ 34647 51
= 51 34648
imp 34649 89
all 34650
imp 34651 89
imp 34652 89
imp 34646 34653
imp 34654 89
* 183 51
s 34656
= 7 34657
imp 34658 89
all 34659
imp 34660 89
* 1 34657
+ 34662 5
= 51 34663
imp 34664 89
all 34665
imp 34666 89
imp 34667 89
imp 34661 34668
imp 34669 89
s 10114
+ 34671 1
* 396 51
s 34673
= 34672 34674
imp 34675 89
all 34676
imp 34677 89
* 1 34674
+ 34679 10114
= 51 34680
imp 34681 89
all 34682
imp 34683 89
imp 34684 89
imp 34678 34685
imp 34686 89
imp 34670 34687
imp 391 34688
all 34689
all 34690
imp 34655 89
imp 34691 34692
imp 34693 89
imp 34694 89
imp 34655 34695
imp 34696 89
spec 34638 51 2416
= 27240 34642
spec 34644 0 2416
= 1 34642
= 34642 1
= 34642 208
refl 34642
law 34704
subst 34703 6911 51 7017 34705
subst 34702 371 2617 7326 34706
subst 34701 34642 2617 34707 34705
subst 27243 2617 34642 34708 27249
mp 34699 34700 34709
intro 34710
mp 34646 2416 34711
* 0 34642
+ 34713 51
= 51 34714
spec 34650 0 2416
= 1 34714
= 34714 1
= 34714 2525
= 34713 1
* 0 2617
spec 49 2617 2416
= 34713 48
refl 34713
law 34724
subst 34723 34642 2617 34707 34725
subst 34720 34721 0 34722 34726
refl 34714
law 34728
subst 34719 34713 0 34727 34729
subst 34718 14929 51 14930 34730
subst 34717 34714 51 34731 34729
mp 34715 34716 34732
intro 34733
mp 34652 34712 34734
intro 34735
mp 34655 2416 34736
mp 34691 2416 21788
mp 34655 34738 34736
intro 34739
mp 34694 34737 34740
intro 34741
mp 34697 34698 34742
intro 34743
mp 34640 34641 34744
intro 34745
gen 34746
mp 516 34599 34747
intro 34748
spec 477 1 2416
spec 476 51 34750
mp 482 34751 2416
mp 97 34752 30439
intro 34753
gen 34754
mp 484 34749 34755
intro 34756
imp 207 136
imp 789 34758
spec 463 5 2416
spec 34759 1 34760
mp 460 34761 2416
mp 207 34762 2416
mp 123 29555 34763
spec 463 1 2416
spec 462 5 34765
mp 474 34766 2416
mp 30463 34767 2416
mp 219 34764 34768
mp 119 2416 34769
intro 34770
subst 119 0 5 30722 2416
intro 34772
= 48 17
imp 34774 89
all 34775
imp 34776 89
spec 469 5 2416
subst 751 1 0 2416 2416
mp 34777 34778 34779
mp 721 34773 34780
subst 1160 1 5 34781 14642
mp 119 2416 34782
intro 34783
mp 207 34771 34784
intro 34785
dne 34786
mp 119 2416 34787
intro 34788
subst 962 0 1 29869 2416
intro 34790
spec 469 1 2416
subst 474 5 0 2416 2416
mp 468 34792 34793
mp 206 34791 34794
mp 119 2416 34795
intro 34796
mp 30463 34789 34797
intro 34798
dne 34799
intro 34800
intro 34801
gen 34802
gen 34803
mp 478 34757 34804
intro 34805
= 1 1280
refl 48
law 34808
subst 34807 48 5 2416 34809
subst 962 48 0 29477 34810
mp 721 2416 34811
intro 34812
gen 34813
mp 467 2416 34814
intro 34815
dne 34816
intro 34817
gen 34818
mp 470 34806 34819
intro 34820
= 31349 17
imp 34822 89
all 34823
imp 34824 89
= 128 163
imp 34826 89
all 34827
imp 34828 89
= 143 161
imp 34830 89
all 34831
imp 34832 89
= 162 5
imp 34834 89
all 34835
imp 34836 89
imp 34837 1699
imp 34833 34838
spec 21521 70 21522
spec 34839 5 34840
= 143 845
imp 34842 89
all 34843
imp 34844 89
imp 449 34845
spec 455 17 2416
spec 34846 1 34847
mp 449 34848 30281
mp 34829 34841 34849
imp 32313 34837
spec 125 70 2416
spec 34851 5 34852
mp 457 34853 2416
mp 34825 34850 34854
intro 34855
= 163 703
subst 34857 1 0 2416 30378
subst 32313 28774 0 31398 34858
subst 962 70 0 34859 32326
mp 721 2416 34860
intro 34861
mp 207 34856 34862
mp 132 2416 34863
intro 34864
gen 34865
mp 459 2416 34866
intro 34867
dne 34868
intro 34869
intro 34870
gen 34871
gen 34872
mp 464 34821 34873
intro 34874
+ 11475 1
= 34876 69
imp 34877 89
all 34878
imp 34879 89
= 25 11475
imp 34881 89
all 34882
imp 34883 89
= 128 11477
imp 34885 89
all 34886
imp 34887 89
+ 11477 1
= 34889 5
imp 34890 89
all 34891
imp 34892 89
imp 34893 136
imp 34888 34894
spec 22537 7197 22538
spec 34895 59 34896
= 5 7197
imp 962 136
spec 125 5 2416
spec 34899 7197 34900
= 1 11475
refl 7197
law 34903
subst 34902 7197 5 12829 34904
mp 34898 34901 34905
mp 34884 34897 34906
= 34889 163
imp 34908 89
all 34909
imp 34910 89
imp 449 34911
imp 24620 34912
= 162 845
imp 34914 89
all 34915
imp 34916 89
imp 123 34917
imp 22586 34918
all 34919
= 31430 163
imp 34921 89
all 34922
imp 34923 89
imp 123 34924
imp 31747 34925
all 34926
all 34927
spec 172 5 2416
spec 34928 5 34929
spec 34920 51 34930
spec 34913 1 34931
mp 21712 34932 21714
mp 449 34933 2416
mp 34880 34907 34934
intro 34935
gen 34936
gen 34937
mp 456 34875 34938
intro 34939
= 17 51
= 254 20316
imp 34942 89
all 34943
imp 34944 89
+ 20321 142
= 127 34946
imp 34947 89
all 34948
imp 34949 89
imp 34950 89
imp 34945 34951
imp 34952 89
imp 20329 9618
imp 34953 34954
= 184 20280
imp 34956 89
all 34957
imp 34958 89
+ 20285 17
= 142 34960
imp 34961 89
all 34962
imp 34963 89
imp 34964 89
imp 34959 34965
imp 34966 89
= 7 20280
imp 34968 89
all 34969
imp 34970 89
+ 20285 5
= 142 34972
imp 34973 89
all 34974
imp 34975 89
imp 34976 89
imp 34971 34977
imp 34978 89
imp 34979 119
imp 34967 34980
all 34981
= 392 344
imp 34983 89
all 34984
imp 34985 89
imp 34986 89
imp 342 34987
imp 34988 89
= 392 356
imp 34990 89
all 34991
imp 34992 89
imp 34993 89
imp 355 34994
imp 34995 89
imp 34996 119
imp 34989 34997
all 34998
all 34999
all 35000
spec 369 5 2416
spec 35001 1 35002
spec 367 0 35003
spec 34982 17 35004
spec 34955 51 35005
mp 428 35006 2416
mp 387 35007 2416
intro 35008
mp 428 2416 2416
intro 35010
intro 35011
mp 430 2416 35012
intro 35013
dne 35014
mp 428 35009 35015
intro 35016
mp 415 2416 2416
intro 35018
intro 35019
mp 430 2416 35020
intro 35021
dne 35022
mp 415 35017 35023
intro 35024
mp 431 2416 2416
intro 35026
intro 35027
mp 433 2416 35028
intro 35029
dne 35030
mp 431 35025 35031
intro 35032
mp 433 2416 20953
intro 35034
dne 35035
mp 387 35033 35036
intro 35037
mp 434 35038 2416
mp 34941 2416 35039
intro 35040
gen 35041
mp 436 2416 35042
intro 35043
dne 35044
mp 14865 2416 35045
intro 35046
gen 35047
mp 439 2416 35048
intro 35049
dne 35050
intro 35051
gen 35052
gen 35053
mp 444 34940 35054
intro 35055
+ 1622 17
= 35057 255
imp 35058 89
all 35059
imp 35060 89
imp 35061 89
imp 342 35062
imp 35063 89
+ 22647 127
= 35065 392
imp 35066 89
all 35067
imp 35068 89
imp 35069 89
imp 22452 35070
imp 35071 89
= 7 21828
imp 35073 89
all 35074
imp 35075 89
+ 22647 5
= 35077 392
imp 35078 89
all 35079
imp 35080 89
imp 35081 89
imp 35076 35082
imp 35083 89
imp 35084 962
imp 35072 35085
+ 22659 17
= 35087 550
imp 35088 89
all 35089
imp 35090 89
imp 35091 89
imp 21859 35092
imp 35093 89
= 7 21855
imp 35095 89
all 35096
imp 35097 89
+ 22659 5
= 35099 550
imp 35100 89
all 35101
imp 35102 89
imp 35103 89
imp 35098 35104
imp 35105 89
imp 35106 119
imp 35094 35107
all 35108
= 282 602
imp 35110 89
all 35111
imp 35112 89
imp 35113 89
imp 280 35114
imp 35115 89
= 294 602
imp 35117 89
all 35118
imp 35119 89
imp 35120 89
imp 293 35121
imp 35122 89
imp 35123 119
imp 35116 35124
all 35125
all 35126
spec 306 142 2416
spec 35127 308 35128
spec 35109 5 35129
spec 35086 1 35130
+ 21833 5
= 392 35132
imp 35133 89
all 35134
imp 35135 89
imp 35136 89
imp 35076 35137
imp 35138 89
imp 35139 35084
+ 22681 5
= 35141 550
imp 35142 89
all 35143
imp 35144 89
imp 35145 89
imp 1657 35146
imp 35147 89
imp 1666 35148
all 35149
= 602 315
imp 35151 89
all 35152
imp 35153 89
imp 35154 89
imp 313 35155
imp 35156 89
= 324 602
imp 35158 89
all 35159
imp 35160 89
imp 35161 89
imp 313 35162
imp 35163 89
imp 35157 35164
all 35165
all 35166
spec 335 142 2416
spec 35167 127 35168
spec 35150 17 35169
spec 35140 5 35170
mp 351 35171 2416
mp 35064 35131 35172
spec 35140 1 35170
mp 363 35174 2416
mp 34301 35173 35175
intro 35176
intro 35177
gen 35178
gen 35179
gen 35180
gen 35181
gen 35182
mp 370 35056 35183
intro 35184
mp 321 2416 34351
intro 35186
dne 35187
mp 313 2416 35188
spec 35059 1 2416
= 34363 1
subst 35191 315 142 22395 34370
mp 325 35190 35192
intro 35193
mp 35061 2416 35194
intro 35195
gen 35196
mp 318 22388 35197
intro 35198
dne 35199
mp 328 35189 35200
intro 35201
intro 35202
gen 35203
gen 35204
gen 35205
gen 35206
mp 336 35185 35207
intro 35208
imp 266 89
all 35210
= 262 34503
= 23024 18892
= 142 127
imp 35213 35214
spec 31862 17 31863
spec 35215 261 35216
+ 26086 142
= 35218 1
= 392 1
+ 25632 127
+ 26086 127
= 35221 35222
= 416 256
imp 35224 89
all 35225
imp 35226 89
= 254 545
imp 35228 89
all 35229
imp 35230 89
+ 622 127
= 35232 392
+ 25632 142
= 35234 392
imp 35235 219
imp 35233 35236
imp 35231 35237
= 2217 2229
imp 35239 89
all 35240
imp 35241 89
+ 2168 142
= 35243 550
* 545 1
+ 35245 255
= 35246 550
imp 35247 219
imp 35244 35248
imp 35242 35249
all 35250
= 9582 2345
imp 35252 89
all 35253
imp 35254 89
+ 2230 255
= 35256 602
* 2229 1
+ 35258 17
= 35259 602
imp 35260 219
imp 35257 35261
imp 35255 35262
all 35263
all 35264
= 254 9678
imp 35266 89
all 35267
imp 35268 89
+ 12612 127
= 35270 1785
* 2345 1
+ 35272 17
= 35273 1785
imp 35274 219
imp 35271 35275
imp 35269 35276
all 35277
all 35278
all 35279
all 31794
spec 274 255 2416
spec 35281 142 35282
spec 35280 17 35283
spec 35265 127 35284
spec 35251 1 35285
spec 35238 5 35286
mp 35227 35287 2416
mp 266 35288 2416
mp 263 35289 2416
mp 123 29555 35290
= 2217 545
imp 35292 89
all 35293
imp 35294 89
= 35218 392
= 35221 392
imp 35297 1517
imp 35296 35298
imp 35295 35299
= 9582 2229
imp 35301 89
all 35302
imp 35303 89
+ 2168 255
= 35305 550
+ 35245 142
= 35307 550
imp 35308 219
imp 35306 35309
imp 35304 35310
all 35311
= 13903 2345
imp 35313 89
all 35314
imp 35315 89
+ 2230 392
= 35317 602
imp 35318 35261
imp 35316 35319
all 35320
all 35321
spec 35280 127 35283
spec 35322 17 35323
spec 35312 5 35324
spec 35300 1 35325
mp 260 35326 2416
mp 263 35327 2416
mp 266 35328 2416
mp 219 35291 35329
subst 722 5 1 35330 2547
subst 1160 1 5 35331 14642
refl 34503
law 35333
subst 35223 5 1 35332 35334
= 1 35232
refl 265
law 35337
subst 35336 265 255 2416 35338
subst 35220 265 34503 35335 35339
subst 35219 255 34503 35340 2416
mp 35212 35217 35341
mp 19486 2416 35342
intro 35343
gen 35344
mp 35211 2416 35345
intro 35346
dne 35347
mp 37 2416 35348
intro 35349
gen 35350
mp 285 2416 35351
intro 35352
dne 35353
intro 35354
mp 298 2416 2416
intro 35356
intro 35357
mp 300 2416 35358
intro 35359
dne 35360
mp 298 35355 35361
intro 35362
mp 300 2416 34580
intro 35364
dne 35365
mp 293 35363 35366
intro 35367
mp 301 35368 2416
intro 35369
mp 286 2416 2416
intro 35371
intro 35372
mp 288 2416 35373
intro 35374
dne 35375
mp 286 35370 35376
intro 35377
intro 33789
intro 35379
mp 288 2416 35380
intro 35381
dne 35382
mp 280 35378 35383
intro 35384
mp 289 35385 2416
intro 35386
intro 35387
gen 35388
gen 35389
gen 35390
gen 35391
mp 307 35209 35392
intro 35393
s 35218
+ 35395 1
= 35396 35218
imp 35397 89
all 35398
imp 35399 89
spec 196 262 2416
+ 35232 1
= 35402 35218
imp 35403 89
all 35404
imp 35405 89
= 35396 35232
imp 35407 89
all 35408
imp 35409 89
+ 34179 255
s 35411
+ 35412 1
* 545 17
+ 35414 142
= 35413 35415
imp 35416 89
all 35417
imp 35418 89
+ 35415 1
= 35420 5
imp 35421 89
all 35422
imp 35423 89
= 35413 5
imp 35425 89
all 35426
imp 35427 89
imp 35424 35428
imp 35419 35429
* 2229 142
+ 35431 392
s 35432
+ 35433 1
= 35434 17
imp 35435 89
all 35436
imp 35437 89
= 35434 5
imp 35439 89
all 35440
imp 35441 89
imp 123 35442
imp 35438 35443
all 35444
s 262
spec 140 35446 2416
spec 35445 265 35447
spec 35430 262 35448
+ 26086 256
+ 35450 1
= 35451 35232
imp 35452 89
all 35453
imp 35454 89
= 35396 35450
imp 35456 89
all 35457
imp 35458 89
+ 34179 545
= 35413 35460
imp 35461 89
all 35462
imp 35463 89
+ 35460 1
= 35465 5
imp 35466 89
all 35467
imp 35468 89
imp 35469 35428
imp 35464 35470
spec 35445 34539 35447
spec 35471 265 35472
+ 26086 253
+ 35474 1
= 35475 35450
imp 35476 89
all 35477
imp 35478 89
= 35396 35474
imp 35480 89
all 35481
imp 35482 89
+ 34179 256
= 35413 35484
imp 35485 89
all 35486
imp 35487 89
+ 35484 1
= 35489 5
imp 35490 89
all 35491
imp 35492 89
imp 35493 35428
imp 35488 35494
+ 261 276
spec 35445 35496 35447
spec 35495 34539 35497
= 35446 35496
= 35395 1
imp 35500 35428
spec 125 35446 2416
spec 35501 35496 35502
= 1 35474
addS 261 127
law 35505
refl 35496
law 35507
subst 35504 35496 35446 35506 35508
mp 35499 35503 35509
mp 35483 35498 35510
+ 26086 1
= 35512 26086
imp 35513 89
all 35514
imp 35515 89
+ 34179 1
= 35517 34179
imp 35518 89
all 35519
imp 35520 89
+ 34179 5
= 35489 35522
imp 35523 89
all 35524
imp 35525 89
imp 31923 35526
imp 35521 35527
+ 35431 1
= 35529 35431
imp 35530 89
all 35531
imp 35532 89
+ 35431 17
+ 35534 1
+ 35431 5
= 35535 35536
imp 35537 89
all 35538
imp 35539 89
imp 123 35540
imp 35533 35541
all 35542
+ 20815 1
= 35544 127
imp 35545 89
all 35546
imp 35547 89
+ 20815 17
+ 35549 1
= 35550 150
imp 35551 89
all 35552
imp 35553 89
imp 123 35554
imp 35548 35555
all 35556
all 35557
spec 159 261 2416
spec 35558 261 35559
spec 35543 276 35560
spec 35528 253 35561
spec 107 261 2416
mp 35516 35562 35563
mp 260 35564 2416
mp 35479 35511 35565
mp 35459 35473 35566
+ 622 1
= 35568 35232
imp 35569 89
all 35570
imp 35571 89
= 35451 622
imp 35573 89
all 35574
imp 35575 89
= 35465 35414
imp 35577 89
all 35578
imp 35579 89
+ 35414 1
= 35581 5
imp 35582 89
all 35583
imp 35584 89
imp 35585 35469
imp 35580 35586
+ 35431 2229
+ 35588 1
= 35589 17
imp 35590 89
all 35591
imp 35592 89
= 35589 5
imp 35594 89
all 35595
imp 35596 89
imp 123 35597
imp 35593 35598
all 35599
spec 140 34539 2416
spec 35600 264 35601
spec 35587 265 35602
* 256 183
+ 35604 1
= 35605 622
imp 35606 89
all 35607
imp 35608 89
= 35451 35604
imp 35610 89
all 35611
imp 35612 89
* 545 276
= 35465 35614
imp 35615 89
all 35616
imp 35617 89
+ 35614 1
= 35619 5
imp 35620 89
all 35621
imp 35622 89
imp 35623 35469
imp 35618 35624
spec 35600 34535 35601
spec 35625 264 35626
= 34539 34535
= 35450 1
imp 35629 35469
spec 125 34539 2416
spec 35630 34535 35631
= 1 35604
mulS 253 5
law 35634
refl 34535
law 35636
subst 35633 34535 34539 35635 35637
mp 35628 35632 35638
mp 35613 35627 35639
= 35619 2168
imp 35641 89
all 35642
imp 35643 89
imp 20406 35644
imp 34178 35645
= 13903 2229
imp 35647 89
all 35648
imp 35649 89
* 2229 17
+ 35651 1
= 35652 2230
imp 35653 89
all 35654
imp 35655 89
imp 123 35656
imp 35650 35657
all 35658
= 13949 127
imp 35660 89
all 35661
imp 35662 89
* 2345 17
+ 35664 1
= 35665 163
imp 35666 89
all 35667
imp 35668 89
imp 123 35669
imp 35663 35670
all 35671
all 35672
spec 172 253 2416
spec 35673 253 35674
spec 35659 6 35675
spec 35646 1 35676
mp 34174 35677 34212
mp 201 35678 2416
mp 35609 35640 35679
mp 35576 35603 35680
= 265 265
spec 35570 17 2416
mp 35682 35683 35338
intro 35684
mp 35572 35681 35685
mp 35455 35567 35686
mp 35410 35449 35687
= 265 262
= 35232 1
imp 35690 35424
spec 125 265 2416
spec 35691 262 35692
= 1 35218
refl 262
law 35695
subst 35694 262 255 2416 35696
subst 35690 255 262 35697 2416
mp 35689 35693 35698
mp 35406 35688 35699
mp 35400 35401 35700
intro 35701
mp 201 35702 27871
intro 35703
dne 35704
intro 35705
intro 35706
intro 35707
gen 35708
gen 35709
gen 35710
gen 35711
gen 35712
gen 35713
mp 275 35394 35714
intro 35715
imp 1160 89
spec 224 5 24802
mp 219 35718 33424
spec 34899 1 34900
subst 1160 1 5 2416 14642
mp 119 35720 35721
mp 123 2416 35722
intro 35723
mp 35717 35719 35724
intro 35725
gen 35726
gen 35727
mp 252 35716 35728
intro 35729
imp 132 89
= 236 235
= 235 30755
imp 35733 31099
imp 25434 35734
= 30755 236
imp 35736 961
imp 22534 35737
all 35738
spec 241 5 2416
spec 35739 17 35740
spec 35735 1 35741
imp 26999 1551
spec 221 17 2416
spec 35743 5 35744
mp 35731 35745 2416
mp 1039 35742 35746
* 127 6
= 1 35748
refl 235
law 35750
subst 35749 235 236 2416 35751
mp 35732 35747 35752
subst 722 5 17 35753 2547
mp 37 2416 35754
intro 35755
= 30755 235
imp 35757 19486
imp 147 35758
* 142 208
= 35760 236
imp 35761 28873
imp 21518 35762
all 35763
spec 241 17 2416
spec 35764 5 35765
spec 35759 1 35766
mp 132 35767 2416
mp 237 35768 2416
mp 37 2416 35769
intro 35770
mp 35731 35756 35771
intro 35772
dne 35773
intro 35774
gen 35775
gen 35776
gen 35777
mp 245 35730 35778
intro 35779
= 26615 0
= 142 143
= 1 23226
refl 18628
law 35784
subst 35783 18628 127 23975 35785
subst 35782 0 1 29869 35786
subst 19487 128 17 2416 35787
intro 35788
= 34541 0
= 16263 0
imp 35791 206
spec 233 64 2416
spec 35792 1 35793
+ 16123 5
= 35795 1
= 1 27008
mulS 1 5
law 35798
refl 26615
law 35800
subst 35797 26615 34541 35799 35801
subst 35796 26615 0 2416 35802
mp 35790 35794 35803
mp 206 35789 35804
intro 35805
+ 35748 26615
+ 35748 0
= 35807 35808
+ 1 27008
= 35810 25490
= 27008 0
imp 35811 35812
+ 1 27013
= 35814 13
= 27013 5
imp 35815 35816
all 35817
spec 46 26615 2416
spec 35818 0 35819
spec 35813 35748 35820
* 142 183
+ 35822 27008
= 35823 1
* 128 6
* 11184 183
= 35826 1
* 17 6
* 127 183
= 35829 1
+ 35822 0
= 1 35831
add0 35748
law 35833
refl 35808
law 35835
subst 35832 35808 35748 35834 35836
= 1 35822
refl 35748
law 35839
subst 35838 35748 35828 2416 35840
subst 35830 35748 35808 35837 35841
= 35826 27758
refl 35825
law 35844
subst 35843 128 17 2416 35845
subst 35827 35828 35808 35842 35846
+ 10114 127
+ 64 35848
+ 1 35849
= 1 35826
* 18892 3737
* 29556 18862
= 35853 1
+ 1 64
+ 35855 35848
+ 25727 1
+ 5 16263
= 35857 35858
spec 22 64 3706
spec 35859 35848 35860
* 1 3737
* 127 3737
+ 35862 35863
* 5 18862
* 142 18862
+ 35865 35866
= 35867 1
+ 35855 35863
+ 25727 35866
= 35870 35857
= 35866 1
+ 127 10114
spec 23438 10114 23439
+ 11477 163
+ 13614 161
= 35876 1
+ 127 163
+ 142 161
= 35879 143
refl 35878
law 35881
subst 35880 163 10114 24339 35882
= 35876 26013
refl 35875
law 35885
subst 35884 11477 127 13619 35886
subst 35877 35878 35873 35883 35887
spec 13631 5 13637
subst 35872 35875 35873 35888 35889
subst 35872 35873 35848 35874 35890
refl 35869
law 35892
subst 35871 35863 35848 35891 35893
+ 1 35866
= 35867 35895
= 35865 1
+ 52 64
+ 7197 16123
= 35899 17063
refl 35898
law 35901
subst 35900 52 1 7201 35902
spec 7207 5 7209
subst 35897 35898 35855 35903 35904
refl 35864
law 35906
subst 35896 35862 35855 35905 35907
subst 35868 35869 35856 35894 35908
* 29556 1
+ 59 847
= 35910 35911
spec 79 127 7224
spec 35912 3737 35913
subst 35854 35864 35856 35909 35914
subst 35854 35856 35850 35861 35915
* 18892 6
* 29556 183
= 35918 35910
refl 35917
law 35920
subst 35919 6 3737 25478 35921
spec 23438 1 23439
subst 35843 128 18892 35923 35845
subst 35827 35917 35852 35922 35924
subst 35827 35852 35850 35916 35925
subst 35851 35825 35850 35926 35845
+ 35848 35855
+ 1095 142
+ 35929 25727
= 35930 1
+ 64 127
+ 1 35932
+ 10114 35933
+ 16123 142
+ 5 35935
+ 1095 35936
= 35937 1
+ 10114 35932
+ 1 35939
+ 1095 35935
+ 5 35941
= 35942 8
+ 1095 16263
+ 16123 10258
= 35944 35945
spec 25905 64 25906
spec 35946 127 35947
refl 35940
law 35949
subst 35943 35939 35849 35948 35950
spec 25905 1 25906
spec 10260 35932 35952
subst 35938 35940 35850 35951 35953
+ 127 35855
+ 10114 35955
+ 142 25727
+ 1095 35957
= 35958 10258
= 35957 1
+ 127 64
+ 1 35961
+ 142 16123
+ 5 35963
= 35964 8
spec 23438 64 23439
refl 35962
law 35967
subst 35965 35961 35932 35966 35968
spec 18927 64 23457
subst 35960 35962 35933 35969 35970
refl 35956
law 35972
subst 35959 35955 35933 35971 35973
+ 35929 1
+ 1095 143
= 35975 35976
+ 1831 5
+ 35978 1
= 35979 25901
all 35980
spec 23 10114 2416
spec 35981 127 35982
spec 35977 35855 35983
subst 35931 35956 35934 35974 35984
subst 35931 35934 35850 35954 35985
+ 35848 26615
+ 35929 27008
= 35988 35975
= 27008 1
= 27008 59
subst 35991 6 3737 25478 35801
subst 35990 35862 35855 35905 35992
refl 35987
law 35994
subst 35989 26615 35855 35993 35995
= 35823 35810
= 35822 1
= 35822 847
subst 35999 6 3737 25478 35840
subst 35998 35863 35848 35891 36000
refl 35807
law 36002
subst 35997 35748 35848 36001 36003
subst 35824 35987 35928 35996 36004
subst 35824 35928 35850 35986 36005
subst 35824 35850 35825 35927 36006
subst 35824 35825 35808 35847 36007
mp 35809 35821 36008
mp 35781 35806 36009
mp 19486 2416 36010
intro 36011
gen 36012
mp 131 2416 36013
intro 36014
dne 36015
intro 36016
intro 36017
gen 36018
gen 36019
gen 36020
mp 242 35780 36021
intro 36022
+ 5 208
= 36024 0
= 208 0
imp 36025 36026
imp 232 36027
all 36028
= 25490 0
imp 36030 28716
ind 232
mp 36031 36032 28767
= 9 0
nz 8
law 36035
s 18
= 36037 1
+ 17 6
= 1 36039
addS 5 1
law 36041
refl 36024
law 36043
subst 36040 36024 9 36042 36044
subst 36038 36024 0 2416 36045
mp 36034 36036 36046
intro 36047
dne 36048
intro 36049
intro 36050
gen 36051
mp 36029 36033 36052
gen 36053
mp 234 36023 36054
intro 36055
spec 21775 1 21776
spec 24574 5 36057
spec 20637 1 20638
mp 123 36059 2416
mp 202 36060 2416
mp 201 36058 36061
mp 219 36062 2416
mp 21757 21758 36063
intro 36064
dne 36065
intro 36066
intro 36067
gen 36068
gen 36069
mp 230 36056 36070
intro 36071
mp 207 33838 2416
= 254 127
imp 36074 89
all 36075
imp 36076 89
spec 36075 1 2416
+ 253 5
= 36079 1
= 1 148
refl 150
law 36082
subst 36081 150 17 2416 36083
subst 697 17 150 36084 2537
= 36079 143
+ 51 18892
+ 127 208
+ 142 6
= 1 36089
= 36089 1
+ 142 3737
= 36092 1
+ 51 11184
= 36094 445
refl 18924
law 36096
subst 36095 128 18892 35923 36097
+ 142 445
+ 51 143
= 36099 36100
spec 23449 51 23450
spec 36101 1 36102
subst 36093 18924 36087 36098 36103
= 36089 143
refl 36088
law 36106
subst 36105 208 445 25504 36107
subst 36091 18923 36087 36104 36108
subst 36090 36088 36087 36109 36107
+ 18864 1
+ 18921 5
= 36112 1
+ 18921 1
= 36114 36100
spec 3740 127 3741
spec 36115 1 36116
subst 36113 18924 36087 36098 36117
= 36079 13
refl 416
law 36120
subst 36119 276 18864 23985 36121
subst 36080 36111 36087 36118 36122
subst 36080 36087 36088 36110 36123
subst 36086 208 5 26234 36124
subst 36080 150 17 36085 36125
mp 24569 36078 36126
intro 36127
mp 36077 2416 36128
intro 36129
gen 36130
mp 211 36073 36131
intro 36132
dne 36133
mp 24572 2416 36134
intro 36135
= 127 128
subst 36137 0 1 29869 18634
subst 9618 25 5 2416 36138
mp 37 2416 36139
intro 36140
dne 36141
mp 24572 2416 36142
intro 36143
mp 207 36136 36144
intro 36145
dne 36146
mp 24572 2416 36147
intro 36148
gen 36149
mp 122 2416 36150
intro 36151
dne 36152
intro 36153
intro 36154
gen 36155
gen 36156
mp 226 36072 36157
intro 36158
imp 201 89
= 8 183
imp 36161 89
all 36162
imp 36163 89
imp 36160 36164
all 36165
imp 221 36166
all 36167
imp 112 89
imp 36169 663
all 36170
ind 221
mp 112 2416 24580
intro 36173
dne 36174
intro 36175
gen 36176
mp 36171 36172 36177
spec 189 17 19992
spec 35743 1 2416
imp 1699 31731
spec 190 17 2416
spec 36181 1 36182
mp 136 36183 2416
subst 21772 208 5 26234 36184
mp 24572 2416 36185
intro 36186
mp 1521 36180 36187
mp 1517 36179 36188
subst 19591 208 5 26234 36189
mp 30993 2416 36190
intro 36191
gen 36192
mp 211 36073 36193
intro 36194
dne 36195
mp 36164 2416 36196
intro 36197
spec 112 6 2416
subst 26932 0 1 29869 36199
mp 36164 2416 36200
intro 36201
mp 207 36198 36202
intro 36203
dne 36204
intro 36205
gen 36206
intro 36207
gen 36208
mp 36168 36178 36209
mp 222 36159 36210
intro 36211
imp 36026 89
= 6 208
imp 36214 89
all 36215
imp 36216 89
imp 36213 36217
imp 213 36218
all 36219
imp 28716 89
= 0 208
imp 36222 89
all 36223
imp 36224 89
imp 36221 36225
ind 213
mp 28716 2416 28766
intro 36228
dne 36229
intro 36230
mp 36226 36227 36231
= 208 208
spec 36215 1 2416
refl 208
law 36235
mp 36233 36234 36236
intro 36237
intro 36238
intro 36239
gen 36240
mp 36220 36232 36241
mp 214 36212 36242
intro 36243
mp 201 36058 2416
spec 125 1 2416
spec 124 5 36246
mp 1160 36247 29457
mp 219 36245 36248
mp 21757 21758 36249
intro 36250
intro 36251
gen 36252
gen 36253
mp 205 36244 36254
intro 36255
nz 1
law 36257
= 36024 25464
+ 1 6
= 36260 25490
= 6 0
imp 36261 36262
+ 1 183
= 36264 13
= 183 5
imp 36265 36266
all 36267
spec 46 208 2416
spec 36268 0 36269
spec 36263 5 36270
= 36039 1
subst 25447 5 25464 29964 2416
+ 17 3737
= 36274 1
spec 15832 1 15838
subst 36275 2791 25444 25454 36276
= 36039 25
subst 36278 208 445 25504 36044
subst 36272 2790 25444 36277 36279
subst 36272 25444 7 25483 36280
subst 36272 7 25464 36273 36281
mp 36259 36271 36282
mp 36026 36258 36283
mp 89 2416 36284
intro 36285
gen 36286
mp 194 2416 36287
intro 36288
dne 36289
intro 36290
gen 36291
mp 197 36256 36292
intro 36293
spec 31753 1 2416
+ 276 5
= 36296 208
subst 722 5 25 29848 2547
= 36296 1
+ 51 42
s 25
s 150
= 1 36302
= 36302 1
+ 42 51
+ 1250 51
= 36306 1
+ 1 18862
spec 2792 17 2794
+ 1 15840
+ 5 18896
= 36311 8
refl 36310
law 36313
subst 36312 15840 18862 18895 36314
= 29648 15834
spec 22 17 3706
spec 36316 51 36317
subst 36307 36310 36308 36315 36318
subst 36307 36308 36300 36309 36319
s 42
= 1 36306
+ 42 0
s 36323
+ 1250 0
s 36325
= 36326 208
add0 42
law 36328
refl 36324
law 36330
subst 36327 36323 42 36329 36331
addS 42 0
law 36333
subst 36307 36324 36321 36332 36334
refl 36305
law 36336
subst 36322 36305 36321 36335 36337
= 36302 208
refl 36301
law 36340
subst 36339 25 42 29585 36341
subst 36304 36321 36305 36338 36342
subst 36304 36305 36300 36320 36343
subst 36303 36301 36300 36344 36341
+ 18864 5
= 36346 1
+ 51 150
= 36348 445
refl 15831
law 36350
subst 36349 25 42 29585 36351
= 36111 18924
spec 3740 17 3741
spec 36353 1 36354
subst 36347 15831 36300 36352 36355
= 36296 13
refl 184
law 36358
subst 36357 183 18862 18911 36359
subst 36299 25455 36300 36356 36360
subst 36299 36300 36301 36345 36361
subst 36297 25 5 36298 36362
mp 185 36295 36363
intro 36364
mp 31755 2416 36365
intro 36366
gen 36367
mp 122 2416 36368
intro 36369
dne 36370
intro 36371
gen 36372
gen 36373
mp 191 36294 36374
intro 36375
spec 145 1 2416
+ 128 5
= 36378 18
= 11388 128
= 11184 127
imp 36380 36381
= 21219 8
= 21218 5
imp 36383 36384
all 36385
spec 40 128 2416
spec 36386 17 36387
spec 36382 5 36388
+ 11184 17
= 36390 1
+ 1 1250
+ 148 5
= 1 36393
= 36393 1
+ 1202 5
= 36396 1
+ 5 18892
spec 32 127 23308
+ 17 11184
= 36400 25
refl 15834
law 36402
subst 36401 128 18892 35923 36403
+ 17 143
= 29657 36405
spec 15853 127 15854
spec 36406 1 36407
subst 36397 15834 36398 36404 36408
subst 36397 36398 36392 36399 36409
= 36393 13
refl 174
law 36412
subst 36411 150 1250 33042 36413
subst 36395 29648 36392 36410 36414
subst 36394 174 36392 36415 36413
+ 18892 5
+ 29556 17
= 36418 1
+ 1 150
+ 5 148
= 36421 8
refl 36420
law 36423
subst 36422 150 1250 33042 36424
+ 29556 1
= 36426 18926
spec 22 127 3706
spec 36427 5 36428
subst 36419 36420 36392 36425 36429
= 36390 42
refl 36378
law 36432
subst 36431 128 18892 35923 36433
subst 36391 36417 36392 36430 36434
subst 36391 36392 174 36416 36435
subst 36391 174 18 2416 36436
mp 36379 36389 36437
mp 129 36377 36438
intro 36439
mp 147 2416 36440
intro 36441
gen 36442
mp 177 2416 36443
intro 36444
dne 36445
intro 36446
gen 36447
gen 36448
gen 36449
mp 182 36376 36450
intro 36451
+ 2040 1
= 36453 161
imp 36454 89
all 36455
imp 36456 89
+ 18713 1
= 36458 2040
imp 36459 89
all 36460
imp 36461 89
+ 10114 847
+ 2040 36463
= 36464 161
spec 36460 36463 2416
+ 1095 64
+ 18713 36467
= 36468 649
= 1 22869
refl 1627
law 36471
subst 36470 1627 142 2416 36472
subst 2556 142 1627 36473 2558
* 22869 5
+ 1095 36475
+ 18713 36476
* 22869 1
= 36477 36478
= 1 11184
refl 128
law 36481
subst 36480 128 17 2416 36482
subst 697 17 128 36483 2537
= 36477 1
+ 10114 1831
+ 14731 36486
+ 64 36487
* 1627 128
* 22869 11184
= 1 36490
= 36490 1
* 29563 18892
+ 17 392
* 36494 29556
= 36495 1
+ 64 10114
+ 14731 1831
+ 36497 36498
+ 16123 1095
+ 393 20062
+ 36500 36501
= 36502 1
+ 10114 36498
+ 64 36504
+ 1095 36501
+ 16123 36506
= 36507 16263
+ 1095 22952
+ 393 10258
= 36509 36510
spec 25905 14731 25906
spec 36511 1831 36512
refl 36505
law 36514
subst 36508 36504 36487 36513 36515
+ 36500 1
= 36517 35945
spec 17729 10114 17730
spec 36518 36498 36519
subst 36503 36505 36488 36516 36520
* 5 18892
* 255 18892
+ 36522 36523
* 17 29556
* 392 29556
+ 36525 36526
= 36527 1
+ 36497 36523
+ 36500 36526
= 36530 36517
= 36526 1
+ 814 2040
+ 1333 18713
= 36534 1
+ 14731 2040
+ 393 18713
= 36537 22952
spec 23519 127 23520
refl 36536
law 36540
subst 36538 2040 1831 36539 36541
+ 1 18713
= 36534 36543
refl 36533
law 36545
subst 36544 814 14731 23521 36546
subst 36535 36536 36498 36542 36547
* 392 8
+ 1333 1335
= 36549 36550
spec 33474 1 33475
spec 36551 127 36552
subst 36532 36533 36498 36548 36553
refl 36529
law 36555
subst 36531 36523 36498 36554 36556
+ 1 36526
= 36527 36558
= 36525 1
+ 59 10114
+ 69 1095
= 36562 25749
refl 36561
law 36564
subst 36563 59 64 17107 36565
spec 72 127 17162
subst 36560 36561 36497 36566 36567
refl 36524
law 36569
subst 36559 36522 36497 36568 36570
subst 36528 36529 36499 36557 36571
* 36494 1
+ 70 1335
= 36573 36574
spec 17179 255 17180
spec 36575 18892 36576
subst 36496 36524 36499 36572 36577
subst 36496 36499 36488 36521 36578
* 29563 128
* 36494 11184
= 36581 36573
refl 36580
law 36583
subst 36582 128 18892 35923 36584
* 1 11184
= 36490 36586
spec 23163 5 23164
refl 36489
law 36589
subst 36587 1627 29563 36588 36590
subst 36492 36580 36493 36585 36591
subst 36492 36493 36488 36579 36592
subst 36491 36489 36488 36593 36590
+ 14731 10114
+ 64 36595
+ 1831 36596
+ 393 1095
+ 16123 36598
+ 20062 36599
= 36600 1
+ 1831 36595
+ 64 36602
+ 20062 36598
+ 16123 36604
= 36605 16263
= 36604 1
+ 1831 10114
+ 14731 36608
+ 20062 1095
+ 393 36610
= 36611 22952
+ 20062 1
+ 1 20062
= 36613 36614
spec 15 1831 2416
spec 36615 10114 36616
refl 36609
law 36618
subst 36612 36608 36486 36617 36619
+ 20062 22952
+ 393 36613
= 36621 36622
+ 20089 8
+ 20089 1
+ 5 36625
= 36624 36626
all 36627
spec 34 1831 2416
spec 36628 14731 36629
spec 36623 10114 36630
subst 36607 36609 36487 36620 36631
refl 36603
law 36633
subst 36606 36602 36487 36632 36634
+ 20062 16263
+ 16123 36613
= 36636 36637
spec 36628 64 36629
spec 36638 36595 36639
subst 36601 36603 36488 36635 36640
+ 10114 13652
+ 1831 36642
+ 20062 36476
= 36644 36613
= 36476 1
+ 64 14731
+ 10114 36647
+ 16123 393
+ 1095 36649
= 36650 1
+ 10114 14731
+ 64 36652
+ 1095 393
+ 16123 36654
= 36655 16263
spec 25750 14731 25751
refl 36653
law 36658
subst 36656 36652 36595 36657 36659
spec 35946 14731 35947
subst 36651 36653 36596 36660 36661
= 36476 10258
= 36475 1
* 29563 1
* 36494 5
= 36666 1
+ 59 814
+ 69 1333
= 36669 1
+ 64 814
+ 16123 1333
= 36672 16263
refl 36671
law 36674
subst 36673 814 14731 23521 36675
= 36669 23525
refl 36668
law 36678
subst 36677 59 64 17107 36679
subst 36670 36671 36647 36676 36680
spec 36575 1 36576
subst 36667 36668 36647 36681 36682
= 36475 64
refl 13652
law 36685
subst 36684 1627 29563 36588 36686
subst 36664 36665 36647 36683 36687
refl 36642
law 36689
subst 36663 13652 36647 36688 36690
subst 36646 36648 36596 36662 36691
refl 36643
law 36693
subst 36645 36642 36596 36692 36694
+ 1 36476
= 36477 36696
+ 2040 36642
refl 36698
law 36699
subst 36697 2040 1831 36539 36700
subst 36485 36643 36597 36695 36701
subst 36485 36597 36488 36641 36702
subst 36485 36488 36489 36594 36703
subst 36479 128 17 36484 36704
subst 36469 1627 142 36474 36705
mp 36465 36466 36706
intro 36707
mp 36462 2416 36708
intro 36709
gen 36710
mp 131 2416 36711
intro 36712
dne 36713
mp 36457 2416 36714
intro 36715
gen 36716
mp 146 2416 36717
intro 36718
dne 36719
intro 36720
intro 36721
gen 36722
gen 36723
gen 36724
gen 36725
mp 173 36452 36726
intro 36727
+ 18855 1
= 36729 148
imp 36730 89
all 36731
imp 36732 89
+ 2043 1
= 36734 18855
imp 36735 89
all 36736
imp 36737 89
+ 18855 8
= 36739 148
spec 36736 8 2416
+ 2043 18
= 36742 18892
= 36742 29775
= 36742 1
+ 5 18918
+ 1 36746
+ 1627 128
+ 22869 11184
= 1 36749
= 36749 1
+ 29563 18892
+ 36494 29556
= 36753 1
+ 1 18918
+ 5 36755
spec 32 18918 23308
+ 255 18892
+ 5 36758
+ 392 29556
+ 17 36760
= 36761 25
= 36760 1
+ 1 18855
+ 5 2043
= 36765 8
spec 23163 127 23164
refl 36764
law 36768
subst 36766 18855 18918 36767 36769
+ 550 8
+ 5 21285
= 36771 36772
all 36773
spec 34 255 2416
spec 36774 1 36775
spec 18884 127 36776
subst 36763 36764 36755 36770 36777
refl 36759
law 36779
subst 36762 36758 36755 36778 36780
+ 36494 1
+ 17 18882
= 36782 36783
spec 15853 255 15854
spec 36784 18892 36785
subst 36754 36759 36756 36781 36786
subst 36754 36756 36747 36757 36787
+ 29563 128
+ 36494 11184
= 36790 36782
refl 36789
law 36792
subst 36791 128 18892 35923 36793
+ 1 11184
= 36749 36795
refl 36748
law 36797
subst 36796 1627 29563 36588 36798
subst 36751 36789 36752 36794 36799
subst 36751 36752 36747 36788 36800
subst 36750 36748 36747 36801 36798
+ 18918 13
+ 30034 23030
= 36804 1
+ 1 29563
+ 127 36806
+ 5 36494
+ 142 36808
= 36809 1
+ 127 29563
+ 1 36811
+ 142 36494
+ 5 36813
= 36814 8
+ 142 25
= 36816 36405
spec 23449 5 23450
spec 36817 255 36818
refl 36812
law 36820
subst 36815 36811 36746 36819 36821
spec 18927 29563 23457
subst 36810 36812 36747 36822 36823
+ 255 13
+ 127 36825
+ 392 23030
+ 142 36827
= 36828 143
= 36827 1
+ 1 1627
+ 5 22869
= 36832 8
refl 36831
law 36834
subst 36833 1627 29563 36588 36835
spec 18884 5 36776
subst 36830 36831 36806 36836 36837
refl 36826
law 36839
subst 36829 36825 36806 36838 36840
+ 30034 1
+ 142 18882
= 36842 36843
spec 13580 255 13581
spec 36844 13 36845
subst 36805 36826 36807 36841 36846
subst 36805 36807 36747 36824 36847
+ 18918 8
+ 30034 18
= 36850 36842
refl 36849
law 36852
subst 36851 8 13 23254 36853
+ 1 18
= 36742 36855
refl 36739
law 36857
subst 36856 18855 18918 36767 36858
subst 36745 36849 36803 36854 36859
subst 36745 36803 36747 36848 36860
subst 36745 36747 36748 36802 36861
subst 36744 128 17 36484 36862
subst 36743 1627 142 36474 36863
mp 36740 36741 36864
intro 36865
mp 36738 2416 36866
intro 36867
gen 36868
mp 131 2416 36869
intro 36870
dne 36871
mp 36733 2416 36872
intro 36873
gen 36874
mp 146 2416 36875
intro 36876
dne 36877
intro 36878
intro 36879
gen 36880
gen 36881
gen 36882
gen 36883
mp 160 36728 36884
intro 36885
= 11389 17
spec 31745 8 2416
+ 255 18
= 36889 1
= 36889 13
= 1 21218
subst 36892 11184 127 2416 21354
subst 2540 127 11184 36893 2542
+ 1 29556
+ 21218 5
= 1 36896
= 36896 1
+ 21525 5
= 36899 1
+ 5 23024
spec 32 142 23308
+ 17 1627
= 36903 25
spec 18872 1 18873
refl 18926
law 36906
subst 36904 143 23024 36905 36907
+ 17 18870
= 29669 36909
spec 15853 142 15854
spec 36910 1 36911
subst 36900 18926 36901 36908 36912
subst 36900 36901 36895 36902 36913
= 36896 13
spec 18872 5 18873
refl 11388
law 36917
subst 36915 11184 29556 36916 36918
subst 36898 36426 36895 36914 36919
subst 36897 11388 36895 36920 36918
+ 142 13
+ 255 23030
= 36923 1
+ 5 21218
= 36925 8
refl 36795
law 36927
subst 36926 11184 29556 36916 36928
spec 18885 1 18886
spec 23448 5 36930
subst 36924 36795 36895 36929 36931
= 36889 18870
refl 11389
law 36934
subst 36933 8 13 23254 36935
subst 36890 36922 36895 36932 36936
subst 36890 36895 11388 36921 36937
subst 36891 11184 127 36894 36938
subst 36890 128 17 36484 36939
mp 36887 36888 36940
intro 36941
mp 31747 2416 36942
intro 36943
gen 36944
mp 131 2416 36945
intro 36946
dne 36947
mp 22534 2416 36948
intro 36949
gen 36950
mp 131 2416 36951
intro 36952
dne 36953
intro 36954
intro 36955
gen 36956
gen 36957
gen 36958
mp 141 36886 36959
intro 36960
= 25464 1
spec 121 0 2416
= 13379 1
subst 36964 5 1 2416 25468
mp 36962 36963 36965
intro 36966
intro 36967
gen 36968
gen 36969
mp 126 36961 36970
intro 36971
= 2525 208
spec 115 51 2416
= 1 6
subst 36975 208 445 25504 36236
subst 25489 445 208 36976 7266
mp 36973 36974 36977
intro 36978
gen 36979
mp 118 36972 36980
intro 36981
spec 110 1 2416
mp 3 36983 31568
intro 36984
gen 36985
mp 113 36982 36986
intro 36987
= 25490 1
spec 105 0 2416
mp 36989 36990 25494
intro 36991
gen 36992
mp 108 36988 36993
intro 36994
= 14936 0
spec 100 0 2416
mul0 1
law 36998
mp 36996 36997 36999
intro 37000
gen 37001
mp 103 36995 37002
intro 37003
spec 95 1 2416
mp 56 37005 6982
intro 37006
gen 37007
mp 98 37004 37008
intro 37009
spec 90 51 2416
mp 53 37011 7201
intro 37012
gen 37013
mp 93 37010 37014
intro 37015
* 69 208
* 17 236
= 37017 37018
imp 84 37019
all 37020
* 59 0
* 5 14936
= 37022 37023
ind 84
* 69 0
= 37026 1
= 28774 70
= 1 28770
refl 14936
law 37030
subst 37029 14936 0 36999 37031
refl 28770
law 37033
subst 37028 0 14936 37032 37034
= 1 28774
subst 37036 28770 0 28782 37034
subst 13244 28770 37023 37035 37037
mul0 59
law 37039
subst 37027 0 37023 37038 37040
mp 37024 37025 37041
* 914 6
= 37043 1
+ 82 69
* 914 5
+ 37046 914
= 37047 1
+ 83 69
+ 26157 914
= 37050 1
+ 59 5
* 17 37052
+ 69 17
* 127 37054
= 37055 703
= 1 35828
mulS 5 1
law 37058
refl 236
law 37060
subst 37057 236 37052 37059 37061
refl 37053
law 37063
subst 37056 37052 236 37062 37064
= 1 37055
* 127 682
+ 26157 703
= 37067 37068
spec 11151 59 11152
spec 37069 5 37070
subst 37066 37053 37049 37071 37064
subst 37051 37053 37018 37065 37072
= 37047 25253
refl 37045
law 37075
subst 37074 82 83 2416 37076
subst 37048 37049 37018 37073 37077
mulS 69 1
law 37079
subst 37044 37045 37018 37078 37080
intro 37081
gen 37082
mp 37021 37042 37083
gen 37084
gen 37085
mp 87 37016 37086
intro 37087
* 1223 5
= 37089 1
* 1 18
* 5 1223
= 37092 1
+ 10061 64
+ 10114 16123
= 37095 1
+ 70 64
+ 163 16123
= 37098 31349
spec 66 1 2416
spec 65 5 37100
refl 37097
law 37102
subst 37099 64 59 37101 37103
= 37095 17063
spec 65 17 37100
refl 37094
law 37107
subst 37105 10061 70 37106 37108
subst 37096 37097 77 37104 37109
* 5 128
+ 10114 59
= 37111 37112
spec 73 17 7208
spec 37113 5 37114
subst 37093 37094 77 37110 37115
* 1223 1
* 1 1223
= 37117 37118
spec 66 18 2416
spec 37119 1 37120
subst 37090 37091 77 37116 37121
gen 37122
gen 37123
gen 37124
mp 81 37088 37125
intro 37126
* 17 36024
+ 69 235
= 37128 37129
imp 72 37130
all 37131
* 5 25490
+ 59 28770
= 37133 37134
ind 72
* 17 25464
= 37137 1
= 69 1
+ 59 0
+ 69 0
= 37141 682
refl 37140
law 37143
subst 37142 0 28770 37037 37144
= 1 37141
add0 59
law 37147
subst 37146 37140 59 37148 37144
subst 37139 37140 37134 37145 37149
= 37137 70
refl 37133
law 37152
subst 37151 25490 1 25494 37153
subst 37138 59 37134 37150 37154
mp 37135 37136 37155
* 127 36039
= 37157 1
* 17 9
* 127 36037
= 37160 1
+ 68 17
* 127 18
+ 37163 127
= 37164 1
+ 71 17
+ 914 163
+ 37167 127
= 37168 1
+ 70 17
+ 69 37170
+ 163 127
+ 914 37172
= 37173 915
mulS 17 1
law 37175
subst 35749 235 37170 37176 35751
refl 37171
law 37178
subst 37174 37170 235 37177 37179
+ 37167 1
+ 914 31349
= 37181 37182
+ 27351 1
+ 946 8
= 37184 37185
all 37186
spec 23 69 2416
spec 37187 70 37188
spec 37183 17 37189
subst 37169 37171 37129 37180 37190
= 37164 18892
refl 37162
law 37193
subst 37192 68 71 2416 37194
subst 37165 37166 37129 37191 37195
mulS 17 8
law 37197
subst 37161 37162 37129 37196 37198
= 37157 703
refl 37128
law 37201
subst 37200 36024 9 36042 37202
subst 37158 37159 37129 37199 37203
intro 37204
gen 37205
mp 37132 37156 37206
gen 37207
gen 37208
mp 75 37127 37209
intro 37210
= 236 34288
imp 65 37212
all 37213
= 14936 48
ind 65
= 28770 1
subst 34807 48 0 29477 34809
subst 37217 0 48 37218 36999
mp 37215 37216 37219
= 35828 1
= 37054 1
+ 64 5
* 6 17
= 1 37224
spec 62 1 2416
spec 61 5 37226
refl 34288
law 37228
subst 37225 34288 37223 37227 37229
= 37054 42
refl 37052
law 37232
subst 37231 59 64 2416 37233
subst 37222 37223 34288 37230 37234
subst 37221 37052 34288 37235 37059
intro 37236
gen 37237
mp 37214 37220 37238
gen 37239
mp 67 37211 37240
intro 37241
* 6 208
+ 236 208
= 37243 37244
imp 61 37245
all 37246
+ 14936 0
= 34423 37248
ind 61
= 34427 1
= 1 28771
add0 14936
law 37253
refl 37248
law 37255
subst 37252 37248 14936 37254 37256
subst 13244 14936 37248 37257 37032
subst 37251 0 37248 37258 34431
mp 37249 37250 37259
* 183 6
= 37261 1
+ 25714 183
= 37263 1
+ 60 6
+ 69 5
+ 37266 183
= 37267 1
+ 60 5
s 37269
+ 37266 17
s 37271
= 37272 1
+ 37052 1
s 37274
+ 37054 5
s 37276
= 37277 1
+ 37052 208
+ 37054 6
= 37280 36260
refl 37279
law 37282
subst 37281 37052 236 37062 37283
= 1 37280
addS 37052 1
law 37286
subst 37285 37279 37275 37287 37283
subst 37278 37279 37244 37284 37288
= 37272 208
+ 37266 1
+ 682 5
= 37291 37292
+ 1610 1
+ 915 5
= 37294 37295
all 37296
spec 29 59 2416
spec 37297 1 37298
spec 37293 5 37299
refl 37270
law 37301
subst 37290 37269 37274 37300 37302
subst 37273 37275 37244 37289 37303
addS 60 5
law 37305
subst 37268 37270 37244 37304 37306
= 37263 36264
subst 37308 58 60 2416 34551
subst 37264 37265 37244 37307 37309
mulS 6 1
law 37311
subst 37262 34549 37244 37310 37312
intro 37313
gen 37314
mp 37247 37260 37315
gen 37316
mp 63 37242 37317
intro 37318
* 51 208
= 37320 208
imp 56 37321
all 37322
* 51 0
= 37324 0
ind 56
mul0 51
law 37327
mp 37325 37326 37328
* 51 6
= 37330 1
+ 55 51
+ 373 51
= 37333 1
+ 55 0
s 37335
+ 373 0
s 37337
= 37338 1
s 55
= 374 208
refl 37340
law 37342
subst 37341 55 1 2416 37343
= 37338 208
add0 55
law 37346
refl 37336
law 37348
subst 37345 37335 55 37347 37349
subst 37339 37340 208 37344 37350
addS 55 0
law 37352
subst 37334 37336 208 37351 37353
mulS 51 1
law 37355
subst 37331 37332 208 37354 37356
intro 37357
gen 37358
mp 37323 37329 37359
mp 57 37319 37360
intro 37361
= 7197 1
+ 14936 1
+ 28770 5
= 37365 1
= 37365 13
refl 37364
law 37368
subst 37367 14936 0 36999 37369
subst 37366 2 1 31568 37370
mulS 1 0
law 37372
subst 37363 37364 1 37371 37373
gen 37374
mp 54 37362 37375
intro 37376
* 0 208
= 37378 0
imp 49 37379
all 37380
* 0 0
= 37382 0
ind 49
mul0 0
law 37385
mp 37383 37384 37386
* 0 6
= 37388 1
+ 48 0
+ 1280 0
= 37391 1
add0 48
law 37393
subst 37392 48 0 2416 37394
mulS 0 1
law 37396
subst 37389 37390 0 37395 37397
intro 37398
gen 37399
mp 37381 37387 37400
mp 50 37377 37401
intro 37402
= 128 25
imp 37404 19486
= 143 8
imp 37406 28873
all 37407
spec 40 17 2416
spec 37408 5 37409
spec 37405 1 37410
= 1250 1
spec 14 5 7265
subst 37412 13 8 37413 2416
subst 29855 42 8 37414 29585
mp 36 37411 37415
intro 37416
gen 37417
gen 37418
gen 37419
mp 47 37403 37420
intro 37421
+ 17 208
= 37423 36024
imp 37424 37
imp 38 37425
all 37426
= 25464 25490
imp 37428 119
ind 38
subst 36964 25490 1 25494 2416
subst 962 25464 1 37431 29964
intro 37432
mp 37429 37430 37433
= 36301 9
inj 25 8
law 37436
+ 127 6
= 37438 1
subst 37439 36024 9 36042 2416
= 1 37438
addS 17 1
law 37442
refl 37423
law 37444
subst 37441 37423 36301 37443 37445
subst 36304 37423 9 37440 37446
mp 37435 37437 37447
mp 36 2416 37448
intro 37449
intro 37450
gen 37451
mp 37427 37434 37452
gen 37453
gen 37454
mp 41 37422 37455
intro 37456
+ 127 18
= 37458 1
+ 1223 5
= 37460 1
+ 23030 1
= 1240 23718
spec 15853 17 15854
spec 37463 1 37464
= 37460 13
refl 19
law 37467
subst 37466 18 23030 29634 37468
subst 37461 37462 31 37465 37469
= 1 37460
+ 1223 1
= 37472 23717
spec 11391 5 11392
spec 37473 1 37474
subst 37471 19 20 37475 37468
subst 37459 19 31 37470 37476
gen 37477
gen 37478
gen 37479
mp 35 37457 37480
intro 37481
+ 17 13
+ 150 17
= 1 37484
spec 11391 1 11392
spec 15852 5 37486
refl 26
law 37488
subst 37485 26 37483 37487 37489
= 37458 128
refl 20
law 37492
subst 37491 8 13 23254 37493
subst 37459 37483 26 37490 37494
subst 37461 20 26 37495 37475
gen 37496
gen 37497
gen 37498
mp 30 37482 37499
intro 37500
+ 18 208
+ 17 36024
= 37502 37503
imp 21 37504
all 37505
+ 8 0
+ 5 25490
= 37507 37508
ind 21
+ 18 0
= 37511 1
= 18 25
= 1 25464
refl 25490
law 37515
subst 37514 25490 1 25494 37516
subst 37513 1 25490 37517 29966
add0 8
law 37519
subst 37512 8 37508 37518 37520
mp 37509 37510 37521
+ 1223 6
= 37523 1
s 19
s 37460
= 37526 1
s 20
s 37458
= 37529 1
+ 17 9
+ 127 36037
= 37532 128
refl 37531
law 37534
subst 37533 9 36024 36045 37535
= 1 37532
addS 17 8
law 37538
subst 37537 37531 37528 37539 37535
subst 37530 37531 37503 37536 37540
= 37526 208
refl 37525
law 37543
subst 37542 19 20 2416 37544
subst 37527 37528 37503 37541 37545
addS 18 1
law 37547
subst 37524 37525 37503 37546 37548
intro 37549
gen 37550
mp 37506 37522 37551
gen 37552
gen 37553
mp 24 37501 37554
intro 37555
= 36024 25439
imp 14 37557
all 37558
= 25490 2
ind 14
= 1 33219
refl 2
law 37563
subst 37562 2 1 31568 37564
subst 36962 1 2 37565 25494
mp 37560 37561 37566
s 13
= 1 25442
spec 11 1 2416
spec 10 5 37570
subst 37569 25439 37568 37571 25506
= 36037 208
refl 9
law 37574
subst 37573 8 13 2416 37575
subst 36038 37568 25439 37572 37576
subst 36272 9 25439 37577 36042
intro 37578
gen 37579
mp 37559 37567 37580
gen 37581
mp 16 37556 37582
intro 37583
+ 6 208
s 36024
= 37585 37586
imp 10 37587
all 37588
+ 208 0
= 37590 25491
ind 10
+ 6 0
= 37593 1
subst 36214 1 25490 37517 36236
add0 208
law 37596
subst 37594 208 25491 37595 37597
mp 37591 37592 37598
+ 183 6
= 37600 1
s 7
s 25445
= 37603 1
s 9
s 36037
= 37606 208
refl 37605
law 37608
subst 37607 9 36024 36045 37609
= 37603 208
refl 37602
law 37612
subst 37611 7 9 2416 37613
subst 37604 37605 37586 37610 37614
addS 6 1
law 37616
subst 37601 37602 37586 37615 37617
intro 37618
gen 37619
mp 37589 37599 37620
gen 37621
mp 12 37584 37622
intro 37623
+ 0 208
= 37625 208
imp 3 37626
all 37627
= 28777 0
ind 3
mp 37629 37630 28779
+ 0 6
= 37632 1
s 2
s 33219
= 37635 208
refl 37634
law 37637
subst 37636 2 1 2416 37638
addS 0 1
law 37640
subst 37633 37634 208 37639 37641
intro 37642
gen 37643
mp 37628 37631 37644
mp 4 37624 37645"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, (((n3 + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n3) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n3) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n2) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((n4 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3) * n6))) → False)) → False) → False)) → False) → False)))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ n0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, ((n2 = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((n3 = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) * n4))) → False)) → False)))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((n2 = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) * (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0))))) → False)) → False)))))) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = n0)) ∧ (∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n3)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n3) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n3) * n5))) + n2))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n2)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n4)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((n4 + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3) * n5)) = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3) * n6))))) → False)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ n0))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * (Nat.succ (Nat.succ 0)))) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n5))) + n1)))))))) → ((∃ n4 : Nat, (n2 = (((Nat.succ (Nat.succ 0)) * n4) + (Nat.succ 0)))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∃ n4 : Nat, (n3 = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) * n4))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) → (∃ n3 : Nat, (n2 = ((Nat.succ 0) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1) * (((Nat.succ (Nat.succ 0)) * n3) + (Nat.succ 0)))))))))))))) :=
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
