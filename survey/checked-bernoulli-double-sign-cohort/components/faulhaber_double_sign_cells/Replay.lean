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
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n8
= 12 13
imp 14 6
all 15
imp 16 6
v n1
s 18
+ 19 2
* 11 4
s 21
= 20 22
imp 23 6
all 24
imp 25 6
v n7
* 2 22
+ 28 18
= 27 29
imp 30 6
all 31
imp 32 6
imp 33 6
imp 26 34
imp 35 6
v n4
s 37
v n13
* 38 39
s 40
= 12 41
imp 42 6
all 43
imp 44 6
v n14
* 2 41
+ 47 10
= 46 48
imp 49 6
all 50
imp 51 6
imp 52 6
imp 45 53
imp 54 6
v n11
* 38 56
s 57
= 20 58
imp 59 6
all 60
imp 61 6
v n12
* 2 58
+ 64 18
= 63 65
imp 66 6
all 67
imp 68 6
imp 69 6
imp 62 70
imp 71 6
+ 2 2
= 37 73
imp 74 6
all 75
imp 76 6
= 10 18
imp 77 78
imp 77 6
= 10 2
imp 80 81
imp 82 6
imp 79 83
imp 84 6
imp 85 6
imp 72 86
imp 87 6
imp 88 6
imp 55 89
imp 90 6
imp 91 6
all 92
imp 93 6
imp 94 6
all 95
imp 96 6
imp 36 97
imp 17 98
all 99
all 100
* 1 37
s 102
= 12 103
imp 104 6
all 105
imp 106 6
v n5
* 2 103
+ 109 10
= 108 110
imp 111 6
all 112
imp 113 6
imp 114 6
imp 107 115
imp 116 6
* 1 27
s 118
= 20 119
imp 120 6
all 121
imp 122 6
* 2 119
+ 124 18
= 13 125
imp 126 6
all 127
imp 128 6
imp 129 6
imp 123 130
imp 131 6
= 0 73
imp 133 6
all 134
imp 135 6
imp 136 6
= 18 2
imp 137 138
imp 132 139
imp 117 140
imp 101 141
imp 9 142
all 143
all 144
all 145
all 146
all 147
all 148
all 149
all 150
all 151
all 152
v n9
* 1 154
s 155
= 20 156
imp 157 6
all 158
imp 159 6
v n10
* 2 156
+ 162 18
= 161 163
imp 164 6
all 165
imp 166 6
imp 167 6
imp 160 168
imp 169 6
imp 136 138
imp 170 171
imp 117 172
imp 101 173
imp 9 174
all 175
all 176
all 177
all 178
all 179
all 180
all 181
all 182
all 183
all 184
= 12 0
imp 186 6
all 187
imp 188 6
* 11 161
s 190
= 20 191
imp 192 6
all 193
imp 194 6
* 2 191
+ 196 18
= 56 197
imp 198 6
all 199
imp 200 6
imp 201 6
imp 195 202
imp 203 6
v n16
* 38 205
s 206
= 12 207
imp 208 6
all 209
imp 210 6
v n17
* 2 207
+ 213 10
= 212 214
imp 215 6
all 216
imp 217 6
imp 218 6
imp 211 219
imp 220 6
* 38 46
s 222
= 20 223
imp 224 6
all 225
imp 226 6
v n15
* 2 223
+ 229 18
= 228 230
imp 231 6
all 232
imp 233 6
imp 234 6
imp 227 235
imp 236 6
imp 237 86
imp 238 6
imp 239 6
imp 221 240
imp 241 6
imp 242 6
all 243
imp 244 6
imp 245 6
all 246
imp 247 6
imp 204 248
imp 189 249
all 250
all 251
* 11 13
s 253
= 20 254
imp 255 6
all 256
imp 257 6
* 2 254
+ 259 18
= 154 260
imp 261 6
all 262
imp 263 6
imp 264 6
imp 258 265
imp 266 6
= 12 223
imp 268 6
all 269
imp 270 6
+ 229 10
= 228 272
imp 273 6
all 274
imp 275 6
imp 276 6
imp 271 277
imp 278 6
= 20 207
imp 280 6
all 281
imp 282 6
+ 213 18
= 212 284
imp 285 6
all 286
imp 287 6
imp 288 6
imp 283 289
imp 290 6
imp 291 86
imp 292 6
imp 293 6
imp 279 294
imp 295 6
imp 296 6
all 297
imp 298 6
imp 299 6
all 300
imp 301 6
imp 267 302
imp 189 303
all 304
all 305
* 38 63
s 307
= 12 308
imp 309 6
all 310
imp 311 6
* 2 308
+ 313 10
= 39 314
imp 315 6
all 316
imp 317 6
imp 318 6
imp 312 319
imp 320 6
* 38 161
s 322
= 20 323
imp 324 6
all 325
imp 326 6
* 2 323
+ 328 18
= 56 329
imp 330 6
all 331
imp 332 6
imp 333 6
imp 327 334
imp 335 6
imp 336 86
imp 337 6
imp 338 6
imp 321 339
imp 340 6
imp 341 6
all 342
imp 343 6
imp 344 6
all 345
imp 346 6
imp 36 347
imp 189 348
all 349
all 350
* 11 37
s 352
= 20 353
imp 354 6
all 355
imp 356 6
* 2 353
+ 358 18
= 108 359
imp 360 6
all 361
imp 362 6
imp 363 6
imp 357 364
imp 365 6
= 12 323
imp 367 6
all 368
imp 369 6
+ 328 10
= 56 371
imp 372 6
all 373
imp 374 6
imp 375 6
imp 370 376
imp 377 6
= 20 308
imp 379 6
all 380
imp 381 6
+ 313 18
= 39 383
imp 384 6
all 385
imp 386 6
imp 387 6
imp 382 388
imp 389 6
imp 390 86
imp 391 6
imp 392 6
imp 378 393
imp 394 6
imp 395 6
all 396
imp 397 6
imp 398 6
all 399
imp 400 6
imp 366 401
imp 189 402
all 403
all 404
s 108
+ 406 2
= 407 4
imp 408 6
all 409
imp 410 6
+ 38 2
* 406 212
s 413
= 412 414
imp 415 6
all 416
imp 417 6
v n18
* 2 414
+ 420 37
= 419 421
imp 422 6
all 423
imp 424 6
imp 425 6
imp 418 426
imp 427 6
* 406 228
s 429
= 3 430
imp 431 6
all 432
imp 433 6
* 2 430
+ 435 0
= 205 436
imp 437 6
all 438
imp 439 6
imp 440 6
imp 434 441
imp 442 6
* 406 154
s 444
= 12 445
imp 446 6
all 447
imp 448 6
* 2 445
+ 450 10
= 161 451
imp 452 6
all 453
imp 454 6
imp 455 6
imp 449 456
imp 457 6
* 406 27
s 459
= 20 460
imp 461 6
all 462
imp 463 6
* 2 460
+ 465 18
= 13 466
imp 467 6
all 468
imp 469 6
imp 470 6
imp 464 471
imp 472 6
= 18 0
= 2 10
imp 475 6
imp 474 476
imp 477 6
imp 473 478
imp 458 479
imp 443 480
imp 428 481
imp 411 482
all 483
all 484
all 485
all 486
all 487
imp 405 488
imp 351 489
imp 306 490
imp 252 491
all 492
all 493
all 494
all 495
all 496
all 497
all 498
all 499
all 500
all 501
all 502
all 503
all 504
imp 185 505
imp 153 506"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 25 5
imp 82 77
all 83
imp 84 77
s 17
+ 86 1
= 87 6
imp 88 77
all 89
imp 90 77
imp 85 91
all 92
all 93
= 1 0
imp 95 77
s 1
= 5 97
imp 98 77
all 99
imp 100 77
imp 96 101
all 102
= 5 1
imp 104 77
= 87 5
imp 106 77
all 107
imp 108 77
imp 105 109
imp 85 110
all 111
all 112
+ 39 1
= 114 6
imp 115 77
all 116
imp 117 77
all 118
v n3
s 120
= 7 121
imp 122 77
all 123
imp 124 77
* 121 1
+ 126 5
= 127 17
imp 128 77
all 129
imp 130 77
imp 131 77
imp 125 132
imp 133 77
imp 134 77
all 135
imp 136 77
all 137
all 138
* 86 120
s 140
= 7 141
imp 142 77
all 143
imp 144 77
* 141 1
+ 146 5
v n4
= 147 148
imp 149 77
all 150
imp 151 77
imp 152 77
imp 145 153
imp 154 77
* 1 141
+ 156 5
= 148 157
imp 158 77
all 159
imp 160 77
imp 161 77
imp 145 162
imp 163 77
imp 155 164
all 165
all 166
all 167
all 168
imp 164 77
all 170
imp 171 77
all 172
all 173
all 174
+ 121 1
v n6
= 176 177
imp 178 77
all 179
imp 180 77
v n8
= 87 182
imp 183 77
all 184
imp 185 77
* 86 177
s 187
= 7 188
imp 189 77
all 190
imp 191 77
v n7
* 1 188
+ 194 5
= 193 195
imp 196 77
all 197
imp 198 77
imp 199 77
imp 192 200
imp 201 77
s 148
v n13
* 203 204
s 205
= 87 206
imp 207 77
all 208
imp 209 77
v n14
* 1 206
+ 212 17
= 211 213
imp 214 77
all 215
imp 216 77
imp 217 77
imp 210 218
imp 219 77
v n11
* 203 221
s 222
= 7 223
imp 224 77
all 225
imp 226 77
v n12
* 1 223
+ 229 5
= 228 230
imp 231 77
all 232
imp 233 77
imp 234 77
imp 227 235
imp 236 77
+ 1 1
= 148 238
imp 239 77
all 240
imp 241 77
= 17 5
imp 242 243
imp 242 77
= 17 1
imp 245 246
imp 247 77
imp 244 248
imp 249 77
imp 250 77
imp 237 251
imp 252 77
imp 253 77
imp 220 254
imp 255 77
imp 256 77
all 257
imp 258 77
imp 259 77
all 260
imp 261 77
imp 202 262
imp 186 263
all 264
all 265
* 121 148
s 267
= 87 268
imp 269 77
all 270
imp 271 77
v n5
* 1 268
+ 274 17
= 273 275
imp 276 77
all 277
imp 278 77
imp 279 77
imp 272 280
imp 281 77
* 121 193
s 283
= 7 284
imp 285 77
all 286
imp 287 77
* 1 284
+ 289 5
= 182 290
imp 291 77
all 292
imp 293 77
imp 294 77
imp 288 295
imp 296 77
= 120 238
imp 298 77
all 299
imp 300 77
imp 301 77
imp 302 104
imp 297 303
imp 282 304
imp 266 305
imp 181 306
all 307
all 308
all 309
all 310
all 311
all 312
all 313
all 314
all 315
all 316
imp 317 317
v n9
* 121 319
s 320
= 7 321
imp 322 77
all 323
imp 324 77
v n10
* 1 321
+ 327 5
= 326 328
imp 329 77
all 330
imp 331 77
imp 332 77
imp 325 333
imp 334 77
imp 301 104
imp 335 336
imp 282 337
imp 266 338
imp 181 339
all 340
all 341
all 342
all 343
all 344
all 345
all 346
all 347
all 348
all 349
imp 350 350
s 177
* 352 211
s 353
= 7 354
imp 355 77
all 356
imp 357 77
v n15
* 1 354
+ 360 5
= 359 361
imp 362 77
all 363
imp 364 77
imp 365 77
imp 358 366
imp 367 77
imp 368 77
all 369
* 86 359
s 371
= 7 372
imp 373 77
all 374
imp 375 77
v n16
* 1 372
+ 378 5
= 377 379
imp 380 77
all 381
imp 382 77
imp 383 77
imp 376 384
imp 385 77
imp 386 77
all 387
imp 388 77
v n17
= 390 157
imp 391 77
all 392
imp 393 77
imp 394 77
imp 145 395
imp 396 77
imp 397 77
all 398
imp 399 77
all 400
hyp
spec 174 204 402
spec 401 228 403
spec 389 148 404
= 17 148
= 5 120
imp 407 77
imp 406 408
imp 409 77
s 193
* 411 204
s 412
= 7 413
imp 414 77
all 415
imp 416 77
* 1 413
+ 418 5
= 211 419
imp 420 77
all 421
imp 422 77
imp 423 77
imp 417 424
imp 425 77
imp 426 77
all 427
* 86 211
s 429
= 7 430
imp 431 77
all 432
imp 433 77
* 1 430
+ 435 5
= 359 436
imp 437 77
all 438
imp 439 77
imp 440 77
imp 434 441
imp 442 77
imp 443 77
all 444
imp 445 77
= 377 157
imp 447 77
all 448
imp 449 77
imp 450 77
imp 145 451
imp 452 77
imp 453 77
all 454
imp 455 77
all 456
spec 174 228 402
spec 457 221 458
spec 446 273 459
= 120 273
imp 406 77
imp 461 462
imp 463 77
= 193 238
imp 465 77
all 466
imp 467 77
imp 468 77
= 148 1
+ 352 1
v n19
* 411 472
s 473
= 471 474
imp 475 77
all 476
imp 477 77
v n20
* 1 474
+ 480 177
= 479 481
imp 482 77
all 483
imp 484 77
imp 485 77
imp 478 486
imp 487 77
= 87 326
imp 489 77
all 490
imp 491 77
v n21
* 203 493
s 494
= 87 495
imp 496 77
all 497
imp 498 77
v n22
* 1 495
+ 501 17
= 500 502
imp 503 77
all 504
imp 505 77
imp 506 77
imp 499 507
imp 508 77
v n23
* 203 510
s 511
= 7 512
imp 513 77
all 514
imp 515 77
v n24
* 1 512
+ 518 5
= 517 519
imp 520 77
all 521
imp 522 77
imp 523 77
imp 516 524
imp 525 77
imp 526 251
imp 527 77
imp 528 77
imp 509 529
imp 530 77
imp 531 77
all 532
imp 533 77
imp 534 77
all 535
imp 536 77
imp 386 537
imp 492 538
all 539
all 540
+ 411 1
= 542 182
imp 543 77
all 544
imp 545 77
s 182
+ 547 1
= 548 319
imp 549 77
all 550
imp 551 77
= 87 221
imp 553 77
all 554
imp 555 77
* 86 377
s 557
= 7 558
imp 559 77
all 560
imp 561 77
* 1 558
+ 563 5
= 390 564
imp 565 77
all 566
imp 567 77
imp 568 77
imp 562 569
imp 570 77
* 203 500
s 572
= 87 573
imp 574 77
all 575
imp 576 77
* 1 573
+ 578 17
= 510 579
imp 580 77
all 581
imp 582 77
imp 583 77
imp 577 584
imp 585 77
* 203 517
s 587
= 7 588
imp 589 77
all 590
imp 591 77
v n25
* 1 588
+ 594 5
= 593 595
imp 596 77
all 597
imp 598 77
imp 599 77
imp 592 600
imp 601 77
imp 602 251
imp 603 77
imp 604 77
imp 586 605
imp 606 77
imp 607 77
all 608
imp 609 77
imp 610 77
all 611
imp 612 77
imp 571 613
imp 556 614
all 615
all 616
* 547 211
s 618
= 87 619
imp 620 77
all 621
imp 622 77
* 1 619
+ 624 17
= 359 625
imp 626 77
all 627
imp 628 77
imp 629 77
imp 623 630
imp 631 77
* 547 479
s 633
= 7 634
imp 635 77
all 636
imp 637 77
* 1 634
+ 639 5
= 493 640
imp 641 77
all 642
imp 643 77
imp 644 77
imp 638 645
imp 646 77
= 182 238
imp 648 77
all 649
imp 650 77
imp 651 77
imp 652 104
imp 647 653
imp 632 654
imp 617 655
imp 552 656
s 319
+ 658 1
= 659 326
imp 660 77
all 661
imp 662 77
= 87 228
imp 664 77
all 665
imp 666 77
* 86 390
s 668
= 7 669
imp 670 77
all 671
imp 672 77
v n18
* 1 669
+ 675 5
= 674 676
imp 677 77
all 678
imp 679 77
imp 680 77
imp 673 681
imp 682 77
= 87 512
imp 684 77
all 685
imp 686 77
+ 518 17
= 517 688
imp 689 77
all 690
imp 691 77
imp 692 77
imp 687 693
imp 694 77
* 203 593
s 696
= 7 697
imp 698 77
all 699
imp 700 77
v n26
* 1 697
+ 703 5
= 702 704
imp 705 77
all 706
imp 707 77
imp 708 77
imp 701 709
imp 710 77
imp 711 251
imp 712 77
imp 713 77
imp 695 714
imp 715 77
imp 716 77
all 717
imp 718 77
imp 719 77
all 720
imp 721 77
imp 683 722
imp 667 723
all 724
all 725
* 658 359
s 727
= 87 728
imp 729 77
all 730
imp 731 77
* 1 728
+ 733 17
= 377 734
imp 735 77
all 736
imp 737 77
imp 738 77
imp 732 739
imp 740 77
* 658 493
s 742
= 7 743
imp 744 77
all 745
imp 746 77
* 1 743
+ 748 5
= 500 749
imp 750 77
all 751
imp 752 77
imp 753 77
imp 747 754
imp 755 77
= 319 238
imp 757 77
all 758
imp 759 77
imp 760 77
imp 761 104
imp 756 762
imp 741 763
imp 726 764
imp 663 765
all 766
= 176 221
imp 768 77
all 769
imp 770 77
= 87 204
imp 772 77
all 773
imp 774 77
* 86 674
s 776
= 7 777
imp 778 77
all 779
imp 780 77
* 1 777
+ 782 5
= 472 783
imp 784 77
all 785
imp 786 77
imp 787 77
imp 781 788
imp 789 77
= 87 588
imp 791 77
all 792
imp 793 77
+ 594 17
= 593 795
imp 796 77
all 797
imp 798 77
imp 799 77
imp 794 800
imp 801 77
* 203 702
s 803
= 7 804
imp 805 77
all 806
imp 807 77
v n27
* 1 804
+ 810 5
= 809 811
imp 812 77
all 813
imp 814 77
imp 815 77
imp 808 816
imp 817 77
imp 818 251
imp 819 77
imp 820 77
imp 802 821
imp 822 77
imp 823 77
all 824
imp 825 77
imp 826 77
all 827
imp 828 77
imp 790 829
imp 775 830
all 831
all 832
* 121 377
s 834
= 87 835
imp 836 77
all 837
imp 838 77
* 1 835
+ 840 17
= 390 841
imp 842 77
all 843
imp 844 77
imp 845 77
imp 839 846
imp 847 77
* 121 500
s 849
= 7 850
imp 851 77
all 852
imp 853 77
* 1 850
+ 855 5
= 510 856
imp 857 77
all 858
imp 859 77
imp 860 77
imp 854 861
imp 862 77
imp 863 303
imp 848 864
imp 833 865
imp 771 866
all 867
all 868
= 176 228
imp 870 77
all 871
imp 872 77
= 87 211
imp 874 77
all 875
imp 876 77
= 479 195
imp 878 77
all 879
imp 880 77
imp 881 77
imp 192 882
imp 883 77
= 87 697
imp 885 77
all 886
imp 887 77
+ 703 17
= 702 889
imp 890 77
all 891
imp 892 77
imp 893 77
imp 888 894
imp 895 77
* 203 809
s 897
= 7 898
imp 899 77
all 900
imp 901 77
v n28
* 1 898
+ 904 5
= 903 905
imp 906 77
all 907
imp 908 77
imp 909 77
imp 902 910
imp 911 77
imp 912 251
imp 913 77
imp 914 77
imp 896 915
imp 916 77
imp 917 77
all 918
imp 919 77
imp 920 77
all 921
imp 922 77
imp 884 923
imp 877 924
all 925
all 926
= 674 275
imp 928 77
all 929
imp 930 77
imp 931 77
imp 272 932
imp 933 77
* 121 510
s 935
= 7 936
imp 937 77
all 938
imp 939 77
* 1 936
+ 941 5
= 517 942
imp 943 77
all 944
imp 945 77
imp 946 77
imp 940 947
imp 948 77
imp 949 303
imp 934 950
imp 927 951
imp 873 952
all 953
all 954
all 955
= 176 204
imp 957 77
all 958
imp 959 77
= 87 359
imp 961 77
all 962
imp 963 77
= 87 804
imp 965 77
all 966
imp 967 77
+ 810 17
= 809 969
imp 970 77
all 971
imp 972 77
imp 973 77
imp 968 974
imp 975 77
* 203 903
s 977
= 7 978
imp 979 77
all 980
imp 981 77
v n29
* 1 978
+ 984 5
= 983 985
imp 986 77
all 987
imp 988 77
imp 989 77
imp 982 990
imp 991 77
imp 992 251
imp 993 77
imp 994 77
imp 976 995
imp 996 77
imp 997 77
all 998
imp 999 77
imp 1000 77
all 1001
imp 1002 77
imp 202 1003
imp 964 1004
all 1005
all 1006
* 121 517
s 1008
= 7 1009
imp 1010 77
all 1011
imp 1012 77
* 1 1009
+ 1014 5
= 593 1015
imp 1016 77
all 1017
imp 1018 77
imp 1019 77
imp 1013 1020
imp 1021 77
imp 1022 303
imp 282 1023
imp 1007 1024
imp 960 1025
all 1026
all 1027
all 1028
all 1029
= 87 898
imp 1031 77
all 1032
imp 1033 77
+ 904 17
= 903 1035
imp 1036 77
all 1037
imp 1038 77
imp 1039 77
imp 1034 1040
imp 1041 77
* 203 983
s 1043
= 7 1044
imp 1045 77
all 1046
imp 1047 77
v n30
* 1 1044
+ 1050 5
= 1049 1051
imp 1052 77
all 1053
imp 1054 77
imp 1055 77
imp 1048 1056
imp 1057 77
imp 1058 251
imp 1059 77
imp 1060 77
imp 1042 1061
imp 1062 77
imp 1063 77
all 1064
imp 1065 77
imp 1066 77
all 1067
imp 1068 77
imp 202 1069
imp 186 1070
all 1071
all 1072
* 121 593
s 1074
= 7 1075
imp 1076 77
all 1077
imp 1078 77
* 1 1075
+ 1080 5
= 702 1081
imp 1082 77
all 1083
imp 1084 77
imp 1085 77
imp 1079 1086
imp 1087 77
imp 1088 303
imp 282 1089
imp 1073 1090
imp 181 1091
all 1092
all 1093
all 1094
all 1095
all 1096
= 87 978
imp 1098 77
all 1099
imp 1100 77
+ 984 17
= 983 1102
imp 1103 77
all 1104
imp 1105 77
imp 1106 77
imp 1101 1107
imp 1108 77
v n31
= 1110 230
imp 1111 77
all 1112
imp 1113 77
imp 1114 77
imp 227 1115
imp 1116 77
imp 1117 251
imp 1118 77
imp 1119 77
imp 1109 1120
imp 1121 77
imp 1122 77
all 1123
imp 1124 77
imp 1125 77
all 1126
imp 1127 77
imp 202 1128
imp 186 1129
all 1130
all 1131
= 809 290
imp 1133 77
all 1134
imp 1135 77
imp 1136 77
imp 288 1137
imp 1138 77
imp 1139 303
imp 282 1140
imp 1132 1141
imp 181 1142
all 1143
all 1144
all 1145
all 1146
all 1147
all 1148
= 87 1044
imp 1150 77
all 1151
imp 1152 77
+ 1050 17
= 1049 1154
imp 1155 77
all 1156
imp 1157 77
imp 1158 77
imp 1153 1159
imp 1160 77
imp 1161 254
imp 1162 77
imp 1163 77
all 1164
imp 1165 77
imp 1166 77
all 1167
imp 1168 77
imp 202 1169
imp 186 1170
all 1171
all 1172
imp 1173 305
imp 181 1174
all 1175
all 1176
all 1177
all 1178
all 1179
all 1180
all 1181
= 1110 213
imp 1183 77
all 1184
imp 1185 77
imp 1186 77
imp 210 1187
imp 1188 77
imp 1189 254
imp 1190 77
imp 1191 77
all 1192
imp 1193 77
imp 1194 77
all 1195
imp 1196 77
imp 202 1197
imp 186 1198
all 1199
all 1200
imp 1201 305
imp 181 1202
all 1203
all 1204
all 1205
all 1206
all 1207
all 1208
all 1209
all 1210
mp 317 402 402
spec 316 390 1212
spec 1211 377 1213
spec 1182 472 1214
spec 1149 674 1215
spec 1097 193 1216
spec 1030 204 1217
spec 956 228 1218
spec 869 177 1219
spec 767 1 1220
spec 657 273 1221
mp 546 1222 402
mp 541 1223 402
mp 426 1224 402
mp 488 1225 402
mp 469 1226 402
+ 203 1
* 411 221
s 1229
= 1228 1230
imp 1231 77
all 1232
imp 1233 77
* 1 1230
+ 1235 148
= 228 1236
imp 1237 77
all 1238
imp 1239 77
imp 1240 77
imp 1234 1241
imp 1242 77
* 86 204
s 1244
= 7 1245
imp 1246 77
all 1247
imp 1248 77
* 1 1245
+ 1250 5
= 211 1251
imp 1252 77
all 1253
imp 1254 77
imp 1255 77
imp 1249 1256
imp 1257 77
* 203 472
s 1259
= 87 1260
imp 1261 77
all 1262
imp 1263 77
* 1 1260
+ 1265 17
= 479 1266
imp 1267 77
all 1268
imp 1269 77
imp 1270 77
imp 1264 1271
imp 1272 77
* 203 390
s 1274
= 7 1275
imp 1276 77
all 1277
imp 1278 77
* 1 1275
+ 1280 5
= 674 1281
imp 1282 77
all 1283
imp 1284 77
imp 1285 77
imp 1279 1286
imp 1287 77
imp 1288 251
imp 1289 77
imp 1290 77
imp 1273 1291
imp 1292 77
imp 1293 77
all 1294
imp 1295 77
imp 1296 77
all 1297
imp 1298 77
imp 1258 1299
imp 492 1300
all 1301
all 1302
* 203 479
s 1304
= 87 1305
imp 1306 77
all 1307
imp 1308 77
* 1 1305
+ 1310 17
= 493 1311
imp 1312 77
all 1313
imp 1314 77
imp 1315 77
imp 1309 1316
imp 1317 77
* 203 674
s 1319
= 7 1320
imp 1321 77
all 1322
imp 1323 77
* 1 1320
+ 1325 5
= 472 1326
imp 1327 77
all 1328
imp 1329 77
imp 1330 77
imp 1324 1331
imp 1332 77
imp 1333 251
imp 1334 77
imp 1335 77
imp 1318 1336
imp 1337 77
imp 1338 77
all 1339
imp 1340 77
imp 1341 77
all 1342
imp 1343 77
imp 443 1344
imp 556 1345
all 1346
all 1347
s 273
+ 1349 1
* 547 228
s 1351
= 1350 1352
imp 1353 77
all 1354
imp 1355 77
* 1 1352
+ 1357 273
= 204 1358
imp 1359 77
all 1360
imp 1361 77
imp 1362 77
imp 1356 1363
imp 1364 77
= 7 619
imp 1366 77
all 1367
imp 1368 77
+ 624 5
= 359 1370
imp 1371 77
all 1372
imp 1373 77
imp 1374 77
imp 1369 1375
imp 1376 77
imp 652 470
imp 1377 1378
imp 1365 1379
imp 1348 1380
imp 552 1381
= 7 1260
imp 1383 77
all 1384
imp 1385 77
+ 1265 5
= 479 1387
imp 1388 77
all 1389
imp 1390 77
imp 1391 77
imp 1386 1392
imp 1393 77
imp 1394 251
imp 1395 77
imp 1396 77
imp 509 1397
imp 1398 77
imp 1399 77
all 1400
imp 1401 77
imp 1402 77
all 1403
imp 1404 77
imp 386 1405
imp 667 1406
all 1407
all 1408
* 658 204
s 1410
= 87 1411
imp 1412 77
all 1413
imp 1414 77
* 1 1411
+ 1416 17
= 211 1417
imp 1418 77
all 1419
imp 1420 77
imp 1421 77
imp 1415 1422
imp 1423 77
= 7 728
imp 1425 77
all 1426
imp 1427 77
+ 733 5
= 377 1429
imp 1430 77
all 1431
imp 1432 77
imp 1433 77
imp 1428 1434
imp 1435 77
imp 1436 762
imp 1424 1437
imp 1409 1438
imp 663 1439
all 1440
= 7 1305
imp 1442 77
all 1443
imp 1444 77
+ 1310 5
= 493 1446
imp 1447 77
all 1448
imp 1449 77
imp 1450 77
imp 1445 1451
imp 1452 77
imp 1453 251
imp 1454 77
imp 1455 77
imp 586 1456
imp 1457 77
imp 1458 77
all 1459
imp 1460 77
imp 1461 77
all 1462
imp 1463 77
imp 571 1464
imp 775 1465
all 1466
all 1467
* 121 211
s 1469
= 87 1470
imp 1471 77
all 1472
imp 1473 77
* 1 1470
+ 1475 17
= 359 1476
imp 1477 77
all 1478
imp 1479 77
imp 1480 77
imp 1474 1481
imp 1482 77
= 7 835
imp 1484 77
all 1485
imp 1486 77
+ 840 5
= 390 1488
imp 1489 77
all 1490
imp 1491 77
imp 1492 77
imp 1487 1493
imp 1494 77
imp 1495 303
imp 1483 1496
imp 1468 1497
imp 771 1498
all 1499
all 1500
= 674 195
imp 1502 77
all 1503
imp 1504 77
imp 1505 77
imp 192 1506
imp 1507 77
= 7 495
imp 1509 77
all 1510
imp 1511 77
+ 501 5
= 500 1513
imp 1514 77
all 1515
imp 1516 77
imp 1517 77
imp 1512 1518
imp 1519 77
imp 1520 251
imp 1521 77
imp 1522 77
imp 695 1523
imp 1524 77
imp 1525 77
all 1526
imp 1527 77
imp 1528 77
all 1529
imp 1530 77
imp 1508 1531
imp 877 1532
all 1533
all 1534
= 377 275
imp 1536 77
all 1537
imp 1538 77
imp 1539 77
imp 272 1540
imp 1541 77
* 121 390
s 1543
= 7 1544
imp 1545 77
all 1546
imp 1547 77
* 1 1544
+ 1549 5
= 674 1550
imp 1551 77
all 1552
imp 1553 77
imp 1554 77
imp 1548 1555
imp 1556 77
imp 1557 303
imp 1542 1558
imp 1535 1559
imp 873 1560
all 1561
all 1562
all 1563
= 7 573
imp 1565 77
all 1566
imp 1567 77
+ 578 5
= 510 1569
imp 1570 77
all 1571
imp 1572 77
imp 1573 77
imp 1568 1574
imp 1575 77
imp 1576 251
imp 1577 77
imp 1578 77
imp 802 1579
imp 1580 77
imp 1581 77
all 1582
imp 1583 77
imp 1584 77
all 1585
imp 1586 77
imp 202 1587
imp 964 1588
all 1589
all 1590
* 121 674
s 1592
= 7 1593
imp 1594 77
all 1595
imp 1596 77
* 1 1593
+ 1598 5
= 472 1599
imp 1600 77
all 1601
imp 1602 77
imp 1603 77
imp 1597 1604
imp 1605 77
imp 1606 303
imp 282 1607
imp 1591 1608
imp 960 1609
all 1610
all 1611
all 1612
all 1613
imp 896 529
imp 1615 77
imp 1616 77
all 1617
imp 1618 77
imp 1619 77
all 1620
imp 1621 77
imp 202 1622
imp 186 1623
all 1624
all 1625
* 121 472
s 1627
= 7 1628
imp 1629 77
all 1630
imp 1631 77
* 1 1628
+ 1633 5
= 479 1634
imp 1635 77
all 1636
imp 1637 77
imp 1638 77
imp 1632 1639
imp 1640 77
imp 1641 303
imp 282 1642
imp 1626 1643
imp 181 1644
all 1645
all 1646
all 1647
all 1648
all 1649
= 593 230
imp 1651 77
all 1652
imp 1653 77
imp 1654 77
imp 227 1655
imp 1656 77
imp 1657 251
imp 1658 77
imp 1659 77
imp 976 1660
imp 1661 77
imp 1662 77
all 1663
imp 1664 77
imp 1665 77
all 1666
imp 1667 77
imp 202 1668
imp 186 1669
all 1670
all 1671
= 493 290
imp 1673 77
all 1674
imp 1675 77
imp 1676 77
imp 288 1677
imp 1678 77
imp 1679 303
imp 282 1680
imp 1672 1681
imp 181 1682
all 1683
all 1684
all 1685
all 1686
all 1687
all 1688
imp 1042 254
imp 1690 77
imp 1691 77
all 1692
imp 1693 77
imp 1694 77
all 1695
imp 1696 77
imp 202 1697
imp 186 1698
all 1699
all 1700
imp 1701 305
imp 181 1702
all 1703
all 1704
all 1705
all 1706
all 1707
all 1708
all 1709
= 983 213
imp 1711 77
all 1712
imp 1713 77
imp 1714 77
imp 210 1715
imp 1716 77
imp 1717 254
imp 1718 77
imp 1719 77
all 1720
imp 1721 77
imp 1722 77
all 1723
imp 1724 77
imp 202 1725
imp 186 1726
all 1727
all 1728
imp 1729 305
imp 181 1730
all 1731
all 1732
all 1733
all 1734
all 1735
all 1736
all 1737
all 1738
spec 316 359 1212
spec 1739 211 1740
spec 1710 204 1741
spec 1689 228 1742
spec 1650 193 1743
spec 1614 221 1744
spec 1564 326 1745
spec 1501 177 1746
spec 1441 120 1747
spec 1382 1 1748
mp 546 1749 402
mp 1303 1750 402
mp 1243 1751 402
mp 426 1752 402
mp 469 1753 402
subst 470 1 273 1227 1754
mp 461 402 1755
= 120 1
* 411 390
s 1758
= 1350 1759
imp 1760 77
all 1761
imp 1762 77
* 1 1759
+ 1764 273
= 674 1765
imp 1766 77
all 1767
imp 1768 77
imp 1769 77
imp 1763 1770
imp 1771 77
* 411 359
s 1773
= 87 1774
imp 1775 77
all 1776
imp 1777 77
* 1 1774
+ 1779 17
= 377 1780
imp 1781 77
all 1782
imp 1783 77
imp 1784 77
imp 1778 1785
imp 1786 77
imp 683 1531
imp 492 1788
all 1789
all 1790
imp 790 1587
imp 556 1792
all 1793
all 1794
* 547 377
s 1796
= 176 1797
imp 1798 77
all 1799
imp 1800 77
* 1 1797
+ 1802 120
= 390 1803
imp 1804 77
all 1805
imp 1806 77
imp 1807 77
imp 1801 1808
imp 1809 77
* 547 674
s 1811
= 7 1812
imp 1813 77
all 1814
imp 1815 77
* 1 1812
+ 1817 5
= 472 1818
imp 1819 77
all 1820
imp 1821 77
imp 1822 77
imp 1816 1823
imp 1824 77
imp 652 246
imp 1825 1826
imp 1810 1827
imp 1795 1828
imp 552 1829
* 86 472
s 1831
= 7 1832
imp 1833 77
all 1834
imp 1835 77
* 1 1832
+ 1837 5
= 479 1838
imp 1839 77
all 1840
imp 1841 77
imp 1842 77
imp 1836 1843
imp 1844 77
imp 1845 1622
imp 667 1846
all 1847
all 1848
* 658 390
s 1850
= 87 1851
imp 1852 77
all 1853
imp 1854 77
* 1 1851
+ 1856 17
= 674 1857
imp 1858 77
all 1859
imp 1860 77
imp 1861 77
imp 1855 1862
imp 1863 77
* 658 472
s 1865
= 7 1866
imp 1867 77
all 1868
imp 1869 77
* 1 1866
+ 1871 5
= 479 1872
imp 1873 77
all 1874
imp 1875 77
imp 1876 77
imp 1870 1877
imp 1878 77
imp 1879 762
imp 1864 1880
imp 1849 1881
imp 663 1882
all 1883
* 86 479
s 1885
= 7 1886
imp 1887 77
all 1888
imp 1889 77
* 1 1886
+ 1891 5
= 493 1892
imp 1893 77
all 1894
imp 1895 77
imp 1896 77
imp 1890 1897
imp 1898 77
imp 976 605
imp 1900 77
imp 1901 77
all 1902
imp 1903 77
imp 1904 77
all 1905
imp 1906 77
imp 1899 1907
imp 775 1908
all 1909
all 1910
= 87 1593
imp 1912 77
all 1913
imp 1914 77
+ 1598 17
= 472 1916
imp 1917 77
all 1918
imp 1919 77
imp 1920 77
imp 1915 1921
imp 1922 77
* 121 479
s 1924
= 7 1925
imp 1926 77
all 1927
imp 1928 77
* 1 1925
+ 1930 5
= 493 1931
imp 1932 77
all 1933
imp 1934 77
imp 1935 77
imp 1929 1936
imp 1937 77
imp 1938 303
imp 1923 1939
imp 1911 1940
imp 771 1941
all 1942
all 1943
= 500 195
imp 1945 77
all 1946
imp 1947 77
imp 1948 77
imp 192 1949
imp 1950 77
imp 1042 714
imp 1952 77
imp 1953 77
all 1954
imp 1955 77
imp 1956 77
all 1957
imp 1958 77
imp 1951 1959
imp 877 1960
all 1961
all 1962
= 479 275
imp 1964 77
all 1965
imp 1966 77
imp 1967 77
imp 272 1968
imp 1969 77
* 121 493
s 1971
= 7 1972
imp 1973 77
all 1974
imp 1975 77
* 1 1972
+ 1977 5
= 500 1978
imp 1979 77
all 1980
imp 1981 77
imp 1982 77
imp 1976 1983
imp 1984 77
imp 1985 303
imp 1970 1986
imp 1963 1987
imp 873 1988
all 1989
all 1990
all 1991
imp 1109 821
imp 1993 77
imp 1994 77
all 1995
imp 1996 77
imp 1997 77
all 1998
imp 1999 77
imp 202 2000
imp 964 2001
all 2002
all 2003
imp 282 864
imp 2004 2005
imp 960 2006
all 2007
all 2008
all 2009
all 2010
imp 1161 915
imp 2012 77
imp 2013 77
all 2014
imp 2015 77
imp 2016 77
all 2017
imp 2018 77
imp 202 2019
imp 186 2020
all 2021
all 2022
imp 282 950
imp 2023 2024
imp 181 2025
all 2026
all 2027
all 2028
all 2029
all 2030
* 203 1049
s 2032
= 87 2033
imp 2034 77
all 2035
imp 2036 77
* 1 2033
+ 2038 17
= 1110 2039
imp 2040 77
all 2041
imp 2042 77
imp 2043 77
imp 2037 2044
imp 2045 77
= 983 230
imp 2047 77
all 2048
imp 2049 77
imp 2050 77
imp 227 2051
imp 2052 77
imp 2053 251
imp 2054 77
imp 2055 77
imp 2046 2056
imp 2057 77
imp 2058 77
all 2059
imp 2060 77
imp 2061 77
all 2062
imp 2063 77
imp 202 2064
imp 186 2065
all 2066
all 2067
= 593 290
imp 2069 77
all 2070
imp 2071 77
imp 2072 77
imp 288 2073
imp 2074 77
imp 2075 303
imp 282 2076
imp 2068 2077
imp 181 2078
all 2079
all 2080
all 2081
all 2082
all 2083
all 2084
* 203 1110
s 2086
= 87 2087
imp 2088 77
all 2089
imp 2090 77
v n32
* 1 2087
+ 2093 17
= 2092 2094
imp 2095 77
all 2096
imp 2097 77
imp 2098 77
imp 2091 2099
imp 2100 77
imp 2101 254
imp 2102 77
imp 2103 77
all 2104
imp 2105 77
imp 2106 77
all 2107
imp 2108 77
imp 202 2109
imp 186 2110
all 2111
all 2112
imp 2113 305
imp 181 2114
all 2115
all 2116
all 2117
all 2118
all 2119
all 2120
all 2121
v n33
= 2123 213
imp 2124 77
all 2125
imp 2126 77
imp 2127 77
imp 210 2128
imp 2129 77
imp 2130 254
imp 2131 77
imp 2132 77
all 2133
imp 2134 77
imp 2135 77
all 2136
imp 2137 77
imp 202 2138
imp 186 2139
all 2140
all 2141
imp 2142 305
imp 181 2143
all 2144
all 2145
all 2146
all 2147
all 2148
all 2149
all 2150
all 2151
spec 316 472 1212
spec 2152 674 2153
spec 2122 390 2154
spec 2085 377 2155
spec 2031 193 2156
spec 2011 359 2157
spec 1992 211 2158
spec 1944 177 2159
spec 1884 5 2160
spec 1830 148 2161
mp 546 2162 402
mp 1791 2163 402
mp 1787 2164 402
mp 1772 2165 402
mp 469 2166 402
* 411 319
s 2168
= 176 2169
imp 2170 77
all 2171
imp 2172 77
* 1 2169
+ 2174 120
= 326 2175
imp 2176 77
all 2177
imp 2178 77
imp 2179 77
imp 2173 2180
imp 2181 77
* 86 221
s 2183
= 7 2184
imp 2185 77
all 2186
imp 2187 77
* 1 2184
+ 2189 5
= 228 2190
imp 2191 77
all 2192
imp 2193 77
imp 2194 77
imp 2188 2195
imp 2196 77
= 87 1275
imp 2198 77
all 2199
imp 2200 77
+ 1280 17
= 674 2202
imp 2203 77
all 2204
imp 2205 77
imp 2206 77
imp 2201 2207
imp 2208 77
imp 2209 1397
imp 2210 77
imp 2211 77
all 2212
imp 2213 77
imp 2214 77
all 2215
imp 2216 77
imp 2197 2217
imp 492 2218
all 2219
all 2220
* 86 228
s 2222
= 7 2223
imp 2224 77
all 2225
imp 2226 77
* 1 2223
+ 2228 5
= 204 2229
imp 2230 77
all 2231
imp 2232 77
imp 2233 77
imp 2227 2234
imp 2235 77
= 87 1320
imp 2237 77
all 2238
imp 2239 77
+ 1325 17
= 472 2241
imp 2242 77
all 2243
imp 2244 77
imp 2245 77
imp 2240 2246
imp 2247 77
imp 2248 1456
imp 2249 77
imp 2250 77
all 2251
imp 2252 77
imp 2253 77
all 2254
imp 2255 77
imp 2236 2256
imp 556 2257
all 2258
all 2259
* 547 326
s 2261
= 1228 2262
imp 2263 77
all 2264
imp 2265 77
* 1 2262
+ 2267 148
= 221 2268
imp 2269 77
all 2270
imp 2271 77
imp 2272 77
imp 2266 2273
imp 2274 77
= 7 1797
imp 2276 77
all 2277
imp 2278 77
+ 1802 5
= 390 2280
imp 2281 77
all 2282
imp 2283 77
imp 2284 77
imp 2279 2285
imp 2286 77
imp 652 1757
imp 2287 2288
imp 2275 2289
imp 2260 2290
imp 552 2291
imp 1273 1523
imp 2293 77
imp 2294 77
all 2295
imp 2296 77
imp 2297 77
all 2298
imp 2299 77
imp 1258 2300
imp 667 2301
all 2302
all 2303
* 658 221
s 2305
= 87 2306
imp 2307 77
all 2308
imp 2309 77
* 1 2306
+ 2311 17
= 228 2312
imp 2313 77
all 2314
imp 2315 77
imp 2316 77
imp 2310 2317
imp 2318 77
= 7 1851
imp 2320 77
all 2321
imp 2322 77
+ 1856 5
= 674 2324
imp 2325 77
all 2326
imp 2327 77
imp 2328 77
imp 2323 2329
imp 2330 77
imp 2331 762
imp 2319 2332
imp 2304 2333
imp 663 2334
all 2335
imp 1318 1579
imp 2337 77
imp 2338 77
all 2339
imp 2340 77
imp 2341 77
all 2342
imp 2343 77
imp 443 2344
imp 775 2345
all 2346
all 2347
* 121 228
s 2349
= 87 2350
imp 2351 77
all 2352
imp 2353 77
* 1 2350
+ 2355 17
= 204 2356
imp 2357 77
all 2358
imp 2359 77
imp 2360 77
imp 2354 2361
imp 2362 77
imp 2363 1607
imp 2348 2364
imp 771 2365
all 2366
all 2367
= 377 195
imp 2369 77
all 2370
imp 2371 77
imp 2372 77
imp 192 2373
imp 2374 77
imp 2375 537
imp 877 2376
all 2377
all 2378
= 211 275
imp 2380 77
all 2381
imp 2382 77
imp 2383 77
imp 272 2384
imp 2385 77
imp 2386 1642
imp 2379 2387
imp 873 2388
all 2389
all 2390
all 2391
imp 202 613
imp 964 2393
all 2394
all 2395
imp 282 1939
imp 2396 2397
imp 960 2398
all 2399
all 2400
all 2401
all 2402
imp 202 722
imp 186 2404
all 2405
all 2406
imp 282 1986
imp 2407 2408
imp 181 2409
all 2410
all 2411
all 2412
all 2413
all 2414
= 809 230
imp 2416 77
all 2417
imp 2418 77
imp 2419 77
imp 227 2420
imp 2421 77
imp 2422 251
imp 2423 77
imp 2424 77
imp 802 2425
imp 2426 77
imp 2427 77
all 2428
imp 2429 77
imp 2430 77
all 2431
imp 2432 77
imp 202 2433
imp 186 2434
all 2435
all 2436
= 510 290
imp 2438 77
all 2439
imp 2440 77
imp 2441 77
imp 288 2442
imp 2443 77
imp 2444 303
imp 282 2445
imp 2437 2446
imp 181 2447
all 2448
all 2449
all 2450
all 2451
all 2452
all 2453
imp 896 254
imp 2455 77
imp 2456 77
all 2457
imp 2458 77
imp 2459 77
all 2460
imp 2461 77
imp 202 2462
imp 186 2463
all 2464
all 2465
imp 2466 305
imp 181 2467
all 2468
all 2469
all 2470
all 2471
all 2472
all 2473
all 2474
= 809 213
imp 2476 77
all 2477
imp 2478 77
imp 2479 77
imp 210 2480
imp 2481 77
imp 2482 254
imp 2483 77
imp 2484 77
all 2485
imp 2486 77
imp 2487 77
all 2488
imp 2489 77
imp 202 2490
imp 186 2491
all 2492
all 2493
imp 2494 305
imp 181 2495
all 2496
all 2497
all 2498
all 2499
all 2500
all 2501
all 2502
all 2503
spec 316 204 1212
spec 2504 228 2505
spec 2475 359 2506
spec 2454 211 2507
spec 2415 193 2508
spec 2403 319 2509
spec 2392 182 2510
spec 2368 177 2511
spec 2336 17 2512
spec 2292 5 2513
mp 546 2514 402
mp 2221 2515 402
mp 2182 2516 402
mp 1787 2517 402
mp 469 2518 402
subst 1757 5 148 2167 2519
mp 406 1756 2520
intro 2521
mp 464 402 2522
intro 2523
imp 651 246
imp 647 2525
imp 1810 2526
imp 1795 2527
imp 552 2528
imp 760 104
imp 756 2530
imp 1864 2531
imp 1849 2532
imp 663 2533
all 2534
imp 863 336
imp 1923 2536
imp 1911 2537
imp 771 2538
all 2539
all 2540
imp 949 336
imp 1970 2542
imp 1963 2543
imp 873 2544
all 2545
all 2546
all 2547
imp 1022 336
imp 282 2549
imp 2004 2550
imp 960 2551
all 2552
all 2553
all 2554
all 2555
imp 1088 336
imp 282 2557
imp 2023 2558
imp 181 2559
all 2560
all 2561
all 2562
all 2563
all 2564
* 121 702
s 2566
= 7 2567
imp 2568 77
all 2569
imp 2570 77
* 1 2567
+ 2572 5
= 809 2573
imp 2574 77
all 2575
imp 2576 77
imp 2577 77
imp 2571 2578
imp 2579 77
imp 2580 336
imp 282 2581
imp 2068 2582
imp 181 2583
all 2584
all 2585
all 2586
all 2587
all 2588
all 2589
* 121 809
s 2591
= 7 2592
imp 2593 77
all 2594
imp 2595 77
* 1 2592
+ 2597 5
= 903 2598
imp 2599 77
all 2600
imp 2601 77
imp 2602 77
imp 2596 2603
imp 2604 77
imp 2605 336
imp 282 2606
imp 2113 2607
imp 181 2608
all 2609
all 2610
all 2611
all 2612
all 2613
all 2614
all 2615
= 983 328
imp 2617 77
all 2618
imp 2619 77
imp 2620 77
imp 325 2621
imp 2622 77
imp 2623 336
imp 282 2624
imp 2142 2625
imp 181 2626
all 2627
all 2628
all 2629
all 2630
all 2631
all 2632
all 2633
all 2634
mp 350 402 402
spec 349 472 2636
spec 2635 674 2637
spec 2616 390 2638
spec 2590 377 2639
spec 2565 193 2640
spec 2556 359 2641
spec 2548 211 2642
spec 2541 177 2643
spec 2535 5 2644
spec 2529 273 2645
mp 546 2646 402
mp 1791 2647 402
mp 1787 2648 402
mp 488 2649 402
mp 468 2650 402
imp 651 470
imp 2287 2652
imp 1365 2653
imp 1348 2654
imp 552 2655
imp 2331 2530
imp 1424 2657
imp 1409 2658
imp 663 2659
all 2660
imp 1606 336
imp 1483 2662
imp 1468 2663
imp 771 2664
all 2665
all 2666
imp 1641 336
imp 1542 2668
imp 1535 2669
imp 873 2670
all 2671
all 2672
all 2673
imp 1938 336
imp 282 2675
imp 1591 2676
imp 960 2677
all 2678
all 2679
all 2680
all 2681
imp 1985 336
imp 282 2683
imp 1626 2684
imp 181 2685
all 2686
all 2687
all 2688
all 2689
all 2690
imp 282 2536
imp 1672 2692
imp 181 2693
all 2694
all 2695
all 2696
all 2697
all 2698
all 2699
imp 282 2542
imp 1701 2701
imp 181 2702
all 2703
all 2704
all 2705
all 2706
all 2707
all 2708
all 2709
= 593 328
imp 2711 77
all 2712
imp 2713 77
imp 2714 77
imp 325 2715
imp 2716 77
imp 2717 336
imp 282 2718
imp 1729 2719
imp 181 2720
all 2721
all 2722
all 2723
all 2724
all 2725
all 2726
all 2727
all 2728
spec 349 359 2636
spec 2729 211 2730
spec 2710 204 2731
spec 2700 228 2732
spec 2691 193 2733
spec 2682 221 2734
spec 2674 326 2735
spec 2667 177 2736
spec 2661 120 2737
spec 2656 5 2738
mp 546 2739 402
mp 1303 2740 402
mp 1243 2741 402
mp 1787 2742 402
mp 468 2743 402
subst 470 5 273 2651 2744
mp 461 402 2745
imp 651 104
imp 1825 2747
imp 632 2748
imp 617 2749
imp 552 2750
imp 1879 2530
imp 741 2752
imp 726 2753
imp 663 2754
all 2755
imp 848 2675
imp 833 2757
imp 771 2758
all 2759
all 2760
imp 934 2683
imp 927 2762
imp 873 2763
all 2764
all 2765
all 2766
imp 1007 2692
imp 960 2768
all 2769
all 2770
all 2771
all 2772
imp 1073 2701
imp 181 2774
all 2775
all 2776
all 2777
all 2778
all 2779
imp 1132 2550
imp 181 2781
all 2782
all 2783
all 2784
all 2785
all 2786
all 2787
imp 1173 2558
imp 181 2789
all 2790
all 2791
all 2792
all 2793
all 2794
all 2795
all 2796
= 809 328
imp 2798 77
all 2799
imp 2800 77
imp 2801 77
imp 325 2802
imp 2803 77
imp 2804 336
imp 282 2805
imp 1201 2806
imp 181 2807
all 2808
all 2809
all 2810
all 2811
all 2812
all 2813
all 2814
all 2815
spec 349 390 2636
spec 2816 377 2817
spec 2797 472 2818
spec 2788 674 2819
spec 2780 193 2820
spec 2773 204 2821
spec 2767 228 2822
spec 2761 177 2823
spec 2756 1 2824
spec 2751 148 2825
mp 546 2826 402
mp 541 2827 402
mp 426 2828 402
mp 1772 2829 402
mp 468 2830 402
imp 651 1757
imp 1377 2832
imp 2275 2833
imp 2260 2834
imp 552 2835
imp 1436 2530
imp 2319 2837
imp 2304 2838
imp 663 2839
all 2840
imp 1495 336
imp 2363 2842
imp 2348 2843
imp 771 2844
all 2845
all 2846
imp 1557 336
imp 2386 2848
imp 2379 2849
imp 873 2850
all 2851
all 2852
all 2853
imp 282 2662
imp 2396 2855
imp 960 2856
all 2857
all 2858
all 2859
all 2860
imp 282 2668
imp 2407 2862
imp 181 2863
all 2864
all 2865
all 2866
all 2867
all 2868
imp 2437 2676
imp 181 2870
all 2871
all 2872
all 2873
all 2874
all 2875
all 2876
imp 2466 2684
imp 181 2878
all 2879
all 2880
all 2881
all 2882
all 2883
all 2884
all 2885
= 510 328
imp 2887 77
all 2888
imp 2889 77
imp 2890 77
imp 325 2891
imp 2892 77
imp 2893 336
imp 282 2894
imp 2494 2895
imp 181 2896
all 2897
all 2898
all 2899
all 2900
all 2901
all 2902
all 2903
all 2904
spec 349 204 2636
spec 2905 228 2906
spec 2886 359 2907
spec 2877 211 2908
spec 2869 193 2909
spec 2861 319 2910
spec 2854 182 2911
spec 2847 177 2912
spec 2841 17 2913
spec 2836 1 2914
mp 546 2915 402
mp 2221 2916 402
mp 2182 2917 402
mp 426 2918 402
mp 468 2919 402
subst 1757 1 148 2831 2920
mp 406 2746 2921
intro 2922
mp 464 402 2923
intro 2924
mp 469 2524 2925
intro 2926
dne 2927
mp 464 402 2928
intro 2929
gen 2930
mp 428 460 2931
intro 2932
dne 2933
mp 410 402 2934
intro 2935
gen 2936
mp 370 405 2937
intro 2938
dne 2939
intro 2940
intro 2941
intro 2942
intro 2943
intro 2944
gen 2945
gen 2946
gen 2947
gen 2948
gen 2949
intro 2950
intro 2951
intro 2952
intro 2953
gen 2954
gen 2955
gen 2956
gen 2957
gen 2958
gen 2959
gen 2960
gen 2961
gen 2962
gen 2963
gen 2964
gen 2965
gen 2966
intro 2967
intro 2968
intro 2969
intro 402
mp 351 2970 2971
intro 2972
mp 318 2973 2971
intro 2974
imp 155 77
all 2976
= 7 268
imp 2978 77
all 2979
imp 2980 77
* 268 1
+ 2982 5
= 2983 17
imp 2984 77
all 2985
imp 2986 77
imp 2987 77
imp 2981 2988
imp 2989 77
imp 2990 77
all 2991
imp 2992 77
* 97 5
spec 138 2994 402
spec 2993 17 2995
+ 274 5
= 273 2997
imp 2998 77
all 2999
imp 3000 77
imp 3001 77
imp 2981 3002
imp 3003 77
imp 3004 77
all 3005
imp 3006 77
spec 3005 1 402
= 2983 273
imp 3009 77
all 3010
imp 3011 77
imp 3012 77
imp 2981 3013
imp 3014 77
imp 3015 3004
* 86 273
s 3017
= 7 3018
imp 3019 77
all 3020
imp 3021 77
* 3018 1
+ 3023 5
= 3024 177
imp 3025 77
all 3026
imp 3027 77
imp 3028 77
imp 3022 3029
imp 3030 77
* 1 3018
+ 3032 5
= 177 3033
imp 3034 77
all 3035
imp 3036 77
imp 3037 77
imp 3022 3038
imp 3039 77
imp 3031 3040
all 3041
= 147 193
imp 3043 77
all 3044
imp 3045 77
imp 3046 77
imp 145 3047
imp 3048 77
= 193 157
imp 3050 77
all 3051
imp 3052 77
imp 3053 77
imp 145 3054
imp 3055 77
imp 3049 3056
all 3057
all 3058
spec 168 120 402
spec 3059 17 3060
spec 3042 5 3061
spec 3016 1 3062
mp 155 3063 402
mp 164 3008 3064
intro 3065
mp 3007 402 3066
intro 3067
gen 3068
mp 2977 2996 3069
intro 3070
dne 3071
gen 3072
gen 3073
gen 3074
mp 175 2975 3075
intro 3076
mp 145 402 402
intro 3078
intro 3079
mp 154 402 3080
intro 3081
dne 3082
mp 145 402 3083
mp 152 402 402
intro 3085
intro 3086
mp 154 402 3087
intro 3088
dne 3089
spec 277 1 402
= 273 1
* 268 5
+ 3093 17
+ 1 17
= 3094 3095
= 2982 274
spec 54 141 402
spec 3097 1 3098
refl 147
law 3100
subst 3096 146 156 3099 3101
= 1 3094
subst 3103 147 148 402 3101
subst 3092 147 157 3102 3104
mp 158 3091 3105
intro 3106
mp 279 402 3107
intro 3108
gen 3109
mp 151 3090 3110
intro 3111
dne 3112
mp 161 3084 3113
intro 3114
intro 3115
gen 3116
gen 3117
gen 3118
gen 3119
mp 169 3077 3120
intro 3121
= 127 86
imp 3123 77
all 3124
imp 3125 77
imp 3126 77
imp 125 3127
imp 3128 77
imp 3129 77
all 3130
imp 3131 77
imp 137 3132
all 3133
= 7 86
imp 3135 77
all 3136
imp 3137 77
* 86 1
+ 3139 5
= 3140 0
imp 3141 77
all 3142
imp 3143 77
imp 3144 77
imp 3138 3145
imp 3146 77
imp 3147 77
all 3148
imp 3149 77
ind 137
+ 46 0
= 3152 0
imp 3153 77
all 3154
imp 3155 77
imp 3156 77
imp 118 3157
imp 3158 77
spec 3148 0 402
spec 118 1 402
mp 118 402 3161
* 97 0
+ 3163 0
= 3164 0
spec 3154 0 402
* 6 0
+ 3167 0
= 3168 1
mul0 97
law 3170
add0 3163
law 3172
subst 3169 3163 0 3171 3173
mp 3165 3166 3174
intro 3175
mp 3156 3162 3176
intro 3177
mp 3159 3160 3178
intro 3179
mp 3150 3151 3180
= 7 203
imp 3182 77
all 3183
imp 3184 77
* 203 1
+ 3186 5
= 3187 121
imp 3188 77
all 3189
imp 3190 77
imp 3191 77
imp 3185 3192
imp 3193 77
imp 3194 77
all 3195
imp 3196 77
mp 131 402 402
intro 3198
intro 3199
mp 133 402 3200
intro 3201
dne 3202
= 7 1349
imp 3204 77
all 3205
imp 3206 77
* 1349 1
+ 3208 5
= 3209 203
imp 3210 77
all 3211
imp 3212 77
imp 3213 77
imp 3207 3214
imp 3215 77
imp 3216 77
all 3217
imp 3218 77
= 6 121
imp 3220 77
s 86
+ 3222 1
= 3223 203
imp 3224 77
all 3225
imp 3226 77
+ 3186 86
= 3228 121
imp 3229 77
all 3230
imp 3231 77
imp 3232 77
imp 3227 3233
imp 3234 77
spec 3217 6 402
= 87 203
imp 3237 77
all 3238
imp 3239 77
= 176 5
imp 3241 77
all 3242
imp 3243 77
= 86 1
imp 3245 77
s 121
+ 3247 1
= 3248 5
imp 3249 77
all 3250
imp 3251 77
imp 3246 3252
imp 3244 3253
spec 112 6 402
spec 3254 121 3255
mp 3240 3256 402
mp 3221 3257 402
mp 3227 402 3258
+ 126 6
= 3260 86
spec 3230 1 402
* 203 5
+ 3263 86
= 3264 1
s 127
+ 3263 17
s 3267
= 3268 97
refl 3266
law 3270
subst 3269 127 17 402 3271
addS 126 5
law 3273
subst 3265 3266 86 3272 3274
mp 3261 3262 3275
intro 3276
mp 3232 3259 3277
intro 3278
mp 3235 3236 3279
intro 3280
mp 3219 402 3281
intro 3282
= 114 203
imp 3284 77
all 3285
imp 3286 77
+ 3186 0
= 3288 121
imp 3289 77
all 3290
imp 3291 77
imp 3292 77
imp 3287 3293
imp 3294 77
spec 3217 0 402
spec 118 120 402
mp 3287 402 3297
* 121 97
+ 3299 0
= 3300 86
spec 3290 97 402
* 203 6
+ 3303 0
= 3304 1
+ 126 121
+ 3263 203
= 3307 1
+ 52 1
+ 52 86
= 3309 3310
= 1 203
= 1 86
refl 6
law 3314
subst 3313 6 121 402 3315
refl 121
law 3317
subst 3312 121 6 3316 3318
+ 46 6
refl 3320
law 3321
subst 3311 6 121 3319 3322
subst 3308 3260 86 3275 3323
mulS 121 1
law 3325
add0 3299
law 3327
subst 3305 3299 3306 3326 3328
subst 3305 3306 86 3324 3329
mp 3301 3302 3330
intro 3331
mp 3292 3298 3332
intro 3333
mp 3295 3296 3334
intro 3335
mp 3219 402 3336
intro 3337
mp 3221 3283 3338
intro 3339
dne 3340
mp 3219 402 3341
intro 3342
gen 3343
mp 130 3203 3344
intro 3345
dne 3346
intro 3347
mp 125 402 402
intro 3349
intro 3350
mp 133 402 3351
intro 3352
dne 3353
mp 125 3348 3354
mp 3197 402 3355
intro 3356
gen 3357
mp 136 402 3358
intro 3359
dne 3360
intro 3361
gen 3362
mp 3134 3181 3363
gen 3364
mp 139 3122 3365
intro 3366
imp 80 118
spec 93 0 402
spec 3368 1 3369
spec 80 1 402
mp 80 3370 3371
gen 3372
mp 119 3367 3373
intro 3374
= 176 17
imp 3376 77
all 3377
imp 3378 77
spec 102 1 402
mp 96 3380 402
= 1228 120
imp 3382 77
all 3383
imp 3384 77
spec 3383 1 402
+ 203 5
= 3387 1
+ 120 5
= 1 120
+ 148 17
= 1 3391
refl 3389
law 3393
subst 3392 3389 17 402 3394
refl 17
law 3396
subst 3390 17 3389 3395 3397
+ 148 1
= 3387 3399
= 1 17
refl 5
law 3402
subst 3401 5 97 402 3403
+ 1 120
+ 39 3405
+ 120 97
+ 148 6
= 1 3408
= 3408 1
+ 120 114
+ 39 5
+ 148 3412
= 3413 1
+ 120 1
+ 39 3415
+ 148 5
+ 39 3417
= 3418 114
+ 1 148
= 3399 3420
spec 15 120 402
spec 3421 1 3422
refl 3416
law 3424
subst 3419 3415 3405 3423 3425
+ 148 114
+ 39 3399
= 3427 3428
+ 273 8
+ 273 1
+ 5 3431
= 3430 3432
all 3433
spec 34 120 402
spec 3434 39 3435
spec 3429 1 3436
subst 3414 3416 3406 3426 3437
= 3408 3399
= 6 1
+ 1 39
spec 15 1 402
spec 14 39 3442
+ 5 39
= 1 3444
= 3444 1
+ 1 0
s 3447
+ 5 0
s 3449
= 3450 97
add0 1
law 3452
refl 3448
law 3454
subst 3451 3447 1 3453 3455
addS 1 0
law 3457
subst 3446 3448 97 3456 3458
refl 3441
law 3460
subst 3445 3441 97 3459 3461
subst 3440 3441 114 3443 3462
refl 3407
law 3464
subst 3439 97 114 3463 3465
subst 3410 3411 3406 3438 3466
subst 3409 3407 3406 3467 3465
+ 39 120
+ 3469 1
+ 39 148
+ 3471 5
= 3472 1
+ 3471 1
= 3474 3428
+ 3412 1
+ 39 8
= 3476 3477
all 3478
spec 23 39 402
spec 3479 120 3480
spec 3475 1 3481
subst 3473 3416 3406 3426 3482
= 3387 13
= 203 1
+ 120 39
spec 3421 39 3422
+ 148 39
= 1 3488
= 3488 1
+ 120 0
s 3491
+ 148 0
s 3493
= 3494 97
add0 120
law 3496
refl 3492
law 3498
subst 3495 3491 120 3497 3499
addS 120 0
law 3501
subst 3490 3492 121 3500 3502
refl 3486
law 3504
subst 3489 3486 121 3503 3505
subst 3485 3486 3469 3487 3506
refl 176
law 3508
subst 3484 121 3469 3507 3509
subst 3388 3470 3406 3483 3510
subst 3388 3406 3407 3468 3511
subst 3400 97 5 3404 3512
subst 3388 3389 17 3398 3513
mp 3376 3386 3514
intro 3515
mp 3385 402 3516
intro 3517
gen 3518
mp 100 3381 3519
intro 3520
dne 3521
mp 3379 402 3522
intro 3523
= 120 3415
= 1 5
refl 1
law 3527
subst 3526 1 0 402 3528
= 1 3491
+ 17 0
add0 17
law 3532
refl 3531
law 3534
subst 3530 3531 17 3533 3535
subst 3525 0 1 3529 3536
subst 1757 25 5 402 3537
mp 243 402 3538
intro 3539
dne 3540
mp 3379 402 3541
intro 3542
mp 96 3524 3543
intro 3544
dne 3545
mp 3379 402 3546
intro 3547
gen 3548
mp 84 402 3549
intro 3550
dne 3551
intro 3552
intro 3553
gen 3554
gen 3555
mp 113 3375 3556
intro 3557
= 97 0
imp 3559 77
= 6 97
imp 3561 77
all 3562
imp 3563 77
imp 3560 3564
imp 102 3565
all 3566
= 0 0
imp 3568 77
= 0 97
imp 3570 77
all 3571
imp 3572 77
imp 3569 3573
ind 102
refl 0
law 3576
mp 3568 402 3577
intro 3578
dne 3579
intro 3580
mp 3574 3575 3581
= 97 97
spec 3562 1 402
refl 97
law 3585
mp 3583 3584 3586
intro 3587
intro 3588
intro 3589
gen 3590
mp 3567 3582 3591
mp 103 3558 3592
intro 3593
= 176 86
imp 3595 77
all 3596
imp 3597 77
spec 3596 1 402
+ 121 5
= 3600 97
= 1 3389
refl 25
law 3603
subst 3602 25 5 402 3604
subst 3401 5 25 3605 3403
= 3600 1
+ 39 3095
s 25
s 3389
= 1 3610
= 3610 1
+ 3095 39
+ 5 120
+ 3614 39
= 3615 1
+ 39 17
+ 1 3617
+ 5 114
= 3619 3477
spec 34 1 402
spec 33 39 3621
spec 3620 17 3622
+ 17 39
+ 1 3624
+ 5 3486
= 3626 8
= 3415 3405
spec 15 17 402
spec 3628 39 3629
refl 3625
law 3631
subst 3627 3624 3617 3630 3632
+ 3614 1
+ 5 3415
= 3634 3635
spec 23 1 402
spec 22 17 3637
spec 3636 39 3638
subst 3616 3625 3618 3633 3639
subst 3616 3618 3608 3623 3640
s 3095
= 1 3615
+ 3095 0
s 3644
+ 3614 0
s 3646
= 3647 97
add0 3095
law 3649
refl 3645
law 3651
subst 3648 3644 3095 3650 3652
addS 3095 0
law 3654
subst 3616 3645 3642 3653 3655
refl 3613
law 3657
subst 3643 3613 3642 3656 3658
= 3610 97
spec 3628 1 3629
refl 3609
law 3662
subst 3660 25 3095 3661 3663
subst 3612 3642 3613 3659 3664
subst 3612 3613 3608 3641 3665
subst 3611 3609 3608 3666 3663
+ 3617 1
+ 3469 5
= 3669 1
+ 39 25
+ 39 3389
= 3672 114
refl 3671
law 3674
subst 3673 25 3095 3661 3675
= 3470 3416
spec 3479 17 3480
spec 3677 1 3678
subst 3670 3671 3608 3676 3679
= 3600 13
= 121 1
= 1 3486
= 3486 1
s 3531
= 3492 97
refl 3685
law 3687
subst 3686 3531 17 3533 3688
addS 17 0
law 3690
subst 3684 3685 86 3689 3691
refl 3624
law 3693
subst 3683 3624 86 3692 3694
subst 3682 3624 3617 3630 3695
refl 87
law 3697
subst 3681 86 3617 3696 3698
subst 3607 3668 3608 3680 3699
subst 3607 3608 3609 3667 3700
subst 3601 25 5 3606 3701
mp 88 3599 3702
intro 3703
mp 3598 402 3704
intro 3705
gen 3706
mp 84 402 3707
intro 3708
dne 3709
intro 3710
gen 3711
gen 3712
mp 94 3594 3713
intro 3714
spec 78 1 402
spec 3 1 402
mp 3 3716 3717
intro 3718
gen 3719
mp 81 3715 3720
intro 3721
* 57 97
* 5 97
* 17 3724
= 3723 3725
imp 72 3726
all 3727
* 47 0
* 1 0
* 5 3730
= 3729 3731
ind 72
* 57 0
= 3734 1
= 0 1
* 5 0
* 17 0
= 3738 58
= 1 3737
mul0 1
law 3741
refl 3730
law 3743
subst 3740 3730 0 3742 3744
refl 3737
law 3746
subst 3739 0 3730 3745 3747
= 1 3738
mul0 5
law 3750
subst 3749 3737 0 3751 3747
subst 3736 3737 3731 3748 3752
mul0 47
law 3754
subst 3735 0 3731 3753 3755
mp 3732 3733 3756
* 120 17
* 3758 6
= 3759 1
+ 70 57
* 3758 5
+ 3762 3758
= 3763 1
+ 71 57
* 120 57
+ 3766 3758
= 3767 1
+ 47 5
* 17 3769
+ 57 17
* 120 3771
* 120 1
= 3772 3773
* 17 6
= 1 3775
mulS 5 1
law 3777
refl 3724
law 3779
subst 3776 3724 3769 3778 3780
refl 3770
law 3782
subst 3774 3769 3724 3781 3783
= 1 3772
+ 57 1
* 120 3786
+ 3766 3773
= 3787 3788
* 148 8
* 148 5
* 148 1
+ 3791 3792
= 3790 3793
all 3794
spec 62 17 402
spec 3795 47 3796
spec 3789 5 3797
subst 3785 3770 3765 3798 3783
subst 3768 3770 3725 3784 3799
+ 1 3758
= 3763 3801
refl 3761
law 3803
subst 3802 70 71 402 3804
subst 3764 3765 3725 3800 3805
mulS 57 1
law 3807
subst 3760 3761 3725 3806 3808
intro 3809
gen 3810
mp 3728 3757 3811
gen 3812
gen 3813
mp 75 3722 3814
intro 3815
+ 120 17
* 3817 5
= 3818 1
* 1 18
* 5 3817
= 3821 1
* 1 17
+ 3823 52
* 5 120
* 5 17
+ 3825 3826
= 3827 1
+ 58 52
* 120 5
+ 3830 3826
+ 3830 1
= 3831 3832
spec 54 1 402
spec 53 5 3834
refl 3829
law 3836
subst 3833 52 47 3835 3837
+ 1 3826
= 3827 3839
spec 53 17 3834
refl 3824
law 3842
subst 3840 3823 58 3841 3843
subst 3828 3829 65 3838 3844
* 5 3415
+ 3825 47
= 3846 3847
spec 62 1 402
spec 61 17 3849
spec 3848 5 3850
subst 3822 3824 65 3845 3851
* 3817 1
* 1 3817
= 3853 3854
spec 54 18 402
spec 3855 1 3856
subst 3819 3820 65 3852 3857
gen 3858
gen 3859
gen 3860
mp 69 3816 3861
intro 3862
+ 5 97
* 17 3864
* 17 97
+ 57 3866
= 3865 3867
imp 60 3868
all 3869
* 5 3447
+ 47 3737
= 3871 3872
ind 60
* 17 3449
= 3875 1
= 57 1
+ 47 0
+ 57 0
= 3879 3786
refl 3878
law 3881
subst 3880 0 3737 3752 3882
= 1 3879
add0 47
law 3885
subst 3884 3878 47 3886 3882
subst 3877 3878 3872 3883 3887
= 3875 58
refl 3871
law 3890
subst 3889 3447 1 3453 3891
subst 3876 47 3872 3888 3892
mp 3873 3874 3893
+ 17 6
* 120 3895
= 3896 1
* 17 9
s 18
* 120 3899
= 3900 1
+ 56 17
* 120 18
+ 3903 120
= 3904 1
+ 59 17
+ 3758 3830
+ 3907 120
= 3908 1
+ 58 17
+ 57 3910
+ 3830 120
+ 3758 3912
+ 3758 1
= 3913 3914
* 120 6
= 1 3916
mulS 17 1
law 3918
refl 3866
law 3920
subst 3917 3866 3910 3919 3921
refl 3911
law 3923
subst 3915 3910 3866 3922 3924
+ 3907 1
+ 3758 3832
= 3926 3927
* 148 120
+ 3929 5
+ 3930 1
+ 3929 8
= 3931 3932
all 3933
spec 23 57 402
spec 3934 58 3935
spec 3928 17 3936
subst 3909 3911 3867 3925 3937
= 3904 3405
refl 3902
law 3940
subst 3939 56 59 402 3941
subst 3905 3906 3867 3938 3942
mulS 17 8
law 3944
subst 3901 3902 3867 3943 3945
= 3896 3773
addS 5 1
law 3948
refl 3865
law 3950
subst 3947 3864 9 3949 3951
subst 3897 3898 3867 3946 3952
intro 3953
gen 3954
mp 3870 3894 3955
gen 3956
gen 3957
mp 63 3863 3958
intro 3959
= 3724 2994
imp 53 3961
all 3962
= 3730 36
ind 53
= 3737 1
* 0 5
= 1 3967
spec 37 1 402
refl 36
law 3970
subst 3968 36 0 3969 3971
subst 3966 0 36 3972 3742
mp 3964 3965 3973
= 3775 1
= 3771 1
+ 52 5
* 6 17
= 1 3978
spec 50 1 402
spec 49 5 3980
refl 2994
law 3982
subst 3979 2994 3977 3981 3983
= 3771 3095
refl 3769
law 3986
subst 3985 47 52 402 3987
subst 3976 3977 2994 3984 3988
subst 3975 3769 2994 3989 3778
intro 3990
gen 3991
mp 3963 3974 3992
gen 3993
mp 55 3960 3994
intro 3995
* 6 97
+ 3724 97
= 3997 3998
imp 49 3999
all 4000
+ 3730 0
= 3163 4002
ind 49
= 3167 1
+ 3737 0
= 1 4006
add0 3730
law 4008
refl 4002
law 4010
subst 4007 4002 3730 4009 4011
subst 3736 3730 4002 4012 3745
subst 4005 0 4002 4013 3171
mp 4003 4004 4014
* 86 6
= 4016 1
* 86 5
+ 4018 86
= 4019 1
+ 48 6
+ 57 5
+ 4022 86
= 4023 1
+ 48 5
s 4025
+ 4022 17
s 4027
= 4028 1
+ 3769 1
s 4030
+ 3771 5
s 4032
= 4033 1
+ 3769 97
+ 3771 6
+ 1 6
= 4036 4037
refl 4035
law 4039
subst 4038 3769 3724 3781 4040
= 1 4036
addS 3769 1
law 4043
subst 4042 4035 4031 4044 4040
subst 4034 4035 3998 4041 4045
= 4028 97
+ 4022 1
+ 3786 5
= 4048 4049
+ 3758 5
+ 4051 1
+ 3914 5
= 4052 4053
all 4054
spec 29 47 402
spec 4055 1 4056
spec 4050 5 4057
refl 4026
law 4059
subst 4047 4025 4030 4058 4060
subst 4029 4031 3998 4046 4061
addS 48 5
law 4063
subst 4024 4026 3998 4062 4064
+ 1 86
= 4019 4066
subst 4067 46 48 402 3322
subst 4020 4021 3998 4065 4068
mulS 6 1
law 4070
subst 4017 3320 3998 4069 4071
intro 4072
gen 4073
mp 4001 4015 4074
gen 4075
mp 51 3996 4076
intro 4077
* 39 97
= 4079 97
imp 44 4080
all 4081
* 39 0
= 4083 0
ind 44
mul0 39
law 4086
mp 4084 4085 4087
* 39 6
= 4089 1
+ 43 39
* 39 5
+ 4092 39
= 4093 1
+ 43 0
s 4095
+ 4092 0
s 4097
= 4098 1
s 43
s 4092
= 4101 97
refl 4100
law 4103
subst 4102 43 1 402 4104
= 4098 97
add0 43
law 4107
refl 4096
law 4109
subst 4106 4095 43 4108 4110
subst 4099 4100 97 4105 4111
addS 43 0
law 4113
subst 4094 4096 97 4112 4114
mulS 39 1
law 4116
subst 4090 4091 97 4115 4117
intro 4118
gen 4119
mp 4082 4088 4120
mp 45 4078 4121
intro 4122
* 5 39
= 4124 1
+ 3730 1
+ 3737 5
= 4127 1
= 4127 13
refl 4126
law 4130
subst 4129 3730 0 3742 4131
subst 4128 2 1 3717 4132
mulS 1 0
law 4134
subst 4125 4126 1 4133 4135
gen 4136
mp 42 4123 4137
intro 4138
* 0 97
= 4140 0
imp 37 4141
all 4142
* 0 0
= 4144 0
ind 37
mul0 0
law 4147
mp 4145 4146 4148
* 0 6
= 4150 1
+ 36 0
+ 3967 0
= 4153 1
add0 36
law 4155
subst 4154 36 0 402 4156
mulS 0 1
law 4158
subst 4151 4152 0 4157 4159
intro 4160
gen 4161
mp 4143 4149 4162
mp 38 4139 4163
intro 4164
+ 120 18
= 4166 1
+ 3817 5
= 4168 1
+ 5 17
+ 4170 1
+ 17 120
+ 4172 1
+ 17 3415
= 4173 4174
+ 3389 1
+ 120 8
= 4176 4177
all 4178
spec 23 5 402
spec 4179 17 4180
spec 4175 1 4181
= 4168 13
spec 3628 5 3629
refl 19
law 4185
subst 4183 18 4170 4184 4186
subst 4169 4171 31 4182 4187
= 1 4168
+ 3817 1
+ 120 25
= 4190 4191
+ 3417 1
+ 148 8
= 4193 4194
all 4195
spec 23 17 402
spec 4196 5 4197
spec 4192 1 4198
subst 4189 19 20 4199 4186
subst 4167 19 31 4188 4200
gen 4201
gen 4202
gen 4203
mp 35 4165 4204
intro 4205
+ 17 13
+ 3389 17
= 1 4208
spec 4196 1 4197
spec 4178 5 4210
refl 26
law 4212
subst 4209 26 4207 4211 4213
= 4166 3415
= 25 3095
spec 15 5 402
spec 4216 1 4217
refl 20
law 4219
subst 4215 8 13 4218 4220
subst 4167 4207 26 4214 4221
subst 4169 20 26 4222 4199
gen 4223
gen 4224
gen 4225
mp 30 4206 4226
intro 4227
+ 18 97
+ 17 3864
= 4229 4230
imp 21 4231
all 4232
+ 8 0
+ 5 3447
= 4234 4235
ind 21
+ 18 0
= 4238 1
= 18 25
= 1 3449
refl 3447
law 4242
subst 4241 3447 1 3453 4243
refl 8
law 4245
subst 4240 1 3447 4244 4246
add0 8
law 4248
subst 4239 8 4235 4247 4249
mp 4236 4237 4250
+ 3817 6
= 4252 1
s 19
s 4168
= 4255 1
s 20
s 4166
= 4258 1
+ 17 9
+ 120 3899
= 4261 3415
= 1 3895
refl 3864
law 4264
subst 4263 3864 9 3949 4265
refl 4260
law 4267
subst 4262 9 3864 4266 4268
= 1 4261
addS 17 8
law 4271
subst 4270 4260 4257 4272 4268
subst 4259 4260 4230 4269 4273
= 4255 97
refl 4254
law 4276
subst 4275 19 20 402 4277
subst 4256 4257 4230 4274 4278
addS 18 1
law 4280
subst 4253 4254 4230 4279 4281
intro 4282
gen 4283
mp 4233 4251 4284
gen 4285
gen 4286
mp 24 4228 4287
intro 4288
+ 97 5
= 3864 4290
imp 14 4291
all 4292
= 3447 2
ind 14
= 3449 1
+ 0 5
= 1 4297
refl 2
law 4299
subst 4298 2 1 3717 4300
subst 4296 1 2 4301 3453
mp 4294 4295 4302
= 3895 1
= 3899 1
s 13
+ 6 17
= 1 4307
spec 11 1 402
spec 10 5 4309
refl 4290
law 4311
subst 4308 4290 4306 4310 4312
= 3899 97
refl 9
law 4315
subst 4314 8 13 402 4316
subst 4305 4306 4290 4313 4317
subst 4304 9 4290 4318 3949
intro 4319
gen 4320
mp 4293 4303 4321
gen 4322
mp 16 4289 4323
intro 4324
+ 6 97
s 3864
= 4326 4327
imp 10 4328
all 4329
+ 97 0
= 4331 3448
ind 10
+ 6 0
= 4334 1
subst 3561 1 3447 4244 3586
add0 97
law 4337
subst 4335 97 3448 4336 4338
mp 4332 4333 4339
+ 86 6
= 4341 1
s 7
+ 86 5
s 4344
= 4345 1
s 9
s 3899
= 4348 97
refl 4347
law 4350
subst 4349 9 3864 4266 4351
= 4345 97
refl 4343
law 4354
subst 4353 7 9 402 4355
subst 4346 4347 4327 4352 4356
addS 6 1
law 4358
subst 4342 4343 4327 4357 4359
intro 4360
gen 4361
mp 4330 4340 4362
gen 4363
mp 12 4325 4364
intro 4365
+ 0 97
= 4367 97
imp 3 4368
all 4369
+ 0 0
= 4371 0
ind 3
add0 0
law 4374
mp 4372 4373 4375
+ 0 6
= 4377 1
s 2
s 4297
= 4380 97
refl 4379
law 4382
subst 4381 2 1 402 4383
addS 0 1
law 4385
subst 4378 4379 97 4384 4386
intro 4387
gen 4388
mp 4370 4376 4389
mp 4 4366 4390"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → (n11 = n12)) → (((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → False) → (n11 = n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((n7 = (n10 + n10)) → False)) → False) → False) → (n8 = n9)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n4) → False)) → False) → ((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6))) → False)) → False) → (((∀ n12 : Nat, ((n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)) → False)) → False) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3))) → False)) → False) → (((∀ n14 : Nat, ((n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)) → False)) → False) → False)) → False) → ((((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → (n11 = n12)) → (((((∀ n14 : Nat, ((n10 = (n14 + n14)) → False)) → False) → False) → (n11 = n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)) → False)) → False) → False)) → False) → (((∀ n10 : Nat, ((n7 = (n10 + n10)) → False)) → False) → (n8 = n9)))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n12) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n5))) → False)) → False) → (((∀ n15 : Nat, ((n4 = ((n15 * (Nat.succ ((Nat.succ n13) * n5))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n13) * n1))) + n15)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n3))) → False)) → False) → (((∀ n17 : Nat, ((n2 = ((n17 * (Nat.succ ((Nat.succ n13) * n3))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((n13 = (n17 + n17)) → False)) → False) → (n14 = n15)) → (((((∀ n17 : Nat, ((n13 = (n17 + n17)) → False)) → False) → False) → (n14 = n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n12) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n7))) → False)) → False) → (((∀ n15 : Nat, ((n6 = ((n15 * (Nat.succ ((Nat.succ n13) * n7))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n3))) → False)) → False) → (((∀ n17 : Nat, ((n2 = ((n17 * (Nat.succ ((Nat.succ n13) * n3))) + n15)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n1))) → False)) → False) → (((∀ n17 : Nat, ((n0 = ((n17 * (Nat.succ ((Nat.succ n13) * n1))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((n13 = (n17 + n17)) → False)) → False) → (n14 = n15)) → (((((∀ n17 : Nat, ((n13 = (n17 + n17)) → False)) → False) → False) → (n14 = n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n12) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n9))) → False)) → False) → (((∀ n15 : Nat, ((n8 = ((n15 * (Nat.succ ((Nat.succ n13) * n9))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n5))) → False)) → False) → (((∀ n17 : Nat, ((n4 = ((n17 * (Nat.succ ((Nat.succ n13) * n5))) + n15)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n7))) → False)) → False) → (((∀ n17 : Nat, ((n6 = ((n17 * (Nat.succ ((Nat.succ n13) * n7))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((n13 = (n17 + n17)) → False)) → False) → (n14 = n15)) → (((((∀ n17 : Nat, ((n13 = (n17 + n17)) → False)) → False) → False) → (n14 = n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n12) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n11))) → False)) → False) → (((∀ n15 : Nat, ((n10 = ((n15 * (Nat.succ ((Nat.succ n13) * n11))) + n14)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n7))) → False)) → False) → (((∀ n17 : Nat, ((n6 = ((n17 * (Nat.succ ((Nat.succ n13) * n7))) + n15)) → False)) → False) → False)) → False) → (((((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n5))) → False)) → False) → (((∀ n17 : Nat, ((n4 = ((n17 * (Nat.succ ((Nat.succ n13) * n5))) + n16)) → False)) → False) → False)) → False) → ((((((∀ n17 : Nat, ((n13 = (n17 + n17)) → False)) → False) → (n14 = n15)) → (((((∀ n17 : Nat, ((n13 = (n17 + n17)) → False)) → False) → False) → (n14 = n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n13) + n18) = n12) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n13) * n1))) → False)) → False) → (((∀ n18 : Nat, ((n0 = ((n18 * (Nat.succ ((Nat.succ n13) * n1))) + n14)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n13) * n3))) → False)) → False) → (((∀ n18 : Nat, ((n2 = ((n18 * (Nat.succ ((Nat.succ n13) * n3))) + n15)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n13) * n9))) → False)) → False) → (((∀ n18 : Nat, ((n8 = ((n18 * (Nat.succ ((Nat.succ n13) * n9))) + n16)) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n13) * n11))) → False)) → False) → (((∀ n18 : Nat, ((n10 = ((n18 * (Nat.succ ((Nat.succ n13) * n11))) + n17)) → False)) → False) → False)) → False) → (((n16 = n14) → ((n17 = n15) → False)) → False)))))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)))) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → (n11 = n12)) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → False) → (n11 = n13))))))))))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n7) * n3))) + n9)))) → (((∃ n10 : Nat, (n7 = (n10 + n10))) → False) → (n8 = n9)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n4)) → ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n6)))) ∧ (∃ n12 : Nat, (n5 = ((n12 * (Nat.succ ((Nat.succ n10) * n6))) + n11)))) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n10) * n1))) + n12)))) ∧ (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n10) * n3)))) ∧ (∃ n14 : Nat, (n2 = ((n14 * (Nat.succ ((Nat.succ n10) * n3))) + n13)))) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → (n11 = n12)) ∧ (((∃ n14 : Nat, (n10 = (n14 + n14))) → False) → (n11 = n13))))))))))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n7) * n1))) + n9)))) → ((∃ n10 : Nat, (n7 = (n10 + n10))) → (n8 = n9)))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n12)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n5)))) ∧ (∃ n15 : Nat, (n4 = ((n15 * (Nat.succ ((Nat.succ n13) * n5))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n13) * n1))) + n15)))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n3)))) ∧ (∃ n17 : Nat, (n2 = ((n17 * (Nat.succ ((Nat.succ n13) * n3))) + n16)))) ∧ (((∃ n17 : Nat, (n13 = (n17 + n17))) → (n14 = n15)) ∧ (((∃ n17 : Nat, (n13 = (n17 + n17))) → False) → (n14 = n16))))))))))) → ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n12)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n7)))) ∧ (∃ n15 : Nat, (n6 = ((n15 * (Nat.succ ((Nat.succ n13) * n7))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n3)))) ∧ (∃ n17 : Nat, (n2 = ((n17 * (Nat.succ ((Nat.succ n13) * n3))) + n15)))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n1)))) ∧ (∃ n17 : Nat, (n0 = ((n17 * (Nat.succ ((Nat.succ n13) * n1))) + n16)))) ∧ (((∃ n17 : Nat, (n13 = (n17 + n17))) → (n14 = n15)) ∧ (((∃ n17 : Nat, (n13 = (n17 + n17))) → False) → (n14 = n16))))))))))) → ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n12)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n9)))) ∧ (∃ n15 : Nat, (n8 = ((n15 * (Nat.succ ((Nat.succ n13) * n9))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n5)))) ∧ (∃ n17 : Nat, (n4 = ((n17 * (Nat.succ ((Nat.succ n13) * n5))) + n15)))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n7)))) ∧ (∃ n17 : Nat, (n6 = ((n17 * (Nat.succ ((Nat.succ n13) * n7))) + n16)))) ∧ (((∃ n17 : Nat, (n13 = (n17 + n17))) → (n14 = n15)) ∧ (((∃ n17 : Nat, (n13 = (n17 + n17))) → False) → (n14 = n16))))))))))) → ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n12)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n11)))) ∧ (∃ n15 : Nat, (n10 = ((n15 * (Nat.succ ((Nat.succ n13) * n11))) + n14)))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n13) * n7)))) ∧ (∃ n17 : Nat, (n6 = ((n17 * (Nat.succ ((Nat.succ n13) * n7))) + n15)))) ∧ (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n13) * n5)))) ∧ (∃ n17 : Nat, (n4 = ((n17 * (Nat.succ ((Nat.succ n13) * n5))) + n16)))) ∧ (((∃ n17 : Nat, (n13 = (n17 + n17))) → (n14 = n15)) ∧ (((∃ n17 : Nat, (n13 = (n17 + n17))) → False) → (n14 = n16))))))))))) → (∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n13) + n18) = n12)) → (((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n13) * n1)))) ∧ (∃ n18 : Nat, (n0 = ((n18 * (Nat.succ ((Nat.succ n13) * n1))) + n14)))) → (((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n13) * n3)))) ∧ (∃ n18 : Nat, (n2 = ((n18 * (Nat.succ ((Nat.succ n13) * n3))) + n15)))) → (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n13) * n9)))) ∧ (∃ n18 : Nat, (n8 = ((n18 * (Nat.succ ((Nat.succ n13) * n9))) + n16)))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n13) * n11)))) ∧ (∃ n18 : Nat, (n10 = ((n18 * (Nat.succ ((Nat.succ n13) * n11))) + n17)))) → ((n16 = n14) ∧ (n17 = n15))))))))))))))))))))))))))))))) :=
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
