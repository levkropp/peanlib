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
v n13
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n6
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n7
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n1
s 30
+ 31 2
v n4
* 1 33
s 34
= 32 35
imp 36 6
all 37
imp 38 6
v n5
* 2 35
+ 41 30
= 40 42
imp 43 6
all 44
imp 45 6
imp 46 6
imp 39 47
imp 48 6
* 30 2
z
= 50 51
s 51
s 53
+ 54 2
* 53 30
s 56
= 55 57
imp 58 6
all 59
imp 60 6
* 2 57
+ 62 53
= 10 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 61 68
imp 69 6
v n10
s 71
= 12 72
imp 73 6
all 74
imp 75 6
* 11 0
s 77
= 32 78
imp 79 6
all 80
imp 81 6
* 2 78
+ 83 30
= 33 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 82 89
imp 90 6
* 11 30
s 92
+ 93 2
s 11
* 95 0
s 96
= 94 97
imp 98 6
all 99
imp 100 6
* 2 97
+ 102 92
= 33 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
imp 91 110
imp 76 111
all 112
all 113
s 40
+ 115 2
v n8
s 117
s 118
* 119 30
s 120
= 116 121
imp 122 6
all 123
imp 124 6
* 2 121
+ 126 40
= 10 127
imp 128 6
all 129
imp 130 6
imp 131 6
imp 125 132
imp 133 6
imp 134 6
imp 114 135
imp 136 6
imp 137 6
imp 70 138
imp 139 6
imp 140 6
all 141
imp 142 6
imp 143 6
all 144
imp 145 6
+ 53 2
= 147 57
imp 148 6
all 149
imp 150 6
+ 62 51
= 10 152
imp 153 6
all 154
imp 155 6
imp 156 6
imp 151 157
imp 158 6
s 33
+ 160 2
* 118 30
s 162
= 161 163
imp 164 6
all 165
imp 166 6
* 2 163
+ 168 33
= 10 169
imp 170 6
all 171
imp 172 6
imp 173 6
imp 167 174
imp 175 6
v n9
= 32 177
imp 178 6
all 179
imp 180 6
= 12 35
imp 182 6
all 183
imp 184 6
+ 41 10
= 40 186
imp 187 6
all 188
imp 189 6
imp 190 6
imp 185 191
imp 192 6
v n16
* 115 194
s 195
= 12 196
imp 197 6
all 198
imp 199 6
v n17
* 2 196
+ 202 10
= 201 203
imp 204 6
all 205
imp 206 6
imp 207 6
imp 200 208
imp 209 6
v n21
= 12 211
imp 212 6
all 213
imp 214 6
imp 215 111
all 216
all 217
s 13
+ 219 2
v n19
s 221
* 222 30
s 223
= 220 224
imp 225 6
all 226
imp 227 6
* 2 224
+ 229 13
= 10 230
imp 231 6
all 232
imp 233 6
imp 234 6
imp 228 235
imp 236 6
imp 237 6
imp 218 238
imp 239 6
imp 240 6
imp 70 241
imp 242 6
imp 243 6
all 244
imp 245 6
imp 246 6
all 247
imp 248 6
s 4
= 12 250
imp 251 6
all 252
imp 253 6
imp 254 111
all 255
all 256
v n11
s 258
s 259
* 260 30
s 261
= 116 262
imp 263 6
all 264
imp 265 6
* 2 262
+ 267 40
= 10 268
imp 269 6
all 270
imp 271 6
imp 272 6
imp 266 273
imp 274 6
imp 275 6
imp 257 276
imp 277 6
imp 278 6
imp 70 279
imp 280 6
imp 281 6
all 282
imp 283 6
imp 284 6
all 285
imp 286 6
= 10 51
= 30 51
imp 288 289
= 147 0
imp 291 6
all 292
imp 293 6
= 32 33
imp 295 6
all 296
imp 297 6
* 0 10
+ 299 2
= 300 33
imp 301 6
imp 298 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 294 307
imp 308 6
imp 290 309
imp 310 6
s 201
s 312
+ 313 2
= 314 177
imp 315 6
all 316
imp 317 6
= 2 51
imp 318 319
+ 177 2
= 321 312
imp 322 6
all 323
imp 324 6
v n12
+ 326 0
v n20
s 328
= 327 329
v n25
s 331
= 12 332
imp 333 6
all 334
imp 335 6
imp 336 111
all 337
all 338
v n23
s 340
s 341
* 342 30
s 343
= 116 344
imp 345 6
all 346
imp 347 6
* 2 344
+ 349 40
= 10 350
imp 351 6
all 352
imp 353 6
imp 354 6
imp 348 355
imp 356 6
imp 357 6
imp 339 358
imp 359 6
imp 360 6
imp 70 361
imp 362 6
imp 363 6
all 364
imp 365 6
imp 366 6
all 367
imp 368 6
= 12 201
imp 370 6
all 371
imp 372 6
imp 373 111
all 374
all 375
v n15
s 377
* 378 30
s 379
= 161 380
imp 381 6
all 382
imp 383 6
* 2 380
+ 385 33
= 10 386
imp 387 6
all 388
imp 389 6
imp 390 6
imp 384 391
imp 392 6
imp 393 6
imp 376 394
imp 395 6
imp 396 6
imp 70 397
imp 398 6
imp 399 6
all 400
imp 401 6
imp 402 6
all 403
imp 404 6
= 12 117
imp 406 6
all 407
imp 408 6
imp 409 111
all 410
all 411
* 219 30
s 413
= 3 414
imp 415 6
all 416
imp 417 6
* 2 414
+ 419 0
= 10 420
imp 421 6
all 422
imp 423 6
imp 424 6
imp 418 425
imp 426 6
imp 427 6
imp 412 428
imp 429 6
imp 430 6
imp 70 431
imp 432 6
imp 433 6
all 434
imp 435 6
imp 436 6
all 437
imp 438 6
* 50 33
= 440 10
imp 441 6
imp 439 442
imp 443 6
imp 444 6
imp 405 445
imp 446 6
imp 447 6
imp 369 448
imp 449 6
imp 450 6
imp 330 451
imp 452 6
imp 453 6
all 454
imp 455 6
imp 456 6
all 457
imp 458 6
imp 459 6
all 460
imp 461 6
imp 462 6
all 463
imp 464 6
imp 325 465
imp 466 6
imp 320 467
imp 468 6
= 33 50
imp 470 6
imp 469 471
imp 472 6
imp 473 6
imp 311 474
imp 475 6
imp 476 6
imp 287 477
imp 478 6
imp 479 6
imp 249 480
imp 481 6
imp 482 6
all 483
imp 484 6
imp 485 6
all 486
imp 487 6
imp 488 6
all 489
imp 490 6
imp 491 6
all 492
imp 493 6
* 2 30
= 10 495
imp 496 6
imp 494 497
imp 498 6
imp 499 6
imp 210 500
imp 501 6
imp 502 6
all 503
imp 504 6
imp 505 6
all 506
imp 507 6
+ 10 30
s 509
+ 510 2
s 1
* 512 33
s 513
= 511 514
imp 515 6
all 516
imp 517 6
* 2 514
+ 519 509
= 40 520
imp 521 6
all 522
imp 523 6
imp 524 6
imp 518 525
imp 526 6
imp 527 6
imp 508 528
imp 529 6
imp 530 6
imp 193 531
imp 532 6
imp 533 6
all 534
imp 535 6
imp 536 6
all 537
imp 538 6
imp 181 539
all 540
imp 541 6
imp 176 542
imp 543 6
imp 544 6
imp 159 545
imp 546 6
imp 547 6
all 548
imp 549 6
imp 550 6
all 551
imp 552 6
= 3 163
imp 554 6
all 555
imp 556 6
+ 168 0
= 10 558
imp 559 6
all 560
imp 561 6
imp 562 6
imp 557 563
imp 564 6
v n14
* 115 566
s 567
= 12 568
imp 569 6
all 570
imp 571 6
* 2 568
+ 573 10
= 377 574
imp 575 6
all 576
imp 577 6
imp 578 6
imp 572 579
imp 580 6
imp 581 500
imp 582 6
imp 583 6
all 584
imp 585 6
imp 586 6
all 587
imp 588 6
imp 589 528
imp 590 6
imp 591 6
imp 193 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 6
all 598
imp 599 6
imp 181 600
all 601
imp 602 6
imp 565 603
imp 604 6
imp 605 6
imp 159 606
imp 607 6
imp 608 6
all 609
imp 610 6
imp 611 6
all 612
imp 613 6
+ 33 30
+ 10 2
+ 0 616
= 615 617
imp 618 6
imp 614 619
imp 620 6
imp 621 6
imp 553 622
imp 623 6
imp 624 6
imp 146 625
imp 626 6
imp 627 6
all 628
imp 629 6
imp 630 6
all 631
imp 632 6
imp 633 6
all 634
imp 635 6
imp 636 6
imp 52 637
imp 638 6
imp 49 639
imp 29 640
imp 9 641
all 642
all 643
all 644
= 12 326
imp 646 6
all 647
imp 648 6
* 11 177
s 650
= 32 651
imp 652 6
all 653
imp 654 6
* 2 651
+ 656 30
= 71 657
imp 658 6
all 659
imp 660 6
imp 661 6
imp 655 662
imp 663 6
s 20
+ 665 2
= 666 224
imp 667 6
all 668
imp 669 6
+ 229 20
= 10 671
imp 672 6
all 673
imp 674 6
imp 675 6
imp 670 676
imp 677 6
imp 678 6
imp 218 679
imp 680 6
imp 681 6
imp 70 682
imp 683 6
imp 684 6
all 685
imp 686 6
imp 687 6
all 688
imp 689 6
= 12 259
imp 691 6
all 692
imp 693 6
imp 694 111
all 695
all 696
s 177
s 698
* 699 30
s 700
= 220 701
imp 702 6
all 703
imp 704 6
* 2 701
+ 706 13
= 10 707
imp 708 6
all 709
imp 710 6
imp 711 6
imp 705 712
imp 713 6
imp 714 6
imp 697 715
imp 716 6
imp 717 6
imp 70 718
imp 719 6
imp 720 6
all 721
imp 722 6
imp 723 6
all 724
imp 725 6
= 0 51
imp 727 288
= 147 33
imp 729 6
all 730
imp 731 6
= 32 40
imp 733 6
all 734
imp 735 6
* 33 0
+ 737 2
= 738 40
imp 739 6
imp 736 740
imp 741 6
imp 742 6
all 743
imp 744 6
imp 732 745
imp 746 6
imp 728 747
imp 748 6
= 666 20
imp 750 6
all 751
imp 752 6
imp 753 289
+ 20 2
= 755 20
imp 756 6
all 757
imp 758 6
+ 71 0
= 760 71
= 12 377
imp 762 6
all 763
imp 764 6
imp 765 111
all 766
all 767
* 250 30
s 769
= 116 770
imp 771 6
all 772
imp 773 6
* 2 770
+ 775 40
= 10 776
imp 777 6
all 778
imp 779 6
imp 780 6
imp 774 781
imp 782 6
imp 783 6
imp 768 784
imp 785 6
imp 786 6
imp 70 787
imp 788 6
imp 789 6
all 790
imp 791 6
imp 792 6
all 793
imp 794 6
= 161 770
imp 796 6
all 797
imp 798 6
+ 775 33
= 10 800
imp 801 6
all 802
imp 803 6
imp 804 6
imp 799 805
imp 806 6
imp 807 6
imp 768 808
imp 809 6
imp 810 6
imp 70 811
imp 812 6
imp 813 6
all 814
imp 815 6
imp 816 6
all 817
imp 818 6
* 50 40
= 820 10
imp 821 6
imp 439 822
imp 823 6
imp 824 6
imp 819 825
imp 826 6
imp 827 6
imp 795 828
imp 829 6
imp 830 6
imp 761 831
imp 832 6
imp 833 6
all 834
imp 835 6
imp 836 6
all 837
imp 838 6
imp 839 6
all 840
imp 841 6
imp 842 6
all 843
imp 844 6
imp 759 845
imp 846 6
imp 754 847
imp 848 6
* 665 71
s 850
= 32 851
imp 852 6
all 853
imp 854 6
* 2 851
+ 856 30
= 258 857
imp 858 6
all 859
imp 860 6
imp 861 6
imp 855 862
imp 863 6
* 10 30
* 865 2
= 40 866
imp 867 6
imp 864 868
imp 869 6
imp 870 6
imp 849 871
imp 872 6
imp 873 6
imp 749 874
imp 875 6
imp 876 6
imp 726 877
imp 878 6
imp 879 6
imp 690 880
imp 881 6
imp 882 6
all 883
imp 884 6
imp 885 6
all 886
imp 887 6
imp 888 6
all 889
imp 890 6
imp 891 6
all 892
imp 893 6
imp 894 6
all 895
imp 896 6
imp 664 897
imp 649 898
all 899
all 900
* 11 20
s 902
= 32 903
imp 904 6
all 905
imp 906 6
* 2 903
+ 908 30
= 117 909
imp 910 6
all 911
imp 912 6
imp 913 6
imp 907 914
imp 915 6
* 665 117
s 917
= 32 918
imp 919 6
all 920
imp 921 6
* 2 918
+ 923 30
= 177 924
imp 925 6
all 926
imp 927 6
imp 928 6
imp 922 929
imp 930 6
imp 931 868
imp 932 6
imp 933 6
imp 849 934
imp 935 6
imp 936 6
imp 749 937
imp 938 6
imp 939 6
imp 726 940
imp 941 6
imp 942 6
imp 690 943
imp 944 6
imp 945 6
all 946
imp 947 6
imp 948 6
all 949
imp 950 6
imp 951 6
all 952
imp 953 6
imp 954 6
all 955
imp 956 6
imp 957 6
all 958
imp 959 6
imp 916 960
imp 649 961
all 962
all 963
= 12 566
imp 965 6
all 966
imp 967 6
imp 968 111
all 969
all 970
+ 259 2
s 326
* 973 30
s 974
= 972 975
imp 976 6
all 977
imp 978 6
* 2 975
+ 980 258
= 10 981
imp 982 6
all 983
imp 984 6
imp 985 6
imp 979 986
imp 987 6
imp 988 6
imp 971 989
imp 990 6
imp 991 6
imp 70 992
imp 993 6
imp 994 6
all 995
imp 996 6
imp 997 6
all 998
imp 999 6
+ 0 2
= 1001 4
imp 1002 6
all 1003
imp 1004 6
* 115 30
s 1006
= 161 1007
imp 1008 6
all 1009
imp 1010 6
* 2 1007
+ 1012 33
= 10 1013
imp 1014 6
all 1015
imp 1016 6
imp 1017 6
imp 1011 1018
imp 1019 6
= 32 13
imp 1021 6
all 1022
imp 1023 6
* 115 201
s 1025
= 12 1026
imp 1027 6
all 1028
imp 1029 6
v n18
* 2 1026
+ 1032 10
= 1031 1033
imp 1034 6
all 1035
imp 1036 6
imp 1037 6
imp 1030 1038
imp 1039 6
+ 72 2
= 1041 40
imp 1042 6
all 1043
imp 1044 6
imp 1045 319
+ 40 2
= 1047 71
imp 1048 6
all 1049
imp 1050 6
+ 117 0
= 1052 4
= 12 1031
imp 1054 6
all 1055
imp 1056 6
imp 1057 111
all 1058
all 1059
s 194
* 1061 30
s 1062
= 116 1063
imp 1064 6
all 1065
imp 1066 6
* 2 1063
+ 1068 40
= 10 1069
imp 1070 6
all 1071
imp 1072 6
imp 1073 6
imp 1067 1074
imp 1075 6
imp 1076 6
imp 1060 1077
imp 1078 6
imp 1079 6
imp 70 1080
imp 1081 6
imp 1082 6
all 1083
imp 1084 6
imp 1085 6
all 1086
imp 1087 6
= 12 4
imp 1089 6
all 1090
imp 1091 6
imp 1092 111
all 1093
all 1094
* 259 30
s 1096
= 161 1097
imp 1098 6
all 1099
imp 1100 6
* 2 1097
+ 1102 33
= 10 1103
imp 1104 6
all 1105
imp 1106 6
imp 1107 6
imp 1101 1108
imp 1109 6
imp 1110 6
imp 1095 1111
imp 1112 6
imp 1113 6
imp 70 1114
imp 1115 6
imp 1116 6
all 1117
imp 1118 6
imp 1119 6
all 1120
imp 1121 6
imp 1122 445
imp 1123 6
imp 1124 6
imp 1088 1125
imp 1126 6
imp 1127 6
imp 1053 1128
imp 1129 6
imp 1130 6
all 1131
imp 1132 6
imp 1133 6
all 1134
imp 1135 6
imp 1136 6
all 1137
imp 1138 6
imp 1139 6
all 1140
imp 1141 6
imp 1051 1142
imp 1143 6
imp 1046 1144
imp 1145 6
= 10 50
imp 1147 6
imp 1146 1148
imp 1149 6
imp 1150 6
imp 1040 1151
imp 1152 6
imp 1153 6
all 1154
imp 1155 6
imp 1156 6
all 1157
imp 1158 6
imp 1159 528
imp 1160 6
imp 1161 6
imp 193 1162
imp 1163 6
imp 1164 6
all 1165
imp 1166 6
imp 1167 6
all 1168
imp 1169 6
imp 1024 1170
all 1171
imp 1172 6
imp 1020 1173
imp 1174 6
imp 1175 6
imp 159 1176
imp 1177 6
imp 1178 6
all 1179
imp 1180 6
imp 1181 6
all 1182
imp 1183 6
= 3 1007
imp 1185 6
all 1186
imp 1187 6
+ 1012 0
= 10 1189
imp 1190 6
all 1191
imp 1192 6
imp 1193 6
imp 1188 1194
imp 1195 6
* 115 377
s 1197
= 12 1198
imp 1199 6
all 1200
imp 1201 6
* 2 1198
+ 1203 10
= 194 1204
imp 1205 6
all 1206
imp 1207 6
imp 1208 6
imp 1202 1209
imp 1210 6
imp 1211 1151
imp 1212 6
imp 1213 6
all 1214
imp 1215 6
imp 1216 6
all 1217
imp 1218 6
imp 1219 528
imp 1220 6
imp 1221 6
imp 193 1222
imp 1223 6
imp 1224 6
all 1225
imp 1226 6
imp 1227 6
all 1228
imp 1229 6
imp 1024 1230
all 1231
imp 1232 6
imp 1196 1233
imp 1234 6
imp 1235 6
imp 159 1236
imp 1237 6
imp 1238 6
all 1239
imp 1240 6
imp 1241 6
all 1242
imp 1243 6
* 10 258
+ 2 1245
= 30 1246
imp 1244 1247
imp 1184 1248
imp 1005 1249
all 1250
all 1251
all 1252
imp 1253 6
imp 1000 1254
imp 1255 6
imp 1256 6
imp 964 1257
imp 1258 6
imp 1259 6
imp 901 1260
imp 1261 6
imp 1262 6
imp 645 1263
imp 1264 6
imp 1265 6
all 1266
imp 1267 6
imp 1268 6
all 1269
imp 1270 6
imp 1271 6
all 1272
imp 1273 6
imp 1274 6
all 1275
imp 1276 6
imp 1277 6
all 1278
imp 1279 6
imp 1280 6
all 1281
imp 1282 6
imp 1283 6
all 1284
imp 1285 6
imp 1286 6
all 1287
imp 1288 6
imp 1289 6
all 1290
imp 1291 6
all 1292
= 12 40
imp 1294 6
all 1295
imp 1296 6
* 160 71
s 1298
= 12 1299
imp 1300 6
all 1301
imp 1302 6
* 2 1299
+ 1304 10
= 258 1305
imp 1306 6
all 1307
imp 1308 6
imp 1309 6
imp 1303 1310
imp 1311 6
* 160 117
s 1313
= 32 1314
imp 1315 6
all 1316
imp 1317 6
* 2 1314
+ 1319 30
= 177 1320
imp 1321 6
all 1322
imp 1323 6
imp 1324 6
imp 1318 1325
imp 1326 6
+ 2 2
= 33 1328
imp 1329 6
all 1330
imp 1331 6
= 10 30
imp 1332 1333
imp 1332 6
= 10 2
imp 1335 1336
imp 1337 6
imp 1334 1338
imp 1339 6
imp 1340 6
imp 1327 1341
imp 1342 6
imp 1343 6
imp 1312 1344
imp 1345 6
imp 1346 6
all 1347
imp 1348 6
imp 1349 6
all 1350
imp 1351 6
imp 91 1352
imp 1297 1353
all 1354
all 1355
imp 1356 6
all 1357
imp 1358 6
imp 1359 6
all 1360
imp 1361 6
all 1362
all 1363
all 1364
all 1365
all 1366
= 12 0
imp 1368 6
all 1369
imp 1370 6
* 11 71
s 1372
= 32 1373
imp 1374 6
all 1375
imp 1376 6
* 2 1373
+ 1378 30
= 258 1379
imp 1380 6
all 1381
imp 1382 6
imp 1383 6
imp 1377 1384
imp 1385 6
* 160 194
s 1387
= 12 1388
imp 1389 6
all 1390
imp 1391 6
* 2 1388
+ 1393 10
= 201 1394
imp 1395 6
all 1396
imp 1397 6
imp 1398 6
imp 1392 1399
imp 1400 6
* 160 566
s 1402
= 32 1403
imp 1404 6
all 1405
imp 1406 6
* 2 1403
+ 1408 30
= 377 1409
imp 1410 6
all 1411
imp 1412 6
imp 1413 6
imp 1407 1414
imp 1415 6
imp 1416 1341
imp 1417 6
imp 1418 6
imp 1401 1419
imp 1420 6
imp 1421 6
all 1422
imp 1423 6
imp 1424 6
all 1425
imp 1426 6
imp 1386 1427
imp 1371 1428
all 1429
all 1430
* 11 117
s 1432
= 32 1433
imp 1434 6
all 1435
imp 1436 6
* 2 1433
+ 1438 30
= 177 1439
imp 1440 6
all 1441
imp 1442 6
imp 1443 6
imp 1437 1444
imp 1445 6
= 12 1403
imp 1447 6
all 1448
imp 1449 6
+ 1408 10
= 377 1451
imp 1452 6
all 1453
imp 1454 6
imp 1455 6
imp 1450 1456
imp 1457 6
= 32 1388
imp 1459 6
all 1460
imp 1461 6
+ 1393 30
= 201 1463
imp 1464 6
all 1465
imp 1466 6
imp 1467 6
imp 1462 1468
imp 1469 6
imp 1470 1341
imp 1471 6
imp 1472 6
imp 1458 1473
imp 1474 6
imp 1475 6
all 1476
imp 1477 6
imp 1478 6
all 1479
imp 1480 6
imp 1446 1481
imp 1371 1482
all 1483
all 1484
* 11 13
s 1486
= 32 1487
imp 1488 6
all 1489
imp 1490 6
* 2 1487
+ 1492 30
= 20 1493
imp 1494 6
all 1495
imp 1496 6
imp 1497 6
imp 1491 1498
imp 1499 6
* 160 326
s 1501
= 12 1502
imp 1503 6
all 1504
imp 1505 6
* 2 1502
+ 1507 10
= 4 1508
imp 1509 6
all 1510
imp 1511 6
imp 1512 6
imp 1506 1513
imp 1514 6
= 32 1299
imp 1516 6
all 1517
imp 1518 6
+ 1304 30
= 258 1520
imp 1521 6
all 1522
imp 1523 6
imp 1524 6
imp 1519 1525
imp 1526 6
imp 1527 1341
imp 1528 6
imp 1529 6
imp 1515 1530
imp 1531 6
imp 1532 6
all 1533
imp 1534 6
imp 1535 6
all 1536
imp 1537 6
imp 1500 1538
imp 1371 1539
all 1540
all 1541
* 11 33
s 1543
= 32 1544
imp 1545 6
all 1546
imp 1547 6
* 2 1544
+ 1549 30
= 40 1550
imp 1551 6
all 1552
imp 1553 6
imp 1554 6
imp 1548 1555
imp 1556 6
= 32 1502
imp 1558 6
all 1559
imp 1560 6
+ 1507 30
= 4 1562
imp 1563 6
all 1564
imp 1565 6
imp 1566 6
imp 1561 1567
imp 1568 6
imp 1569 1341
imp 1570 6
imp 1571 6
imp 1312 1572
imp 1573 6
imp 1574 6
all 1575
imp 1576 6
imp 1577 6
all 1578
imp 1579 6
imp 1557 1580
imp 1371 1581
all 1582
all 1583
= 116 13
imp 1585 6
all 1586
imp 1587 6
= 161 1026
imp 1589 6
all 1590
imp 1591 6
+ 1032 33
= 1031 1593
imp 1594 6
all 1595
imp 1596 6
imp 1597 6
imp 1592 1598
imp 1599 6
= 3 1198
imp 1601 6
all 1602
imp 1603 6
+ 1203 0
= 194 1605
imp 1606 6
all 1607
imp 1608 6
imp 1609 6
imp 1604 1610
imp 1611 6
* 115 177
s 1613
= 12 1614
imp 1615 6
all 1616
imp 1617 6
* 2 1614
+ 1619 10
= 71 1620
imp 1621 6
all 1622
imp 1623 6
imp 1624 6
imp 1618 1625
imp 1626 6
* 115 20
s 1628
= 32 1629
imp 1630 6
all 1631
imp 1632 6
* 2 1629
+ 1634 30
= 117 1635
imp 1636 6
all 1637
imp 1638 6
imp 1639 6
imp 1633 1640
imp 1641 6
= 30 0
= 2 10
imp 1644 6
imp 1643 1645
imp 1646 6
imp 1642 1647
imp 1627 1648
imp 1612 1649
imp 1600 1650
imp 1588 1651
all 1652
all 1653
all 1654
all 1655
all 1656
imp 1584 1657
imp 1542 1658
imp 1485 1659
imp 1431 1660
all 1661
all 1662
all 1663
all 1664
all 1665
all 1666
all 1667
all 1668
all 1669
all 1670
all 1671
all 1672
all 1673
= 3 211
imp 1675 6
all 1676
imp 1677 6
imp 1678 641
all 1679
all 1680
all 1681
= 12 328
imp 1683 6
all 1684
imp 1685 6
* 11 201
s 1687
= 32 1688
imp 1689 6
all 1690
imp 1691 6
* 2 1688
+ 1693 30
= 1031 1694
imp 1695 6
all 1696
imp 1697 6
imp 1698 6
imp 1692 1699
imp 1700 6
v n29
= 12 1702
imp 1703 6
all 1704
imp 1705 6
imp 1706 111
all 1707
all 1708
v n27
s 1710
* 1711 30
s 1712
= 666 1713
imp 1714 6
all 1715
imp 1716 6
* 2 1713
+ 1718 20
= 10 1719
imp 1720 6
all 1721
imp 1722 6
imp 1723 6
imp 1717 1724
imp 1725 6
imp 1726 6
imp 1709 1727
imp 1728 6
imp 1729 6
imp 70 1730
imp 1731 6
imp 1732 6
all 1733
imp 1734 6
imp 1735 6
all 1736
imp 1737 6
imp 1738 880
imp 1739 6
imp 1740 6
all 1741
imp 1742 6
imp 1743 6
all 1744
imp 1745 6
imp 1746 6
all 1747
imp 1748 6
imp 1749 6
all 1750
imp 1751 6
imp 1752 6
all 1753
imp 1754 6
imp 1701 1755
imp 1686 1756
all 1757
all 1758
* 11 377
s 1760
= 32 1761
imp 1762 6
all 1763
imp 1764 6
* 2 1761
+ 1766 30
= 194 1767
imp 1768 6
all 1769
imp 1770 6
imp 1771 6
imp 1765 1772
imp 1773 6
imp 1738 943
imp 1775 6
imp 1776 6
all 1777
imp 1778 6
imp 1779 6
all 1780
imp 1781 6
imp 1782 6
all 1783
imp 1784 6
imp 1785 6
all 1786
imp 1787 6
imp 1788 6
all 1789
imp 1790 6
imp 1774 1791
imp 1686 1792
all 1793
all 1794
v n22
= 12 1796
imp 1797 6
all 1798
imp 1799 6
imp 1800 111
all 1801
all 1802
+ 222 2
* 329 30
s 1805
= 1804 1806
imp 1807 6
all 1808
imp 1809 6
* 2 1806
+ 1811 221
= 10 1812
imp 1813 6
all 1814
imp 1815 6
imp 1816 6
imp 1810 1817
imp 1818 6
imp 1819 6
imp 1803 1820
imp 1821 6
imp 1822 6
imp 70 1823
imp 1824 6
imp 1825 6
all 1826
imp 1827 6
imp 1828 6
all 1829
imp 1830 6
= 1001 211
imp 1832 6
all 1833
imp 1834 6
* 115 331
s 1836
= 12 1837
imp 1838 6
all 1839
imp 1840 6
v n26
* 2 1837
+ 1843 10
= 1842 1844
imp 1845 6
all 1846
imp 1847 6
imp 1848 6
imp 1841 1849
imp 1850 6
imp 1851 1151
imp 1852 6
imp 1853 6
all 1854
imp 1855 6
imp 1856 6
all 1857
imp 1858 6
imp 1859 528
imp 1860 6
imp 1861 6
imp 193 1862
imp 1863 6
imp 1864 6
all 1865
imp 1866 6
imp 1867 6
all 1868
imp 1869 6
imp 1024 1870
all 1871
imp 1872 6
imp 1020 1873
imp 1874 6
imp 1875 6
imp 159 1876
imp 1877 6
imp 1878 6
all 1879
imp 1880 6
imp 1881 6
all 1882
imp 1883 6
* 115 340
s 1885
= 12 1886
imp 1887 6
all 1888
imp 1889 6
v n24
* 2 1886
+ 1892 10
= 1891 1893
imp 1894 6
all 1895
imp 1896 6
imp 1897 6
imp 1890 1898
imp 1899 6
imp 1900 1151
imp 1901 6
imp 1902 6
all 1903
imp 1904 6
imp 1905 6
all 1906
imp 1907 6
imp 1908 528
imp 1909 6
imp 1910 6
imp 193 1911
imp 1912 6
imp 1913 6
all 1914
imp 1915 6
imp 1916 6
all 1917
imp 1918 6
imp 1024 1919
all 1920
imp 1921 6
imp 1196 1922
imp 1923 6
imp 1924 6
imp 159 1925
imp 1926 6
imp 1927 6
all 1928
imp 1929 6
imp 1930 6
all 1931
imp 1932 6
* 10 221
+ 2 1934
= 30 1935
imp 1933 1936
imp 1884 1937
imp 1835 1938
all 1939
all 1940
all 1941
imp 1942 6
imp 1831 1943
imp 1944 6
imp 1945 6
imp 1795 1946
imp 1947 6
imp 1948 6
imp 1759 1949
imp 1950 6
imp 1951 6
imp 1682 1952
imp 1953 6
imp 1954 6
all 1955
imp 1956 6
imp 1957 6
all 1958
imp 1959 6
imp 1960 6
all 1961
imp 1962 6
imp 1963 6
all 1964
imp 1965 6
= 12 194
imp 1967 6
all 1968
imp 1969 6
* 160 377
s 1971
= 12 1972
imp 1973 6
all 1974
imp 1975 6
* 2 1972
+ 1977 10
= 194 1978
imp 1979 6
all 1980
imp 1981 6
imp 1982 6
imp 1976 1983
imp 1984 6
* 160 4
s 1986
= 32 1987
imp 1988 6
all 1989
imp 1990 6
* 2 1987
+ 1992 30
= 566 1993
imp 1994 6
all 1995
imp 1996 6
imp 1997 6
imp 1991 1998
imp 1999 6
imp 2000 1341
imp 2001 6
imp 2002 6
imp 1985 2003
imp 2004 6
imp 2005 6
all 2006
imp 2007 6
imp 2008 6
all 2009
imp 2010 6
imp 664 2011
imp 1970 2012
all 2013
all 2014
= 12 1987
imp 2016 6
all 2017
imp 2018 6
+ 1992 10
= 566 2020
imp 2021 6
all 2022
imp 2023 6
imp 2024 6
imp 2019 2025
imp 2026 6
= 32 1972
imp 2028 6
all 2029
imp 2030 6
+ 1977 30
= 194 2032
imp 2033 6
all 2034
imp 2035 6
imp 2036 6
imp 2031 2037
imp 2038 6
imp 2039 1341
imp 2040 6
imp 2041 6
imp 2027 2042
imp 2043 6
imp 2044 6
all 2045
imp 2046 6
imp 2047 6
all 2048
imp 2049 6
imp 916 2050
imp 1970 2051
all 2052
all 2053
* 11 40
s 2055
= 32 2056
imp 2057 6
all 2058
imp 2059 6
* 2 2056
+ 2061 30
= 13 2062
imp 2063 6
all 2064
imp 2065 6
imp 2066 6
imp 2060 2067
imp 2068 6
* 160 258
s 2070
= 12 2071
imp 2072 6
all 2073
imp 2074 6
* 2 2071
+ 2076 10
= 326 2077
imp 2078 6
all 2079
imp 2080 6
imp 2081 6
imp 2075 2082
imp 2083 6
* 160 177
s 2085
= 32 2086
imp 2087 6
all 2088
imp 2089 6
* 2 2086
+ 2091 30
= 71 2092
imp 2093 6
all 2094
imp 2095 6
imp 2096 6
imp 2090 2097
imp 2098 6
imp 2099 1341
imp 2100 6
imp 2101 6
imp 2084 2102
imp 2103 6
imp 2104 6
all 2105
imp 2106 6
imp 2107 6
all 2108
imp 2109 6
imp 2069 2110
imp 1970 2111
all 2112
all 2113
= 12 2086
imp 2115 6
all 2116
imp 2117 6
+ 2091 10
= 71 2119
imp 2120 6
all 2121
imp 2122 6
imp 2123 6
imp 2118 2124
imp 2125 6
= 32 2071
imp 2127 6
all 2128
imp 2129 6
+ 2076 30
= 326 2131
imp 2132 6
all 2133
imp 2134 6
imp 2135 6
imp 2130 2136
imp 2137 6
imp 2138 1341
imp 2139 6
imp 2140 6
imp 2126 2141
imp 2142 6
imp 2143 6
all 2144
imp 2145 6
imp 2146 6
all 2147
imp 2148 6
imp 91 2149
imp 1970 2150
all 2151
all 2152
= 116 221
imp 2154 6
all 2155
imp 2156 6
= 161 196
imp 2158 6
all 2159
imp 2160 6
+ 202 33
= 201 2162
imp 2163 6
all 2164
imp 2165 6
imp 2166 6
imp 2161 2167
imp 2168 6
= 3 568
imp 2170 6
all 2171
imp 2172 6
+ 573 0
= 377 2174
imp 2175 6
all 2176
imp 2177 6
imp 2178 6
imp 2173 2179
imp 2180 6
* 115 117
s 2182
= 12 2183
imp 2184 6
all 2185
imp 2186 6
* 2 2183
+ 2188 10
= 177 2189
imp 2190 6
all 2191
imp 2192 6
imp 2193 6
imp 2187 2194
imp 2195 6
* 115 13
s 2197
= 32 2198
imp 2199 6
all 2200
imp 2201 6
* 2 2198
+ 2203 30
= 20 2204
imp 2205 6
all 2206
imp 2207 6
imp 2208 6
imp 2202 2209
imp 2210 6
imp 2211 1647
imp 2196 2212
imp 2181 2213
imp 2169 2214
imp 2157 2215
all 2216
all 2217
all 2218
all 2219
all 2220
imp 2221 6
imp 2153 2222
imp 2223 6
imp 2224 6
imp 2114 2225
imp 2226 6
imp 2227 6
imp 2054 2228
imp 2229 6
imp 2230 6
imp 2015 2231
imp 2232 6
imp 2233 6
imp 1966 2234
imp 2235 6
imp 2236 6
all 2237
imp 2238 6
imp 2239 6
all 2240
imp 2241 6
imp 2242 6
all 2243
imp 2244 6
imp 2245 6
all 2246
imp 2247 6
imp 2248 6
all 2249
imp 2250 6
imp 2251 6
all 2252
imp 2253 6
imp 2254 6
all 2255
imp 2256 6
imp 2257 6
all 2258
imp 2259 6
imp 2260 6
all 2261
imp 2262 6
imp 2263 6
all 2264
imp 2265 6
imp 2266 6
all 2267
imp 2268 6
imp 2269 6
all 2270
imp 2271 6
imp 2272 6
all 2273
imp 2274 6
all 2275
imp 1674 2276
imp 1367 2277
imp 1293 2278"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n13
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n6
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n7
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n1
s 30
+ 31 2
v n4
* 1 33
s 34
= 32 35
imp 36 6
all 37
imp 38 6
v n5
* 2 35
+ 41 30
= 40 42
imp 43 6
all 44
imp 45 6
imp 46 6
imp 39 47
imp 48 6
* 30 2
z
= 50 51
s 51
s 53
+ 54 2
* 53 30
s 56
= 55 57
imp 58 6
all 59
imp 60 6
* 2 57
+ 62 53
= 10 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 61 68
imp 69 6
v n10
s 71
= 12 72
imp 73 6
all 74
imp 75 6
* 11 0
s 77
= 32 78
imp 79 6
all 80
imp 81 6
* 2 78
+ 83 30
= 33 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 82 89
imp 90 6
* 11 30
s 92
+ 93 2
s 11
* 95 0
s 96
= 94 97
imp 98 6
all 99
imp 100 6
* 2 97
+ 102 92
= 33 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
imp 91 110
imp 76 111
all 112
all 113
s 40
+ 115 2
v n8
s 117
s 118
* 119 30
s 120
= 116 121
imp 122 6
all 123
imp 124 6
* 2 121
+ 126 40
= 10 127
imp 128 6
all 129
imp 130 6
imp 131 6
imp 125 132
imp 133 6
imp 134 6
imp 114 135
imp 136 6
imp 137 6
imp 70 138
imp 139 6
imp 140 6
all 141
imp 142 6
imp 143 6
all 144
imp 145 6
+ 53 2
= 147 57
imp 148 6
all 149
imp 150 6
+ 62 51
= 10 152
imp 153 6
all 154
imp 155 6
imp 156 6
imp 151 157
imp 158 6
s 33
+ 160 2
* 118 30
s 162
= 161 163
imp 164 6
all 165
imp 166 6
* 2 163
+ 168 33
= 10 169
imp 170 6
all 171
imp 172 6
imp 173 6
imp 167 174
imp 175 6
v n9
= 32 177
imp 178 6
all 179
imp 180 6
= 12 35
imp 182 6
all 183
imp 184 6
+ 41 10
= 40 186
imp 187 6
all 188
imp 189 6
imp 190 6
imp 185 191
imp 192 6
v n16
* 115 194
s 195
= 12 196
imp 197 6
all 198
imp 199 6
v n17
* 2 196
+ 202 10
= 201 203
imp 204 6
all 205
imp 206 6
imp 207 6
imp 200 208
imp 209 6
v n21
= 12 211
imp 212 6
all 213
imp 214 6
imp 215 111
all 216
all 217
s 13
+ 219 2
v n19
s 221
* 222 30
s 223
= 220 224
imp 225 6
all 226
imp 227 6
* 2 224
+ 229 13
= 10 230
imp 231 6
all 232
imp 233 6
imp 234 6
imp 228 235
imp 236 6
imp 237 6
imp 218 238
imp 239 6
imp 240 6
imp 70 241
imp 242 6
imp 243 6
all 244
imp 245 6
imp 246 6
all 247
imp 248 6
s 4
= 12 250
imp 251 6
all 252
imp 253 6
imp 254 111
all 255
all 256
v n11
s 258
s 259
* 260 30
s 261
= 116 262
imp 263 6
all 264
imp 265 6
* 2 262
+ 267 40
= 10 268
imp 269 6
all 270
imp 271 6
imp 272 6
imp 266 273
imp 274 6
imp 275 6
imp 257 276
imp 277 6
imp 278 6
imp 70 279
imp 280 6
imp 281 6
all 282
imp 283 6
imp 284 6
all 285
imp 286 6
= 10 51
= 30 51
imp 288 289
= 147 0
imp 291 6
all 292
imp 293 6
= 32 33
imp 295 6
all 296
imp 297 6
* 0 10
+ 299 2
= 300 33
imp 301 6
imp 298 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 294 307
imp 308 6
imp 290 309
imp 310 6
s 201
s 312
+ 313 2
= 314 177
imp 315 6
all 316
imp 317 6
= 2 51
imp 318 319
+ 177 2
= 321 312
imp 322 6
all 323
imp 324 6
v n12
+ 326 0
v n20
s 328
= 327 329
v n25
s 331
= 12 332
imp 333 6
all 334
imp 335 6
imp 336 111
all 337
all 338
v n23
s 340
s 341
* 342 30
s 343
= 116 344
imp 345 6
all 346
imp 347 6
* 2 344
+ 349 40
= 10 350
imp 351 6
all 352
imp 353 6
imp 354 6
imp 348 355
imp 356 6
imp 357 6
imp 339 358
imp 359 6
imp 360 6
imp 70 361
imp 362 6
imp 363 6
all 364
imp 365 6
imp 366 6
all 367
imp 368 6
= 12 201
imp 370 6
all 371
imp 372 6
imp 373 111
all 374
all 375
v n15
s 377
* 378 30
s 379
= 161 380
imp 381 6
all 382
imp 383 6
* 2 380
+ 385 33
= 10 386
imp 387 6
all 388
imp 389 6
imp 390 6
imp 384 391
imp 392 6
imp 393 6
imp 376 394
imp 395 6
imp 396 6
imp 70 397
imp 398 6
imp 399 6
all 400
imp 401 6
imp 402 6
all 403
imp 404 6
= 12 117
imp 406 6
all 407
imp 408 6
imp 409 111
all 410
all 411
* 219 30
s 413
= 3 414
imp 415 6
all 416
imp 417 6
* 2 414
+ 419 0
= 10 420
imp 421 6
all 422
imp 423 6
imp 424 6
imp 418 425
imp 426 6
imp 427 6
imp 412 428
imp 429 6
imp 430 6
imp 70 431
imp 432 6
imp 433 6
all 434
imp 435 6
imp 436 6
all 437
imp 438 6
* 50 33
= 440 10
imp 441 6
imp 439 442
imp 443 6
imp 444 6
imp 405 445
imp 446 6
imp 447 6
imp 369 448
imp 449 6
imp 450 6
imp 330 451
imp 452 6
imp 453 6
all 454
imp 455 6
imp 456 6
all 457
imp 458 6
imp 459 6
all 460
imp 461 6
imp 462 6
all 463
imp 464 6
imp 325 465
imp 466 6
imp 320 467
imp 468 6
= 33 50
imp 470 6
imp 469 471
imp 472 6
imp 473 6
imp 311 474
imp 475 6
imp 476 6
imp 287 477
imp 478 6
imp 479 6
imp 249 480
imp 481 6
imp 482 6
all 483
imp 484 6
imp 485 6
all 486
imp 487 6
imp 488 6
all 489
imp 490 6
imp 491 6
all 492
imp 493 6
* 2 30
= 10 495
imp 496 6
imp 494 497
imp 498 6
imp 499 6
imp 210 500
imp 501 6
imp 502 6
all 503
imp 504 6
imp 505 6
all 506
imp 507 6
+ 10 30
s 509
+ 510 2
s 1
* 512 33
s 513
= 511 514
imp 515 6
all 516
imp 517 6
* 2 514
+ 519 509
= 40 520
imp 521 6
all 522
imp 523 6
imp 524 6
imp 518 525
imp 526 6
imp 527 6
imp 508 528
imp 529 6
imp 530 6
imp 193 531
imp 532 6
imp 533 6
all 534
imp 535 6
imp 536 6
all 537
imp 538 6
imp 181 539
all 540
imp 541 6
imp 176 542
imp 543 6
imp 544 6
imp 159 545
imp 546 6
imp 547 6
all 548
imp 549 6
imp 550 6
all 551
imp 552 6
= 3 163
imp 554 6
all 555
imp 556 6
+ 168 0
= 10 558
imp 559 6
all 560
imp 561 6
imp 562 6
imp 557 563
imp 564 6
v n14
* 115 566
s 567
= 12 568
imp 569 6
all 570
imp 571 6
* 2 568
+ 573 10
= 377 574
imp 575 6
all 576
imp 577 6
imp 578 6
imp 572 579
imp 580 6
imp 581 500
imp 582 6
imp 583 6
all 584
imp 585 6
imp 586 6
all 587
imp 588 6
imp 589 528
imp 590 6
imp 591 6
imp 193 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 6
all 598
imp 599 6
imp 181 600
all 601
imp 602 6
imp 565 603
imp 604 6
imp 605 6
imp 159 606
imp 607 6
imp 608 6
all 609
imp 610 6
imp 611 6
all 612
imp 613 6
+ 33 30
+ 10 2
+ 0 616
= 615 617
imp 618 6
imp 614 619
imp 620 6
imp 621 6
imp 553 622
imp 623 6
imp 624 6
imp 146 625
imp 626 6
imp 627 6
all 628
imp 629 6
imp 630 6
all 631
imp 632 6
imp 633 6
all 634
imp 635 6
imp 636 6
imp 52 637
imp 638 6
imp 49 639
imp 29 640
imp 9 641
all 642
all 643
all 644
= 12 326
imp 646 6
all 647
imp 648 6
* 11 177
s 650
= 32 651
imp 652 6
all 653
imp 654 6
* 2 651
+ 656 30
= 71 657
imp 658 6
all 659
imp 660 6
imp 661 6
imp 655 662
imp 663 6
s 20
+ 665 2
= 666 224
imp 667 6
all 668
imp 669 6
+ 229 20
= 10 671
imp 672 6
all 673
imp 674 6
imp 675 6
imp 670 676
imp 677 6
imp 678 6
imp 218 679
imp 680 6
imp 681 6
imp 70 682
imp 683 6
imp 684 6
all 685
imp 686 6
imp 687 6
all 688
imp 689 6
= 12 259
imp 691 6
all 692
imp 693 6
imp 694 111
all 695
all 696
s 177
s 698
* 699 30
s 700
= 220 701
imp 702 6
all 703
imp 704 6
* 2 701
+ 706 13
= 10 707
imp 708 6
all 709
imp 710 6
imp 711 6
imp 705 712
imp 713 6
imp 714 6
imp 697 715
imp 716 6
imp 717 6
imp 70 718
imp 719 6
imp 720 6
all 721
imp 722 6
imp 723 6
all 724
imp 725 6
= 0 51
imp 727 288
= 147 33
imp 729 6
all 730
imp 731 6
= 32 40
imp 733 6
all 734
imp 735 6
* 33 0
+ 737 2
= 738 40
imp 739 6
imp 736 740
imp 741 6
imp 742 6
all 743
imp 744 6
imp 732 745
imp 746 6
imp 728 747
imp 748 6
= 666 20
imp 750 6
all 751
imp 752 6
imp 753 289
+ 20 2
= 755 20
imp 756 6
all 757
imp 758 6
+ 71 0
= 760 71
= 12 377
imp 762 6
all 763
imp 764 6
imp 765 111
all 766
all 767
* 250 30
s 769
= 116 770
imp 771 6
all 772
imp 773 6
* 2 770
+ 775 40
= 10 776
imp 777 6
all 778
imp 779 6
imp 780 6
imp 774 781
imp 782 6
imp 783 6
imp 768 784
imp 785 6
imp 786 6
imp 70 787
imp 788 6
imp 789 6
all 790
imp 791 6
imp 792 6
all 793
imp 794 6
= 161 770
imp 796 6
all 797
imp 798 6
+ 775 33
= 10 800
imp 801 6
all 802
imp 803 6
imp 804 6
imp 799 805
imp 806 6
imp 807 6
imp 768 808
imp 809 6
imp 810 6
imp 70 811
imp 812 6
imp 813 6
all 814
imp 815 6
imp 816 6
all 817
imp 818 6
* 50 40
= 820 10
imp 821 6
imp 439 822
imp 823 6
imp 824 6
imp 819 825
imp 826 6
imp 827 6
imp 795 828
imp 829 6
imp 830 6
imp 761 831
imp 832 6
imp 833 6
all 834
imp 835 6
imp 836 6
all 837
imp 838 6
imp 839 6
all 840
imp 841 6
imp 842 6
all 843
imp 844 6
imp 759 845
imp 846 6
imp 754 847
imp 848 6
* 665 71
s 850
= 32 851
imp 852 6
all 853
imp 854 6
* 2 851
+ 856 30
= 258 857
imp 858 6
all 859
imp 860 6
imp 861 6
imp 855 862
imp 863 6
* 10 30
* 865 2
= 40 866
imp 867 6
imp 864 868
imp 869 6
imp 870 6
imp 849 871
imp 872 6
imp 873 6
imp 749 874
imp 875 6
imp 876 6
imp 726 877
imp 878 6
imp 879 6
imp 690 880
imp 881 6
imp 882 6
all 883
imp 884 6
imp 885 6
all 886
imp 887 6
imp 888 6
all 889
imp 890 6
imp 891 6
all 892
imp 893 6
imp 894 6
all 895
imp 896 6
imp 664 897
imp 649 898
all 899
all 900
* 11 20
s 902
= 32 903
imp 904 6
all 905
imp 906 6
* 2 903
+ 908 30
= 117 909
imp 910 6
all 911
imp 912 6
imp 913 6
imp 907 914
imp 915 6
* 665 117
s 917
= 32 918
imp 919 6
all 920
imp 921 6
* 2 918
+ 923 30
= 177 924
imp 925 6
all 926
imp 927 6
imp 928 6
imp 922 929
imp 930 6
imp 931 868
imp 932 6
imp 933 6
imp 849 934
imp 935 6
imp 936 6
imp 749 937
imp 938 6
imp 939 6
imp 726 940
imp 941 6
imp 942 6
imp 690 943
imp 944 6
imp 945 6
all 946
imp 947 6
imp 948 6
all 949
imp 950 6
imp 951 6
all 952
imp 953 6
imp 954 6
all 955
imp 956 6
imp 957 6
all 958
imp 959 6
imp 916 960
imp 649 961
all 962
all 963
= 12 566
imp 965 6
all 966
imp 967 6
imp 968 111
all 969
all 970
+ 259 2
s 326
* 973 30
s 974
= 972 975
imp 976 6
all 977
imp 978 6
* 2 975
+ 980 258
= 10 981
imp 982 6
all 983
imp 984 6
imp 985 6
imp 979 986
imp 987 6
imp 988 6
imp 971 989
imp 990 6
imp 991 6
imp 70 992
imp 993 6
imp 994 6
all 995
imp 996 6
imp 997 6
all 998
imp 999 6
+ 0 2
= 1001 4
imp 1002 6
all 1003
imp 1004 6
* 115 30
s 1006
= 161 1007
imp 1008 6
all 1009
imp 1010 6
* 2 1007
+ 1012 33
= 10 1013
imp 1014 6
all 1015
imp 1016 6
imp 1017 6
imp 1011 1018
imp 1019 6
= 32 13
imp 1021 6
all 1022
imp 1023 6
* 115 201
s 1025
= 12 1026
imp 1027 6
all 1028
imp 1029 6
v n18
* 2 1026
+ 1032 10
= 1031 1033
imp 1034 6
all 1035
imp 1036 6
imp 1037 6
imp 1030 1038
imp 1039 6
+ 72 2
= 1041 40
imp 1042 6
all 1043
imp 1044 6
imp 1045 319
+ 40 2
= 1047 71
imp 1048 6
all 1049
imp 1050 6
+ 117 0
= 1052 4
= 12 1031
imp 1054 6
all 1055
imp 1056 6
imp 1057 111
all 1058
all 1059
s 194
* 1061 30
s 1062
= 116 1063
imp 1064 6
all 1065
imp 1066 6
* 2 1063
+ 1068 40
= 10 1069
imp 1070 6
all 1071
imp 1072 6
imp 1073 6
imp 1067 1074
imp 1075 6
imp 1076 6
imp 1060 1077
imp 1078 6
imp 1079 6
imp 70 1080
imp 1081 6
imp 1082 6
all 1083
imp 1084 6
imp 1085 6
all 1086
imp 1087 6
= 12 4
imp 1089 6
all 1090
imp 1091 6
imp 1092 111
all 1093
all 1094
* 259 30
s 1096
= 161 1097
imp 1098 6
all 1099
imp 1100 6
* 2 1097
+ 1102 33
= 10 1103
imp 1104 6
all 1105
imp 1106 6
imp 1107 6
imp 1101 1108
imp 1109 6
imp 1110 6
imp 1095 1111
imp 1112 6
imp 1113 6
imp 70 1114
imp 1115 6
imp 1116 6
all 1117
imp 1118 6
imp 1119 6
all 1120
imp 1121 6
imp 1122 445
imp 1123 6
imp 1124 6
imp 1088 1125
imp 1126 6
imp 1127 6
imp 1053 1128
imp 1129 6
imp 1130 6
all 1131
imp 1132 6
imp 1133 6
all 1134
imp 1135 6
imp 1136 6
all 1137
imp 1138 6
imp 1139 6
all 1140
imp 1141 6
imp 1051 1142
imp 1143 6
imp 1046 1144
imp 1145 6
= 10 50
imp 1147 6
imp 1146 1148
imp 1149 6
imp 1150 6
imp 1040 1151
imp 1152 6
imp 1153 6
all 1154
imp 1155 6
imp 1156 6
all 1157
imp 1158 6
imp 1159 528
imp 1160 6
imp 1161 6
imp 193 1162
imp 1163 6
imp 1164 6
all 1165
imp 1166 6
imp 1167 6
all 1168
imp 1169 6
imp 1024 1170
all 1171
imp 1172 6
imp 1020 1173
imp 1174 6
imp 1175 6
imp 159 1176
imp 1177 6
imp 1178 6
all 1179
imp 1180 6
imp 1181 6
all 1182
imp 1183 6
= 3 1007
imp 1185 6
all 1186
imp 1187 6
+ 1012 0
= 10 1189
imp 1190 6
all 1191
imp 1192 6
imp 1193 6
imp 1188 1194
imp 1195 6
* 115 377
s 1197
= 12 1198
imp 1199 6
all 1200
imp 1201 6
* 2 1198
+ 1203 10
= 194 1204
imp 1205 6
all 1206
imp 1207 6
imp 1208 6
imp 1202 1209
imp 1210 6
imp 1211 1151
imp 1212 6
imp 1213 6
all 1214
imp 1215 6
imp 1216 6
all 1217
imp 1218 6
imp 1219 528
imp 1220 6
imp 1221 6
imp 193 1222
imp 1223 6
imp 1224 6
all 1225
imp 1226 6
imp 1227 6
all 1228
imp 1229 6
imp 1024 1230
all 1231
imp 1232 6
imp 1196 1233
imp 1234 6
imp 1235 6
imp 159 1236
imp 1237 6
imp 1238 6
all 1239
imp 1240 6
imp 1241 6
all 1242
imp 1243 6
* 10 258
+ 2 1245
= 30 1246
imp 1244 1247
imp 1184 1248
imp 1005 1249
all 1250
all 1251
all 1252
imp 1253 6
imp 1000 1254
imp 1255 6
imp 1256 6
imp 964 1257
imp 1258 6
imp 1259 6
imp 901 1260
imp 1261 6
imp 1262 6
imp 645 1263
imp 1264 6
imp 1265 6
all 1266
imp 1267 6
imp 1268 6
all 1269
imp 1270 6
imp 1271 6
all 1272
imp 1273 6
imp 1274 6
all 1275
imp 1276 6
imp 1277 6
all 1278
imp 1279 6
imp 1280 6
all 1281
imp 1282 6
imp 1283 6
all 1284
imp 1285 6
imp 1286 6
all 1287
imp 1288 6
imp 1289 6
all 1290
imp 1291 6
all 1292
imp 1293 1293
= 12 40
imp 1295 6
all 1296
imp 1297 6
* 160 71
s 1299
= 12 1300
imp 1301 6
all 1302
imp 1303 6
* 2 1300
+ 1305 10
= 258 1306
imp 1307 6
all 1308
imp 1309 6
imp 1310 6
imp 1304 1311
imp 1312 6
* 160 117
s 1314
= 32 1315
imp 1316 6
all 1317
imp 1318 6
* 2 1315
+ 1320 30
= 177 1321
imp 1322 6
all 1323
imp 1324 6
imp 1325 6
imp 1319 1326
imp 1327 6
+ 2 2
= 33 1329
imp 1330 6
all 1331
imp 1332 6
= 10 30
imp 1333 1334
imp 1333 6
= 10 2
imp 1336 1337
imp 1338 6
imp 1335 1339
imp 1340 6
imp 1341 6
imp 1328 1342
imp 1343 6
imp 1344 6
imp 1313 1345
imp 1346 6
imp 1347 6
all 1348
imp 1349 6
imp 1350 6
all 1351
imp 1352 6
imp 91 1353
imp 1298 1354
all 1355
all 1356
imp 1357 6
all 1358
imp 1359 6
imp 1360 6
all 1361
imp 1362 6
all 1363
all 1364
all 1365
all 1366
all 1367
imp 1368 1368
= 12 0
imp 1370 6
all 1371
imp 1372 6
* 11 71
s 1374
= 32 1375
imp 1376 6
all 1377
imp 1378 6
* 2 1375
+ 1380 30
= 258 1381
imp 1382 6
all 1383
imp 1384 6
imp 1385 6
imp 1379 1386
imp 1387 6
* 160 194
s 1389
= 12 1390
imp 1391 6
all 1392
imp 1393 6
* 2 1390
+ 1395 10
= 201 1396
imp 1397 6
all 1398
imp 1399 6
imp 1400 6
imp 1394 1401
imp 1402 6
* 160 566
s 1404
= 32 1405
imp 1406 6
all 1407
imp 1408 6
* 2 1405
+ 1410 30
= 377 1411
imp 1412 6
all 1413
imp 1414 6
imp 1415 6
imp 1409 1416
imp 1417 6
imp 1418 1342
imp 1419 6
imp 1420 6
imp 1403 1421
imp 1422 6
imp 1423 6
all 1424
imp 1425 6
imp 1426 6
all 1427
imp 1428 6
imp 1388 1429
imp 1373 1430
all 1431
all 1432
* 11 117
s 1434
= 32 1435
imp 1436 6
all 1437
imp 1438 6
* 2 1435
+ 1440 30
= 177 1441
imp 1442 6
all 1443
imp 1444 6
imp 1445 6
imp 1439 1446
imp 1447 6
= 12 1405
imp 1449 6
all 1450
imp 1451 6
+ 1410 10
= 377 1453
imp 1454 6
all 1455
imp 1456 6
imp 1457 6
imp 1452 1458
imp 1459 6
= 32 1390
imp 1461 6
all 1462
imp 1463 6
+ 1395 30
= 201 1465
imp 1466 6
all 1467
imp 1468 6
imp 1469 6
imp 1464 1470
imp 1471 6
imp 1472 1342
imp 1473 6
imp 1474 6
imp 1460 1475
imp 1476 6
imp 1477 6
all 1478
imp 1479 6
imp 1480 6
all 1481
imp 1482 6
imp 1448 1483
imp 1373 1484
all 1485
all 1486
* 11 13
s 1488
= 32 1489
imp 1490 6
all 1491
imp 1492 6
* 2 1489
+ 1494 30
= 20 1495
imp 1496 6
all 1497
imp 1498 6
imp 1499 6
imp 1493 1500
imp 1501 6
* 160 326
s 1503
= 12 1504
imp 1505 6
all 1506
imp 1507 6
* 2 1504
+ 1509 10
= 4 1510
imp 1511 6
all 1512
imp 1513 6
imp 1514 6
imp 1508 1515
imp 1516 6
= 32 1300
imp 1518 6
all 1519
imp 1520 6
+ 1305 30
= 258 1522
imp 1523 6
all 1524
imp 1525 6
imp 1526 6
imp 1521 1527
imp 1528 6
imp 1529 1342
imp 1530 6
imp 1531 6
imp 1517 1532
imp 1533 6
imp 1534 6
all 1535
imp 1536 6
imp 1537 6
all 1538
imp 1539 6
imp 1502 1540
imp 1373 1541
all 1542
all 1543
* 11 33
s 1545
= 32 1546
imp 1547 6
all 1548
imp 1549 6
* 2 1546
+ 1551 30
= 40 1552
imp 1553 6
all 1554
imp 1555 6
imp 1556 6
imp 1550 1557
imp 1558 6
= 32 1504
imp 1560 6
all 1561
imp 1562 6
+ 1509 30
= 4 1564
imp 1565 6
all 1566
imp 1567 6
imp 1568 6
imp 1563 1569
imp 1570 6
imp 1571 1342
imp 1572 6
imp 1573 6
imp 1313 1574
imp 1575 6
imp 1576 6
all 1577
imp 1578 6
imp 1579 6
all 1580
imp 1581 6
imp 1559 1582
imp 1373 1583
all 1584
all 1585
= 116 13
imp 1587 6
all 1588
imp 1589 6
= 161 1026
imp 1591 6
all 1592
imp 1593 6
+ 1032 33
= 1031 1595
imp 1596 6
all 1597
imp 1598 6
imp 1599 6
imp 1594 1600
imp 1601 6
= 3 1198
imp 1603 6
all 1604
imp 1605 6
+ 1203 0
= 194 1607
imp 1608 6
all 1609
imp 1610 6
imp 1611 6
imp 1606 1612
imp 1613 6
* 115 177
s 1615
= 12 1616
imp 1617 6
all 1618
imp 1619 6
* 2 1616
+ 1621 10
= 71 1622
imp 1623 6
all 1624
imp 1625 6
imp 1626 6
imp 1620 1627
imp 1628 6
* 115 20
s 1630
= 32 1631
imp 1632 6
all 1633
imp 1634 6
* 2 1631
+ 1636 30
= 117 1637
imp 1638 6
all 1639
imp 1640 6
imp 1641 6
imp 1635 1642
imp 1643 6
= 30 0
= 2 10
imp 1646 6
imp 1645 1647
imp 1648 6
imp 1644 1649
imp 1629 1650
imp 1614 1651
imp 1602 1652
imp 1590 1653
all 1654
all 1655
all 1656
all 1657
all 1658
imp 1586 1659
imp 1544 1660
imp 1487 1661
imp 1433 1662
all 1663
all 1664
all 1665
all 1666
all 1667
all 1668
all 1669
all 1670
all 1671
all 1672
all 1673
all 1674
all 1675
imp 1676 1676
hyp
mp 1293 1678 1678
spec 1292 2 1679
v n22
= 3 1681
imp 1682 6
all 1683
imp 1684 6
imp 1685 641
all 1686
all 1687
all 1688
* 11 201
s 1690
= 32 1691
imp 1692 6
all 1693
imp 1694 6
* 2 1691
+ 1696 30
= 1031 1697
imp 1698 6
all 1699
imp 1700 6
imp 1701 6
imp 1695 1702
imp 1703 6
v n30
= 12 1705
imp 1706 6
all 1707
imp 1708 6
imp 1709 111
all 1710
all 1711
v n28
s 1713
* 1714 30
s 1715
= 666 1716
imp 1717 6
all 1718
imp 1719 6
* 2 1716
+ 1721 20
= 10 1722
imp 1723 6
all 1724
imp 1725 6
imp 1726 6
imp 1720 1727
imp 1728 6
imp 1729 6
imp 1712 1730
imp 1731 6
imp 1732 6
imp 70 1733
imp 1734 6
imp 1735 6
all 1736
imp 1737 6
imp 1738 6
all 1739
imp 1740 6
imp 1741 880
imp 1742 6
imp 1743 6
all 1744
imp 1745 6
imp 1746 6
all 1747
imp 1748 6
imp 1749 6
all 1750
imp 1751 6
imp 1752 6
all 1753
imp 1754 6
imp 1755 6
all 1756
imp 1757 6
imp 1704 1758
imp 215 1759
all 1760
all 1761
* 11 377
s 1763
= 32 1764
imp 1765 6
all 1766
imp 1767 6
* 2 1764
+ 1769 30
= 194 1770
imp 1771 6
all 1772
imp 1773 6
imp 1774 6
imp 1768 1775
imp 1776 6
imp 1741 943
imp 1778 6
imp 1779 6
all 1780
imp 1781 6
imp 1782 6
all 1783
imp 1784 6
imp 1785 6
all 1786
imp 1787 6
imp 1788 6
all 1789
imp 1790 6
imp 1791 6
all 1792
imp 1793 6
imp 1777 1794
imp 215 1795
all 1796
all 1797
= 12 340
imp 1799 6
all 1800
imp 1801 6
imp 1802 111
all 1803
all 1804
+ 222 2
s 211
* 1807 30
s 1808
= 1806 1809
imp 1810 6
all 1811
imp 1812 6
* 2 1809
+ 1814 221
= 10 1815
imp 1816 6
all 1817
imp 1818 6
imp 1819 6
imp 1813 1820
imp 1821 6
imp 1822 6
imp 1805 1823
imp 1824 6
imp 1825 6
imp 70 1826
imp 1827 6
imp 1828 6
all 1829
imp 1830 6
imp 1831 6
all 1832
imp 1833 6
= 1001 1681
imp 1835 6
all 1836
imp 1837 6
* 115 331
s 1839
= 12 1840
imp 1841 6
all 1842
imp 1843 6
v n26
* 2 1840
+ 1846 10
= 1845 1847
imp 1848 6
all 1849
imp 1850 6
imp 1851 6
imp 1844 1852
imp 1853 6
imp 1854 1151
imp 1855 6
imp 1856 6
all 1857
imp 1858 6
imp 1859 6
all 1860
imp 1861 6
imp 1862 528
imp 1863 6
imp 1864 6
imp 193 1865
imp 1866 6
imp 1867 6
all 1868
imp 1869 6
imp 1870 6
all 1871
imp 1872 6
imp 1024 1873
all 1874
imp 1875 6
imp 1020 1876
imp 1877 6
imp 1878 6
imp 159 1879
imp 1880 6
imp 1881 6
all 1882
imp 1883 6
imp 1884 6
all 1885
imp 1886 6
* 115 340
s 1888
= 12 1889
imp 1890 6
all 1891
imp 1892 6
v n24
* 2 1889
+ 1895 10
= 1894 1896
imp 1897 6
all 1898
imp 1899 6
imp 1900 6
imp 1893 1901
imp 1902 6
imp 1903 1151
imp 1904 6
imp 1905 6
all 1906
imp 1907 6
imp 1908 6
all 1909
imp 1910 6
imp 1911 528
imp 1912 6
imp 1913 6
imp 193 1914
imp 1915 6
imp 1916 6
all 1917
imp 1918 6
imp 1919 6
all 1920
imp 1921 6
imp 1024 1922
all 1923
imp 1924 6
imp 1196 1925
imp 1926 6
imp 1927 6
imp 159 1928
imp 1929 6
imp 1930 6
all 1931
imp 1932 6
imp 1933 6
all 1934
imp 1935 6
* 10 221
+ 2 1937
= 30 1938
imp 1936 1939
imp 1887 1940
imp 1838 1941
all 1942
all 1943
all 1944
imp 1945 6
imp 1834 1946
imp 1947 6
imp 1948 6
imp 1798 1949
imp 1950 6
imp 1951 6
imp 1762 1952
imp 1953 6
imp 1954 6
imp 1689 1955
imp 1956 6
imp 1957 6
all 1958
imp 1959 6
imp 1960 6
all 1961
imp 1962 6
imp 1963 6
all 1964
imp 1965 6
imp 1966 6
all 1967
imp 1968 6
* 160 377
s 1970
= 12 1971
imp 1972 6
all 1973
imp 1974 6
* 2 1971
+ 1976 10
= 194 1977
imp 1978 6
all 1979
imp 1980 6
imp 1981 6
imp 1975 1982
imp 1983 6
* 160 4
s 1985
= 32 1986
imp 1987 6
all 1988
imp 1989 6
* 2 1986
+ 1991 30
= 566 1992
imp 1993 6
all 1994
imp 1995 6
imp 1996 6
imp 1990 1997
imp 1998 6
imp 1999 1342
imp 2000 6
imp 2001 6
imp 1984 2002
imp 2003 6
imp 2004 6
all 2005
imp 2006 6
imp 2007 6
all 2008
imp 2009 6
imp 664 2010
imp 373 2011
all 2012
all 2013
= 12 1986
imp 2015 6
all 2016
imp 2017 6
+ 1991 10
= 566 2019
imp 2020 6
all 2021
imp 2022 6
imp 2023 6
imp 2018 2024
imp 2025 6
= 32 1971
imp 2027 6
all 2028
imp 2029 6
+ 1976 30
= 194 2031
imp 2032 6
all 2033
imp 2034 6
imp 2035 6
imp 2030 2036
imp 2037 6
imp 2038 1342
imp 2039 6
imp 2040 6
imp 2026 2041
imp 2042 6
imp 2043 6
all 2044
imp 2045 6
imp 2046 6
all 2047
imp 2048 6
imp 916 2049
imp 373 2050
all 2051
all 2052
* 11 40
s 2054
= 32 2055
imp 2056 6
all 2057
imp 2058 6
* 2 2055
+ 2060 30
= 13 2061
imp 2062 6
all 2063
imp 2064 6
imp 2065 6
imp 2059 2066
imp 2067 6
* 160 258
s 2069
= 12 2070
imp 2071 6
all 2072
imp 2073 6
* 2 2070
+ 2075 10
= 326 2076
imp 2077 6
all 2078
imp 2079 6
imp 2080 6
imp 2074 2081
imp 2082 6
* 160 177
s 2084
= 32 2085
imp 2086 6
all 2087
imp 2088 6
* 2 2085
+ 2090 30
= 71 2091
imp 2092 6
all 2093
imp 2094 6
imp 2095 6
imp 2089 2096
imp 2097 6
imp 2098 1342
imp 2099 6
imp 2100 6
imp 2083 2101
imp 2102 6
imp 2103 6
all 2104
imp 2105 6
imp 2106 6
all 2107
imp 2108 6
imp 2068 2109
imp 373 2110
all 2111
all 2112
= 12 2085
imp 2114 6
all 2115
imp 2116 6
+ 2090 10
= 71 2118
imp 2119 6
all 2120
imp 2121 6
imp 2122 6
imp 2117 2123
imp 2124 6
= 32 2070
imp 2126 6
all 2127
imp 2128 6
+ 2075 30
= 326 2130
imp 2131 6
all 2132
imp 2133 6
imp 2134 6
imp 2129 2135
imp 2136 6
imp 2137 1342
imp 2138 6
imp 2139 6
imp 2125 2140
imp 2141 6
imp 2142 6
all 2143
imp 2144 6
imp 2145 6
all 2146
imp 2147 6
imp 91 2148
imp 373 2149
all 2150
all 2151
= 116 328
imp 2153 6
all 2154
imp 2155 6
= 161 196
imp 2157 6
all 2158
imp 2159 6
+ 202 33
= 201 2161
imp 2162 6
all 2163
imp 2164 6
imp 2165 6
imp 2160 2166
imp 2167 6
= 3 568
imp 2169 6
all 2170
imp 2171 6
+ 573 0
= 377 2173
imp 2174 6
all 2175
imp 2176 6
imp 2177 6
imp 2172 2178
imp 2179 6
* 115 117
s 2181
= 12 2182
imp 2183 6
all 2184
imp 2185 6
* 2 2182
+ 2187 10
= 177 2188
imp 2189 6
all 2190
imp 2191 6
imp 2192 6
imp 2186 2193
imp 2194 6
* 115 13
s 2196
= 32 2197
imp 2198 6
all 2199
imp 2200 6
* 2 2197
+ 2202 30
= 20 2203
imp 2204 6
all 2205
imp 2206 6
imp 2207 6
imp 2201 2208
imp 2209 6
imp 2210 1649
imp 2195 2211
imp 2180 2212
imp 2168 2213
imp 2156 2214
all 2215
all 2216
all 2217
all 2218
all 2219
imp 2220 6
imp 2152 2221
imp 2222 6
imp 2223 6
imp 2113 2224
imp 2225 6
imp 2226 6
imp 2053 2227
imp 2228 6
imp 2229 6
imp 2014 2230
imp 2231 6
imp 2232 6
imp 1969 2233
imp 2234 6
imp 2235 6
all 2236
imp 2237 6
imp 2238 6
all 2239
imp 2240 6
imp 2241 6
all 2242
imp 2243 6
imp 2244 6
all 2245
imp 2246 6
imp 2247 6
all 2248
imp 2249 6
imp 2250 6
all 2251
imp 2252 6
imp 2253 6
all 2254
imp 2255 6
imp 2256 6
all 2257
imp 2258 6
imp 2259 6
all 2260
imp 2261 6
imp 2262 6
all 2263
imp 2264 6
imp 2265 6
all 2266
imp 2267 6
imp 2268 6
all 2269
imp 2270 6
imp 2271 6
all 2272
imp 2273 6
= 3 340
imp 2275 6
all 2276
imp 2277 6
imp 2278 641
all 2279
all 2280
all 2281
= 12 1681
imp 2283 6
all 2284
imp 2285 6
v n31
= 12 2287
imp 2288 6
all 2289
imp 2290 6
imp 2291 111
all 2292
all 2293
v n29
s 2295
* 2296 30
s 2297
= 666 2298
imp 2299 6
all 2300
imp 2301 6
* 2 2298
+ 2303 20
= 10 2304
imp 2305 6
all 2306
imp 2307 6
imp 2308 6
imp 2302 2309
imp 2310 6
imp 2311 6
imp 2294 2312
imp 2313 6
imp 2314 6
imp 70 2315
imp 2316 6
imp 2317 6
all 2318
imp 2319 6
imp 2320 6
all 2321
imp 2322 6
imp 2323 880
imp 2324 6
imp 2325 6
all 2326
imp 2327 6
imp 2328 6
all 2329
imp 2330 6
imp 2331 6
all 2332
imp 2333 6
imp 2334 6
all 2335
imp 2336 6
imp 2337 6
all 2338
imp 2339 6
imp 1704 2340
imp 2286 2341
all 2342
all 2343
imp 2323 943
imp 2345 6
imp 2346 6
all 2347
imp 2348 6
imp 2349 6
all 2350
imp 2351 6
imp 2352 6
all 2353
imp 2354 6
imp 2355 6
all 2356
imp 2357 6
imp 2358 6
all 2359
imp 2360 6
imp 1777 2361
imp 2286 2362
all 2363
all 2364
= 12 1894
imp 2366 6
all 2367
imp 2368 6
imp 2369 111
all 2370
all 2371
s 1681
* 2373 30
s 2374
= 1806 2375
imp 2376 6
all 2377
imp 2378 6
* 2 2375
+ 2380 221
= 10 2381
imp 2382 6
all 2383
imp 2384 6
imp 2385 6
imp 2379 2386
imp 2387 6
imp 2388 6
imp 2372 2389
imp 2390 6
imp 2391 6
imp 70 2392
imp 2393 6
imp 2394 6
all 2395
imp 2396 6
imp 2397 6
all 2398
imp 2399 6
= 1001 340
imp 2401 6
all 2402
imp 2403 6
imp 2404 1941
all 2405
all 2406
all 2407
imp 2408 6
imp 2400 2409
imp 2410 6
imp 2411 6
imp 2365 2412
imp 2413 6
imp 2414 6
imp 2344 2415
imp 2416 6
imp 2417 6
imp 2282 2418
imp 2419 6
imp 2420 6
all 2421
imp 2422 6
imp 2423 6
all 2424
imp 2425 6
imp 2426 6
all 2427
imp 2428 6
imp 2429 6
all 2430
imp 2431 6
imp 1057 2011
all 2433
all 2434
imp 1057 2050
all 2436
all 2437
imp 1057 2110
all 2439
all 2440
imp 1057 2149
all 2442
all 2443
= 116 211
imp 2445 6
all 2446
imp 2447 6
imp 2448 2214
all 2449
all 2450
all 2451
all 2452
all 2453
imp 2454 6
imp 2444 2455
imp 2456 6
imp 2457 6
imp 2441 2458
imp 2459 6
imp 2460 6
imp 2438 2461
imp 2462 6
imp 2463 6
imp 2435 2464
imp 2465 6
imp 2466 6
imp 2432 2467
imp 2468 6
imp 2469 6
all 2470
imp 2471 6
imp 2472 6
all 2473
imp 2474 6
imp 2475 6
all 2476
imp 2477 6
imp 2478 6
all 2479
imp 2480 6
imp 2481 6
all 2482
imp 2483 6
imp 2484 6
all 2485
imp 2486 6
imp 2487 6
all 2488
imp 2489 6
imp 2490 6
all 2491
imp 2492 6
imp 2493 6
all 2494
imp 2495 6
imp 2496 6
all 2497
imp 2498 6
imp 2499 6
all 2500
imp 2501 6
imp 2502 6
all 2503
imp 2504 6
imp 2505 6
all 2506
imp 2507 6
= 3 1894
imp 2509 6
all 2510
imp 2511 6
imp 2512 641
all 2513
all 2514
all 2515
v n32
= 12 2517
imp 2518 6
all 2519
imp 2520 6
imp 2521 111
all 2522
all 2523
s 1705
* 2525 30
s 2526
= 666 2527
imp 2528 6
all 2529
imp 2530 6
* 2 2527
+ 2532 20
= 10 2533
imp 2534 6
all 2535
imp 2536 6
imp 2537 6
imp 2531 2538
imp 2539 6
imp 2540 6
imp 2524 2541
imp 2542 6
imp 2543 6
imp 70 2544
imp 2545 6
imp 2546 6
all 2547
imp 2548 6
imp 2549 6
all 2550
imp 2551 6
imp 2552 880
imp 2553 6
imp 2554 6
all 2555
imp 2556 6
imp 2557 6
all 2558
imp 2559 6
imp 2560 6
all 2561
imp 2562 6
imp 2563 6
all 2564
imp 2565 6
imp 2566 6
all 2567
imp 2568 6
imp 1704 2569
imp 1802 2570
all 2571
all 2572
imp 2552 943
imp 2574 6
imp 2575 6
all 2576
imp 2577 6
imp 2578 6
all 2579
imp 2580 6
imp 2581 6
all 2582
imp 2583 6
imp 2584 6
all 2585
imp 2586 6
imp 2587 6
all 2588
imp 2589 6
imp 1777 2590
imp 1802 2591
all 2592
all 2593
= 12 331
imp 2595 6
all 2596
imp 2597 6
imp 2598 111
all 2599
all 2600
* 341 30
s 2602
= 1806 2603
imp 2604 6
all 2605
imp 2606 6
* 2 2603
+ 2608 221
= 10 2609
imp 2610 6
all 2611
imp 2612 6
imp 2613 6
imp 2607 2614
imp 2615 6
imp 2616 6
imp 2601 2617
imp 2618 6
imp 2619 6
imp 70 2620
imp 2621 6
imp 2622 6
all 2623
imp 2624 6
imp 2625 6
all 2626
imp 2627 6
= 1001 1894
imp 2629 6
all 2630
imp 2631 6
imp 2632 1941
all 2633
all 2634
all 2635
imp 2636 6
imp 2628 2637
imp 2638 6
imp 2639 6
imp 2594 2640
imp 2641 6
imp 2642 6
imp 2573 2643
imp 2644 6
imp 2645 6
imp 2516 2646
imp 2647 6
imp 2648 6
all 2649
imp 2650 6
imp 2651 6
all 2652
imp 2653 6
imp 2654 6
all 2655
imp 2656 6
imp 2657 6
all 2658
imp 2659 6
= 12 221
imp 2661 6
all 2662
imp 2663 6
imp 2664 2011
all 2665
all 2666
imp 2664 2050
all 2668
all 2669
imp 2664 2110
all 2671
all 2672
imp 2664 2149
all 2674
all 2675
= 116 1681
imp 2677 6
all 2678
imp 2679 6
imp 2680 2214
all 2681
all 2682
all 2683
all 2684
all 2685
imp 2686 6
imp 2676 2687
imp 2688 6
imp 2689 6
imp 2673 2690
imp 2691 6
imp 2692 6
imp 2670 2693
imp 2694 6
imp 2695 6
imp 2667 2696
imp 2697 6
imp 2698 6
imp 2660 2699
imp 2700 6
imp 2701 6
all 2702
imp 2703 6
imp 2704 6
all 2705
imp 2706 6
imp 2707 6
all 2708
imp 2709 6
imp 2710 6
all 2711
imp 2712 6
imp 2713 6
all 2714
imp 2715 6
imp 2716 6
all 2717
imp 2718 6
imp 2719 6
all 2720
imp 2721 6
imp 2722 6
all 2723
imp 2724 6
imp 2725 6
all 2726
imp 2727 6
imp 2728 6
all 2729
imp 2730 6
imp 2731 6
all 2732
imp 2733 6
imp 2734 6
all 2735
imp 2736 6
imp 2737 6
all 2738
imp 2739 6
= 3 331
imp 2741 6
all 2742
imp 2743 6
imp 2744 641
all 2745
all 2746
all 2747
v n33
= 12 2749
imp 2750 6
all 2751
imp 2752 6
imp 2753 111
all 2754
all 2755
s 2287
* 2757 30
s 2758
= 666 2759
imp 2760 6
all 2761
imp 2762 6
* 2 2759
+ 2764 20
= 10 2765
imp 2766 6
all 2767
imp 2768 6
imp 2769 6
imp 2763 2770
imp 2771 6
imp 2772 6
imp 2756 2773
imp 2774 6
imp 2775 6
imp 70 2776
imp 2777 6
imp 2778 6
all 2779
imp 2780 6
imp 2781 6
all 2782
imp 2783 6
imp 2784 880
imp 2785 6
imp 2786 6
all 2787
imp 2788 6
imp 2789 6
all 2790
imp 2791 6
imp 2792 6
all 2793
imp 2794 6
imp 2795 6
all 2796
imp 2797 6
imp 2798 6
all 2799
imp 2800 6
imp 1704 2801
imp 2369 2802
all 2803
all 2804
imp 2784 943
imp 2806 6
imp 2807 6
all 2808
imp 2809 6
imp 2810 6
all 2811
imp 2812 6
imp 2813 6
all 2814
imp 2815 6
imp 2816 6
all 2817
imp 2818 6
imp 2819 6
all 2820
imp 2821 6
imp 1777 2822
imp 2369 2823
all 2824
all 2825
= 12 1845
imp 2827 6
all 2828
imp 2829 6
imp 2830 111
all 2831
all 2832
s 1894
* 2834 30
s 2835
= 1806 2836
imp 2837 6
all 2838
imp 2839 6
* 2 2836
+ 2841 221
= 10 2842
imp 2843 6
all 2844
imp 2845 6
imp 2846 6
imp 2840 2847
imp 2848 6
imp 2849 6
imp 2833 2850
imp 2851 6
imp 2852 6
imp 70 2853
imp 2854 6
imp 2855 6
all 2856
imp 2857 6
imp 2858 6
all 2859
imp 2860 6
= 1001 331
imp 2862 6
all 2863
imp 2864 6
imp 2865 1941
all 2866
all 2867
all 2868
imp 2869 6
imp 2861 2870
imp 2871 6
imp 2872 6
imp 2826 2873
imp 2874 6
imp 2875 6
imp 2805 2876
imp 2877 6
imp 2878 6
imp 2748 2879
imp 2880 6
imp 2881 6
all 2882
imp 2883 6
imp 2884 6
all 2885
imp 2886 6
imp 2887 6
all 2888
imp 2889 6
imp 2890 6
all 2891
imp 2892 6
= 12 328
imp 2894 6
all 2895
imp 2896 6
imp 2897 2011
all 2898
all 2899
imp 2897 2050
all 2901
all 2902
imp 2897 2110
all 2904
all 2905
imp 2897 2149
all 2907
all 2908
= 116 340
imp 2910 6
all 2911
imp 2912 6
imp 2913 2214
all 2914
all 2915
all 2916
all 2917
all 2918
imp 2919 6
imp 2909 2920
imp 2921 6
imp 2922 6
imp 2906 2923
imp 2924 6
imp 2925 6
imp 2903 2926
imp 2927 6
imp 2928 6
imp 2900 2929
imp 2930 6
imp 2931 6
imp 2893 2932
imp 2933 6
imp 2934 6
all 2935
imp 2936 6
imp 2937 6
all 2938
imp 2939 6
imp 2940 6
all 2941
imp 2942 6
imp 2943 6
all 2944
imp 2945 6
imp 2946 6
all 2947
imp 2948 6
imp 2949 6
all 2950
imp 2951 6
imp 2952 6
all 2953
imp 2954 6
imp 2955 6
all 2956
imp 2957 6
imp 2958 6
all 2959
imp 2960 6
imp 2961 6
all 2962
imp 2963 6
imp 2964 6
all 2965
imp 2966 6
imp 2967 6
all 2968
imp 2969 6
imp 2970 6
all 2971
imp 2972 6
= 3 1845
imp 2974 6
all 2975
imp 2976 6
imp 2977 641
all 2978
all 2979
all 2980
v n34
= 12 2982
imp 2983 6
all 2984
imp 2985 6
imp 2986 111
all 2987
all 2988
s 2517
* 2990 30
s 2991
= 666 2992
imp 2993 6
all 2994
imp 2995 6
* 2 2992
+ 2997 20
= 10 2998
imp 2999 6
all 3000
imp 3001 6
imp 3002 6
imp 2996 3003
imp 3004 6
imp 3005 6
imp 2989 3006
imp 3007 6
imp 3008 6
imp 70 3009
imp 3010 6
imp 3011 6
all 3012
imp 3013 6
imp 3014 6
all 3015
imp 3016 6
imp 3017 880
imp 3018 6
imp 3019 6
all 3020
imp 3021 6
imp 3022 6
all 3023
imp 3024 6
imp 3025 6
all 3026
imp 3027 6
imp 3028 6
all 3029
imp 3030 6
imp 3031 6
all 3032
imp 3033 6
imp 1704 3034
imp 2598 3035
all 3036
all 3037
imp 3017 943
imp 3039 6
imp 3040 6
all 3041
imp 3042 6
imp 3043 6
all 3044
imp 3045 6
imp 3046 6
all 3047
imp 3048 6
imp 3049 6
all 3050
imp 3051 6
imp 3052 6
all 3053
imp 3054 6
imp 1777 3055
imp 2598 3056
all 3057
all 3058
v n27
= 12 3060
imp 3061 6
all 3062
imp 3063 6
imp 3064 111
all 3065
all 3066
* 332 30
s 3068
= 1806 3069
imp 3070 6
all 3071
imp 3072 6
* 2 3069
+ 3074 221
= 10 3075
imp 3076 6
all 3077
imp 3078 6
imp 3079 6
imp 3073 3080
imp 3081 6
imp 3082 6
imp 3067 3083
imp 3084 6
imp 3085 6
imp 70 3086
imp 3087 6
imp 3088 6
all 3089
imp 3090 6
imp 3091 6
all 3092
imp 3093 6
= 1001 1845
imp 3095 6
all 3096
imp 3097 6
imp 3098 1941
all 3099
all 3100
all 3101
imp 3102 6
imp 3094 3103
imp 3104 6
imp 3105 6
imp 3059 3106
imp 3107 6
imp 3108 6
imp 3038 3109
imp 3110 6
imp 3111 6
imp 2981 3112
imp 3113 6
imp 3114 6
all 3115
imp 3116 6
imp 3117 6
all 3118
imp 3119 6
imp 3120 6
all 3121
imp 3122 6
imp 3123 6
all 3124
imp 3125 6
imp 215 2011
all 3127
all 3128
imp 215 2050
all 3130
all 3131
imp 215 2110
all 3133
all 3134
imp 215 2149
all 3136
all 3137
= 116 1894
imp 3139 6
all 3140
imp 3141 6
imp 3142 2214
all 3143
all 3144
all 3145
all 3146
all 3147
imp 3148 6
imp 3138 3149
imp 3150 6
imp 3151 6
imp 3135 3152
imp 3153 6
imp 3154 6
imp 3132 3155
imp 3156 6
imp 3157 6
imp 3129 3158
imp 3159 6
imp 3160 6
imp 3126 3161
imp 3162 6
imp 3163 6
all 3164
imp 3165 6
imp 3166 6
all 3167
imp 3168 6
imp 3169 6
all 3170
imp 3171 6
imp 3172 6
all 3173
imp 3174 6
imp 3175 6
all 3176
imp 3177 6
imp 3178 6
all 3179
imp 3180 6
imp 3181 6
all 3182
imp 3183 6
imp 3184 6
all 3185
imp 3186 6
imp 3187 6
all 3188
imp 3189 6
imp 3190 6
all 3191
imp 3192 6
imp 3193 6
all 3194
imp 3195 6
imp 3196 6
all 3197
imp 3198 6
imp 3199 6
all 3200
imp 3201 6
= 12 71
imp 3203 6
all 3204
imp 3205 6
* 160 20
s 3207
= 32 3208
imp 3209 6
all 3210
imp 3211 6
* 2 3208
+ 3213 30
= 117 3214
imp 3215 6
all 3216
imp 3217 6
imp 3218 6
imp 3212 3219
imp 3220 6
imp 3221 1342
imp 3222 6
imp 3223 6
imp 2125 3224
imp 3225 6
imp 3226 6
all 3227
imp 3228 6
imp 3229 6
all 3230
imp 3231 6
imp 91 3232
imp 3206 3233
all 3234
all 3235
imp 3236 6
all 3237
imp 3238 6
imp 3239 6
all 3240
= 71 1321
imp 3242 6
all 3243
imp 3244 6
imp 3245 6
imp 1319 3246
imp 3247 6
imp 3248 1342
imp 3249 6
imp 3250 6
imp 2083 3251
imp 3252 6
imp 3253 6
all 3254
imp 3255 6
imp 3256 6
all 3257
imp 3258 6
imp 91 3259
imp 1298 3260
all 3261
all 3262
imp 3263 6
all 3264
imp 3265 6
imp 3266 6
all 3267
imp 3268 6
all 3269
imp 1517 1345
imp 3271 6
imp 3272 6
all 3273
imp 3274 6
imp 3275 6
all 3276
imp 3277 6
imp 91 3278
imp 1298 3279
all 3280
all 3281
imp 3282 6
all 3283
imp 3284 6
imp 3285 6
all 3286
imp 3287 6
all 3288
all 3289
= 566 1306
imp 3291 6
all 3292
imp 3293 6
imp 3294 6
imp 1304 3295
imp 3296 6
imp 3297 1345
imp 3298 6
imp 3299 6
all 3300
imp 3301 6
imp 3302 6
all 3303
imp 3304 6
imp 91 3305
imp 1298 3306
all 3307
all 3308
imp 3309 6
all 3310
imp 3311 6
imp 3312 6
all 3313
imp 3314 6
all 3315
all 3316
all 3317
mp 1368 1678 1678
spec 1367 0 3319
spec 3318 10 3320
spec 3290 30 3321
spec 3270 2 3322
spec 1363 40 3323
= 3 3060
imp 3325 6
all 3326
imp 3327 6
imp 3328 641
all 3329
all 3330
all 3331
v n35
= 12 3333
imp 3334 6
all 3335
imp 3336 6
imp 3337 111
all 3338
all 3339
s 2749
* 3341 30
s 3342
= 666 3343
imp 3344 6
all 3345
imp 3346 6
* 2 3343
+ 3348 20
= 10 3349
imp 3350 6
all 3351
imp 3352 6
imp 3353 6
imp 3347 3354
imp 3355 6
imp 3356 6
imp 3340 3357
imp 3358 6
imp 3359 6
imp 70 3360
imp 3361 6
imp 3362 6
all 3363
imp 3364 6
imp 3365 6
all 3366
imp 3367 6
imp 3368 880
imp 3369 6
imp 3370 6
all 3371
imp 3372 6
imp 3373 6
all 3374
imp 3375 6
imp 3376 6
all 3377
imp 3378 6
imp 3379 6
all 3380
imp 3381 6
imp 3382 6
all 3383
imp 3384 6
imp 1704 3385
imp 2830 3386
all 3387
all 3388
imp 3368 943
imp 3390 6
imp 3391 6
all 3392
imp 3393 6
imp 3394 6
all 3395
imp 3396 6
imp 3397 6
all 3398
imp 3399 6
imp 3400 6
all 3401
imp 3402 6
imp 3403 6
all 3404
imp 3405 6
imp 1777 3406
imp 2830 3407
all 3408
all 3409
= 12 1713
imp 3411 6
all 3412
imp 3413 6
imp 3414 111
all 3415
all 3416
s 1845
* 3418 30
s 3419
= 1806 3420
imp 3421 6
all 3422
imp 3423 6
* 2 3420
+ 3425 221
= 10 3426
imp 3427 6
all 3428
imp 3429 6
imp 3430 6
imp 3424 3431
imp 3432 6
imp 3433 6
imp 3417 3434
imp 3435 6
imp 3436 6
imp 70 3437
imp 3438 6
imp 3439 6
all 3440
imp 3441 6
imp 3442 6
all 3443
imp 3444 6
= 1001 3060
imp 3446 6
all 3447
imp 3448 6
imp 3449 1941
all 3450
all 3451
all 3452
imp 3453 6
imp 3445 3454
imp 3455 6
imp 3456 6
imp 3410 3457
imp 3458 6
imp 3459 6
imp 3389 3460
imp 3461 6
imp 3462 6
imp 3332 3463
imp 3464 6
imp 3465 6
all 3466
imp 3467 6
imp 3468 6
all 3469
imp 3470 6
imp 3471 6
all 3472
imp 3473 6
imp 3474 6
all 3475
imp 3476 6
imp 2286 2011
all 3478
all 3479
imp 2286 2050
all 3481
all 3482
imp 2286 2110
all 3484
all 3485
imp 2286 2149
all 3487
all 3488
= 116 331
imp 3490 6
all 3491
imp 3492 6
imp 3493 2214
all 3494
all 3495
all 3496
all 3497
all 3498
imp 3499 6
imp 3489 3500
imp 3501 6
imp 3502 6
imp 3486 3503
imp 3504 6
imp 3505 6
imp 3483 3506
imp 3507 6
imp 3508 6
imp 3480 3509
imp 3510 6
imp 3511 6
imp 3477 3512
imp 3513 6
imp 3514 6
all 3515
imp 3516 6
imp 3517 6
all 3518
imp 3519 6
imp 3520 6
all 3521
imp 3522 6
imp 3523 6
all 3524
imp 3525 6
imp 3526 6
all 3527
imp 3528 6
imp 3529 6
all 3530
imp 3531 6
imp 3532 6
all 3533
imp 3534 6
imp 3535 6
all 3536
imp 3537 6
imp 3538 6
all 3539
imp 3540 6
imp 3541 6
all 3542
imp 3543 6
imp 3544 6
all 3545
imp 3546 6
imp 3547 6
all 3548
imp 3549 6
imp 3550 6
all 3551
imp 3552 6
= 3 1713
imp 3554 6
all 3555
imp 3556 6
imp 3557 641
all 3558
all 3559
all 3560
v n36
= 12 3562
imp 3563 6
all 3564
imp 3565 6
imp 3566 111
all 3567
all 3568
s 2982
* 3570 30
s 3571
= 666 3572
imp 3573 6
all 3574
imp 3575 6
* 2 3572
+ 3577 20
= 10 3578
imp 3579 6
all 3580
imp 3581 6
imp 3582 6
imp 3576 3583
imp 3584 6
imp 3585 6
imp 3569 3586
imp 3587 6
imp 3588 6
imp 70 3589
imp 3590 6
imp 3591 6
all 3592
imp 3593 6
imp 3594 6
all 3595
imp 3596 6
imp 3597 880
imp 3598 6
imp 3599 6
all 3600
imp 3601 6
imp 3602 6
all 3603
imp 3604 6
imp 3605 6
all 3606
imp 3607 6
imp 3608 6
all 3609
imp 3610 6
imp 3611 6
all 3612
imp 3613 6
imp 1704 3614
imp 3064 3615
all 3616
all 3617
imp 3597 943
imp 3619 6
imp 3620 6
all 3621
imp 3622 6
imp 3623 6
all 3624
imp 3625 6
imp 3626 6
all 3627
imp 3628 6
imp 3629 6
all 3630
imp 3631 6
imp 3632 6
all 3633
imp 3634 6
imp 1777 3635
imp 3064 3636
all 3637
all 3638
= 12 2295
imp 3640 6
all 3641
imp 3642 6
imp 3643 111
all 3644
all 3645
s 3060
* 3647 30
s 3648
= 1806 3649
imp 3650 6
all 3651
imp 3652 6
* 2 3649
+ 3654 221
= 10 3655
imp 3656 6
all 3657
imp 3658 6
imp 3659 6
imp 3653 3660
imp 3661 6
imp 3662 6
imp 3646 3663
imp 3664 6
imp 3665 6
imp 70 3666
imp 3667 6
imp 3668 6
all 3669
imp 3670 6
imp 3671 6
all 3672
imp 3673 6
= 1001 1713
imp 3675 6
all 3676
imp 3677 6
imp 3678 1941
all 3679
all 3680
all 3681
imp 3682 6
imp 3674 3683
imp 3684 6
imp 3685 6
imp 3639 3686
imp 3687 6
imp 3688 6
imp 3618 3689
imp 3690 6
imp 3691 6
imp 3561 3692
imp 3693 6
imp 3694 6
all 3695
imp 3696 6
imp 3697 6
all 3698
imp 3699 6
imp 3700 6
all 3701
imp 3702 6
imp 3703 6
all 3704
imp 3705 6
imp 1802 2011
all 3707
all 3708
imp 1802 2050
all 3710
all 3711
imp 1802 2110
all 3713
all 3714
imp 1802 2149
all 3716
all 3717
= 116 1845
imp 3719 6
all 3720
imp 3721 6
imp 3722 2214
all 3723
all 3724
all 3725
all 3726
all 3727
imp 3728 6
imp 3718 3729
imp 3730 6
imp 3731 6
imp 3715 3732
imp 3733 6
imp 3734 6
imp 3712 3735
imp 3736 6
imp 3737 6
imp 3709 3738
imp 3739 6
imp 3740 6
imp 3706 3741
imp 3742 6
imp 3743 6
all 3744
imp 3745 6
imp 3746 6
all 3747
imp 3748 6
imp 3749 6
all 3750
imp 3751 6
imp 3752 6
all 3753
imp 3754 6
imp 3755 6
all 3756
imp 3757 6
imp 3758 6
all 3759
imp 3760 6
imp 3761 6
all 3762
imp 3763 6
imp 3764 6
all 3765
imp 3766 6
imp 3767 6
all 3768
imp 3769 6
imp 3770 6
all 3771
imp 3772 6
imp 3773 6
all 3774
imp 3775 6
imp 3776 6
all 3777
imp 3778 6
imp 3779 6
all 3780
imp 3781 6
imp 649 2149
all 3783
all 3784
imp 3785 6
all 3786
imp 3787 6
imp 3788 6
all 3789
imp 91 1582
imp 1298 3791
all 3792
all 3793
imp 3794 6
all 3795
imp 3796 6
imp 3797 6
all 3798
imp 3799 6
= 566 1321
imp 3801 6
all 3802
imp 3803 6
imp 3804 6
imp 1319 3805
imp 3806 6
imp 3807 1342
imp 3808 6
imp 3809 6
imp 2083 3810
imp 3811 6
imp 3812 6
all 3813
imp 3814 6
imp 3815 6
all 3816
imp 3817 6
imp 91 3818
imp 1298 3819
all 3820
all 3821
imp 3822 6
all 3823
imp 3824 6
imp 3825 6
all 3826
imp 3827 6
all 3828
spec 3290 40 3321
spec 3829 33 3830
spec 3800 20 3831
= 3 2295
imp 3833 6
all 3834
imp 3835 6
imp 3836 641
all 3837
all 3838
all 3839
v n37
= 12 3841
imp 3842 6
all 3843
imp 3844 6
imp 3845 111
all 3846
all 3847
s 3333
* 3849 30
s 3850
= 666 3851
imp 3852 6
all 3853
imp 3854 6
* 2 3851
+ 3856 20
= 10 3857
imp 3858 6
all 3859
imp 3860 6
imp 3861 6
imp 3855 3862
imp 3863 6
imp 3864 6
imp 3848 3865
imp 3866 6
imp 3867 6
imp 70 3868
imp 3869 6
imp 3870 6
all 3871
imp 3872 6
imp 3873 6
all 3874
imp 3875 6
imp 3876 880
imp 3877 6
imp 3878 6
all 3879
imp 3880 6
imp 3881 6
all 3882
imp 3883 6
imp 3884 6
all 3885
imp 3886 6
imp 3887 6
all 3888
imp 3889 6
imp 3890 6
all 3891
imp 3892 6
imp 1704 3893
imp 3414 3894
all 3895
all 3896
imp 3876 943
imp 3898 6
imp 3899 6
all 3900
imp 3901 6
imp 3902 6
all 3903
imp 3904 6
imp 3905 6
all 3906
imp 3907 6
imp 3908 6
all 3909
imp 3910 6
imp 3911 6
all 3912
imp 3913 6
imp 1777 3914
imp 3414 3915
all 3916
all 3917
= 1806 1716
imp 3919 6
all 3920
imp 3921 6
+ 1721 221
= 10 3923
imp 3924 6
all 3925
imp 3926 6
imp 3927 6
imp 3922 3928
imp 3929 6
imp 3930 6
imp 1712 3931
imp 3932 6
imp 3933 6
imp 70 3934
imp 3935 6
imp 3936 6
all 3937
imp 3938 6
imp 3939 6
all 3940
imp 3941 6
= 1001 2295
imp 3943 6
all 3944
imp 3945 6
imp 3946 1941
all 3947
all 3948
all 3949
imp 3950 6
imp 3942 3951
imp 3952 6
imp 3953 6
imp 3918 3954
imp 3955 6
imp 3956 6
imp 3897 3957
imp 3958 6
imp 3959 6
imp 3840 3960
imp 3961 6
imp 3962 6
all 3963
imp 3964 6
imp 3965 6
all 3966
imp 3967 6
imp 3968 6
all 3969
imp 3970 6
imp 3971 6
all 3972
imp 3973 6
imp 2369 2011
all 3975
all 3976
imp 2369 2050
all 3978
all 3979
imp 2369 2110
all 3981
all 3982
imp 2369 2149
all 3984
all 3985
= 116 3060
imp 3987 6
all 3988
imp 3989 6
imp 3990 2214
all 3991
all 3992
all 3993
all 3994
all 3995
imp 3996 6
imp 3986 3997
imp 3998 6
imp 3999 6
imp 3983 4000
imp 4001 6
imp 4002 6
imp 3980 4003
imp 4004 6
imp 4005 6
imp 3977 4006
imp 4007 6
imp 4008 6
imp 3974 4009
imp 4010 6
imp 4011 6
all 4012
imp 4013 6
imp 4014 6
all 4015
imp 4016 6
imp 4017 6
all 4018
imp 4019 6
imp 4020 6
all 4021
imp 4022 6
imp 4023 6
all 4024
imp 4025 6
imp 4026 6
all 4027
imp 4028 6
imp 4029 6
all 4030
imp 4031 6
imp 4032 6
all 4033
imp 4034 6
imp 4035 6
all 4036
imp 4037 6
imp 4038 6
all 4039
imp 4040 6
imp 4041 6
all 4042
imp 4043 6
imp 4044 6
all 4045
imp 4046 6
imp 4047 6
all 4048
imp 4049 6
= 3 1705
imp 4051 6
all 4052
imp 4053 6
imp 4054 641
all 4055
all 4056
all 4057
v n38
= 12 4059
imp 4060 6
all 4061
imp 4062 6
imp 4063 111
all 4064
all 4065
s 3562
* 4067 30
s 4068
= 666 4069
imp 4070 6
all 4071
imp 4072 6
* 2 4069
+ 4074 20
= 10 4075
imp 4076 6
all 4077
imp 4078 6
imp 4079 6
imp 4073 4080
imp 4081 6
imp 4082 6
imp 4066 4083
imp 4084 6
imp 4085 6
imp 70 4086
imp 4087 6
imp 4088 6
all 4089
imp 4090 6
imp 4091 6
all 4092
imp 4093 6
imp 4094 880
imp 4095 6
imp 4096 6
all 4097
imp 4098 6
imp 4099 6
all 4100
imp 4101 6
imp 4102 6
all 4103
imp 4104 6
imp 4105 6
all 4106
imp 4107 6
imp 4108 6
all 4109
imp 4110 6
imp 1704 4111
imp 3643 4112
all 4113
all 4114
imp 4094 943
imp 4116 6
imp 4117 6
all 4118
imp 4119 6
imp 4120 6
all 4121
imp 4122 6
imp 4123 6
all 4124
imp 4125 6
imp 4126 6
all 4127
imp 4128 6
imp 4129 6
all 4130
imp 4131 6
imp 1777 4132
imp 3643 4133
all 4134
all 4135
= 1806 2298
imp 4137 6
all 4138
imp 4139 6
+ 2303 221
= 10 4141
imp 4142 6
all 4143
imp 4144 6
imp 4145 6
imp 4140 4146
imp 4147 6
imp 4148 6
imp 2294 4149
imp 4150 6
imp 4151 6
imp 70 4152
imp 4153 6
imp 4154 6
all 4155
imp 4156 6
imp 4157 6
all 4158
imp 4159 6
= 1001 1705
imp 4161 6
all 4162
imp 4163 6
imp 4164 1941
all 4165
all 4166
all 4167
imp 4168 6
imp 4160 4169
imp 4170 6
imp 4171 6
imp 4136 4172
imp 4173 6
imp 4174 6
imp 4115 4175
imp 4176 6
imp 4177 6
imp 4058 4178
imp 4179 6
imp 4180 6
all 4181
imp 4182 6
imp 4183 6
all 4184
imp 4185 6
imp 4186 6
all 4187
imp 4188 6
imp 4189 6
all 4190
imp 4191 6
imp 2598 2011
all 4193
all 4194
imp 2598 2050
all 4196
all 4197
imp 2598 2110
all 4199
all 4200
imp 2598 2149
all 4202
all 4203
= 116 1713
imp 4205 6
all 4206
imp 4207 6
imp 4208 2214
all 4209
all 4210
all 4211
all 4212
all 4213
imp 4214 6
imp 4204 4215
imp 4216 6
imp 4217 6
imp 4201 4218
imp 4219 6
imp 4220 6
imp 4198 4221
imp 4222 6
imp 4223 6
imp 4195 4224
imp 4225 6
imp 4226 6
imp 4192 4227
imp 4228 6
imp 4229 6
all 4230
imp 4231 6
imp 4232 6
all 4233
imp 4234 6
imp 4235 6
all 4236
imp 4237 6
imp 4238 6
all 4239
imp 4240 6
imp 4241 6
all 4242
imp 4243 6
imp 4244 6
all 4245
imp 4246 6
imp 4247 6
all 4248
imp 4249 6
imp 4250 6
all 4251
imp 4252 6
imp 4253 6
all 4254
imp 4255 6
imp 4256 6
all 4257
imp 4258 6
imp 4259 6
all 4260
imp 4261 6
imp 4262 6
all 4263
imp 4264 6
imp 4265 6
all 4266
imp 4267 6
imp 968 3233
all 4269
all 4270
imp 4271 6
all 4272
imp 4273 6
imp 4274 6
all 4275
spec 1363 177 3323
= 3 2287
imp 4278 6
all 4279
imp 4280 6
imp 4281 641
all 4282
all 4283
all 4284
v n39
= 12 4286
imp 4287 6
all 4288
imp 4289 6
imp 4290 111
all 4291
all 4292
s 3841
* 4294 30
s 4295
= 666 4296
imp 4297 6
all 4298
imp 4299 6
* 2 4296
+ 4301 20
= 10 4302
imp 4303 6
all 4304
imp 4305 6
imp 4306 6
imp 4300 4307
imp 4308 6
imp 4309 6
imp 4293 4310
imp 4311 6
imp 4312 6
imp 70 4313
imp 4314 6
imp 4315 6
all 4316
imp 4317 6
imp 4318 6
all 4319
imp 4320 6
imp 4321 880
imp 4322 6
imp 4323 6
all 4324
imp 4325 6
imp 4326 6
all 4327
imp 4328 6
imp 4329 6
all 4330
imp 4331 6
imp 4332 6
all 4333
imp 4334 6
imp 4335 6
all 4336
imp 4337 6
imp 1704 4338
imp 1709 4339
all 4340
all 4341
imp 4321 943
imp 4343 6
imp 4344 6
all 4345
imp 4346 6
imp 4347 6
all 4348
imp 4349 6
imp 4350 6
all 4351
imp 4352 6
imp 4353 6
all 4354
imp 4355 6
imp 4356 6
all 4357
imp 4358 6
imp 1777 4359
imp 1709 4360
all 4361
all 4362
= 1806 2527
imp 4364 6
all 4365
imp 4366 6
+ 2532 221
= 10 4368
imp 4369 6
all 4370
imp 4371 6
imp 4372 6
imp 4367 4373
imp 4374 6
imp 4375 6
imp 2524 4376
imp 4377 6
imp 4378 6
imp 70 4379
imp 4380 6
imp 4381 6
all 4382
imp 4383 6
imp 4384 6
all 4385
imp 4386 6
= 1001 2287
imp 4388 6
all 4389
imp 4390 6
imp 4391 1941
all 4392
all 4393
all 4394
imp 4395 6
imp 4387 4396
imp 4397 6
imp 4398 6
imp 4363 4399
imp 4400 6
imp 4401 6
imp 4342 4402
imp 4403 6
imp 4404 6
imp 4285 4405
imp 4406 6
imp 4407 6
all 4408
imp 4409 6
imp 4410 6
all 4411
imp 4412 6
imp 4413 6
all 4414
imp 4415 6
imp 4416 6
all 4417
imp 4418 6
imp 2830 2011
all 4420
all 4421
imp 2830 2050
all 4423
all 4424
imp 2830 2110
all 4426
all 4427
imp 2830 2149
all 4429
all 4430
= 116 2295
imp 4432 6
all 4433
imp 4434 6
imp 4435 2214
all 4436
all 4437
all 4438
all 4439
all 4440
imp 4441 6
imp 4431 4442
imp 4443 6
imp 4444 6
imp 4428 4445
imp 4446 6
imp 4447 6
imp 4425 4448
imp 4449 6
imp 4450 6
imp 4422 4451
imp 4452 6
imp 4453 6
imp 4419 4454
imp 4455 6
imp 4456 6
all 4457
imp 4458 6
imp 4459 6
all 4460
imp 4461 6
imp 4462 6
all 4463
imp 4464 6
imp 4465 6
all 4466
imp 4467 6
imp 4468 6
all 4469
imp 4470 6
imp 4471 6
all 4472
imp 4473 6
imp 4474 6
all 4475
imp 4476 6
imp 4477 6
all 4478
imp 4479 6
imp 4480 6
all 4481
imp 4482 6
imp 4483 6
all 4484
imp 4485 6
imp 4486 6
all 4487
imp 4488 6
imp 4489 6
all 4490
imp 4491 6
imp 4492 6
all 4493
imp 4494 6
= 3 2517
imp 4496 6
all 4497
imp 4498 6
imp 4499 641
all 4500
all 4501
all 4502
v n40
= 12 4504
imp 4505 6
all 4506
imp 4507 6
imp 4508 111
all 4509
all 4510
s 4059
* 4512 30
s 4513
= 666 4514
imp 4515 6
all 4516
imp 4517 6
* 2 4514
+ 4519 20
= 10 4520
imp 4521 6
all 4522
imp 4523 6
imp 4524 6
imp 4518 4525
imp 4526 6
imp 4527 6
imp 4511 4528
imp 4529 6
imp 4530 6
imp 70 4531
imp 4532 6
imp 4533 6
all 4534
imp 4535 6
imp 4536 6
all 4537
imp 4538 6
imp 4539 880
imp 4540 6
imp 4541 6
all 4542
imp 4543 6
imp 4544 6
all 4545
imp 4546 6
imp 4547 6
all 4548
imp 4549 6
imp 4550 6
all 4551
imp 4552 6
imp 4553 6
all 4554
imp 4555 6
imp 1704 4556
imp 2291 4557
all 4558
all 4559
imp 4539 943
imp 4561 6
imp 4562 6
all 4563
imp 4564 6
imp 4565 6
all 4566
imp 4567 6
imp 4568 6
all 4569
imp 4570 6
imp 4571 6
all 4572
imp 4573 6
imp 4574 6
all 4575
imp 4576 6
imp 1777 4577
imp 2291 4578
all 4579
all 4580
= 1806 2759
imp 4582 6
all 4583
imp 4584 6
+ 2764 221
= 10 4586
imp 4587 6
all 4588
imp 4589 6
imp 4590 6
imp 4585 4591
imp 4592 6
imp 4593 6
imp 2756 4594
imp 4595 6
imp 4596 6
imp 70 4597
imp 4598 6
imp 4599 6
all 4600
imp 4601 6
imp 4602 6
all 4603
imp 4604 6
= 1001 2517
imp 4606 6
all 4607
imp 4608 6
imp 4609 1941
all 4610
all 4611
all 4612
imp 4613 6
imp 4605 4614
imp 4615 6
imp 4616 6
imp 4581 4617
imp 4618 6
imp 4619 6
imp 4560 4620
imp 4621 6
imp 4622 6
imp 4503 4623
imp 4624 6
imp 4625 6
all 4626
imp 4627 6
imp 4628 6
all 4629
imp 4630 6
imp 4631 6
all 4632
imp 4633 6
imp 4634 6
all 4635
imp 4636 6
imp 3064 2011
all 4638
all 4639
imp 3064 2050
all 4641
all 4642
imp 3064 2110
all 4644
all 4645
imp 3064 2149
all 4647
all 4648
= 116 1705
imp 4650 6
all 4651
imp 4652 6
imp 4653 2214
all 4654
all 4655
all 4656
all 4657
all 4658
imp 4659 6
imp 4649 4660
imp 4661 6
imp 4662 6
imp 4646 4663
imp 4664 6
imp 4665 6
imp 4643 4666
imp 4667 6
imp 4668 6
imp 4640 4669
imp 4670 6
imp 4671 6
imp 4637 4672
imp 4673 6
imp 4674 6
all 4675
imp 4676 6
imp 4677 6
all 4678
imp 4679 6
imp 4680 6
all 4681
imp 4682 6
imp 4683 6
all 4684
imp 4685 6
imp 4686 6
all 4687
imp 4688 6
imp 4689 6
all 4690
imp 4691 6
imp 4692 6
all 4693
imp 4694 6
imp 4695 6
all 4696
imp 4697 6
imp 4698 6
all 4699
imp 4700 6
imp 4701 6
all 4702
imp 4703 6
imp 4704 6
all 4705
imp 4706 6
imp 4707 6
all 4708
imp 4709 6
imp 4710 6
all 4711
imp 4712 6
= 12 194
imp 4714 6
all 4715
imp 4716 6
imp 4717 2149
all 4718
all 4719
imp 4720 6
all 4721
imp 4722 6
imp 4723 6
all 4724
spec 3800 258 3831
= 3 2749
imp 4727 6
all 4728
imp 4729 6
imp 4730 641
all 4731
all 4732
all 4733
v n41
= 12 4735
imp 4736 6
all 4737
imp 4738 6
imp 4739 111
all 4740
all 4741
s 4286
* 4743 30
s 4744
= 666 4745
imp 4746 6
all 4747
imp 4748 6
* 2 4745
+ 4750 20
= 10 4751
imp 4752 6
all 4753
imp 4754 6
imp 4755 6
imp 4749 4756
imp 4757 6
imp 4758 6
imp 4742 4759
imp 4760 6
imp 4761 6
imp 70 4762
imp 4763 6
imp 4764 6
all 4765
imp 4766 6
imp 4767 6
all 4768
imp 4769 6
imp 4770 880
imp 4771 6
imp 4772 6
all 4773
imp 4774 6
imp 4775 6
all 4776
imp 4777 6
imp 4778 6
all 4779
imp 4780 6
imp 4781 6
all 4782
imp 4783 6
imp 4784 6
all 4785
imp 4786 6
imp 1704 4787
imp 2521 4788
all 4789
all 4790
imp 4770 943
imp 4792 6
imp 4793 6
all 4794
imp 4795 6
imp 4796 6
all 4797
imp 4798 6
imp 4799 6
all 4800
imp 4801 6
imp 4802 6
all 4803
imp 4804 6
imp 4805 6
all 4806
imp 4807 6
imp 1777 4808
imp 2521 4809
all 4810
all 4811
= 1806 2992
imp 4813 6
all 4814
imp 4815 6
+ 2997 221
= 10 4817
imp 4818 6
all 4819
imp 4820 6
imp 4821 6
imp 4816 4822
imp 4823 6
imp 4824 6
imp 2989 4825
imp 4826 6
imp 4827 6
imp 70 4828
imp 4829 6
imp 4830 6
all 4831
imp 4832 6
imp 4833 6
all 4834
imp 4835 6
= 1001 2749
imp 4837 6
all 4838
imp 4839 6
imp 4840 1941
all 4841
all 4842
all 4843
imp 4844 6
imp 4836 4845
imp 4846 6
imp 4847 6
imp 4812 4848
imp 4849 6
imp 4850 6
imp 4791 4851
imp 4852 6
imp 4853 6
imp 4734 4854
imp 4855 6
imp 4856 6
all 4857
imp 4858 6
imp 4859 6
all 4860
imp 4861 6
imp 4862 6
all 4863
imp 4864 6
imp 4865 6
all 4866
imp 4867 6
imp 3414 2011
all 4869
all 4870
imp 3414 2050
all 4872
all 4873
imp 3414 2110
all 4875
all 4876
imp 3414 2149
all 4878
all 4879
= 116 2287
imp 4881 6
all 4882
imp 4883 6
imp 4884 2214
all 4885
all 4886
all 4887
all 4888
all 4889
imp 4890 6
imp 4880 4891
imp 4892 6
imp 4893 6
imp 4877 4894
imp 4895 6
imp 4896 6
imp 4874 4897
imp 4898 6
imp 4899 6
imp 4871 4900
imp 4901 6
imp 4902 6
imp 4868 4903
imp 4904 6
imp 4905 6
all 4906
imp 4907 6
imp 4908 6
all 4909
imp 4910 6
imp 4911 6
all 4912
imp 4913 6
imp 4914 6
all 4915
imp 4916 6
imp 4917 6
all 4918
imp 4919 6
imp 4920 6
all 4921
imp 4922 6
imp 4923 6
all 4924
imp 4925 6
imp 4926 6
all 4927
imp 4928 6
imp 4929 6
all 4930
imp 4931 6
imp 4932 6
all 4933
imp 4934 6
imp 4935 6
all 4936
imp 4937 6
imp 4938 6
all 4939
imp 4940 6
imp 4941 6
all 4942
imp 4943 6
= 3 2982
imp 4945 6
all 4946
imp 4947 6
imp 4948 641
all 4949
all 4950
all 4951
v n42
= 12 4953
imp 4954 6
all 4955
imp 4956 6
imp 4957 111
all 4958
all 4959
s 4504
* 4961 30
s 4962
= 666 4963
imp 4964 6
all 4965
imp 4966 6
* 2 4963
+ 4968 20
= 10 4969
imp 4970 6
all 4971
imp 4972 6
imp 4973 6
imp 4967 4974
imp 4975 6
imp 4976 6
imp 4960 4977
imp 4978 6
imp 4979 6
imp 70 4980
imp 4981 6
imp 4982 6
all 4983
imp 4984 6
imp 4985 6
all 4986
imp 4987 6
imp 4988 880
imp 4989 6
imp 4990 6
all 4991
imp 4992 6
imp 4993 6
all 4994
imp 4995 6
imp 4996 6
all 4997
imp 4998 6
imp 4999 6
all 5000
imp 5001 6
imp 5002 6
all 5003
imp 5004 6
imp 1704 5005
imp 2753 5006
all 5007
all 5008
imp 4988 943
imp 5010 6
imp 5011 6
all 5012
imp 5013 6
imp 5014 6
all 5015
imp 5016 6
imp 5017 6
all 5018
imp 5019 6
imp 5020 6
all 5021
imp 5022 6
imp 5023 6
all 5024
imp 5025 6
imp 1777 5026
imp 2753 5027
all 5028
all 5029
= 1806 3343
imp 5031 6
all 5032
imp 5033 6
+ 3348 221
= 10 5035
imp 5036 6
all 5037
imp 5038 6
imp 5039 6
imp 5034 5040
imp 5041 6
imp 5042 6
imp 3340 5043
imp 5044 6
imp 5045 6
imp 70 5046
imp 5047 6
imp 5048 6
all 5049
imp 5050 6
imp 5051 6
all 5052
imp 5053 6
= 1001 2982
imp 5055 6
all 5056
imp 5057 6
imp 5058 1941
all 5059
all 5060
all 5061
imp 5062 6
imp 5054 5063
imp 5064 6
imp 5065 6
imp 5030 5066
imp 5067 6
imp 5068 6
imp 5009 5069
imp 5070 6
imp 5071 6
imp 4952 5072
imp 5073 6
imp 5074 6
all 5075
imp 5076 6
imp 5077 6
all 5078
imp 5079 6
imp 5080 6
all 5081
imp 5082 6
imp 5083 6
all 5084
imp 5085 6
imp 3643 2011
all 5087
all 5088
imp 3643 2050
all 5090
all 5091
imp 3643 2110
all 5093
all 5094
imp 3643 2149
all 5096
all 5097
= 116 2517
imp 5099 6
all 5100
imp 5101 6
imp 5102 2214
all 5103
all 5104
all 5105
all 5106
all 5107
imp 5108 6
imp 5098 5109
imp 5110 6
imp 5111 6
imp 5095 5112
imp 5113 6
imp 5114 6
imp 5092 5115
imp 5116 6
imp 5117 6
imp 5089 5118
imp 5119 6
imp 5120 6
imp 5086 5121
imp 5122 6
imp 5123 6
all 5124
imp 5125 6
imp 5126 6
all 5127
imp 5128 6
imp 5129 6
all 5130
imp 5131 6
imp 5132 6
all 5133
imp 5134 6
imp 5135 6
all 5136
imp 5137 6
imp 5138 6
all 5139
imp 5140 6
imp 5141 6
all 5142
imp 5143 6
imp 5144 6
all 5145
imp 5146 6
imp 5147 6
all 5148
imp 5149 6
imp 5150 6
all 5151
imp 5152 6
imp 5153 6
all 5154
imp 5155 6
imp 5156 6
all 5157
imp 5158 6
imp 5159 6
all 5160
imp 5161 6
+ 2757 2
= 5163 2992
imp 5164 6
all 5165
imp 5166 6
+ 2997 2287
= 10 5168
imp 5169 6
all 5170
imp 5171 6
imp 5172 6
imp 5167 5173
imp 5174 6
imp 5175 6
imp 2989 5176
imp 5177 6
imp 5178 6
imp 70 5179
imp 5180 6
imp 5181 6
all 5182
imp 5183 6
imp 5184 6
all 5185
imp 5186 6
* 10 2287
+ 2 5188
= 30 5189
imp 1936 5190
imp 1887 5191
imp 4840 5192
all 5193
all 5194
all 5195
imp 5196 6
imp 5187 5197
imp 5198 6
imp 5199 6
imp 4812 5200
imp 5201 6
imp 5202 6
imp 4791 5203
imp 5204 6
imp 5205 6
imp 4734 5206
imp 5207 6
imp 5208 6
all 5209
imp 5210 6
imp 5211 6
all 5212
imp 5213 6
imp 5214 6
all 5215
imp 5216 6
imp 5217 6
all 5218
imp 5219 6
imp 5220 4903
imp 5221 6
imp 5222 6
all 5223
imp 5224 6
imp 5225 6
all 5226
imp 5227 6
imp 5228 6
all 5229
imp 5230 6
imp 5231 6
all 5232
imp 5233 6
imp 5234 6
all 5235
imp 5236 6
imp 5237 6
all 5238
imp 5239 6
imp 5240 6
all 5241
imp 5242 6
imp 5243 6
all 5244
imp 5245 6
imp 5246 6
all 5247
imp 5248 6
imp 5249 6
all 5250
imp 5251 6
imp 5252 6
all 5253
imp 5254 6
imp 5255 6
all 5256
imp 5257 6
spec 5160 326 1678
= 2295 1697
imp 5260 6
all 5261
imp 5262 6
imp 5263 6
imp 1695 5264
imp 5265 6
imp 5266 4556
imp 2291 5267
all 5268
all 5269
+ 2525 2
= 5271 2759
imp 5272 6
all 5273
imp 5274 6
+ 2764 1705
= 10 5276
imp 5277 6
all 5278
imp 5279 6
imp 5280 6
imp 5275 5281
imp 5282 6
imp 5283 6
imp 2756 5284
imp 5285 6
imp 5286 6
imp 70 5287
imp 5288 6
imp 5289 6
all 5290
imp 5291 6
imp 5292 6
all 5293
imp 5294 6
= 3841 1847
imp 5296 6
all 5297
imp 5298 6
imp 5299 6
imp 1844 5300
imp 5301 6
imp 5302 1151
imp 5303 6
imp 5304 6
all 5305
imp 5306 6
imp 5307 6
all 5308
imp 5309 6
imp 5310 528
imp 5311 6
imp 5312 6
imp 193 5313
imp 5314 6
imp 5315 6
all 5316
imp 5317 6
imp 5318 6
all 5319
imp 5320 6
imp 1024 5321
all 5322
imp 5323 6
imp 1020 5324
imp 5325 6
imp 5326 6
imp 159 5327
imp 5328 6
imp 5329 6
all 5330
imp 5331 6
imp 5332 6
all 5333
imp 5334 6
* 10 1705
+ 2 5336
= 30 5337
imp 1936 5338
imp 5335 5339
imp 4609 5340
all 5341
all 5342
all 5343
imp 5344 6
imp 5295 5345
imp 5346 6
imp 5347 6
imp 4581 5348
imp 5349 6
imp 5350 6
imp 5270 5351
imp 5352 6
imp 5353 6
imp 4503 5354
imp 5355 6
imp 5356 6
all 5357
imp 5358 6
imp 5359 6
all 5360
imp 5361 6
imp 5362 6
all 5363
imp 5364 6
imp 5365 6
all 5366
imp 5367 6
= 3060 1977
imp 5369 6
all 5370
imp 5371 6
imp 5372 6
imp 1975 5373
imp 5374 6
imp 5375 2002
imp 5376 6
imp 5377 6
all 5378
imp 5379 6
imp 5380 6
all 5381
imp 5382 6
imp 664 5383
imp 3064 5384
all 5385
all 5386
= 3060 2031
imp 5388 6
all 5389
imp 5390 6
imp 5391 6
imp 2030 5392
imp 5393 6
imp 5394 1342
imp 5395 6
imp 5396 6
imp 2026 5397
imp 5398 6
imp 5399 6
all 5400
imp 5401 6
imp 5402 6
all 5403
imp 5404 6
imp 916 5405
imp 3064 5406
all 5407
all 5408
= 1713 2161
imp 5410 6
all 5411
imp 5412 6
imp 5413 6
imp 2160 5414
imp 5415 6
imp 5416 2213
imp 4653 5417
all 5418
all 5419
all 5420
all 5421
all 5422
imp 5423 6
imp 4649 5424
imp 5425 6
imp 5426 6
imp 4646 5427
imp 5428 6
imp 5429 6
imp 5409 5430
imp 5431 6
imp 5432 6
imp 5387 5433
imp 5434 6
imp 5435 6
imp 5368 5436
imp 5437 6
imp 5438 6
all 5439
imp 5440 6
imp 5441 6
all 5442
imp 5443 6
imp 5444 6
all 5445
imp 5446 6
imp 5447 6
all 5448
imp 5449 6
imp 5450 6
all 5451
imp 5452 6
imp 5453 6
all 5454
imp 5455 6
imp 5456 6
all 5457
imp 5458 6
imp 5459 6
all 5460
imp 5461 6
imp 5462 6
all 5463
imp 5464 6
imp 5465 6
all 5466
imp 5467 6
imp 5468 6
all 5469
imp 5470 6
spec 5256 258 1678
* 11 3060
s 5473
= 32 5474
imp 5475 6
all 5476
imp 5477 6
* 2 5474
+ 5479 30
= 1713 5480
imp 5481 6
all 5482
imp 5483 6
imp 5484 6
imp 5478 5485
imp 5486 6
imp 5487 4338
imp 1709 5488
all 5489
all 5490
+ 2296 2
= 5492 2527
imp 5493 6
all 5494
imp 5495 6
+ 2532 2295
= 10 5497
imp 5498 6
all 5499
imp 5500 6
imp 5501 6
imp 5496 5502
imp 5503 6
imp 5504 6
imp 2524 5505
imp 5506 6
imp 5507 6
imp 70 5508
imp 5509 6
imp 5510 6
all 5511
imp 5512 6
imp 5513 6
all 5514
imp 5515 6
* 115 3333
s 5517
= 12 5518
imp 5519 6
all 5520
imp 5521 6
* 2 5518
+ 5523 10
= 3562 5524
imp 5525 6
all 5526
imp 5527 6
imp 5528 6
imp 5522 5529
imp 5530 6
imp 5531 1151
imp 5532 6
imp 5533 6
all 5534
imp 5535 6
imp 5536 6
all 5537
imp 5538 6
imp 5539 528
imp 5540 6
imp 5541 6
imp 193 5542
imp 5543 6
imp 5544 6
all 5545
imp 5546 6
imp 5547 6
all 5548
imp 5549 6
imp 1024 5550
all 5551
imp 5552 6
imp 1020 5553
imp 5554 6
imp 5555 6
imp 159 5556
imp 5557 6
imp 5558 6
all 5559
imp 5560 6
imp 5561 6
all 5562
imp 5563 6
* 10 2295
+ 2 5565
= 30 5566
imp 1936 5567
imp 5564 5568
imp 4391 5569
all 5570
all 5571
all 5572
imp 5573 6
imp 5516 5574
imp 5575 6
imp 5576 6
imp 4363 5577
imp 5578 6
imp 5579 6
imp 5491 5580
imp 5581 6
imp 5582 6
imp 4285 5583
imp 5584 6
imp 5585 6
all 5586
imp 5587 6
imp 5588 6
all 5589
imp 5590 6
imp 5591 6
all 5592
imp 5593 6
imp 5594 6
all 5595
imp 5596 6
* 160 331
s 5598
= 12 5599
imp 5600 6
all 5601
imp 5602 6
* 2 5599
+ 5604 10
= 1845 5605
imp 5606 6
all 5607
imp 5608 6
imp 5609 6
imp 5603 5610
imp 5611 6
imp 5612 2002
imp 5613 6
imp 5614 6
all 5615
imp 5616 6
imp 5617 6
all 5618
imp 5619 6
imp 664 5620
imp 2830 5621
all 5622
all 5623
= 32 5599
imp 5625 6
all 5626
imp 5627 6
+ 5604 30
= 1845 5629
imp 5630 6
all 5631
imp 5632 6
imp 5633 6
imp 5628 5634
imp 5635 6
imp 5636 1342
imp 5637 6
imp 5638 6
imp 2026 5639
imp 5640 6
imp 5641 6
all 5642
imp 5643 6
imp 5644 6
all 5645
imp 5646 6
imp 916 5647
imp 2830 5648
all 5649
all 5650
* 115 1845
s 5652
= 161 5653
imp 5654 6
all 5655
imp 5656 6
* 2 5653
+ 5658 33
= 3060 5659
imp 5660 6
all 5661
imp 5662 6
imp 5663 6
imp 5657 5664
imp 5665 6
imp 5666 2213
imp 4435 5667
all 5668
all 5669
all 5670
all 5671
all 5672
imp 5673 6
imp 4431 5674
imp 5675 6
imp 5676 6
imp 4428 5677
imp 5678 6
imp 5679 6
imp 5651 5680
imp 5681 6
imp 5682 6
imp 5624 5683
imp 5684 6
imp 5685 6
imp 5597 5686
imp 5687 6
imp 5688 6
all 5689
imp 5690 6
imp 5691 6
all 5692
imp 5693 6
imp 5694 6
all 5695
imp 5696 6
imp 5697 6
all 5698
imp 5699 6
imp 5700 6
all 5701
imp 5702 6
imp 5703 6
all 5704
imp 5705 6
imp 5706 6
all 5707
imp 5708 6
imp 5709 6
all 5710
imp 5711 6
imp 5712 6
all 5713
imp 5714 6
imp 5715 6
all 5716
imp 5717 6
spec 5469 71 1678
* 11 1845
s 5720
= 32 5721
imp 5722 6
all 5723
imp 5724 6
* 2 5721
+ 5726 30
= 3060 5727
imp 5728 6
all 5729
imp 5730 6
imp 5731 6
imp 5725 5732
imp 5733 6
imp 5734 4111
imp 3643 5735
all 5736
all 5737
= 331 1770
imp 5739 6
all 5740
imp 5741 6
imp 5742 6
imp 1768 5743
imp 5744 6
imp 5745 4132
imp 3643 5746
all 5747
all 5748
+ 1714 2
= 5750 2298
imp 5751 6
all 5752
imp 5753 6
+ 2303 1713
= 10 5755
imp 5756 6
all 5757
imp 5758 6
imp 5759 6
imp 5754 5760
imp 5761 6
imp 5762 6
imp 2294 5763
imp 5764 6
imp 5765 6
imp 70 5766
imp 5767 6
imp 5768 6
all 5769
imp 5770 6
imp 5771 6
all 5772
imp 5773 6
* 115 2982
s 5775
= 12 5776
imp 5777 6
all 5778
imp 5779 6
* 2 5776
+ 5781 10
= 3333 5782
imp 5783 6
all 5784
imp 5785 6
imp 5786 6
imp 5780 5787
imp 5788 6
imp 5789 1151
imp 5790 6
imp 5791 6
all 5792
imp 5793 6
imp 5794 6
all 5795
imp 5796 6
imp 5797 528
imp 5798 6
imp 5799 6
imp 193 5800
imp 5801 6
imp 5802 6
all 5803
imp 5804 6
imp 5805 6
all 5806
imp 5807 6
imp 1024 5808
all 5809
imp 5810 6
imp 1020 5811
imp 5812 6
imp 5813 6
imp 159 5814
imp 5815 6
imp 5816 6
all 5817
imp 5818 6
imp 5819 6
all 5820
imp 5821 6
= 2749 1896
imp 5823 6
all 5824
imp 5825 6
imp 5826 6
imp 1893 5827
imp 5828 6
imp 5829 1151
imp 5830 6
imp 5831 6
all 5832
imp 5833 6
imp 5834 6
all 5835
imp 5836 6
imp 5837 528
imp 5838 6
imp 5839 6
imp 193 5840
imp 5841 6
imp 5842 6
all 5843
imp 5844 6
imp 5845 6
all 5846
imp 5847 6
imp 1024 5848
all 5849
imp 5850 6
imp 1196 5851
imp 5852 6
imp 5853 6
imp 159 5854
imp 5855 6
imp 5856 6
all 5857
imp 5858 6
imp 5859 6
all 5860
imp 5861 6
* 10 1713
+ 2 5863
= 30 5864
imp 5862 5865
imp 5822 5866
imp 4164 5867
all 5868
all 5869
all 5870
imp 5871 6
imp 5774 5872
imp 5873 6
imp 5874 6
imp 5749 5875
imp 5876 6
imp 5877 6
imp 5738 5878
imp 5879 6
imp 5880 6
imp 4058 5881
imp 5882 6
imp 5883 6
all 5884
imp 5885 6
imp 5886 6
all 5887
imp 5888 6
imp 5889 6
all 5890
imp 5891 6
imp 5892 6
all 5893
imp 5894 6
* 160 1894
s 5896
= 12 5897
imp 5898 6
all 5899
imp 5900 6
* 2 5897
+ 5902 10
= 331 5903
imp 5904 6
all 5905
imp 5906 6
imp 5907 6
imp 5901 5908
imp 5909 6
= 340 1992
imp 5911 6
all 5912
imp 5913 6
imp 5914 6
imp 1990 5915
imp 5916 6
imp 5917 1342
imp 5918 6
imp 5919 6
imp 5910 5920
imp 5921 6
imp 5922 6
all 5923
imp 5924 6
imp 5925 6
all 5926
imp 5927 6
imp 664 5928
imp 2598 5929
all 5930
all 5931
= 340 2019
imp 5933 6
all 5934
imp 5935 6
imp 5936 6
imp 2018 5937
imp 5938 6
= 32 5897
imp 5940 6
all 5941
imp 5942 6
+ 5902 30
= 331 5944
imp 5945 6
all 5946
imp 5947 6
imp 5948 6
imp 5943 5949
imp 5950 6
imp 5951 1342
imp 5952 6
imp 5953 6
imp 5939 5954
imp 5955 6
imp 5956 6
all 5957
imp 5958 6
imp 5959 6
all 5960
imp 5961 6
imp 916 5962
imp 2598 5963
all 5964
all 5965
= 161 1840
imp 5967 6
all 5968
imp 5969 6
+ 1846 33
= 1845 5971
imp 5972 6
all 5973
imp 5974 6
imp 5975 6
imp 5970 5976
imp 5977 6
= 1894 2173
imp 5979 6
all 5980
imp 5981 6
imp 5982 6
imp 2172 5983
imp 5984 6
imp 5985 2212
imp 5978 5986
imp 4208 5987
all 5988
all 5989
all 5990
all 5991
all 5992
imp 5993 6
imp 4204 5994
imp 5995 6
imp 5996 6
imp 4201 5997
imp 5998 6
imp 5999 6
imp 5966 6000
imp 6001 6
imp 6002 6
imp 5932 6003
imp 6004 6
imp 6005 6
imp 5895 6006
imp 6007 6
imp 6008 6
all 6009
imp 6010 6
imp 6011 6
all 6012
imp 6013 6
imp 6014 6
all 6015
imp 6016 6
imp 6017 6
all 6018
imp 6019 6
imp 6020 6
all 6021
imp 6022 6
imp 6023 6
all 6024
imp 6025 6
imp 6026 6
all 6027
imp 6028 6
imp 6029 6
all 6030
imp 6031 6
imp 6032 6
all 6033
imp 6034 6
spec 5716 177 1678
* 11 331
s 6037
= 32 6038
imp 6039 6
all 6040
imp 6041 6
* 2 6038
+ 6043 30
= 1845 6044
imp 6045 6
all 6046
imp 6047 6
imp 6048 6
imp 6042 6049
imp 6050 6
imp 6051 3893
imp 3414 6052
all 6053
all 6054
* 11 340
s 6056
= 32 6057
imp 6058 6
all 6059
imp 6060 6
* 2 6057
+ 6062 30
= 1894 6063
imp 6064 6
all 6065
imp 6066 6
imp 6067 6
imp 6061 6068
imp 6069 6
imp 6070 3914
imp 3414 6071
all 6072
all 6073
+ 3647 2
= 6075 1716
imp 6076 6
all 6077
imp 6078 6
+ 1721 3060
= 10 6080
imp 6081 6
all 6082
imp 6083 6
imp 6084 6
imp 6079 6085
imp 6086 6
imp 6087 6
imp 1712 6088
imp 6089 6
imp 6090 6
imp 70 6091
imp 6092 6
imp 6093 6
all 6094
imp 6095 6
imp 6096 6
all 6097
imp 6098 6
* 115 2749
s 6100
= 12 6101
imp 6102 6
all 6103
imp 6104 6
* 2 6101
+ 6106 10
= 2982 6107
imp 6108 6
all 6109
imp 6110 6
imp 6111 6
imp 6105 6112
imp 6113 6
imp 6114 1151
imp 6115 6
imp 6116 6
all 6117
imp 6118 6
imp 6119 6
all 6120
imp 6121 6
imp 6122 528
imp 6123 6
imp 6124 6
imp 193 6125
imp 6126 6
imp 6127 6
all 6128
imp 6129 6
imp 6130 6
all 6131
imp 6132 6
imp 1024 6133
all 6134
imp 6135 6
imp 1020 6136
imp 6137 6
imp 6138 6
imp 159 6139
imp 6140 6
imp 6141 6
all 6142
imp 6143 6
imp 6144 6
all 6145
imp 6146 6
* 115 2287
s 6148
= 12 6149
imp 6150 6
all 6151
imp 6152 6
* 2 6149
+ 6154 10
= 2517 6155
imp 6156 6
all 6157
imp 6158 6
imp 6159 6
imp 6153 6160
imp 6161 6
imp 6162 1151
imp 6163 6
imp 6164 6
all 6165
imp 6166 6
imp 6167 6
all 6168
imp 6169 6
imp 6170 528
imp 6171 6
imp 6172 6
imp 193 6173
imp 6174 6
imp 6175 6
all 6176
imp 6177 6
imp 6178 6
all 6179
imp 6180 6
imp 1024 6181
all 6182
imp 6183 6
imp 1196 6184
imp 6185 6
imp 6186 6
imp 159 6187
imp 6188 6
imp 6189 6
all 6190
imp 6191 6
imp 6192 6
all 6193
imp 6194 6
* 10 3060
+ 2 6196
= 30 6197
imp 6195 6198
imp 6147 6199
imp 3946 6200
all 6201
all 6202
all 6203
imp 6204 6
imp 6099 6205
imp 6206 6
imp 6207 6
imp 6074 6208
imp 6209 6
imp 6210 6
imp 6055 6211
imp 6212 6
imp 6213 6
imp 3840 6214
imp 6215 6
imp 6216 6
all 6217
imp 6218 6
imp 6219 6
all 6220
imp 6221 6
imp 6222 6
all 6223
imp 6224 6
imp 6225 6
all 6226
imp 6227 6
* 160 340
s 6229
= 12 6230
imp 6231 6
all 6232
imp 6233 6
* 2 6230
+ 6235 10
= 1894 6236
imp 6237 6
all 6238
imp 6239 6
imp 6240 6
imp 6234 6241
imp 6242 6
* 160 211
s 6244
= 32 6245
imp 6246 6
all 6247
imp 6248 6
* 2 6245
+ 6250 30
= 1681 6251
imp 6252 6
all 6253
imp 6254 6
imp 6255 6
imp 6249 6256
imp 6257 6
imp 6258 1342
imp 6259 6
imp 6260 6
imp 6243 6261
imp 6262 6
imp 6263 6
all 6264
imp 6265 6
imp 6266 6
all 6267
imp 6268 6
imp 664 6269
imp 2369 6270
all 6271
all 6272
= 12 6245
imp 6274 6
all 6275
imp 6276 6
+ 6250 10
= 1681 6278
imp 6279 6
all 6280
imp 6281 6
imp 6282 6
imp 6277 6283
imp 6284 6
= 32 6230
imp 6286 6
all 6287
imp 6288 6
+ 6235 30
= 1894 6290
imp 6291 6
all 6292
imp 6293 6
imp 6294 6
imp 6289 6295
imp 6296 6
imp 6297 1342
imp 6298 6
imp 6299 6
imp 6285 6300
imp 6301 6
imp 6302 6
all 6303
imp 6304 6
imp 6305 6
all 6306
imp 6307 6
imp 916 6308
imp 2369 6309
all 6310
all 6311
* 115 1894
s 6313
= 161 6314
imp 6315 6
all 6316
imp 6317 6
* 2 6314
+ 6319 33
= 331 6320
imp 6321 6
all 6322
imp 6323 6
imp 6324 6
imp 6318 6325
imp 6326 6
* 115 1681
s 6328
= 3 6329
imp 6330 6
all 6331
imp 6332 6
* 2 6329
+ 6334 0
= 340 6335
imp 6336 6
all 6337
imp 6338 6
imp 6339 6
imp 6333 6340
imp 6341 6
imp 6342 2212
imp 6327 6343
imp 3990 6344
all 6345
all 6346
all 6347
all 6348
all 6349
imp 6350 6
imp 3986 6351
imp 6352 6
imp 6353 6
imp 3983 6354
imp 6355 6
imp 6356 6
imp 6312 6357
imp 6358 6
imp 6359 6
imp 6273 6360
imp 6361 6
imp 6362 6
imp 6228 6363
imp 6364 6
imp 6365 6
all 6366
imp 6367 6
imp 6368 6
all 6369
imp 6370 6
imp 6371 6
all 6372
imp 6373 6
imp 6374 6
all 6375
imp 6376 6
imp 6377 6
all 6378
imp 6379 6
imp 6380 6
all 6381
imp 6382 6
imp 6383 6
all 6384
imp 6385 6
imp 6386 6
all 6387
imp 6388 6
spec 6033 117 1678
* 11 1894
s 6391
= 32 6392
imp 6393 6
all 6394
imp 6395 6
* 2 6392
+ 6397 30
= 331 6398
imp 6399 6
all 6400
imp 6401 6
imp 6402 6
imp 6396 6403
imp 6404 6
imp 6405 3614
imp 3064 6406
all 6407
all 6408
* 11 1681
s 6410
= 32 6411
imp 6412 6
all 6413
imp 6414 6
* 2 6411
+ 6416 30
= 340 6417
imp 6418 6
all 6419
imp 6420 6
imp 6421 6
imp 6415 6422
imp 6423 6
imp 6424 3635
imp 3064 6425
all 6426
all 6427
+ 3418 2
= 6429 3649
imp 6430 6
all 6431
imp 6432 6
+ 3654 1845
= 10 6434
imp 6435 6
all 6436
imp 6437 6
imp 6438 6
imp 6433 6439
imp 6440 6
imp 6441 6
imp 3646 6442
imp 6443 6
imp 6444 6
imp 70 6445
imp 6446 6
imp 6447 6
all 6448
imp 6449 6
imp 6450 6
all 6451
imp 6452 6
* 115 2517
s 6454
= 12 6455
imp 6456 6
all 6457
imp 6458 6
* 2 6455
+ 6460 10
= 2749 6461
imp 6462 6
all 6463
imp 6464 6
imp 6465 6
imp 6459 6466
imp 6467 6
imp 6468 1151
imp 6469 6
imp 6470 6
all 6471
imp 6472 6
imp 6473 6
all 6474
imp 6475 6
imp 6476 528
imp 6477 6
imp 6478 6
imp 193 6479
imp 6480 6
imp 6481 6
all 6482
imp 6483 6
imp 6484 6
all 6485
imp 6486 6
imp 1024 6487
all 6488
imp 6489 6
imp 1020 6490
imp 6491 6
imp 6492 6
imp 159 6493
imp 6494 6
imp 6495 6
all 6496
imp 6497 6
imp 6498 6
all 6499
imp 6500 6
* 115 1705
s 6502
= 12 6503
imp 6504 6
all 6505
imp 6506 6
* 2 6503
+ 6508 10
= 2287 6509
imp 6510 6
all 6511
imp 6512 6
imp 6513 6
imp 6507 6514
imp 6515 6
imp 6516 1151
imp 6517 6
imp 6518 6
all 6519
imp 6520 6
imp 6521 6
all 6522
imp 6523 6
imp 6524 528
imp 6525 6
imp 6526 6
imp 193 6527
imp 6528 6
imp 6529 6
all 6530
imp 6531 6
imp 6532 6
all 6533
imp 6534 6
imp 1024 6535
all 6536
imp 6537 6
imp 1196 6538
imp 6539 6
imp 6540 6
imp 159 6541
imp 6542 6
imp 6543 6
all 6544
imp 6545 6
imp 6546 6
all 6547
imp 6548 6
* 10 1845
+ 2 6550
= 30 6551
imp 6549 6552
imp 6501 6553
imp 3678 6554
all 6555
all 6556
all 6557
imp 6558 6
imp 6453 6559
imp 6560 6
imp 6561 6
imp 6428 6562
imp 6563 6
imp 6564 6
imp 6409 6565
imp 6566 6
imp 6567 6
imp 3561 6568
imp 6569 6
imp 6570 6
all 6571
imp 6572 6
imp 6573 6
all 6574
imp 6575 6
imp 6576 6
all 6577
imp 6578 6
imp 6579 6
all 6580
imp 6581 6
= 201 657
imp 6583 6
all 6584
imp 6585 6
imp 6586 6
imp 655 6587
imp 6588 6
* 160 1681
s 6590
= 12 6591
imp 6592 6
all 6593
imp 6594 6
* 2 6591
+ 6596 10
= 340 6597
imp 6598 6
all 6599
imp 6600 6
imp 6601 6
imp 6595 6602
imp 6603 6
* 160 328
s 6605
= 32 6606
imp 6607 6
all 6608
imp 6609 6
* 2 6606
+ 6611 30
= 211 6612
imp 6613 6
all 6614
imp 6615 6
imp 6616 6
imp 6610 6617
imp 6618 6
imp 6619 1342
imp 6620 6
imp 6621 6
imp 6604 6622
imp 6623 6
imp 6624 6
all 6625
imp 6626 6
imp 6627 6
all 6628
imp 6629 6
imp 6589 6630
imp 1802 6631
all 6632
all 6633
= 12 6606
imp 6635 6
all 6636
imp 6637 6
+ 6611 10
= 211 6639
imp 6640 6
all 6641
imp 6642 6
imp 6643 6
imp 6638 6644
imp 6645 6
= 32 6591
imp 6647 6
all 6648
imp 6649 6
+ 6596 30
= 340 6651
imp 6652 6
all 6653
imp 6654 6
imp 6655 6
imp 6650 6656
imp 6657 6
imp 6658 1342
imp 6659 6
imp 6660 6
imp 6646 6661
imp 6662 6
imp 6663 6
all 6664
imp 6665 6
imp 6666 6
all 6667
imp 6668 6
imp 916 6669
imp 1802 6670
all 6671
all 6672
= 221 2076
imp 6674 6
all 6675
imp 6676 6
imp 6677 6
imp 2074 6678
imp 6679 6
imp 6680 2101
imp 6681 6
imp 6682 6
all 6683
imp 6684 6
imp 6685 6
all 6686
imp 6687 6
imp 2068 6688
imp 1802 6689
all 6690
all 6691
= 221 2130
imp 6693 6
all 6694
imp 6695 6
imp 6696 6
imp 2129 6697
imp 6698 6
imp 6699 1342
imp 6700 6
imp 6701 6
imp 2125 6702
imp 6703 6
imp 6704 6
all 6705
imp 6706 6
imp 6707 6
all 6708
imp 6709 6
imp 91 6710
imp 1802 6711
all 6712
all 6713
= 161 1889
imp 6715 6
all 6716
imp 6717 6
+ 1895 33
= 1894 6719
imp 6720 6
all 6721
imp 6722 6
imp 6723 6
imp 6718 6724
imp 6725 6
* 115 211
s 6727
= 3 6728
imp 6729 6
all 6730
imp 6731 6
* 2 6728
+ 6733 0
= 1681 6734
imp 6735 6
all 6736
imp 6737 6
imp 6738 6
imp 6732 6739
imp 6740 6
imp 6741 2212
imp 6726 6742
imp 3722 6743
all 6744
all 6745
all 6746
all 6747
all 6748
imp 6749 6
imp 6714 6750
imp 6751 6
imp 6752 6
imp 6692 6753
imp 6754 6
imp 6755 6
imp 6673 6756
imp 6757 6
imp 6758 6
imp 6634 6759
imp 6760 6
imp 6761 6
imp 6582 6762
imp 6763 6
imp 6764 6
all 6765
imp 6766 6
imp 6767 6
all 6768
imp 6769 6
imp 6770 6
all 6771
imp 6772 6
imp 6773 6
all 6774
imp 6775 6
imp 6776 6
all 6777
imp 6778 6
imp 6779 6
all 6780
imp 6781 6
imp 6782 6
all 6783
imp 6784 6
spec 6387 20 1678
imp 6070 3385
imp 2830 6787
all 6788
all 6789
* 11 211
s 6791
= 32 6792
imp 6793 6
all 6794
imp 6795 6
* 2 6792
+ 6797 30
= 1681 6798
imp 6799 6
all 6800
imp 6801 6
imp 6802 6
imp 6796 6803
imp 6804 6
imp 6805 3406
imp 2830 6806
all 6807
all 6808
+ 332 2
= 6810 3420
imp 6811 6
all 6812
imp 6813 6
+ 3425 331
= 10 6815
imp 6816 6
all 6817
imp 6818 6
imp 6819 6
imp 6814 6820
imp 6821 6
imp 6822 6
imp 3417 6823
imp 6824 6
imp 6825 6
imp 70 6826
imp 6827 6
imp 6828 6
all 6829
imp 6830 6
imp 6831 6
all 6832
imp 6833 6
imp 1020 6184
imp 6835 6
imp 6836 6
imp 159 6837
imp 6838 6
imp 6839 6
all 6840
imp 6841 6
imp 6842 6
all 6843
imp 6844 6
* 115 2295
s 6846
= 12 6847
imp 6848 6
all 6849
imp 6850 6
* 2 6847
+ 6852 10
= 1705 6853
imp 6854 6
all 6855
imp 6856 6
imp 6857 6
imp 6851 6858
imp 6859 6
imp 6860 1151
imp 6861 6
imp 6862 6
all 6863
imp 6864 6
imp 6865 6
all 6866
imp 6867 6
imp 6868 528
imp 6869 6
imp 6870 6
imp 193 6871
imp 6872 6
imp 6873 6
all 6874
imp 6875 6
imp 6876 6
all 6877
imp 6878 6
imp 1024 6879
all 6880
imp 6881 6
imp 1196 6882
imp 6883 6
imp 6884 6
imp 159 6885
imp 6886 6
imp 6887 6
all 6888
imp 6889 6
imp 6890 6
all 6891
imp 6892 6
* 10 331
+ 2 6894
= 30 6895
imp 6893 6896
imp 6845 6897
imp 3449 6898
all 6899
all 6900
all 6901
imp 6902 6
imp 6834 6903
imp 6904 6
imp 6905 6
imp 6809 6906
imp 6907 6
imp 6908 6
imp 6790 6909
imp 6910 6
imp 6911 6
imp 3332 6912
imp 6913 6
imp 6914 6
all 6915
imp 6916 6
imp 6917 6
all 6918
imp 6919 6
imp 6920 6
all 6921
imp 6922 6
imp 6923 6
all 6924
imp 6925 6
* 160 221
s 6927
= 32 6928
imp 6929 6
all 6930
imp 6931 6
* 2 6928
+ 6933 30
= 328 6934
imp 6935 6
all 6936
imp 6937 6
imp 6938 6
imp 6932 6939
imp 6940 6
imp 6941 1342
imp 6942 6
imp 6943 6
imp 6285 6944
imp 6945 6
imp 6946 6
all 6947
imp 6948 6
imp 6949 6
all 6950
imp 6951 6
imp 1777 6952
imp 2286 6953
all 6954
all 6955
= 12 6928
imp 6957 6
all 6958
imp 6959 6
+ 6933 10
= 328 6961
imp 6962 6
all 6963
imp 6964 6
imp 6965 6
imp 6960 6966
imp 6967 6
imp 6968 6261
imp 6969 6
imp 6970 6
all 6971
imp 6972 6
imp 6973 6
all 6974
imp 6975 6
imp 916 6976
imp 2286 6977
all 6978
all 6979
* 160 201
s 6981
= 12 6982
imp 6983 6
all 6984
imp 6985 6
* 2 6982
+ 6987 10
= 1031 6988
imp 6989 6
all 6990
imp 6991 6
imp 6992 6
imp 6986 6993
imp 6994 6
imp 6995 2101
imp 6996 6
imp 6997 6
all 6998
imp 6999 6
imp 7000 6
all 7001
imp 7002 6
imp 2068 7003
imp 2286 7004
all 7005
all 7006
= 32 6982
imp 7008 6
all 7009
imp 7010 6
+ 6987 30
= 1031 7012
imp 7013 6
all 7014
imp 7015 6
imp 7016 6
imp 7011 7017
imp 7018 6
imp 7019 1342
imp 7020 6
imp 7021 6
imp 2125 7022
imp 7023 6
imp 7024 6
all 7025
imp 7026 6
imp 7027 6
all 7028
imp 7029 6
imp 91 7030
imp 2286 7031
all 7032
all 7033
= 161 6329
imp 7035 6
all 7036
imp 7037 6
+ 6334 33
= 340 7039
imp 7040 6
all 7041
imp 7042 6
imp 7043 6
imp 7038 7044
imp 7045 6
* 115 328
s 7047
= 3 7048
imp 7049 6
all 7050
imp 7051 6
* 2 7048
+ 7053 0
= 211 7054
imp 7055 6
all 7056
imp 7057 6
imp 7058 6
imp 7052 7059
imp 7060 6
imp 7061 2212
imp 7046 7062
imp 3493 7063
all 7064
all 7065
all 7066
all 7067
all 7068
imp 7069 6
imp 7034 7070
imp 7071 6
imp 7072 6
imp 7007 7073
imp 7074 6
imp 7075 6
imp 6980 7076
imp 7077 6
imp 7078 6
imp 6956 7079
imp 7080 6
imp 7081 6
imp 6926 7082
imp 7083 6
imp 7084 6
all 7085
imp 7086 6
imp 7087 6
all 7088
imp 7089 6
imp 7090 6
all 7091
imp 7092 6
imp 7093 6
all 7094
imp 7095 6
imp 7096 6
all 7097
imp 7098 6
imp 7099 6
all 7100
imp 7101 6
spec 6783 13 1678
imp 6424 3034
imp 2598 7104
all 7105
all 7106
* 11 328
s 7108
= 32 7109
imp 7110 6
all 7111
imp 7112 6
* 2 7109
+ 7114 30
= 211 7115
imp 7116 6
all 7117
imp 7118 6
imp 7119 6
imp 7113 7120
imp 7121 6
imp 7122 3055
imp 2598 7123
all 7124
all 7125
+ 2834 2
= 7127 3069
imp 7128 6
all 7129
imp 7130 6
+ 3074 1894
= 10 7132
imp 7133 6
all 7134
imp 7135 6
imp 7136 6
imp 7131 7137
imp 7138 6
imp 7139 6
imp 3067 7140
imp 7141 6
imp 7142 6
imp 70 7143
imp 7144 6
imp 7145 6
all 7146
imp 7147 6
imp 7148 6
all 7149
imp 7150 6
imp 1020 6538
imp 7152 6
imp 7153 6
imp 159 7154
imp 7155 6
imp 7156 6
all 7157
imp 7158 6
imp 7159 6
all 7160
imp 7161 6
* 115 1713
s 7163
= 12 7164
imp 7165 6
all 7166
imp 7167 6
* 2 7164
+ 7169 10
= 2295 7170
imp 7171 6
all 7172
imp 7173 6
imp 7174 6
imp 7168 7175
imp 7176 6
imp 7177 1151
imp 7178 6
imp 7179 6
all 7180
imp 7181 6
imp 7182 6
all 7183
imp 7184 6
imp 7185 528
imp 7186 6
imp 7187 6
imp 193 7188
imp 7189 6
imp 7190 6
all 7191
imp 7192 6
imp 7193 6
all 7194
imp 7195 6
imp 1024 7196
all 7197
imp 7198 6
imp 1196 7199
imp 7200 6
imp 7201 6
imp 159 7202
imp 7203 6
imp 7204 6
all 7205
imp 7206 6
imp 7207 6
all 7208
imp 7209 6
* 10 1894
+ 2 7211
= 30 7212
imp 7210 7213
imp 7162 7214
imp 3098 7215
all 7216
all 7217
all 7218
imp 7219 6
imp 7151 7220
imp 7221 6
imp 7222 6
imp 7126 7223
imp 7224 6
imp 7225 6
imp 7107 7226
imp 7227 6
imp 7228 6
imp 2981 7229
imp 7230 6
imp 7231 6
all 7232
imp 7233 6
imp 7234 6
all 7235
imp 7236 6
imp 7237 6
all 7238
imp 7239 6
imp 7240 6
all 7241
imp 7242 6
* 11 566
s 7244
= 32 7245
imp 7246 6
all 7247
imp 7248 6
* 2 7245
+ 7250 30
= 377 7251
imp 7252 6
all 7253
imp 7254 6
imp 7255 6
imp 7249 7256
imp 7257 6
* 160 1031
s 7259
= 32 7260
imp 7261 6
all 7262
imp 7263 6
* 2 7260
+ 7265 30
= 221 7266
imp 7267 6
all 7268
imp 7269 6
imp 7270 6
imp 7264 7271
imp 7272 6
imp 7273 1342
imp 7274 6
imp 7275 6
imp 6646 7276
imp 7277 6
imp 7278 6
all 7279
imp 7280 6
imp 7281 6
all 7282
imp 7283 6
imp 7258 7284
imp 215 7285
all 7286
all 7287
= 4 909
imp 7289 6
all 7290
imp 7291 6
imp 7292 6
imp 907 7293
imp 7294 6
= 12 7260
imp 7296 6
all 7297
imp 7298 6
+ 7265 10
= 221 7300
imp 7301 6
all 7302
imp 7303 6
imp 7304 6
imp 7299 7305
imp 7306 6
imp 7307 6622
imp 7308 6
imp 7309 6
all 7310
imp 7311 6
imp 7312 6
all 7313
imp 7314 6
imp 7295 7315
imp 215 7316
all 7317
all 7318
= 377 2091
imp 7320 6
all 7321
imp 7322 6
imp 7323 6
imp 2089 7324
imp 7325 6
imp 7326 1342
imp 7327 6
imp 7328 6
imp 1403 7329
imp 7330 6
imp 7331 6
all 7332
imp 7333 6
imp 7334 6
all 7335
imp 7336 6
imp 2068 7337
imp 215 7338
all 7339
all 7340
= 377 2118
imp 7342 6
all 7343
imp 7344 6
imp 7345 6
imp 2117 7346
imp 7347 6
imp 7348 1475
imp 7349 6
imp 7350 6
all 7351
imp 7352 6
imp 7353 6
all 7354
imp 7355 6
imp 91 7356
imp 215 7357
all 7358
all 7359
= 161 6728
imp 7361 6
all 7362
imp 7363 6
+ 6733 33
= 1681 7365
imp 7366 6
all 7367
imp 7368 6
imp 7369 6
imp 7364 7370
imp 7371 6
* 115 221
s 7373
= 3 7374
imp 7375 6
all 7376
imp 7377 6
* 2 7374
+ 7379 0
= 328 7380
imp 7381 6
all 7382
imp 7383 6
imp 7384 6
imp 7378 7385
imp 7386 6
imp 7387 2212
imp 7372 7388
imp 3142 7389
all 7390
all 7391
all 7392
all 7393
all 7394
imp 7395 6
imp 7360 7396
imp 7397 6
imp 7398 6
imp 7341 7399
imp 7400 6
imp 7401 6
imp 7319 7402
imp 7403 6
imp 7404 6
imp 7288 7405
imp 7406 6
imp 7407 6
imp 7243 7408
imp 7409 6
imp 7410 6
all 7411
imp 7412 6
imp 7413 6
all 7414
imp 7415 6
imp 7416 6
all 7417
imp 7418 6
imp 7419 6
all 7420
imp 7421 6
imp 7422 6
all 7423
imp 7424 6
spec 7100 40 1678
imp 6805 2801
imp 2369 7427
all 7428
all 7429
* 11 221
s 7431
= 32 7432
imp 7433 6
all 7434
imp 7435 6
* 2 7432
+ 7437 30
= 328 7438
imp 7439 6
all 7440
imp 7441 6
imp 7442 6
imp 7436 7443
imp 7444 6
imp 7445 2822
imp 2369 7446
all 7447
all 7448
+ 341 2
= 7450 2836
imp 7451 6
all 7452
imp 7453 6
+ 2841 340
= 10 7455
imp 7456 6
all 7457
imp 7458 6
imp 7459 6
imp 7454 7460
imp 7461 6
imp 7462 6
imp 2833 7463
imp 7464 6
imp 7465 6
imp 70 7466
imp 7467 6
imp 7468 6
all 7469
imp 7470 6
imp 7471 6
all 7472
imp 7473 6
imp 1020 6882
imp 7475 6
imp 7476 6
imp 159 7477
imp 7478 6
imp 7479 6
all 7480
imp 7481 6
imp 7482 6
all 7483
imp 7484 6
* 115 3060
s 7486
= 12 7487
imp 7488 6
all 7489
imp 7490 6
* 2 7487
+ 7492 10
= 1713 7493
imp 7494 6
all 7495
imp 7496 6
imp 7497 6
imp 7491 7498
imp 7499 6
imp 7500 1151
imp 7501 6
imp 7502 6
all 7503
imp 7504 6
imp 7505 6
all 7506
imp 7507 6
imp 7508 528
imp 7509 6
imp 7510 6
imp 193 7511
imp 7512 6
imp 7513 6
all 7514
imp 7515 6
imp 7516 6
all 7517
imp 7518 6
imp 1024 7519
all 7520
imp 7521 6
imp 1196 7522
imp 7523 6
imp 7524 6
imp 159 7525
imp 7526 6
imp 7527 6
all 7528
imp 7529 6
imp 7530 6
all 7531
imp 7532 6
* 10 340
+ 2 7534
= 30 7535
imp 7533 7536
imp 7485 7537
imp 2865 7538
all 7539
all 7540
all 7541
imp 7542 6
imp 7474 7543
imp 7544 6
imp 7545 6
imp 7449 7546
imp 7547 6
imp 7548 6
imp 7430 7549
imp 7550 6
imp 7551 6
imp 2748 7552
imp 7553 6
imp 7554 6
all 7555
imp 7556 6
imp 7557 6
all 7558
imp 7559 6
imp 7560 6
all 7561
imp 7562 6
imp 7563 6
all 7564
imp 7565 6
* 11 4
s 7567
= 32 7568
imp 7569 6
all 7570
imp 7571 6
* 2 7568
+ 7573 30
= 566 7574
imp 7575 6
all 7576
imp 7577 6
imp 7578 6
imp 7572 7579
imp 7580 6
imp 6968 7022
imp 7582 6
imp 7583 6
all 7584
imp 7585 6
imp 7586 6
all 7587
imp 7588 6
imp 7581 7589
imp 2897 7590
all 7591
all 7592
* 11 258
s 7594
= 32 7595
imp 7596 6
all 7597
imp 7598 6
* 2 7595
+ 7600 30
= 326 7601
imp 7602 6
all 7603
imp 7604 6
imp 7605 6
imp 7599 7606
imp 7607 6
imp 6995 6944
imp 7609 6
imp 7610 6
all 7611
imp 7612 6
imp 7613 6
all 7614
imp 7615 6
imp 7608 7616
imp 2897 7617
all 7618
all 7619
imp 2068 2010
imp 2897 7621
all 7622
all 7623
imp 91 2049
imp 2897 7625
all 7626
all 7627
= 161 7048
imp 7629 6
all 7630
imp 7631 6
+ 7053 33
= 211 7633
imp 7634 6
all 7635
imp 7636 6
imp 7637 6
imp 7632 7638
imp 7639 6
* 115 1031
s 7641
= 3 7642
imp 7643 6
all 7644
imp 7645 6
* 2 7642
+ 7647 0
= 221 7648
imp 7649 6
all 7650
imp 7651 6
imp 7652 6
imp 7646 7653
imp 7654 6
imp 7655 2212
imp 7640 7656
imp 2913 7657
all 7658
all 7659
all 7660
all 7661
all 7662
imp 7663 6
imp 7628 7664
imp 7665 6
imp 7666 6
imp 7624 7667
imp 7668 6
imp 7669 6
imp 7620 7670
imp 7671 6
imp 7672 6
imp 7593 7673
imp 7674 6
imp 7675 6
imp 7566 7676
imp 7677 6
imp 7678 6
all 7679
imp 7680 6
imp 7681 6
all 7682
imp 7683 6
imp 7684 6
all 7685
imp 7686 6
imp 7687 6
all 7688
imp 7689 6
spec 7423 33 1678
imp 7122 2569
imp 1802 7692
all 7693
all 7694
* 11 1031
s 7696
= 32 7697
imp 7698 6
all 7699
imp 7700 6
* 2 7697
+ 7702 30
= 221 7703
imp 7704 6
all 7705
imp 7706 6
imp 7707 6
imp 7701 7708
imp 7709 6
imp 7710 2590
imp 1802 7711
all 7712
all 7713
+ 2373 2
= 7715 2603
imp 7716 6
all 7717
imp 7718 6
+ 2608 1681
= 10 7720
imp 7721 6
all 7722
imp 7723 6
imp 7724 6
imp 7719 7725
imp 7726 6
imp 7727 6
imp 2601 7728
imp 7729 6
imp 7730 6
imp 70 7731
imp 7732 6
imp 7733 6
all 7734
imp 7735 6
imp 7736 6
all 7737
imp 7738 6
imp 1020 7199
imp 7740 6
imp 7741 6
imp 159 7742
imp 7743 6
imp 7744 6
all 7745
imp 7746 6
imp 7747 6
all 7748
imp 7749 6
= 12 5653
imp 7751 6
all 7752
imp 7753 6
+ 5658 10
= 3060 7755
imp 7756 6
all 7757
imp 7758 6
imp 7759 6
imp 7754 7760
imp 7761 6
imp 7762 1151
imp 7763 6
imp 7764 6
all 7765
imp 7766 6
imp 7767 6
all 7768
imp 7769 6
imp 7770 528
imp 7771 6
imp 7772 6
imp 193 7773
imp 7774 6
imp 7775 6
all 7776
imp 7777 6
imp 7778 6
all 7779
imp 7780 6
imp 1024 7781
all 7782
imp 7783 6
imp 1196 7784
imp 7785 6
imp 7786 6
imp 159 7787
imp 7788 6
imp 7789 6
all 7790
imp 7791 6
imp 7792 6
all 7793
imp 7794 6
* 10 1681
+ 2 7796
= 30 7797
imp 7795 7798
imp 7750 7799
imp 2632 7800
all 7801
all 7802
all 7803
imp 7804 6
imp 7739 7805
imp 7806 6
imp 7807 6
imp 7714 7808
imp 7809 6
imp 7810 6
imp 7695 7811
imp 7812 6
imp 7813 6
imp 2516 7814
imp 7815 6
imp 7816 6
all 7817
imp 7818 6
imp 7819 6
all 7820
imp 7821 6
imp 7822 6
all 7823
imp 7824 6
imp 7825 6
all 7826
imp 7827 6
* 11 326
s 7829
= 32 7830
imp 7831 6
all 7832
imp 7833 6
* 2 7830
+ 7835 30
= 4 7836
imp 7837 6
all 7838
imp 7839 6
imp 7840 6
imp 7834 7841
imp 7842 6
imp 7307 1475
imp 7844 6
imp 7845 6
all 7846
imp 7847 6
imp 7848 6
all 7849
imp 7850 6
imp 7843 7851
imp 2664 7852
all 7853
all 7854
imp 1403 7276
imp 7856 6
imp 7857 6
all 7858
imp 7859 6
imp 7860 6
all 7861
imp 7862 6
imp 1388 7863
imp 2664 7864
all 7865
all 7866
= 177 2061
imp 7868 6
all 7869
imp 7870 6
imp 7871 6
imp 2059 7872
imp 7873 6
imp 1460 1574
imp 7875 6
imp 7876 6
all 7877
imp 7878 6
imp 7879 6
all 7880
imp 7881 6
imp 7874 7882
imp 2664 7883
all 7884
all 7885
imp 1517 1421
imp 7887 6
imp 7888 6
all 7889
imp 7890 6
imp 7891 6
all 7892
imp 7893 6
imp 91 7894
imp 2664 7895
all 7896
all 7897
= 161 7374
imp 7899 6
all 7900
imp 7901 6
+ 7379 33
= 328 7903
imp 7904 6
all 7905
imp 7906 6
imp 7907 6
imp 7902 7908
imp 7909 6
= 3 1026
imp 7911 6
all 7912
imp 7913 6
+ 1032 0
= 1031 7915
imp 7916 6
all 7917
imp 7918 6
imp 7919 6
imp 7914 7920
imp 7921 6
= 326 2188
imp 7923 6
all 7924
imp 7925 6
imp 7926 6
imp 2186 7927
imp 7928 6
imp 7929 2211
imp 7922 7930
imp 7910 7931
imp 2680 7932
all 7933
all 7934
all 7935
all 7936
all 7937
imp 7938 6
imp 7898 7939
imp 7940 6
imp 7941 6
imp 7886 7942
imp 7943 6
imp 7944 6
imp 7867 7945
imp 7946 6
imp 7947 6
imp 7855 7948
imp 7949 6
imp 7950 6
imp 7828 7951
imp 7952 6
imp 7953 6
all 7954
imp 7955 6
imp 7956 6
all 7957
imp 7958 6
imp 7959 6
all 7960
imp 7961 6
spec 7688 0 1678
imp 7445 2340
imp 2286 7964
all 7965
all 7966
imp 1704 2361
imp 2286 7968
all 7969
all 7970
+ 1807 2
= 7972 2375
imp 7973 6
all 7974
imp 7975 6
+ 2380 211
= 10 7977
imp 7978 6
all 7979
imp 7980 6
imp 7981 6
imp 7976 7982
imp 7983 6
imp 7984 6
imp 2372 7985
imp 7986 6
imp 7987 6
imp 70 7988
imp 7989 6
imp 7990 6
all 7991
imp 7992 6
imp 7993 6
all 7994
imp 7995 6
imp 1020 7522
imp 7997 6
imp 7998 6
imp 159 7999
imp 8000 6
imp 8001 6
all 8002
imp 8003 6
imp 8004 6
all 8005
imp 8006 6
imp 1196 1876
imp 8008 6
imp 8009 6
imp 159 8010
imp 8011 6
imp 8012 6
all 8013
imp 8014 6
imp 8015 6
all 8016
imp 8017 6
* 10 211
+ 2 8019
= 30 8020
imp 8018 8021
imp 8007 8022
imp 2404 8023
all 8024
all 8025
all 8026
imp 8027 6
imp 7996 8028
imp 8029 6
imp 8030 6
imp 7971 8031
imp 8032 6
imp 8033 6
imp 7967 8034
imp 8035 6
imp 8036 6
imp 2282 8037
imp 8038 6
imp 8039 6
all 8040
imp 8041 6
imp 8042 6
all 8043
imp 8044 6
imp 8045 6
all 8046
imp 8047 6
imp 8048 6
all 8049
imp 8050 6
imp 6995 2041
imp 8052 6
imp 8053 6
all 8054
imp 8055 6
imp 8056 6
all 8057
imp 8058 6
imp 7608 8059
imp 1057 8060
all 8061
all 8062
imp 1984 7022
imp 8064 6
imp 8065 6
all 8066
imp 8067 6
imp 8068 6
all 8069
imp 8070 6
imp 664 8071
imp 1057 8072
all 8073
all 8074
imp 2026 2140
imp 8076 6
imp 8077 6
all 8078
imp 8079 6
imp 8080 6
all 8081
imp 8082 6
imp 916 8083
imp 1057 8084
all 8085
all 8086
imp 2083 2002
imp 8088 6
imp 8089 6
all 8090
imp 8091 6
imp 8092 6
all 8093
imp 8094 6
imp 91 8095
imp 1057 8096
all 8097
all 8098
= 161 7642
imp 8100 6
all 8101
imp 8102 6
+ 7647 33
= 221 8104
imp 8105 6
all 8106
imp 8107 6
imp 8108 6
imp 8103 8109
imp 8110 6
= 3 196
imp 8112 6
all 8113
imp 8114 6
+ 202 0
= 201 8116
imp 8117 6
all 8118
imp 8119 6
imp 8120 6
imp 8115 8121
imp 8122 6
* 115 71
s 8124
= 12 8125
imp 8126 6
all 8127
imp 8128 6
* 2 8125
+ 8130 10
= 258 8131
imp 8132 6
all 8133
imp 8134 6
imp 8135 6
imp 8129 8136
imp 8137 6
imp 8138 2211
imp 8123 8139
imp 8111 8140
imp 2448 8141
all 8142
all 8143
all 8144
all 8145
all 8146
imp 8147 6
imp 8099 8148
imp 8149 6
imp 8150 6
imp 8087 8151
imp 8152 6
imp 8153 6
imp 8075 8154
imp 8155 6
imp 8156 6
imp 8063 8157
imp 8158 6
imp 8159 6
imp 8051 8160
imp 8161 6
imp 8162 6
all 8163
imp 8164 6
imp 8165 6
all 8166
imp 8167 6
spec 7960 10 1678
imp 7710 1758
imp 215 8170
all 8171
all 8172
* 11 194
s 8174
= 32 8175
imp 8176 6
all 8177
imp 8178 6
* 2 8175
+ 8180 30
= 201 8181
imp 8182 6
all 8183
imp 8184 6
imp 8185 6
imp 8179 8186
imp 8187 6
imp 8188 1794
imp 215 8189
all 8190
all 8191
+ 329 2
= 8193 1809
imp 8194 6
all 8195
imp 8196 6
+ 1814 328
= 10 8198
imp 8199 6
all 8200
imp 8201 6
imp 8202 6
imp 8197 8203
imp 8204 6
imp 8205 6
imp 1805 8206
imp 8207 6
imp 8208 6
imp 70 8209
imp 8210 6
imp 8211 6
all 8212
imp 8213 6
imp 8214 6
all 8215
imp 8216 6
imp 1020 7784
imp 8218 6
imp 8219 6
imp 159 8220
imp 8221 6
imp 8222 6
all 8223
imp 8224 6
imp 8225 6
all 8226
imp 8227 6
= 12 6314
imp 8229 6
all 8230
imp 8231 6
+ 6319 10
= 331 8233
imp 8234 6
all 8235
imp 8236 6
imp 8237 6
imp 8232 8238
imp 8239 6
imp 8240 1151
imp 8241 6
imp 8242 6
all 8243
imp 8244 6
imp 8245 6
all 8246
imp 8247 6
imp 8248 528
imp 8249 6
imp 8250 6
imp 193 8251
imp 8252 6
imp 8253 6
all 8254
imp 8255 6
imp 8256 6
all 8257
imp 8258 6
imp 1024 8259
all 8260
imp 8261 6
imp 1196 8262
imp 8263 6
imp 8264 6
imp 159 8265
imp 8266 6
imp 8267 6
all 8268
imp 8269 6
imp 8270 6
all 8271
imp 8272 6
* 10 328
+ 2 8274
= 30 8275
imp 8273 8276
imp 8228 8277
imp 1838 8278
all 8279
all 8280
all 8281
imp 8282 6
imp 8217 8283
imp 8284 6
imp 8285 6
imp 8192 8286
imp 8287 6
imp 8288 6
imp 8173 8289
imp 8290 6
imp 8291 6
imp 1689 8292
imp 8293 6
imp 8294 6
all 8295
imp 8296 6
imp 8297 6
all 8298
imp 8299 6
imp 8300 6
all 8301
imp 8302 6
imp 8303 6
all 8304
imp 8305 6
imp 373 1430
all 8307
all 8308
imp 373 1484
all 8310
all 8311
imp 373 1541
all 8313
all 8314
= 40 84
imp 8316 6
all 8317
imp 8318 6
imp 8319 6
imp 82 8320
imp 8321 6
imp 8322 1582
imp 373 8323
all 8324
all 8325
= 117 2203
imp 8327 6
all 8328
imp 8329 6
imp 8330 6
imp 2201 8331
imp 8332 6
imp 8333 1649
imp 1629 8334
imp 1614 8335
imp 1602 8336
imp 2156 8337
all 8338
all 8339
all 8340
all 8341
all 8342
imp 8343 6
imp 8326 8344
imp 8345 6
imp 8346 6
imp 8315 8347
imp 8348 6
imp 8349 6
imp 8312 8350
imp 8351 6
imp 8352 6
imp 8309 8353
imp 8354 6
imp 8355 6
imp 8306 8356
imp 8357 6
imp 8358 6
all 8359
imp 8360 6
spec 8166 30 1678
= 3 211
imp 8363 6
all 8364
imp 8365 6
imp 8366 641
all 8367
all 8368
all 8369
= 666 3649
imp 8371 6
all 8372
imp 8373 6
+ 3654 20
= 10 8375
imp 8376 6
all 8377
imp 8378 6
imp 8379 6
imp 8374 8380
imp 8381 6
imp 8382 6
imp 3646 8383
imp 8384 6
imp 8385 6
imp 70 8386
imp 8387 6
imp 8388 6
all 8389
imp 8390 6
imp 8391 6
all 8392
imp 8393 6
imp 8394 880
imp 8395 6
imp 8396 6
all 8397
imp 8398 6
imp 8399 6
all 8400
imp 8401 6
imp 8402 6
all 8403
imp 8404 6
imp 8405 6
all 8406
imp 8407 6
imp 8408 6
all 8409
imp 8410 6
imp 1704 8411
imp 2897 8412
all 8413
all 8414
imp 8394 943
imp 8416 6
imp 8417 6
all 8418
imp 8419 6
imp 8420 6
all 8421
imp 8422 6
imp 8423 6
all 8424
imp 8425 6
imp 8426 6
all 8427
imp 8428 6
imp 8429 6
all 8430
imp 8431 6
imp 1777 8432
imp 2897 8433
all 8434
all 8435
imp 2286 111
all 8437
all 8438
* 329 30
s 8440
= 1806 8441
imp 8442 6
all 8443
imp 8444 6
* 2 8441
+ 8446 221
= 10 8447
imp 8448 6
all 8449
imp 8450 6
imp 8451 6
imp 8445 8452
imp 8453 6
imp 8454 6
imp 8439 8455
imp 8456 6
imp 8457 6
imp 70 8458
imp 8459 6
imp 8460 6
all 8461
imp 8462 6
imp 8463 6
all 8464
imp 8465 6
= 1001 211
imp 8467 6
all 8468
imp 8469 6
imp 8470 1941
all 8471
all 8472
all 8473
imp 8474 6
imp 8466 8475
imp 8476 6
imp 8477 6
imp 8436 8478
imp 8479 6
imp 8480 6
imp 8415 8481
imp 8482 6
imp 8483 6
imp 8370 8484
imp 8485 6
imp 8486 6
all 8487
imp 8488 6
imp 8489 6
all 8490
imp 8491 6
imp 8492 6
all 8493
imp 8494 6
imp 8495 6
all 8496
imp 8497 6
imp 4717 2011
all 8499
all 8500
imp 4717 2050
all 8502
all 8503
imp 4717 2110
all 8505
all 8506
= 116 221
imp 8508 6
all 8509
imp 8510 6
imp 8511 2214
all 8512
all 8513
all 8514
all 8515
all 8516
imp 8517 6
imp 4720 8518
imp 8519 6
imp 8520 6
imp 8507 8521
imp 8522 6
imp 8523 6
imp 8504 8524
imp 8525 6
imp 8526 6
imp 8501 8527
imp 8528 6
imp 8529 6
imp 8498 8530
imp 8531 6
spec 8359 2 1678
mp 8498 1678 1678
mp 8501 1678 1678
mp 8504 1678 1678
mp 8507 1678 1678
mp 4720 1678 1678
imp 1373 8060
all 8539
all 8540
imp 1373 8072
all 8542
all 8543
imp 1373 8084
all 8545
all 8546
= 13 1552
imp 8548 6
all 8549
imp 8550 6
imp 8551 6
imp 1550 8552
imp 8553 6
imp 8554 8095
imp 1373 8555
all 8556
all 8557
= 177 1637
imp 8559 6
all 8560
imp 8561 6
imp 8562 6
imp 1635 8563
imp 8564 6
imp 8565 1649
imp 8138 8566
imp 8123 8567
imp 8111 8568
imp 1590 8569
all 8570
all 8571
all 8572
all 8573
all 8574
imp 8558 8575
imp 8547 8576
imp 8544 8577
imp 8541 8578
all 8579
imp 1373 7852
all 8581
all 8582
imp 1373 7864
all 8584
all 8585
imp 1448 7882
imp 1373 8587
all 8588
all 8589
imp 1559 7894
imp 1373 8591
all 8592
all 8593
* 115 258
s 8595
= 12 8596
imp 8597 6
all 8598
imp 8599 6
* 2 8596
+ 8601 10
= 326 8602
imp 8603 6
all 8604
imp 8605 6
imp 8606 6
imp 8600 8607
imp 8608 6
imp 8609 1650
imp 7922 8610
imp 7910 8611
imp 1590 8612
all 8613
all 8614
all 8615
all 8616
all 8617
imp 8594 8618
imp 8590 8619
imp 8586 8620
imp 8583 8621
all 8622
all 8623
imp 1373 7590
all 8625
all 8626
imp 1373 7617
all 8628
all 8629
= 71 1495
imp 8631 6
all 8632
imp 8633 6
imp 8634 6
imp 1493 8635
imp 8636 6
imp 8637 2010
imp 1373 8638
all 8639
all 8640
imp 1559 2049
imp 1373 8642
all 8643
all 8644
= 4 1622
imp 8646 6
all 8647
imp 8648 6
imp 8649 6
imp 1620 8650
imp 8651 6
imp 8652 1650
imp 7655 8653
imp 7640 8654
imp 1590 8655
all 8656
all 8657
all 8658
all 8659
all 8660
imp 8645 8661
imp 8641 8662
imp 8630 8663
imp 8627 8664
all 8665
all 8666
all 8667
imp 1373 7285
all 8669
all 8670
imp 7843 7315
imp 1373 8672
all 8673
all 8674
imp 1502 1429
imp 1373 8676
all 8677
all 8678
imp 1559 1483
imp 1373 8680
all 8681
all 8682
imp 7387 1651
imp 7372 8684
imp 1590 8685
all 8686
all 8687
all 8688
all 8689
all 8690
imp 8683 8691
imp 8679 8692
imp 8675 8693
imp 8671 8694
all 8695
all 8696
all 8697
all 8698
imp 1373 6953
all 8700
all 8701
= 566 1441
imp 8703 6
all 8704
imp 8705 6
imp 8706 6
imp 1439 8707
imp 8708 6
imp 8709 6976
imp 1373 8710
all 8711
all 8712
= 194 1522
imp 8714 6
all 8715
imp 8716 6
imp 8717 6
imp 1521 8718
imp 8719 6
imp 8720 1342
imp 8721 6
imp 8722 6
imp 6995 8723
imp 8724 6
imp 8725 6
all 8726
imp 8727 6
imp 8728 6
all 8729
imp 8730 6
imp 1502 8731
imp 1373 8732
all 8733
all 8734
= 194 1306
imp 8736 6
all 8737
imp 8738 6
imp 8739 6
imp 1304 8740
imp 8741 6
imp 8742 7022
imp 8743 6
imp 8744 6
all 8745
imp 8746 6
imp 8747 6
all 8748
imp 8749 6
imp 1559 8750
imp 1373 8751
all 8752
all 8753
imp 7061 1651
imp 7046 8755
imp 1590 8756
all 8757
all 8758
all 8759
all 8760
all 8761
imp 8754 8762
imp 8735 8763
imp 8713 8764
imp 8702 8765
all 8766
all 8767
all 8768
all 8769
all 8770
imp 8188 6630
imp 1373 8772
all 8773
all 8774
imp 1448 6669
imp 1373 8776
all 8777
all 8778
imp 7307 1532
imp 8780 6
imp 8781 6
all 8782
imp 8783 6
imp 8784 6
all 8785
imp 8786 6
imp 1502 8787
imp 1373 8788
all 8789
all 8790
imp 1313 7276
imp 8792 6
imp 8793 6
all 8794
imp 8795 6
imp 8796 6
all 8797
imp 8798 6
imp 1559 8799
imp 1373 8800
all 8801
all 8802
imp 6741 1651
imp 6726 8804
imp 1590 8805
all 8806
all 8807
all 8808
all 8809
all 8810
imp 8803 8811
imp 8791 8812
imp 8779 8813
imp 8775 8814
all 8815
all 8816
all 8817
all 8818
all 8819
all 8820
= 1031 1381
imp 8822 6
all 8823
imp 8824 6
imp 8825 6
imp 1379 8826
imp 8827 6
imp 8828 6269
imp 1373 8829
all 8830
all 8831
imp 1448 6308
imp 1373 8833
all 8834
all 8835
= 328 1510
imp 8837 6
all 8838
imp 8839 6
imp 8840 6
imp 1508 8841
imp 8842 6
imp 8843 1532
imp 8844 6
imp 8845 6
all 8846
imp 8847 6
imp 8848 6
all 8849
imp 8850 6
imp 1502 8851
imp 1373 8852
all 8853
all 8854
= 328 1564
imp 8856 6
all 8857
imp 8858 6
imp 8859 6
imp 1563 8860
imp 8861 6
imp 8862 1342
imp 8863 6
imp 8864 6
imp 1313 8865
imp 8866 6
imp 8867 6
all 8868
imp 8869 6
imp 8870 6
all 8871
imp 8872 6
imp 1559 8873
imp 1373 8874
all 8875
all 8876
imp 6342 1651
imp 6327 8878
imp 1590 8879
all 8880
all 8881
all 8882
all 8883
all 8884
imp 8877 8885
imp 8855 8886
imp 8836 8887
imp 8832 8888
all 8889
all 8890
all 8891
all 8892
all 8893
all 8894
all 8895
imp 5910 6661
imp 8897 6
imp 8898 6
all 8899
imp 8900 6
imp 8901 6
all 8902
imp 8903 6
imp 1388 8904
imp 1373 8905
all 8906
all 8907
imp 6604 5954
imp 8909 6
imp 8910 6
all 8911
imp 8912 6
imp 8913 6
all 8914
imp 8915 6
imp 1448 8916
imp 1373 8917
all 8918
all 8919
= 3 1889
imp 8921 6
all 8922
imp 8923 6
+ 1895 0
= 1894 8925
imp 8926 6
all 8927
imp 8928 6
imp 8929 6
imp 8924 8930
imp 8931 6
imp 8932 1651
imp 5978 8933
imp 1590 8934
all 8935
all 8936
all 8937
all 8938
all 8939
imp 1586 8940
imp 1544 8941
imp 8920 8942
imp 8908 8943
all 8944
all 8945
all 8946
all 8947
all 8948
all 8949
all 8950
all 8951
= 1894 1411
imp 8953 6
all 8954
imp 8955 6
imp 8956 6
imp 1409 8957
imp 8958 6
imp 8959 1342
imp 8960 6
imp 8961 6
imp 5612 8962
imp 8963 6
imp 8964 6
all 8965
imp 8966 6
imp 8967 6
all 8968
imp 8969 6
imp 1388 8970
imp 1373 8971
all 8972
all 8973
= 1894 1453
imp 8975 6
all 8976
imp 8977 6
imp 8978 6
imp 1452 8979
imp 8980 6
imp 8981 5639
imp 8982 6
imp 8983 6
all 8984
imp 8985 6
imp 8986 6
all 8987
imp 8988 6
imp 1448 8989
imp 1373 8990
all 8991
all 8992
= 331 1607
imp 8994 6
all 8995
imp 8996 6
imp 8997 6
imp 1606 8998
imp 8999 6
imp 9000 1651
imp 5666 9001
imp 1590 9002
all 9003
all 9004
all 9005
all 9006
all 9007
imp 1586 9008
imp 1544 9009
imp 8993 9010
imp 8974 9011
all 9012
all 9013
all 9014
all 9015
all 9016
all 9017
all 9018
all 9019
all 9020
* 160 1845
s 9022
= 12 9023
imp 9024 6
all 9025
imp 9026 6
* 2 9023
+ 9028 10
= 3060 9029
imp 9030 6
all 9031
imp 9032 6
imp 9033 6
imp 9027 9034
imp 9035 6
imp 9036 1421
imp 9037 6
imp 9038 6
all 9039
imp 9040 6
imp 9041 6
all 9042
imp 9043 6
imp 1388 9044
imp 1373 9045
all 9046
all 9047
= 32 9023
imp 9049 6
all 9050
imp 9051 6
+ 9028 30
= 3060 9053
imp 9054 6
all 9055
imp 9056 6
imp 9057 6
imp 9052 9058
imp 9059 6
imp 9060 1342
imp 9061 6
imp 9062 6
imp 1460 9063
imp 9064 6
imp 9065 6
all 9066
imp 9067 6
imp 9068 6
all 9069
imp 9070 6
imp 1448 9071
imp 1373 9072
all 9073
all 9074
= 161 7487
imp 9076 6
all 9077
imp 9078 6
+ 7492 33
= 1713 9080
imp 9081 6
all 9082
imp 9083 6
imp 9084 6
imp 9079 9085
imp 9086 6
imp 9087 1652
imp 1590 9088
all 9089
all 9090
all 9091
all 9092
all 9093
imp 1586 9094
imp 1544 9095
imp 9075 9096
imp 9048 9097
all 9098
all 9099
all 9100
all 9101
all 9102
all 9103
all 9104
all 9105
all 9106
all 9107
= 1713 1396
imp 9109 6
all 9110
imp 9111 6
imp 9112 6
imp 1394 9113
imp 9114 6
imp 9115 1421
imp 9116 6
imp 9117 6
all 9118
imp 9119 6
imp 9120 6
all 9121
imp 9122 6
imp 1388 9123
imp 1373 9124
all 9125
all 9126
= 1713 1465
imp 9128 6
all 9129
imp 9130 6
imp 9131 6
imp 1464 9132
imp 9133 6
imp 9134 1342
imp 9135 6
imp 9136 6
imp 1460 9137
imp 9138 6
imp 9139 6
all 9140
imp 9141 6
imp 9142 6
all 9143
imp 9144 6
imp 1448 9145
imp 1373 9146
all 9147
all 9148
= 2295 1595
imp 9150 6
all 9151
imp 9152 6
imp 9153 6
imp 1594 9154
imp 9155 6
imp 9156 1652
imp 1590 9157
all 9158
all 9159
all 9160
all 9161
all 9162
imp 1586 9163
imp 1544 9164
imp 9149 9165
imp 9127 9166
all 9167
all 9168
all 9169
all 9170
all 9171
all 9172
all 9173
all 9174
all 9175
all 9176
all 9177
mp 1676 1678 1678
spec 1675 258 9179
spec 9178 71 9180
spec 9108 177 9181
spec 9021 117 9182
spec 8952 20 9183
spec 8896 13 9184
spec 8821 40 9185
spec 8771 33 9186
spec 8699 0 9187
spec 8668 10 9188
spec 8624 30 9189
spec 8580 2 9190
spec 1663 4 9191
mp 8501 9192 1678
mp 8504 9193 1678
mp 8507 9194 1678
mp 4720 9195 1678
mp 8517 8538 9196
intro 9197
mp 8520 8537 9198
intro 9199
mp 8523 8536 9200
intro 9201
mp 8526 8535 9202
intro 9203
mp 8529 8534 9204
intro 9205
mp 8532 8533 9206
intro 9207
mp 8361 8362 9208
intro 9209
mp 8168 8169 9210
intro 9211
mp 7962 7963 9212
intro 9213
mp 7690 7691 9214
intro 9215
mp 7425 7426 9216
intro 9217
mp 7102 7103 9218
intro 9219
mp 6785 6786 9220
intro 9221
mp 6389 6390 9222
intro 9223
mp 6035 6036 9224
intro 9225
mp 5718 5719 9226
intro 9227
mp 5471 5472 9228
intro 9229
mp 5258 5259 9230
intro 9231
mp 5162 1678 9232
intro 9233
gen 9234
mp 4722 1678 9235
intro 9236
dne 9237
mp 4944 1678 9238
intro 9239
gen 9240
mp 4725 4726 9241
intro 9242
dne 9243
mp 4713 1678 9244
intro 9245
gen 9246
mp 4273 1678 9247
intro 9248
dne 9249
mp 4495 1678 9250
intro 9251
gen 9252
mp 4276 4277 9253
intro 9254
dne 9255
mp 4268 1678 9256
intro 9257
gen 9258
mp 3787 1678 9259
intro 9260
dne 9261
mp 4050 1678 9262
intro 9263
gen 9264
mp 3790 3832 9265
intro 9266
dne 9267
mp 3782 1678 9268
intro 9269
gen 9270
mp 3238 1678 9271
intro 9272
dne 9273
mp 3553 1678 9274
intro 9275
gen 9276
mp 3241 3324 9277
intro 9278
dne 9279
mp 3202 1678 9280
intro 9281
gen 9282
mp 1279 1678 9283
intro 9284
dne 9285
mp 2973 1678 9286
intro 9287
gen 9288
mp 1282 1678 9289
intro 9290
dne 9291
mp 2740 1678 9292
intro 9293
gen 9294
mp 1285 1678 9295
intro 9296
dne 9297
mp 2508 1678 9298
intro 9299
gen 9300
mp 1288 1678 9301
intro 9302
dne 9303
mp 2274 1678 9304
intro 9305
gen 9306
mp 1291 1680 9307
intro 9308
dne 9309
gen 9310
intro 9311
intro 9312
intro 9313
intro 9314
intro 1678
mp 1677 9315 9316
intro 9317
mp 1369 9318 9316
intro 9319
mp 1294 9320 9316"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
