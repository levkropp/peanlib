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
= 1001 177
imp 1294 6
all 1295
imp 1296 6
* 115 4
s 1298
= 12 1299
imp 1300 6
all 1301
imp 1302 6
* 2 1299
+ 1304 10
= 566 1305
imp 1306 6
all 1307
imp 1308 6
imp 1309 6
imp 1303 1310
imp 1311 6
imp 1312 1151
imp 1313 6
imp 1314 6
all 1315
imp 1316 6
imp 1317 6
all 1318
imp 1319 6
imp 1320 528
imp 1321 6
imp 1322 6
imp 193 1323
imp 1324 6
imp 1325 6
all 1326
imp 1327 6
imp 1328 6
all 1329
imp 1330 6
imp 1024 1331
all 1332
imp 1333 6
imp 1020 1334
imp 1335 6
imp 1336 6
imp 159 1337
imp 1338 6
imp 1339 6
all 1340
imp 1341 6
imp 1342 6
all 1343
imp 1344 6
* 115 258
s 1346
= 12 1347
imp 1348 6
all 1349
imp 1350 6
* 2 1347
+ 1352 10
= 326 1353
imp 1354 6
all 1355
imp 1356 6
imp 1357 6
imp 1351 1358
imp 1359 6
imp 1360 1151
imp 1361 6
imp 1362 6
all 1363
imp 1364 6
imp 1365 6
all 1366
imp 1367 6
imp 1368 528
imp 1369 6
imp 1370 6
imp 193 1371
imp 1372 6
imp 1373 6
all 1374
imp 1375 6
imp 1376 6
all 1377
imp 1378 6
imp 1024 1379
all 1380
imp 1381 6
imp 1196 1382
imp 1383 6
imp 1384 6
imp 159 1385
imp 1386 6
imp 1387 6
all 1388
imp 1389 6
imp 1390 6
all 1391
imp 1392 6
* 10 20
+ 2 1394
= 30 1395
imp 1393 1396
imp 1345 1397
imp 1297 1398
all 1399
all 1400
all 1401
imp 1277 1402
all 1403
all 1404
all 1405
all 1406
all 1407
all 1408
s 54
s 1410
s 1411
= 1001 1412
imp 1413 6
all 1414
imp 1415 6
imp 210 1151
imp 1417 6
imp 1418 6
all 1419
imp 1420 6
imp 1421 6
all 1422
imp 1423 6
imp 1424 528
imp 1425 6
imp 1426 6
imp 193 1427
imp 1428 6
imp 1429 6
all 1430
imp 1431 6
imp 1432 6
all 1433
imp 1434 6
imp 1024 1435
all 1436
imp 1437 6
imp 1020 1438
imp 1439 6
imp 1440 6
imp 159 1441
imp 1442 6
imp 1443 6
all 1444
imp 1445 6
imp 1446 6
all 1447
imp 1448 6
imp 581 1151
imp 1450 6
imp 1451 6
all 1452
imp 1453 6
imp 1454 6
all 1455
imp 1456 6
imp 1457 528
imp 1458 6
imp 1459 6
imp 193 1460
imp 1461 6
imp 1462 6
all 1463
imp 1464 6
imp 1465 6
all 1466
imp 1467 6
imp 1024 1468
all 1469
imp 1470 6
imp 1196 1471
imp 1472 6
imp 1473 6
imp 159 1474
imp 1475 6
imp 1476 6
all 1477
imp 1478 6
imp 1479 6
all 1480
imp 1481 6
* 10 40
+ 2 1483
= 30 1484
imp 1482 1485
imp 1449 1486
imp 1416 1487
all 1488
all 1489
all 1490
* 53 13
s 1492
= 12 1493
imp 1494 6
all 1495
imp 1496 6
* 2 1493
+ 1498 10
= 20 1499
imp 1500 6
all 1501
imp 1502 6
imp 1503 6
imp 1497 1504
imp 1505 6
* 53 33
s 1507
= 32 1508
imp 1509 6
all 1510
imp 1511 6
* 2 1508
+ 1513 30
= 40 1514
imp 1515 6
all 1516
imp 1517 6
imp 1518 6
imp 1512 1519
imp 1520 6
+ 51 56
* 53 2
+ 51 1523
* 53 10
+ 1524 1525
= 1522 1526
imp 1521 1527
imp 1506 1528
imp 1491 1529
all 1530
all 1531
all 1532
all 1533
all 1534
all 1535
all 1536
* 115 1031
s 1538
= 12 1539
imp 1540 6
all 1541
imp 1542 6
* 2 1539
+ 1544 10
= 221 1545
imp 1546 6
all 1547
imp 1548 6
imp 1549 6
imp 1543 1550
imp 1551 6
imp 1552 1151
imp 1553 6
imp 1554 6
all 1555
imp 1556 6
imp 1557 6
all 1558
imp 1559 6
imp 1560 528
imp 1561 6
imp 1562 6
imp 193 1563
imp 1564 6
imp 1565 6
all 1566
imp 1567 6
imp 1568 6
all 1569
imp 1570 6
imp 1024 1571
all 1572
imp 1573 6
imp 1020 1574
imp 1575 6
imp 1576 6
imp 159 1577
imp 1578 6
imp 1579 6
all 1580
imp 1581 6
imp 1582 6
all 1583
imp 1584 6
imp 1196 1438
imp 1586 6
imp 1587 6
imp 159 1588
imp 1589 6
imp 1590 6
all 1591
imp 1592 6
imp 1593 6
all 1594
imp 1595 6
imp 1596 1396
imp 1585 1597
imp 1416 1598
all 1599
all 1600
all 1601
* 53 117
s 1603
= 161 1604
imp 1605 6
all 1606
imp 1607 6
* 2 1604
+ 1609 33
= 177 1610
imp 1611 6
all 1612
imp 1613 6
imp 1614 6
imp 1608 1615
imp 1616 6
* 54 117
s 1618
= 3 1619
imp 1620 6
all 1621
imp 1622 6
* 2 1619
+ 1624 0
= 177 1625
imp 1626 6
all 1627
imp 1628 6
imp 1629 6
imp 1623 1630
imp 1631 6
* 54 13
s 1633
= 32 1634
imp 1635 6
all 1636
imp 1637 6
* 2 1634
+ 1639 30
= 20 1640
imp 1641 6
all 1642
imp 1643 6
imp 1644 6
imp 1638 1645
imp 1646 6
* 53 0
+ 51 1648
* 54 10
+ 1649 1650
* 54 2
+ 1522 1652
* 54 33
+ 1653 1654
= 1651 1655
imp 1647 1656
imp 1506 1657
imp 1632 1658
imp 1617 1659
imp 1602 1660
all 1661
all 1662
all 1663
all 1664
all 1665
all 1666
all 1667
all 1668
all 1669
* 115 328
s 1671
= 12 1672
imp 1673 6
all 1674
imp 1675 6
* 2 1672
+ 1677 10
= 211 1678
imp 1679 6
all 1680
imp 1681 6
imp 1682 6
imp 1676 1683
imp 1684 6
imp 1685 1151
imp 1686 6
imp 1687 6
all 1688
imp 1689 6
imp 1690 6
all 1691
imp 1692 6
imp 1693 528
imp 1694 6
imp 1695 6
imp 193 1696
imp 1697 6
imp 1698 6
all 1699
imp 1700 6
imp 1701 6
all 1702
imp 1703 6
imp 1024 1704
all 1705
imp 1706 6
imp 1020 1707
imp 1708 6
imp 1709 6
imp 159 1710
imp 1711 6
imp 1712 6
all 1713
imp 1714 6
imp 1715 6
all 1716
imp 1717 6
imp 1196 1574
imp 1719 6
imp 1720 6
imp 159 1721
imp 1722 6
imp 1723 6
all 1724
imp 1725 6
imp 1726 6
all 1727
imp 1728 6
* 10 177
+ 2 1730
= 30 1731
imp 1729 1732
imp 1718 1733
imp 1416 1734
all 1735
all 1736
all 1737
* 53 71
s 1739
= 220 1740
imp 1741 6
all 1742
imp 1743 6
* 2 1740
+ 1745 13
= 258 1746
imp 1747 6
all 1748
imp 1749 6
imp 1750 6
imp 1744 1751
imp 1752 6
* 54 71
s 1754
= 116 1755
imp 1756 6
all 1757
imp 1758 6
* 2 1755
+ 1760 40
= 258 1761
imp 1762 6
all 1763
imp 1764 6
imp 1765 6
imp 1759 1766
imp 1767 6
* 1410 71
s 1769
= 161 1770
imp 1771 6
all 1772
imp 1773 6
* 2 1770
+ 1775 33
= 258 1776
imp 1777 6
all 1778
imp 1779 6
imp 1780 6
imp 1774 1781
imp 1782 6
= 3 1604
imp 1784 6
all 1785
imp 1786 6
+ 1609 0
= 177 1788
imp 1789 6
all 1790
imp 1791 6
imp 1792 6
imp 1787 1793
imp 1794 6
= 12 1619
imp 1796 6
all 1797
imp 1798 6
+ 1624 10
= 177 1800
imp 1801 6
all 1802
imp 1803 6
imp 1804 6
imp 1799 1805
imp 1806 6
* 1410 117
s 1808
= 32 1809
imp 1810 6
all 1811
imp 1812 6
* 2 1809
+ 1814 30
= 177 1815
imp 1816 6
all 1817
imp 1818 6
imp 1819 6
imp 1813 1820
imp 1821 6
* 53 40
+ 51 1823
* 1410 33
+ 1824 1825
* 1410 0
+ 1826 1827
+ 51 1525
* 1410 30
+ 1829 1830
* 1410 2
+ 1831 1832
* 1410 13
+ 1833 1834
= 1828 1835
imp 1822 1836
imp 1807 1837
imp 1795 1838
imp 1783 1839
imp 1768 1840
imp 1753 1841
imp 1738 1842
all 1843
all 1844
all 1845
all 1846
all 1847
all 1848
all 1849
all 1850
all 1851
all 1852
all 1853
v n22
* 115 1855
s 1856
= 12 1857
imp 1858 6
all 1859
imp 1860 6
* 2 1857
+ 1862 10
= 340 1863
imp 1864 6
all 1865
imp 1866 6
imp 1867 6
imp 1861 1868
imp 1869 6
imp 1870 1151
imp 1871 6
imp 1872 6
all 1873
imp 1874 6
imp 1875 6
all 1876
imp 1877 6
imp 1878 528
imp 1879 6
imp 1880 6
imp 193 1881
imp 1882 6
imp 1883 6
all 1884
imp 1885 6
imp 1886 6
all 1887
imp 1888 6
imp 1024 1889
all 1890
imp 1891 6
imp 1020 1892
imp 1893 6
imp 1894 6
imp 159 1895
imp 1896 6
imp 1897 6
all 1898
imp 1899 6
imp 1900 6
all 1901
imp 1902 6
imp 1196 1707
imp 1904 6
imp 1905 6
imp 159 1906
imp 1907 6
imp 1908 6
all 1909
imp 1910 6
imp 1911 6
all 1912
imp 1913 6
imp 1914 1247
imp 1903 1915
imp 1416 1916
all 1917
all 1918
all 1919
+ 118 2
* 53 326
s 1922
= 1921 1923
imp 1924 6
all 1925
imp 1926 6
* 2 1923
+ 1928 117
= 4 1929
imp 1930 6
all 1931
imp 1932 6
imp 1933 6
imp 1927 1934
imp 1935 6
* 54 326
s 1937
= 666 1938
imp 1939 6
all 1940
imp 1941 6
* 2 1938
+ 1943 20
= 4 1944
imp 1945 6
all 1946
imp 1947 6
imp 1948 6
imp 1942 1949
imp 1950 6
* 1410 326
s 1952
= 220 1953
imp 1954 6
all 1955
imp 1956 6
* 2 1953
+ 1958 13
= 4 1959
imp 1960 6
all 1961
imp 1962 6
imp 1963 6
imp 1957 1964
imp 1965 6
* 1411 326
s 1967
= 116 1968
imp 1969 6
all 1970
imp 1971 6
* 2 1968
+ 1973 40
= 4 1974
imp 1975 6
all 1976
imp 1977 6
imp 1978 6
imp 1972 1979
imp 1980 6
= 161 1740
imp 1982 6
all 1983
imp 1984 6
+ 1745 33
= 258 1986
imp 1987 6
all 1988
imp 1989 6
imp 1990 6
imp 1985 1991
imp 1992 6
= 3 1755
imp 1994 6
all 1995
imp 1996 6
+ 1760 0
= 258 1998
imp 1999 6
all 2000
imp 2001 6
imp 2002 6
imp 1997 2003
imp 2004 6
= 12 1770
imp 2006 6
all 2007
imp 2008 6
+ 1775 10
= 258 2010
imp 2011 6
all 2012
imp 2013 6
imp 2014 6
imp 2009 2015
imp 2016 6
* 1411 71
s 2018
= 32 2019
imp 2020 6
all 2021
imp 2022 6
* 2 2019
+ 2024 30
= 258 2025
imp 2026 6
all 2027
imp 2028 6
imp 2029 6
imp 2023 2030
imp 2031 6
* 53 20
+ 51 2033
* 1411 13
+ 2034 2035
s 1412
* 2037 40
+ 2036 2038
* 1411 33
+ 2039 2040
* 1411 10
+ 1649 2042
* 2037 30
+ 2043 2044
* 1411 2
+ 2045 2046
* 1411 117
+ 2047 2048
= 2041 2049
imp 2032 2050
imp 2017 2051
imp 2005 2052
imp 1993 2053
imp 1981 2054
imp 1966 2055
imp 1951 2056
imp 1936 2057
imp 1920 2058
all 2059
all 2060
all 2061
all 2062
all 2063
all 2064
all 2065
all 2066
all 2067
all 2068
all 2069
all 2070
all 2071
v n24
* 115 2073
s 2074
= 12 2075
imp 2076 6
all 2077
imp 2078 6
* 2 2075
+ 2080 10
= 331 2081
imp 2082 6
all 2083
imp 2084 6
imp 2085 6
imp 2079 2086
imp 2087 6
imp 2088 1151
imp 2089 6
imp 2090 6
all 2091
imp 2092 6
imp 2093 6
all 2094
imp 2095 6
imp 2096 528
imp 2097 6
imp 2098 6
imp 193 2099
imp 2100 6
imp 2101 6
all 2102
imp 2103 6
imp 2104 6
all 2105
imp 2106 6
imp 1024 2107
all 2108
imp 2109 6
imp 1020 2110
imp 2111 6
imp 2112 6
imp 159 2113
imp 2114 6
imp 2115 6
all 2116
imp 2117 6
imp 2118 6
all 2119
imp 2120 6
imp 1196 1892
imp 2122 6
imp 2123 6
imp 159 2124
imp 2125 6
imp 2126 6
all 2127
imp 2128 6
imp 2129 6
all 2130
imp 2131 6
* 10 4
+ 2 2133
= 30 2134
imp 2132 2135
imp 2121 2136
imp 1416 2137
all 2138
all 2139
all 2140
* 53 566
s 2142
= 1041 2143
imp 2144 6
all 2145
imp 2146 6
* 2 2143
+ 2148 71
= 377 2149
imp 2150 6
all 2151
imp 2152 6
imp 2153 6
imp 2147 2154
imp 2155 6
+ 698 2
* 54 566
s 2158
= 2157 2159
imp 2160 6
all 2161
imp 2162 6
* 2 2159
+ 2164 177
= 377 2165
imp 2166 6
all 2167
imp 2168 6
imp 2169 6
imp 2163 2170
imp 2171 6
* 1410 566
s 2173
= 1921 2174
imp 2175 6
all 2176
imp 2177 6
* 2 2174
+ 2179 117
= 377 2180
imp 2181 6
all 2182
imp 2183 6
imp 2184 6
imp 2178 2185
imp 2186 6
* 1411 566
s 2188
= 666 2189
imp 2190 6
all 2191
imp 2192 6
* 2 2189
+ 2194 20
= 377 2195
imp 2196 6
all 2197
imp 2198 6
imp 2199 6
imp 2193 2200
imp 2201 6
* 1412 566
s 2203
= 220 2204
imp 2205 6
all 2206
imp 2207 6
* 2 2204
+ 2209 13
= 377 2210
imp 2211 6
all 2212
imp 2213 6
imp 2214 6
imp 2208 2215
imp 2216 6
= 116 1923
imp 2218 6
all 2219
imp 2220 6
+ 1928 40
= 4 2222
imp 2223 6
all 2224
imp 2225 6
imp 2226 6
imp 2221 2227
imp 2228 6
= 161 1938
imp 2230 6
all 2231
imp 2232 6
+ 1943 33
= 4 2234
imp 2235 6
all 2236
imp 2237 6
imp 2238 6
imp 2233 2239
imp 2240 6
= 3 1953
imp 2242 6
all 2243
imp 2244 6
+ 1958 0
= 4 2246
imp 2247 6
all 2248
imp 2249 6
imp 2250 6
imp 2245 2251
imp 2252 6
= 12 1968
imp 2254 6
all 2255
imp 2256 6
+ 1973 10
= 4 2258
imp 2259 6
all 2260
imp 2261 6
imp 2262 6
imp 2257 2263
imp 2264 6
* 1412 326
s 2266
= 32 2267
imp 2268 6
all 2269
imp 2270 6
* 2 2267
+ 2272 30
= 4 2273
imp 2274 6
all 2275
imp 2276 6
imp 2277 6
imp 2271 2278
imp 2279 6
* 53 177
+ 51 2281
* 1412 117
+ 2282 2283
s 2037
s 2285
s 2286
s 2287
* 2288 20
+ 2284 2289
* 2288 13
+ 2290 2291
* 1412 40
+ 2292 2293
+ 51 1507
* 1412 0
+ 2295 2296
* 2288 10
+ 2297 2298
* 2288 30
+ 2299 2300
* 1412 2
+ 2301 2302
* 1412 71
+ 2303 2304
= 2294 2305
imp 2280 2306
imp 2265 2307
imp 2253 2308
imp 2241 2309
imp 2229 2310
imp 2217 2311
imp 2202 2312
imp 2187 2313
imp 2172 2314
imp 2156 2315
imp 2141 2316
all 2317
all 2318
all 2319
all 2320
all 2321
all 2322
all 2323
all 2324
all 2325
all 2326
all 2327
all 2328
all 2329
all 2330
all 2331
+ 2 10
= 30 2333
imp 1527 2334
all 2335
all 2336
all 2337
+ 30 33
= 0 2339
+ 1652 33
= 1650 2341
imp 2340 2342
imp 1656 2343
all 2344
all 2345
all 2346
all 2347
all 2348
+ 10 13
= 40 2350
* 54 30
+ 2352 13
= 1654 2353
* 2037 0
* 2037 2
+ 2356 13
= 2355 2357
imp 2354 2358
imp 2351 2359
imp 1836 2360
all 2361
all 2362
all 2363
all 2364
all 2365
all 2366
all 2367
+ 0 117
= 20 2369
+ 1650 117
= 1633 2371
+ 2044 117
= 2038 2373
= 33 2
imp 2374 2375
imp 2372 2376
imp 2370 2377
imp 2050 2378
all 2379
all 2380
all 2381
all 2382
all 2383
all 2384
all 2385
all 2386
all 2387
+ 33 71
= 177 2389
* 54 0
+ 2391 71
= 1618 2392
* 2037 20
* 2037 10
+ 2395 71
= 2394 2396
= 13 30
s 2288
s 2399
s 2400
s 2401
s 2402
s 2403
s 2404
s 2405
s 2406
s 2407
s 2408
s 2409
s 2410
s 2411
s 2412
s 2413
s 2414
s 2415
s 2416
s 2417
* 2418 40
+ 2419 71
* 2418 2
= 2420 2421
imp 2398 2422
imp 2397 2423
imp 2393 2424
imp 2390 2425
imp 2306 2426
all 2427
all 2428
all 2429
all 2430
all 2431
all 2432
all 2433
all 2434
all 2435
all 2436
all 2437
= 3 1412
imp 2439 6
all 2440
imp 2441 6
imp 2442 641
all 2443
all 2444
all 2445
= 12 1412
imp 2447 6
all 2448
imp 2449 6
* 11 221
s 2451
= 32 2452
imp 2453 6
all 2454
imp 2455 6
* 2 2452
+ 2457 30
= 328 2458
imp 2459 6
all 2460
imp 2461 6
imp 2462 6
imp 2456 2463
imp 2464 6
imp 2450 111
all 2466
all 2467
s 2044
= 666 2469
imp 2470 6
all 2471
imp 2472 6
* 2 2469
+ 2474 20
= 10 2475
imp 2476 6
all 2477
imp 2478 6
imp 2479 6
imp 2473 2480
imp 2481 6
imp 2482 6
imp 2468 2483
imp 2484 6
imp 2485 6
imp 70 2486
imp 2487 6
imp 2488 6
all 2489
imp 2490 6
imp 2491 6
all 2492
imp 2493 6
imp 2494 880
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
imp 2508 6
all 2509
imp 2510 6
imp 2465 2511
imp 2450 2512
all 2513
all 2514
* 11 201
s 2516
= 32 2517
imp 2518 6
all 2519
imp 2520 6
* 2 2517
+ 2522 30
= 1031 2523
imp 2524 6
all 2525
imp 2526 6
imp 2527 6
imp 2521 2528
imp 2529 6
imp 2494 943
imp 2531 6
imp 2532 6
all 2533
imp 2534 6
imp 2535 6
all 2536
imp 2537 6
imp 2538 6
all 2539
imp 2540 6
imp 2541 6
all 2542
imp 2543 6
imp 2544 6
all 2545
imp 2546 6
imp 2530 2547
imp 2450 2548
all 2549
all 2550
s 211
+ 2552 2
= 2553 2469
imp 2554 6
all 2555
imp 2556 6
+ 2474 211
= 10 2558
imp 2559 6
all 2560
imp 2561 6
imp 2562 6
imp 2557 2563
imp 2564 6
imp 2565 6
imp 2468 2566
imp 2567 6
imp 2568 6
imp 70 2569
imp 2570 6
imp 2571 6
all 2572
imp 2573 6
imp 2574 6
all 2575
imp 2576 6
v n27
* 115 2578
s 2579
= 12 2580
imp 2581 6
all 2582
imp 2583 6
v n28
* 2 2580
+ 2586 10
= 2585 2587
imp 2588 6
all 2589
imp 2590 6
imp 2591 6
imp 2584 2592
imp 2593 6
imp 2594 1151
imp 2595 6
imp 2596 6
all 2597
imp 2598 6
imp 2599 6
all 2600
imp 2601 6
imp 2602 528
imp 2603 6
imp 2604 6
imp 193 2605
imp 2606 6
imp 2607 6
all 2608
imp 2609 6
imp 2610 6
all 2611
imp 2612 6
imp 1024 2613
all 2614
imp 2615 6
imp 1020 2616
imp 2617 6
imp 2618 6
imp 159 2619
imp 2620 6
imp 2621 6
all 2622
imp 2623 6
imp 2624 6
all 2625
imp 2626 6
* 115 331
s 2628
= 12 2629
imp 2630 6
all 2631
imp 2632 6
v n26
* 2 2629
+ 2635 10
= 2634 2636
imp 2637 6
all 2638
imp 2639 6
imp 2640 6
imp 2633 2641
imp 2642 6
imp 2643 1151
imp 2644 6
imp 2645 6
all 2646
imp 2647 6
imp 2648 6
all 2649
imp 2650 6
imp 2651 528
imp 2652 6
imp 2653 6
imp 193 2654
imp 2655 6
imp 2656 6
all 2657
imp 2658 6
imp 2659 6
all 2660
imp 2661 6
imp 1024 2662
all 2663
imp 2664 6
imp 1196 2665
imp 2666 6
imp 2667 6
imp 159 2668
imp 2669 6
imp 2670 6
all 2671
imp 2672 6
imp 2673 6
all 2674
imp 2675 6
* 10 211
+ 2 2677
= 30 2678
imp 2676 2679
imp 2627 2680
imp 1416 2681
all 2682
all 2683
all 2684
imp 2685 6
imp 2577 2686
imp 2687 6
imp 2688 6
imp 2551 2689
imp 2690 6
imp 2691 6
imp 2515 2692
imp 2693 6
imp 2694 6
imp 2446 2695
imp 2696 6
imp 2697 6
all 2698
imp 2699 6
imp 2700 6
all 2701
imp 2702 6
imp 2703 6
all 2704
imp 2705 6
imp 2706 6
all 2707
imp 2708 6
* 53 4
s 2710
= 1041 2711
imp 2712 6
all 2713
imp 2714 6
* 2 2711
+ 2716 71
= 566 2717
imp 2718 6
all 2719
imp 2720 6
imp 2721 6
imp 2715 2722
imp 2723 6
* 54 4
s 2725
= 2157 2726
imp 2727 6
all 2728
imp 2729 6
* 2 2726
+ 2731 177
= 566 2732
imp 2733 6
all 2734
imp 2735 6
imp 2736 6
imp 2730 2737
imp 2738 6
* 1410 4
s 2740
= 1921 2741
imp 2742 6
all 2743
imp 2744 6
* 2 2741
+ 2746 117
= 566 2747
imp 2748 6
all 2749
imp 2750 6
imp 2751 6
imp 2745 2752
imp 2753 6
* 1411 4
s 2755
= 666 2756
imp 2757 6
all 2758
imp 2759 6
* 2 2756
+ 2761 20
= 566 2762
imp 2763 6
all 2764
imp 2765 6
imp 2766 6
imp 2760 2767
imp 2768 6
* 1412 4
s 2770
= 220 2771
imp 2772 6
all 2773
imp 2774 6
* 2 2771
+ 2776 13
= 566 2777
imp 2778 6
all 2779
imp 2780 6
imp 2781 6
imp 2775 2782
imp 2783 6
* 53 258
s 2785
= 116 2786
imp 2787 6
all 2788
imp 2789 6
* 2 2786
+ 2791 40
= 326 2792
imp 2793 6
all 2794
imp 2795 6
imp 2796 6
imp 2790 2797
imp 2798 6
* 54 258
s 2800
= 161 2801
imp 2802 6
all 2803
imp 2804 6
* 2 2801
+ 2806 33
= 326 2807
imp 2808 6
all 2809
imp 2810 6
imp 2811 6
imp 2805 2812
imp 2813 6
* 1410 258
s 2815
= 3 2816
imp 2817 6
all 2818
imp 2819 6
* 2 2816
+ 2821 0
= 326 2822
imp 2823 6
all 2824
imp 2825 6
imp 2826 6
imp 2820 2827
imp 2828 6
* 1411 258
s 2830
= 12 2831
imp 2832 6
all 2833
imp 2834 6
* 2 2831
+ 2836 10
= 326 2837
imp 2838 6
all 2839
imp 2840 6
imp 2841 6
imp 2835 2842
imp 2843 6
* 1412 258
s 2845
= 32 2846
imp 2847 6
all 2848
imp 2849 6
* 2 2846
+ 2851 30
= 326 2852
imp 2853 6
all 2854
imp 2855 6
imp 2856 6
imp 2850 2857
imp 2858 6
+ 33 566
= 177 2860
+ 2391 566
= 1618 2862
+ 2395 566
= 2394 2864
+ 2419 566
= 2866 2421
imp 2867 6
imp 2398 2868
imp 2869 6
imp 2870 6
imp 2865 2871
imp 2872 6
imp 2873 6
imp 2863 2874
imp 2875 6
imp 2876 6
imp 2861 2877
imp 2878 6
imp 2879 6
imp 2859 2880
imp 2881 6
imp 2882 6
imp 2844 2883
imp 2884 6
imp 2885 6
imp 2829 2886
imp 2887 6
imp 2888 6
imp 2814 2889
imp 2890 6
imp 2891 6
imp 2799 2892
imp 2893 6
imp 2894 6
imp 2784 2895
imp 2896 6
imp 2897 6
imp 2769 2898
imp 2899 6
imp 2900 6
imp 2754 2901
imp 2902 6
imp 2903 6
imp 2739 2904
imp 2905 6
imp 2906 6
imp 2724 2907
imp 2908 6
imp 2909 6
imp 2709 2910
imp 2911 6
imp 2912 6
all 2913
imp 2914 6
imp 2915 6
all 2916
imp 2917 6
imp 2918 6
all 2919
imp 2920 6
imp 2921 6
all 2922
imp 2923 6
imp 2924 6
all 2925
imp 2926 6
imp 2927 6
all 2928
imp 2929 6
imp 2930 6
all 2931
imp 2932 6
imp 2933 6
all 2934
imp 2935 6
imp 2936 6
all 2937
imp 2938 6
imp 2939 6
all 2940
imp 2941 6
imp 2942 6
all 2943
imp 2944 6
imp 2945 6
all 2946
imp 2947 6
imp 2948 6
all 2949
imp 2950 6
imp 2951 6
all 2952
imp 2953 6
imp 2954 6
all 2955
imp 2956 6
imp 2438 2957
imp 2388 2958
imp 2368 2959
imp 2349 2960
imp 2338 2961
imp 2332 2962
imp 2072 2963
imp 1854 2964
imp 1670 2965
imp 1537 2966
imp 1409 2967
imp 1293 2968"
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
v n3
s 114
+ 115 1
v n13
= 116 117
imp 118 77
all 119
imp 120 77
v n6
* 115 122
s 123
= 87 124
imp 125 77
all 126
imp 127 77
v n7
* 1 124
+ 130 17
= 129 131
imp 132 77
all 133
imp 134 77
imp 135 77
imp 128 136
imp 137 77
v n4
* 115 139
s 140
= 7 141
imp 142 77
all 143
imp 144 77
v n5
* 1 141
+ 147 5
= 146 148
imp 149 77
all 150
imp 151 77
imp 152 77
imp 145 153
imp 154 77
= 47 0
s 39
+ 157 1
* 39 5
s 159
= 158 160
imp 161 77
all 162
imp 163 77
* 1 160
+ 165 39
= 17 166
imp 167 77
all 168
imp 169 77
imp 170 77
imp 164 171
imp 172 77
v n10
s 174
= 87 175
imp 176 77
all 177
imp 178 77
* 86 114
s 180
= 7 181
imp 182 77
all 183
imp 184 77
* 1 181
+ 186 5
= 139 187
imp 188 77
all 189
imp 190 77
imp 191 77
imp 185 192
imp 193 77
* 86 5
s 195
+ 196 1
s 86
* 198 114
s 199
= 197 200
imp 201 77
all 202
imp 203 77
* 1 200
+ 205 195
= 139 206
imp 207 77
all 208
imp 209 77
imp 210 77
imp 204 211
imp 212 77
imp 194 213
imp 179 214
all 215
all 216
s 146
+ 218 1
v n8
s 220
s 221
* 222 5
s 223
= 219 224
imp 225 77
all 226
imp 227 77
* 1 224
+ 229 146
= 17 230
imp 231 77
all 232
imp 233 77
imp 234 77
imp 228 235
imp 236 77
imp 237 77
imp 217 238
imp 239 77
imp 240 77
imp 173 241
imp 242 77
imp 243 77
all 244
imp 245 77
imp 246 77
all 247
imp 248 77
+ 39 1
= 250 160
imp 251 77
all 252
imp 253 77
+ 165 0
= 17 255
imp 256 77
all 257
imp 258 77
imp 259 77
imp 254 260
imp 261 77
s 139
+ 263 1
* 221 5
s 265
= 264 266
imp 267 77
all 268
imp 269 77
* 1 266
+ 271 139
= 17 272
imp 273 77
all 274
imp 275 77
imp 276 77
imp 270 277
imp 278 77
v n9
= 7 280
imp 281 77
all 282
imp 283 77
= 87 141
imp 285 77
all 286
imp 287 77
+ 147 17
= 146 289
imp 290 77
all 291
imp 292 77
imp 293 77
imp 288 294
imp 295 77
v n16
* 218 297
s 298
= 87 299
imp 300 77
all 301
imp 302 77
v n17
* 1 299
+ 305 17
= 304 306
imp 307 77
all 308
imp 309 77
imp 310 77
imp 303 311
imp 312 77
v n21
= 87 314
imp 315 77
all 316
imp 317 77
imp 318 214
all 319
all 320
s 122
+ 322 1
v n19
s 324
* 325 5
s 326
= 323 327
imp 328 77
all 329
imp 330 77
* 1 327
+ 332 122
= 17 333
imp 334 77
all 335
imp 336 77
imp 337 77
imp 331 338
imp 339 77
imp 340 77
imp 321 341
imp 342 77
imp 343 77
imp 173 344
imp 345 77
imp 346 77
all 347
imp 348 77
imp 349 77
all 350
imp 351 77
s 117
= 87 353
imp 354 77
all 355
imp 356 77
imp 357 214
all 358
all 359
v n11
s 361
s 362
* 363 5
s 364
= 219 365
imp 366 77
all 367
imp 368 77
* 1 365
+ 370 146
= 17 371
imp 372 77
all 373
imp 374 77
imp 375 77
imp 369 376
imp 377 77
imp 378 77
imp 360 379
imp 380 77
imp 381 77
imp 173 382
imp 383 77
imp 384 77
all 385
imp 386 77
imp 387 77
all 388
imp 389 77
= 17 0
= 5 0
imp 391 392
= 250 114
imp 394 77
all 395
imp 396 77
= 7 139
imp 398 77
all 399
imp 400 77
* 114 17
+ 402 1
= 403 139
imp 404 77
imp 401 405
imp 406 77
imp 407 77
all 408
imp 409 77
imp 397 410
imp 411 77
imp 393 412
imp 413 77
s 304
s 415
+ 416 1
= 417 280
imp 418 77
all 419
imp 420 77
imp 421 95
+ 280 1
= 423 415
imp 424 77
all 425
imp 426 77
v n12
+ 428 114
v n20
s 430
= 429 431
v n25
s 433
= 87 434
imp 435 77
all 436
imp 437 77
imp 438 214
all 439
all 440
v n23
s 442
s 443
* 444 5
s 445
= 219 446
imp 447 77
all 448
imp 449 77
* 1 446
+ 451 146
= 17 452
imp 453 77
all 454
imp 455 77
imp 456 77
imp 450 457
imp 458 77
imp 459 77
imp 441 460
imp 461 77
imp 462 77
imp 173 463
imp 464 77
imp 465 77
all 466
imp 467 77
imp 468 77
all 469
imp 470 77
= 87 304
imp 472 77
all 473
imp 474 77
imp 475 214
all 476
all 477
v n15
s 479
* 480 5
s 481
= 264 482
imp 483 77
all 484
imp 485 77
* 1 482
+ 487 139
= 17 488
imp 489 77
all 490
imp 491 77
imp 492 77
imp 486 493
imp 494 77
imp 495 77
imp 478 496
imp 497 77
imp 498 77
imp 173 499
imp 500 77
imp 501 77
all 502
imp 503 77
imp 504 77
all 505
imp 506 77
= 87 220
imp 508 77
all 509
imp 510 77
imp 511 214
all 512
all 513
* 322 5
s 515
= 116 516
imp 517 77
all 518
imp 519 77
* 1 516
+ 521 114
= 17 522
imp 523 77
all 524
imp 525 77
imp 526 77
imp 520 527
imp 528 77
imp 529 77
imp 514 530
imp 531 77
imp 532 77
imp 173 533
imp 534 77
imp 535 77
all 536
imp 537 77
imp 538 77
all 539
imp 540 77
* 47 139
= 542 17
imp 543 77
imp 541 544
imp 545 77
imp 546 77
imp 507 547
imp 548 77
imp 549 77
imp 471 550
imp 551 77
imp 552 77
imp 432 553
imp 554 77
imp 555 77
all 556
imp 557 77
imp 558 77
all 559
imp 560 77
imp 561 77
all 562
imp 563 77
imp 564 77
all 565
imp 566 77
imp 427 567
imp 568 77
imp 422 569
imp 570 77
= 139 47
imp 572 77
imp 571 573
imp 574 77
imp 575 77
imp 414 576
imp 577 77
imp 578 77
imp 390 579
imp 580 77
imp 581 77
imp 352 582
imp 583 77
imp 584 77
all 585
imp 586 77
imp 587 77
all 588
imp 589 77
imp 590 77
all 591
imp 592 77
imp 593 77
all 594
imp 595 77
= 17 52
imp 597 77
imp 596 598
imp 599 77
imp 600 77
imp 313 601
imp 602 77
imp 603 77
all 604
imp 605 77
imp 606 77
all 607
imp 608 77
s 18
+ 610 1
s 115
* 612 139
s 613
= 611 614
imp 615 77
all 616
imp 617 77
* 1 614
+ 619 18
= 146 620
imp 621 77
all 622
imp 623 77
imp 624 77
imp 618 625
imp 626 77
imp 627 77
imp 609 628
imp 629 77
imp 630 77
imp 296 631
imp 632 77
imp 633 77
all 634
imp 635 77
imp 636 77
all 637
imp 638 77
imp 284 639
all 640
imp 641 77
imp 279 642
imp 643 77
imp 644 77
imp 262 645
imp 646 77
imp 647 77
all 648
imp 649 77
imp 650 77
all 651
imp 652 77
= 116 266
imp 654 77
all 655
imp 656 77
+ 271 114
= 17 658
imp 659 77
all 660
imp 661 77
imp 662 77
imp 657 663
imp 664 77
v n14
* 218 666
s 667
= 87 668
imp 669 77
all 670
imp 671 77
* 1 668
+ 673 17
= 479 674
imp 675 77
all 676
imp 677 77
imp 678 77
imp 672 679
imp 680 77
imp 681 601
imp 682 77
imp 683 77
all 684
imp 685 77
imp 686 77
all 687
imp 688 77
imp 689 628
imp 690 77
imp 691 77
imp 296 692
imp 693 77
imp 694 77
all 695
imp 696 77
imp 697 77
all 698
imp 699 77
imp 284 700
all 701
imp 702 77
imp 665 703
imp 704 77
imp 705 77
imp 262 706
imp 707 77
imp 708 77
all 709
imp 710 77
imp 711 77
all 712
imp 713 77
+ 139 5
+ 114 25
= 715 716
imp 717 77
imp 714 718
imp 719 77
imp 720 77
imp 653 721
imp 722 77
imp 723 77
imp 249 724
imp 725 77
imp 726 77
all 727
imp 728 77
imp 729 77
all 730
imp 731 77
imp 732 77
all 733
imp 734 77
imp 735 77
imp 156 736
imp 737 77
imp 155 738
imp 138 739
imp 121 740
all 741
all 742
all 743
= 87 428
imp 745 77
all 746
imp 747 77
* 86 280
s 749
= 7 750
imp 751 77
all 752
imp 753 77
* 1 750
+ 755 5
= 174 756
imp 757 77
all 758
imp 759 77
imp 760 77
imp 754 761
imp 762 77
s 129
+ 764 1
= 765 327
imp 766 77
all 767
imp 768 77
+ 332 129
= 17 770
imp 771 77
all 772
imp 773 77
imp 774 77
imp 769 775
imp 776 77
imp 777 77
imp 321 778
imp 779 77
imp 780 77
imp 173 781
imp 782 77
imp 783 77
all 784
imp 785 77
imp 786 77
all 787
imp 788 77
= 87 362
imp 790 77
all 791
imp 792 77
imp 793 214
all 794
all 795
s 280
s 797
* 798 5
s 799
= 323 800
imp 801 77
all 802
imp 803 77
* 1 800
+ 805 122
= 17 806
imp 807 77
all 808
imp 809 77
imp 810 77
imp 804 811
imp 812 77
imp 813 77
imp 796 814
imp 815 77
imp 816 77
imp 173 817
imp 818 77
imp 819 77
all 820
imp 821 77
imp 822 77
all 823
imp 824 77
= 114 0
imp 826 391
= 250 139
imp 828 77
all 829
imp 830 77
= 7 146
imp 832 77
all 833
imp 834 77
* 139 114
+ 836 1
= 837 146
imp 838 77
imp 835 839
imp 840 77
imp 841 77
all 842
imp 843 77
imp 831 844
imp 845 77
imp 827 846
imp 847 77
= 765 129
imp 849 77
all 850
imp 851 77
imp 852 392
+ 129 1
= 854 129
imp 855 77
all 856
imp 857 77
+ 174 114
= 859 174
= 87 479
imp 861 77
all 862
imp 863 77
imp 864 214
all 865
all 866
* 353 5
s 868
= 219 869
imp 870 77
all 871
imp 872 77
* 1 869
+ 874 146
= 17 875
imp 876 77
all 877
imp 878 77
imp 879 77
imp 873 880
imp 881 77
imp 882 77
imp 867 883
imp 884 77
imp 885 77
imp 173 886
imp 887 77
imp 888 77
all 889
imp 890 77
imp 891 77
all 892
imp 893 77
= 264 869
imp 895 77
all 896
imp 897 77
+ 874 139
= 17 899
imp 900 77
all 901
imp 902 77
imp 903 77
imp 898 904
imp 905 77
imp 906 77
imp 867 907
imp 908 77
imp 909 77
imp 173 910
imp 911 77
imp 912 77
all 913
imp 914 77
imp 915 77
all 916
imp 917 77
* 47 146
= 919 17
imp 920 77
imp 541 921
imp 922 77
imp 923 77
imp 918 924
imp 925 77
imp 926 77
imp 894 927
imp 928 77
imp 929 77
imp 860 930
imp 931 77
imp 932 77
all 933
imp 934 77
imp 935 77
all 936
imp 937 77
imp 938 77
all 939
imp 940 77
imp 941 77
all 942
imp 943 77
imp 858 944
imp 945 77
imp 853 946
imp 947 77
* 764 174
s 949
= 7 950
imp 951 77
all 952
imp 953 77
* 1 950
+ 955 5
= 361 956
imp 957 77
all 958
imp 959 77
imp 960 77
imp 954 961
imp 962 77
= 146 70
imp 964 77
imp 963 965
imp 966 77
imp 967 77
imp 948 968
imp 969 77
imp 970 77
imp 848 971
imp 972 77
imp 973 77
imp 825 974
imp 975 77
imp 976 77
imp 789 977
imp 978 77
imp 979 77
all 980
imp 981 77
imp 982 77
all 983
imp 984 77
imp 985 77
all 986
imp 987 77
imp 988 77
all 989
imp 990 77
imp 991 77
all 992
imp 993 77
imp 763 994
imp 748 995
all 996
all 997
* 86 129
s 999
= 7 1000
imp 1001 77
all 1002
imp 1003 77
* 1 1000
+ 1005 5
= 220 1006
imp 1007 77
all 1008
imp 1009 77
imp 1010 77
imp 1004 1011
imp 1012 77
* 764 220
s 1014
= 7 1015
imp 1016 77
all 1017
imp 1018 77
* 1 1015
+ 1020 5
= 280 1021
imp 1022 77
all 1023
imp 1024 77
imp 1025 77
imp 1019 1026
imp 1027 77
imp 1028 965
imp 1029 77
imp 1030 77
imp 948 1031
imp 1032 77
imp 1033 77
imp 848 1034
imp 1035 77
imp 1036 77
imp 825 1037
imp 1038 77
imp 1039 77
imp 789 1040
imp 1041 77
imp 1042 77
all 1043
imp 1044 77
imp 1045 77
all 1046
imp 1047 77
imp 1048 77
all 1049
imp 1050 77
imp 1051 77
all 1052
imp 1053 77
imp 1054 77
all 1055
imp 1056 77
imp 1013 1057
imp 748 1058
all 1059
all 1060
= 87 666
imp 1062 77
all 1063
imp 1064 77
imp 1065 214
all 1066
all 1067
+ 362 1
s 428
* 1070 5
s 1071
= 1069 1072
imp 1073 77
all 1074
imp 1075 77
* 1 1072
+ 1077 361
= 17 1078
imp 1079 77
all 1080
imp 1081 77
imp 1082 77
imp 1076 1083
imp 1084 77
imp 1085 77
imp 1068 1086
imp 1087 77
imp 1088 77
imp 173 1089
imp 1090 77
imp 1091 77
all 1092
imp 1093 77
imp 1094 77
all 1095
imp 1096 77
+ 114 1
= 1098 117
imp 1099 77
all 1100
imp 1101 77
* 218 5
s 1103
= 264 1104
imp 1105 77
all 1106
imp 1107 77
* 1 1104
+ 1109 139
= 17 1110
imp 1111 77
all 1112
imp 1113 77
imp 1114 77
imp 1108 1115
imp 1116 77
= 7 122
imp 1118 77
all 1119
imp 1120 77
* 218 304
s 1122
= 87 1123
imp 1124 77
all 1125
imp 1126 77
v n18
* 1 1123
+ 1129 17
= 1128 1130
imp 1131 77
all 1132
imp 1133 77
imp 1134 77
imp 1127 1135
imp 1136 77
+ 175 1
= 1138 146
imp 1139 77
all 1140
imp 1141 77
imp 1142 95
+ 146 1
= 1144 174
imp 1145 77
all 1146
imp 1147 77
+ 220 114
= 1149 117
= 87 1128
imp 1151 77
all 1152
imp 1153 77
imp 1154 214
all 1155
all 1156
s 297
* 1158 5
s 1159
= 219 1160
imp 1161 77
all 1162
imp 1163 77
* 1 1160
+ 1165 146
= 17 1166
imp 1167 77
all 1168
imp 1169 77
imp 1170 77
imp 1164 1171
imp 1172 77
imp 1173 77
imp 1157 1174
imp 1175 77
imp 1176 77
imp 173 1177
imp 1178 77
imp 1179 77
all 1180
imp 1181 77
imp 1182 77
all 1183
imp 1184 77
= 87 117
imp 1186 77
all 1187
imp 1188 77
imp 1189 214
all 1190
all 1191
* 362 5
s 1193
= 264 1194
imp 1195 77
all 1196
imp 1197 77
* 1 1194
+ 1199 139
= 17 1200
imp 1201 77
all 1202
imp 1203 77
imp 1204 77
imp 1198 1205
imp 1206 77
imp 1207 77
imp 1192 1208
imp 1209 77
imp 1210 77
imp 173 1211
imp 1212 77
imp 1213 77
all 1214
imp 1215 77
imp 1216 77
all 1217
imp 1218 77
imp 1219 547
imp 1220 77
imp 1221 77
imp 1185 1222
imp 1223 77
imp 1224 77
imp 1150 1225
imp 1226 77
imp 1227 77
all 1228
imp 1229 77
imp 1230 77
all 1231
imp 1232 77
imp 1233 77
all 1234
imp 1235 77
imp 1236 77
all 1237
imp 1238 77
imp 1148 1239
imp 1240 77
imp 1143 1241
imp 1242 77
= 17 47
imp 1244 77
imp 1243 1245
imp 1246 77
imp 1247 77
imp 1137 1248
imp 1249 77
imp 1250 77
all 1251
imp 1252 77
imp 1253 77
all 1254
imp 1255 77
imp 1256 628
imp 1257 77
imp 1258 77
imp 296 1259
imp 1260 77
imp 1261 77
all 1262
imp 1263 77
imp 1264 77
all 1265
imp 1266 77
imp 1121 1267
all 1268
imp 1269 77
imp 1117 1270
imp 1271 77
imp 1272 77
imp 262 1273
imp 1274 77
imp 1275 77
all 1276
imp 1277 77
imp 1278 77
all 1279
imp 1280 77
= 116 1104
imp 1282 77
all 1283
imp 1284 77
+ 1109 114
= 17 1286
imp 1287 77
all 1288
imp 1289 77
imp 1290 77
imp 1285 1291
imp 1292 77
* 218 479
s 1294
= 87 1295
imp 1296 77
all 1297
imp 1298 77
* 1 1295
+ 1300 17
= 297 1301
imp 1302 77
all 1303
imp 1304 77
imp 1305 77
imp 1299 1306
imp 1307 77
imp 1308 1248
imp 1309 77
imp 1310 77
all 1311
imp 1312 77
imp 1313 77
all 1314
imp 1315 77
imp 1316 628
imp 1317 77
imp 1318 77
imp 296 1319
imp 1320 77
imp 1321 77
all 1322
imp 1323 77
imp 1324 77
all 1325
imp 1326 77
imp 1121 1327
all 1328
imp 1329 77
imp 1293 1330
imp 1331 77
imp 1332 77
imp 262 1333
imp 1334 77
imp 1335 77
all 1336
imp 1337 77
imp 1338 77
all 1339
imp 1340 77
* 17 361
+ 1 1342
= 5 1343
imp 1341 1344
imp 1281 1345
imp 1102 1346
all 1347
all 1348
all 1349
imp 1350 77
imp 1097 1351
imp 1352 77
imp 1353 77
imp 1061 1354
imp 1355 77
imp 1356 77
imp 998 1357
imp 1358 77
imp 1359 77
imp 744 1360
imp 1361 77
imp 1362 77
all 1363
imp 1364 77
imp 1365 77
all 1366
imp 1367 77
imp 1368 77
all 1369
imp 1370 77
imp 1371 77
all 1372
imp 1373 77
imp 1374 77
all 1375
imp 1376 77
imp 1377 77
all 1378
imp 1379 77
imp 1380 77
all 1381
imp 1382 77
imp 1383 77
all 1384
imp 1385 77
imp 1386 77
all 1387
imp 1388 77
all 1389
imp 1390 1390
= 250 6
imp 1392 77
all 1393
imp 1394 77
all 1395
= 7 115
imp 1397 77
all 1398
imp 1399 77
* 115 1
+ 1401 5
= 1402 17
imp 1403 77
all 1404
imp 1405 77
imp 1406 77
imp 1400 1407
imp 1408 77
imp 1409 77
all 1410
imp 1411 77
all 1412
all 1413
* 181 1
+ 1415 5
= 1416 139
imp 1417 77
all 1418
imp 1419 77
imp 1420 77
imp 185 1421
imp 1422 77
imp 1423 194
all 1424
all 1425
all 1426
all 1427
imp 194 77
all 1429
imp 1430 77
all 1431
all 1432
all 1433
= 1098 280
imp 1435 77
all 1436
imp 1437 77
* 218 117
s 1439
= 87 1440
imp 1441 77
all 1442
imp 1443 77
* 1 1440
+ 1445 17
= 666 1446
imp 1447 77
all 1448
imp 1449 77
imp 1450 77
imp 1444 1451
imp 1452 77
imp 1453 1248
imp 1454 77
imp 1455 77
all 1456
imp 1457 77
imp 1458 77
all 1459
imp 1460 77
imp 1461 628
imp 1462 77
imp 1463 77
imp 296 1464
imp 1465 77
imp 1466 77
all 1467
imp 1468 77
imp 1469 77
all 1470
imp 1471 77
imp 1121 1472
all 1473
imp 1474 77
imp 1117 1475
imp 1476 77
imp 1477 77
imp 262 1478
imp 1479 77
imp 1480 77
all 1481
imp 1482 77
imp 1483 77
all 1484
imp 1485 77
* 218 361
s 1487
= 87 1488
imp 1489 77
all 1490
imp 1491 77
* 1 1488
+ 1493 17
= 428 1494
imp 1495 77
all 1496
imp 1497 77
imp 1498 77
imp 1492 1499
imp 1500 77
imp 1501 1248
imp 1502 77
imp 1503 77
all 1504
imp 1505 77
imp 1506 77
all 1507
imp 1508 77
imp 1509 628
imp 1510 77
imp 1511 77
imp 296 1512
imp 1513 77
imp 1514 77
all 1515
imp 1516 77
imp 1517 77
all 1518
imp 1519 77
imp 1121 1520
all 1521
imp 1522 77
imp 1293 1523
imp 1524 77
imp 1525 77
imp 262 1526
imp 1527 77
imp 1528 77
all 1529
imp 1530 77
imp 1531 77
all 1532
imp 1533 77
* 17 129
+ 1 1535
= 5 1536
imp 1534 1537
imp 1486 1538
imp 1438 1539
all 1540
all 1541
all 1542
imp 1374 1543
all 1544
all 1545
all 1546
all 1547
all 1548
all 1549
imp 1550 1550
s 157
s 1552
s 1553
= 1098 1554
imp 1555 77
all 1556
imp 1557 77
imp 313 1248
imp 1559 77
imp 1560 77
all 1561
imp 1562 77
imp 1563 77
all 1564
imp 1565 77
imp 1566 628
imp 1567 77
imp 1568 77
imp 296 1569
imp 1570 77
imp 1571 77
all 1572
imp 1573 77
imp 1574 77
all 1575
imp 1576 77
imp 1121 1577
all 1578
imp 1579 77
imp 1117 1580
imp 1581 77
imp 1582 77
imp 262 1583
imp 1584 77
imp 1585 77
all 1586
imp 1587 77
imp 1588 77
all 1589
imp 1590 77
imp 681 1248
imp 1592 77
imp 1593 77
all 1594
imp 1595 77
imp 1596 77
all 1597
imp 1598 77
imp 1599 628
imp 1600 77
imp 1601 77
imp 296 1602
imp 1603 77
imp 1604 77
all 1605
imp 1606 77
imp 1607 77
all 1608
imp 1609 77
imp 1121 1610
all 1611
imp 1612 77
imp 1293 1613
imp 1614 77
imp 1615 77
imp 262 1616
imp 1617 77
imp 1618 77
all 1619
imp 1620 77
imp 1621 77
all 1622
imp 1623 77
* 17 146
+ 1 1625
= 5 1626
imp 1624 1627
imp 1591 1628
imp 1558 1629
all 1630
all 1631
all 1632
* 39 122
s 1634
= 87 1635
imp 1636 77
all 1637
imp 1638 77
* 1 1635
+ 1640 17
= 129 1641
imp 1642 77
all 1643
imp 1644 77
imp 1645 77
imp 1639 1646
imp 1647 77
* 39 139
s 1649
= 7 1650
imp 1651 77
all 1652
imp 1653 77
* 1 1650
+ 1655 5
= 146 1656
imp 1657 77
all 1658
imp 1659 77
imp 1660 77
imp 1654 1661
imp 1662 77
+ 0 159
+ 0 43
* 39 17
+ 1665 1666
= 1664 1667
imp 1663 1668
imp 1648 1669
imp 1633 1670
all 1671
all 1672
all 1673
all 1674
all 1675
all 1676
all 1677
imp 1678 1678
* 218 1128
s 1680
= 87 1681
imp 1682 77
all 1683
imp 1684 77
* 1 1681
+ 1686 17
= 324 1687
imp 1688 77
all 1689
imp 1690 77
imp 1691 77
imp 1685 1692
imp 1693 77
imp 1694 1248
imp 1695 77
imp 1696 77
all 1697
imp 1698 77
imp 1699 77
all 1700
imp 1701 77
imp 1702 628
imp 1703 77
imp 1704 77
imp 296 1705
imp 1706 77
imp 1707 77
all 1708
imp 1709 77
imp 1710 77
all 1711
imp 1712 77
imp 1121 1713
all 1714
imp 1715 77
imp 1117 1716
imp 1717 77
imp 1718 77
imp 262 1719
imp 1720 77
imp 1721 77
all 1722
imp 1723 77
imp 1724 77
all 1725
imp 1726 77
imp 1293 1580
imp 1728 77
imp 1729 77
imp 262 1730
imp 1731 77
imp 1732 77
all 1733
imp 1734 77
imp 1735 77
all 1736
imp 1737 77
imp 1738 1537
imp 1727 1739
imp 1558 1740
all 1741
all 1742
all 1743
* 39 220
s 1745
= 264 1746
imp 1747 77
all 1748
imp 1749 77
* 1 1746
+ 1751 139
= 280 1752
imp 1753 77
all 1754
imp 1755 77
imp 1756 77
imp 1750 1757
imp 1758 77
* 157 220
s 1760
= 116 1761
imp 1762 77
all 1763
imp 1764 77
* 1 1761
+ 1766 114
= 280 1767
imp 1768 77
all 1769
imp 1770 77
imp 1771 77
imp 1765 1772
imp 1773 77
* 157 122
s 1775
= 7 1776
imp 1777 77
all 1778
imp 1779 77
* 1 1776
+ 1781 5
= 129 1782
imp 1783 77
all 1784
imp 1785 77
imp 1786 77
imp 1780 1787
imp 1788 77
* 39 114
+ 0 1790
* 157 17
+ 1791 1792
* 157 1
+ 1664 1794
* 157 139
+ 1795 1796
= 1793 1797
imp 1789 1798
imp 1648 1799
imp 1774 1800
imp 1759 1801
imp 1744 1802
all 1803
all 1804
all 1805
all 1806
all 1807
all 1808
all 1809
all 1810
all 1811
imp 1812 1812
* 218 430
s 1814
= 87 1815
imp 1816 77
all 1817
imp 1818 77
* 1 1815
+ 1820 17
= 314 1821
imp 1822 77
all 1823
imp 1824 77
imp 1825 77
imp 1819 1826
imp 1827 77
imp 1828 1248
imp 1829 77
imp 1830 77
all 1831
imp 1832 77
imp 1833 77
all 1834
imp 1835 77
imp 1836 628
imp 1837 77
imp 1838 77
imp 296 1839
imp 1840 77
imp 1841 77
all 1842
imp 1843 77
imp 1844 77
all 1845
imp 1846 77
imp 1121 1847
all 1848
imp 1849 77
imp 1117 1850
imp 1851 77
imp 1852 77
imp 262 1853
imp 1854 77
imp 1855 77
all 1856
imp 1857 77
imp 1858 77
all 1859
imp 1860 77
imp 1293 1716
imp 1862 77
imp 1863 77
imp 262 1864
imp 1865 77
imp 1866 77
all 1867
imp 1868 77
imp 1869 77
all 1870
imp 1871 77
* 17 280
+ 1 1873
= 5 1874
imp 1872 1875
imp 1861 1876
imp 1558 1877
all 1878
all 1879
all 1880
* 39 174
s 1882
= 323 1883
imp 1884 77
all 1885
imp 1886 77
* 1 1883
+ 1888 122
= 361 1889
imp 1890 77
all 1891
imp 1892 77
imp 1893 77
imp 1887 1894
imp 1895 77
* 157 174
s 1897
= 219 1898
imp 1899 77
all 1900
imp 1901 77
* 1 1898
+ 1903 146
= 361 1904
imp 1905 77
all 1906
imp 1907 77
imp 1908 77
imp 1902 1909
imp 1910 77
* 1552 174
s 1912
= 264 1913
imp 1914 77
all 1915
imp 1916 77
* 1 1913
+ 1918 139
= 361 1919
imp 1920 77
all 1921
imp 1922 77
imp 1923 77
imp 1917 1924
imp 1925 77
= 116 1746
imp 1927 77
all 1928
imp 1929 77
+ 1751 114
= 280 1931
imp 1932 77
all 1933
imp 1934 77
imp 1935 77
imp 1930 1936
imp 1937 77
= 87 1761
imp 1939 77
all 1940
imp 1941 77
+ 1766 17
= 280 1943
imp 1944 77
all 1945
imp 1946 77
imp 1947 77
imp 1942 1948
imp 1949 77
* 1552 220
s 1951
= 7 1952
imp 1953 77
all 1954
imp 1955 77
* 1 1952
+ 1957 5
= 280 1958
imp 1959 77
all 1960
imp 1961 77
imp 1962 77
imp 1956 1963
imp 1964 77
* 39 146
+ 0 1966
* 1552 139
+ 1967 1968
* 1552 114
+ 1969 1970
+ 0 1666
* 1552 5
+ 1972 1973
* 1552 1
+ 1974 1975
* 1552 122
+ 1976 1977
= 1971 1978
imp 1965 1979
imp 1950 1980
imp 1938 1981
imp 1926 1982
imp 1911 1983
imp 1896 1984
imp 1881 1985
all 1986
all 1987
all 1988
all 1989
all 1990
all 1991
all 1992
all 1993
all 1994
all 1995
all 1996
imp 1997 1997
v n22
* 218 1999
s 2000
= 87 2001
imp 2002 77
all 2003
imp 2004 77
* 1 2001
+ 2006 17
= 442 2007
imp 2008 77
all 2009
imp 2010 77
imp 2011 77
imp 2005 2012
imp 2013 77
imp 2014 1248
imp 2015 77
imp 2016 77
all 2017
imp 2018 77
imp 2019 77
all 2020
imp 2021 77
imp 2022 628
imp 2023 77
imp 2024 77
imp 296 2025
imp 2026 77
imp 2027 77
all 2028
imp 2029 77
imp 2030 77
all 2031
imp 2032 77
imp 1121 2033
all 2034
imp 2035 77
imp 1117 2036
imp 2037 77
imp 2038 77
imp 262 2039
imp 2040 77
imp 2041 77
all 2042
imp 2043 77
imp 2044 77
all 2045
imp 2046 77
imp 1293 1850
imp 2048 77
imp 2049 77
imp 262 2050
imp 2051 77
imp 2052 77
all 2053
imp 2054 77
imp 2055 77
all 2056
imp 2057 77
imp 2058 1344
imp 2047 2059
imp 1558 2060
all 2061
all 2062
all 2063
+ 221 1
* 39 428
s 2066
= 2065 2067
imp 2068 77
all 2069
imp 2070 77
* 1 2067
+ 2072 220
= 117 2073
imp 2074 77
all 2075
imp 2076 77
imp 2077 77
imp 2071 2078
imp 2079 77
* 157 428
s 2081
= 765 2082
imp 2083 77
all 2084
imp 2085 77
* 1 2082
+ 2087 129
= 117 2088
imp 2089 77
all 2090
imp 2091 77
imp 2092 77
imp 2086 2093
imp 2094 77
* 1552 428
s 2096
= 323 2097
imp 2098 77
all 2099
imp 2100 77
* 1 2097
+ 2102 122
= 117 2103
imp 2104 77
all 2105
imp 2106 77
imp 2107 77
imp 2101 2108
imp 2109 77
* 1553 428
s 2111
= 219 2112
imp 2113 77
all 2114
imp 2115 77
* 1 2112
+ 2117 146
= 117 2118
imp 2119 77
all 2120
imp 2121 77
imp 2122 77
imp 2116 2123
imp 2124 77
= 264 1883
imp 2126 77
all 2127
imp 2128 77
+ 1888 139
= 361 2130
imp 2131 77
all 2132
imp 2133 77
imp 2134 77
imp 2129 2135
imp 2136 77
= 116 1898
imp 2138 77
all 2139
imp 2140 77
+ 1903 114
= 361 2142
imp 2143 77
all 2144
imp 2145 77
imp 2146 77
imp 2141 2147
imp 2148 77
= 87 1913
imp 2150 77
all 2151
imp 2152 77
+ 1918 17
= 361 2154
imp 2155 77
all 2156
imp 2157 77
imp 2158 77
imp 2153 2159
imp 2160 77
* 1553 174
s 2162
= 7 2163
imp 2164 77
all 2165
imp 2166 77
* 1 2163
+ 2168 5
= 361 2169
imp 2170 77
all 2171
imp 2172 77
imp 2173 77
imp 2167 2174
imp 2175 77
* 39 129
+ 0 2177
* 1553 122
+ 2178 2179
s 1554
* 2181 146
+ 2180 2182
* 1553 139
+ 2183 2184
* 1553 17
+ 1791 2186
* 2181 5
+ 2187 2188
* 1553 1
+ 2189 2190
* 1553 220
+ 2191 2192
= 2185 2193
imp 2176 2194
imp 2161 2195
imp 2149 2196
imp 2137 2197
imp 2125 2198
imp 2110 2199
imp 2095 2200
imp 2080 2201
imp 2064 2202
all 2203
all 2204
all 2205
all 2206
all 2207
all 2208
all 2209
all 2210
all 2211
all 2212
all 2213
all 2214
all 2215
imp 2216 2216
v n24
* 218 2218
s 2219
= 87 2220
imp 2221 77
all 2222
imp 2223 77
* 1 2220
+ 2225 17
= 433 2226
imp 2227 77
all 2228
imp 2229 77
imp 2230 77
imp 2224 2231
imp 2232 77
imp 2233 1248
imp 2234 77
imp 2235 77
all 2236
imp 2237 77
imp 2238 77
all 2239
imp 2240 77
imp 2241 628
imp 2242 77
imp 2243 77
imp 296 2244
imp 2245 77
imp 2246 77
all 2247
imp 2248 77
imp 2249 77
all 2250
imp 2251 77
imp 1121 2252
all 2253
imp 2254 77
imp 1117 2255
imp 2256 77
imp 2257 77
imp 262 2258
imp 2259 77
imp 2260 77
all 2261
imp 2262 77
imp 2263 77
all 2264
imp 2265 77
imp 1293 2036
imp 2267 77
imp 2268 77
imp 262 2269
imp 2270 77
imp 2271 77
all 2272
imp 2273 77
imp 2274 77
all 2275
imp 2276 77
* 17 117
+ 1 2278
= 5 2279
imp 2277 2280
imp 2266 2281
imp 1558 2282
all 2283
all 2284
all 2285
* 39 666
s 2287
= 1138 2288
imp 2289 77
all 2290
imp 2291 77
* 1 2288
+ 2293 174
= 479 2294
imp 2295 77
all 2296
imp 2297 77
imp 2298 77
imp 2292 2299
imp 2300 77
+ 797 1
* 157 666
s 2303
= 2302 2304
imp 2305 77
all 2306
imp 2307 77
* 1 2304
+ 2309 280
= 479 2310
imp 2311 77
all 2312
imp 2313 77
imp 2314 77
imp 2308 2315
imp 2316 77
* 1552 666
s 2318
= 2065 2319
imp 2320 77
all 2321
imp 2322 77
* 1 2319
+ 2324 220
= 479 2325
imp 2326 77
all 2327
imp 2328 77
imp 2329 77
imp 2323 2330
imp 2331 77
* 1553 666
s 2333
= 765 2334
imp 2335 77
all 2336
imp 2337 77
* 1 2334
+ 2339 129
= 479 2340
imp 2341 77
all 2342
imp 2343 77
imp 2344 77
imp 2338 2345
imp 2346 77
* 1554 666
s 2348
= 323 2349
imp 2350 77
all 2351
imp 2352 77
* 1 2349
+ 2354 122
= 479 2355
imp 2356 77
all 2357
imp 2358 77
imp 2359 77
imp 2353 2360
imp 2361 77
= 219 2067
imp 2363 77
all 2364
imp 2365 77
+ 2072 146
= 117 2367
imp 2368 77
all 2369
imp 2370 77
imp 2371 77
imp 2366 2372
imp 2373 77
= 264 2082
imp 2375 77
all 2376
imp 2377 77
+ 2087 139
= 117 2379
imp 2380 77
all 2381
imp 2382 77
imp 2383 77
imp 2378 2384
imp 2385 77
= 116 2097
imp 2387 77
all 2388
imp 2389 77
+ 2102 114
= 117 2391
imp 2392 77
all 2393
imp 2394 77
imp 2395 77
imp 2390 2396
imp 2397 77
= 87 2112
imp 2399 77
all 2400
imp 2401 77
+ 2117 17
= 117 2403
imp 2404 77
all 2405
imp 2406 77
imp 2407 77
imp 2402 2408
imp 2409 77
* 1554 428
s 2411
= 7 2412
imp 2413 77
all 2414
imp 2415 77
* 1 2412
+ 2417 5
= 117 2418
imp 2419 77
all 2420
imp 2421 77
imp 2422 77
imp 2416 2423
imp 2424 77
* 39 280
+ 0 2426
* 1554 220
+ 2427 2428
s 2181
s 2430
s 2431
s 2432
* 2433 129
+ 2429 2434
* 2433 122
+ 2435 2436
* 1554 146
+ 2437 2438
+ 0 1649
* 1554 114
+ 2440 2441
* 2433 17
+ 2442 2443
* 2433 5
+ 2444 2445
* 1554 1
+ 2446 2447
* 1554 174
+ 2448 2449
= 2439 2450
imp 2425 2451
imp 2410 2452
imp 2398 2453
imp 2386 2454
imp 2374 2455
imp 2362 2456
imp 2347 2457
imp 2332 2458
imp 2317 2459
imp 2301 2460
imp 2286 2461
all 2462
all 2463
all 2464
all 2465
all 2466
all 2467
all 2468
all 2469
all 2470
all 2471
all 2472
all 2473
all 2474
all 2475
all 2476
imp 2477 2477
+ 1 17
= 5 2479
imp 1668 2480
all 2481
all 2482
all 2483
imp 2484 2484
+ 5 139
= 114 2486
+ 1794 139
= 1792 2488
imp 2487 2489
imp 1798 2490
all 2491
all 2492
all 2493
all 2494
all 2495
imp 2496 2496
+ 17 122
= 146 2498
* 157 5
+ 2500 122
= 1796 2501
* 2181 114
* 2181 1
+ 2504 122
= 2503 2505
imp 2502 2506
imp 2499 2507
imp 1979 2508
all 2509
all 2510
all 2511
all 2512
all 2513
all 2514
all 2515
imp 2516 2516
+ 114 220
= 129 2518
+ 1792 220
= 1775 2520
+ 2188 220
= 2182 2522
= 139 1
imp 2523 2524
imp 2521 2525
imp 2519 2526
imp 2194 2527
all 2528
all 2529
all 2530
all 2531
all 2532
all 2533
all 2534
all 2535
all 2536
imp 2537 2537
+ 139 174
= 280 2539
* 157 114
+ 2541 174
= 1760 2542
* 2181 129
* 2181 17
+ 2545 174
= 2544 2546
= 122 5
s 2433
s 2549
s 2550
s 2551
s 2552
s 2553
s 2554
s 2555
s 2556
s 2557
s 2558
s 2559
s 2560
s 2561
s 2562
s 2563
s 2564
s 2565
s 2566
s 2567
* 2568 146
+ 2569 174
* 2568 1
= 2570 2571
imp 2548 2572
imp 2547 2573
imp 2543 2574
imp 2540 2575
imp 2451 2576
all 2577
all 2578
all 2579
all 2580
all 2581
all 2582
all 2583
all 2584
all 2585
all 2586
all 2587
imp 2588 2588
= 116 1554
imp 2590 77
all 2591
imp 2592 77
imp 2593 740
all 2594
all 2595
all 2596
= 87 1554
imp 2598 77
all 2599
imp 2600 77
imp 2601 214
all 2602
all 2603
s 2188
= 765 2605
imp 2606 77
all 2607
imp 2608 77
* 1 2605
+ 2610 129
= 17 2611
imp 2612 77
all 2613
imp 2614 77
imp 2615 77
imp 2609 2616
imp 2617 77
imp 2618 77
imp 2604 2619
imp 2620 77
imp 2621 77
imp 173 2622
imp 2623 77
imp 2624 77
all 2625
imp 2626 77
imp 2627 77
all 2628
imp 2629 77
imp 2630 977
imp 2631 77
imp 2632 77
all 2633
imp 2634 77
imp 2635 77
all 2636
imp 2637 77
imp 2638 77
all 2639
imp 2640 77
imp 2641 77
all 2642
imp 2643 77
imp 2644 77
all 2645
imp 2646 77
imp 763 2647
imp 2601 2648
all 2649
all 2650
imp 2630 1040
imp 2652 77
imp 2653 77
all 2654
imp 2655 77
imp 2656 77
all 2657
imp 2658 77
imp 2659 77
all 2660
imp 2661 77
imp 2662 77
all 2663
imp 2664 77
imp 2665 77
all 2666
imp 2667 77
imp 1013 2668
imp 2601 2669
all 2670
all 2671
= 1069 2605
imp 2673 77
all 2674
imp 2675 77
+ 2610 361
= 17 2677
imp 2678 77
all 2679
imp 2680 77
imp 2681 77
imp 2676 2682
imp 2683 77
imp 2684 77
imp 2604 2685
imp 2686 77
imp 2687 77
imp 173 2688
imp 2689 77
imp 2690 77
all 2691
imp 2692 77
imp 2693 77
all 2694
imp 2695 77
imp 1558 1346
all 2697
all 2698
all 2699
imp 2700 77
imp 2696 2701
imp 2702 77
imp 2703 77
imp 2672 2704
imp 2705 77
imp 2706 77
imp 2651 2707
imp 2708 77
imp 2709 77
imp 2597 2710
imp 2711 77
imp 2712 77
all 2713
imp 2714 77
imp 2715 77
all 2716
imp 2717 77
imp 2718 77
all 2719
imp 2720 77
imp 2721 77
all 2722
imp 2723 77
imp 2724 77
all 2725
imp 2726 77
imp 2727 77
all 2728
imp 2729 77
imp 2730 77
all 2731
imp 2732 77
imp 2733 77
all 2734
imp 2735 77
imp 2736 77
all 2737
hyp
mp 1390 2739 2739
spec 1389 1554 2740
* 86 324
s 2742
= 7 2743
imp 2744 77
all 2745
imp 2746 77
* 1 2743
+ 2748 5
= 430 2749
imp 2750 77
all 2751
imp 2752 77
imp 2753 77
imp 2747 2754
imp 2755 77
imp 2756 2647
imp 2601 2757
all 2758
all 2759
* 86 304
s 2761
= 7 2762
imp 2763 77
all 2764
imp 2765 77
* 1 2762
+ 2767 5
= 1128 2768
imp 2769 77
all 2770
imp 2771 77
imp 2772 77
imp 2766 2773
imp 2774 77
imp 2775 2668
imp 2601 2776
all 2777
all 2778
s 314
+ 2780 1
= 2781 2605
imp 2782 77
all 2783
imp 2784 77
+ 2610 314
= 17 2786
imp 2787 77
all 2788
imp 2789 77
imp 2790 77
imp 2785 2791
imp 2792 77
imp 2793 77
imp 2604 2794
imp 2795 77
imp 2796 77
imp 173 2797
imp 2798 77
imp 2799 77
all 2800
imp 2801 77
imp 2802 77
all 2803
imp 2804 77
v n27
* 218 2806
s 2807
= 87 2808
imp 2809 77
all 2810
imp 2811 77
v n28
* 1 2808
+ 2814 17
= 2813 2815
imp 2816 77
all 2817
imp 2818 77
imp 2819 77
imp 2812 2820
imp 2821 77
imp 2822 1248
imp 2823 77
imp 2824 77
all 2825
imp 2826 77
imp 2827 77
all 2828
imp 2829 77
imp 2830 628
imp 2831 77
imp 2832 77
imp 296 2833
imp 2834 77
imp 2835 77
all 2836
imp 2837 77
imp 2838 77
all 2839
imp 2840 77
imp 1121 2841
all 2842
imp 2843 77
imp 1117 2844
imp 2845 77
imp 2846 77
imp 262 2847
imp 2848 77
imp 2849 77
all 2850
imp 2851 77
imp 2852 77
all 2853
imp 2854 77
* 218 433
s 2856
= 87 2857
imp 2858 77
all 2859
imp 2860 77
v n26
* 1 2857
+ 2863 17
= 2862 2864
imp 2865 77
all 2866
imp 2867 77
imp 2868 77
imp 2861 2869
imp 2870 77
imp 2871 1248
imp 2872 77
imp 2873 77
all 2874
imp 2875 77
imp 2876 77
all 2877
imp 2878 77
imp 2879 628
imp 2880 77
imp 2881 77
imp 296 2882
imp 2883 77
imp 2884 77
all 2885
imp 2886 77
imp 2887 77
all 2888
imp 2889 77
imp 1121 2890
all 2891
imp 2892 77
imp 1293 2893
imp 2894 77
imp 2895 77
imp 262 2896
imp 2897 77
imp 2898 77
all 2899
imp 2900 77
imp 2901 77
all 2902
imp 2903 77
* 17 314
+ 1 2905
= 5 2906
imp 2904 2907
imp 2855 2908
imp 1558 2909
all 2910
all 2911
all 2912
imp 2913 77
imp 2805 2914
imp 2915 77
imp 2916 77
imp 2779 2917
imp 2918 77
imp 2919 77
imp 2760 2920
imp 2921 77
imp 2922 77
imp 2597 2923
imp 2924 77
imp 2925 77
all 2926
imp 2927 77
imp 2928 77
all 2929
imp 2930 77
imp 2931 77
all 2932
imp 2933 77
imp 2934 77
all 2935
imp 2936 77
* 39 117
s 2938
= 1138 2939
imp 2940 77
all 2941
imp 2942 77
* 1 2939
+ 2944 174
= 666 2945
imp 2946 77
all 2947
imp 2948 77
imp 2949 77
imp 2943 2950
imp 2951 77
* 157 117
s 2953
= 2302 2954
imp 2955 77
all 2956
imp 2957 77
* 1 2954
+ 2959 280
= 666 2960
imp 2961 77
all 2962
imp 2963 77
imp 2964 77
imp 2958 2965
imp 2966 77
* 1552 117
s 2968
= 2065 2969
imp 2970 77
all 2971
imp 2972 77
* 1 2969
+ 2974 220
= 666 2975
imp 2976 77
all 2977
imp 2978 77
imp 2979 77
imp 2973 2980
imp 2981 77
* 1553 117
s 2983
= 765 2984
imp 2985 77
all 2986
imp 2987 77
* 1 2984
+ 2989 129
= 666 2990
imp 2991 77
all 2992
imp 2993 77
imp 2994 77
imp 2988 2995
imp 2996 77
* 1554 117
s 2998
= 323 2999
imp 3000 77
all 3001
imp 3002 77
* 1 2999
+ 3004 122
= 666 3005
imp 3006 77
all 3007
imp 3008 77
imp 3009 77
imp 3003 3010
imp 3011 77
* 39 361
s 3013
= 219 3014
imp 3015 77
all 3016
imp 3017 77
* 1 3014
+ 3019 146
= 428 3020
imp 3021 77
all 3022
imp 3023 77
imp 3024 77
imp 3018 3025
imp 3026 77
* 157 361
s 3028
= 264 3029
imp 3030 77
all 3031
imp 3032 77
* 1 3029
+ 3034 139
= 428 3035
imp 3036 77
all 3037
imp 3038 77
imp 3039 77
imp 3033 3040
imp 3041 77
* 1552 361
s 3043
= 116 3044
imp 3045 77
all 3046
imp 3047 77
* 1 3044
+ 3049 114
= 428 3050
imp 3051 77
all 3052
imp 3053 77
imp 3054 77
imp 3048 3055
imp 3056 77
* 1553 361
s 3058
= 87 3059
imp 3060 77
all 3061
imp 3062 77
* 1 3059
+ 3064 17
= 428 3065
imp 3066 77
all 3067
imp 3068 77
imp 3069 77
imp 3063 3070
imp 3071 77
* 1554 361
s 3073
= 7 3074
imp 3075 77
all 3076
imp 3077 77
* 1 3074
+ 3079 5
= 428 3080
imp 3081 77
all 3082
imp 3083 77
imp 3084 77
imp 3078 3085
imp 3086 77
+ 139 666
= 280 3088
+ 2541 666
= 1760 3090
+ 2545 666
= 2544 3092
+ 2569 666
= 3094 2571
imp 3095 77
imp 2548 3096
imp 3097 77
imp 3098 77
imp 3093 3099
imp 3100 77
imp 3101 77
imp 3091 3102
imp 3103 77
imp 3104 77
imp 3089 3105
imp 3106 77
imp 3107 77
imp 3087 3108
imp 3109 77
imp 3110 77
imp 3072 3111
imp 3112 77
imp 3113 77
imp 3057 3114
imp 3115 77
imp 3116 77
imp 3042 3117
imp 3118 77
imp 3119 77
imp 3027 3120
imp 3121 77
imp 3122 77
imp 3012 3123
imp 3124 77
imp 3125 77
imp 2997 3126
imp 3127 77
imp 3128 77
imp 2982 3129
imp 3130 77
imp 3131 77
imp 2967 3132
imp 3133 77
imp 3134 77
imp 2952 3135
imp 3136 77
imp 3137 77
imp 2937 3138
imp 3139 77
imp 3140 77
all 3141
imp 3142 77
imp 3143 77
all 3144
imp 3145 77
imp 3146 77
all 3147
imp 3148 77
imp 3149 77
all 3150
imp 3151 77
imp 3152 77
all 3153
imp 3154 77
imp 3155 77
all 3156
imp 3157 77
imp 3158 77
all 3159
imp 3160 77
imp 3161 77
all 3162
imp 3163 77
imp 3164 77
all 3165
imp 3166 77
imp 3167 77
all 3168
imp 3169 77
imp 3170 77
all 3171
imp 3172 77
imp 3173 77
all 3174
imp 3175 77
imp 3176 77
all 3177
imp 3178 77
imp 3179 77
all 3180
imp 3181 77
imp 3182 77
all 3183
imp 3184 77
imp 1663 77
all 3186
* 86 146
s 3188
= 7 3189
imp 3190 77
all 3191
imp 3192 77
* 1 3189
+ 3194 5
= 122 3195
imp 3196 77
all 3197
imp 3198 77
imp 3199 77
imp 3193 3200
imp 3201 77
imp 3202 77
all 3203
imp 3204 77
= 129 187
imp 3206 77
all 3207
imp 3208 77
imp 3209 77
imp 185 3210
imp 3211 77
imp 3212 77
all 3213
imp 3214 77
all 3215
spec 1433 114 2739
spec 3216 17 3217
spec 3205 0 3218
s 1790
= 7 3220
imp 3221 77
all 3222
imp 3223 77
* 1 3220
+ 3225 5
= 139 3226
imp 3227 77
all 3228
imp 3229 77
imp 3230 77
imp 3224 3231
imp 3232 77
imp 3233 77
all 3234
* 86 139
s 3236
= 7 3237
imp 3238 77
all 3239
imp 3240 77
* 1 3237
+ 3242 5
= 146 3243
imp 3244 77
all 3245
imp 3246 77
imp 3247 77
imp 3241 3248
imp 3249 77
imp 3250 77
all 3251
imp 3252 77
= 122 187
imp 3254 77
all 3255
imp 3256 77
imp 3257 77
imp 185 3258
imp 3259 77
imp 3260 77
all 3261
imp 3262 77
all 3263
spec 1433 17 2739
spec 3264 5 3265
spec 3253 0 3266
imp 1789 77
all 3268
imp 1013 77
all 3270
imp 3271 77
= 280 187
imp 3273 77
all 3274
imp 3275 77
imp 3276 77
imp 185 3277
imp 3278 77
imp 3279 77
all 3280
imp 3281 77
all 3282
spec 1433 146 2739
spec 3283 139 3284
spec 3272 39 3285
* 157 146
s 3287
= 7 3288
imp 3289 77
all 3290
imp 3291 77
* 1 3288
+ 3293 5
= 122 3294
imp 3295 77
all 3296
imp 3297 77
imp 3298 77
imp 3292 3299
imp 3300 77
imp 3301 77
all 3302
* 86 122
s 3304
= 7 3305
imp 3306 77
all 3307
imp 3308 77
* 1 3305
+ 3310 5
= 129 3311
imp 3312 77
all 3313
imp 3314 77
imp 3315 77
imp 3309 3316
imp 3317 77
imp 3318 77
all 3319
imp 3320 77
= 220 187
imp 3322 77
all 3323
imp 3324 77
imp 3325 77
imp 185 3326
imp 3327 77
imp 3328 77
all 3329
imp 3330 77
all 3331
spec 1433 139 2739
spec 3332 114 3333
spec 3321 39 3334
imp 1965 77
all 3336
imp 763 77
all 3338
imp 3339 77
= 361 187
imp 3341 77
all 3342
imp 3343 77
imp 3344 77
imp 185 3345
imp 3346 77
imp 3347 77
all 3348
imp 3349 77
all 3350
spec 1433 129 2739
spec 3351 122 3352
spec 3340 157 3353
* 1552 129
s 3355
= 7 3356
imp 3357 77
all 3358
imp 3359 77
* 1 3356
+ 3361 5
= 220 3362
imp 3363 77
all 3364
imp 3365 77
imp 3366 77
imp 3360 3367
imp 3368 77
imp 3369 77
all 3370
* 86 220
s 3372
= 7 3373
imp 3374 77
all 3375
imp 3376 77
* 1 3373
+ 3378 5
= 280 3379
imp 3380 77
all 3381
imp 3382 77
imp 3383 77
imp 3377 3384
imp 3385 77
imp 3386 77
all 3387
imp 3388 77
= 174 187
imp 3390 77
all 3391
imp 3392 77
imp 3393 77
imp 185 3394
imp 3395 77
imp 3396 77
all 3397
imp 3398 77
all 3399
spec 1433 122 2739
spec 3400 146 3401
spec 3389 157 3402
imp 2176 77
all 3404
* 86 361
s 3406
= 7 3407
imp 3408 77
all 3409
imp 3410 77
* 1 3407
+ 3412 5
= 428 3413
imp 3414 77
all 3415
imp 3416 77
imp 3417 77
imp 3411 3418
imp 3419 77
imp 3420 77
all 3421
imp 3422 77
= 117 187
imp 3424 77
all 3425
imp 3426 77
imp 3427 77
imp 185 3428
imp 3429 77
imp 3430 77
all 3431
imp 3432 77
all 3433
spec 1433 280 2739
spec 3434 220 3435
spec 3423 1552 3436
* 1553 280
s 3438
= 7 3439
imp 3440 77
all 3441
imp 3442 77
* 1 3439
+ 3444 5
= 174 3445
imp 3446 77
all 3447
imp 3448 77
imp 3449 77
imp 3443 3450
imp 3451 77
imp 3452 77
all 3453
* 86 174
s 3455
= 7 3456
imp 3457 77
all 3458
imp 3459 77
* 1 3456
+ 3461 5
= 361 3462
imp 3463 77
all 3464
imp 3465 77
imp 3466 77
imp 3460 3467
imp 3468 77
imp 3469 77
all 3470
imp 3471 77
= 428 187
imp 3473 77
all 3474
imp 3475 77
imp 3476 77
imp 185 3477
imp 3478 77
imp 3479 77
all 3480
imp 3481 77
all 3482
spec 1433 220 2739
spec 3483 129 3484
spec 3472 1552 3485
imp 2425 77
all 3487
* 86 117
s 3489
= 7 3490
imp 3491 77
all 3492
imp 3493 77
* 1 3490
+ 3495 5
= 666 3496
imp 3497 77
all 3498
imp 3499 77
imp 3500 77
imp 3494 3501
imp 3502 77
imp 3503 77
all 3504
imp 3505 77
= 479 187
imp 3507 77
all 3508
imp 3509 77
imp 3510 77
imp 185 3511
imp 3512 77
imp 3513 77
all 3514
imp 3515 77
all 3516
spec 1433 361 2739
spec 3517 174 3518
spec 3506 1553 3519
imp 3087 77
all 3521
* 86 428
s 3523
= 7 3524
imp 3525 77
all 3526
imp 3527 77
* 1 3524
+ 3529 5
= 117 3530
imp 3531 77
all 3532
imp 3533 77
imp 3534 77
imp 3528 3535
imp 3536 77
imp 3537 77
all 3538
imp 3539 77
= 666 187
imp 3541 77
all 3542
imp 3543 77
imp 3544 77
imp 185 3545
imp 3546 77
imp 3547 77
all 3548
imp 3549 77
all 3550
spec 1433 174 2739
spec 3551 280 3552
spec 3540 1553 3553
* 218 442
s 3555
= 87 3556
imp 3557 77
all 3558
imp 3559 77
* 1 3556
+ 3561 17
= 2218 3562
imp 3563 77
all 3564
imp 3565 77
imp 3566 77
imp 3560 3567
imp 3568 77
imp 3569 1248
imp 3570 77
imp 3571 77
all 3572
imp 3573 77
imp 3574 77
all 3575
imp 3576 77
imp 3577 628
imp 3578 77
imp 3579 77
imp 296 3580
imp 3581 77
imp 3582 77
all 3583
imp 3584 77
imp 3585 77
all 3586
imp 3587 77
imp 1121 3588
all 3589
imp 3590 77
imp 1117 3591
imp 3592 77
imp 3593 77
imp 262 3594
imp 3595 77
imp 3596 77
all 3597
imp 3598 77
imp 3599 77
all 3600
imp 3601 77
* 218 314
s 3603
= 87 3604
imp 3605 77
all 3606
imp 3607 77
* 1 3604
+ 3609 17
= 1999 3610
imp 3611 77
all 3612
imp 3613 77
imp 3614 77
imp 3608 3615
imp 3616 77
imp 3617 1248
imp 3618 77
imp 3619 77
all 3620
imp 3621 77
imp 3622 77
all 3623
imp 3624 77
imp 3625 628
imp 3626 77
imp 3627 77
imp 296 3628
imp 3629 77
imp 3630 77
all 3631
imp 3632 77
imp 3633 77
all 3634
imp 3635 77
imp 1121 3636
all 3637
imp 3638 77
imp 1293 3639
imp 3640 77
imp 3641 77
imp 262 3642
imp 3643 77
imp 3644 77
all 3645
imp 3646 77
imp 3647 77
all 3648
imp 3649 77
* 17 304
+ 1 3651
= 5 3652
imp 3650 3653
imp 3602 3654
imp 1558 3655
all 3656
all 3657
all 3658
+ 0 1745
+ 3660 2287
= 2427 3661
* 157 129
+ 2427 3663
+ 3660 1775
+ 3665 2303
= 3664 3666
+ 2427 3355
* 1552 146
+ 3668 3669
+ 3660 1977
+ 3671 1968
+ 3672 2318
= 3670 3673
* 1553 129
+ 2427 3675
+ 3676 2182
* 1553 114
+ 3677 3678
+ 3660 2179
* 2181 139
+ 3680 3681
+ 3682 2186
+ 3683 2333
= 3679 3684
* 1554 129
+ 2427 3686
* 2433 146
+ 3687 3688
* 2433 114
+ 3689 3690
* 1554 5
+ 3691 3692
* 1554 122
+ 3660 3694
* 2433 139
+ 3695 3696
+ 3697 2443
+ 3698 2447
+ 3699 2348
= 3693 3700
+ 220 666
= 280 3702
+ 1775 666
= 3663 3704
+ 3681 666
= 2182 3706
= 114 17
* 2568 5
+ 3709 666
= 3710 2571
v n35
s 3712
+ 3713 1
= 3714 2605
imp 3715 77
all 3716
imp 3717 77
+ 2610 3712
= 17 3719
imp 3720 77
all 3721
imp 3722 77
imp 3723 77
imp 3718 3724
imp 3725 77
imp 3726 77
imp 2604 3727
imp 3728 77
imp 3729 77
imp 173 3730
imp 3731 77
imp 3732 77
all 3733
imp 3734 77
imp 3735 77
all 3736
imp 3737 77
* 17 3712
+ 1 3739
= 5 3740
imp 2904 3741
imp 2855 3742
imp 1558 3743
all 3744
all 3745
all 3746
imp 3747 77
imp 3738 3748
imp 3749 77
imp 3750 77
imp 2779 3751
imp 3752 77
imp 3753 77
imp 2760 3754
imp 3755 77
imp 3756 77
imp 2597 3757
imp 3758 77
imp 3759 77
all 3760
imp 3761 77
imp 3762 77
all 3763
imp 3764 77
imp 3765 77
all 3766
imp 3767 77
imp 3768 77
all 3769
imp 3770 77
+ 139 2813
= 280 3772
+ 2541 2813
= 1760 3774
+ 2545 2813
= 2544 3776
+ 2569 2813
= 3778 2571
imp 3779 77
imp 2548 3780
imp 3781 77
imp 3782 77
imp 3777 3783
imp 3784 77
imp 3785 77
imp 3775 3786
imp 3787 77
imp 3788 77
imp 3773 3789
imp 3790 77
imp 3791 77
imp 3087 3792
imp 3793 77
imp 3794 77
imp 3072 3795
imp 3796 77
imp 3797 77
imp 3057 3798
imp 3799 77
imp 3800 77
imp 3042 3801
imp 3802 77
imp 3803 77
imp 3027 3804
imp 3805 77
imp 3806 77
imp 3012 3807
imp 3808 77
imp 3809 77
imp 2997 3810
imp 3811 77
imp 3812 77
imp 2982 3813
imp 3814 77
imp 3815 77
imp 2967 3816
imp 3817 77
imp 3818 77
imp 2952 3819
imp 3820 77
imp 3821 77
imp 3771 3822
imp 3823 77
imp 3824 77
all 3825
imp 3826 77
imp 3827 77
all 3828
imp 3829 77
imp 3830 77
all 3831
imp 3832 77
imp 3833 77
all 3834
imp 3835 77
imp 3836 77
all 3837
imp 3838 77
imp 3839 77
all 3840
imp 3841 77
imp 3842 77
all 3843
imp 3844 77
imp 3845 77
all 3846
imp 3847 77
imp 3848 77
all 3849
imp 3850 77
imp 3851 77
all 3852
imp 3853 77
imp 3854 77
all 3855
imp 3856 77
imp 3857 77
all 3858
imp 3859 77
imp 3860 77
all 3861
imp 3862 77
imp 3863 77
all 3864
imp 3865 77
spec 3183 666 2739
v n33
= 3868 2749
imp 3869 77
all 3870
imp 3871 77
imp 3872 77
imp 2747 3873
imp 3874 77
imp 3875 2647
imp 2601 3876
all 3877
all 3878
v n34
s 3880
+ 3881 1
= 3882 2605
imp 3883 77
all 3884
imp 3885 77
+ 2610 3880
= 17 3887
imp 3888 77
all 3889
imp 3890 77
imp 3891 77
imp 3886 3892
imp 3893 77
imp 3894 77
imp 2604 3895
imp 3896 77
imp 3897 77
imp 173 3898
imp 3899 77
imp 3900 77
all 3901
imp 3902 77
imp 3903 77
all 3904
imp 3905 77
v n41
= 3907 2815
imp 3908 77
all 3909
imp 3910 77
imp 3911 77
imp 2812 3912
imp 3913 77
imp 3914 1248
imp 3915 77
imp 3916 77
all 3917
imp 3918 77
imp 3919 77
all 3920
imp 3921 77
imp 3922 628
imp 3923 77
imp 3924 77
imp 296 3925
imp 3926 77
imp 3927 77
all 3928
imp 3929 77
imp 3930 77
all 3931
imp 3932 77
imp 1121 3933
all 3934
imp 3935 77
imp 1117 3936
imp 3937 77
imp 3938 77
imp 262 3939
imp 3940 77
imp 3941 77
all 3942
imp 3943 77
imp 3944 77
all 3945
imp 3946 77
* 17 3880
+ 1 3948
= 5 3949
imp 2904 3950
imp 3947 3951
imp 1558 3952
all 3953
all 3954
all 3955
imp 3956 77
imp 3906 3957
imp 3958 77
imp 3959 77
imp 2779 3960
imp 3961 77
imp 3962 77
imp 3879 3963
imp 3964 77
imp 3965 77
imp 2597 3966
imp 3967 77
imp 3968 77
all 3969
imp 3970 77
imp 3971 77
all 3972
imp 3973 77
imp 3974 77
all 3975
imp 3976 77
imp 3977 77
all 3978
imp 3979 77
= 2806 2945
imp 3981 77
all 3982
imp 3983 77
imp 3984 77
imp 2943 3985
imp 3986 77
= 2806 2960
imp 3988 77
all 3989
imp 3990 77
imp 3991 77
imp 2958 3992
imp 3993 77
= 2806 2975
imp 3995 77
all 3996
imp 3997 77
imp 3998 77
imp 2973 3999
imp 4000 77
= 2806 2990
imp 4002 77
all 4003
imp 4004 77
imp 4005 77
imp 2988 4006
imp 4007 77
= 2806 3005
imp 4009 77
all 4010
imp 4011 77
imp 4012 77
imp 3003 4013
imp 4014 77
+ 139 2806
= 280 4016
+ 2541 2806
= 1760 4018
+ 2545 2806
= 2544 4020
+ 2569 2806
= 4022 2571
imp 4023 77
imp 2548 4024
imp 4025 77
imp 4026 77
imp 4021 4027
imp 4028 77
imp 4029 77
imp 4019 4030
imp 4031 77
imp 4032 77
imp 4017 4033
imp 4034 77
imp 4035 77
imp 3087 4036
imp 4037 77
imp 4038 77
imp 3072 4039
imp 4040 77
imp 4041 77
imp 3057 4042
imp 4043 77
imp 4044 77
imp 3042 4045
imp 4046 77
imp 4047 77
imp 3027 4048
imp 4049 77
imp 4050 77
imp 4015 4051
imp 4052 77
imp 4053 77
imp 4008 4054
imp 4055 77
imp 4056 77
imp 4001 4057
imp 4058 77
imp 4059 77
imp 3994 4060
imp 4061 77
imp 4062 77
imp 3987 4063
imp 4064 77
imp 4065 77
imp 3980 4066
imp 4067 77
imp 4068 77
all 4069
imp 4070 77
imp 4071 77
all 4072
imp 4073 77
imp 4074 77
all 4075
imp 4076 77
imp 4077 77
all 4078
imp 4079 77
imp 4080 77
all 4081
imp 4082 77
imp 4083 77
all 4084
imp 4085 77
imp 4086 77
all 4087
imp 4088 77
imp 4089 77
all 4090
imp 4091 77
imp 4092 77
all 4093
imp 4094 77
imp 4095 77
all 4096
imp 4097 77
imp 4098 77
all 4099
imp 4100 77
imp 4101 77
all 4102
imp 4103 77
imp 4104 77
all 4105
imp 4106 77
spec 3864 117 2739
v n31
* 86 4109
s 4110
= 7 4111
imp 4112 77
all 4113
imp 4114 77
v n32
* 1 4111
+ 4117 5
= 4116 4118
imp 4119 77
all 4120
imp 4121 77
imp 4122 77
imp 4115 4123
imp 4124 77
imp 4125 2647
imp 2601 4126
all 4127
all 4128
s 3868
+ 4130 1
= 4131 2605
imp 4132 77
all 4133
imp 4134 77
+ 2610 3868
= 17 4136
imp 4137 77
all 4138
imp 4139 77
imp 4140 77
imp 4135 4141
imp 4142 77
imp 4143 77
imp 2604 4144
imp 4145 77
imp 4146 77
imp 173 4147
imp 4148 77
imp 4149 77
all 4150
imp 4151 77
imp 4152 77
all 4153
imp 4154 77
v n39
* 218 4156
s 4157
= 87 4158
imp 4159 77
all 4160
imp 4161 77
v n40
* 1 4158
+ 4164 17
= 4163 4165
imp 4166 77
all 4167
imp 4168 77
imp 4169 77
imp 4162 4170
imp 4171 77
imp 4172 1248
imp 4173 77
imp 4174 77
all 4175
imp 4176 77
imp 4177 77
all 4178
imp 4179 77
imp 4180 628
imp 4181 77
imp 4182 77
imp 296 4183
imp 4184 77
imp 4185 77
all 4186
imp 4187 77
imp 4188 77
all 4189
imp 4190 77
imp 1121 4191
all 4192
imp 4193 77
imp 1117 4194
imp 4195 77
imp 4196 77
imp 262 4197
imp 4198 77
imp 4199 77
all 4200
imp 4201 77
imp 4202 77
all 4203
imp 4204 77
* 17 3868
+ 1 4206
= 5 4207
imp 2904 4208
imp 4205 4209
imp 1558 4210
all 4211
all 4212
all 4213
imp 4214 77
imp 4155 4215
imp 4216 77
imp 4217 77
imp 2779 4218
imp 4219 77
imp 4220 77
imp 4129 4221
imp 4222 77
imp 4223 77
imp 2597 4224
imp 4225 77
imp 4226 77
all 4227
imp 4228 77
imp 4229 77
all 4230
imp 4231 77
imp 4232 77
all 4233
imp 4234 77
imp 4235 77
all 4236
imp 4237 77
* 39 433
s 4239
= 1138 4240
imp 4241 77
all 4242
imp 4243 77
* 1 4240
+ 4245 174
= 2862 4246
imp 4247 77
all 4248
imp 4249 77
imp 4250 77
imp 4244 4251
imp 4252 77
* 157 433
s 4254
= 2302 4255
imp 4256 77
all 4257
imp 4258 77
* 1 4255
+ 4260 280
= 2862 4261
imp 4262 77
all 4263
imp 4264 77
imp 4265 77
imp 4259 4266
imp 4267 77
* 1552 433
s 4269
= 2065 4270
imp 4271 77
all 4272
imp 4273 77
* 1 4270
+ 4275 220
= 2862 4276
imp 4277 77
all 4278
imp 4279 77
imp 4280 77
imp 4274 4281
imp 4282 77
* 1553 433
s 4284
= 765 4285
imp 4286 77
all 4287
imp 4288 77
* 1 4285
+ 4290 129
= 2862 4291
imp 4292 77
all 4293
imp 4294 77
imp 4295 77
imp 4289 4296
imp 4297 77
* 1554 433
s 4299
= 323 4300
imp 4301 77
all 4302
imp 4303 77
* 1 4300
+ 4305 122
= 2862 4306
imp 4307 77
all 4308
imp 4309 77
imp 4310 77
imp 4304 4311
imp 4312 77
+ 139 2862
= 280 4314
+ 2541 2862
= 1760 4316
+ 2545 2862
= 2544 4318
+ 2569 2862
= 4320 2571
imp 4321 77
imp 2548 4322
imp 4323 77
imp 4324 77
imp 4319 4325
imp 4326 77
imp 4327 77
imp 4317 4328
imp 4329 77
imp 4330 77
imp 4315 4331
imp 4332 77
imp 4333 77
imp 3087 4334
imp 4335 77
imp 4336 77
imp 3072 4337
imp 4338 77
imp 4339 77
imp 3057 4340
imp 4341 77
imp 4342 77
imp 3042 4343
imp 4344 77
imp 4345 77
imp 3027 4346
imp 4347 77
imp 4348 77
imp 4313 4349
imp 4350 77
imp 4351 77
imp 4298 4352
imp 4353 77
imp 4354 77
imp 4283 4355
imp 4356 77
imp 4357 77
imp 4268 4358
imp 4359 77
imp 4360 77
imp 4253 4361
imp 4362 77
imp 4363 77
imp 4238 4364
imp 4365 77
imp 4366 77
all 4367
imp 4368 77
imp 4369 77
all 4370
imp 4371 77
imp 4372 77
all 4373
imp 4374 77
imp 4375 77
all 4376
imp 4377 77
imp 4378 77
all 4379
imp 4380 77
imp 4381 77
all 4382
imp 4383 77
imp 4384 77
all 4385
imp 4386 77
imp 4387 77
all 4388
imp 4389 77
imp 4390 77
all 4391
imp 4392 77
imp 4393 77
all 4394
imp 4395 77
imp 4396 77
all 4397
imp 4398 77
imp 4399 77
all 4400
imp 4401 77
spec 4105 428 2739
v n30
* 86 4404
s 4405
= 7 4406
imp 4407 77
all 4408
imp 4409 77
* 1 4406
+ 4411 5
= 4109 4412
imp 4413 77
all 4414
imp 4415 77
imp 4416 77
imp 4410 4417
imp 4418 77
imp 4419 2647
imp 2601 4420
all 4421
all 4422
v n29
= 4424 2768
imp 4425 77
all 4426
imp 4427 77
imp 4428 77
imp 2766 4429
imp 4430 77
imp 4431 2668
imp 2601 4432
all 4433
all 4434
s 4116
+ 4436 1
= 4437 2605
imp 4438 77
all 4439
imp 4440 77
+ 2610 4116
= 17 4442
imp 4443 77
all 4444
imp 4445 77
imp 4446 77
imp 4441 4447
imp 4448 77
imp 4449 77
imp 2604 4450
imp 4451 77
imp 4452 77
imp 173 4453
imp 4454 77
imp 4455 77
all 4456
imp 4457 77
imp 4458 77
all 4459
imp 4460 77
v n38
* 218 4462
s 4463
= 87 4464
imp 4465 77
all 4466
imp 4467 77
* 1 4464
+ 4469 17
= 4156 4470
imp 4471 77
all 4472
imp 4473 77
imp 4474 77
imp 4468 4475
imp 4476 77
imp 4477 1248
imp 4478 77
imp 4479 77
all 4480
imp 4481 77
imp 4482 77
all 4483
imp 4484 77
imp 4485 628
imp 4486 77
imp 4487 77
imp 296 4488
imp 4489 77
imp 4490 77
all 4491
imp 4492 77
imp 4493 77
all 4494
imp 4495 77
imp 1121 4496
all 4497
imp 4498 77
imp 1117 4499
imp 4500 77
imp 4501 77
imp 262 4502
imp 4503 77
imp 4504 77
all 4505
imp 4506 77
imp 4507 77
all 4508
imp 4509 77
v n37
= 4511 2864
imp 4512 77
all 4513
imp 4514 77
imp 4515 77
imp 2861 4516
imp 4517 77
imp 4518 1248
imp 4519 77
imp 4520 77
all 4521
imp 4522 77
imp 4523 77
all 4524
imp 4525 77
imp 4526 628
imp 4527 77
imp 4528 77
imp 296 4529
imp 4530 77
imp 4531 77
all 4532
imp 4533 77
imp 4534 77
all 4535
imp 4536 77
imp 1121 4537
all 4538
imp 4539 77
imp 1293 4540
imp 4541 77
imp 4542 77
imp 262 4543
imp 4544 77
imp 4545 77
all 4546
imp 4547 77
imp 4548 77
all 4549
imp 4550 77
* 17 4116
+ 1 4552
= 5 4553
imp 4551 4554
imp 4510 4555
imp 1558 4556
all 4557
all 4558
all 4559
imp 4560 77
imp 4461 4561
imp 4562 77
imp 4563 77
imp 4435 4564
imp 4565 77
imp 4566 77
imp 4423 4567
imp 4568 77
imp 4569 77
imp 2597 4570
imp 4571 77
imp 4572 77
all 4573
imp 4574 77
imp 4575 77
all 4576
imp 4577 77
imp 4578 77
all 4579
imp 4580 77
imp 4581 77
all 4582
imp 4583 77
* 39 2218
s 4585
= 1138 4586
imp 4587 77
all 4588
imp 4589 77
* 1 4586
+ 4591 174
= 433 4592
imp 4593 77
all 4594
imp 4595 77
imp 4596 77
imp 4590 4597
imp 4598 77
* 157 2218
s 4600
= 2302 4601
imp 4602 77
all 4603
imp 4604 77
* 1 4601
+ 4606 280
= 433 4607
imp 4608 77
all 4609
imp 4610 77
imp 4611 77
imp 4605 4612
imp 4613 77
* 1552 2218
s 4615
= 2065 4616
imp 4617 77
all 4618
imp 4619 77
* 1 4616
+ 4621 220
= 433 4622
imp 4623 77
all 4624
imp 4625 77
imp 4626 77
imp 4620 4627
imp 4628 77
* 1553 2218
s 4630
= 765 4631
imp 4632 77
all 4633
imp 4634 77
* 1 4631
+ 4636 129
= 433 4637
imp 4638 77
all 4639
imp 4640 77
imp 4641 77
imp 4635 4642
imp 4643 77
* 1554 2218
s 4645
= 323 4646
imp 4647 77
all 4648
imp 4649 77
* 1 4646
+ 4651 122
= 433 4652
imp 4653 77
all 4654
imp 4655 77
imp 4656 77
imp 4650 4657
imp 4658 77
= 442 3020
imp 4660 77
all 4661
imp 4662 77
imp 4663 77
imp 3018 4664
imp 4665 77
= 442 3035
imp 4667 77
all 4668
imp 4669 77
imp 4670 77
imp 3033 4671
imp 4672 77
= 442 3050
imp 4674 77
all 4675
imp 4676 77
imp 4677 77
imp 3048 4678
imp 4679 77
= 442 3065
imp 4681 77
all 4682
imp 4683 77
imp 4684 77
imp 3063 4685
imp 4686 77
= 442 3080
imp 4688 77
all 4689
imp 4690 77
imp 4691 77
imp 3078 4692
imp 4693 77
+ 139 433
= 280 4695
+ 2541 433
= 1760 4697
+ 2545 433
= 2544 4699
+ 2569 433
= 4701 2571
imp 4702 77
imp 2548 4703
imp 4704 77
imp 4705 77
imp 4700 4706
imp 4707 77
imp 4708 77
imp 4698 4709
imp 4710 77
imp 4711 77
imp 4696 4712
imp 4713 77
imp 4714 77
imp 4694 4715
imp 4716 77
imp 4717 77
imp 4687 4718
imp 4719 77
imp 4720 77
imp 4680 4721
imp 4722 77
imp 4723 77
imp 4673 4724
imp 4725 77
imp 4726 77
imp 4666 4727
imp 4728 77
imp 4729 77
imp 4659 4730
imp 4731 77
imp 4732 77
imp 4644 4733
imp 4734 77
imp 4735 77
imp 4629 4736
imp 4737 77
imp 4738 77
imp 4614 4739
imp 4740 77
imp 4741 77
imp 4599 4742
imp 4743 77
imp 4744 77
imp 4584 4745
imp 4746 77
imp 4747 77
all 4748
imp 4749 77
imp 4750 77
all 4751
imp 4752 77
imp 4753 77
all 4754
imp 4755 77
imp 4756 77
all 4757
imp 4758 77
imp 4759 77
all 4760
imp 4761 77
imp 4762 77
all 4763
imp 4764 77
imp 4765 77
all 4766
imp 4767 77
imp 4768 77
all 4769
imp 4770 77
imp 4771 77
all 4772
imp 4773 77
imp 4774 77
all 4775
imp 4776 77
imp 4777 77
all 4778
imp 4779 77
spec 4400 361 2739
* 86 4424
s 4782
= 7 4783
imp 4784 77
all 4785
imp 4786 77
* 1 4783
+ 4788 5
= 4404 4789
imp 4790 77
all 4791
imp 4792 77
imp 4793 77
imp 4787 4794
imp 4795 77
imp 4796 2647
imp 2601 4797
all 4798
all 4799
* 86 2806
s 4801
= 7 4802
imp 4803 77
all 4804
imp 4805 77
* 1 4802
+ 4807 5
= 2813 4808
imp 4809 77
all 4810
imp 4811 77
imp 4812 77
imp 4806 4813
imp 4814 77
imp 4815 2668
imp 2601 4816
all 4817
all 4818
s 4109
+ 4820 1
= 4821 2605
imp 4822 77
all 4823
imp 4824 77
+ 2610 4109
= 17 4826
imp 4827 77
all 4828
imp 4829 77
imp 4830 77
imp 4825 4831
imp 4832 77
imp 4833 77
imp 2604 4834
imp 4835 77
imp 4836 77
imp 173 4837
imp 4838 77
imp 4839 77
all 4840
imp 4841 77
imp 4842 77
all 4843
imp 4844 77
* 218 4511
s 4846
= 87 4847
imp 4848 77
all 4849
imp 4850 77
* 1 4847
+ 4852 17
= 4462 4853
imp 4854 77
all 4855
imp 4856 77
imp 4857 77
imp 4851 4858
imp 4859 77
imp 4860 1248
imp 4861 77
imp 4862 77
all 4863
imp 4864 77
imp 4865 77
all 4866
imp 4867 77
imp 4868 628
imp 4869 77
imp 4870 77
imp 296 4871
imp 4872 77
imp 4873 77
all 4874
imp 4875 77
imp 4876 77
all 4877
imp 4878 77
imp 1121 4879
all 4880
imp 4881 77
imp 1117 4882
imp 4883 77
imp 4884 77
imp 262 4885
imp 4886 77
imp 4887 77
all 4888
imp 4889 77
imp 4890 77
all 4891
imp 4892 77
* 218 3712
s 4894
= 87 4895
imp 4896 77
all 4897
imp 4898 77
v n36
* 1 4895
+ 4901 17
= 4900 4902
imp 4903 77
all 4904
imp 4905 77
imp 4906 77
imp 4899 4907
imp 4908 77
imp 4909 1248
imp 4910 77
imp 4911 77
all 4912
imp 4913 77
imp 4914 77
all 4915
imp 4916 77
imp 4917 628
imp 4918 77
imp 4919 77
imp 296 4920
imp 4921 77
imp 4922 77
all 4923
imp 4924 77
imp 4925 77
all 4926
imp 4927 77
imp 1121 4928
all 4929
imp 4930 77
imp 1293 4931
imp 4932 77
imp 4933 77
imp 262 4934
imp 4935 77
imp 4936 77
all 4937
imp 4938 77
imp 4939 77
all 4940
imp 4941 77
* 17 4109
+ 1 4943
= 5 4944
imp 4942 4945
imp 4893 4946
imp 1558 4947
all 4948
all 4949
all 4950
imp 4951 77
imp 4845 4952
imp 4953 77
imp 4954 77
imp 4819 4955
imp 4956 77
imp 4957 77
imp 4800 4958
imp 4959 77
imp 4960 77
imp 2597 4961
imp 4962 77
imp 4963 77
all 4964
imp 4965 77
imp 4966 77
all 4967
imp 4968 77
imp 4969 77
all 4970
imp 4971 77
imp 4972 77
all 4973
imp 4974 77
* 39 442
s 4976
= 1138 4977
imp 4978 77
all 4979
imp 4980 77
* 1 4977
+ 4982 174
= 2218 4983
imp 4984 77
all 4985
imp 4986 77
imp 4987 77
imp 4981 4988
imp 4989 77
* 157 442
s 4991
= 2302 4992
imp 4993 77
all 4994
imp 4995 77
* 1 4992
+ 4997 280
= 2218 4998
imp 4999 77
all 5000
imp 5001 77
imp 5002 77
imp 4996 5003
imp 5004 77
* 1552 442
s 5006
= 2065 5007
imp 5008 77
all 5009
imp 5010 77
* 1 5007
+ 5012 220
= 2218 5013
imp 5014 77
all 5015
imp 5016 77
imp 5017 77
imp 5011 5018
imp 5019 77
* 1553 442
s 5021
= 765 5022
imp 5023 77
all 5024
imp 5025 77
* 1 5022
+ 5027 129
= 2218 5028
imp 5029 77
all 5030
imp 5031 77
imp 5032 77
imp 5026 5033
imp 5034 77
* 1554 442
s 5036
= 323 5037
imp 5038 77
all 5039
imp 5040 77
* 1 5037
+ 5042 122
= 2218 5043
imp 5044 77
all 5045
imp 5046 77
imp 5047 77
imp 5041 5048
imp 5049 77
* 39 314
s 5051
= 219 5052
imp 5053 77
all 5054
imp 5055 77
* 1 5052
+ 5057 146
= 1999 5058
imp 5059 77
all 5060
imp 5061 77
imp 5062 77
imp 5056 5063
imp 5064 77
* 157 314
s 5066
= 264 5067
imp 5068 77
all 5069
imp 5070 77
* 1 5067
+ 5072 139
= 1999 5073
imp 5074 77
all 5075
imp 5076 77
imp 5077 77
imp 5071 5078
imp 5079 77
* 1552 314
s 5081
= 116 5082
imp 5083 77
all 5084
imp 5085 77
* 1 5082
+ 5087 114
= 1999 5088
imp 5089 77
all 5090
imp 5091 77
imp 5092 77
imp 5086 5093
imp 5094 77
* 1553 314
s 5096
= 87 5097
imp 5098 77
all 5099
imp 5100 77
* 1 5097
+ 5102 17
= 1999 5103
imp 5104 77
all 5105
imp 5106 77
imp 5107 77
imp 5101 5108
imp 5109 77
* 1554 314
s 5111
= 7 5112
imp 5113 77
all 5114
imp 5115 77
* 1 5112
+ 5117 5
= 1999 5118
imp 5119 77
all 5120
imp 5121 77
imp 5122 77
imp 5116 5123
imp 5124 77
+ 139 2218
= 280 5126
+ 2541 2218
= 1760 5128
+ 2545 2218
= 2544 5130
+ 2569 2218
= 5132 2571
imp 5133 77
imp 2548 5134
imp 5135 77
imp 5136 77
imp 5131 5137
imp 5138 77
imp 5139 77
imp 5129 5140
imp 5141 77
imp 5142 77
imp 5127 5143
imp 5144 77
imp 5145 77
imp 5125 5146
imp 5147 77
imp 5148 77
imp 5110 5149
imp 5150 77
imp 5151 77
imp 5095 5152
imp 5153 77
imp 5154 77
imp 5080 5155
imp 5156 77
imp 5157 77
imp 5065 5158
imp 5159 77
imp 5160 77
imp 5050 5161
imp 5162 77
imp 5163 77
imp 5035 5164
imp 5165 77
imp 5166 77
imp 5020 5167
imp 5168 77
imp 5169 77
imp 5005 5170
imp 5171 77
imp 5172 77
imp 4990 5173
imp 5174 77
imp 5175 77
imp 4975 5176
imp 5177 77
imp 5178 77
all 5179
imp 5180 77
imp 5181 77
all 5182
imp 5183 77
imp 5184 77
all 5185
imp 5186 77
imp 5187 77
all 5188
imp 5189 77
imp 5190 77
all 5191
imp 5192 77
imp 5193 77
all 5194
imp 5195 77
imp 5196 77
all 5197
imp 5198 77
imp 5199 77
all 5200
imp 5201 77
imp 5202 77
all 5203
imp 5204 77
imp 5205 77
all 5206
imp 5207 77
spec 4778 174 2739
* 86 2813
s 5210
= 7 5211
imp 5212 77
all 5213
imp 5214 77
* 1 5211
+ 5216 5
= 4424 5217
imp 5218 77
all 5219
imp 5220 77
imp 5221 77
imp 5215 5222
imp 5223 77
imp 5224 2647
imp 2601 5225
all 5226
all 5227
* 86 2862
s 5229
= 7 5230
imp 5231 77
all 5232
imp 5233 77
* 1 5230
+ 5235 5
= 2806 5236
imp 5237 77
all 5238
imp 5239 77
imp 5240 77
imp 5234 5241
imp 5242 77
imp 5243 2668
imp 2601 5244
all 5245
all 5246
s 4404
+ 5248 1
= 5249 2605
imp 5250 77
all 5251
imp 5252 77
+ 2610 4404
= 17 5254
imp 5255 77
all 5256
imp 5257 77
imp 5258 77
imp 5253 5259
imp 5260 77
imp 5261 77
imp 2604 5262
imp 5263 77
imp 5264 77
imp 173 5265
imp 5266 77
imp 5267 77
all 5268
imp 5269 77
imp 5270 77
all 5271
imp 5272 77
* 218 4900
s 5274
= 87 5275
imp 5276 77
all 5277
imp 5278 77
* 1 5275
+ 5280 17
= 4511 5281
imp 5282 77
all 5283
imp 5284 77
imp 5285 77
imp 5279 5286
imp 5287 77
imp 5288 1248
imp 5289 77
imp 5290 77
all 5291
imp 5292 77
imp 5293 77
all 5294
imp 5295 77
imp 5296 628
imp 5297 77
imp 5298 77
imp 296 5299
imp 5300 77
imp 5301 77
all 5302
imp 5303 77
imp 5304 77
all 5305
imp 5306 77
imp 1121 5307
all 5308
imp 5309 77
imp 1117 5310
imp 5311 77
imp 5312 77
imp 262 5313
imp 5314 77
imp 5315 77
all 5316
imp 5317 77
imp 5318 77
all 5319
imp 5320 77
* 218 3880
s 5322
= 87 5323
imp 5324 77
all 5325
imp 5326 77
* 1 5323
+ 5328 17
= 3712 5329
imp 5330 77
all 5331
imp 5332 77
imp 5333 77
imp 5327 5334
imp 5335 77
imp 5336 1248
imp 5337 77
imp 5338 77
all 5339
imp 5340 77
imp 5341 77
all 5342
imp 5343 77
imp 5344 628
imp 5345 77
imp 5346 77
imp 296 5347
imp 5348 77
imp 5349 77
all 5350
imp 5351 77
imp 5352 77
all 5353
imp 5354 77
imp 1121 5355
all 5356
imp 5357 77
imp 1293 5358
imp 5359 77
imp 5360 77
imp 262 5361
imp 5362 77
imp 5363 77
all 5364
imp 5365 77
imp 5366 77
all 5367
imp 5368 77
* 17 4404
+ 1 5370
= 5 5371
imp 5369 5372
imp 5321 5373
imp 1558 5374
all 5375
all 5376
all 5377
imp 5378 77
imp 5273 5379
imp 5380 77
imp 5381 77
imp 5247 5382
imp 5383 77
imp 5384 77
imp 5228 5385
imp 5386 77
imp 5387 77
imp 2597 5388
imp 5389 77
imp 5390 77
all 5391
imp 5392 77
imp 5393 77
all 5394
imp 5395 77
imp 5396 77
all 5397
imp 5398 77
imp 5399 77
all 5400
imp 5401 77
+ 325 1
* 39 1999
s 5404
= 5403 5405
imp 5406 77
all 5407
imp 5408 77
* 1 5405
+ 5410 324
= 442 5411
imp 5412 77
all 5413
imp 5414 77
imp 5415 77
imp 5409 5416
imp 5417 77
* 157 1999
s 5419
= 2302 5420
imp 5421 77
all 5422
imp 5423 77
* 1 5420
+ 5425 280
= 442 5426
imp 5427 77
all 5428
imp 5429 77
imp 5430 77
imp 5424 5431
imp 5432 77
* 1552 1999
s 5434
= 2065 5435
imp 5436 77
all 5437
imp 5438 77
* 1 5435
+ 5440 220
= 442 5441
imp 5442 77
all 5443
imp 5444 77
imp 5445 77
imp 5439 5446
imp 5447 77
* 1553 1999
s 5449
= 765 5450
imp 5451 77
all 5452
imp 5453 77
* 1 5450
+ 5455 129
= 442 5456
imp 5457 77
all 5458
imp 5459 77
imp 5460 77
imp 5454 5461
imp 5462 77
* 1554 1999
s 5464
= 323 5465
imp 5466 77
all 5467
imp 5468 77
* 1 5465
+ 5470 122
= 442 5471
imp 5472 77
all 5473
imp 5474 77
imp 5475 77
imp 5469 5476
imp 5477 77
* 39 430
s 5479
= 219 5480
imp 5481 77
all 5482
imp 5483 77
* 1 5480
+ 5485 146
= 314 5486
imp 5487 77
all 5488
imp 5489 77
imp 5490 77
imp 5484 5491
imp 5492 77
* 157 430
s 5494
= 264 5495
imp 5496 77
all 5497
imp 5498 77
* 1 5495
+ 5500 139
= 314 5501
imp 5502 77
all 5503
imp 5504 77
imp 5505 77
imp 5499 5506
imp 5507 77
* 1552 430
s 5509
= 116 5510
imp 5511 77
all 5512
imp 5513 77
* 1 5510
+ 5515 114
= 314 5516
imp 5517 77
all 5518
imp 5519 77
imp 5520 77
imp 5514 5521
imp 5522 77
* 1553 430
s 5524
= 87 5525
imp 5526 77
all 5527
imp 5528 77
* 1 5525
+ 5530 17
= 314 5531
imp 5532 77
all 5533
imp 5534 77
imp 5535 77
imp 5529 5536
imp 5537 77
* 1554 430
s 5539
= 7 5540
imp 5541 77
all 5542
imp 5543 77
* 1 5540
+ 5545 5
= 314 5546
imp 5547 77
all 5548
imp 5549 77
imp 5550 77
imp 5544 5551
imp 5552 77
+ 139 442
= 1128 5554
+ 2541 442
= 1760 5556
+ 2545 442
= 2544 5558
+ 2569 442
= 5560 2571
imp 5561 77
imp 2548 5562
imp 5563 77
imp 5564 77
imp 5559 5565
imp 5566 77
imp 5567 77
imp 5557 5568
imp 5569 77
imp 5570 77
imp 5555 5571
imp 5572 77
imp 5573 77
imp 5553 5574
imp 5575 77
imp 5576 77
imp 5538 5577
imp 5578 77
imp 5579 77
imp 5523 5580
imp 5581 77
imp 5582 77
imp 5508 5583
imp 5584 77
imp 5585 77
imp 5493 5586
imp 5587 77
imp 5588 77
imp 5478 5589
imp 5590 77
imp 5591 77
imp 5463 5592
imp 5593 77
imp 5594 77
imp 5448 5595
imp 5596 77
imp 5597 77
imp 5433 5598
imp 5599 77
imp 5600 77
imp 5418 5601
imp 5602 77
imp 5603 77
imp 5402 5604
imp 5605 77
imp 5606 77
all 5607
imp 5608 77
imp 5609 77
all 5610
imp 5611 77
imp 5612 77
all 5613
imp 5614 77
imp 5615 77
all 5616
imp 5617 77
imp 5618 77
all 5619
imp 5620 77
imp 5621 77
all 5622
imp 5623 77
imp 5624 77
all 5625
imp 5626 77
imp 5627 77
all 5628
imp 5629 77
imp 5630 77
all 5631
imp 5632 77
spec 5206 280 2739
imp 4815 2647
imp 2601 5635
all 5636
all 5637
* 86 433
s 5639
= 7 5640
imp 5641 77
all 5642
imp 5643 77
* 1 5640
+ 5645 5
= 2862 5646
imp 5647 77
all 5648
imp 5649 77
imp 5650 77
imp 5644 5651
imp 5652 77
imp 5653 2668
imp 2601 5654
all 5655
all 5656
s 4424
+ 5658 1
= 5659 2605
imp 5660 77
all 5661
imp 5662 77
+ 2610 4424
= 17 5664
imp 5665 77
all 5666
imp 5667 77
imp 5668 77
imp 5663 5669
imp 5670 77
imp 5671 77
imp 2604 5672
imp 5673 77
imp 5674 77
imp 173 5675
imp 5676 77
imp 5677 77
all 5678
imp 5679 77
imp 5680 77
all 5681
imp 5682 77
imp 1117 4931
imp 5684 77
imp 5685 77
imp 262 5686
imp 5687 77
imp 5688 77
all 5689
imp 5690 77
imp 5691 77
all 5692
imp 5693 77
* 218 3868
s 5695
= 87 5696
imp 5697 77
all 5698
imp 5699 77
* 1 5696
+ 5701 17
= 3880 5702
imp 5703 77
all 5704
imp 5705 77
imp 5706 77
imp 5700 5707
imp 5708 77
imp 5709 1248
imp 5710 77
imp 5711 77
all 5712
imp 5713 77
imp 5714 77
all 5715
imp 5716 77
imp 5717 628
imp 5718 77
imp 5719 77
imp 296 5720
imp 5721 77
imp 5722 77
all 5723
imp 5724 77
imp 5725 77
all 5726
imp 5727 77
imp 1121 5728
all 5729
imp 5730 77
imp 1293 5731
imp 5732 77
imp 5733 77
imp 262 5734
imp 5735 77
imp 5736 77
all 5737
imp 5738 77
imp 5739 77
all 5740
imp 5741 77
* 17 4424
+ 1 5743
= 5 5744
imp 5742 5745
imp 5694 5746
imp 1558 5747
all 5748
all 5749
all 5750
imp 5751 77
imp 5683 5752
imp 5753 77
imp 5754 77
imp 5657 5755
imp 5756 77
imp 5757 77
imp 5638 5758
imp 5759 77
imp 5760 77
imp 2597 5761
imp 5762 77
imp 5763 77
all 5764
imp 5765 77
imp 5766 77
all 5767
imp 5768 77
imp 5769 77
all 5770
imp 5771 77
imp 5772 77
all 5773
imp 5774 77
s 1128
+ 5776 1
= 5777 5052
imp 5778 77
all 5779
imp 5780 77
+ 5057 1128
= 1999 5782
imp 5783 77
all 5784
imp 5785 77
imp 5786 77
imp 5781 5787
imp 5788 77
+ 1158 1
= 5790 5067
imp 5791 77
all 5792
imp 5793 77
+ 5072 297
= 1999 5795
imp 5796 77
all 5797
imp 5798 77
imp 5799 77
imp 5794 5800
imp 5801 77
= 2065 5082
imp 5803 77
all 5804
imp 5805 77
+ 5087 220
= 1999 5807
imp 5808 77
all 5809
imp 5810 77
imp 5811 77
imp 5806 5812
imp 5813 77
= 765 5097
imp 5815 77
all 5816
imp 5817 77
+ 5102 129
= 1999 5819
imp 5820 77
all 5821
imp 5822 77
imp 5823 77
imp 5818 5824
imp 5825 77
= 323 5112
imp 5827 77
all 5828
imp 5829 77
+ 5117 122
= 1999 5831
imp 5832 77
all 5833
imp 5834 77
imp 5835 77
imp 5830 5836
imp 5837 77
* 39 324
s 5839
= 219 5840
imp 5841 77
all 5842
imp 5843 77
* 1 5840
+ 5845 146
= 430 5846
imp 5847 77
all 5848
imp 5849 77
imp 5850 77
imp 5844 5851
imp 5852 77
* 157 324
s 5854
= 264 5855
imp 5856 77
all 5857
imp 5858 77
* 1 5855
+ 5860 139
= 430 5861
imp 5862 77
all 5863
imp 5864 77
imp 5865 77
imp 5859 5866
imp 5867 77
* 1552 324
s 5869
= 116 5870
imp 5871 77
all 5872
imp 5873 77
* 1 5870
+ 5875 114
= 430 5876
imp 5877 77
all 5878
imp 5879 77
imp 5880 77
imp 5874 5881
imp 5882 77
* 1553 324
s 5884
= 87 5885
imp 5886 77
all 5887
imp 5888 77
* 1 5885
+ 5890 17
= 430 5891
imp 5892 77
all 5893
imp 5894 77
imp 5895 77
imp 5889 5896
imp 5897 77
* 1554 324
s 5899
= 7 5900
imp 5901 77
all 5902
imp 5903 77
* 1 5900
+ 5905 5
= 430 5906
imp 5907 77
all 5908
imp 5909 77
imp 5910 77
imp 5904 5911
imp 5912 77
+ 139 1999
= 304 5914
* 157 479
+ 2541 1999
= 5916 5917
+ 2545 1999
= 2544 5919
+ 2569 1999
= 5921 2571
imp 5922 77
imp 2548 5923
imp 5924 77
imp 5925 77
imp 5920 5926
imp 5927 77
imp 5928 77
imp 5918 5929
imp 5930 77
imp 5931 77
imp 5915 5932
imp 5933 77
imp 5934 77
imp 5913 5935
imp 5936 77
imp 5937 77
imp 5898 5938
imp 5939 77
imp 5940 77
imp 5883 5941
imp 5942 77
imp 5943 77
imp 5868 5944
imp 5945 77
imp 5946 77
imp 5853 5947
imp 5948 77
imp 5949 77
imp 5838 5950
imp 5951 77
imp 5952 77
imp 5826 5953
imp 5954 77
imp 5955 77
imp 5814 5956
imp 5957 77
imp 5958 77
imp 5802 5959
imp 5960 77
imp 5961 77
imp 5789 5962
imp 5963 77
imp 5964 77
imp 5775 5965
imp 5966 77
imp 5967 77
all 5968
imp 5969 77
imp 5970 77
all 5971
imp 5972 77
imp 5973 77
all 5974
imp 5975 77
imp 5976 77
all 5977
imp 5978 77
imp 5979 77
all 5980
imp 5981 77
imp 5982 77
all 5983
imp 5984 77
imp 5985 77
all 5986
imp 5987 77
imp 5988 77
all 5989
imp 5990 77
spec 5631 129 2739
imp 5243 2647
imp 2601 5993
all 5994
all 5995
* 86 2218
s 5997
= 7 5998
imp 5999 77
all 6000
imp 6001 77
* 1 5998
+ 6003 5
= 433 6004
imp 6005 77
all 6006
imp 6007 77
imp 6008 77
imp 6002 6009
imp 6010 77
imp 6011 2668
imp 2601 6012
all 6013
all 6014
s 2813
+ 6016 1
= 6017 2605
imp 6018 77
all 6019
imp 6020 77
+ 2610 2813
= 17 6022
imp 6023 77
all 6024
imp 6025 77
imp 6026 77
imp 6021 6027
imp 6028 77
imp 6029 77
imp 2604 6030
imp 6031 77
imp 6032 77
imp 173 6033
imp 6034 77
imp 6035 77
all 6036
imp 6037 77
imp 6038 77
all 6039
imp 6040 77
imp 1117 5358
imp 6042 77
imp 6043 77
imp 262 6044
imp 6045 77
imp 6046 77
all 6047
imp 6048 77
imp 6049 77
all 6050
imp 6051 77
* 218 4116
s 6053
= 87 6054
imp 6055 77
all 6056
imp 6057 77
* 1 6054
+ 6059 17
= 3868 6060
imp 6061 77
all 6062
imp 6063 77
imp 6064 77
imp 6058 6065
imp 6066 77
imp 6067 1248
imp 6068 77
imp 6069 77
all 6070
imp 6071 77
imp 6072 77
all 6073
imp 6074 77
imp 6075 628
imp 6076 77
imp 6077 77
imp 296 6078
imp 6079 77
imp 6080 77
all 6081
imp 6082 77
imp 6083 77
all 6084
imp 6085 77
imp 1121 6086
all 6087
imp 6088 77
imp 1293 6089
imp 6090 77
imp 6091 77
imp 262 6092
imp 6093 77
imp 6094 77
all 6095
imp 6096 77
imp 6097 77
all 6098
imp 6099 77
* 17 2813
+ 1 6101
= 5 6102
imp 6100 6103
imp 6052 6104
imp 1558 6105
all 6106
all 6107
all 6108
imp 6109 77
imp 6041 6110
imp 6111 77
imp 6112 77
imp 6015 6113
imp 6114 77
imp 6115 77
imp 5996 6116
imp 6117 77
imp 6118 77
imp 2597 6119
imp 6120 77
imp 6121 77
all 6122
imp 6123 77
imp 6124 77
all 6125
imp 6126 77
imp 6127 77
all 6128
imp 6129 77
imp 6130 77
all 6131
imp 6132 77
+ 415 1
= 6134 5480
imp 6135 77
all 6136
imp 6137 77
+ 5485 304
= 314 6139
imp 6140 77
all 6141
imp 6142 77
imp 6143 77
imp 6138 6144
imp 6145 77
+ 480 1
= 6147 5495
imp 6148 77
all 6149
imp 6150 77
+ 5500 479
= 314 6152
imp 6153 77
all 6154
imp 6155 77
imp 6156 77
imp 6151 6157
imp 6158 77
+ 353 1
= 6160 5510
imp 6161 77
all 6162
imp 6163 77
+ 5515 117
= 314 6165
imp 6166 77
all 6167
imp 6168 77
imp 6169 77
imp 6164 6170
imp 6171 77
= 765 5525
imp 6173 77
all 6174
imp 6175 77
+ 5530 129
= 314 6177
imp 6178 77
all 6179
imp 6180 77
imp 6181 77
imp 6176 6182
imp 6183 77
= 323 5540
imp 6185 77
all 6186
imp 6187 77
+ 5545 122
= 314 6189
imp 6190 77
all 6191
imp 6192 77
imp 6193 77
imp 6188 6194
imp 6195 77
* 39 1128
s 6197
= 219 6198
imp 6199 77
all 6200
imp 6201 77
* 1 6198
+ 6203 146
= 324 6204
imp 6205 77
all 6206
imp 6207 77
imp 6208 77
imp 6202 6209
imp 6210 77
* 157 1128
s 6212
= 264 6213
imp 6214 77
all 6215
imp 6216 77
* 1 6213
+ 6218 139
= 324 6219
imp 6220 77
all 6221
imp 6222 77
imp 6223 77
imp 6217 6224
imp 6225 77
* 1552 1128
s 6227
= 116 6228
imp 6229 77
all 6230
imp 6231 77
* 1 6228
+ 6233 114
= 324 6234
imp 6235 77
all 6236
imp 6237 77
imp 6238 77
imp 6232 6239
imp 6240 77
* 1553 1128
s 6242
= 87 6243
imp 6244 77
all 6245
imp 6246 77
* 1 6243
+ 6248 17
= 324 6249
imp 6250 77
all 6251
imp 6252 77
imp 6253 77
imp 6247 6254
imp 6255 77
* 1554 1128
s 6257
= 7 6258
imp 6259 77
all 6260
imp 6261 77
* 1 6258
+ 6263 5
= 324 6264
imp 6265 77
all 6266
imp 6267 77
imp 6268 77
imp 6262 6269
imp 6270 77
+ 139 314
= 297 6272
+ 2541 314
= 2303 6274
* 2181 428
+ 2545 314
= 6276 6277
+ 2569 314
= 6279 2571
imp 6280 77
imp 2548 6281
imp 6282 77
imp 6283 77
imp 6278 6284
imp 6285 77
imp 6286 77
imp 6275 6287
imp 6288 77
imp 6289 77
imp 6273 6290
imp 6291 77
imp 6292 77
imp 6271 6293
imp 6294 77
imp 6295 77
imp 6256 6296
imp 6297 77
imp 6298 77
imp 6241 6299
imp 6300 77
imp 6301 77
imp 6226 6302
imp 6303 77
imp 6304 77
imp 6211 6305
imp 6306 77
imp 6307 77
imp 6196 6308
imp 6309 77
imp 6310 77
imp 6184 6311
imp 6312 77
imp 6313 77
imp 6172 6314
imp 6315 77
imp 6316 77
imp 6159 6317
imp 6318 77
imp 6319 77
imp 6146 6320
imp 6321 77
imp 6322 77
imp 6133 6323
imp 6324 77
imp 6325 77
all 6326
imp 6327 77
imp 6328 77
all 6329
imp 6330 77
imp 6331 77
all 6332
imp 6333 77
imp 6334 77
all 6335
imp 6336 77
imp 6337 77
all 6338
imp 6339 77
imp 6340 77
all 6341
imp 6342 77
imp 6343 77
all 6344
imp 6345 77
spec 5989 146 2739
imp 5653 2647
imp 2601 6348
all 6349
all 6350
* 86 442
s 6352
= 7 6353
imp 6354 77
all 6355
imp 6356 77
* 1 6353
+ 6358 5
= 2218 6359
imp 6360 77
all 6361
imp 6362 77
imp 6363 77
imp 6357 6364
imp 6365 77
imp 6366 2668
imp 2601 6367
all 6368
all 6369
s 2806
+ 6371 1
= 6372 2605
imp 6373 77
all 6374
imp 6375 77
+ 2610 2806
= 17 6377
imp 6378 77
all 6379
imp 6380 77
imp 6381 77
imp 6376 6382
imp 6383 77
imp 6384 77
imp 2604 6385
imp 6386 77
imp 6387 77
imp 173 6388
imp 6389 77
imp 6390 77
all 6391
imp 6392 77
imp 6393 77
all 6394
imp 6395 77
imp 1117 5731
imp 6397 77
imp 6398 77
imp 262 6399
imp 6400 77
imp 6401 77
all 6402
imp 6403 77
imp 6404 77
all 6405
imp 6406 77
* 218 4109
s 6408
= 87 6409
imp 6410 77
all 6411
imp 6412 77
* 1 6409
+ 6414 17
= 4116 6415
imp 6416 77
all 6417
imp 6418 77
imp 6419 77
imp 6413 6420
imp 6421 77
imp 6422 1248
imp 6423 77
imp 6424 77
all 6425
imp 6426 77
imp 6427 77
all 6428
imp 6429 77
imp 6430 628
imp 6431 77
imp 6432 77
imp 296 6433
imp 6434 77
imp 6435 77
all 6436
imp 6437 77
imp 6438 77
all 6439
imp 6440 77
imp 1121 6441
all 6442
imp 6443 77
imp 1293 6444
imp 6445 77
imp 6446 77
imp 262 6447
imp 6448 77
imp 6449 77
all 6450
imp 6451 77
imp 6452 77
all 6453
imp 6454 77
* 17 2806
+ 1 6456
= 5 6457
imp 6455 6458
imp 6407 6459
imp 1558 6460
all 6461
all 6462
all 6463
imp 6464 77
imp 6396 6465
imp 6466 77
imp 6467 77
imp 6370 6468
imp 6469 77
imp 6470 77
imp 6351 6471
imp 6472 77
imp 6473 77
imp 2597 6474
imp 6475 77
imp 6476 77
all 6477
imp 6478 77
imp 6479 77
all 6480
imp 6481 77
imp 6482 77
all 6483
imp 6484 77
imp 6485 77
all 6486
imp 6487 77
= 5790 5840
imp 6489 77
all 6490
imp 6491 77
+ 5845 297
= 430 6493
imp 6494 77
all 6495
imp 6496 77
imp 6497 77
imp 6492 6498
imp 6499 77
s 666
+ 6501 1
= 6502 5855
imp 6503 77
all 6504
imp 6505 77
+ 5860 666
= 430 6507
imp 6508 77
all 6509
imp 6510 77
imp 6511 77
imp 6506 6512
imp 6513 77
+ 1070 1
= 6515 5870
imp 6516 77
all 6517
imp 6518 77
+ 5875 428
= 430 6520
imp 6521 77
all 6522
imp 6523 77
imp 6524 77
imp 6519 6525
imp 6526 77
= 1138 5885
imp 6528 77
all 6529
imp 6530 77
+ 5890 174
= 430 6532
imp 6533 77
all 6534
imp 6535 77
imp 6536 77
imp 6531 6537
imp 6538 77
= 323 5900
imp 6540 77
all 6541
imp 6542 77
+ 5905 122
= 430 6544
imp 6545 77
all 6546
imp 6547 77
imp 6548 77
imp 6543 6549
imp 6550 77
* 39 304
s 6552
= 219 6553
imp 6554 77
all 6555
imp 6556 77
* 1 6553
+ 6558 146
= 1128 6559
imp 6560 77
all 6561
imp 6562 77
imp 6563 77
imp 6557 6564
imp 6565 77
* 157 304
s 6567
= 264 6568
imp 6569 77
all 6570
imp 6571 77
* 1 6568
+ 6573 139
= 1128 6574
imp 6575 77
all 6576
imp 6577 77
imp 6578 77
imp 6572 6579
imp 6580 77
* 1552 304
s 6582
= 116 6583
imp 6584 77
all 6585
imp 6586 77
* 1 6583
+ 6588 114
= 1128 6589
imp 6590 77
all 6591
imp 6592 77
imp 6593 77
imp 6587 6594
imp 6595 77
* 1553 304
s 6597
= 87 6598
imp 6599 77
all 6600
imp 6601 77
* 1 6598
+ 6603 17
= 1128 6604
imp 6605 77
all 6606
imp 6607 77
imp 6608 77
imp 6602 6609
imp 6610 77
* 1554 304
s 6612
= 7 6613
imp 6614 77
all 6615
imp 6616 77
* 1 6613
+ 6618 5
= 1128 6619
imp 6620 77
all 6621
imp 6622 77
imp 6623 77
imp 6617 6624
imp 6625 77
+ 139 430
= 479 6627
+ 2541 430
= 2953 6629
* 2181 361
+ 2545 430
= 6631 6632
= 280 5
+ 2569 430
= 6635 2571
imp 6636 77
imp 6634 6637
imp 6638 77
imp 6639 77
imp 6633 6640
imp 6641 77
imp 6642 77
imp 6630 6643
imp 6644 77
imp 6645 77
imp 6628 6646
imp 6647 77
imp 6648 77
imp 6626 6649
imp 6650 77
imp 6651 77
imp 6611 6652
imp 6653 77
imp 6654 77
imp 6596 6655
imp 6656 77
imp 6657 77
imp 6581 6658
imp 6659 77
imp 6660 77
imp 6566 6661
imp 6662 77
imp 6663 77
imp 6551 6664
imp 6665 77
imp 6666 77
imp 6539 6667
imp 6668 77
imp 6669 77
imp 6527 6670
imp 6671 77
imp 6672 77
imp 6514 6673
imp 6674 77
imp 6675 77
imp 6500 6676
imp 6677 77
imp 6678 77
imp 6488 6679
imp 6680 77
imp 6681 77
all 6682
imp 6683 77
imp 6684 77
all 6685
imp 6686 77
imp 6687 77
all 6688
imp 6689 77
imp 6690 77
all 6691
imp 6692 77
imp 6693 77
all 6694
imp 6695 77
imp 6696 77
all 6697
imp 6698 77
spec 6344 114 2739
imp 6011 2647
imp 2601 6701
all 6702
all 6703
* 86 1999
s 6705
= 7 6706
imp 6707 77
all 6708
imp 6709 77
* 1 6706
+ 6711 5
= 442 6712
imp 6713 77
all 6714
imp 6715 77
imp 6716 77
imp 6710 6717
imp 6718 77
imp 6719 2668
imp 2601 6720
all 6721
all 6722
s 2862
+ 6724 1
= 6725 2605
imp 6726 77
all 6727
imp 6728 77
+ 2610 2862
= 17 6730
imp 6731 77
all 6732
imp 6733 77
imp 6734 77
imp 6729 6735
imp 6736 77
imp 6737 77
imp 2604 6738
imp 6739 77
imp 6740 77
imp 173 6741
imp 6742 77
imp 6743 77
all 6744
imp 6745 77
imp 6746 77
all 6747
imp 6748 77
imp 1117 6089
imp 6750 77
imp 6751 77
imp 262 6752
imp 6753 77
imp 6754 77
all 6755
imp 6756 77
imp 6757 77
all 6758
imp 6759 77
* 218 4404
s 6761
= 87 6762
imp 6763 77
all 6764
imp 6765 77
* 1 6762
+ 6767 17
= 4109 6768
imp 6769 77
all 6770
imp 6771 77
imp 6772 77
imp 6766 6773
imp 6774 77
imp 6775 1248
imp 6776 77
imp 6777 77
all 6778
imp 6779 77
imp 6780 77
all 6781
imp 6782 77
imp 6783 628
imp 6784 77
imp 6785 77
imp 296 6786
imp 6787 77
imp 6788 77
all 6789
imp 6790 77
imp 6791 77
all 6792
imp 6793 77
imp 1121 6794
all 6795
imp 6796 77
imp 1293 6797
imp 6798 77
imp 6799 77
imp 262 6800
imp 6801 77
imp 6802 77
all 6803
imp 6804 77
imp 6805 77
all 6806
imp 6807 77
* 17 2862
+ 1 6809
= 5 6810
imp 6808 6811
imp 6760 6812
imp 1558 6813
all 6814
all 6815
all 6816
imp 6817 77
imp 6749 6818
imp 6819 77
imp 6820 77
imp 6723 6821
imp 6822 77
imp 6823 77
imp 6704 6824
imp 6825 77
imp 6826 77
imp 2597 6827
imp 6828 77
imp 6829 77
all 6830
imp 6831 77
imp 6832 77
all 6833
imp 6834 77
imp 6835 77
all 6836
imp 6837 77
imp 6838 77
all 6839
imp 6840 77
= 6147 6198
imp 6842 77
all 6843
imp 6844 77
+ 6203 479
= 324 6846
imp 6847 77
all 6848
imp 6849 77
imp 6850 77
imp 6845 6851
imp 6852 77
= 6160 6213
imp 6854 77
all 6855
imp 6856 77
+ 6218 117
= 324 6858
imp 6859 77
all 6860
imp 6861 77
imp 6862 77
imp 6857 6863
imp 6864 77
= 1069 6228
imp 6866 77
all 6867
imp 6868 77
+ 6233 361
= 324 6870
imp 6871 77
all 6872
imp 6873 77
imp 6874 77
imp 6869 6875
imp 6876 77
= 2302 6243
imp 6878 77
all 6879
imp 6880 77
+ 6248 280
= 324 6882
imp 6883 77
all 6884
imp 6885 77
imp 6886 77
imp 6881 6887
imp 6888 77
= 765 6258
imp 6890 77
all 6891
imp 6892 77
+ 6263 129
= 324 6894
imp 6895 77
all 6896
imp 6897 77
imp 6898 77
imp 6893 6899
imp 6900 77
* 39 297
s 6902
= 219 6903
imp 6904 77
all 6905
imp 6906 77
* 1 6903
+ 6908 146
= 304 6909
imp 6910 77
all 6911
imp 6912 77
imp 6913 77
imp 6907 6914
imp 6915 77
* 157 297
s 6917
= 264 6918
imp 6919 77
all 6920
imp 6921 77
* 1 6918
+ 6923 139
= 304 6924
imp 6925 77
all 6926
imp 6927 77
imp 6928 77
imp 6922 6929
imp 6930 77
* 1552 297
s 6932
= 116 6933
imp 6934 77
all 6935
imp 6936 77
* 1 6933
+ 6938 114
= 304 6939
imp 6940 77
all 6941
imp 6942 77
imp 6943 77
imp 6937 6944
imp 6945 77
* 1553 297
s 6947
= 87 6948
imp 6949 77
all 6950
imp 6951 77
* 1 6948
+ 6953 17
= 304 6954
imp 6955 77
all 6956
imp 6957 77
imp 6958 77
imp 6952 6959
imp 6960 77
* 1554 297
s 6962
= 7 6963
imp 6964 77
all 6965
imp 6966 77
* 1 6963
+ 6968 5
= 304 6969
imp 6970 77
all 6971
imp 6972 77
imp 6973 77
imp 6967 6974
imp 6975 77
+ 139 324
= 666 6977
+ 2541 324
= 2081 6979
* 2181 174
+ 2545 324
= 6981 6982
= 220 5
* 2568 122
+ 6985 324
= 6986 2571
imp 6987 77
imp 6984 6988
imp 6989 77
imp 6990 77
imp 6983 6991
imp 6992 77
imp 6993 77
imp 6980 6994
imp 6995 77
imp 6996 77
imp 6978 6997
imp 6998 77
imp 6999 77
imp 6976 7000
imp 7001 77
imp 7002 77
imp 6961 7003
imp 7004 77
imp 7005 77
imp 6946 7006
imp 7007 77
imp 7008 77
imp 6931 7009
imp 7010 77
imp 7011 77
imp 6916 7012
imp 7013 77
imp 7014 77
imp 6901 7015
imp 7016 77
imp 7017 77
imp 6889 7018
imp 7019 77
imp 7020 77
imp 6877 7021
imp 7022 77
imp 7023 77
imp 6865 7024
imp 7025 77
imp 7026 77
imp 6853 7027
imp 7028 77
imp 7029 77
imp 6841 7030
imp 7031 77
imp 7032 77
all 7033
imp 7034 77
imp 7035 77
all 7036
imp 7037 77
imp 7038 77
all 7039
imp 7040 77
imp 7041 77
all 7042
imp 7043 77
imp 7044 77
all 7045
imp 7046 77
spec 6697 5 2739
imp 6366 2647
imp 2601 7049
all 7050
all 7051
* 86 314
s 7053
= 7 7054
imp 7055 77
all 7056
imp 7057 77
* 1 7054
+ 7059 5
= 1999 7060
imp 7061 77
all 7062
imp 7063 77
imp 7064 77
imp 7058 7065
imp 7066 77
imp 7067 2668
imp 2601 7068
all 7069
all 7070
+ 434 1
= 7072 2605
imp 7073 77
all 7074
imp 7075 77
+ 2610 433
= 17 7077
imp 7078 77
all 7079
imp 7080 77
imp 7081 77
imp 7076 7082
imp 7083 77
imp 7084 77
imp 2604 7085
imp 7086 77
imp 7087 77
imp 173 7088
imp 7089 77
imp 7090 77
all 7091
imp 7092 77
imp 7093 77
all 7094
imp 7095 77
imp 1117 6444
imp 7097 77
imp 7098 77
imp 262 7099
imp 7100 77
imp 7101 77
all 7102
imp 7103 77
imp 7104 77
all 7105
imp 7106 77
* 218 4424
s 7108
= 87 7109
imp 7110 77
all 7111
imp 7112 77
* 1 7109
+ 7114 17
= 4404 7115
imp 7116 77
all 7117
imp 7118 77
imp 7119 77
imp 7113 7120
imp 7121 77
imp 7122 1248
imp 7123 77
imp 7124 77
all 7125
imp 7126 77
imp 7127 77
all 7128
imp 7129 77
imp 7130 628
imp 7131 77
imp 7132 77
imp 296 7133
imp 7134 77
imp 7135 77
all 7136
imp 7137 77
imp 7138 77
all 7139
imp 7140 77
imp 1121 7141
all 7142
imp 7143 77
imp 1293 7144
imp 7145 77
imp 7146 77
imp 262 7147
imp 7148 77
imp 7149 77
all 7150
imp 7151 77
imp 7152 77
all 7153
imp 7154 77
* 17 433
+ 1 7156
= 5 7157
imp 7155 7158
imp 7107 7159
imp 1558 7160
all 7161
all 7162
all 7163
imp 7164 77
imp 7096 7165
imp 7166 77
imp 7167 77
imp 7071 7168
imp 7169 77
imp 7170 77
imp 7052 7171
imp 7172 77
imp 7173 77
imp 2597 7174
imp 7175 77
imp 7176 77
all 7177
imp 7178 77
imp 7179 77
all 7180
imp 7181 77
imp 7182 77
all 7183
imp 7184 77
imp 7185 77
all 7186
imp 7187 77
= 6502 6553
imp 7189 77
all 7190
imp 7191 77
+ 6558 666
= 1128 7193
imp 7194 77
all 7195
imp 7196 77
imp 7197 77
imp 7192 7198
imp 7199 77
= 6515 6568
imp 7201 77
all 7202
imp 7203 77
+ 6573 428
= 1128 7205
imp 7206 77
all 7207
imp 7208 77
imp 7209 77
imp 7204 7210
imp 7211 77
= 1138 6583
imp 7213 77
all 7214
imp 7215 77
+ 6588 174
= 1128 7217
imp 7218 77
all 7219
imp 7220 77
imp 7221 77
imp 7216 7222
imp 7223 77
= 2065 6598
imp 7225 77
all 7226
imp 7227 77
+ 6603 220
= 1128 7229
imp 7230 77
all 7231
imp 7232 77
imp 7233 77
imp 7228 7234
imp 7235 77
= 323 6613
imp 7237 77
all 7238
imp 7239 77
+ 6618 122
= 1128 7241
imp 7242 77
all 7243
imp 7244 77
imp 7245 77
imp 7240 7246
imp 7247 77
* 39 479
s 7249
= 6160 7250
imp 7251 77
all 7252
imp 7253 77
* 1 7250
+ 7255 117
= 297 7256
imp 7257 77
all 7258
imp 7259 77
imp 7260 77
imp 7254 7261
imp 7262 77
s 5916
= 264 7264
imp 7265 77
all 7266
imp 7267 77
* 1 7264
+ 7269 139
= 297 7270
imp 7271 77
all 7272
imp 7273 77
imp 7274 77
imp 7268 7275
imp 7276 77
* 1552 479
s 7278
= 116 7279
imp 7280 77
all 7281
imp 7282 77
* 1 7279
+ 7284 114
= 297 7285
imp 7286 77
all 7287
imp 7288 77
imp 7289 77
imp 7283 7290
imp 7291 77
* 1553 479
s 7293
= 87 7294
imp 7295 77
all 7296
imp 7297 77
* 1 7294
+ 7299 17
= 297 7300
imp 7301 77
all 7302
imp 7303 77
imp 7304 77
imp 7298 7305
imp 7306 77
* 1554 479
s 7308
= 7 7309
imp 7310 77
all 7311
imp 7312 77
* 1 7309
+ 7314 5
= 297 7315
imp 7316 77
all 7317
imp 7318 77
imp 7319 77
imp 7313 7320
imp 7321 77
+ 428 1128
= 117 7323
+ 2541 1128
= 3028 7325
* 2181 280
+ 2545 1128
= 7327 7328
= 129 5
+ 2569 1128
= 7331 2571
imp 7332 77
imp 7330 7333
imp 7334 77
imp 7335 77
imp 7329 7336
imp 7337 77
imp 7338 77
imp 7326 7339
imp 7340 77
imp 7341 77
imp 7324 7342
imp 7343 77
imp 7344 77
imp 7322 7345
imp 7346 77
imp 7347 77
imp 7307 7348
imp 7349 77
imp 7350 77
imp 7292 7351
imp 7352 77
imp 7353 77
imp 7277 7354
imp 7355 77
imp 7356 77
imp 7263 7357
imp 7358 77
imp 7359 77
imp 7248 7360
imp 7361 77
imp 7362 77
imp 7236 7363
imp 7364 77
imp 7365 77
imp 7224 7366
imp 7367 77
imp 7368 77
imp 7212 7369
imp 7370 77
imp 7371 77
imp 7200 7372
imp 7373 77
imp 7374 77
imp 7188 7375
imp 7376 77
imp 7377 77
all 7378
imp 7379 77
imp 7380 77
all 7381
imp 7382 77
imp 7383 77
all 7384
imp 7385 77
imp 7386 77
all 7387
imp 7388 77
spec 7045 220 2739
imp 6719 2647
imp 2601 7391
all 7392
all 7393
* 86 430
s 7395
= 7 7396
imp 7397 77
all 7398
imp 7399 77
* 1 7396
+ 7401 5
= 314 7402
imp 7403 77
all 7404
imp 7405 77
imp 7406 77
imp 7400 7407
imp 7408 77
imp 7409 2668
imp 2601 7410
all 7411
all 7412
s 2218
+ 7414 1
= 7415 2605
imp 7416 77
all 7417
imp 7418 77
+ 2610 2218
= 17 7420
imp 7421 77
all 7422
imp 7423 77
imp 7424 77
imp 7419 7425
imp 7426 77
imp 7427 77
imp 2604 7428
imp 7429 77
imp 7430 77
imp 173 7431
imp 7432 77
imp 7433 77
all 7434
imp 7435 77
imp 7436 77
all 7437
imp 7438 77
imp 1117 6797
imp 7440 77
imp 7441 77
imp 262 7442
imp 7443 77
imp 7444 77
all 7445
imp 7446 77
imp 7447 77
all 7448
imp 7449 77
* 218 2813
s 7451
= 87 7452
imp 7453 77
all 7454
imp 7455 77
* 1 7452
+ 7457 17
= 4424 7458
imp 7459 77
all 7460
imp 7461 77
imp 7462 77
imp 7456 7463
imp 7464 77
imp 7465 1248
imp 7466 77
imp 7467 77
all 7468
imp 7469 77
imp 7470 77
all 7471
imp 7472 77
imp 7473 628
imp 7474 77
imp 7475 77
imp 296 7476
imp 7477 77
imp 7478 77
all 7479
imp 7480 77
imp 7481 77
all 7482
imp 7483 77
imp 1121 7484
all 7485
imp 7486 77
imp 1293 7487
imp 7488 77
imp 7489 77
imp 262 7490
imp 7491 77
imp 7492 77
all 7493
imp 7494 77
imp 7495 77
all 7496
imp 7497 77
* 17 2218
+ 1 7499
= 5 7500
imp 7498 7501
imp 7450 7502
imp 1558 7503
all 7504
all 7505
all 7506
imp 7507 77
imp 7439 7508
imp 7509 77
imp 7510 77
imp 7413 7511
imp 7512 77
imp 7513 77
imp 7394 7514
imp 7515 77
imp 7516 77
imp 2597 7517
imp 7518 77
imp 7519 77
all 7520
imp 7521 77
imp 7522 77
all 7523
imp 7524 77
imp 7525 77
all 7526
imp 7527 77
imp 7528 77
all 7529
imp 7530 77
= 6160 6903
imp 7532 77
all 7533
imp 7534 77
+ 6908 117
= 304 7536
imp 7537 77
all 7538
imp 7539 77
imp 7540 77
imp 7535 7541
imp 7542 77
= 1069 6918
imp 7544 77
all 7545
imp 7546 77
+ 6923 361
= 304 7548
imp 7549 77
all 7550
imp 7551 77
imp 7552 77
imp 7547 7553
imp 7554 77
= 2302 6933
imp 7556 77
all 7557
imp 7558 77
+ 6938 280
= 304 7560
imp 7561 77
all 7562
imp 7563 77
imp 7564 77
imp 7559 7565
imp 7566 77
= 765 6948
imp 7568 77
all 7569
imp 7570 77
+ 6953 129
= 304 7572
imp 7573 77
all 7574
imp 7575 77
imp 7576 77
imp 7571 7577
imp 7578 77
= 219 6963
imp 7580 77
all 7581
imp 7582 77
+ 6968 146
= 304 7584
imp 7585 77
all 7586
imp 7587 77
imp 7588 77
imp 7583 7589
imp 7590 77
= 6515 2288
imp 7592 77
all 7593
imp 7594 77
+ 2293 428
= 479 7596
imp 7597 77
all 7598
imp 7599 77
imp 7600 77
imp 7595 7601
imp 7602 77
= 1138 2304
imp 7604 77
all 7605
imp 7606 77
+ 2309 174
= 479 7608
imp 7609 77
all 7610
imp 7611 77
imp 7612 77
imp 7607 7613
imp 7614 77
= 116 2319
imp 7616 77
all 7617
imp 7618 77
+ 2324 114
= 479 7620
imp 7621 77
all 7622
imp 7623 77
imp 7624 77
imp 7619 7625
imp 7626 77
= 87 2334
imp 7628 77
all 7629
imp 7630 77
+ 2339 17
= 479 7632
imp 7633 77
all 7634
imp 7635 77
imp 7636 77
imp 7631 7637
imp 7638 77
= 7 2349
imp 7640 77
all 7641
imp 7642 77
+ 2354 5
= 479 7644
imp 7645 77
all 7646
imp 7647 77
imp 7648 77
imp 7643 7649
imp 7650 77
+ 361 304
= 428 7652
* 157 280
+ 7654 304
= 1897 7655
* 2181 220
+ 2545 304
= 7657 7658
* 2568 139
+ 7660 304
= 7661 2571
imp 7662 77
imp 2548 7663
imp 7664 77
imp 7665 77
imp 7659 7666
imp 7667 77
imp 7668 77
imp 7656 7669
imp 7670 77
imp 7671 77
imp 7653 7672
imp 7673 77
imp 7674 77
imp 7651 7675
imp 7676 77
imp 7677 77
imp 7639 7678
imp 7679 77
imp 7680 77
imp 7627 7681
imp 7682 77
imp 7683 77
imp 7615 7684
imp 7685 77
imp 7686 77
imp 7603 7687
imp 7688 77
imp 7689 77
imp 7591 7690
imp 7691 77
imp 7692 77
imp 7579 7693
imp 7694 77
imp 7695 77
imp 7567 7696
imp 7697 77
imp 7698 77
imp 7555 7699
imp 7700 77
imp 7701 77
imp 7543 7702
imp 7703 77
imp 7704 77
imp 7531 7705
imp 7706 77
imp 7707 77
all 7708
imp 7709 77
imp 7710 77
all 7711
imp 7712 77
imp 7713 77
all 7714
imp 7715 77
spec 7387 122 2739
imp 7067 2647
imp 2601 7718
all 7719
all 7720
imp 2756 2668
imp 2601 7722
all 7723
all 7724
+ 443 1
= 7726 2605
imp 7727 77
all 7728
imp 7729 77
+ 2610 442
= 17 7731
imp 7732 77
all 7733
imp 7734 77
imp 7735 77
imp 7730 7736
imp 7737 77
imp 7738 77
imp 2604 7739
imp 7740 77
imp 7741 77
imp 173 7742
imp 7743 77
imp 7744 77
all 7745
imp 7746 77
imp 7747 77
all 7748
imp 7749 77
imp 1117 7144
imp 7751 77
imp 7752 77
imp 262 7753
imp 7754 77
imp 7755 77
all 7756
imp 7757 77
imp 7758 77
all 7759
imp 7760 77
imp 1293 2844
imp 7762 77
imp 7763 77
imp 262 7764
imp 7765 77
imp 7766 77
all 7767
imp 7768 77
imp 7769 77
all 7770
imp 7771 77
* 17 442
+ 1 7773
= 5 7774
imp 7772 7775
imp 7761 7776
imp 1558 7777
all 7778
all 7779
all 7780
imp 7781 77
imp 7750 7782
imp 7783 77
imp 7784 77
imp 7725 7785
imp 7786 77
imp 7787 77
imp 7721 7788
imp 7789 77
imp 7790 77
imp 2597 7791
imp 7792 77
imp 7793 77
all 7794
imp 7795 77
imp 7796 77
all 7797
imp 7798 77
imp 7799 77
all 7800
imp 7801 77
imp 7802 77
all 7803
imp 7804 77
= 6515 7250
imp 7806 77
all 7807
imp 7808 77
+ 7255 428
= 297 7810
imp 7811 77
all 7812
imp 7813 77
imp 7814 77
imp 7809 7815
imp 7816 77
= 1138 7264
imp 7818 77
all 7819
imp 7820 77
+ 7269 174
= 297 7822
imp 7823 77
all 7824
imp 7825 77
imp 7826 77
imp 7821 7827
imp 7828 77
= 2065 7279
imp 7830 77
all 7831
imp 7832 77
+ 7284 220
= 297 7834
imp 7835 77
all 7836
imp 7837 77
imp 7838 77
imp 7833 7839
imp 7840 77
= 323 7294
imp 7842 77
all 7843
imp 7844 77
+ 7299 122
= 297 7846
imp 7847 77
all 7848
imp 7849 77
imp 7850 77
imp 7845 7851
imp 7852 77
= 264 7309
imp 7854 77
all 7855
imp 7856 77
+ 7314 139
= 297 7858
imp 7859 77
all 7860
imp 7861 77
imp 7862 77
imp 7857 7863
imp 7864 77
= 1069 2939
imp 7866 77
all 7867
imp 7868 77
+ 2944 361
= 666 7870
imp 7871 77
all 7872
imp 7873 77
imp 7874 77
imp 7869 7875
imp 7876 77
= 765 2969
imp 7878 77
all 7879
imp 7880 77
+ 2974 129
= 666 7882
imp 7883 77
all 7884
imp 7885 77
imp 7886 77
imp 7881 7887
imp 7888 77
= 87 2984
imp 7890 77
all 7891
imp 7892 77
+ 2989 17
= 666 7894
imp 7895 77
all 7896
imp 7897 77
imp 7898 77
imp 7893 7899
imp 7900 77
= 7 2999
imp 7902 77
all 7903
imp 7904 77
+ 3004 5
= 666 7906
imp 7907 77
all 7908
imp 7909 77
imp 7910 77
imp 7905 7911
imp 7912 77
+ 174 297
= 361 7914
+ 1760 297
= 7654 7916
* 2181 122
+ 7918 297
= 2544 7919
= 146 5
* 2568 114
+ 7922 297
= 7923 2571
imp 7924 77
imp 7921 7925
imp 7926 77
imp 7927 77
imp 7920 7928
imp 7929 77
imp 7930 77
imp 7917 7931
imp 7932 77
imp 7933 77
imp 7915 7934
imp 7935 77
imp 7936 77
imp 7913 7937
imp 7938 77
imp 7939 77
imp 7901 7940
imp 7941 77
imp 7942 77
imp 7889 7943
imp 7944 77
imp 7945 77
imp 2967 7946
imp 7947 77
imp 7948 77
imp 7877 7949
imp 7950 77
imp 7951 77
imp 7865 7952
imp 7953 77
imp 7954 77
imp 7853 7955
imp 7956 77
imp 7957 77
imp 7841 7958
imp 7959 77
imp 7960 77
imp 7829 7961
imp 7962 77
imp 7963 77
imp 7817 7964
imp 7965 77
imp 7966 77
imp 7805 7967
imp 7968 77
imp 7969 77
all 7970
imp 7971 77
imp 7972 77
all 7973
imp 7974 77
spec 7714 139 2739
imp 7409 2647
imp 2601 7977
all 7978
all 7979
* 86 1128
s 7981
= 7 7982
imp 7983 77
all 7984
imp 7985 77
* 1 7982
+ 7987 5
= 324 7988
imp 7989 77
all 7990
imp 7991 77
imp 7992 77
imp 7986 7993
imp 7994 77
imp 7995 2668
imp 2601 7996
all 7997
all 7998
s 1999
+ 8000 1
= 8001 2605
imp 8002 77
all 8003
imp 8004 77
+ 2610 1999
= 17 8006
imp 8007 77
all 8008
imp 8009 77
imp 8010 77
imp 8005 8011
imp 8012 77
imp 8013 77
imp 2604 8014
imp 8015 77
imp 8016 77
imp 173 8017
imp 8018 77
imp 8019 77
all 8020
imp 8021 77
imp 8022 77
all 8023
imp 8024 77
imp 1117 7487
imp 8026 77
imp 8027 77
imp 262 8028
imp 8029 77
imp 8030 77
all 8031
imp 8032 77
imp 8033 77
all 8034
imp 8035 77
* 218 2862
s 8037
= 87 8038
imp 8039 77
all 8040
imp 8041 77
* 1 8038
+ 8043 17
= 2806 8044
imp 8045 77
all 8046
imp 8047 77
imp 8048 77
imp 8042 8049
imp 8050 77
imp 8051 1248
imp 8052 77
imp 8053 77
all 8054
imp 8055 77
imp 8056 77
all 8057
imp 8058 77
imp 8059 628
imp 8060 77
imp 8061 77
imp 296 8062
imp 8063 77
imp 8064 77
all 8065
imp 8066 77
imp 8067 77
all 8068
imp 8069 77
imp 1121 8070
all 8071
imp 8072 77
imp 1293 8073
imp 8074 77
imp 8075 77
imp 262 8076
imp 8077 77
imp 8078 77
all 8079
imp 8080 77
imp 8081 77
all 8082
imp 8083 77
* 17 1999
+ 1 8085
= 5 8086
imp 8084 8087
imp 8036 8088
imp 1558 8089
all 8090
all 8091
all 8092
imp 8093 77
imp 8025 8094
imp 8095 77
imp 8096 77
imp 7999 8097
imp 8098 77
imp 8099 77
imp 7980 8100
imp 8101 77
imp 8102 77
imp 2597 8103
imp 8104 77
imp 8105 77
all 8106
imp 8107 77
imp 8108 77
all 8109
imp 8110 77
imp 8111 77
all 8112
imp 8113 77
imp 8114 77
all 8115
imp 8116 77
= 1069 2288
imp 8118 77
all 8119
imp 8120 77
+ 2293 361
= 479 8122
imp 8123 77
all 8124
imp 8125 77
imp 8126 77
imp 8121 8127
imp 8128 77
= 765 2319
imp 8130 77
all 8131
imp 8132 77
+ 2324 129
= 479 8134
imp 8135 77
all 8136
imp 8137 77
imp 8138 77
imp 8133 8139
imp 8140 77
= 219 2334
imp 8142 77
all 8143
imp 8144 77
+ 2339 146
= 479 8146
imp 8147 77
all 8148
imp 8149 77
imp 8150 77
imp 8145 8151
imp 8152 77
= 116 2349
imp 8154 77
all 8155
imp 8156 77
+ 2354 114
= 479 8158
imp 8159 77
all 8160
imp 8161 77
imp 8162 77
imp 8157 8163
imp 8164 77
= 1138 2067
imp 8166 77
all 8167
imp 8168 77
+ 2072 174
= 117 8170
imp 8171 77
all 8172
imp 8173 77
imp 8174 77
imp 8169 8175
imp 8176 77
= 2065 2082
imp 8178 77
all 8179
imp 8180 77
+ 2087 220
= 117 8182
imp 8183 77
all 8184
imp 8185 77
imp 8186 77
imp 8181 8187
imp 8188 77
= 264 2112
imp 8190 77
all 8191
imp 8192 77
+ 2117 139
= 117 8194
imp 8195 77
all 8196
imp 8197 77
imp 8198 77
imp 8193 8199
imp 8200 77
+ 280 479
= 174 8202
+ 3663 479
= 1760 8204
+ 2182 479
= 7918 8206
= 139 114
* 2568 17
+ 8209 479
= 8210 2571
imp 8211 77
imp 8208 8212
imp 8213 77
imp 8214 77
imp 8207 8215
imp 8216 77
imp 8217 77
imp 8205 8218
imp 8219 77
imp 8220 77
imp 8203 8221
imp 8222 77
imp 8223 77
imp 2425 8224
imp 8225 77
imp 8226 77
imp 8201 8227
imp 8228 77
imp 8229 77
imp 2110 8230
imp 8231 77
imp 8232 77
imp 8189 8233
imp 8234 77
imp 8235 77
imp 8177 8236
imp 8237 77
imp 8238 77
imp 8165 8239
imp 8240 77
imp 8241 77
imp 8153 8242
imp 8243 77
imp 8244 77
imp 8141 8245
imp 8246 77
imp 8247 77
imp 2317 8248
imp 8249 77
imp 8250 77
imp 8129 8251
imp 8252 77
imp 8253 77
imp 8117 8254
imp 8255 77
imp 8256 77
all 8257
imp 8258 77
spec 7973 17 2739
= 2065 2954
imp 8261 77
all 8262
imp 8263 77
+ 2959 220
= 666 8265
imp 8266 77
all 8267
imp 8268 77
imp 8269 77
imp 8264 8270
imp 8271 77
= 323 2969
imp 8273 77
all 8274
imp 8275 77
+ 2974 122
= 666 8277
imp 8278 77
all 8279
imp 8280 77
imp 8281 77
imp 8276 8282
imp 8283 77
= 264 2984
imp 8285 77
all 8286
imp 8287 77
+ 2989 139
= 666 8289
imp 8290 77
all 8291
imp 8292 77
imp 8293 77
imp 8288 8294
imp 8295 77
= 87 2999
imp 8297 77
all 8298
imp 8299 77
+ 3004 17
= 666 8301
imp 8302 77
all 8303
imp 8304 77
imp 8305 77
imp 8300 8306
imp 8307 77
= 2302 3014
imp 8309 77
all 8310
imp 8311 77
+ 3019 280
= 428 8313
imp 8314 77
all 8315
imp 8316 77
imp 8317 77
imp 8312 8318
imp 8319 77
= 765 3029
imp 8321 77
all 8322
imp 8323 77
+ 3034 129
= 428 8325
imp 8326 77
all 8327
imp 8328 77
imp 8329 77
imp 8324 8330
imp 8331 77
= 219 3044
imp 8333 77
all 8334
imp 8335 77
+ 3049 146
= 428 8337
imp 8338 77
all 8339
imp 8340 77
imp 8341 77
imp 8336 8342
imp 8343 77
= 116 3059
imp 8345 77
all 8346
imp 8347 77
+ 3064 114
= 428 8349
imp 8350 77
all 8351
imp 8352 77
imp 8353 77
imp 8348 8354
imp 8355 77
imp 3711 77
imp 3708 8357
imp 8358 77
imp 8359 77
imp 3707 8360
imp 8361 77
imp 8362 77
imp 3705 8363
imp 8364 77
imp 8365 77
imp 3703 8366
imp 8367 77
imp 8368 77
imp 3087 8369
imp 8370 77
imp 8371 77
imp 8356 8372
imp 8373 77
imp 8374 77
imp 8344 8375
imp 8376 77
imp 8377 77
imp 8332 8378
imp 8379 77
imp 8380 77
imp 8320 8381
imp 8382 77
imp 8383 77
imp 8308 8384
imp 8385 77
imp 8386 77
imp 8296 8387
imp 8388 77
imp 8389 77
imp 8284 8390
imp 8391 77
imp 8392 77
imp 8272 8393
imp 8394 77
imp 8395 77
imp 2952 8396
imp 8397 77
imp 8398 77
imp 2937 8399
imp 8400 77
spec 8257 1 2739
mp 2937 2739 2739
mp 2952 2739 2739
mp 8272 2739 2739
mp 8284 2739 2739
mp 8296 2739 2739
mp 8308 2739 2739
mp 8320 2739 2739
mp 8332 2739 2739
mp 8344 2739 2739
mp 8356 2739 2739
mp 3087 2739 2739
mp 3703 2739 2739
mp 3705 2739 2739
mp 3707 2739 2739
mp 3708 2739 2739
mp 3711 8417 2739
intro 8418
mp 8359 8416 8419
intro 8420
mp 8362 8415 8421
intro 8422
mp 8365 8414 8423
intro 8424
mp 8368 8413 8425
intro 8426
mp 8371 8412 8427
intro 8428
mp 8374 8411 8429
intro 8430
mp 8377 8410 8431
intro 8432
mp 8380 8409 8433
intro 8434
mp 8383 8408 8435
intro 8436
mp 8386 8407 8437
intro 8438
mp 8389 8406 8439
intro 8440
mp 8392 8405 8441
intro 8442
mp 8395 8404 8443
intro 8444
mp 8398 8403 8445
intro 8446
mp 8401 8402 8447
intro 8448
mp 8259 8260 8449
intro 8450
mp 7975 7976 8451
intro 8452
mp 7716 7717 8453
intro 8454
mp 7389 7390 8455
intro 8456
mp 7047 7048 8457
intro 8458
mp 6699 6700 8459
intro 8460
mp 6346 6347 8461
intro 8462
mp 5991 5992 8463
intro 8464
mp 5633 5634 8465
intro 8466
mp 5208 5209 8467
intro 8468
mp 4780 4781 8469
intro 8470
mp 4402 4403 8471
intro 8472
mp 4107 4108 8473
intro 8474
mp 3866 3867 8475
intro 8476
intro 8477
+ 0 1882
+ 8479 2428
+ 8480 2436
+ 8481 3696
* 1554 17
+ 8482 8483
+ 3691 2447
+ 8485 7308
= 8484 8486
imp 8208 8211
imp 8207 8488
imp 8205 8489
imp 8203 8490
imp 8487 8491
+ 0 3013
* 1554 280
+ 8493 8494
+ 8495 2434
+ 8496 3688
+ 8497 2441
+ 8481 2445
+ 8499 2447
+ 8500 6962
= 8498 8501
imp 7921 7924
imp 7920 8503
imp 7917 8504
imp 7915 8505
imp 8502 8506
all 8507
+ 0 2066
+ 8509 2449
* 2433 220
+ 8510 8511
+ 8512 2436
* 1554 139
+ 8513 8514
+ 8495 2443
+ 8516 2445
+ 8517 2447
+ 8518 6612
= 8515 8519
imp 2548 7662
imp 7659 8521
imp 7656 8522
imp 7653 8523
imp 8520 8524
all 8525
all 8526
+ 0 2938
+ 8528 3073
* 2433 280
+ 8529 8530
+ 8531 2434
+ 8532 2438
+ 8509 2441
+ 8534 2443
+ 8535 2445
+ 8536 2447
+ 8537 6257
= 8533 8538
imp 7330 7332
imp 7329 8540
imp 7326 8541
imp 7324 8542
imp 8539 8543
all 8544
all 8545
all 8546
+ 0 2287
+ 8548 2411
* 2433 174
+ 8549 8550
+ 8551 8511
+ 8552 3694
+ 2448 5899
= 8553 8554
imp 6984 6987
imp 6983 8556
imp 6980 8557
imp 6978 8558
imp 8555 8559
all 8560
all 8561
all 8562
all 8563
+ 0 7249
+ 8565 2998
* 2433 361
+ 8566 8567
+ 8568 8530
+ 8569 2438
+ 2448 5539
= 8570 8571
imp 6634 6636
imp 6633 8573
imp 6630 8574
imp 6628 8575
imp 8572 8576
all 8577
all 8578
all 8579
all 8580
all 8581
+ 0 6902
+ 8583 2348
* 2433 428
+ 8584 8585
+ 8586 2436
+ 8587 2438
+ 2448 5111
= 8588 8589
imp 2548 6280
imp 6278 8591
imp 6275 8592
imp 6273 8593
imp 8590 8594
all 8595
all 8596
all 8597
all 8598
all 8599
all 8600
+ 0 6552
+ 8602 7308
+ 8603 2434
+ 8604 2436
+ 8605 2438
+ 2448 5464
= 8606 8607
imp 2548 5922
imp 5920 8609
imp 5918 8610
imp 5915 8611
imp 8608 8612
all 8613
all 8614
all 8615
all 8616
all 8617
all 8618
all 8619
+ 0 6197
+ 8621 2428
+ 8622 2434
+ 8623 2436
+ 8624 2438
+ 2448 5036
= 8625 8626
imp 2548 5561
imp 5559 8628
imp 5557 8629
imp 5555 8630
imp 8627 8631
all 8632
all 8633
all 8634
all 8635
all 8636
all 8637
all 8638
all 8639
+ 2448 4645
= 2439 8641
imp 2548 5133
imp 5131 8643
imp 5129 8644
imp 5127 8645
imp 8642 8646
all 8647
all 8648
all 8649
all 8650
all 8651
all 8652
all 8653
all 8654
all 8655
mp 2588 2739 2739
spec 2587 666 8657
spec 8656 280 8658
spec 8640 129 8659
spec 8620 146 8660
spec 8601 114 8661
spec 8582 5 8662
spec 8564 220 8663
spec 8547 122 8664
spec 8527 139 8665
spec 8508 17 8666
spec 8492 1 8667
mp 3701 8668 2739
mp 3703 8669 2739
mp 3705 8670 2739
mp 3707 8671 2739
mp 3708 8672 2739
mp 3711 8478 8673
intro 8674
+ 8479 2192
+ 8676 7918
+ 8677 2184
+ 3677 2190
+ 8679 7293
= 8678 8680
imp 8207 2524
imp 8205 8682
imp 8203 8683
imp 8681 8684
+ 8493 3438
+ 8686 2544
* 1553 146
+ 8687 8688
+ 8676 2188
+ 8690 2190
+ 8691 6947
= 8689 8692
+ 2188 297
= 2544 8694
= 146 1
imp 8695 8696
imp 7917 8697
imp 7915 8698
imp 8693 8699
all 8700
+ 8509 2162
+ 8702 7657
+ 8703 2179
+ 8493 2186
+ 8705 2188
+ 8706 2190
+ 8707 6597
= 8704 8708
+ 1792 304
= 1897 8710
+ 2188 304
= 7657 8712
= 122 1
imp 8713 8714
imp 8711 8715
imp 7653 8716
imp 8709 8717
all 8718
all 8719
+ 8528 3058
+ 8721 7327
+ 8722 3675
+ 2191 6242
= 8723 8724
+ 114 1128
= 117 8726
+ 1792 1128
= 3028 8728
+ 2188 1128
= 7327 8730
= 129 1
imp 8731 8732
imp 8729 8733
imp 8727 8734
imp 8725 8735
all 8736
all 8737
all 8738
+ 8548 2111
+ 8740 6981
+ 8741 2184
+ 2191 5884
= 8742 8743
+ 114 324
= 666 8745
+ 1792 324
= 2081 8747
+ 2188 324
= 6981 8749
imp 8750 2524
imp 8748 8751
imp 8746 8752
imp 8744 8753
all 8754
all 8755
all 8756
all 8757
+ 8565 2983
+ 8759 2182
+ 8760 2184
+ 2191 5524
= 8761 8762
+ 114 430
= 479 8764
+ 1792 430
= 2953 8766
+ 2188 430
= 2182 8768
imp 8769 2524
imp 8767 8770
imp 8765 8771
imp 8763 8772
all 8773
all 8774
all 8775
all 8776
all 8777
+ 8583 2179
+ 8779 2182
+ 8780 2184
+ 2191 5096
= 8781 8782
+ 114 314
= 297 8784
+ 1792 314
= 1775 8786
+ 2188 314
= 2182 8788
imp 8789 2524
imp 8787 8790
imp 8785 8791
imp 8783 8792
all 8793
all 8794
all 8795
all 8796
all 8797
all 8798
+ 2191 5449
= 2185 8800
+ 114 1999
= 129 8802
+ 1792 1999
= 1775 8804
+ 2188 1999
= 2182 8806
imp 8807 2524
imp 8805 8808
imp 8803 8809
imp 8801 8810
all 8811
all 8812
all 8813
all 8814
all 8815
all 8816
all 8817
mp 2537 2739 2739
spec 2536 666 8819
spec 8818 280 8820
spec 8799 129 8821
spec 8778 146 8822
spec 8758 114 8823
spec 8739 220 8824
spec 8720 122 8825
spec 8701 139 8826
spec 8685 17 8827
mp 3685 8828 2739
mp 3703 8829 2739
mp 3705 8830 2739
mp 3707 8831 2739
mp 3708 8675 8832
intro 8833
+ 8479 1951
+ 8835 1977
+ 3668 1975
+ 8837 7278
= 8836 8838
+ 2504 479
= 7918 8840
imp 8205 8841
imp 8203 8842
imp 8839 8843
* 1552 280
+ 8493 8845
+ 8846 3355
+ 8479 1973
+ 8848 1975
+ 8849 6932
= 8847 8850
+ 2500 297
= 7654 8852
+ 2504 297
= 2544 8854
imp 8853 8855
imp 7915 8856
imp 8851 8857
all 8858
+ 8509 1912
+ 8860 1951
+ 1976 6582
= 8861 8862
+ 17 304
= 428 8864
+ 2500 304
= 1897 8866
+ 2504 304
= 7657 8868
imp 8867 8869
imp 8865 8870
imp 8863 8871
all 8872
all 8873
+ 8528 3043
+ 8875 1970
+ 1976 6227
= 8876 8877
+ 17 1128
= 117 8879
+ 2500 1128
= 3028 8881
+ 2504 1128
= 2503 8883
imp 8882 8884
imp 8880 8885
imp 8878 8886
all 8887
all 8888
all 8889
+ 8548 1968
+ 8891 1970
+ 1976 5869
= 8892 8893
+ 17 324
= 666 8895
+ 2500 324
= 1796 8897
+ 2504 324
= 2503 8899
imp 8898 8900
imp 8896 8901
imp 8894 8902
all 8903
all 8904
all 8905
all 8906
+ 1976 5509
= 1971 8908
+ 17 430
= 146 8910
+ 2500 430
= 1796 8912
+ 2504 430
= 2503 8914
imp 8913 8915
imp 8911 8916
imp 8909 8917
all 8918
all 8919
all 8920
all 8921
all 8922
mp 2516 2739 2739
spec 2515 666 8924
spec 8923 280 8925
spec 8907 129 8926
spec 8890 146 8927
spec 8874 220 8928
spec 8859 122 8929
spec 8844 139 8930
mp 3674 8931 2739
mp 3703 8932 2739
mp 3705 8933 2739
mp 3707 8834 8934
intro 8935
+ 8479 1760
+ 2427 1794
+ 8938 5916
= 8937 8939
+ 1794 479
= 1760 8941
imp 8203 8942
imp 8940 8943
+ 8493 7654
+ 1795 6917
= 8945 8946
+ 5 297
= 361 8948
+ 1794 297
= 7654 8950
imp 8949 8951
imp 8947 8952
all 8953
+ 8509 1792
+ 1795 6567
= 8955 8956
+ 5 304
= 428 8958
+ 1794 304
= 1792 8960
imp 8959 8961
imp 8957 8962
all 8963
all 8964
+ 1795 6212
= 1793 8966
+ 5 1128
= 114 8968
+ 1794 1128
= 1792 8970
imp 8969 8971
imp 8967 8972
all 8973
all 8974
all 8975
mp 2496 2739 2739
spec 2495 666 8977
spec 8976 280 8978
spec 8965 129 8979
spec 8954 220 8980
spec 8944 122 8981
mp 3667 8982 2739
mp 3703 8983 2739
mp 3705 8936 8984
intro 8985
+ 1665 7249
= 8479 8987
+ 1 479
= 174 8989
imp 8988 8990
+ 1665 6902
= 1664 8992
+ 1 297
= 5 8994
imp 8993 8995
all 8996
mp 2484 2739 2739
spec 2483 666 8998
spec 8997 280 8999
spec 8991 220 9000
mp 3662 9001 2739
mp 3703 8986 9002
intro 9003
* 17 1128
+ 1 9005
= 5 9006
imp 2277 9007
imp 2266 9008
imp 1558 9009
all 9010
all 9011
all 9012
imp 2425 8487
imp 8201 9014
imp 2110 9015
imp 8189 9016
imp 8177 9017
imp 8165 9018
imp 8153 9019
imp 8141 9020
imp 2317 9021
imp 8129 9022
imp 9013 9023
imp 1117 2893
imp 9025 77
imp 9026 77
imp 262 9027
imp 9028 77
imp 9029 77
all 9030
imp 9031 77
imp 9032 77
all 9033
imp 9034 77
imp 1293 3591
imp 9036 77
imp 9037 77
imp 262 9038
imp 9039 77
imp 9040 77
all 9041
imp 9042 77
imp 9043 77
all 9044
imp 9045 77
* 17 324
+ 1 9047
= 5 9048
imp 9046 9049
imp 9035 9050
imp 1558 9051
all 9052
all 9053
all 9054
imp 7913 8502
imp 7901 9056
imp 7889 9057
imp 2967 9058
imp 7877 9059
imp 7865 9060
imp 7853 9061
imp 7841 9062
imp 7829 9063
imp 7817 9064
imp 9055 9065
all 9066
imp 1117 8073
imp 9068 77
imp 9069 77
imp 262 9070
imp 9071 77
imp 9072 77
all 9073
imp 9074 77
imp 9075 77
all 9076
imp 9077 77
imp 1293 2255
imp 9079 77
imp 9080 77
imp 262 9081
imp 9082 77
imp 9083 77
all 9084
imp 9085 77
imp 9086 77
all 9087
imp 9088 77
* 17 430
+ 1 9090
= 5 9091
imp 9089 9092
imp 9078 9093
imp 1558 9094
all 9095
all 9096
all 9097
imp 7651 8520
imp 7639 9099
imp 7627 9100
imp 7615 9101
imp 7603 9102
imp 7591 9103
imp 7579 9104
imp 7567 9105
imp 7555 9106
imp 7543 9107
imp 9098 9108
all 9109
all 9110
imp 7322 8539
imp 7307 9112
imp 7292 9113
imp 7277 9114
imp 7263 9115
imp 7248 9116
imp 7236 9117
imp 7224 9118
imp 7212 9119
imp 7200 9120
imp 2913 9121
all 9122
all 9123
all 9124
imp 6976 8555
imp 6961 9126
imp 6946 9127
imp 6931 9128
imp 6916 9129
imp 6901 9130
imp 6889 9131
imp 6877 9132
imp 6865 9133
imp 6853 9134
imp 8093 9135
all 9136
all 9137
all 9138
all 9139
imp 6626 8572
imp 6611 9141
imp 6596 9142
imp 6581 9143
imp 6566 9144
imp 6551 9145
imp 6539 9146
imp 6527 9147
imp 6514 9148
imp 6500 9149
imp 7781 9150
all 9151
all 9152
all 9153
all 9154
all 9155
imp 6271 8590
imp 6256 9157
imp 6241 9158
imp 6226 9159
imp 6211 9160
imp 6196 9161
imp 6184 9162
imp 6172 9163
imp 6159 9164
imp 6146 9165
imp 7507 9166
all 9167
all 9168
all 9169
all 9170
all 9171
all 9172
imp 5913 8608
imp 5898 9174
imp 5883 9175
imp 5868 9176
imp 5853 9177
imp 5838 9178
imp 5826 9179
imp 5814 9180
imp 5802 9181
imp 5789 9182
imp 7164 9183
all 9184
all 9185
all 9186
all 9187
all 9188
all 9189
all 9190
imp 5553 8627
imp 5538 9192
imp 5523 9193
imp 5508 9194
imp 5493 9195
imp 5478 9196
imp 5463 9197
imp 5448 9198
imp 5433 9199
imp 5418 9200
imp 6817 9201
all 9202
all 9203
all 9204
all 9205
all 9206
all 9207
all 9208
all 9209
imp 5125 8642
imp 5110 9211
imp 5095 9212
imp 5080 9213
imp 5065 9214
imp 5050 9215
imp 5035 9216
imp 5020 9217
imp 5005 9218
imp 4990 9219
imp 6464 9220
all 9221
all 9222
all 9223
all 9224
all 9225
all 9226
all 9227
all 9228
all 9229
imp 6100 2280
imp 6052 9231
imp 1558 9232
all 9233
all 9234
all 9235
= 219 5405
imp 9237 77
all 9238
imp 9239 77
+ 5410 146
= 442 9241
imp 9242 77
all 9243
imp 9244 77
imp 9245 77
imp 9240 9246
imp 9247 77
= 264 5420
imp 9249 77
all 9250
imp 9251 77
+ 5425 139
= 442 9253
imp 9254 77
all 9255
imp 9256 77
imp 9257 77
imp 9252 9258
imp 9259 77
= 116 5435
imp 9261 77
all 9262
imp 9263 77
+ 5440 114
= 442 9265
imp 9266 77
all 9267
imp 9268 77
imp 9269 77
imp 9264 9270
imp 9271 77
= 87 5450
imp 9273 77
all 9274
imp 9275 77
+ 5455 17
= 442 9277
imp 9278 77
all 9279
imp 9280 77
imp 9281 77
imp 9276 9282
imp 9283 77
= 7 5465
imp 9285 77
all 9286
imp 9287 77
+ 5470 5
= 442 9289
imp 9290 77
all 9291
imp 9292 77
imp 9293 77
imp 9288 9294
imp 9295 77
imp 9296 2451
imp 9284 9297
imp 9272 9298
imp 9260 9299
imp 9248 9300
imp 4659 9301
imp 4644 9302
imp 4629 9303
imp 4614 9304
imp 4599 9305
imp 9236 9306
all 9307
all 9308
all 9309
all 9310
all 9311
all 9312
all 9313
all 9314
all 9315
all 9316
= 3880 2007
imp 9318 77
all 9319
imp 9320 77
imp 9321 77
imp 2005 9322
imp 9323 77
imp 9324 1248
imp 9325 77
imp 9326 77
all 9327
imp 9328 77
imp 9329 77
all 9330
imp 9331 77
imp 9332 628
imp 9333 77
imp 9334 77
imp 296 9335
imp 9336 77
imp 9337 77
all 9338
imp 9339 77
imp 9340 77
all 9341
imp 9342 77
imp 1121 9343
all 9344
imp 9345 77
imp 1293 9346
imp 9347 77
imp 9348 77
imp 262 9349
imp 9350 77
imp 9351 77
all 9352
imp 9353 77
imp 9354 77
all 9355
imp 9356 77
imp 9357 2280
imp 5694 9358
imp 1558 9359
all 9360
all 9361
all 9362
= 2218 2367
imp 9364 77
all 9365
imp 9366 77
imp 9367 77
imp 2366 9368
imp 9369 77
= 2218 2379
imp 9371 77
all 9372
imp 9373 77
imp 9374 77
imp 2378 9375
imp 9376 77
= 2218 2391
imp 9378 77
all 9379
imp 9380 77
imp 9381 77
imp 2390 9382
imp 9383 77
= 2218 2403
imp 9385 77
all 9386
imp 9387 77
imp 9388 77
imp 2402 9389
imp 9390 77
= 2218 2418
imp 9392 77
all 9393
imp 9394 77
imp 9395 77
imp 2416 9396
imp 9397 77
imp 9398 2451
imp 9391 9399
imp 9384 9400
imp 9377 9401
imp 9370 9402
imp 4313 9403
imp 4298 9404
imp 4283 9405
imp 4268 9406
imp 4253 9407
imp 9363 9408
all 9409
all 9410
all 9411
all 9412
all 9413
all 9414
all 9415
all 9416
all 9417
all 9418
all 9419
imp 5321 2281
imp 1558 9421
all 9422
all 9423
all 9424
* 39 2862
s 9426
= 1138 9427
imp 9428 77
all 9429
imp 9430 77
* 1 9427
+ 9432 174
= 2806 9433
imp 9434 77
all 9435
imp 9436 77
imp 9437 77
imp 9431 9438
imp 9439 77
* 157 2862
s 9441
= 2302 9442
imp 9443 77
all 9444
imp 9445 77
* 1 9442
+ 9447 280
= 2806 9448
imp 9449 77
all 9450
imp 9451 77
imp 9452 77
imp 9446 9453
imp 9454 77
* 1552 2862
s 9456
= 2065 9457
imp 9458 77
all 9459
imp 9460 77
* 1 9457
+ 9462 220
= 2806 9463
imp 9464 77
all 9465
imp 9466 77
imp 9467 77
imp 9461 9468
imp 9469 77
* 1553 2862
s 9471
= 765 9472
imp 9473 77
all 9474
imp 9475 77
* 1 9472
+ 9477 129
= 2806 9478
imp 9479 77
all 9480
imp 9481 77
imp 9482 77
imp 9476 9483
imp 9484 77
* 1554 2862
s 9486
= 323 9487
imp 9488 77
all 9489
imp 9490 77
* 1 9487
+ 9492 122
= 2806 9493
imp 9494 77
all 9495
imp 9496 77
imp 9497 77
imp 9491 9498
imp 9499 77
imp 9500 2456
imp 9485 9501
imp 9470 9502
imp 9455 9503
imp 9440 9504
imp 9425 9505
all 9506
all 9507
all 9508
all 9509
all 9510
all 9511
all 9512
all 9513
all 9514
all 9515
all 9516
all 9517
= 4462 2226
imp 9519 77
all 9520
imp 9521 77
imp 9522 77
imp 2224 9523
imp 9524 77
imp 9525 1248
imp 9526 77
imp 9527 77
all 9528
imp 9529 77
imp 9530 77
all 9531
imp 9532 77
imp 9533 628
imp 9534 77
imp 9535 77
imp 296 9536
imp 9537 77
imp 9538 77
all 9539
imp 9540 77
imp 9541 77
all 9542
imp 9543 77
imp 1121 9544
all 9545
imp 9546 77
imp 1117 9547
imp 9548 77
imp 9549 77
imp 262 9550
imp 9551 77
imp 9552 77
all 9553
imp 9554 77
imp 9555 77
all 9556
imp 9557 77
imp 9558 2281
imp 1558 9559
all 9560
all 9561
all 9562
= 2813 2294
imp 9564 77
all 9565
imp 9566 77
imp 9567 77
imp 2292 9568
imp 9569 77
= 2813 2310
imp 9571 77
all 9572
imp 9573 77
imp 9574 77
imp 2308 9575
imp 9576 77
= 2813 2325
imp 9578 77
all 9579
imp 9580 77
imp 9581 77
imp 2323 9582
imp 9583 77
= 2813 2340
imp 9585 77
all 9586
imp 9587 77
imp 9588 77
imp 2338 9589
imp 9590 77
= 2813 2355
imp 9592 77
all 9593
imp 9594 77
imp 9595 77
imp 2353 9596
imp 9597 77
imp 9598 2456
imp 9591 9599
imp 9584 9600
imp 9577 9601
imp 9570 9602
imp 9563 9603
all 9604
all 9605
all 9606
all 9607
all 9608
all 9609
all 9610
all 9611
all 9612
all 9613
all 9614
all 9615
all 9616
mp 2477 2739 2739
spec 2476 117 9618
spec 9617 428 9619
spec 9518 361 9620
spec 9420 174 9621
spec 9317 666 9622
spec 9230 280 9623
spec 9210 129 9624
spec 9191 146 9625
spec 9173 114 9626
spec 9156 5 9627
spec 9140 220 9628
spec 9125 122 9629
spec 9111 139 9630
spec 9067 17 9631
spec 9024 1 9632
mp 3659 9633 2739
mp 2952 9634 2739
mp 8272 9635 2739
mp 8284 9636 2739
mp 8296 9637 2739
mp 8308 9638 2739
mp 8320 9639 2739
mp 8332 9640 2739
mp 8344 9641 2739
mp 8356 9642 2739
mp 3087 9643 2739
mp 3701 9004 9644
intro 9645
= 7 2112
imp 9647 77
all 9648
imp 9649 77
+ 2117 5
= 117 9651
imp 9652 77
all 9653
imp 9654 77
imp 9655 77
imp 9650 9656
imp 9657 77
imp 9658 8681
imp 2110 9659
imp 8189 9660
imp 8177 9661
imp 8153 9662
imp 8141 9663
imp 2317 9664
imp 8129 9665
imp 9013 9666
= 87 2969
imp 9668 77
all 9669
imp 9670 77
+ 2974 17
= 666 9672
imp 9673 77
all 9674
imp 9675 77
imp 9676 77
imp 9671 9677
imp 9678 77
= 7 2984
imp 9680 77
all 9681
imp 9682 77
+ 2989 5
= 666 9684
imp 9685 77
all 9686
imp 9687 77
imp 9688 77
imp 9683 9689
imp 9690 77
imp 9691 8693
imp 9679 9692
imp 2967 9693
imp 7877 9694
imp 7853 9695
imp 7841 9696
imp 7829 9697
imp 7817 9698
imp 9055 9699
all 9700
= 116 2304
imp 9702 77
all 9703
imp 9704 77
+ 2309 114
= 479 9706
imp 9707 77
all 9708
imp 9709 77
imp 9710 77
imp 9705 9711
imp 9712 77
= 87 2319
imp 9714 77
all 9715
imp 9716 77
+ 2324 17
= 479 9718
imp 9719 77
all 9720
imp 9721 77
imp 9722 77
imp 9717 9723
imp 9724 77
= 7 2334
imp 9726 77
all 9727
imp 9728 77
+ 2339 5
= 479 9730
imp 9731 77
all 9732
imp 9733 77
imp 9734 77
imp 9729 9735
imp 9736 77
imp 9737 8709
imp 9725 9738
imp 9713 9739
imp 7603 9740
imp 7579 9741
imp 7567 9742
imp 7555 9743
imp 7543 9744
imp 9098 9745
all 9746
all 9747
= 264 7250
imp 9749 77
all 9750
imp 9751 77
+ 7255 139
= 297 9753
imp 9754 77
all 9755
imp 9756 77
imp 9757 77
imp 9752 9758
imp 9759 77
= 116 7264
imp 9761 77
all 9762
imp 9763 77
+ 7269 114
= 297 9765
imp 9766 77
all 9767
imp 9768 77
imp 9769 77
imp 9764 9770
imp 9771 77
= 87 7279
imp 9773 77
all 9774
imp 9775 77
+ 7284 17
= 297 9777
imp 9778 77
all 9779
imp 9780 77
imp 9781 77
imp 9776 9782
imp 9783 77
= 7 7294
imp 9785 77
all 9786
imp 9787 77
+ 7299 5
= 297 9789
imp 9790 77
all 9791
imp 9792 77
imp 9793 77
imp 9788 9794
imp 9795 77
imp 9796 8725
imp 9784 9797
imp 9772 9798
imp 9760 9799
imp 7236 9800
imp 7224 9801
imp 7212 9802
imp 7200 9803
imp 2913 9804
all 9805
all 9806
all 9807
= 219 6243
imp 9809 77
all 9810
imp 9811 77
+ 6248 146
= 324 9813
imp 9814 77
all 9815
imp 9816 77
imp 9817 77
imp 9812 9818
imp 9819 77
= 264 6903
imp 9821 77
all 9822
imp 9823 77
+ 6908 139
= 304 9825
imp 9826 77
all 9827
imp 9828 77
imp 9829 77
imp 9824 9830
imp 9831 77
= 116 6918
imp 9833 77
all 9834
imp 9835 77
+ 6923 114
= 304 9837
imp 9838 77
all 9839
imp 9840 77
imp 9841 77
imp 9836 9842
imp 9843 77
= 87 6933
imp 9845 77
all 9846
imp 9847 77
+ 6938 17
= 304 9849
imp 9850 77
all 9851
imp 9852 77
imp 9853 77
imp 9848 9854
imp 9855 77
= 7 6948
imp 9857 77
all 9858
imp 9859 77
+ 6953 5
= 304 9861
imp 9862 77
all 9863
imp 9864 77
imp 9865 77
imp 9860 9866
imp 9867 77
imp 9868 8744
imp 9856 9869
imp 9844 9870
imp 9832 9871
imp 9820 9872
imp 6877 9873
imp 6865 9874
imp 6853 9875
imp 8093 9876
all 9877
all 9878
all 9879
all 9880
= 323 5870
imp 9882 77
all 9883
imp 9884 77
+ 5875 122
= 430 9886
imp 9887 77
all 9888
imp 9889 77
imp 9890 77
imp 9885 9891
imp 9892 77
= 219 5885
imp 9894 77
all 9895
imp 9896 77
+ 5890 146
= 430 9898
imp 9899 77
all 9900
imp 9901 77
imp 9902 77
imp 9897 9903
imp 9904 77
= 264 6553
imp 9906 77
all 9907
imp 9908 77
+ 6558 139
= 1128 9910
imp 9911 77
all 9912
imp 9913 77
imp 9914 77
imp 9909 9915
imp 9916 77
= 116 6568
imp 9918 77
all 9919
imp 9920 77
+ 6573 114
= 1128 9922
imp 9923 77
all 9924
imp 9925 77
imp 9926 77
imp 9921 9927
imp 9928 77
= 87 6583
imp 9930 77
all 9931
imp 9932 77
+ 6588 17
= 1128 9934
imp 9935 77
all 9936
imp 9937 77
imp 9938 77
imp 9933 9939
imp 9940 77
= 7 6598
imp 9942 77
all 9943
imp 9944 77
+ 6603 5
= 1128 9946
imp 9947 77
all 9948
imp 9949 77
imp 9950 77
imp 9945 9951
imp 9952 77
imp 9953 8763
imp 9941 9954
imp 9929 9955
imp 9917 9956
imp 9905 9957
imp 9893 9958
imp 6514 9959
imp 6500 9960
imp 7781 9961
all 9962
all 9963
all 9964
all 9965
all 9966
= 765 5495
imp 9968 77
all 9969
imp 9970 77
+ 5500 129
= 314 9972
imp 9973 77
all 9974
imp 9975 77
imp 9976 77
imp 9971 9977
imp 9978 77
= 323 5510
imp 9980 77
all 9981
imp 9982 77
+ 5515 122
= 314 9984
imp 9985 77
all 9986
imp 9987 77
imp 9988 77
imp 9983 9989
imp 9990 77
= 219 5525
imp 9992 77
all 9993
imp 9994 77
+ 5530 146
= 314 9996
imp 9997 77
all 9998
imp 9999 77
imp 10000 77
imp 9995 10001
imp 10002 77
= 264 6198
imp 10004 77
all 10005
imp 10006 77
+ 6203 139
= 324 10008
imp 10009 77
all 10010
imp 10011 77
imp 10012 77
imp 10007 10013
imp 10014 77
= 116 6213
imp 10016 77
all 10017
imp 10018 77
+ 6218 114
= 324 10020
imp 10021 77
all 10022
imp 10023 77
imp 10024 77
imp 10019 10025
imp 10026 77
= 87 6228
imp 10028 77
all 10029
imp 10030 77
+ 6233 17
= 324 10032
imp 10033 77
all 10034
imp 10035 77
imp 10036 77
imp 10031 10037
imp 10038 77
= 7 6243
imp 10040 77
all 10041
imp 10042 77
+ 6248 5
= 324 10044
imp 10045 77
all 10046
imp 10047 77
imp 10048 77
imp 10043 10049
imp 10050 77
imp 10051 8783
imp 10039 10052
imp 10027 10053
imp 10015 10054
imp 10003 10055
imp 9991 10056
imp 9979 10057
imp 6146 10058
imp 7507 10059
all 10060
all 10061
all 10062
all 10063
all 10064
all 10065
= 2065 5052
imp 10067 77
all 10068
imp 10069 77
+ 5057 220
= 1999 10071
imp 10072 77
all 10073
imp 10074 77
imp 10075 77
imp 10070 10076
imp 10077 77
= 765 5067
imp 10079 77
all 10080
imp 10081 77
+ 5072 129
= 1999 10083
imp 10084 77
all 10085
imp 10086 77
imp 10087 77
imp 10082 10088
imp 10089 77
= 323 5082
imp 10091 77
all 10092
imp 10093 77
+ 5087 122
= 1999 10095
imp 10096 77
all 10097
imp 10098 77
imp 10099 77
imp 10094 10100
imp 10101 77
= 219 5097
imp 10103 77
all 10104
imp 10105 77
+ 5102 146
= 1999 10107
imp 10108 77
all 10109
imp 10110 77
imp 10111 77
imp 10106 10112
imp 10113 77
= 264 5840
imp 10115 77
all 10116
imp 10117 77
+ 5845 139
= 430 10119
imp 10120 77
all 10121
imp 10122 77
imp 10123 77
imp 10118 10124
imp 10125 77
= 116 5855
imp 10127 77
all 10128
imp 10129 77
+ 5860 114
= 430 10131
imp 10132 77
all 10133
imp 10134 77
imp 10135 77
imp 10130 10136
imp 10137 77
= 87 5870
imp 10139 77
all 10140
imp 10141 77
+ 5875 17
= 430 10143
imp 10144 77
all 10145
imp 10146 77
imp 10147 77
imp 10142 10148
imp 10149 77
= 7 5885
imp 10151 77
all 10152
imp 10153 77
+ 5890 5
= 430 10155
imp 10156 77
all 10157
imp 10158 77
imp 10159 77
imp 10154 10160
imp 10161 77
imp 10162 8801
imp 10150 10163
imp 10138 10164
imp 10126 10165
imp 10114 10166
imp 10102 10167
imp 10090 10168
imp 10078 10169
imp 7164 10170
all 10171
all 10172
all 10173
all 10174
all 10175
all 10176
all 10177
imp 6808 1344
imp 6760 10179
imp 1558 10180
all 10181
all 10182
all 10183
= 2065 5405
imp 10185 77
all 10186
imp 10187 77
+ 5410 220
= 442 10189
imp 10190 77
all 10191
imp 10192 77
imp 10193 77
imp 10188 10194
imp 10195 77
= 765 5420
imp 10197 77
all 10198
imp 10199 77
+ 5425 129
= 442 10201
imp 10202 77
all 10203
imp 10204 77
imp 10205 77
imp 10200 10206
imp 10207 77
= 323 5435
imp 10209 77
all 10210
imp 10211 77
+ 5440 122
= 442 10213
imp 10214 77
all 10215
imp 10216 77
imp 10217 77
imp 10212 10218
imp 10219 77
= 219 5450
imp 10221 77
all 10222
imp 10223 77
+ 5455 146
= 442 10225
imp 10226 77
all 10227
imp 10228 77
imp 10229 77
imp 10224 10230
imp 10231 77
= 264 5480
imp 10233 77
all 10234
imp 10235 77
+ 5485 139
= 314 10237
imp 10238 77
all 10239
imp 10240 77
imp 10241 77
imp 10236 10242
imp 10243 77
= 116 5495
imp 10245 77
all 10246
imp 10247 77
+ 5500 114
= 314 10249
imp 10250 77
all 10251
imp 10252 77
imp 10253 77
imp 10248 10254
imp 10255 77
= 87 5510
imp 10257 77
all 10258
imp 10259 77
+ 5515 17
= 314 10261
imp 10262 77
all 10263
imp 10264 77
imp 10265 77
imp 10260 10266
imp 10267 77
= 7 5525
imp 10269 77
all 10270
imp 10271 77
+ 5530 5
= 314 10273
imp 10274 77
all 10275
imp 10276 77
imp 10277 77
imp 10272 10278
imp 10279 77
imp 10280 2194
imp 10268 10281
imp 10256 10282
imp 10244 10283
imp 10232 10284
imp 10220 10285
imp 10208 10286
imp 10196 10287
imp 10184 10288
all 10289
all 10290
all 10291
all 10292
all 10293
all 10294
all 10295
all 10296
= 4116 1821
imp 10298 77
all 10299
imp 10300 77
imp 10301 77
imp 1819 10302
imp 10303 77
imp 10304 1248
imp 10305 77
imp 10306 77
all 10307
imp 10308 77
imp 10309 77
all 10310
imp 10311 77
imp 10312 628
imp 10313 77
imp 10314 77
imp 296 10315
imp 10316 77
imp 10317 77
all 10318
imp 10319 77
imp 10320 77
all 10321
imp 10322 77
imp 1121 10323
all 10324
imp 10325 77
imp 1293 10326
imp 10327 77
imp 10328 77
imp 262 10329
imp 10330 77
imp 10331 77
all 10332
imp 10333 77
imp 10334 77
all 10335
imp 10336 77
imp 10337 1344
imp 6407 10338
imp 1558 10339
all 10340
all 10341
all 10342
= 2065 4977
imp 10344 77
all 10345
imp 10346 77
+ 4982 220
= 2218 10348
imp 10349 77
all 10350
imp 10351 77
imp 10352 77
imp 10347 10353
imp 10354 77
= 765 4992
imp 10356 77
all 10357
imp 10358 77
+ 4997 129
= 2218 10360
imp 10361 77
all 10362
imp 10363 77
imp 10364 77
imp 10359 10365
imp 10366 77
= 323 5007
imp 10368 77
all 10369
imp 10370 77
+ 5012 122
= 2218 10372
imp 10373 77
all 10374
imp 10375 77
imp 10376 77
imp 10371 10377
imp 10378 77
= 219 5022
imp 10380 77
all 10381
imp 10382 77
+ 5027 146
= 2218 10384
imp 10385 77
all 10386
imp 10387 77
imp 10388 77
imp 10383 10389
imp 10390 77
= 1999 2130
imp 10392 77
all 10393
imp 10394 77
imp 10395 77
imp 2129 10396
imp 10397 77
= 1999 2142
imp 10399 77
all 10400
imp 10401 77
imp 10402 77
imp 2141 10403
imp 10404 77
= 1999 2154
imp 10406 77
all 10407
imp 10408 77
imp 10409 77
imp 2153 10410
imp 10411 77
= 1999 2169
imp 10413 77
all 10414
imp 10415 77
imp 10416 77
imp 2167 10417
imp 10418 77
imp 10419 2194
imp 10412 10420
imp 10405 10421
imp 10398 10422
imp 10391 10423
imp 10379 10424
imp 10367 10425
imp 10355 10426
imp 10343 10427
all 10428
all 10429
all 10430
all 10431
all 10432
all 10433
all 10434
all 10435
all 10436
imp 6052 2059
imp 1558 10438
all 10439
all 10440
all 10441
= 2065 4586
imp 10443 77
all 10444
imp 10445 77
+ 4591 220
= 433 10447
imp 10448 77
all 10449
imp 10450 77
imp 10451 77
imp 10446 10452
imp 10453 77
= 765 4601
imp 10455 77
all 10456
imp 10457 77
+ 4606 129
= 433 10459
imp 10460 77
all 10461
imp 10462 77
imp 10463 77
imp 10458 10464
imp 10465 77
= 323 4616
imp 10467 77
all 10468
imp 10469 77
+ 4621 122
= 433 10471
imp 10472 77
all 10473
imp 10474 77
imp 10475 77
imp 10470 10476
imp 10477 77
= 219 4631
imp 10479 77
all 10480
imp 10481 77
+ 4636 146
= 433 10483
imp 10484 77
all 10485
imp 10486 77
imp 10487 77
imp 10482 10488
imp 10489 77
imp 10490 2198
imp 10478 10491
imp 10466 10492
imp 10454 10493
imp 10442 10494
all 10495
all 10496
all 10497
all 10498
all 10499
all 10500
all 10501
all 10502
all 10503
all 10504
= 4900 2007
imp 10506 77
all 10507
imp 10508 77
imp 10509 77
imp 2005 10510
imp 10511 77
imp 10512 1248
imp 10513 77
imp 10514 77
all 10515
imp 10516 77
imp 10517 77
all 10518
imp 10519 77
imp 10520 628
imp 10521 77
imp 10522 77
imp 296 10523
imp 10524 77
imp 10525 77
all 10526
imp 10527 77
imp 10528 77
all 10529
imp 10530 77
imp 1121 10531
all 10532
imp 10533 77
imp 1117 10534
imp 10535 77
imp 10536 77
imp 262 10537
imp 10538 77
imp 10539 77
all 10540
imp 10541 77
imp 10542 77
all 10543
imp 10544 77
imp 10545 2059
imp 1558 10546
all 10547
all 10548
all 10549
= 2862 2073
imp 10551 77
all 10552
imp 10553 77
imp 10554 77
imp 2071 10555
imp 10556 77
= 2862 2088
imp 10558 77
all 10559
imp 10560 77
imp 10561 77
imp 2086 10562
imp 10563 77
= 2862 2103
imp 10565 77
all 10566
imp 10567 77
imp 10568 77
imp 2101 10569
imp 10570 77
= 2862 2118
imp 10572 77
all 10573
imp 10574 77
imp 10575 77
imp 2116 10576
imp 10577 77
imp 10578 2198
imp 10571 10579
imp 10564 10580
imp 10557 10581
imp 10550 10582
all 10583
all 10584
all 10585
all 10586
all 10587
all 10588
all 10589
all 10590
all 10591
all 10592
all 10593
mp 2216 2739 2739
spec 2215 117 10595
spec 10594 428 10596
spec 10505 361 10597
spec 10437 174 10598
spec 10297 666 10599
spec 10178 280 10600
spec 10066 129 10601
spec 9967 146 10602
spec 9881 114 10603
spec 9808 220 10604
spec 9748 122 10605
spec 9701 139 10606
spec 9667 17 10607
mp 3659 10608 2739
mp 2952 10609 2739
mp 8272 10610 2739
mp 8284 10611 2739
mp 8296 10612 2739
mp 8320 10613 2739
mp 8332 10614 2739
mp 8344 10615 2739
mp 8356 10616 2739
mp 3685 9646 10617
intro 10618
= 7 2097
imp 10620 77
all 10621
imp 10622 77
+ 2102 5
= 117 10624
imp 10625 77
all 10626
imp 10627 77
imp 10628 77
imp 10623 10629
imp 10630 77
imp 10631 8839
imp 8189 10632
imp 8177 10633
imp 8141 10634
imp 2317 10635
imp 8129 10636
imp 9013 10637
= 87 2954
imp 10639 77
all 10640
imp 10641 77
+ 2959 17
= 666 10643
imp 10644 77
all 10645
imp 10646 77
imp 10647 77
imp 10642 10648
imp 10649 77
= 7 2969
imp 10651 77
all 10652
imp 10653 77
+ 2974 5
= 666 10655
imp 10656 77
all 10657
imp 10658 77
imp 10659 77
imp 10654 10660
imp 10661 77
imp 10662 8851
imp 10650 10663
imp 7877 10664
imp 7841 10665
imp 7829 10666
imp 7817 10667
imp 9055 10668
all 10669
= 116 2288
imp 10671 77
all 10672
imp 10673 77
+ 2293 114
= 479 10675
imp 10676 77
all 10677
imp 10678 77
imp 10679 77
imp 10674 10680
imp 10681 77
= 87 2304
imp 10683 77
all 10684
imp 10685 77
+ 2309 17
= 479 10687
imp 10688 77
all 10689
imp 10690 77
imp 10691 77
imp 10686 10692
imp 10693 77
= 7 2319
imp 10695 77
all 10696
imp 10697 77
+ 2324 5
= 479 10699
imp 10700 77
all 10701
imp 10702 77
imp 10703 77
imp 10698 10704
imp 10705 77
imp 10706 8863
imp 10694 10707
imp 10682 10708
imp 7567 10709
imp 7555 10710
imp 7543 10711
imp 9098 10712
all 10713
all 10714
= 264 6583
imp 10716 77
all 10717
imp 10718 77
+ 6588 139
= 1128 10720
imp 10721 77
all 10722
imp 10723 77
imp 10724 77
imp 10719 10725
imp 10726 77
= 116 7250
imp 10728 77
all 10729
imp 10730 77
+ 7255 114
= 297 10732
imp 10733 77
all 10734
imp 10735 77
imp 10736 77
imp 10731 10737
imp 10738 77
= 87 7264
imp 10740 77
all 10741
imp 10742 77
+ 7269 17
= 297 10744
imp 10745 77
all 10746
imp 10747 77
imp 10748 77
imp 10743 10749
imp 10750 77
= 7 7279
imp 10752 77
all 10753
imp 10754 77
+ 7284 5
= 297 10756
imp 10757 77
all 10758
imp 10759 77
imp 10760 77
imp 10755 10761
imp 10762 77
imp 10763 8878
imp 10751 10764
imp 10739 10765
imp 10727 10766
imp 7212 10767
imp 7200 10768
imp 2913 10769
all 10770
all 10771
all 10772
= 219 6213
imp 10774 77
all 10775
imp 10776 77
+ 6218 146
= 324 10778
imp 10779 77
all 10780
imp 10781 77
imp 10782 77
imp 10777 10783
imp 10784 77
= 264 6228
imp 10786 77
all 10787
imp 10788 77
+ 6233 139
= 324 10790
imp 10791 77
all 10792
imp 10793 77
imp 10794 77
imp 10789 10795
imp 10796 77
= 116 6903
imp 10798 77
all 10799
imp 10800 77
+ 6908 114
= 304 10802
imp 10803 77
all 10804
imp 10805 77
imp 10806 77
imp 10801 10807
imp 10808 77
= 87 6918
imp 10810 77
all 10811
imp 10812 77
+ 6923 17
= 304 10814
imp 10815 77
all 10816
imp 10817 77
imp 10818 77
imp 10813 10819
imp 10820 77
= 7 6933
imp 10822 77
all 10823
imp 10824 77
+ 6938 5
= 304 10826
imp 10827 77
all 10828
imp 10829 77
imp 10830 77
imp 10825 10831
imp 10832 77
imp 10833 8894
imp 10821 10834
imp 10809 10835
imp 10797 10836
imp 10785 10837
imp 6853 10838
imp 8093 10839
all 10840
all 10841
all 10842
all 10843
= 323 5840
imp 10845 77
all 10846
imp 10847 77
+ 5845 122
= 430 10849
imp 10850 77
all 10851
imp 10852 77
imp 10853 77
imp 10848 10854
imp 10855 77
= 219 5855
imp 10857 77
all 10858
imp 10859 77
+ 5860 146
= 430 10861
imp 10862 77
all 10863
imp 10864 77
imp 10865 77
imp 10860 10866
imp 10867 77
= 264 5870
imp 10869 77
all 10870
imp 10871 77
+ 5875 139
= 430 10873
imp 10874 77
all 10875
imp 10876 77
imp 10877 77
imp 10872 10878
imp 10879 77
= 116 6553
imp 10881 77
all 10882
imp 10883 77
+ 6558 114
= 1128 10885
imp 10886 77
all 10887
imp 10888 77
imp 10889 77
imp 10884 10890
imp 10891 77
= 87 6568
imp 10893 77
all 10894
imp 10895 77
+ 6573 17
= 1128 10897
imp 10898 77
all 10899
imp 10900 77
imp 10901 77
imp 10896 10902
imp 10903 77
= 7 6583
imp 10905 77
all 10906
imp 10907 77
+ 6588 5
= 1128 10909
imp 10910 77
all 10911
imp 10912 77
imp 10913 77
imp 10908 10914
imp 10915 77
imp 10916 8909
imp 10904 10917
imp 10892 10918
imp 10880 10919
imp 10868 10920
imp 10856 10921
imp 7781 10922
all 10923
all 10924
all 10925
all 10926
all 10927
imp 7498 1875
imp 7450 10929
imp 1558 10930
all 10931
all 10932
all 10933
= 323 5480
imp 10935 77
all 10936
imp 10937 77
+ 5485 122
= 314 10939
imp 10940 77
all 10941
imp 10942 77
imp 10943 77
imp 10938 10944
imp 10945 77
= 219 5495
imp 10947 77
all 10948
imp 10949 77
+ 5500 146
= 314 10951
imp 10952 77
all 10953
imp 10954 77
imp 10955 77
imp 10950 10956
imp 10957 77
= 264 5510
imp 10959 77
all 10960
imp 10961 77
+ 5515 139
= 314 10963
imp 10964 77
all 10965
imp 10966 77
imp 10967 77
imp 10962 10968
imp 10969 77
= 116 6198
imp 10971 77
all 10972
imp 10973 77
+ 6203 114
= 324 10975
imp 10976 77
all 10977
imp 10978 77
imp 10979 77
imp 10974 10980
imp 10981 77
= 87 6213
imp 10983 77
all 10984
imp 10985 77
+ 6218 17
= 324 10987
imp 10988 77
all 10989
imp 10990 77
imp 10991 77
imp 10986 10992
imp 10993 77
= 7 6228
imp 10995 77
all 10996
imp 10997 77
+ 6233 5
= 324 10999
imp 11000 77
all 11001
imp 11002 77
imp 11003 77
imp 10998 11004
imp 11005 77
imp 11006 1979
imp 10994 11007
imp 10982 11008
imp 10970 11009
imp 10958 11010
imp 10946 11011
imp 10934 11012
all 11013
all 11014
all 11015
all 11016
all 11017
all 11018
= 4404 1687
imp 11020 77
all 11021
imp 11022 77
imp 11023 77
imp 1685 11024
imp 11025 77
imp 11026 1248
imp 11027 77
imp 11028 77
all 11029
imp 11030 77
imp 11031 77
all 11032
imp 11033 77
imp 11034 628
imp 11035 77
imp 11036 77
imp 296 11037
imp 11038 77
imp 11039 77
all 11040
imp 11041 77
imp 11042 77
all 11043
imp 11044 77
imp 1121 11045
all 11046
imp 11047 77
imp 1293 11048
imp 11049 77
imp 11050 77
imp 262 11051
imp 11052 77
imp 11053 77
all 11054
imp 11055 77
imp 11056 77
all 11057
imp 11058 77
imp 11059 1875
imp 7107 11060
imp 1558 11061
all 11062
all 11063
all 11064
= 323 5052
imp 11066 77
all 11067
imp 11068 77
+ 5057 122
= 1999 11070
imp 11071 77
all 11072
imp 11073 77
imp 11074 77
imp 11069 11075
imp 11076 77
= 219 5067
imp 11078 77
all 11079
imp 11080 77
+ 5072 146
= 1999 11082
imp 11083 77
all 11084
imp 11085 77
imp 11086 77
imp 11081 11087
imp 11088 77
= 264 5082
imp 11090 77
all 11091
imp 11092 77
+ 5087 139
= 1999 11094
imp 11095 77
all 11096
imp 11097 77
imp 11098 77
imp 11093 11099
imp 11100 77
= 430 1931
imp 11102 77
all 11103
imp 11104 77
imp 11105 77
imp 1930 11106
imp 11107 77
= 430 1943
imp 11109 77
all 11110
imp 11111 77
imp 11112 77
imp 1942 11113
imp 11114 77
= 430 1958
imp 11116 77
all 11117
imp 11118 77
imp 11119 77
imp 1956 11120
imp 11121 77
imp 11122 1979
imp 11115 11123
imp 11108 11124
imp 11101 11125
imp 11089 11126
imp 11077 11127
imp 11065 11128
all 11129
all 11130
all 11131
all 11132
all 11133
all 11134
all 11135
imp 6760 1876
imp 1558 11137
all 11138
all 11139
all 11140
= 323 5405
imp 11142 77
all 11143
imp 11144 77
+ 5410 122
= 442 11146
imp 11147 77
all 11148
imp 11149 77
imp 11150 77
imp 11145 11151
imp 11152 77
= 219 5420
imp 11154 77
all 11155
imp 11156 77
+ 5425 146
= 442 11158
imp 11159 77
all 11160
imp 11161 77
imp 11162 77
imp 11157 11163
imp 11164 77
= 264 5435
imp 11166 77
all 11167
imp 11168 77
+ 5440 139
= 442 11170
imp 11171 77
all 11172
imp 11173 77
imp 11174 77
imp 11169 11175
imp 11176 77
imp 11177 1982
imp 11165 11178
imp 11153 11179
imp 11141 11180
all 11181
all 11182
all 11183
all 11184
all 11185
all 11186
all 11187
all 11188
= 3880 1821
imp 11190 77
all 11191
imp 11192 77
imp 11193 77
imp 1819 11194
imp 11195 77
imp 11196 1248
imp 11197 77
imp 11198 77
all 11199
imp 11200 77
imp 11201 77
all 11202
imp 11203 77
imp 11204 628
imp 11205 77
imp 11206 77
imp 296 11207
imp 11208 77
imp 11209 77
all 11210
imp 11211 77
imp 11212 77
all 11213
imp 11214 77
imp 1121 11215
all 11216
imp 11217 77
imp 1117 11218
imp 11219 77
imp 11220 77
imp 262 11221
imp 11222 77
imp 11223 77
all 11224
imp 11225 77
imp 11226 77
all 11227
imp 11228 77
imp 11229 1876
imp 1558 11230
all 11231
all 11232
all 11233
= 2218 1889
imp 11235 77
all 11236
imp 11237 77
imp 11238 77
imp 1887 11239
imp 11240 77
= 2218 1904
imp 11242 77
all 11243
imp 11244 77
imp 11245 77
imp 1902 11246
imp 11247 77
= 2218 1919
imp 11249 77
all 11250
imp 11251 77
imp 11252 77
imp 1917 11253
imp 11254 77
imp 11255 1982
imp 11248 11256
imp 11241 11257
imp 11234 11258
all 11259
all 11260
all 11261
all 11262
all 11263
all 11264
all 11265
all 11266
all 11267
mp 1997 2739 2739
spec 1996 117 11269
spec 11268 428 11270
spec 11189 361 11271
spec 11136 174 11272
spec 11019 666 11273
spec 10928 280 11274
spec 10844 129 11275
spec 10773 146 11276
spec 10715 220 11277
spec 10670 122 11278
spec 10638 139 11279
mp 3659 11280 2739
mp 2952 11281 2739
mp 8272 11282 2739
mp 8284 11283 2739
mp 8320 11284 2739
mp 8332 11285 2739
mp 8344 11286 2739
mp 3674 10619 11287
intro 11288
= 7 2082
imp 11290 77
all 11291
imp 11292 77
+ 2087 5
= 117 11294
imp 11295 77
all 11296
imp 11297 77
imp 11298 77
imp 11293 11299
imp 11300 77
imp 11301 8940
imp 8177 11302
imp 2317 11303
imp 8129 11304
imp 9013 11305
= 87 2939
imp 11307 77
all 11308
imp 11309 77
+ 2944 17
= 666 11311
imp 11312 77
all 11313
imp 11314 77
imp 11315 77
imp 11310 11316
imp 11317 77
= 7 2954
imp 11319 77
all 11320
imp 11321 77
+ 2959 5
= 666 11323
imp 11324 77
all 11325
imp 11326 77
imp 11327 77
imp 11322 11328
imp 11329 77
imp 11330 8947
imp 11318 11331
imp 7829 11332
imp 7817 11333
imp 9055 11334
all 11335
= 87 2288
imp 11337 77
all 11338
imp 11339 77
+ 2293 17
= 479 11341
imp 11342 77
all 11343
imp 11344 77
imp 11345 77
imp 11340 11346
imp 11347 77
= 7 2304
imp 11349 77
all 11350
imp 11351 77
+ 2309 5
= 479 11353
imp 11354 77
all 11355
imp 11356 77
imp 11357 77
imp 11352 11358
imp 11359 77
imp 11360 8957
imp 11348 11361
imp 9844 11362
imp 7543 11363
imp 9098 11364
all 11365
all 11366
= 87 7250
imp 11368 77
all 11369
imp 11370 77
+ 7255 17
= 297 11372
imp 11373 77
all 11374
imp 11375 77
imp 11376 77
imp 11371 11377
imp 11378 77
= 7 7264
imp 11380 77
all 11381
imp 11382 77
+ 7269 5
= 297 11384
imp 11385 77
all 11386
imp 11387 77
imp 11388 77
imp 11383 11389
imp 11390 77
imp 11391 8967
imp 11379 11392
imp 9929 11393
imp 9917 11394
imp 2913 11395
all 11396
all 11397
all 11398
imp 8084 1537
imp 8036 11400
imp 1558 11401
all 11402
all 11403
all 11404
= 87 6903
imp 11406 77
all 11407
imp 11408 77
+ 6908 17
= 304 11410
imp 11411 77
all 11412
imp 11413 77
imp 11414 77
imp 11409 11415
imp 11416 77
= 7 6918
imp 11418 77
all 11419
imp 11420 77
+ 6923 5
= 304 11422
imp 11423 77
all 11424
imp 11425 77
imp 11426 77
imp 11421 11427
imp 11428 77
imp 11429 1798
imp 11417 11430
imp 10027 11431
imp 10015 11432
imp 11405 11433
all 11434
all 11435
all 11436
all 11437
= 2813 306
imp 11439 77
all 11440
imp 11441 77
imp 11442 77
imp 303 11443
imp 11444 77
imp 11445 1248
imp 11446 77
imp 11447 77
all 11448
imp 11449 77
imp 11450 77
all 11451
imp 11452 77
imp 11453 628
imp 11454 77
imp 11455 77
imp 296 11456
imp 11457 77
imp 11458 77
all 11459
imp 11460 77
imp 11461 77
all 11462
imp 11463 77
imp 1121 11464
all 11465
imp 11466 77
imp 1293 11467
imp 11468 77
imp 11469 77
imp 262 11470
imp 11471 77
imp 11472 77
all 11473
imp 11474 77
imp 11475 77
all 11476
imp 11477 77
imp 11478 1537
imp 7761 11479
imp 1558 11480
all 11481
all 11482
all 11483
= 1128 1641
imp 11485 77
all 11486
imp 11487 77
imp 11488 77
imp 1639 11489
imp 11490 77
= 1128 1782
imp 11492 77
all 11493
imp 11494 77
imp 11495 77
imp 1780 11496
imp 11497 77
imp 11498 1798
imp 11491 11499
imp 10138 11500
imp 10126 11501
imp 11484 11502
all 11503
all 11504
all 11505
all 11506
all 11507
imp 7450 1739
imp 1558 11509
all 11510
all 11511
all 11512
imp 10256 1800
imp 10244 11514
imp 11513 11515
all 11516
all 11517
all 11518
all 11519
all 11520
all 11521
= 4116 1687
imp 11523 77
all 11524
imp 11525 77
imp 11526 77
imp 1685 11527
imp 11528 77
imp 11529 1248
imp 11530 77
imp 11531 77
all 11532
imp 11533 77
imp 11534 77
all 11535
imp 11536 77
imp 11537 628
imp 11538 77
imp 11539 77
imp 296 11540
imp 11541 77
imp 11542 77
all 11543
imp 11544 77
imp 11545 77
all 11546
imp 11547 77
imp 1121 11548
all 11549
imp 11550 77
imp 1117 11551
imp 11552 77
imp 11553 77
imp 262 11554
imp 11555 77
imp 11556 77
all 11557
imp 11558 77
imp 11559 77
all 11560
imp 11561 77
imp 11562 1739
imp 1558 11563
all 11564
all 11565
all 11566
= 1999 1752
imp 11568 77
all 11569
imp 11570 77
imp 11571 77
imp 1750 11572
imp 11573 77
= 1999 1767
imp 11575 77
all 11576
imp 11577 77
imp 11578 77
imp 1765 11579
imp 11580 77
imp 11581 1800
imp 11574 11582
imp 11567 11583
all 11584
all 11585
all 11586
all 11587
all 11588
all 11589
all 11590
mp 1812 2739 2739
spec 1811 117 11592
spec 11591 428 11593
spec 11522 361 11594
spec 11508 174 11595
spec 11438 666 11596
spec 11399 280 11597
spec 11367 129 11598
spec 11336 220 11599
spec 11306 122 11600
mp 3659 11601 2739
mp 2952 11602 2739
mp 8272 11603 2739
mp 8320 11604 2739
mp 8332 11605 2739
mp 3667 11289 11606
intro 11607
= 7 2067
imp 11609 77
all 11610
imp 11611 77
+ 2072 5
= 117 11613
imp 11614 77
all 11615
imp 11616 77
imp 11617 77
imp 11612 11618
imp 11619 77
imp 11620 8988
imp 8129 11621
imp 9013 11622
= 7 2939
imp 11624 77
all 11625
imp 11626 77
+ 2944 5
= 666 11628
imp 11629 77
all 11630
imp 11631 77
imp 11632 77
imp 11627 11633
imp 11634 77
imp 11635 8993
imp 11379 11636
imp 9055 11637
all 11638
imp 9089 1627
imp 9078 11640
imp 1558 11641
all 11642
all 11643
all 11644
= 7 2288
imp 11646 77
all 11647
imp 11648 77
+ 2293 5
= 479 11650
imp 11651 77
all 11652
imp 11653 77
imp 11654 77
imp 11649 11655
imp 11656 77
imp 11657 1668
imp 11417 11658
imp 11645 11659
all 11660
all 11661
= 2862 674
imp 11663 77
all 11664
imp 11665 77
imp 11666 77
imp 672 11667
imp 11668 77
imp 11669 1248
imp 11670 77
imp 11671 77
all 11672
imp 11673 77
imp 11674 77
all 11675
imp 11676 77
imp 11677 628
imp 11678 77
imp 11679 77
imp 296 11680
imp 11681 77
imp 11682 77
all 11683
imp 11684 77
imp 11685 77
all 11686
imp 11687 77
imp 1121 11688
all 11689
imp 11690 77
imp 1293 11691
imp 11692 77
imp 11693 77
imp 262 11694
imp 11695 77
imp 11696 77
all 11697
imp 11698 77
imp 11699 77
all 11700
imp 11701 77
imp 11702 1627
imp 2855 11703
imp 1558 11704
all 11705
all 11706
all 11707
= 87 6553
imp 11709 77
all 11710
imp 11711 77
+ 6558 17
= 1128 11713
imp 11714 77
all 11715
imp 11716 77
imp 11717 77
imp 11712 11718
imp 11719 77
= 297 1656
imp 11721 77
all 11722
imp 11723 77
imp 11724 77
imp 1654 11725
imp 11726 77
imp 11727 1668
imp 11720 11728
imp 11708 11729
all 11730
all 11731
all 11732
imp 8036 1628
imp 1558 11734
all 11735
all 11736
all 11737
= 87 6198
imp 11739 77
all 11740
imp 11741 77
+ 6203 17
= 324 11743
imp 11744 77
all 11745
imp 11746 77
imp 11747 77
imp 11742 11748
imp 11749 77
imp 11750 1669
imp 11738 11751
all 11752
all 11753
all 11754
all 11755
= 4404 306
imp 11757 77
all 11758
imp 11759 77
imp 11760 77
imp 303 11761
imp 11762 77
imp 11763 1248
imp 11764 77
imp 11765 77
all 11766
imp 11767 77
imp 11768 77
all 11769
imp 11770 77
imp 11771 628
imp 11772 77
imp 11773 77
imp 296 11774
imp 11775 77
imp 11776 77
all 11777
imp 11778 77
imp 11779 77
all 11780
imp 11781 77
imp 1121 11782
all 11783
imp 11784 77
imp 1117 11785
imp 11786 77
imp 11787 77
imp 262 11788
imp 11789 77
imp 11790 77
all 11791
imp 11792 77
imp 11793 77
all 11794
imp 11795 77
imp 11796 1628
imp 1558 11797
all 11798
all 11799
all 11800
= 430 1641
imp 11802 77
all 11803
imp 11804 77
imp 11805 77
imp 1639 11806
imp 11807 77
imp 11808 1669
imp 11801 11809
all 11810
all 11811
all 11812
all 11813
all 11814
mp 1678 2739 2739
spec 1677 117 11816
spec 11815 428 11817
spec 11756 361 11818
spec 11733 174 11819
spec 11662 666 11820
spec 11639 280 11821
spec 11623 220 11822
mp 3659 11823 2739
mp 2952 11824 2739
mp 8320 11825 2739
mp 3662 11608 11826
intro 11827
= 324 1006
imp 11829 77
all 11830
imp 11831 77
imp 11832 77
imp 1004 11833
imp 11834 77
imp 11835 2668
imp 2601 11836
all 11837
all 11838
= 2806 1301
imp 11840 77
all 11841
imp 11842 77
imp 11843 77
imp 1299 11844
imp 11845 77
imp 11846 1248
imp 11847 77
imp 11848 77
all 11849
imp 11850 77
imp 11851 77
all 11852
imp 11853 77
imp 11854 628
imp 11855 77
imp 11856 77
imp 296 11857
imp 11858 77
imp 11859 77
all 11860
imp 11861 77
imp 11862 77
all 11863
imp 11864 77
imp 1121 11865
all 11866
imp 11867 77
imp 1293 11868
imp 11869 77
imp 11870 77
imp 262 11871
imp 11872 77
imp 11873 77
all 11874
imp 11875 77
imp 11876 77
all 11877
imp 11878 77
imp 11879 8087
imp 8036 11880
imp 1558 11881
all 11882
all 11883
all 11884
imp 11885 77
imp 8025 11886
imp 11887 77
imp 11888 77
imp 11839 11889
imp 11890 77
imp 11891 77
imp 7980 11892
imp 11893 77
imp 11894 77
imp 2597 11895
imp 11896 77
imp 11897 77
all 11898
imp 11899 77
imp 11900 77
all 11901
imp 11902 77
imp 11903 77
all 11904
imp 11905 77
imp 11906 77
all 11907
imp 11908 77
= 442 1494
imp 11910 77
all 11911
imp 11912 77
imp 11913 77
imp 1492 11914
imp 11915 77
imp 11916 1248
imp 11917 77
imp 11918 77
all 11919
imp 11920 77
imp 11921 77
all 11922
imp 11923 77
imp 11924 628
imp 11925 77
imp 11926 77
imp 296 11927
imp 11928 77
imp 11929 77
all 11930
imp 11931 77
imp 11932 77
all 11933
imp 11934 77
imp 1121 11935
all 11936
imp 11937 77
imp 1293 11938
imp 11939 77
imp 11940 77
imp 262 11941
imp 11942 77
imp 11943 77
all 11944
imp 11945 77
imp 11946 77
all 11947
imp 11948 77
imp 11949 9007
imp 2266 11950
imp 1558 11951
all 11952
all 11953
all 11954
imp 11909 11955
imp 1341 7775
imp 7761 11957
imp 1558 11958
all 11959
all 11960
all 11961
imp 11962 77
imp 7750 11963
imp 11964 77
imp 11965 77
imp 2672 11966
imp 11967 77
imp 11968 77
imp 7721 11969
imp 11970 77
imp 11971 77
imp 2597 11972
imp 11973 77
imp 11974 77
all 11975
imp 11976 77
imp 11977 77
all 11978
imp 11979 77
imp 11980 77
all 11981
imp 11982 77
imp 11983 77
all 11984
imp 11985 77
imp 1534 9049
imp 9035 11987
imp 1558 11988
all 11989
all 11990
all 11991
imp 11986 11992
all 11993
= 442 756
imp 11995 77
all 11996
imp 11997 77
imp 11998 77
imp 754 11999
imp 12000 77
imp 12001 2647
imp 2601 12002
all 12003
all 12004
= 4109 1130
imp 12006 77
all 12007
imp 12008 77
imp 12009 77
imp 1127 12010
imp 12011 77
imp 12012 1248
imp 12013 77
imp 12014 77
all 12015
imp 12016 77
imp 12017 77
all 12018
imp 12019 77
imp 12020 628
imp 12021 77
imp 12022 77
imp 296 12023
imp 12024 77
imp 12025 77
all 12026
imp 12027 77
imp 12028 77
all 12029
imp 12030 77
imp 1121 12031
all 12032
imp 12033 77
imp 1117 12034
imp 12035 77
imp 12036 77
imp 262 12037
imp 12038 77
imp 12039 77
all 12040
imp 12041 77
imp 12042 77
all 12043
imp 12044 77
imp 1341 7501
imp 12045 12046
imp 1558 12047
all 12048
all 12049
all 12050
imp 12051 77
imp 7439 12052
imp 12053 77
imp 12054 77
imp 2672 12055
imp 12056 77
imp 12057 77
imp 12005 12058
imp 12059 77
imp 12060 77
imp 2597 12061
imp 12062 77
imp 12063 77
all 12064
imp 12065 77
imp 12066 77
all 12067
imp 12068 77
imp 12069 77
all 12070
imp 12071 77
imp 12072 77
all 12073
imp 12074 77
= 2806 1446
imp 12076 77
all 12077
imp 12078 77
imp 12079 77
imp 1444 12080
imp 12081 77
imp 12082 1248
imp 12083 77
imp 12084 77
all 12085
imp 12086 77
imp 12087 77
all 12088
imp 12089 77
imp 12090 628
imp 12091 77
imp 12092 77
imp 296 12093
imp 12094 77
imp 12095 77
all 12096
imp 12097 77
imp 12098 77
all 12099
imp 12100 77
imp 1121 12101
all 12102
imp 12103 77
imp 1117 12104
imp 12105 77
imp 12106 77
imp 262 12107
imp 12108 77
imp 12109 77
all 12110
imp 12111 77
imp 12112 77
all 12113
imp 12114 77
imp 1534 9092
imp 12115 12116
imp 1558 12117
all 12118
all 12119
all 12120
imp 12075 12121
all 12122
all 12123
imp 1341 7158
imp 1281 12125
imp 1558 12126
all 12127
all 12128
all 12129
imp 12130 77
imp 7096 12131
imp 12132 77
imp 12133 77
imp 2672 12134
imp 12135 77
imp 12136 77
imp 2651 12137
imp 12138 77
imp 12139 77
imp 2597 12140
imp 12141 77
imp 12142 77
all 12143
imp 12144 77
imp 12145 77
all 12146
imp 12147 77
imp 12148 77
all 12149
imp 12150 77
imp 12151 77
all 12152
imp 12153 77
imp 1534 2907
imp 1486 12155
imp 1558 12156
all 12157
all 12158
all 12159
imp 12154 12160
all 12161
all 12162
all 12163
imp 1558 1539
all 12165
all 12166
all 12167
imp 2724 12168
all 12169
all 12170
all 12171
all 12172
mp 1550 2739 2739
spec 1549 1554 12174
spec 12173 666 12175
spec 12164 117 12176
spec 12124 428 12177
spec 11994 361 12178
spec 11956 174 12179
mp 2937 12180 2739
mp 3659 11828 12181
mp 3185 2739 12182
intro 12183
gen 12184
mp 3522 3554 12185
intro 12186
dne 12187
mp 3185 2739 12188
intro 12189
gen 12190
mp 3488 3520 12191
intro 12192
dne 12193
mp 3185 2739 12194
intro 12195
gen 12196
mp 3454 3486 12197
intro 12198
dne 12199
mp 3185 2739 12200
intro 12201
gen 12202
mp 3405 3437 12203
intro 12204
dne 12205
mp 3185 2739 12206
intro 12207
gen 12208
mp 3371 3403 12209
intro 12210
dne 12211
mp 3185 2739 12212
intro 12213
gen 12214
mp 3337 3354 12215
intro 12216
dne 12217
mp 3185 2739 12218
intro 12219
gen 12220
mp 3303 3335 12221
intro 12222
dne 12223
mp 3185 2739 12224
intro 12225
gen 12226
mp 3269 3286 12227
intro 12228
dne 12229
mp 3185 2739 12230
intro 12231
gen 12232
mp 3235 3267 12233
intro 12234
dne 12235
mp 3185 2739 12236
intro 12237
gen 12238
mp 3187 3219 12239
intro 12240
dne 12241
mp 3185 2739 12242
intro 12243
gen 12244
mp 2726 2739 12245
intro 12246
dne 12247
mp 3185 2739 12248
intro 12249
gen 12250
mp 2729 2739 12251
intro 12252
dne 12253
mp 3185 2739 12254
intro 12255
gen 12256
mp 2732 2739 12257
intro 12258
dne 12259
mp 3185 2739 12260
intro 12261
gen 12262
mp 2735 2739 12263
intro 12264
dne 12265
mp 3185 2739 12266
intro 12267
gen 12268
mp 2738 2741 12269
intro 12270
dne 12271
intro 12272
intro 12273
intro 12274
intro 12275
intro 12276
intro 12277
intro 12278
intro 12279
intro 12280
intro 12281
intro 12282
intro 12283
intro 12284
intro 2739
mp 2589 12285 12286
intro 12287
mp 2538 12288 12286
intro 12289
mp 2517 12290 12286
intro 12291
mp 2497 12292 12286
intro 12293
mp 2485 12294 12286
intro 12295
mp 2478 12296 12286
intro 12297
mp 2217 12298 12286
intro 12299
mp 1998 12300 12286
intro 12301
mp 1813 12302 12286
intro 12303
mp 1679 12304 12286
intro 12305
mp 1551 12306 12286
intro 12307
imp 1423 77
all 12309
* 141 1
+ 12311 5
= 12312 17
imp 12313 77
all 12314
imp 12315 77
imp 12316 77
imp 145 12317
imp 12318 77
imp 12319 77
all 12320
imp 12321 77
* 97 5
spec 1413 12323 2739
spec 12322 17 12324
imp 155 77
all 12326
imp 12327 77
spec 12326 1 2739
= 12312 146
imp 12330 77
all 12331
imp 12332 77
imp 12333 77
imp 145 12334
imp 12335 77
imp 12336 155
* 3189 1
+ 12338 5
= 12339 122
imp 12340 77
all 12341
imp 12342 77
imp 12343 77
imp 3193 12344
imp 12345 77
imp 12346 3202
all 12347
= 1416 129
imp 12349 77
all 12350
imp 12351 77
imp 12352 77
imp 185 12353
imp 12354 77
imp 12355 3212
all 12356
all 12357
spec 1427 114 2739
spec 12358 17 12359
spec 12348 5 12360
spec 12337 1 12361
mp 1423 12362 2739
mp 194 12329 12363
intro 12364
mp 12328 2739 12365
intro 12366
gen 12367
mp 12310 12325 12368
intro 12369
dne 12370
gen 12371
gen 12372
gen 12373
mp 1434 12308 12374
intro 12375
mp 185 2739 2739
intro 12377
intro 12378
mp 1422 2739 12379
intro 12380
dne 12381
mp 185 2739 12382
mp 1420 2739 2739
intro 12384
intro 12385
mp 1422 2739 12386
intro 12387
dne 12388
spec 291 1 2739
* 141 5
+ 12391 17
= 12392 2479
= 12311 147
spec 54 181 2739
spec 12394 1 12395
refl 1416
law 12397
subst 12393 1415 186 12396 12398
= 1 12392
subst 12400 1416 139 2739 12398
subst 8696 1416 187 12399 12401
mp 188 12390 12402
intro 12403
mp 293 2739 12404
intro 12405
gen 12406
mp 1419 12389 12407
intro 12408
dne 12409
mp 191 12383 12410
intro 12411
intro 12412
gen 12413
gen 12414
gen 12415
gen 12416
mp 1428 12376 12417
intro 12418
= 1402 86
imp 12420 77
all 12421
imp 12422 77
imp 12423 77
imp 1400 12424
imp 12425 77
imp 12426 77
all 12427
imp 12428 77
imp 1412 12429
all 12430
= 7 86
imp 12432 77
all 12433
imp 12434 77
* 86 1
+ 12436 5
= 12437 0
imp 12438 77
all 12439
imp 12440 77
imp 12441 77
imp 12435 12442
imp 12443 77
imp 12444 77
all 12445
imp 12446 77
ind 1412
+ 46 0
= 12449 0
imp 12450 77
all 12451
imp 12452 77
imp 12453 77
imp 1395 12454
imp 12455 77
spec 12445 0 2739
spec 1395 1 2739
mp 1395 2739 12458
* 97 0
+ 12460 0
= 12461 0
spec 12451 0 2739
* 6 0
+ 12464 0
= 12465 1
mul0 97
law 12467
add0 12460
law 12469
subst 12466 12460 0 12468 12470
mp 12462 12463 12471
intro 12472
mp 12453 12459 12473
intro 12474
mp 12456 12457 12475
intro 12476
mp 12447 12448 12477
= 7 263
imp 12479 77
all 12480
imp 12481 77
* 263 1
+ 12483 5
= 12484 115
imp 12485 77
all 12486
imp 12487 77
imp 12488 77
imp 12482 12489
imp 12490 77
imp 12491 77
all 12492
imp 12493 77
mp 1406 2739 2739
intro 12495
intro 12496
mp 1408 2739 12497
intro 12498
dne 12499
= 7 218
imp 12501 77
all 12502
imp 12503 77
* 218 1
+ 12505 5
= 12506 263
imp 12507 77
all 12508
imp 12509 77
imp 12510 77
imp 12504 12511
imp 12512 77
imp 12513 77
all 12514
imp 12515 77
= 6 115
imp 12517 77
+ 198 1
= 12519 263
imp 12520 77
all 12521
imp 12522 77
+ 12483 86
= 12524 115
imp 12525 77
all 12526
imp 12527 77
imp 12528 77
imp 12523 12529
imp 12530 77
spec 12514 6 2739
= 87 263
imp 12533 77
all 12534
imp 12535 77
= 116 5
imp 12537 77
all 12538
imp 12539 77
= 86 1
imp 12541 77
+ 612 1
= 12543 5
imp 12544 77
all 12545
imp 12546 77
imp 12542 12547
imp 12540 12548
spec 112 6 2739
spec 12549 115 12550
mp 12536 12551 2739
mp 12518 12552 2739
mp 12523 2739 12553
+ 1401 6
= 12555 86
spec 12526 1 2739
* 263 5
+ 12558 86
= 12559 1
s 1402
+ 12558 17
s 12562
= 12563 97
refl 12561
law 12565
subst 12564 1402 17 2739 12566
addS 1401 5
law 12568
subst 12560 12561 86 12567 12569
mp 12556 12557 12570
intro 12571
mp 12528 12554 12572
intro 12573
mp 12531 12532 12574
intro 12575
mp 12516 2739 12576
intro 12577
= 250 263
imp 12579 77
all 12580
imp 12581 77
+ 12483 0
= 12583 115
imp 12584 77
all 12585
imp 12586 77
imp 12587 77
imp 12582 12588
imp 12589 77
spec 12514 0 2739
spec 1395 114 2739
mp 12582 2739 12592
* 115 97
+ 12594 0
= 12595 86
spec 12585 97 2739
* 263 6
+ 12598 0
= 12599 1
+ 1401 115
+ 12558 263
= 12602 1
+ 52 1
+ 52 86
= 12604 12605
= 1 263
= 1 86
refl 6
law 12609
subst 12608 6 115 2739 12610
refl 115
law 12612
subst 12607 115 6 12611 12613
+ 46 6
refl 12615
law 12616
subst 12606 6 115 12614 12617
subst 12603 12555 86 12570 12618
mulS 115 1
law 12620
add0 12594
law 12622
subst 12600 12594 12601 12621 12623
subst 12600 12601 86 12619 12624
mp 12596 12597 12625
intro 12626
mp 12587 12593 12627
intro 12628
mp 12590 12591 12629
intro 12630
mp 12516 2739 12631
intro 12632
mp 12518 12578 12633
intro 12634
dne 12635
mp 12516 2739 12636
intro 12637
gen 12638
mp 1405 12500 12639
intro 12640
dne 12641
intro 12642
mp 1400 2739 2739
intro 12644
intro 12645
mp 1408 2739 12646
intro 12647
dne 12648
mp 1400 12643 12649
mp 12494 2739 12650
intro 12651
gen 12652
mp 1411 2739 12653
intro 12654
dne 12655
intro 12656
gen 12657
mp 12431 12478 12658
gen 12659
mp 1414 12419 12660
intro 12661
imp 80 1395
spec 93 0 2739
spec 12663 1 12664
spec 80 1 2739
mp 80 12665 12666
gen 12667
mp 1396 12662 12668
intro 12669
mp 1391 12670 12286
intro 12671
= 116 17
imp 12673 77
all 12674
imp 12675 77
spec 102 1 2739
mp 96 12677 2739
= 264 114
imp 12679 77
all 12680
imp 12681 77
spec 12680 1 2739
+ 263 5
= 12684 1
+ 114 5
= 1 114
+ 139 17
= 1 12688
refl 12686
law 12690
subst 12689 12686 17 2739 12691
refl 17
law 12693
subst 12687 17 12686 12692 12694
+ 139 1
= 12684 12696
= 1 17
refl 5
law 12699
subst 12698 5 97 2739 12700
+ 1 114
+ 39 12702
+ 114 97
+ 139 6
= 1 12705
= 12705 1
+ 114 250
+ 39 5
+ 139 12709
= 12710 1
+ 39 1098
+ 39 715
= 12713 250
+ 1 139
= 12696 12715
spec 15 114 2739
spec 12716 1 12717
refl 12712
law 12719
subst 12714 1098 12702 12718 12720
+ 139 250
+ 39 12696
= 12722 12723
+ 146 8
+ 5 1144
= 12725 12726
all 12727
spec 34 114 2739
spec 12728 39 12729
spec 12724 1 12730
subst 12711 12712 12703 12721 12731
= 12705 12696
= 6 1
+ 1 39
spec 15 1 2739
spec 14 39 12736
+ 5 39
= 1 12738
= 12738 1
+ 1 0
s 12741
+ 5 0
s 12743
= 12744 97
add0 1
law 12746
refl 12742
law 12748
subst 12745 12741 1 12747 12749
addS 1 0
law 12751
subst 12740 12742 97 12750 12752
refl 12735
law 12754
subst 12739 12735 97 12753 12755
subst 12734 12735 250 12737 12756
refl 12704
law 12758
subst 12733 97 250 12757 12759
subst 12707 12708 12703 12732 12760
subst 12706 12704 12703 12761 12759
+ 39 114
+ 12763 1
+ 39 139
+ 12765 5
= 12766 1
+ 12765 1
= 12768 12723
+ 12709 1
+ 39 8
= 12770 12771
all 12772
spec 23 39 2739
spec 12773 114 12774
spec 12769 1 12775
subst 12767 12712 12703 12721 12776
= 12684 13
= 263 1
+ 114 39
spec 12716 39 12717
+ 139 39
= 1 12782
= 12782 1
+ 114 0
s 12785
+ 139 0
s 12787
= 12788 97
add0 114
law 12790
refl 12786
law 12792
subst 12789 12785 114 12791 12793
addS 114 0
law 12795
subst 12784 12786 115 12794 12796
refl 12780
law 12798
subst 12783 12780 115 12797 12799
subst 12779 12780 12763 12781 12800
refl 116
law 12802
subst 12778 115 12763 12801 12803
subst 12685 12764 12703 12777 12804
subst 12685 12703 12704 12762 12805
subst 12697 97 5 12701 12806
subst 12685 12686 17 12695 12807
mp 12673 12683 12808
intro 12809
mp 12682 2739 12810
intro 12811
gen 12812
mp 100 12678 12813
intro 12814
dne 12815
mp 12676 2739 12816
intro 12817
= 17 5
= 114 1
= 114 1098
= 1 5
refl 1
law 12823
subst 12822 1 0 2739 12824
= 1 12785
+ 17 0
add0 17
law 12828
refl 12827
law 12830
subst 12826 12827 17 12829 12831
subst 12821 0 1 12825 12832
subst 12820 25 5 2739 12833
mp 12819 2739 12834
intro 12835
dne 12836
mp 12676 2739 12837
intro 12838
mp 96 12818 12839
intro 12840
dne 12841
mp 12676 2739 12842
intro 12843
gen 12844
mp 84 2739 12845
intro 12846
dne 12847
intro 12848
intro 12849
gen 12850
gen 12851
mp 113 12672 12852
intro 12853
= 97 0
imp 12855 77
= 6 97
imp 12857 77
all 12858
imp 12859 77
imp 12856 12860
imp 102 12861
all 12862
= 0 0
imp 12864 77
= 0 97
imp 12866 77
all 12867
imp 12868 77
imp 12865 12869
ind 102
refl 0
law 12872
mp 12864 2739 12873
intro 12874
dne 12875
intro 12876
mp 12870 12871 12877
= 97 97
spec 12858 1 2739
refl 97
law 12881
mp 12879 12880 12882
intro 12883
intro 12884
intro 12885
gen 12886
mp 12863 12878 12887
mp 103 12854 12888
intro 12889
= 116 86
imp 12891 77
all 12892
imp 12893 77
spec 12892 1 2739
+ 115 5
= 12896 97
= 1 12686
refl 25
law 12899
subst 12898 25 5 2739 12900
subst 12698 5 25 12901 12700
= 12896 1
+ 39 2479
s 25
s 12686
= 1 12906
= 12906 1
+ 2479 39
+ 5 114
+ 12910 39
= 12911 1
+ 39 17
+ 1 12913
+ 5 250
= 12915 12771
spec 34 1 2739
spec 33 39 12917
spec 12916 17 12918
+ 17 39
+ 1 12920
+ 5 12780
= 12922 8
= 1098 12702
spec 15 17 2739
spec 12924 39 12925
refl 12921
law 12927
subst 12923 12920 12913 12926 12928
+ 12910 1
+ 5 1098
= 12930 12931
spec 23 1 2739
spec 22 17 12933
spec 12932 39 12934
subst 12912 12921 12914 12929 12935
subst 12912 12914 12904 12919 12936
s 2479
= 1 12911
+ 2479 0
s 12940
+ 12910 0
s 12942
= 12943 97
add0 2479
law 12945
refl 12941
law 12947
subst 12944 12940 2479 12946 12948
addS 2479 0
law 12950
subst 12912 12941 12938 12949 12951
refl 12909
law 12953
subst 12939 12909 12938 12952 12954
= 12906 97
spec 12924 1 12925
refl 12905
law 12958
subst 12956 25 2479 12957 12959
subst 12908 12938 12909 12955 12960
subst 12908 12909 12904 12937 12961
subst 12907 12905 12904 12962 12959
+ 12913 1
+ 12763 5
= 12965 1
+ 39 25
+ 39 12686
= 12968 250
refl 12967
law 12970
subst 12969 25 2479 12957 12971
= 12764 12712
spec 12773 17 12774
spec 12973 1 12974
subst 12966 12967 12904 12972 12975
= 12896 13
= 115 1
= 1 12780
= 12780 1
s 12827
= 12786 97
refl 12981
law 12983
subst 12982 12827 17 12829 12984
addS 17 0
law 12986
subst 12980 12981 86 12985 12987
refl 12920
law 12989
subst 12979 12920 86 12988 12990
subst 12978 12920 12913 12926 12991
refl 87
law 12993
subst 12977 86 12913 12992 12994
subst 12903 12964 12904 12976 12995
subst 12903 12904 12905 12963 12996
subst 12897 25 5 12902 12997
mp 88 12895 12998
intro 12999
mp 12894 2739 13000
intro 13001
gen 13002
mp 84 2739 13003
intro 13004
dne 13005
intro 13006
gen 13007
gen 13008
mp 94 12890 13009
intro 13010
spec 78 1 2739
spec 3 1 2739
mp 3 13012 13013
intro 13014
gen 13015
mp 81 13011 13016
intro 13017
* 57 97
* 5 97
* 17 13020
= 13019 13021
imp 72 13022
all 13023
* 47 0
* 1 0
* 5 13026
= 13025 13027
ind 72
* 57 0
= 13030 1
= 0 1
* 5 0
* 17 0
= 13034 58
= 1 13033
mul0 1
law 13037
refl 13026
law 13039
subst 13036 13026 0 13038 13040
refl 13033
law 13042
subst 13035 0 13026 13041 13043
= 1 13034
mul0 5
law 13046
subst 13045 13033 0 13047 13043
subst 13032 13033 13027 13044 13048
mul0 47
law 13050
subst 13031 0 13027 13049 13051
mp 13028 13029 13052
* 402 6
= 13054 1
+ 70 57
* 402 5
+ 13057 402
= 13058 1
+ 71 57
* 114 57
+ 13061 402
= 13062 1
+ 47 5
* 17 13064
+ 57 17
* 114 13066
* 114 1
= 13067 13068
* 17 6
= 1 13070
mulS 5 1
law 13072
refl 13020
law 13074
subst 13071 13020 13064 13073 13075
refl 13065
law 13077
subst 13069 13064 13020 13076 13078
= 1 13067
+ 57 1
* 114 13081
+ 13061 13068
= 13082 13083
* 139 8
* 139 5
* 139 1
+ 13086 13087
= 13085 13088
all 13089
spec 62 17 2739
spec 13090 47 13091
spec 13084 5 13092
subst 13080 13065 13060 13093 13078
subst 13063 13065 13021 13079 13094
+ 1 402
= 13058 13096
refl 13056
law 13098
subst 13097 70 71 2739 13099
subst 13059 13060 13021 13095 13100
mulS 57 1
law 13102
subst 13055 13056 13021 13101 13103
intro 13104
gen 13105
mp 13024 13053 13106
gen 13107
gen 13108
mp 75 13018 13109
intro 13110
+ 114 17
* 13112 5
= 13113 1
* 1 18
* 5 13112
= 13116 1
* 1 17
+ 13118 52
* 5 114
* 5 17
+ 13120 13121
= 13122 1
+ 58 52
* 114 5
+ 13125 13121
+ 13125 1
= 13126 13127
spec 54 1 2739
spec 53 5 13129
refl 13124
law 13131
subst 13128 52 47 13130 13132
+ 1 13121
= 13122 13134
spec 53 17 13129
refl 13119
law 13137
subst 13135 13118 58 13136 13138
subst 13123 13124 65 13133 13139
* 5 1098
+ 13120 47
= 13141 13142
spec 62 1 2739
spec 61 17 13144
spec 13143 5 13145
subst 13117 13119 65 13140 13146
* 13112 1
* 1 13112
= 13148 13149
spec 54 18 2739
spec 13150 1 13151
subst 13114 13115 65 13147 13152
gen 13153
gen 13154
gen 13155
mp 69 13111 13156
intro 13157
+ 5 97
* 17 13159
* 17 97
+ 57 13161
= 13160 13162
imp 60 13163
all 13164
* 5 12741
+ 47 13033
= 13166 13167
ind 60
* 17 12743
= 13170 1
= 57 1
+ 47 0
+ 57 0
= 13174 13081
refl 13173
law 13176
subst 13175 0 13033 13048 13177
= 1 13174
add0 47
law 13180
subst 13179 13173 47 13181 13177
subst 13172 13173 13167 13178 13182
= 13170 58
refl 13166
law 13185
subst 13184 12741 1 12747 13186
subst 13171 47 13167 13183 13187
mp 13168 13169 13188
+ 17 6
* 114 13190
= 13191 1
* 17 9
* 114 610
= 13194 1
+ 56 17
* 114 18
+ 13197 114
= 13198 1
+ 59 17
+ 402 13125
+ 13201 114
= 13202 1
+ 58 17
+ 57 13204
+ 13125 114
+ 402 13206
= 13207 403
* 114 6
= 1 13209
mulS 17 1
law 13211
refl 13161
law 13213
subst 13210 13161 13204 13212 13214
refl 13205
law 13216
subst 13208 13204 13161 13215 13217
+ 13201 1
+ 402 13127
= 13219 13220
+ 836 5
+ 13222 1
+ 836 8
= 13223 13224
all 13225
spec 23 57 2739
spec 13226 58 13227
spec 13221 17 13228
subst 13203 13205 13162 13218 13229
= 13198 12702
refl 13196
law 13232
subst 13231 56 59 2739 13233
subst 13199 13200 13162 13230 13234
mulS 17 8
law 13236
subst 13195 13196 13162 13235 13237
= 13191 13068
addS 5 1
law 13240
refl 13160
law 13242
subst 13239 13159 9 13241 13243
subst 13192 13193 13162 13238 13244
intro 13245
gen 13246
mp 13165 13189 13247
gen 13248
gen 13249
mp 63 13158 13250
intro 13251
= 13020 12323
imp 53 13253
all 13254
= 13026 36
ind 53
= 13033 1
* 0 5
= 1 13259
spec 37 1 2739
refl 36
law 13262
subst 13260 36 0 13261 13263
subst 13258 0 36 13264 13038
mp 13256 13257 13265
= 13070 1
= 13066 1
+ 52 5
* 6 17
= 1 13270
spec 50 1 2739
spec 49 5 13272
refl 12323
law 13274
subst 13271 12323 13269 13273 13275
= 13066 2479
refl 13064
law 13278
subst 13277 47 52 2739 13279
subst 13268 13269 12323 13276 13280
subst 13267 13064 12323 13281 13073
intro 13282
gen 13283
mp 13255 13266 13284
gen 13285
mp 55 13252 13286
intro 13287
* 6 97
+ 13020 97
= 13289 13290
imp 49 13291
all 13292
+ 13026 0
= 12460 13294
ind 49
= 12464 1
+ 13033 0
= 1 13298
add0 13026
law 13300
refl 13294
law 13302
subst 13299 13294 13026 13301 13303
subst 13032 13026 13294 13304 13041
subst 13297 0 13294 13305 12468
mp 13295 13296 13306
* 86 6
= 13308 1
+ 195 86
= 13310 1
+ 48 6
+ 57 5
+ 13313 86
= 13314 1
+ 48 5
s 13316
+ 13313 17
s 13318
= 13319 1
+ 13064 1
s 13321
+ 13066 5
s 13323
= 13324 1
+ 13064 97
+ 13066 6
+ 1 6
= 13327 13328
refl 13326
law 13330
subst 13329 13064 13020 13076 13331
= 1 13327
addS 13064 1
law 13334
subst 13333 13326 13322 13335 13331
subst 13325 13326 13290 13332 13336
= 13319 97
+ 13313 1
+ 13081 5
= 13339 13340
+ 402 5
+ 13342 1
+ 403 5
= 13343 13344
all 13345
spec 29 47 2739
spec 13346 1 13347
spec 13341 5 13348
refl 13317
law 13350
subst 13338 13316 13321 13349 13351
subst 13320 13322 13290 13337 13352
addS 48 5
law 13354
subst 13315 13317 13290 13353 13355
+ 1 86
= 13310 13357
subst 13358 46 48 2739 12617
subst 13311 13312 13290 13356 13359
mulS 6 1
law 13361
subst 13309 12615 13290 13360 13362
intro 13363
gen 13364
mp 13293 13307 13365
gen 13366
mp 51 13288 13367
intro 13368
* 39 97
= 13370 97
imp 44 13371
all 13372
* 39 0
= 13374 0
ind 44
mul0 39
law 13377
mp 13375 13376 13378
* 39 6
= 13380 1
+ 43 39
+ 159 39
= 13383 1
+ 43 0
s 13385
+ 159 0
s 13387
= 13388 1
s 43
= 160 97
refl 13390
law 13392
subst 13391 43 1 2739 13393
= 13388 97
add0 43
law 13396
refl 13386
law 13398
subst 13395 13385 43 13397 13399
subst 13389 13390 97 13394 13400
addS 43 0
law 13402
subst 13384 13386 97 13401 13403
mulS 39 1
law 13405
subst 13381 13382 97 13404 13406
intro 13407
gen 13408
mp 13373 13379 13409
mp 45 13369 13410
intro 13411
* 5 39
= 13413 1
+ 13026 1
+ 13033 5
= 13416 1
= 13416 13
refl 13415
law 13419
subst 13418 13026 0 13038 13420
subst 13417 2 1 13013 13421
mulS 1 0
law 13423
subst 13414 13415 1 13422 13424
gen 13425
mp 42 13412 13426
intro 13427
* 0 97
= 13429 0
imp 37 13430
all 13431
* 0 0
= 13433 0
ind 37
mul0 0
law 13436
mp 13434 13435 13437
* 0 6
= 13439 1
+ 36 0
+ 13259 0
= 13442 1
add0 36
law 13444
subst 13443 36 0 2739 13445
mulS 0 1
law 13447
subst 13440 13441 0 13446 13448
intro 13449
gen 13450
mp 13432 13438 13451
mp 38 13428 13452
intro 13453
+ 114 18
= 13455 1
+ 13112 5
= 13457 1
+ 5 17
+ 13459 1
+ 17 114
+ 13461 1
+ 17 1098
= 13462 13463
+ 12686 1
+ 114 8
= 13465 13466
all 13467
spec 23 5 2739
spec 13468 17 13469
spec 13464 1 13470
= 13457 13
spec 12924 5 12925
refl 19
law 13474
subst 13472 18 13459 13473 13475
subst 13458 13460 31 13471 13476
= 1 13457
+ 13112 1
= 13479 716
+ 715 1
+ 139 8
= 13481 13482
all 13483
spec 23 17 2739
spec 13484 5 13485
spec 13480 1 13486
subst 13478 19 20 13487 13475
subst 13456 19 31 13477 13488
gen 13489
gen 13490
gen 13491
mp 35 13454 13492
intro 13493
+ 17 13
+ 12686 17
= 1 13496
spec 13484 1 13485
spec 13467 5 13498
refl 26
law 13500
subst 13497 26 13495 13499 13501
= 13455 1098
= 25 2479
spec 15 5 2739
spec 13504 1 13505
refl 20
law 13507
subst 13503 8 13 13506 13508
subst 13456 13495 26 13502 13509
subst 13458 20 26 13510 13487
gen 13511
gen 13512
gen 13513
mp 30 13494 13514
intro 13515
+ 18 97
+ 17 13159
= 13517 13518
imp 21 13519
all 13520
+ 8 0
+ 5 12741
= 13522 13523
ind 21
+ 18 0
= 13526 1
= 18 25
= 1 12743
refl 12741
law 13530
subst 13529 12741 1 12747 13531
refl 8
law 13533
subst 13528 1 12741 13532 13534
add0 8
law 13536
subst 13527 8 13523 13535 13537
mp 13524 13525 13538
+ 13112 6
= 13540 1
s 19
s 13457
= 13543 1
s 20
s 13455
= 13546 1
+ 17 9
+ 114 610
= 13549 1098
= 1 13190
refl 13159
law 13552
subst 13551 13159 9 13241 13553
refl 13548
law 13555
subst 13550 9 13159 13554 13556
= 1 13549
addS 17 8
law 13559
subst 13558 13548 13545 13560 13556
subst 13547 13548 13518 13557 13561
= 13543 97
refl 13542
law 13564
subst 13563 19 20 2739 13565
subst 13544 13545 13518 13562 13566
addS 18 1
law 13568
subst 13541 13542 13518 13567 13569
intro 13570
gen 13571
mp 13521 13539 13572
gen 13573
gen 13574
mp 24 13516 13575
intro 13576
+ 97 5
= 13159 13578
imp 14 13579
all 13580
= 12741 2
ind 14
= 12743 1
+ 0 5
= 1 13585
refl 2
law 13587
subst 13586 2 1 13013 13588
subst 13584 1 2 13589 12747
mp 13582 13583 13590
= 13190 1
= 610 1
s 13
+ 6 17
= 1 13595
spec 11 1 2739
spec 10 5 13597
refl 13578
law 13599
subst 13596 13578 13594 13598 13600
= 610 97
refl 9
law 13603
subst 13602 8 13 2739 13604
subst 13593 13594 13578 13601 13605
subst 13592 9 13578 13606 13241
intro 13607
gen 13608
mp 13581 13591 13609
gen 13610
mp 16 13577 13611
intro 13612
+ 6 97
s 13159
= 13614 13615
imp 10 13616
all 13617
+ 97 0
= 13619 12742
ind 10
+ 6 0
= 13622 1
subst 12857 1 12741 13532 12882
add0 97
law 13625
subst 13623 97 12742 13624 13626
mp 13620 13621 13627
+ 86 6
= 13629 1
s 7
+ 86 5
s 13632
= 13633 1
s 9
s 610
= 13636 97
refl 13635
law 13638
subst 13637 9 13159 13554 13639
= 13633 97
refl 13631
law 13642
subst 13641 7 9 2739 13643
subst 13634 13635 13615 13640 13644
addS 6 1
law 13646
subst 13630 13631 13615 13645 13647
intro 13648
gen 13649
mp 13618 13628 13650
gen 13651
mp 12 13613 13652
intro 13653
+ 0 97
= 13655 97
imp 3 13656
all 13657
+ 0 0
= 13659 0
ind 3
add0 0
law 13662
mp 13660 13661 13663
+ 0 6
= 13665 1
s 2
s 13585
= 13668 97
refl 13667
law 13670
subst 13669 2 1 2739 13671
addS 0 1
law 13673
subst 13666 13667 97 13672 13674
intro 13675
gen 13676
mp 13658 13664 13677
mp 4 13654 13678"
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
