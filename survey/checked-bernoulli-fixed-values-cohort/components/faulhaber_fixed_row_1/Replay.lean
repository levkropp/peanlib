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
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n3
s 22
+ 23 2
v n4
s 25
s 26
* 27 4
s 28
= 24 29
imp 30 8
all 31
imp 32 8
* 2 29
+ 34 22
= 12 35
imp 36 8
all 37
imp 38 8
imp 39 8
imp 33 40
imp 41 8
s 4
+ 43 2
v n5
s 45
= 44 46
imp 47 8
all 48
imp 49 8
s 12
+ 51 2
* 23 25
s 53
= 52 54
imp 55 8
all 56
imp 57 8
* 2 54
+ 59 12
= 45 60
imp 61 8
all 62
imp 63 8
imp 64 8
imp 58 65
imp 66 8
v n11
* 46 68
s 69
= 52 70
imp 71 8
all 72
imp 73 8
v n12
* 2 70
+ 76 12
= 75 77
imp 78 8
all 79
imp 80 8
imp 81 8
imp 74 82
imp 83 8
v n10
s 85
+ 86 2
= 87 45
imp 88 8
all 89
imp 90 8
= 2 0
imp 91 92
+ 45 2
= 94 85
imp 95 8
all 96
imp 97 8
v n8
+ 99 22
v n13
= 100 101
s 1
+ 103 2
= 104 6
imp 105 8
all 106
imp 107 8
+ 13 1
= 12 109
imp 110 8
all 111
imp 112 8
imp 113 8
imp 108 114
imp 115 8
v n18
= 52 117
imp 118 8
all 119
imp 120 8
* 51 22
s 122
= 44 123
imp 124 8
all 125
imp 126 8
* 2 123
+ 128 4
= 25 129
imp 130 8
all 131
imp 132 8
imp 133 8
imp 127 134
imp 135 8
* 51 4
s 137
+ 138 2
s 51
* 140 22
s 141
= 139 142
imp 143 8
all 144
imp 145 8
* 2 142
+ 147 137
= 25 148
imp 149 8
all 150
imp 151 8
imp 152 8
imp 146 153
imp 154 8
imp 136 155
imp 121 156
all 157
all 158
+ 46 2
v n16
s 161
* 162 4
s 163
= 160 164
imp 165 8
all 166
imp 167 8
* 2 164
+ 169 45
= 12 170
imp 171 8
all 172
imp 173 8
imp 174 8
imp 168 175
imp 176 8
imp 177 8
imp 159 178
imp 179 8
imp 180 8
imp 116 181
imp 182 8
imp 183 8
all 184
imp 185 8
imp 186 8
all 187
imp 188 8
= 52 101
imp 190 8
all 191
imp 192 8
imp 193 156
all 194
all 195
+ 26 2
s 68
* 198 4
s 199
= 197 200
imp 201 8
all 202
imp 203 8
* 2 200
+ 205 25
= 12 206
imp 207 8
all 208
imp 209 8
imp 210 8
imp 204 211
imp 212 8
imp 213 8
imp 196 214
imp 215 8
imp 216 8
imp 116 217
imp 218 8
imp 219 8
all 220
imp 221 8
imp 222 8
all 223
imp 224 8
= 52 99
imp 226 8
all 227
imp 228 8
imp 229 156
all 230
all 231
v n6
s 233
* 234 4
s 235
= 24 236
imp 237 8
all 238
imp 239 8
* 2 236
+ 241 22
= 12 242
imp 243 8
all 244
imp 245 8
imp 246 8
imp 240 247
imp 248 8
imp 249 8
imp 232 250
imp 251 8
imp 252 8
imp 116 253
imp 254 8
imp 255 8
all 256
imp 257 8
imp 258 8
all 259
imp 260 8
* 4 2
* 262 25
= 263 12
imp 264 8
imp 261 265
imp 266 8
imp 267 8
imp 225 268
imp 269 8
imp 270 8
imp 189 271
imp 272 8
imp 273 8
imp 102 274
imp 275 8
imp 276 8
all 277
imp 278 8
imp 279 8
all 280
imp 281 8
imp 282 8
all 283
imp 284 8
imp 285 8
all 286
imp 287 8
imp 98 288
imp 289 8
imp 93 290
imp 291 8
= 12 262
imp 293 8
imp 292 294
imp 295 8
imp 296 8
imp 84 297
imp 298 8
imp 299 8
all 300
imp 301 8
imp 302 8
all 303
imp 304 8
+ 12 4
s 306
+ 307 2
s 23
* 309 25
s 310
= 308 311
imp 312 8
all 313
imp 314 8
* 2 311
+ 316 306
= 45 317
imp 318 8
all 319
imp 320 8
imp 321 8
imp 315 322
imp 323 8
imp 324 8
imp 305 325
imp 326 8
imp 327 8
imp 67 328
imp 329 8
imp 330 8
all 331
imp 332 8
imp 333 8
all 334
imp 335 8
imp 50 336
all 337
imp 338 8
imp 42 339
imp 340 8
imp 341 8
imp 21 342
imp 343 8
imp 344 8
all 345
imp 346 8
imp 347 8
all 348
imp 349 8
= 197 236
imp 351 8
all 352
imp 353 8
+ 241 25
= 12 355
imp 356 8
all 357
imp 358 8
imp 359 8
imp 354 360
imp 361 8
v n7
= 44 363
imp 364 8
all 365
imp 366 8
* 46 101
s 368
= 52 369
imp 370 8
all 371
imp 372 8
v n14
* 2 369
+ 375 12
= 374 376
imp 377 8
all 378
imp 379 8
imp 380 8
imp 373 381
imp 382 8
s 75
+ 384 2
= 385 45
imp 386 8
all 387
imp 388 8
imp 389 92
= 94 75
imp 391 8
all 392
imp 393 8
v n15
= 100 395
v n20
= 52 397
imp 398 8
all 399
imp 400 8
imp 401 156
all 402
all 403
s 117
* 405 4
s 406
= 160 407
imp 408 8
all 409
imp 410 8
* 2 407
+ 412 45
= 12 413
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
imp 116 424
imp 425 8
imp 426 8
all 427
imp 428 8
imp 429 8
all 430
imp 431 8
imp 432 271
imp 433 8
imp 434 8
imp 396 435
imp 436 8
imp 437 8
all 438
imp 439 8
imp 440 8
all 441
imp 442 8
imp 443 8
all 444
imp 445 8
imp 446 8
all 447
imp 448 8
imp 394 449
imp 450 8
imp 390 451
imp 452 8
imp 453 294
imp 454 8
imp 455 8
imp 383 456
imp 457 8
imp 458 8
all 459
imp 460 8
imp 461 8
all 462
imp 463 8
imp 464 325
imp 465 8
imp 466 8
imp 67 467
imp 468 8
imp 469 8
all 470
imp 471 8
imp 472 8
all 473
imp 474 8
imp 367 475
all 476
imp 477 8
imp 362 478
imp 479 8
imp 480 8
imp 21 481
imp 482 8
imp 483 8
all 484
imp 485 8
imp 486 8
all 487
imp 488 8
* 234 99
s 490
= 52 491
imp 492 8
all 493
imp 494 8
v n9
* 2 491
+ 497 12
= 496 498
imp 499 8
all 500
imp 501 8
imp 502 8
imp 495 503
imp 504 8
s 363
+ 506 2
= 507 233
imp 508 8
all 509
imp 510 8
imp 511 92
+ 233 2
= 513 363
imp 514 8
all 515
imp 516 8
+ 496 22
= 518 85
= 52 395
imp 520 8
all 521
imp 522 8
imp 523 156
all 524
all 525
s 101
* 527 4
s 528
= 160 529
imp 530 8
all 531
imp 532 8
* 2 529
+ 534 45
= 12 535
imp 536 8
all 537
imp 538 8
imp 539 8
imp 533 540
imp 541 8
imp 542 8
imp 526 543
imp 544 8
imp 545 8
imp 116 546
imp 547 8
imp 548 8
all 549
imp 550 8
imp 551 8
all 552
imp 553 8
= 52 374
imp 555 8
all 556
imp 557 8
imp 558 156
all 559
all 560
* 384 4
s 562
= 197 563
imp 564 8
all 565
imp 566 8
* 2 563
+ 568 25
= 12 569
imp 570 8
all 571
imp 572 8
imp 573 8
imp 567 574
imp 575 8
imp 576 8
imp 561 577
imp 578 8
imp 579 8
imp 116 580
imp 581 8
imp 582 8
all 583
imp 584 8
imp 585 8
all 586
imp 587 8
imp 588 268
imp 589 8
imp 590 8
imp 554 591
imp 592 8
imp 593 8
imp 519 594
imp 595 8
imp 596 8
all 597
imp 598 8
imp 599 8
all 600
imp 601 8
imp 602 8
all 603
imp 604 8
imp 605 8
all 606
imp 607 8
imp 517 608
imp 609 8
imp 512 610
imp 611 8
imp 612 294
imp 613 8
imp 614 8
imp 505 615
imp 616 8
imp 617 8
all 618
imp 619 8
imp 620 8
all 621
imp 622 8
+ 4 2
= 12 624
imp 625 8
imp 623 626
imp 627 8
imp 628 8
imp 489 629
imp 630 8
imp 631 8
all 632
imp 633 8
imp 634 8
all 635
imp 636 8
imp 350 637
all 638
all 639
all 640
all 641
all 642
= 24 6
imp 644 8
all 645
imp 646 8
+ 13 22
= 12 648
imp 649 8
all 650
imp 651 8
imp 652 8
imp 647 653
imp 654 8
= 44 0
imp 656 8
all 657
imp 658 8
* 46 85
s 660
= 52 661
imp 662 8
all 663
imp 664 8
* 2 661
+ 666 12
= 68 667
imp 668 8
all 669
imp 670 8
imp 671 8
imp 665 672
imp 673 8
s 496
+ 675 2
= 676 45
imp 677 8
all 678
imp 679 8
imp 680 92
= 94 496
imp 682 8
all 683
imp 684 8
= 100 75
v n17
= 52 687
imp 688 8
all 689
imp 690 8
imp 691 156
all 692
all 693
s 395
* 695 4
s 696
= 160 697
imp 698 8
all 699
imp 700 8
* 2 697
+ 702 45
= 12 703
imp 704 8
all 705
imp 706 8
imp 707 8
imp 701 708
imp 709 8
imp 710 8
imp 694 711
imp 712 8
imp 713 8
imp 116 714
imp 715 8
imp 716 8
all 717
imp 718 8
imp 719 8
all 720
imp 721 8
imp 722 271
imp 723 8
imp 724 8
imp 686 725
imp 726 8
imp 727 8
all 728
imp 729 8
imp 730 8
all 731
imp 732 8
imp 733 8
all 734
imp 735 8
imp 736 8
all 737
imp 738 8
imp 685 739
imp 740 8
imp 681 741
imp 742 8
imp 743 294
imp 744 8
imp 745 8
imp 674 746
imp 747 8
imp 748 8
all 749
imp 750 8
imp 751 8
all 752
imp 753 8
imp 754 325
imp 755 8
imp 756 8
imp 67 757
imp 758 8
imp 759 8
all 760
imp 761 8
imp 762 8
all 763
imp 764 8
imp 659 765
all 766
imp 767 8
imp 655 768
imp 769 8
imp 770 8
imp 21 771
imp 772 8
imp 773 8
all 774
imp 775 8
imp 776 8
all 777
imp 778 8
imp 779 92
all 780
all 781
all 782
all 783
= 25 262
imp 785 8
imp 612 786
imp 787 8
imp 788 8
imp 505 789
imp 790 8
imp 791 8
all 792
imp 793 8
imp 794 8
all 795
imp 796 8
* 26 233
s 798
= 52 799
imp 800 8
all 801
imp 802 8
* 2 799
+ 804 12
= 363 805
imp 806 8
all 807
imp 808 8
imp 809 8
imp 803 810
imp 811 8
= 160 25
imp 813 8
all 814
imp 815 8
imp 816 92
+ 25 2
= 818 45
imp 819 8
all 820
imp 821 8
+ 363 22
= 823 99
= 160 200
imp 825 8
all 826
imp 827 8
+ 205 45
= 12 829
imp 830 8
all 831
imp 832 8
imp 833 8
imp 828 834
imp 835 8
imp 836 8
imp 196 837
imp 838 8
imp 839 8
imp 116 840
imp 841 8
imp 842 8
all 843
imp 844 8
imp 845 8
all 846
imp 847 8
= 52 75
imp 849 8
all 850
imp 851 8
imp 852 156
all 853
all 854
* 86 4
s 856
= 197 857
imp 858 8
all 859
imp 860 8
* 2 857
+ 862 25
= 12 863
imp 864 8
all 865
imp 866 8
imp 867 8
imp 861 868
imp 869 8
imp 870 8
imp 855 871
imp 872 8
imp 873 8
imp 116 874
imp 875 8
imp 876 8
all 877
imp 878 8
imp 879 8
all 880
imp 881 8
imp 882 268
imp 883 8
imp 884 8
imp 848 885
imp 886 8
imp 887 8
imp 824 888
imp 889 8
imp 890 8
all 891
imp 892 8
imp 893 8
all 894
imp 895 8
imp 896 8
all 897
imp 898 8
imp 899 8
all 900
imp 901 8
imp 822 902
imp 903 8
imp 817 904
imp 905 8
* 2 4
= 12 907
imp 906 908
imp 812 909
imp 797 910
all 911
all 912
all 913
all 914
all 915
all 916
all 917
* 103 4
s 919
= 24 920
imp 921 8
all 922
imp 923 8
* 2 920
+ 925 22
= 12 926
imp 927 8
all 928
imp 929 8
imp 930 8
imp 924 931
imp 932 8
= 44 1
imp 934 8
all 935
imp 936 8
= 104 45
imp 938 8
all 939
imp 940 8
imp 941 92
= 94 1
imp 943 8
all 944
imp 945 8
= 100 1
= 52 1
imp 948 8
all 949
imp 950 8
imp 951 156
all 952
all 953
= 160 920
imp 955 8
all 956
imp 957 8
+ 925 45
= 12 959
imp 960 8
all 961
imp 962 8
imp 963 8
imp 958 964
imp 965 8
imp 966 8
imp 954 967
imp 968 8
imp 969 8
imp 116 970
imp 971 8
imp 972 8
all 973
imp 974 8
imp 975 8
all 976
imp 977 8
imp 978 271
imp 979 8
imp 980 8
imp 947 981
imp 982 8
imp 983 8
all 984
imp 985 8
imp 986 8
all 987
imp 988 8
imp 989 8
all 990
imp 991 8
imp 992 8
all 993
imp 994 8
imp 946 995
imp 996 8
imp 942 997
imp 998 8
imp 999 294
imp 1000 8
imp 1001 8
imp 674 1002
imp 1003 8
imp 1004 8
all 1005
imp 1006 8
imp 1007 8
all 1008
imp 1009 8
imp 1010 325
imp 1011 8
imp 1012 8
imp 67 1013
imp 1014 8
imp 1015 8
all 1016
imp 1017 8
imp 1018 8
all 1019
imp 1020 8
imp 937 1021
all 1022
imp 1023 8
imp 933 1024
imp 1025 8
imp 1026 8
imp 21 1027
imp 1028 8
imp 1029 8
all 1030
imp 1031 8
imp 1032 8
all 1033
imp 1034 8
* 1 22
s 1036
= 52 1037
imp 1038 8
all 1039
imp 1040 8
* 2 1037
+ 1042 12
= 25 1043
imp 1044 8
all 1045
imp 1046 8
imp 1047 8
imp 1041 1048
imp 1049 8
+ 0 5
= 2 1051
imp 1050 1052
imp 1035 1053
all 1054
all 1055
all 1056
all 1057
imp 918 1058
imp 784 1059
imp 643 1060"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
* 51 5
s 217
= 216 218
imp 219 89
all 220
imp 221 89
* 1 218
+ 223 0
= 17 224
imp 225 89
all 226
imp 227 89
imp 228 89
imp 222 229
imp 230 89
s 112
+ 232 1
s 127
s 234
* 235 5
s 236
= 233 237
imp 238 89
all 239
imp 240 89
* 1 237
+ 242 112
= 17 243
imp 244 89
all 245
imp 246 89
imp 247 89
imp 241 248
imp 249 89
v n5
s 251
= 7 252
imp 253 89
all 254
imp 255 89
* 232 127
s 257
= 169 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 17
= 251 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
v n11
* 252 272
s 273
= 169 274
imp 275 89
all 276
imp 277 89
v n12
* 1 274
+ 280 17
= 279 281
imp 282 89
all 283
imp 284 89
imp 285 89
imp 278 286
imp 287 89
v n10
s 289
+ 290 1
= 291 251
imp 292 89
all 293
imp 294 89
imp 295 191
+ 251 1
= 297 289
imp 298 89
all 299
imp 300 89
v n8
+ 302 112
v n13
= 303 304
s 51
+ 306 1
= 307 218
imp 308 89
all 309
imp 310 89
+ 223 51
= 17 312
imp 313 89
all 314
imp 315 89
imp 316 89
imp 311 317
imp 318 89
v n18
= 169 320
imp 321 89
all 322
imp 323 89
* 168 112
s 325
= 7 326
imp 327 89
all 328
imp 329 89
* 1 326
+ 331 5
= 127 332
imp 333 89
all 334
imp 335 89
imp 336 89
imp 330 337
imp 338 89
* 168 5
s 340
+ 341 1
s 168
* 343 112
s 344
= 342 345
imp 346 89
all 347
imp 348 89
* 1 345
+ 350 340
= 127 351
imp 352 89
all 353
imp 354 89
imp 355 89
imp 349 356
imp 357 89
imp 339 358
imp 324 359
all 360
all 361
+ 252 1
v n16
s 364
* 365 5
s 366
= 363 367
imp 368 89
all 369
imp 370 89
* 1 367
+ 372 251
= 17 373
imp 374 89
all 375
imp 376 89
imp 377 89
imp 371 378
imp 379 89
imp 380 89
imp 362 381
imp 382 89
imp 383 89
imp 319 384
imp 385 89
imp 386 89
all 387
imp 388 89
imp 389 89
all 390
imp 391 89
= 169 304
imp 393 89
all 394
imp 395 89
imp 396 359
all 397
all 398
+ 234 1
s 272
* 401 5
s 402
= 400 403
imp 404 89
all 405
imp 406 89
* 1 403
+ 408 127
= 17 409
imp 410 89
all 411
imp 412 89
imp 413 89
imp 407 414
imp 415 89
imp 416 89
imp 399 417
imp 418 89
imp 419 89
imp 319 420
imp 421 89
imp 422 89
all 423
imp 424 89
imp 425 89
all 426
imp 427 89
= 169 302
imp 429 89
all 430
imp 431 89
imp 432 359
all 433
all 434
v n6
s 436
* 437 5
s 438
= 233 439
imp 440 89
all 441
imp 442 89
* 1 439
+ 444 112
= 17 445
imp 446 89
all 447
imp 448 89
imp 449 89
imp 443 450
imp 451 89
imp 452 89
imp 435 453
imp 454 89
imp 455 89
imp 319 456
imp 457 89
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
* 59 127
= 465 17
imp 466 89
imp 464 467
imp 468 89
imp 469 89
imp 428 470
imp 471 89
imp 472 89
imp 392 473
imp 474 89
imp 475 89
imp 305 476
imp 477 89
imp 478 89
all 479
imp 480 89
imp 481 89
all 482
imp 483 89
imp 484 89
all 485
imp 486 89
imp 487 89
all 488
imp 489 89
imp 301 490
imp 491 89
imp 296 492
imp 493 89
= 17 59
imp 495 89
imp 494 496
imp 497 89
imp 498 89
imp 288 499
imp 500 89
imp 501 89
all 502
imp 503 89
imp 504 89
all 505
imp 506 89
s 18
+ 508 1
s 232
* 510 127
s 511
= 509 512
imp 513 89
all 514
imp 515 89
* 1 512
+ 517 18
= 251 518
imp 519 89
all 520
imp 521 89
imp 522 89
imp 516 523
imp 524 89
imp 525 89
imp 507 526
imp 527 89
imp 528 89
imp 271 529
imp 530 89
imp 531 89
all 532
imp 533 89
imp 534 89
all 535
imp 536 89
imp 256 537
all 538
imp 539 89
imp 250 540
imp 541 89
imp 542 89
imp 231 543
imp 544 89
imp 545 89
all 546
imp 547 89
imp 548 89
all 549
imp 550 89
= 400 439
imp 552 89
all 553
imp 554 89
+ 444 127
= 17 556
imp 557 89
all 558
imp 559 89
imp 560 89
imp 555 561
imp 562 89
v n7
= 7 564
imp 565 89
all 566
imp 567 89
* 252 304
s 569
= 169 570
imp 571 89
all 572
imp 573 89
v n14
* 1 570
+ 576 17
= 575 577
imp 578 89
all 579
imp 580 89
imp 581 89
imp 574 582
imp 583 89
s 279
+ 585 1
= 586 251
imp 587 89
all 588
imp 589 89
imp 590 191
= 297 279
imp 592 89
all 593
imp 594 89
v n15
= 303 596
v n20
= 169 598
imp 599 89
all 600
imp 601 89
imp 602 359
all 603
all 604
s 320
* 606 5
s 607
= 363 608
imp 609 89
all 610
imp 611 89
* 1 608
+ 613 251
= 17 614
imp 615 89
all 616
imp 617 89
imp 618 89
imp 612 619
imp 620 89
imp 621 89
imp 605 622
imp 623 89
imp 624 89
imp 319 625
imp 626 89
imp 627 89
all 628
imp 629 89
imp 630 89
all 631
imp 632 89
imp 633 473
imp 634 89
imp 635 89
imp 597 636
imp 637 89
imp 638 89
all 639
imp 640 89
imp 641 89
all 642
imp 643 89
imp 644 89
all 645
imp 646 89
imp 647 89
all 648
imp 649 89
imp 595 650
imp 651 89
imp 591 652
imp 653 89
imp 654 496
imp 655 89
imp 656 89
imp 584 657
imp 658 89
imp 659 89
all 660
imp 661 89
imp 662 89
all 663
imp 664 89
imp 665 526
imp 666 89
imp 667 89
imp 271 668
imp 669 89
imp 670 89
all 671
imp 672 89
imp 673 89
all 674
imp 675 89
imp 568 676
all 677
imp 678 89
imp 563 679
imp 680 89
imp 681 89
imp 231 682
imp 683 89
imp 684 89
all 685
imp 686 89
imp 687 89
all 688
imp 689 89
* 437 302
s 691
= 169 692
imp 693 89
all 694
imp 695 89
v n9
* 1 692
+ 698 17
= 697 699
imp 700 89
all 701
imp 702 89
imp 703 89
imp 696 704
imp 705 89
s 564
+ 707 1
= 708 436
imp 709 89
all 710
imp 711 89
imp 712 191
+ 436 1
= 714 564
imp 715 89
all 716
imp 717 89
+ 697 112
= 719 289
= 169 596
imp 721 89
all 722
imp 723 89
imp 724 359
all 725
all 726
s 304
* 728 5
s 729
= 363 730
imp 731 89
all 732
imp 733 89
* 1 730
+ 735 251
= 17 736
imp 737 89
all 738
imp 739 89
imp 740 89
imp 734 741
imp 742 89
imp 743 89
imp 727 744
imp 745 89
imp 746 89
imp 319 747
imp 748 89
imp 749 89
all 750
imp 751 89
imp 752 89
all 753
imp 754 89
= 169 575
imp 756 89
all 757
imp 758 89
imp 759 359
all 760
all 761
* 585 5
s 763
= 400 764
imp 765 89
all 766
imp 767 89
* 1 764
+ 769 127
= 17 770
imp 771 89
all 772
imp 773 89
imp 774 89
imp 768 775
imp 776 89
imp 777 89
imp 762 778
imp 779 89
imp 780 89
imp 319 781
imp 782 89
imp 783 89
all 784
imp 785 89
imp 786 89
all 787
imp 788 89
imp 789 470
imp 790 89
imp 791 89
imp 755 792
imp 793 89
imp 794 89
imp 720 795
imp 796 89
imp 797 89
all 798
imp 799 89
imp 800 89
all 801
imp 802 89
imp 803 89
all 804
imp 805 89
imp 806 89
all 807
imp 808 89
imp 718 809
imp 810 89
imp 713 811
imp 812 89
imp 813 496
imp 814 89
imp 815 89
imp 706 816
imp 817 89
imp 818 89
all 819
imp 820 89
imp 821 89
all 822
imp 823 89
= 17 8
imp 825 89
imp 824 826
imp 827 89
imp 828 89
imp 690 829
imp 830 89
imp 831 89
all 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 551 837
all 838
all 839
all 840
all 841
all 842
imp 843 843
= 233 218
imp 845 89
all 846
imp 847 89
+ 223 112
= 17 849
imp 850 89
all 851
imp 852 89
imp 853 89
imp 848 854
imp 855 89
= 7 0
imp 857 89
all 858
imp 859 89
* 252 289
s 861
= 169 862
imp 863 89
all 864
imp 865 89
* 1 862
+ 867 17
= 272 868
imp 869 89
all 870
imp 871 89
imp 872 89
imp 866 873
imp 874 89
s 697
+ 876 1
= 877 251
imp 878 89
all 879
imp 880 89
imp 881 191
= 297 697
imp 883 89
all 884
imp 885 89
= 303 279
v n17
= 169 888
imp 889 89
all 890
imp 891 89
imp 892 359
all 893
all 894
s 596
* 896 5
s 897
= 363 898
imp 899 89
all 900
imp 901 89
* 1 898
+ 903 251
= 17 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 902 909
imp 910 89
imp 911 89
imp 895 912
imp 913 89
imp 914 89
imp 319 915
imp 916 89
imp 917 89
all 918
imp 919 89
imp 920 89
all 921
imp 922 89
imp 923 473
imp 924 89
imp 925 89
imp 887 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 937 89
all 938
imp 939 89
imp 886 940
imp 941 89
imp 882 942
imp 943 89
imp 944 496
imp 945 89
imp 946 89
imp 875 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 955 526
imp 956 89
imp 957 89
imp 271 958
imp 959 89
imp 960 89
all 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 860 966
all 967
imp 968 89
imp 856 969
imp 970 89
imp 971 89
imp 231 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 977 89
all 978
imp 979 89
imp 980 191
all 981
all 982
all 983
all 984
imp 985 985
= 127 59
imp 987 89
imp 813 988
imp 989 89
imp 990 89
imp 706 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 89
all 997
imp 998 89
* 234 436
s 1000
= 169 1001
imp 1002 89
all 1003
imp 1004 89
* 1 1001
+ 1006 17
= 564 1007
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
imp 1005 1012
imp 1013 89
= 363 127
imp 1015 89
all 1016
imp 1017 89
imp 1018 191
= 128 251
imp 1020 89
all 1021
imp 1022 89
+ 564 112
= 1024 302
= 363 403
imp 1026 89
all 1027
imp 1028 89
+ 408 251
= 17 1030
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
imp 1029 1035
imp 1036 89
imp 1037 89
imp 399 1038
imp 1039 89
imp 1040 89
imp 319 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
= 169 279
imp 1050 89
all 1051
imp 1052 89
imp 1053 359
all 1054
all 1055
* 290 5
s 1057
= 400 1058
imp 1059 89
all 1060
imp 1061 89
* 1 1058
+ 1063 127
= 17 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1062 1069
imp 1070 89
imp 1071 89
imp 1056 1072
imp 1073 89
imp 1074 89
imp 319 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
imp 1083 470
imp 1084 89
imp 1085 89
imp 1049 1086
imp 1087 89
imp 1088 89
imp 1025 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
imp 1023 1103
imp 1104 89
imp 1019 1105
imp 1106 89
= 17 64
imp 1107 1108
imp 1014 1109
imp 999 1110
all 1111
all 1112
all 1113
all 1114
all 1115
all 1116
all 1117
imp 1118 1118
= 169 0
imp 1120 89
all 1121
imp 1122 89
imp 1123 359
all 1124
all 1125
imp 319 89
imp 1126 1127
imp 1128 89
imp 1129 89
imp 319 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
= 216 6
imp 1139 89
all 1140
imp 1141 89
all 1142
= 216 17
imp 1144 89
all 1145
imp 1146 89
= 216 5
imp 1148 89
all 1149
imp 1150 89
= 216 69
imp 1152 89
all 1153
imp 1154 89
imp 1151 1155
imp 1147 1156
all 1157
all 1158
* 112 1
= 1160 17
imp 1161 89
all 1162
imp 1163 89
= 1160 69
imp 1165 89
all 1166
imp 1167 89
imp 1164 1168
all 1169
all 1170
all 1171
imp 173 108
all 1173
all 1174
= 25 69
imp 1176 89
all 1177
imp 1178 89
imp 1151 1179
all 1180
all 1181
= 8 112
imp 1183 89
all 1184
imp 1185 89
= 59 17
imp 1187 89
all 1188
imp 1189 89
imp 1186 1190
imp 1151 1191
all 1192
imp 121 89
imp 1193 1194
imp 1195 89
imp 1196 89
imp 1151 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
all 1202
all 1203
= 7 232
imp 1205 89
all 1206
imp 1207 89
* 232 1
+ 1209 5
= 1210 17
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
imp 1208 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
all 1220
all 1221
* 326 1
+ 1223 5
= 1224 127
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 330 1229
imp 1230 89
imp 1231 339
all 1232
all 1233
all 1234
all 1235
imp 339 89
all 1237
imp 1238 89
all 1239
all 1240
all 1241
imp 1151 197
all 1243
* 5 5
* 5 1245
s 1246
= 58 1247
imp 1248 89
all 1249
imp 1250 89
imp 1151 1251
all 1252
* 112 17
* 1254 59
* 148 70
= 1255 1256
all 1257
all 1258
all 1259
all 1260
= 216 127
imp 1262 89
all 1263
imp 1264 89
= 8 127
imp 1266 89
all 1267
imp 1268 89
= 59 251
imp 1270 89
all 1271
imp 1272 89
imp 1269 1273
imp 1151 1274
all 1275
= 25 112
imp 1277 89
all 1278
imp 1279 89
= 7 17
imp 1281 89
all 1282
imp 1283 89
* 168 251
s 1285
* 1286 5
* 232 251
s 1288
* 1289 1
s 1290
= 1287 1291
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1284 1298
imp 1280 1299
imp 1276 1300
imp 1265 1301
all 1302
all 1303
all 1304
all 1305
s 70
* 5 1307
+ 1308 1
* 17 1309
s 1310
s 69
* 1312 1307
= 1311 1313
all 1314
all 1315
all 1316
= 59 112
imp 1318 89
all 1319
imp 1320 89
imp 204 1321
imp 1151 1322
all 1323
= 7 112
imp 1325 89
all 1326
imp 1327 89
* 6 127
s 1329
* 1330 1
* 258 17
s 1332
= 1331 1333
imp 1334 89
all 1335
imp 1336 89
imp 1328 1337
all 1338
imp 1339 89
all 1340
imp 1341 89
imp 1324 1342
imp 1147 1343
all 1344
all 1345
s 1209
+ 1254 5
* 1347 1348
+ 17 1349
* 1 1348
+ 1351 17
* 1352 232
+ 1353 5
= 1350 1354
all 1355
all 1356
all 1357
all 1358
* 258 1
= 1360 5
imp 1361 89
all 1362
imp 1363 89
+ 251 5
= 1365 264
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
imp 262 1370
imp 1371 89
imp 1364 1372
imp 271 1373
all 1374
all 1375
all 1376
all 1377
all 1378
= 216 112
imp 1380 89
all 1381
imp 1382 89
= 59 127
imp 1384 89
all 1385
imp 1386 89
imp 1186 1387
imp 1151 1388
all 1389
= 5 264
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
imp 262 1395
imp 1396 89
= 169 251
imp 1398 89
all 1399
imp 1400 89
* 168 436
s 1402
= 7 1403
imp 1404 89
all 1405
imp 1406 89
* 1 1403
+ 1408 5
= 564 1409
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
imp 1407 1414
imp 1415 89
= 112 1409
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
imp 1407 1421
imp 1422 89
imp 1416 1423
imp 1401 1424
all 1425
all 1426
imp 1427 89
imp 1397 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 1186 1433
imp 1390 1434
imp 1383 1435
all 1436
all 1437
all 1438
all 1439
imp 339 1269
all 1441
all 1442
all 1443
all 1444
imp 200 1284
all 1446
all 1447
= 400 252
imp 1449 89
all 1450
imp 1451 89
* 234 5
+ 1453 112
= 1454 251
* 234 1
+ 1456 17
= 1457 251
imp 1458 204
imp 1455 1459
imp 1452 1460
all 1461
all 1462
all 1463
all 1464
all 1465
all 1466
= 169 232
imp 1468 89
all 1469
imp 1470 89
+ 1209 17
= 1472 127
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
imp 1471 1477
imp 1478 89
= 1210 127
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
imp 1208 1484
imp 1485 89
imp 1486 104
imp 1479 1487
all 1488
all 1489
all 1490
all 1491
imp 339 1231
all 1493
all 1494
all 1495
all 1496
= 7 258
imp 1498 89
all 1499
imp 1500 89
+ 263 5
= 251 1502
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
imp 1501 1507
imp 1508 89
imp 1509 104
imp 271 1510
all 1511
all 1512
all 1513
all 1514
all 1515
= 128 5
imp 1517 89
all 1518
imp 1519 89
* 168 127
s 1521
= 7 1522
imp 1523 89
all 1524
imp 1525 89
* 1 1522
+ 1527 5
= 112 1528
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
imp 1526 1533
imp 1534 89
imp 1416 1535
imp 1401 1536
all 1537
all 1538
imp 1539 89
all 1540
imp 1541 89
imp 1520 1542
imp 1193 1543
imp 1151 1544
all 1545
all 1546
all 1547
all 1548
s 1453
= 233 1550
imp 1551 89
all 1552
imp 1553 89
* 1 1550
+ 1555 112
= 17 1556
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 1554 1561
imp 1562 89
= 169 436
imp 1564 89
all 1565
imp 1566 89
* 168 564
s 1568
= 7 1569
imp 1570 89
all 1571
imp 1572 89
* 1 1569
+ 1574 5
= 302 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
imp 1573 1580
imp 1581 89
imp 1582 339
imp 1567 1583
all 1584
all 1585
imp 1586 89
imp 1563 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
all 1595
all 1596
all 1597
all 1598
* 168 302
s 1600
= 7 1601
imp 1602 89
all 1603
imp 1604 89
* 1 1601
+ 1606 5
= 697 1607
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
imp 1605 1612
imp 1613 89
imp 1614 1416
imp 1401 1615
all 1616
all 1617
= 169 112
imp 1619 89
all 1620
imp 1621 89
= 251 1528
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 1526 1627
imp 1628 89
imp 1629 1416
imp 1622 1630
imp 1618 1631
all 1632
all 1633
all 1634
all 1635
all 1636
all 1637
all 1638
imp 1567 359
all 1640
all 1641
imp 1563 89
imp 1642 1643
imp 1644 89
imp 1645 89
imp 319 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
= 169 437
imp 1655 89
all 1656
imp 1657 89
imp 1658 359
all 1659
all 1660
* 234 112
s 1662
+ 1663 1
= 1664 237
imp 1665 89
all 1666
imp 1667 89
+ 242 1662
= 17 1669
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
imp 1668 1674
imp 1675 89
imp 1676 89
imp 1661 1677
imp 1678 89
imp 1679 89
imp 319 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1654 1688
all 1689
all 1690
imp 1654 89
all 1692
imp 1693 89
all 1694
+ 251 112
= 1696 436
= 169 272
imp 1698 89
all 1699
imp 1700 89
imp 1701 359
all 1702
all 1703
* 876 5
s 1705
= 363 1706
imp 1707 89
all 1708
imp 1709 89
* 1 1706
+ 1711 251
= 17 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1710 1717
imp 1718 89
imp 1719 89
imp 1704 1720
imp 1721 89
imp 1722 89
imp 319 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
= 169 289
imp 1732 89
all 1733
imp 1734 89
imp 1735 359
all 1736
all 1737
s 302
* 1739 5
s 1740
= 400 1741
imp 1742 89
all 1743
imp 1744 89
* 1 1741
+ 1746 127
= 17 1747
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
imp 1745 1752
imp 1753 89
imp 1754 89
imp 1738 1755
imp 1756 89
imp 1757 89
imp 319 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
= 127 0
imp 712 1767
* 59 302
= 1769 17
imp 1770 89
imp 464 1771
imp 1772 89
imp 1773 89
imp 789 1774
imp 1775 89
imp 1776 89
imp 755 1777
imp 1778 89
imp 1779 89
imp 720 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 718 1794
imp 1795 89
imp 1768 1796
imp 1797 89
imp 466 1798
imp 464 1799
imp 1766 1800
imp 1731 1801
imp 1697 1802
all 1803
all 1804
all 1805
all 1806
all 1807
all 1808
all 1809
= 51 0
imp 860 1811
+ 0 112
= 1813 127
= 169 697
imp 1815 89
all 1816
imp 1817 89
imp 1818 359
all 1819
all 1820
* 707 5
s 1822
= 363 1823
imp 1824 89
all 1825
imp 1826 89
* 1 1823
+ 1828 251
= 17 1829
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
imp 1827 1834
imp 1835 89
imp 1836 89
imp 1821 1837
imp 1838 89
imp 1839 89
imp 319 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
= 400 218
imp 1849 89
all 1850
imp 1851 89
+ 223 127
= 17 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1852 1858
imp 1859 89
imp 1860 89
imp 1126 1861
imp 1862 89
imp 1863 89
imp 319 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
* 59 51
= 1873 17
imp 1874 89
imp 464 1875
imp 1876 89
imp 1877 89
imp 1872 1878
imp 1879 89
imp 1880 89
imp 1848 1881
imp 1882 89
imp 1883 89
imp 1814 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 97 1898
imp 1899 89
imp 1812 1900
imp 1901 89
all 1902
* 252 279
s 1904
= 169 1905
imp 1906 89
all 1907
imp 1908 89
* 1 1905
+ 1910 17
= 304 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1909 1916
imp 1917 89
= 307 251
imp 1919 89
all 1920
imp 1921 89
imp 1922 191
= 297 51
imp 1924 89
all 1925
imp 1926 89
= 303 51
= 169 51
imp 1929 89
all 1930
imp 1931 89
imp 1932 359
all 1933
all 1934
* 306 5
s 1936
= 363 1937
imp 1938 89
all 1939
imp 1940 89
* 1 1937
+ 1942 251
= 17 1943
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 1941 1948
imp 1949 89
imp 1950 89
imp 1935 1951
imp 1952 89
imp 1953 89
imp 319 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 473
imp 1963 89
imp 1964 89
imp 1928 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1927 1979
imp 1980 89
imp 1923 1981
imp 1982 89
imp 1983 496
imp 1984 89
imp 1985 89
imp 1918 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 526
imp 1995 89
imp 1996 89
imp 271 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 860 2005
all 2006
imp 2007 89
imp 1860 2008
imp 2009 89
imp 2010 89
imp 231 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
* 51 564
s 2020
= 169 2021
imp 2022 89
all 2023
imp 2024 89
* 1 2021
+ 2026 17
= 302 2027
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
imp 2025 2032
imp 2033 89
= 307 0
imp 2035 89
all 2036
imp 2037 89
imp 2038 191
= 2 51
imp 2040 89
all 2041
imp 2042 89
= 1813 51
imp 1872 470
imp 2045 89
imp 2046 89
imp 1962 2047
imp 2048 89
imp 2049 89
imp 2044 2050
imp 2051 89
imp 2052 89
all 2053
imp 2054 89
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2043 2064
imp 2065 89
imp 2039 2066
imp 2067 89
imp 2068 496
imp 2069 89
imp 2070 89
imp 2034 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 826
imp 2080 89
imp 2081 89
imp 2019 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
all 2088
= 233 1937
imp 2090 89
all 2091
imp 2092 89
+ 1942 112
= 17 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 2093 2099
imp 2100 89
= 7 51
imp 2102 89
all 2103
imp 2104 89
imp 875 1986
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 526
imp 2114 89
imp 2115 89
imp 271 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2105 2124
all 2125
imp 2126 89
imp 2101 2127
imp 2128 89
imp 2129 89
imp 231 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 288 1986
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 526
imp 2147 89
imp 2148 89
imp 271 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2105 2157
all 2158
imp 2159 89
imp 2101 2160
imp 2161 89
imp 2162 89
imp 231 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 584 1986
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 526
imp 2180 89
imp 2181 89
imp 271 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 860 2190
all 2191
imp 2192 89
imp 1860 2193
imp 2194 89
imp 2195 89
imp 231 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
* 51 302
s 2205
= 169 2206
imp 2207 89
all 2208
imp 2209 89
* 1 2206
+ 2211 17
= 697 2212
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
imp 2210 2217
imp 2218 89
imp 2219 2071
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2227 826
imp 2228 89
imp 2229 89
imp 2204 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2171 2238
imp 256 2005
all 2240
imp 2241 89
imp 250 2242
imp 2243 89
imp 2244 89
imp 231 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
* 252 575
s 2254
= 169 2255
imp 2256 89
all 2257
imp 2258 89
* 1 2255
+ 2260 17
= 596 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 2259 2266
imp 2267 89
imp 2268 1986
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 526
imp 2277 89
imp 2278 89
imp 271 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 568 2287
all 2288
imp 2289 89
imp 563 2290
imp 2291 89
imp 2292 89
imp 231 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
* 437 697
s 2302
= 169 2303
imp 2304 89
all 2305
imp 2306 89
* 1 2303
+ 2308 17
= 289 2309
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 2307 2314
imp 2315 89
= 307 436
imp 2317 89
all 2318
imp 2319 89
imp 2320 191
= 714 51
imp 2322 89
all 2323
imp 2324 89
= 719 51
imp 1962 792
imp 2327 89
imp 2328 89
imp 2326 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2325 2343
imp 2344 89
imp 2321 2345
imp 2346 89
imp 2347 496
imp 2348 89
imp 2349 89
imp 2316 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 826
imp 2359 89
imp 2360 89
imp 2301 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2253 2369
all 2370
imp 584 499
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 526
imp 2380 89
imp 2381 89
imp 271 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 256 2390
all 2391
imp 2392 89
imp 250 2393
imp 2394 89
imp 2395 89
imp 231 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
* 252 596
s 2405
= 169 2406
imp 2407 89
all 2408
imp 2409 89
* 1 2406
+ 2411 17
= 364 2412
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
imp 2410 2417
imp 2418 89
imp 2419 657
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 526
imp 2428 89
imp 2429 89
imp 271 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 568 2438
all 2439
imp 2440 89
imp 563 2441
imp 2442 89
imp 2443 89
imp 231 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
* 437 289
s 2453
= 169 2454
imp 2455 89
all 2456
imp 2457 89
* 1 2454
+ 2459 17
= 272 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2458 2465
imp 2466 89
imp 2467 816
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 826
imp 2476 89
imp 2477 89
imp 2452 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2404 2486
all 2487
all 2488
= 596 281
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
imp 278 2494
imp 2495 89
imp 2496 499
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 526
imp 2505 89
imp 2506 89
imp 271 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 256 2515
all 2516
imp 2517 89
imp 250 2518
imp 2519 89
imp 2520 89
imp 231 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
= 888 577
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
imp 574 2534
imp 2535 89
imp 2536 657
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 526
imp 2545 89
imp 2546 89
imp 271 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 568 2555
all 2556
imp 2557 89
imp 563 2558
imp 2559 89
imp 2560 89
imp 231 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
= 279 699
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
imp 696 2574
imp 2575 89
imp 2576 816
imp 2577 89
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 826
imp 2585 89
imp 2586 89
imp 2569 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2529 2595
all 2596
all 2597
all 2598
hyp
mp 843 2600 2600
spec 842 112 2601
spec 2599 17 2602
spec 2489 51 2603
spec 2371 0 2604
spec 2239 1 2605
mp 2138 2606 2600
* 51 17
+ 0 2608
= 5 2609
* 51 112
+ 0 2611
= 17 2612
= 112 1
* 51 127
+ 0 2615
= 13 2616
= 1 17
imp 856 2193
imp 2619 89
imp 2620 89
imp 231 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 191
imp 2268 947
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 526
imp 2639 89
imp 2640 89
imp 271 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 860 2649
all 2650
imp 2651 89
imp 856 2652
imp 2653 89
imp 2654 89
imp 231 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 191
all 2664
= 364 868
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 866 2670
imp 2671 89
imp 2672 947
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 526
imp 2681 89
imp 2682 89
imp 271 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 860 2691
all 2692
imp 2693 89
imp 856 2694
imp 2695 89
imp 2696 89
imp 231 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 191
all 2706
all 2707
mp 985 2600 2600
spec 984 251 2709
spec 2708 127 2710
spec 2665 51 2711
spec 2630 5 2712
mp 2019 2713 2600
refl 5
law 2715
subst 2618 5 0 2714 2716
= 2 2616
= 1 5
imp 2038 1811
imp 1962 1881
imp 2721 89
imp 2722 89
imp 2044 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2043 2737
imp 2738 89
imp 2720 2739
imp 2740 89
* 51 251
s 2742
= 400 2743
imp 2744 89
all 2745
imp 2746 89
* 1 2743
+ 2748 127
= 436 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
imp 2747 2754
imp 2755 89
= 112 59
imp 2757 89
imp 2068 2758
imp 2759 89
imp 2760 89
imp 2219 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
* 51 436
s 2770
= 363 2771
imp 2772 89
all 2773
imp 2774 89
* 1 2771
+ 2776 251
= 564 2777
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
imp 2775 2782
imp 2783 89
* 1 127
= 5 2785
imp 2068 2786
imp 2784 2787
imp 2769 2788
* 51 697
s 2790
= 169 2791
imp 2792 89
all 2793
imp 2794 89
* 1 2791
+ 2796 17
= 289 2797
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
imp 2795 2802
imp 2803 89
imp 2068 988
imp 2805 89
imp 2806 89
imp 2804 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 2068 1108
imp 2034 2816
imp 2815 2817
all 2818
* 51 289
s 2820
= 169 2821
imp 2822 89
all 2823
imp 2824 89
* 1 2821
+ 2826 17
= 272 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 2825 2832
imp 2833 89
imp 2834 2807
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2219 2816
imp 2842 2843
all 2844
all 2845
* 437 272
s 2847
= 169 2848
imp 2849 89
all 2850
imp 2851 89
* 1 2848
+ 2853 17
= 279 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 2852 2859
imp 2860 89
imp 2347 988
imp 2862 89
imp 2863 89
imp 2861 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
* 234 697
s 2873
= 169 2874
imp 2875 89
all 2876
imp 2877 89
* 1 2874
+ 2879 17
= 289 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 2878 2885
imp 2886 89
= 307 127
imp 2888 89
all 2889
imp 2890 89
imp 2891 191
= 128 51
imp 2893 89
all 2894
imp 2895 89
= 1024 51
imp 1962 1086
imp 2898 89
imp 2899 89
imp 2897 2900
imp 2901 89
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2896 2914
imp 2915 89
imp 2892 2916
imp 2917 89
imp 2918 1108
imp 2887 2919
imp 2872 2920
all 2921
all 2922
all 2923
* 437 279
s 2925
= 169 2926
imp 2927 89
all 2928
imp 2929 89
* 1 2926
+ 2931 17
= 304 2932
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 2930 2937
imp 2938 89
imp 2939 991
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
* 234 289
s 2948
= 169 2949
imp 2950 89
all 2951
imp 2952 89
* 1 2949
+ 2954 17
= 272 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2953 2960
imp 2961 89
imp 2962 1109
imp 2947 2963
all 2964
all 2965
all 2966
all 2967
= 575 699
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 696 2973
imp 2974 89
imp 2975 991
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
= 279 1007
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
imp 1005 2988
imp 2989 89
imp 2990 1109
imp 2983 2991
all 2992
all 2993
all 2994
all 2995
all 2996
mp 1118 2600 2600
spec 1117 251 2998
spec 2997 127 2999
spec 2968 51 3000
spec 2924 0 3001
spec 2846 1 3002
spec 2819 112 3003
spec 2789 51 3004
mp 2079 3005 2600
mp 2756 3006 2600
spec 1902 51 2600
mp 2741 3007 3008
refl 1
law 3010
subst 2719 1 2611 3009 3011
refl 2612
law 3013
subst 2718 2611 1 3012 3014
subst 2617 0 5 2717 3015
subst 2614 8 2612 3016 2600
intro 3017
mp 825 2600 2600
intro 3019
intro 3020
mp 2080 2600 3021
intro 3022
dne 3023
mp 825 3018 3024
intro 3025
mp 2079 2600 2600
intro 3027
intro 3028
mp 2080 2600 3029
intro 3030
dne 3031
mp 2079 3026 3032
intro 3033
mp 2081 2600 2600
intro 3035
intro 3036
mp 2083 2600 3037
intro 3038
dne 3039
mp 2081 3034 3040
intro 3041
mp 2019 2600 2600
intro 3043
intro 3044
mp 2083 2600 3045
intro 3046
dne 3047
mp 2019 3042 3048
intro 3049
mp 2084 3050 2600
mp 2613 2600 3051
intro 3052
gen 3053
mp 2086 2600 3054
intro 3055
dne 3056
mp 2610 2600 3057
intro 3058
gen 3059
mp 2089 2607 3060
intro 3061
dne 3062
intro 3063
intro 3064
gen 3065
gen 3066
gen 3067
gen 3068
intro 3069
intro 3070
intro 3071
intro 3072
spec 1694 1 2600
imp 1123 1811
= 2 17
imp 3076 89
all 3077
imp 3078 89
= 1813 251
= 363 1741
imp 3081 89
all 3082
imp 3083 89
+ 1746 251
= 17 3085
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 3084 3090
imp 3091 89
imp 3092 89
imp 1738 3093
imp 3094 89
imp 3095 89
imp 319 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 3104 1881
imp 3105 89
imp 3106 89
imp 3080 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3079 3121
imp 3122 89
imp 3075 3123
imp 3124 89
* 55 51
= 3126 1
+ 0 5
= 3128 5
+ 0 17
= 3130 17
= 169 564
imp 3132 89
all 3133
imp 3134 89
imp 3135 359
all 3136
all 3137
* 252 5
s 3139
= 400 3140
imp 3141 89
all 3142
imp 3143 89
* 1 3140
+ 3145 127
= 17 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 3144 3151
imp 3152 89
imp 3153 89
imp 3138 3154
imp 3155 89
imp 3156 89
imp 319 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
= 233 3140
imp 3166 89
all 3167
imp 3168 89
+ 3145 112
= 17 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
imp 3169 3175
imp 3176 89
imp 3177 89
imp 3138 3178
imp 3179 89
imp 3180 89
imp 319 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
= 3126 5
= 233 0
imp 3191 89
all 3192
imp 3193 89
imp 3194 1811
= 2 112
imp 3196 89
all 3197
imp 3198 89
= 1813 436
imp 1731 1881
imp 3201 89
imp 3202 89
imp 3200 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3199 3217
imp 3218 89
imp 3195 3219
imp 3220 89
imp 3190 3221
imp 3189 3222
imp 1138 3223
imp 3165 3224
imp 3131 3225
= 1813 112
= 363 439
imp 3228 89
all 3229
imp 3230 89
+ 444 251
= 17 3232
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
imp 3231 3237
imp 3238 89
imp 3239 89
imp 435 3240
imp 3241 89
imp 3242 89
imp 319 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
= 400 0
imp 3252 89
all 3253
imp 3254 89
imp 3255 1811
= 2 127
imp 3257 89
all 3258
imp 3259 89
= 1813 564
= 363 1058
imp 3262 89
all 3263
imp 3264 89
+ 1063 251
= 17 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3265 3271
imp 3272 89
imp 3273 89
imp 1056 3274
imp 3275 89
imp 3276 89
imp 319 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3285 1881
imp 3286 89
imp 3287 89
imp 3261 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3260 3302
imp 3303 89
imp 3256 3304
imp 3305 89
imp 1874 3306
imp 464 3307
imp 1872 3308
imp 3251 3309
imp 3227 3310
all 3311
+ 0 127
= 3313 127
= 233 1823
imp 3315 89
all 3316
imp 3317 89
+ 1828 112
= 17 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 3318 3324
imp 3325 89
imp 3326 89
imp 1821 3327
imp 3328 89
imp 3329 89
imp 319 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
= 363 0
imp 3339 89
all 3340
imp 3341 89
imp 3342 1811
= 2 251
imp 3344 89
all 3345
imp 3346 89
= 1813 302
imp 1049 1881
imp 3349 89
imp 3350 89
imp 3348 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3347 3365
imp 3366 89
imp 3343 3367
imp 3368 89
imp 1874 3369
imp 3338 3370
imp 1872 3371
imp 1848 3372
imp 3314 3373
all 3374
all 3375
+ 437 1
= 3377 0
imp 3378 89
all 3379
imp 3380 89
imp 3381 1811
= 2 436
imp 3383 89
all 3384
imp 3385 89
= 1813 697
= 363 764
imp 3388 89
all 3389
imp 3390 89
+ 769 251
= 17 3392
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
imp 3391 3397
imp 3398 89
imp 3399 89
imp 762 3400
imp 3401 89
imp 3402 89
imp 319 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3411 1881
imp 3412 89
imp 3413 89
imp 3387 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3386 3428
imp 3429 89
imp 3382 3430
imp 3431 89
imp 1874 3432
imp 464 3433
imp 1872 3434
imp 3104 3435
imp 3080 3436
all 3437
all 3438
all 3439
= 708 0
imp 3441 89
all 3442
imp 3443 89
imp 3444 1767
= 2 564
imp 3446 89
all 3447
imp 3448 89
= 1813 289
imp 1872 1774
imp 3451 89
imp 3452 89
imp 755 3453
imp 3454 89
imp 3455 89
imp 3450 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3449 3470
imp 3471 89
imp 3445 3472
imp 3473 89
imp 466 3474
imp 464 3475
imp 1872 3476
imp 1731 3477
imp 3200 3478
all 3479
all 3480
all 3481
all 3482
= 1696 564
+ 1739 1
= 3485 436
imp 3486 89
all 3487
imp 3488 89
imp 3489 1767
= 714 302
imp 3491 89
all 3492
imp 3493 89
= 719 272
= 169 364
imp 3496 89
all 3497
imp 3498 89
imp 3499 359
all 3500
all 3501
s 575
* 3503 5
s 3504
= 363 3505
imp 3506 89
all 3507
imp 3508 89
* 1 3505
+ 3510 251
= 17 3511
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 3509 3516
imp 3517 89
imp 3518 89
imp 3502 3519
imp 3520 89
imp 3521 89
imp 319 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 1777
imp 3531 89
imp 3532 89
imp 3495 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3494 3547
imp 3548 89
imp 3490 3549
imp 3550 89
imp 466 3551
imp 464 3552
imp 1766 3553
imp 3285 3554
imp 3484 3555
all 3556
all 3557
all 3558
all 3559
all 3560
spec 1809 5 2600
spec 3561 0 3562
spec 3483 51 3563
spec 3440 5 3564
spec 3376 1 3565
spec 3312 51 3566
spec 3226 1 3567
spec 3 5 2600
mp 3129 3568 3569
mp 1654 3570 2600
mp 1138 3571 2600
mp 1654 3572 2600
* 217 51
= 3574 1
spec 53 1 2600
= 3574 52
spec 56 1 2600
refl 3126
law 3579
subst 3577 55 1 3578 3580
subst 3575 52 1 3576 3581
mp 3127 3573 3582
mp 3125 2600 3583
intro 3584
gen 3585
mp 1693 3074 3586
intro 3587
dne 3588
gen 3589
mp 1903 3073 3590
intro 3591
= 708 564
imp 3593 89
all 3594
imp 3595 89
spec 181 436 2600
= 3485 564
imp 3598 89
all 3599
imp 3600 89
+ 564 1
= 3602 5
imp 3603 89
all 3604
imp 3605 89
= 3485 5
imp 3607 89
all 3608
imp 3609 89
imp 3606 3610
imp 3601 3611
= 877 17
imp 3613 89
all 3614
imp 3615 89
= 877 5
imp 3617 89
all 3618
imp 3619 89
imp 108 3620
imp 3616 3621
all 3622
spec 125 437 2600
spec 3623 251 3624
spec 3612 436 3625
mp 712 3626 2600
spec 716 112 2600
mp 1697 3628 2600
intro 3629
mp 718 3627 3630
mp 3596 3597 3631
intro 3632
dne 3633
intro 3634
mp 1768 2600 3635
+ 302 436
= 3637 697
= 233 1706
imp 3639 89
all 3640
imp 3641 89
+ 1711 112
= 17 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
imp 3642 3648
imp 3649 89
imp 3650 89
imp 1704 3651
imp 3652 89
imp 3653 89
imp 319 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
* 59 564
= 3663 17
imp 3664 89
imp 3662 3665
imp 3666 89
imp 3667 89
imp 428 3668
imp 3669 89
imp 3670 89
imp 3411 3671
imp 3672 89
imp 3673 89
imp 3638 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
spec 1792 112 2600
+ 564 251
= 3687 302
= 708 403
imp 3689 89
all 3690
imp 3691 89
+ 408 564
= 17 3693
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
imp 3692 3698
imp 3699 89
imp 3700 89
imp 399 3701
imp 3702 89
imp 3703 89
imp 319 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
= 233 1741
imp 3713 89
all 3714
imp 3715 89
+ 1746 112
= 17 3717
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
imp 3716 3722
imp 3723 89
imp 3724 89
imp 1738 3725
imp 3726 89
imp 3727 89
imp 319 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
* 59 436
= 3737 127
imp 3738 89
imp 3736 3739
imp 3740 89
imp 3741 89
imp 1083 3742
imp 3743 89
imp 3744 89
imp 3712 3745
imp 3746 89
imp 3747 89
imp 3688 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
spec 3683 17 2600
+ 436 127
= 3758 564
= 3377 1058
imp 3760 89
all 3761
imp 3762 89
+ 1063 436
= 17 3764
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
imp 3763 3769
imp 3770 89
imp 3771 89
imp 1056 3772
imp 3773 89
imp 3774 89
imp 319 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
* 70 251
= 3784 112
imp 3785 89
imp 3338 3786
imp 3787 89
imp 3788 89
imp 1731 3789
imp 3790 89
imp 3791 89
imp 3783 3792
imp 3793 89
imp 3794 89
imp 3759 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
spec 3754 5 2600
imp 1766 470
imp 3802 89
imp 3803 89
imp 1731 3804
imp 3805 89
imp 3806 89
imp 1697 3807
imp 3808 89
spec 3798 1 2600
mp 1697 2600 2600
mp 1731 2600 2600
mp 1766 2600 2600
mp 464 2600 2600
mp 466 3814 2600
intro 3815
mp 469 3813 3816
intro 3817
mp 3803 3812 3818
intro 3819
mp 3806 3811 3820
intro 3821
mp 3809 3810 3822
intro 3823
mp 3800 3801 3824
intro 3825
mp 3756 3757 3826
intro 3827
mp 3685 3686 3828
intro 3829
intro 3830
mp 1795 3636 3831
intro 3832
intro 3833
intro 3834
intro 3835
intro 3836
intro 3837
gen 3838
gen 3839
gen 3840
gen 3841
gen 3842
gen 3843
gen 3844
mp 1810 3592 3845
intro 3846
imp 250 89
imp 1661 3848
imp 3849 89
imp 3850 89
imp 319 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 1694 3862
all 3863
imp 856 89
imp 1126 3865
imp 3866 89
imp 3867 89
imp 319 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
ind 1694
spec 3877 51 2600
mp 1138 3881 2600
intro 3882
mp 3879 3880 3883
= 169 707
imp 3885 89
all 3886
imp 3887 89
imp 3888 359
all 3889
all 3890
s 252
* 3892 5
s 3893
= 233 3894
imp 3895 89
all 3896
imp 3897 89
* 1 3894
+ 3899 112
= 17 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 3898 3905
imp 3906 89
imp 3907 89
imp 3891 3908
imp 3909 89
imp 3910 89
imp 319 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
spec 3920 58 2600
* 252 112
s 3924
+ 3925 1
= 3926 3894
imp 3927 89
all 3928
imp 3929 89
+ 3899 3924
= 17 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 3930 3936
imp 3937 89
imp 3938 89
imp 3891 3939
imp 3940 89
imp 3941 89
imp 319 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3189 3950
spec 1690 5 2600
spec 3951 1 3952
mp 1654 3953 2600
mp 1688 3923 3954
intro 3955
mp 3922 2600 3956
intro 3957
gen 3958
mp 1693 2600 3959
intro 3960
dne 3961
intro 3962
gen 3963
mp 3864 3884 3964
mp 1695 3847 3965
intro 3966
* 252 127
s 3968
+ 3969 1
= 3970 3894
imp 3971 89
all 3972
imp 3973 89
+ 3899 3968
= 17 3975
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
imp 3974 3980
imp 3981 89
imp 3982 89
imp 3891 3983
imp 3984 89
imp 3985 89
imp 319 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
= 169 1739
imp 3995 89
all 3996
imp 3997 89
imp 3998 359
all 3999
all 4000
* 437 251
s 4002
+ 4003 1
s 437
* 4005 5
s 4006
= 4004 4007
imp 4008 89
all 4009
imp 4010 89
* 1 4007
+ 4012 4002
= 17 4013
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
imp 4011 4018
imp 4019 89
imp 4020 89
imp 4001 4021
imp 4022 89
imp 4023 89
imp 319 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
= 7 1286
imp 4033 89
all 4034
imp 4035 89
* 1 1286
+ 4037 5
= 436 4038
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
imp 4036 4043
imp 4044 89
imp 4045 339
imp 3998 4046
all 4047
all 4048
imp 4049 89
imp 4020 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
all 4056
s 707
* 4058 5
s 4059
= 233 4060
imp 4061 89
all 4062
imp 4063 89
* 1 4060
+ 4065 112
= 17 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 4064 4071
imp 4072 89
= 169 876
imp 4074 89
all 4075
imp 4076 89
imp 1416 339
imp 4077 4078
all 4079
all 4080
imp 4081 89
imp 4073 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
* 232 17
= 697 1575
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
imp 1573 4096
imp 4097 89
imp 4098 339
imp 1567 4099
all 4100
all 4101
imp 4102 89
imp 1563 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
all 4111
all 4112
spec 1598 5 2600
spec 4113 1 4114
spec 1596 232 4115
spec 4090 4091 4116
imp 4077 359
all 4118
all 4119
* 707 436
s 4121
+ 4122 1
= 4123 4060
imp 4124 89
all 4125
imp 4126 89
+ 4065 4121
= 17 4128
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
imp 4127 4133
imp 4134 89
imp 4135 89
imp 4120 4136
imp 4137 89
imp 4138 89
imp 319 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
= 169 290
imp 4148 89
all 4149
imp 4150 89
imp 4151 359
all 4152
all 4153
* 1739 564
s 4155
+ 4156 1
s 1739
* 4158 5
s 4159
= 4157 4160
imp 4161 89
all 4162
imp 4163 89
* 1 4160
+ 4165 4155
= 17 4166
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
imp 4164 4171
imp 4172 89
imp 4173 89
imp 4154 4174
imp 4175 89
imp 4176 89
imp 319 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
= 112 312
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
imp 311 4190
imp 4191 89
= 251 332
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
imp 330 4197
imp 4198 89
= 251 351
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
imp 349 4204
imp 4205 89
imp 4199 4206
imp 4077 4207
all 4208
all 4209
= 112 4128
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
imp 4127 4215
imp 4216 89
imp 4217 89
imp 4210 4218
imp 4219 89
imp 4220 89
imp 4192 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
spec 4183 5 2600
spec 4224 1 2600
s 2611
= 307 4229
imp 4230 89
all 4231
imp 4232 89
* 1 4229
+ 4234 51
= 127 4235
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
imp 4233 4240
imp 4241 89
= 216 437
imp 4243 89
all 4244
imp 4245 89
= 216 707
imp 4247 89
all 4248
imp 4249 89
s 2615
= 7 4251
imp 4252 89
all 4253
imp 4254 89
* 1 4251
+ 4256 5
= 251 4257
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
imp 4255 4262
imp 4263 89
s 2608
= 7 4265
imp 4266 89
all 4267
imp 4268 89
* 1 4265
+ 4270 5
= 112 4271
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 4269 4276
imp 4277 89
imp 4264 4278
imp 4250 4279
spec 4048 0 2600
spec 4280 51 4281
spec 1142 251 2600
mp 4246 4282 4283
mp 4242 4284 2600
mp 319 2600 4285
= 5 564
imp 4287 89
* 343 251
s 4289
= 342 4290
imp 4291 89
all 4292
imp 4293 89
* 1 4290
+ 4295 340
= 436 4296
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
imp 4294 4301
imp 4302 89
+ 343 1
= 4304 1739
imp 4305 89
all 4306
imp 4307 89
+ 510 1
= 4309 876
imp 4310 89
all 4311
imp 4312 89
* 510 436
s 4314
= 7 4315
imp 4316 89
all 4317
imp 4318 89
* 1 4315
+ 4320 5
= 564 4321
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
imp 4319 4326
imp 4327 89
= 7 512
imp 4329 89
all 4330
imp 4331 89
+ 517 5
= 251 4333
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
imp 4332 4338
imp 4339 89
imp 4328 4340
imp 4313 4341
imp 1582 4045
imp 4151 4343
all 4344
spec 4345 6 2600
spec 4342 58 4346
= 233 5
imp 4348 89
all 4349
imp 4350 89
= 4309 6
imp 4352 89
all 4353
imp 4354 89
imp 4351 4355
spec 175 6 2600
spec 4356 564 4357
mp 432 4358 2600
mp 4308 4347 4359
= 233 697
imp 4361 89
all 4362
imp 4363 89
* 232 436
s 4365
= 7 4366
imp 4367 89
all 4368
imp 4369 89
* 1 4366
+ 4371 5
= 564 4372
imp 4373 89
all 4374
imp 4375 89
imp 4376 89
imp 4370 4377
imp 4378 89
* 232 5
s 4380
+ 4381 1
= 4382 4315
imp 4383 89
all 4384
imp 4385 89
+ 4320 4380
= 564 4387
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
imp 4386 4392
imp 4393 89
imp 4379 4394
imp 4364 4395
* 343 564
s 4397
= 342 4398
imp 4399 89
all 4400
imp 4401 89
* 1 4398
+ 4403 340
= 302 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 4402 4409
imp 4410 89
imp 1582 4411
imp 1735 4412
all 4413
spec 4414 5 2600
spec 4396 1 4415
mp 432 4416 2600
all 4345
= 169 401
imp 4419 89
all 4420
imp 4421 89
imp 4422 1615
all 4423
all 4424
= 233 876
imp 4426 89
all 4427
imp 4428 89
imp 1509 4379
imp 4429 4430
imp 4425 4431
= 169 585
imp 4433 89
all 4434
imp 4435 89
* 168 697
s 4437
= 7 4438
imp 4439 89
all 4440
imp 4441 89
* 1 4438
+ 4443 5
= 289 4444
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
imp 4442 4449
imp 4450 89
imp 4451 1582
imp 4436 4452
all 4453
all 4454
imp 4045 1582
imp 4151 4456
imp 4455 4457
all 4458
* 168 289
s 4460
= 7 4461
imp 4462 89
all 4463
imp 4464 89
* 1 4461
+ 4466 5
= 272 4467
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
imp 4465 4472
imp 4473 89
imp 4474 1614
imp 1401 4475
all 4476
all 4477
imp 1416 1614
imp 1622 4479
imp 4478 4480
all 4481
all 4482
* 168 272
s 4484
= 7 4485
imp 4486 89
all 4487
imp 4488 89
* 1 4485
+ 4490 5
= 279 4491
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 4489 4496
imp 4497 89
= 289 1409
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 1407 4503
imp 4504 89
imp 4498 4505
imp 1401 4506
all 4507
all 4508
= 302 1528
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 1526 4514
imp 4515 89
imp 4516 4451
imp 1622 4517
imp 4509 4518
all 4519
all 4520
all 4521
* 168 279
s 4523
= 7 4524
imp 4525 89
all 4526
imp 4527 89
* 1 4524
+ 4529 5
= 304 4530
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
imp 4528 4535
imp 4536 89
imp 4537 1416
imp 1401 4538
all 4539
all 4540
imp 1629 4474
imp 1622 4542
imp 4541 4543
all 4544
all 4545
all 4546
all 4547
= 575 1607
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 1605 4553
imp 4554 89
imp 4555 1416
imp 1401 4556
all 4557
all 4558
= 279 1409
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 1407 4564
imp 4565 89
imp 1629 4566
imp 1622 4567
imp 4559 4568
all 4569
all 4570
all 4571
all 4572
all 4573
spec 1638 251 2600
spec 4574 127 4575
spec 4548 112 4576
spec 4522 17 4577
spec 4483 707 4578
spec 4459 5 4579
spec 4432 1 4580
mp 4418 4581 2600
mp 3998 4582 2600
mp 339 4583 2600
mp 4045 4417 4584
mp 4303 4360 4585
intro 4586
= 25 302
imp 4588 89
all 4589
imp 4590 89
= 17 1
imp 4592 89
imp 4593 4351
imp 121 4594
spec 210 5 2600
spec 4595 564 4596
= 233 6
imp 4598 89
all 4599
imp 4600 89
imp 4601 121
spec 1174 5 2600
spec 4602 564 4603
mp 3998 4604 2600
mp 4591 4597 4605
mp 4288 4606 2600
mp 432 4587 4607
mp 358 2600 4608
intro 4609
* 6 17
s 4611
+ 4612 1
s 6
* 4614 127
s 4615
= 4613 4616
imp 4617 89
all 4618
imp 4619 89
* 1 4616
+ 4621 4611
= 251 4622
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
imp 4620 4627
imp 4628 89
subst 2618 5 564 2600 2716
+ 1706 1
s 876
* 4632 127
s 4633
= 4631 4634
imp 4635 89
all 4636
imp 4637 89
* 1 4634
+ 4639 1705
= 251 4640
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 4638 4645
imp 4646 89
* 1739 112
s 4648
= 7 4649
imp 4650 89
all 4651
imp 4652 89
* 1 4649
+ 4654 5
= 127 4655
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
imp 4653 4660
imp 4661 89
= 708 4649
imp 4663 89
all 4664
imp 4665 89
+ 4654 564
= 127 4667
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
imp 4666 4672
imp 4673 89
* 876 127
s 4675
= 3485 4676
imp 4677 89
all 4678
imp 4679 89
* 1 4676
+ 4681 302
= 251 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 4680 4687
imp 4688 89
= 7 4676
imp 4690 89
all 4691
imp 4692 89
+ 4681 5
= 251 4694
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
imp 4693 4699
imp 4700 89
= 564 1
imp 4701 4702
imp 4689 4703
* 290 251
s 4705
= 169 4706
imp 4707 89
all 4708
imp 4709 89
* 1 4706
+ 4711 17
= 436 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4710 4717
imp 4718 89
= 7 4706
imp 4720 89
all 4721
imp 4722 89
+ 4711 5
= 436 4724
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
imp 4723 4729
imp 4730 89
imp 4731 104
imp 4719 4732
all 4733
= 169 4366
imp 4735 89
all 4736
imp 4737 89
+ 4371 17
= 564 4739
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
imp 4738 4744
imp 4745 89
imp 4379 104
imp 4746 4747
all 4748
all 4749
= 302 264
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 262 4755
imp 4756 89
= 302 1502
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
imp 1501 4762
imp 4763 89
imp 4764 104
imp 4757 4765
all 4766
all 4767
all 4768
spec 1515 112 2600
spec 4769 17 4770
spec 4750 564 4771
spec 4734 436 4772
spec 4704 1 4773
* 1739 251
s 4775
= 708 4776
imp 4777 89
all 4778
imp 4779 89
* 1 4776
+ 4781 564
= 436 4782
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
imp 4780 4787
imp 4788 89
= 3485 1739
imp 4790 89
all 4791
imp 4792 89
= 877 876
imp 4794 89
all 4795
imp 4796 89
* 876 436
s 4798
= 7 4799
imp 4800 89
all 4801
imp 4802 89
* 1 4799
+ 4804 5
= 564 4805
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 4803 4810
imp 4811 89
imp 4812 4701
imp 4797 4813
spec 4345 564 2600
spec 4814 436 4815
spec 92 707 2600
mp 4793 4816 4817
mp 4789 4818 2600
mp 4674 4774 4819
= 169 1330
imp 4821 89
all 4822
imp 4823 89
* 1 1330
+ 4825 17
= 251 4826
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 4824 4831
imp 4832 89
subst 4833 5 564 2600 2600
mp 4662 4820 4834
subst 4647 436 1 4835 2600
subst 4629 564 5 4630 4836
mp 358 2600 4837
intro 4838
mp 4288 4610 4839
intro 4840
dne 4841
intro 4842
intro 4843
gen 4844
gen 4845
mp 4001 2600 4846
mp 4020 4847 2600
intro 4848
mp 4023 4286 4849
intro 4850
mp 4026 4228 4851
intro 4852
mp 4226 4227 4853
intro 4854
intro 4855
mp 4049 2600 2600
intro 4857
intro 4858
mp 4051 2600 4859
intro 4860
dne 4861
mp 4049 4856 4862
intro 4863
mp 4020 2600 2600
intro 4865
intro 4866
mp 4051 2600 4867
intro 4868
dne 4869
mp 4020 4864 4870
intro 4871
mp 4052 4872 2600
mp 4185 2600 4873
intro 4874
gen 4875
mp 4054 2600 4876
intro 4877
dne 4878
mp 4147 2600 4879
intro 4880
gen 4881
mp 4057 4117 4882
intro 4883
dne 4884
intro 4885
mp 1563 2600 2600
intro 4887
intro 4888
mp 1644 2600 4889
intro 4890
dne 4891
mp 1563 4886 4892
intro 4893
mp 1642 2600 2600
intro 4895
intro 4896
mp 1644 2600 4897
intro 4898
dne 4899
mp 1642 4894 4900
intro 4901
mp 1645 2600 2600
intro 4903
intro 4904
mp 1647 2600 4905
intro 4906
dne 4907
mp 1645 4902 4908
intro 4909
mp 319 2600 2600
intro 4911
intro 4912
mp 1647 2600 4913
intro 4914
dne 4915
mp 319 4910 4916
intro 4917
mp 1648 4918 2600
mp 4032 2600 4919
intro 4920
gen 4921
mp 1650 2600 4922
intro 4923
dne 4924
mp 3994 2600 4925
intro 4926
gen 4927
mp 1653 2600 4928
intro 4929
dne 4930
intro 4931
gen 4932
gen 4933
mp 1691 3967 4934
intro 4935
* 232 564
s 4937
= 7 4938
imp 4939 89
all 4940
imp 4941 89
* 1 4938
+ 4943 5
= 302 4944
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
imp 4942 4949
imp 4950 89
imp 4951 89
all 4952
imp 1614 89
all 4954
imp 4955 89
= 289 332
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
imp 330 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
all 4966
spec 1241 436 2600
spec 4967 251 4968
spec 4956 5 4969
= 169 4938
imp 4971 89
all 4972
imp 4973 89
+ 4943 17
= 302 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 4974 4980
imp 4981 89
* 234 302
s 4983
= 7 4984
imp 4985 89
all 4986
imp 4987 89
* 1 4984
+ 4989 5
= 697 4990
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
imp 4988 4995
imp 4996 89
= 169 1289
imp 4998 89
all 4999
imp 5000 89
* 1 1289
+ 5002 17
= 436 5003
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
imp 5001 5008
imp 5009 89
= 7 1289
imp 5011 89
all 5012
imp 5013 89
+ 5002 5
= 436 5015
imp 5016 89
all 5017
imp 5018 89
imp 5019 89
imp 5014 5020
imp 5021 89
= 7 1001
imp 5023 89
all 5024
imp 5025 89
+ 1006 5
= 564 5027
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
imp 5026 5032
imp 5033 89
imp 5034 104
imp 1014 5035
* 252 564
s 5037
= 169 5038
imp 5039 89
all 5040
imp 5041 89
* 1 5038
+ 5043 17
= 302 5044
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
imp 5042 5049
imp 5050 89
= 7 5038
imp 5052 89
all 5053
imp 5054 89
+ 5043 5
= 302 5056
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
imp 5055 5061
imp 5062 89
imp 5063 104
imp 5051 5064
all 5065
* 232 302
s 5067
= 169 5068
imp 5069 89
all 5070
imp 5071 89
* 1 5068
+ 5073 17
= 697 5074
imp 5075 89
all 5076
imp 5077 89
imp 5078 89
imp 5072 5079
imp 5080 89
= 7 5068
imp 5082 89
all 5083
imp 5084 89
+ 5073 5
= 697 5086
imp 5087 89
all 5088
imp 5089 89
imp 5090 89
imp 5085 5091
imp 5092 89
imp 5093 104
imp 5081 5094
all 5095
all 5096
= 289 264
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
imp 262 5102
imp 5103 89
= 289 1502
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 1501 5109
imp 5110 89
imp 5111 104
imp 5104 5112
all 5113
all 5114
all 5115
spec 1515 251 2600
spec 5116 127 5117
spec 5097 17 5118
spec 5066 1 5119
spec 5036 5 5120
= 233 127
imp 5122 89
all 5123
imp 5124 89
= 400 251
imp 5126 89
all 5127
imp 5128 89
imp 4997 5034
imp 5129 5130
imp 1567 4452
all 5132
spec 5133 17 2600
spec 5131 1 5134
mp 5125 5135 2600
mp 4951 5136 2600
mp 5022 5121 5137
mp 5010 5138 2600
subst 4997 1 5 5139 2600
mp 4982 2600 5140
intro 5141
gen 5142
mp 4953 4970 5143
intro 5144
dne 5145
intro 5146
intro 5147
intro 5148
gen 5149
gen 5150
gen 5151
gen 5152
gen 5153
gen 5154
gen 5155
mp 1639 4936 5156
intro 5157
imp 1269 1190
imp 1151 5159
all 5160
+ 251 17
+ 5162 1
= 5163 5
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 5161 5168
imp 5169 89
imp 5170 89
imp 1151 5171
imp 5172 89
imp 5173 89
all 5174
+ 436 112
+ 5176 1
= 5177 5
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
imp 1193 5182
imp 5183 89
imp 5184 89
imp 1151 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
spec 1203 113 2600
spec 5190 5 5191
imp 1614 339
imp 3135 5193
all 5194
all 5195
imp 5196 89
imp 3153 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 1582 1535
imp 1567 5206
all 5207
all 5208
imp 5209 89
all 5210
= 297 5
imp 5212 89
all 5213
imp 5214 89
= 8 251
imp 5216 89
all 5217
imp 5218 89
imp 5219 1190
imp 1151 5220
all 5221
= 714 5
imp 5223 89
all 5224
imp 5225 89
imp 1614 1535
imp 3135 5227
all 5228
all 5229
imp 5230 89
all 5231
imp 5232 89
imp 5226 5233
imp 5222 5234
imp 1151 5235
imp 4451 1535
imp 1401 5237
all 5238
all 5239
imp 5240 89
all 5241
imp 5242 89
imp 3606 5243
imp 1193 5244
imp 1151 5245
all 5246
+ 302 1
= 5248 5
imp 5249 89
all 5250
imp 5251 89
= 272 1409
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 1407 5257
imp 5258 89
imp 5259 1535
imp 1401 5260
all 5261
all 5262
imp 5263 89
all 5264
imp 5265 89
imp 5252 5266
imp 1193 5267
imp 1151 5268
all 5269
all 5270
spec 1548 127 2600
spec 5271 112 5272
spec 5247 17 5273
spec 5236 1 5274
mp 1151 5275 2600
mp 5161 5276 2600
= 297 5162
imp 5278 89
all 5279
imp 5280 89
= 714 5176
imp 5282 89
all 5283
imp 5284 89
imp 5181 5226
imp 5285 5286
= 3602 17
imp 5288 89
all 5289
imp 5290 89
imp 108 3606
imp 5291 5292
all 5293
+ 127 5
spec 125 127 2600
spec 5294 5295 5296
spec 5287 1 5297
= 5295 5295
spec 5279 5 2600
refl 5295
law 5301
mp 5299 5300 5302
intro 5303
mp 5281 5298 5304
mp 5167 5305 2600
mp 5215 5277 5306
imp 4451 339
imp 432 5308
all 5309
all 5310
imp 5311 89
imp 3239 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
= 400 3925
imp 5321 89
all 5322
imp 5323 89
* 1 3925
+ 5325 127
= 5 5326
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 5324 5331
imp 5332 89
= 127 4038
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 4036 5338
imp 5339 89
= 112 4038
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
imp 4036 5345
imp 5346 89
imp 5340 5347
imp 3135 5348
all 5349
all 5350
imp 5351 89
imp 5333 5352
imp 5353 89
imp 5354 89
all 5355
imp 5219 1321
imp 1151 5357
all 5358
= 8 436
imp 5360 89
all 5361
imp 5362 89
imp 5363 1387
imp 1151 5364
all 5365
* 437 127
s 5367
= 169 5368
imp 5369 89
all 5370
imp 5371 89
* 1 5368
+ 5373 17
= 5 5374
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
imp 5372 5379
imp 5380 89
= 251 1409
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
imp 1407 5386
imp 5387 89
imp 5388 1423
imp 432 5389
all 5390
all 5391
imp 5392 89
imp 5381 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 1186 5398
imp 5366 5399
imp 1383 5400
imp 1186 1273
imp 1151 5402
all 5403
= 5 5003
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 5001 5409
imp 5410 89
= 436 1575
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
imp 1573 5416
imp 5417 89
= 112 1575
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 1573 5423
imp 5424 89
imp 5418 5425
imp 1401 5426
all 5427
all 5428
imp 5429 89
imp 5411 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 1269 5435
imp 5404 5436
imp 1265 5437
all 5438
spec 1439 1 2600
spec 1438 5 5440
spec 5439 112 5441
spec 5401 17 5442
mp 1147 5443 2600
mp 5359 5444 2600
= 5177 17
imp 5446 89
all 5447
imp 5448 89
= 113 5176
imp 5450 89
all 5451
imp 5452 89
+ 564 127
= 128 5454
imp 5455 89
all 5456
imp 5457 89
+ 5454 1
= 5459 5
imp 5460 89
all 5461
imp 5462 89
imp 5463 1520
imp 5458 5464
= 297 17
imp 5466 89
all 5467
imp 5468 89
imp 108 5215
imp 5469 5470
all 5471
spec 125 17 2600
spec 5472 5162 5473
spec 5465 5 5474
+ 17 251
= 5476 5162
spec 5451 251 2600
+ 1 112
= 113 5479
spec 15 17 2600
spec 5480 251 5481
mp 5477 5478 5482
intro 5483
mp 5453 5475 5484
mp 5449 5485 2600
mp 117 5445 5486
= 3377 1823
imp 5488 89
all 5489
imp 5490 89
+ 1828 436
= 17 5492
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
imp 5491 5497
imp 5498 89
imp 4474 339
imp 1818 5500
all 5501
all 5502
imp 5503 89
imp 5499 5504
imp 5505 89
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
spec 5510 1 2600
imp 1614 5347
imp 3135 5514
all 5515
all 5516
imp 5517 89
imp 5333 5518
imp 5519 89
spec 5315 17 2600
mp 5333 2600 2600
= 233 302
imp 5523 89
all 5524
imp 5525 89
= 251 4372
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
imp 4370 5531
imp 5532 89
= 127 4372
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
imp 4370 5538
imp 5539 89
imp 5533 5540
imp 5526 5541
= 251 1575
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
imp 1573 5547
imp 5548 89
imp 5418 5549
imp 1818 5550
all 5551
spec 5552 5 2600
spec 5542 1 5553
mp 3135 5554 2600
* 232 697
s 5556
= 7 5557
imp 5558 89
all 5559
imp 5560 89
* 1 5557
+ 5562 5
= 289 5563
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 5561 5568
imp 5569 89
imp 5570 5533
imp 5526 5571
imp 4474 5418
imp 1818 5573
all 5574
spec 5575 5 2600
spec 5572 1 5576
mp 3135 5577 2600
mp 1614 5578 2600
mp 5340 5555 5579
intro 5580
intro 5581
gen 5582
gen 5583
mp 5517 5522 5584
intro 5585
mp 5520 5521 5586
intro 5587
mp 5317 5513 5588
intro 5589
intro 5590
mp 5351 2600 2600
intro 5592
intro 5593
mp 5353 2600 5594
intro 5595
dne 5596
mp 5351 5591 5597
intro 5598
intro 5522
intro 5600
mp 5353 2600 5601
intro 5602
dne 5603
mp 5333 5599 5604
intro 5605
mp 5354 5606 2600
mp 5512 2600 5607
intro 5608
gen 5609
mp 5356 5487 5610
intro 5611
dne 5612
mp 5320 2600 5613
intro 5614
gen 5615
mp 5211 5307 5616
intro 5617
dne 5618
intro 5619
mp 5167 2600 2600
intro 5621
intro 5622
mp 5169 2600 5623
intro 5624
dne 5625
mp 5167 5620 5626
intro 5627
mp 5161 2600 2600
intro 5629
intro 5630
mp 5169 2600 5631
intro 5632
dne 5633
mp 5161 5628 5634
intro 5635
mp 5170 2600 2600
intro 5637
intro 5638
mp 5172 2600 5639
intro 5640
dne 5641
mp 5170 5636 5642
intro 5643
mp 1151 2600 2600
intro 5645
intro 5646
mp 5172 2600 5647
intro 5648
dne 5649
mp 1151 5644 5650
intro 5651
mp 5173 5652 2600
mp 5205 2600 5653
intro 5654
gen 5655
mp 5175 5192 5656
intro 5657
dne 5658
gen 5659
gen 5660
gen 5661
gen 5662
mp 1599 5158 5663
intro 5664
= 169 127
imp 5666 89
all 5667
imp 5668 89
imp 1582 5347
imp 5669 5670
all 5671
all 5672
imp 5673 89
all 5674
imp 5675 89
imp 1186 5676
all 5677
= 25 17
imp 5679 89
all 5680
imp 5681 89
spec 5677 5 2600
spec 92 5 2600
mp 5682 5683 5684
intro 5685
= 169 234
imp 5687 89
all 5688
imp 5689 89
imp 5690 5670
all 5691
all 5692
imp 5693 89
all 5694
imp 5695 89
imp 1328 5696
imp 5677 5697
all 5698
imp 1123 1536
all 5700
all 5701
imp 5702 89
all 5703
imp 5704 89
imp 3079 5705
ind 5677
= 0 332
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
imp 330 5712
imp 5713 89
imp 4045 5714
imp 1123 5715
all 5716
all 5717
spec 5703 0 2600
= 169 17
imp 5720 89
all 5721
imp 5722 89
spec 181 5 2600
imp 97 4351
imp 3194 5725
= 400 17
imp 5727 89
all 5728
imp 5729 89
= 400 5
imp 5731 89
all 5732
imp 5733 89
imp 108 5734
imp 5730 5735
all 5736
spec 125 6 2600
spec 5737 0 5738
spec 5726 5 5739
mp 1123 5740 2600
spec 97 5 2600
mp 3079 5741 5742
mp 5723 5724 5743
intro 5744
dne 5745
intro 5746
intro 5747
gen 5748
gen 5749
mp 5718 5719 5750
intro 5751
intro 5752
mp 5706 5707 5753
mp 1186 2600 2600
= 169 252
imp 5756 89
all 5757
imp 5758 89
imp 1614 1423
imp 5759 5760
all 5761
all 5762
imp 5763 89
all 5764
imp 5765 89
imp 4379 89
all 5767
imp 1582 89
all 5769
imp 5770 89
= 697 332
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
imp 330 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
all 5781
spec 1241 251 2600
spec 5782 127 5783
spec 5771 5 5784
imp 4451 5425
imp 1658 5786
all 5787
all 5788
imp 5789 89
all 5790
imp 5791 89
* 234 251
s 5793
= 169 5794
imp 5795 89
all 5796
imp 5797 89
* 1 5794
+ 5799 17
= 5 5800
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
imp 5798 5805
imp 5806 89
imp 5549 5425
imp 1567 5808
all 5809
all 5810
imp 5811 89
imp 5807 5812
imp 5813 89
imp 5814 89
all 5815
= 216 251
imp 5817 89
all 5818
imp 5819 89
= 59 436
imp 5821 89
all 5822
imp 5823 89
imp 5219 5824
imp 1151 5825
all 5826
* 252 436
s 5828
= 169 5829
imp 5830 89
all 5831
imp 5832 89
* 1 5829
+ 5834 17
= 5 5835
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 5833 5840
imp 5841 89
= 436 1607
imp 5843 89
all 5844
imp 5845 89
imp 5846 89
imp 1605 5847
imp 5848 89
= 112 1607
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 1605 5854
imp 5855 89
imp 5849 5856
imp 3135 5857
all 5858
all 5859
imp 5860 89
imp 5842 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5219 5866
imp 5827 5867
imp 5820 5868
= 216 436
imp 5870 89
all 5871
imp 5872 89
= 59 564
imp 5874 89
all 5875
imp 5876 89
imp 1186 5877
imp 1151 5878
all 5879
= 5 4975
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 4974 5885
imp 5886 89
= 564 4444
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
imp 4442 5892
imp 5893 89
= 112 4444
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
imp 4442 5899
imp 5900 89
imp 5894 5901
imp 1401 5902
all 5903
all 5904
imp 5905 89
imp 5887 5906
imp 5907 89
imp 5908 89
all 5909
imp 5910 89
imp 5363 5911
imp 5880 5912
imp 5873 5913
all 5914
= 302 1409
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
imp 1407 5920
imp 5921 89
imp 5922 1423
imp 1401 5923
all 5924
all 5925
imp 5926 89
imp 1397 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 1186 5932
imp 1390 5933
imp 1383 5934
all 5935
all 5936
spec 1439 5 2600
spec 5937 112 5938
spec 5915 17 5939
spec 5869 1 5940
mp 1265 5941 2600
= 8 564
imp 5943 89
all 5944
imp 5945 89
imp 5946 5824
imp 1151 5947
spec 5948 1 2600
mp 1151 5949 2600
= 128 436
imp 5951 89
all 5952
imp 5953 89
= 25 251
imp 5955 89
all 5956
imp 5957 89
imp 5215 108
imp 5958 5959
spec 125 1 2600
spec 124 112 5961
spec 5960 251 5962
mp 1269 5963 2600
mp 5954 5964 2600
mp 5363 5950 5965
intro 5966
intro 5967
gen 5968
mp 1276 5942 5969
= 3602 127
imp 5971 89
all 5972
imp 5973 89
imp 5252 108
imp 4591 5975
spec 124 436 5961
spec 5976 112 5977
* 234 564
s 5979
= 7 5980
imp 5981 89
all 5982
imp 5983 89
* 1 5980
+ 5985 5
= 302 5986
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
imp 5984 5991
imp 5992 89
= 8 302
imp 5994 89
all 5995
imp 5996 89
imp 5993 5997
= 8 697
imp 5999 89
all 6000
imp 6001 89
imp 1614 6002
all 6003
= 8 289
imp 6005 89
all 6006
imp 6007 89
imp 4963 6008
all 6009
all 6010
spec 1444 436 2600
spec 6011 251 6012
spec 6004 17 6013
spec 5998 1 6014
mp 4379 6015 2600
mp 5946 5978 6016
mp 5974 6017 2600
mp 1269 5970 6018
imp 4474 5856
imp 3888 6020
all 6021
all 6022
imp 6023 89
all 6024
imp 6025 89
spec 6024 1 2600
= 5 251
imp 6028 89
= 233 564
imp 6030 89
all 6031
imp 6032 89
= 436 5086
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 5085 6038
imp 6039 89
= 127 5086
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
imp 5085 6045
imp 6046 89
imp 6040 6047
imp 6033 6048
= 251 4444
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 4442 6054
imp 6055 89
imp 5894 6056
imp 432 6057
all 6058
spec 6059 5 2600
spec 6049 1 6060
mp 1567 6061 2600
* 232 289
s 6063
= 7 6064
imp 6065 89
all 6066
imp 6067 89
* 1 6064
+ 6069 5
= 272 6070
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
imp 6068 6075
imp 6076 89
imp 6077 6040
imp 6033 6078
imp 4498 5894
imp 432 6080
all 6081
spec 6082 5 2600
spec 6079 1 6083
mp 1567 6084 2600
mp 4451 6085 2600
mp 5549 6062 6086
intro 6087
= 25 436
imp 6089 89
all 6090
imp 6091 89
spec 4595 251 4596
spec 4602 251 4603
mp 1658 6094 2600
mp 6092 6093 6095
mp 6029 6096 2600
mp 1567 6088 6097
mp 5425 2600 6098
intro 6099
* 6 302
s 6101
= 169 6102
imp 6103 89
all 6104
imp 6105 89
* 1 6102
+ 6107 17
= 127 6108
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
imp 6106 6113
imp 6114 89
subst 2618 5 251 2600 2716
= 7 2303
imp 6117 89
all 6118
imp 6119 89
+ 2308 5
= 289 6121
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
imp 6120 6126
imp 6127 89
* 707 302
s 6129
= 7 6130
imp 6131 89
all 6132
imp 6133 89
* 1 6130
+ 6135 5
= 127 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 6134 6141
imp 6142 89
= 400 2303
imp 6144 89
all 6145
imp 6146 89
+ 2308 127
= 289 6148
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
imp 6147 6153
imp 6154 89
* 707 289
s 6156
= 363 6157
imp 6158 89
all 6159
imp 6160 89
* 1 6157
+ 6162 251
= 272 6163
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
imp 6161 6168
imp 6169 89
= 7 6157
imp 6171 89
all 6172
imp 6173 89
+ 6162 5
= 272 6175
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 6174 6180
imp 6181 89
= 127 1
imp 6182 6183
imp 6170 6184
* 1739 272
s 6186
= 169 6187
imp 6188 89
all 6189
imp 6190 89
* 1 6187
+ 6192 17
= 279 6193
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
imp 6191 6198
imp 6199 89
= 7 6187
imp 6201 89
all 6202
imp 6203 89
+ 6192 5
= 279 6205
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 6204 6210
imp 6211 89
imp 6212 104
imp 6200 6213
all 6214
* 232 279
s 6216
= 169 6217
imp 6218 89
all 6219
imp 6220 89
* 1 6217
+ 6222 17
= 304 6223
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 6221 6228
imp 6229 89
= 7 6217
imp 6231 89
all 6232
imp 6233 89
+ 6222 5
= 304 6235
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 6234 6240
imp 6241 89
imp 6242 104
imp 6230 6243
all 6244
all 6245
= 575 264
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
imp 262 6251
imp 6252 89
= 575 1502
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
imp 1501 6258
imp 6259 89
imp 6260 104
imp 6253 6261
all 6262
all 6263
all 6264
spec 1515 697 2600
spec 6265 302 6266
spec 6246 251 6267
spec 6215 112 6268
spec 6185 1 6269
mp 6155 6270 2600
mp 6128 6271 2600
subst 6143 112 1 6272 2600
intro 6273
* 6 289
s 6275
= 169 6276
imp 6277 89
all 6278
imp 6279 89
* 1 6276
+ 6281 17
= 272 6282
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
imp 6280 6287
imp 6288 89
= 1 436
refl 251
law 6291
subst 6290 251 5 6116 6292
subst 6289 5 251 6293 2600
mp 6128 6274 6294
subst 6115 251 5 6116 6295
mp 5425 2600 6296
intro 6297
mp 6029 6100 6298
intro 6299
dne 6300
intro 6301
intro 6302
gen 6303
gen 6304
mp 5789 6027 6305
intro 6306
intro 6307
mp 5811 2600 2600
intro 6309
intro 6310
mp 5813 2600 6311
intro 6312
dne 6313
mp 5811 6308 6314
intro 6315
mp 5807 2600 2600
intro 6317
intro 6318
mp 5813 2600 6319
intro 6320
dne 6321
mp 5807 6316 6322
intro 6323
mp 5814 6324 2600
mp 6026 2600 6325
intro 6326
gen 6327
mp 5816 6019 6328
intro 6329
dne 6330
mp 5792 2600 6331
intro 6332
gen 6333
mp 5768 5785 6334
intro 6335
dne 6336
mp 5766 2600 6337
intro 6338
gen 6339
mp 5675 5755 6340
intro 6341
dne 6342
intro 6343
= 25 168
imp 6345 89
all 6346
imp 6347 89
imp 186 108
imp 6348 6349
spec 124 193 5961
spec 6350 17 6351
spec 102 1 2600
mp 102 6352 6353
mp 1328 6354 2600
mp 1186 6344 6355
intro 6356
intro 6357
gen 6358
mp 5699 5754 6359
mp 5678 5686 6360
intro 6361
intro 6362
intro 6363
gen 6364
gen 6365
gen 6366
gen 6367
mp 1549 5665 6368
intro 6369
+ 1360 5
= 6371 251
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 1501 6376
imp 6377 89
+ 1360 17
= 6379 251
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
imp 262 6384
imp 6385 89
= 233 5794
imp 6387 89
all 6388
imp 6389 89
* 5794 1
+ 6391 112
= 6392 436
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
imp 6390 6397
imp 6398 89
= 7 5794
imp 6400 89
all 6401
imp 6402 89
+ 6391 5
= 6404 436
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
imp 6403 6409
imp 6410 89
imp 6411 4592
imp 6399 6412
* 5829 1
+ 6414 17
= 6415 564
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
imp 5833 6420
imp 6421 89
= 7 5829
imp 6423 89
all 6424
imp 6425 89
+ 6414 5
= 6427 564
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
imp 6426 6432
imp 6433 89
imp 6434 104
imp 6422 6435
all 6436
= 1472 302
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 1471 6442
imp 6443 89
= 1210 302
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
imp 1208 6449
imp 6450 89
imp 6451 104
imp 6444 6452
all 6453
all 6454
spec 1491 127 2600
spec 6455 325 6456
spec 6437 5 6457
spec 6413 1 6458
+ 5799 5
= 436 6460
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
imp 6403 6465
imp 6466 89
imp 6467 6411
* 1403 1
+ 6469 5
= 6470 564
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
imp 1407 6475
imp 6476 89
imp 1416 6477
all 6478
= 302 332
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
imp 330 6484
imp 6485 89
= 1224 302
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
imp 330 6491
imp 6492 89
imp 6486 6493
all 6494
all 6495
spec 1496 127 2600
spec 6496 112 6497
spec 6479 17 6498
spec 6468 5 6499
mp 271 6500 2600
mp 6386 6459 6501
spec 6468 1 6499
mp 1509 6503 2600
mp 6378 6502 6504
intro 6505
intro 6506
gen 6507
gen 6508
gen 6509
gen 6510
gen 6511
mp 1516 6370 6512
intro 6513
mp 330 2600 2600
intro 6515
intro 6516
mp 338 2600 6517
intro 6518
dne 6519
mp 330 2600 6520
mp 336 2600 2600
intro 6522
intro 6523
mp 338 2600 6524
intro 6525
dne 6526
spec 6381 1 2600
* 258 5
+ 6529 17
= 6530 1
= 1 251
refl 127
law 6533
subst 6532 127 332 2600 6534
= 6530 42
= 1360 263
spec 66 326 2600
spec 6537 1 6538
refl 1224
law 6540
subst 6536 1223 331 6539 6541
subst 6531 332 127 6535 6542
mp 1225 6528 6543
intro 6544
mp 6383 2600 6545
intro 6546
gen 6547
mp 335 6527 6548
intro 6549
dne 6550
mp 1228 6521 6551
intro 6552
intro 6553
gen 6554
gen 6555
gen 6556
gen 6557
mp 1497 6514 6558
intro 6559
imp 1458 89
all 6561
= 112 17
+ 1453 17
= 1454 6564
+ 1 127
= 6566 5479
= 127 112
imp 6567 6568
+ 1 251
= 6570 13
= 251 5
imp 6571 6572
all 6573
spec 46 112 2600
spec 6574 17 6575
spec 6569 1453 6576
* 252 17
+ 6578 127
= 6579 1
= 436 1
* 252 1
+ 6582 112
+ 6578 112
= 6583 6584
imp 1186 4592
imp 121 6586
spec 214 5 2600
spec 6587 1 6588
= 233 252
imp 6590 89
all 6591
imp 6592 89
= 400 437
imp 6594 89
all 6595
imp 6596 89
+ 3139 112
= 6598 436
+ 6582 127
= 6600 436
imp 6601 204
imp 6599 6602
imp 6597 6603
= 363 707
imp 6605 89
all 6606
imp 6607 89
+ 438 127
= 6609 564
* 437 1
+ 6611 251
= 6612 564
imp 6613 204
imp 6610 6614
imp 6608 6615
all 6616
= 3377 1739
imp 6618 89
all 6619
imp 6620 89
+ 1822 251
= 6622 302
* 707 1
+ 6624 17
= 6625 302
imp 6626 204
imp 6623 6627
imp 6621 6628
all 6629
all 6630
= 400 876
imp 6632 89
all 6633
imp 6634 89
+ 1740 112
= 6636 697
* 1739 1
+ 6638 17
= 6639 697
imp 6640 204
imp 6637 6641
imp 6635 6642
all 6643
all 6644
all 6645
= 1454 289
= 1457 289
imp 6648 204
imp 6647 6649
imp 1452 6650
all 6651
all 6652
all 6653
all 6654
spec 1466 251 2600
spec 6655 127 6656
spec 6646 17 6657
spec 6631 112 6658
spec 6617 1 6659
spec 6604 5 6660
mp 6593 6661 2600
mp 1458 6662 2600
mp 1455 6663 2600
mp 108 6589 6664
= 363 437
imp 6666 89
all 6667
imp 6668 89
= 6579 436
= 6583 436
imp 6671 1186
imp 6670 6672
imp 6669 6673
= 3377 707
imp 6675 89
all 6676
imp 6677 89
+ 438 251
= 6679 564
+ 6611 127
= 6681 564
imp 6682 204
imp 6680 6683
imp 6678 6684
all 6685
= 708 1739
imp 6687 89
all 6688
imp 6689 89
+ 1822 436
= 6691 302
imp 6692 6627
imp 6690 6693
all 6694
all 6695
spec 6646 112 6657
spec 6696 17 6697
spec 6686 5 6698
spec 6674 1 6699
mp 1452 6700 2600
mp 1455 6701 2600
mp 1458 6702 2600
mp 204 6665 6703
subst 2618 5 1 6704 2716
subst 2719 1 5 6705 3011
refl 6564
law 6707
subst 6585 5 1 6706 6708
= 1 6598
refl 1457
law 6711
subst 6710 1457 251 2600 6712
subst 6581 1457 6564 6709 6713
subst 6580 251 6564 6714 2600
mp 6565 6577 6715
mp 6563 2600 6716
intro 6717
gen 6718
mp 6562 2600 6719
intro 6720
dne 6721
mp 37 2600 6722
intro 6723
gen 6724
mp 1475 2600 6725
intro 6726
dne 6727
intro 6728
mp 1483 2600 2600
intro 6730
intro 6731
mp 1485 2600 6732
intro 6733
dne 6734
mp 1483 6729 6735
intro 6736
mp 1208 2600 2600
intro 6738
intro 6739
mp 1485 2600 6740
intro 6741
dne 6742
mp 1208 6737 6743
intro 6744
mp 1486 6745 2600
intro 6746
mp 1476 2600 2600
intro 6748
intro 6749
mp 1478 2600 6750
intro 6751
dne 6752
mp 1476 6747 6753
intro 6754
mp 1471 2600 2600
intro 6756
intro 6757
mp 1478 2600 6758
intro 6759
dne 6760
mp 1471 6755 6761
intro 6762
mp 1479 6763 2600
intro 6764
intro 6765
gen 6766
gen 6767
gen 6768
gen 6769
mp 1492 6560 6770
intro 6771
s 6579
+ 6773 1
= 6774 6579
imp 6775 89
all 6776
imp 6777 89
spec 181 1454 2600
+ 6598 1
= 6780 6579
imp 6781 89
all 6782
imp 6783 89
= 6774 6598
imp 6785 89
all 6786
imp 6787 89
* 437 112
+ 6789 251
s 6790
+ 6791 1
* 437 17
+ 6793 127
= 6792 6794
imp 6795 89
all 6796
imp 6797 89
+ 6794 1
= 6799 5
imp 6800 89
all 6801
imp 6802 89
= 6792 5
imp 6804 89
all 6805
imp 6806 89
imp 6803 6807
imp 6798 6808
* 707 127
+ 6810 436
s 6811
+ 6812 1
= 6813 17
imp 6814 89
all 6815
imp 6816 89
= 6813 5
imp 6818 89
all 6819
imp 6820 89
imp 108 6821
imp 6817 6822
all 6823
s 1454
spec 125 6825 2600
spec 6824 1457 6826
spec 6809 1454 6827
+ 6578 252
+ 6829 1
= 6830 6598
imp 6831 89
all 6832
imp 6833 89
= 6774 6829
imp 6835 89
all 6836
imp 6837 89
+ 6789 437
= 6792 6839
imp 6840 89
all 6841
imp 6842 89
+ 6839 1
= 6844 5
imp 6845 89
all 6846
imp 6847 89
imp 6848 6807
imp 6843 6849
+ 1453 234
spec 6824 6851 6826
spec 6850 1457 6852
+ 6578 234
+ 6854 1
= 6855 6829
imp 6856 89
all 6857
imp 6858 89
= 6774 6854
imp 6860 89
all 6861
imp 6862 89
+ 6789 252
= 6792 6864
imp 6865 89
all 6866
imp 6867 89
+ 6864 1
= 6869 5
imp 6870 89
all 6871
imp 6872 89
imp 6873 6807
imp 6868 6874
+ 1453 232
spec 6824 6876 6826
spec 6875 6851 6877
= 6825 6876
= 6773 1
imp 6880 6807
spec 110 6825 2600
spec 6881 6876 6882
= 1 6854
addS 1453 112
law 6885
refl 6876
law 6887
subst 6884 6876 6825 6886 6888
mp 6879 6883 6889
mp 6863 6878 6890
+ 6578 1
= 6892 6578
imp 6893 89
all 6894
imp 6895 89
+ 6789 1
= 6897 6789
imp 6898 89
all 6899
imp 6900 89
= 363 5
imp 6902 89
all 6903
imp 6904 89
+ 6789 5
= 6869 6906
imp 6907 89
all 6908
imp 6909 89
imp 6905 6910
imp 6901 6911
+ 6810 1
= 6913 6810
imp 6914 89
all 6915
imp 6916 89
+ 6810 17
+ 6918 1
+ 6810 5
= 6919 6920
imp 6921 89
all 6922
imp 6923 89
imp 108 6924
imp 6917 6925
all 6926
+ 4775 1
= 6928 112
imp 6929 89
all 6930
imp 6931 89
+ 4775 17
+ 6933 1
= 6934 135
imp 6935 89
all 6936
imp 6937 89
imp 108 6938
imp 6932 6939
all 6940
all 6941
spec 144 1453 2600
spec 6942 1453 6943
spec 6927 232 6944
spec 6912 234 6945
spec 92 1453 2600
mp 6896 6946 6947
mp 1452 6948 2600
mp 6859 6891 6949
mp 6838 6853 6950
+ 3139 1
= 6952 6598
imp 6953 89
all 6954
imp 6955 89
= 6830 3139
imp 6957 89
all 6958
imp 6959 89
= 6844 6793
imp 6961 89
all 6962
imp 6963 89
+ 6793 1
= 6965 5
imp 6966 89
all 6967
imp 6968 89
imp 6969 6848
imp 6964 6970
+ 6810 707
+ 6972 1
= 6973 17
imp 6974 89
all 6975
imp 6976 89
= 6973 5
imp 6978 89
all 6979
imp 6980 89
imp 108 6981
imp 6977 6982
all 6983
spec 125 6851 2600
spec 6984 1456 6985
spec 6971 1457 6986
* 252 168
+ 6988 1
= 6989 3139
imp 6990 89
all 6991
imp 6992 89
= 6830 6988
imp 6994 89
all 6995
imp 6996 89
* 437 232
= 6844 6998
imp 6999 89
all 7000
imp 7001 89
+ 6998 1
= 7003 5
imp 7004 89
all 7005
imp 7006 89
imp 7007 6848
imp 7002 7008
* 234 6
spec 6984 7010 6985
spec 7009 1456 7011
= 6851 7010
= 6829 1
imp 7014 6848
spec 110 6851 2600
spec 7015 7010 7016
= 1 6988
mulS 234 5
law 7019
refl 7010
law 7021
subst 7018 7010 6851 7020 7022
mp 7013 7017 7023
mp 6997 7012 7024
= 363 252
imp 7026 89
all 7027
imp 7028 89
= 3377 437
imp 7030 89
all 7031
imp 7032 89
= 7003 438
imp 7034 89
all 7035
imp 7036 89
imp 4351 7037
imp 7033 7038
= 708 707
imp 7040 89
all 7041
imp 7042 89
* 707 17
+ 7044 1
= 7045 1822
imp 7046 89
all 7047
imp 7048 89
imp 108 7049
imp 7043 7050
all 7051
= 3485 112
imp 7053 89
all 7054
imp 7055 89
* 1739 17
+ 7057 1
= 7058 148
imp 7059 89
all 7060
imp 7061 89
imp 108 7062
imp 7056 7063
all 7064
all 7065
spec 157 234 2600
spec 7066 234 7067
spec 7052 6 7068
spec 7039 1 7069
spec 92 234 2600
mp 7029 7070 7071
mp 186 7072 2600
mp 6993 7025 7073
mp 6960 6987 7074
= 1457 1457
spec 6954 17 2600
mp 7076 7077 6712
intro 7078
mp 6956 7075 7079
mp 6834 6951 7080
mp 6788 6828 7081
= 1457 1454
= 6598 1
imp 7084 6803
spec 110 1457 2600
spec 7085 1454 7086
= 1 6579
refl 1454
law 7089
subst 7088 1454 251 2600 7090
subst 7084 251 1454 7091 2600
mp 7083 7087 7092
mp 6784 7082 7093
mp 6778 6779 7094
intro 7095
imp 204 89
spec 1447 1 2600
spec 1446 5 7098
mp 7097 7099 2600
mp 186 7096 7100
intro 7101
dne 7102
intro 7103
intro 7104
intro 7105
gen 7106
gen 7107
gen 7108
gen 7109
gen 7110
gen 7111
mp 1467 6772 7112
intro 7113
imp 2719 89
spec 210 1 2600
spec 209 5 7116
imp 1194 1186
spec 206 5 2600
spec 7118 1 7119
mp 200 7120 2600
mp 204 7117 7121
imp 4592 121
spec 110 5 2600
spec 7123 1 7124
subst 2719 1 5 2600 3011
mp 104 7125 7126
mp 108 2600 7127
intro 7128
mp 7115 7122 7129
intro 7130
gen 7131
gen 7132
mp 1448 7114 7133
intro 7134
+ 5 331
= 7136 127
spec 5956 331 2600
* 5 258
+ 17 7139
= 7140 1
= 25 42
spec 15 5 2600
spec 7142 331 7143
subst 7141 332 127 6535 7144
mp 7137 7138 7145
intro 7146
mp 5958 2600 7147
intro 7148
gen 7149
mp 335 6527 7150
intro 7151
dne 7152
intro 7153
gen 7154
gen 7155
gen 7156
gen 7157
mp 1445 7135 7158
intro 7159
= 7 127
imp 7161 89
all 7162
imp 7163 89
* 6 251
s 7165
* 7166 1
* 5794 17
s 7168
= 7167 7169
imp 7170 89
all 7171
imp 7172 89
imp 7164 7173
all 7174
imp 7175 89
all 7176
imp 204 1273
imp 1151 7178
all 7179
* 6 436
s 7181
* 7182 1
* 4366 17
s 7184
= 7183 7185
imp 7186 89
all 7187
imp 7188 89
imp 1328 7189
all 7190
imp 7191 89
all 7192
imp 7193 89
imp 7180 7194
imp 1265 7195
spec 1345 17 2600
spec 7196 5 7197
mp 1383 7198 2600
mp 1390 7199 2600
+ 5799 112
= 5 7201
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
imp 6390 7206
imp 7207 89
imp 1582 5425
imp 1567 7209
all 7210
all 7211
imp 7212 89
imp 7208 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
s 6529
* 257 251
+ 7220 17
* 7219 7221
+ 251 7222
= 7223 264
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
imp 262 7228
imp 7229 89
* 5829 112
s 7231
* 5828 564
+ 7233 127
* 7232 7234
+ 564 7235
= 7236 1409
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 1407 7241
imp 7242 89
imp 1416 7243
imp 1401 7244
all 7245
all 7246
imp 7247 89
imp 7230 7248
imp 7249 89
s 1223
* 325 127
+ 7252 5
* 7251 7253
+ 127 7254
spec 7216 7255 2600
= 25 257
imp 7257 89
all 7258
imp 7259 89
imp 121 4601
spec 175 5 2600
spec 7261 325 7262
= 128 257
imp 7264 89
all 7265
imp 7266 89
= 25 127
imp 7268 89
all 7269
imp 7270 89
= 113 251
imp 7272 89
all 7273
imp 7274 89
imp 5215 121
imp 7275 7276
= 128 17
imp 7278 89
all 7279
imp 7280 89
imp 108 1520
imp 7281 7282
all 7283
spec 125 5 2600
spec 7284 112 7285
spec 7277 325 7286
mp 7271 7287 2600
+ 2615 1
= 7289 257
imp 7290 89
all 7291
imp 7292 89
= 128 2615
imp 7294 89
all 7295
imp 7296 89
= 297 2742
imp 7298 89
all 7299
imp 7300 89
+ 2742 1
= 7302 5
imp 7303 89
all 7304
imp 7305 89
imp 7306 5215
imp 7301 7307
= 714 17
imp 7309 89
all 7310
imp 7311 89
imp 108 5226
imp 7312 7313
all 7314
spec 125 112 2600
spec 7315 2611 7316
spec 7308 325 7317
= 112 2611
imp 6183 5215
spec 110 112 2600
spec 7320 2611 7321
= 1 2615
spec 56 112 2600
refl 2611
law 7325
subst 7323 2611 112 7324 7326
mp 7319 7322 7327
mp 7297 7318 7328
= 128 127
imp 7330 89
all 7331
imp 7332 89
= 216 232
imp 7334 89
all 7335
imp 7336 89
= 216 234
imp 7338 89
all 7339
imp 7340 89
= 7302 1453
imp 7342 89
all 7343
imp 7344 89
imp 5215 7345
imp 7341 7346
= 216 252
imp 7348 89
all 7349
imp 7350 89
+ 2608 1
= 7352 3139
imp 7353 89
all 7354
imp 7355 89
imp 108 7356
imp 7351 7357
all 7358
= 7352 148
imp 7360 89
all 7361
imp 7362 89
imp 108 7363
imp 1383 7364
all 7365
all 7366
spec 157 51 2600
spec 7367 168 7368
spec 7359 112 7369
spec 7347 112 7370
spec 1142 17 2600
mp 7337 7371 7372
spec 92 112 2600
mp 7333 7373 7374
mp 7293 7329 7375
mp 7267 7288 7376
mp 7260 7263 7377
mp 262 2600 7378
* 1 7253
+ 7380 127
* 7381 326
+ 7382 5
= 7255 7383
spec 7225 7381 2600
s 1360
* 7386 7221
+ 251 7387
* 1 7221
+ 7389 251
* 7390 258
+ 7391 17
= 7388 7392
s 6391
* 5793 436
+ 7395 5
* 7394 7396
+ 436 7397
* 1 7396
+ 7399 436
* 7400 5794
+ 7401 5
= 7398 7402
all 7403
s 6414
* 5828 17
+ 7406 5
* 7405 7407
+ 17 7408
* 1 7407
+ 7410 17
* 7411 5829
+ 7412 5
= 7409 7413
all 7414
all 7415
spec 1358 325 2600
spec 7416 127 7417
spec 7404 5 7418
spec 7393 1 7419
mp 7384 7385 7420
intro 7421
mp 7227 7379 7422
intro 7423
mp 7230 2600 7424
= 6469 7235
imp 7426 89
all 7427
imp 7428 89
* 4938 1
= 7430 5
imp 7431 89
all 7432
imp 7433 89
+ 302 5
= 7435 4975
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
imp 4974 7440
imp 7441 89
imp 7434 7442
imp 4982 7443
+ 7395 112
* 7169 7445
= 169 4984
imp 7447 89
all 7448
imp 7449 89
+ 4989 17
= 697 7451
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 7450 7456
imp 7457 89
* 4984 1
= 7459 5
imp 7460 89
all 7461
imp 7462 89
+ 697 5
= 7464 7451
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
imp 7450 7469
imp 7470 89
imp 7463 7471
imp 7458 7472
all 7473
= 169 5557
imp 7475 89
all 7476
imp 7477 89
+ 5562 17
= 289 7479
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
imp 7478 7484
imp 7485 89
* 5557 1
= 7487 5
imp 7488 89
all 7489
imp 7490 89
+ 289 5
= 7492 7479
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
imp 7478 7497
imp 7498 89
imp 7491 7499
imp 7486 7500
all 7501
all 7502
= 272 264
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 262 7508
imp 7509 89
+ 272 5
= 7511 264
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
imp 262 7516
imp 7517 89
imp 1364 7518
imp 7510 7519
all 7520
all 7521
all 7522
spec 1378 436 2600
spec 7523 251 7524
spec 7503 5 7525
spec 7474 1 7526
spec 7444 7446 7527
mp 1416 7528 2600
= 6469 7232
imp 7530 89
all 7531
imp 7532 89
* 437 564
s 7534
* 7535 127
s 7536
= 7430 7537
imp 7538 89
all 7539
imp 7540 89
* 7537 5
= 7430 7542
imp 7543 89
all 7544
imp 7545 89
imp 7541 7546
= 7459 17
imp 7548 89
all 7549
imp 7550 89
= 7459 69
imp 7552 89
all 7553
imp 7554 89
imp 7551 7555
all 7556
spec 1171 7166 2600
spec 7557 7169 7558
spec 7547 7445 7559
= 7 436
imp 7561 89
all 7562
imp 7563 89
* 6 564
s 7565
* 7566 1
= 7567 7537
imp 7568 89
all 7569
imp 7570 89
imp 7564 7571
spec 7572 5 2600
mp 1401 7573 2600
mp 7533 7560 7574
mp 7429 7529 7575
intro 7576
intro 7577
gen 7578
gen 7579
mp 7247 7425 7580
intro 7581
mp 7250 7256 7582
intro 7583
mp 7218 2600 7584
intro 7585
gen 7586
mp 7177 7200 7587
intro 7588
dne 7589
intro 7590
intro 7591
intro 7592
gen 7593
gen 7594
gen 7595
gen 7596
mp 1440 7160 7597
intro 7598
mp 262 2600 2600
intro 7600
intro 7601
mp 270 2600 7602
intro 7603
dne 7604
mp 262 2600 7605
mp 268 2600 2600
intro 7607
intro 7608
mp 270 2600 7609
intro 7610
dne 7611
+ 436 17
= 7613 7201
imp 7614 89
all 7615
imp 7616 89
= 6391 17
imp 7618 89
all 7619
+ 5834 127
= 1024 7621
imp 7622 89
all 7623
imp 7624 89
* 8 5794
+ 7626 112
= 7613 7627
spec 7623 8 2600
* 18 5829
+ 7630 127
= 5479 7631
* 5 5794
+ 7633 112
= 1 564
refl 436
law 7636
subst 7635 436 7634 2600 7637
* 17 5829
+ 7639 127
+ 7640 1
= 7641 7631
= 1 112
* 5829 5
= 1 7644
refl 6391
law 7646
subst 7645 6391 17 2600 7647
refl 17
law 7649
subst 7643 17 6391 7648 7650
+ 7640 7644
= 7652 1
* 127 251
* 1 7654
* 1 251
* 5 7654
* 5 251
+ 7658 112
+ 7657 7659
+ 5 7660
+ 7656 7661
+ 7655 7662
+ 1 7663
= 1 7631
= 7631 1
+ 7657 7658
+ 5 7667
+ 7656 7668
+ 7655 7669
+ 1 7670
+ 7671 112
* 251 436
* 5 7673
* 5 436
* 17 7673
* 17 436
+ 7676 7677
+ 17 7678
+ 7675 7679
+ 7674 7680
+ 5 7681
+ 7682 127
= 7683 1
+ 7670 112
+ 1 7685
+ 7681 127
+ 5 7687
= 7688 8
= 7687 1
+ 7669 112
+ 7655 7691
+ 7680 127
+ 7674 7693
+ 7674 1
= 7694 7695
= 7693 1
+ 7668 112
+ 7656 7698
+ 7679 127
+ 7675 7700
+ 7675 1
= 7701 7702
= 7700 1
+ 7667 112
+ 5 7705
+ 7678 127
+ 17 7707
= 7708 25
+ 7678 1
+ 7677 1
+ 7676 7711
= 7710 7712
* 436 564
* 112 7714
+ 7715 5
+ 7716 1
+ 7715 8
= 7717 7718
all 7719
spec 23 7657 2600
spec 7720 7658 7721
spec 7713 112 7722
refl 7706
law 7724
subst 7709 7705 7660 7723 7725
+ 7679 1
+ 17 7710
= 7727 7728
+ 112 8
= 159 7730
all 7731
spec 23 5 2600
spec 7732 7667 7733
spec 7729 112 7734
subst 7704 7706 7661 7726 7735
refl 7699
law 7737
subst 7703 7698 7661 7736 7738
+ 7680 1
+ 7675 7727
= 7740 7741
* 17 564
+ 7743 5
+ 7744 1
+ 7743 8
= 7745 7746
all 7747
spec 23 7656 2600
spec 7748 7668 7749
spec 7742 112 7750
subst 7697 7699 7662 7739 7751
refl 7692
law 7753
subst 7696 7691 7662 7752 7754
+ 7681 1
+ 7674 7740
= 7756 7757
* 17 7714
+ 7759 5
+ 7760 1
+ 7759 8
= 7761 7762
all 7763
spec 23 7655 2600
spec 7764 7669 7765
spec 7758 112 7766
subst 7690 7692 7663 7755 7767
refl 7686
law 7769
subst 7689 7685 7663 7768 7770
+ 7682 1
+ 5 7756
= 7772 7773
spec 23 1 2600
spec 22 7670 7775
spec 7774 112 7776
subst 7684 7686 7664 7771 7777
= 7631 6566
= 7630 1
+ 7654 251
+ 51 7781
* 13 7782
+ 5 17
+ 7673 436
+ 51 7785
* 7784 7786
= 7787 1
+ 7655 7656
+ 1 7789
+ 7790 7668
+ 7674 7675
+ 5 7792
+ 7793 7679
= 7794 1
+ 7789 7668
+ 1 7796
+ 7792 7679
+ 5 7798
= 7799 8
+ 7792 1
+ 7674 7702
= 7801 7802
spec 7764 7656 7765
spec 7803 7668 7804
refl 7797
law 7806
subst 7800 7796 7670 7805 7807
+ 7793 1
+ 5 7801
= 7809 7810
spec 22 7789 7775
spec 7811 7668 7812
subst 7795 7797 7671 7808 7813
* 1 7782
* 5 7782
+ 7815 7816
* 5 7786
* 17 7786
+ 7818 7819
= 7820 1
+ 7790 7816
+ 7793 7819
= 7823 7809
= 7819 1
* 5 51
* 5 7781
+ 7826 7827
* 17 51
* 17 7785
+ 7829 7830
= 7831 1
+ 5 7827
+ 17 7830
= 7834 25
+ 7673 1
* 17 7836
+ 7676 70
= 7837 7838
* 112 8
+ 148 1160
= 7840 7841
all 7842
spec 74 5 2600
spec 7843 7654 7844
spec 7839 251 7845
refl 7833
law 7847
subst 7835 7827 7667 7846 7848
+ 1 7830
= 7831 7850
spec 53 5 2600
refl 7828
law 7853
subst 7851 7826 5 7852 7854
subst 7832 7833 7668 7849 7855
* 17 216
+ 7829 70
= 7857 7858
spec 7843 51 7844
spec 7859 7781 7860
subst 7825 7828 7668 7856 7861
refl 7822
law 7863
subst 7824 7816 7668 7862 7864
+ 1 7819
= 7820 7866
= 7818 1
* 1 7781
+ 52 7869
* 5 7785
+ 7826 7871
= 7872 1
+ 1 7869
+ 5 7871
= 7875 8
* 5 7836
+ 7674 59
= 7877 7878
spec 74 1 2600
spec 73 7654 7880
spec 7879 251 7881
refl 7874
law 7883
subst 7876 7869 7789 7882 7884
+ 1 7871
= 7872 7886
refl 7870
law 7888
subst 7887 52 1 3576 7889
subst 7873 7874 7790 7885 7890
* 5 216
+ 7826 59
= 7892 7893
spec 73 51 7880
spec 7894 7781 7895
subst 7868 7870 7790 7891 7896
refl 7817
law 7898
subst 7867 7815 7790 7897 7899
subst 7821 7822 7791 7865 7900
* 7784 1
+ 59 70
= 7902 7903
spec 80 1 2600
spec 79 5 7905
spec 7904 7782 7906
subst 7788 7817 7791 7901 7907
subst 7788 7791 7671 7814 7908
* 13 5794
* 7784 5829
= 7911 7902
= 5829 1
+ 7781 51
+ 7785 51
= 7915 1
+ 51 251
+ 7654 7917
+ 7673 216
+ 51 7836
= 7919 7920
+ 7714 8
+ 7714 1
+ 5 7923
= 7922 7924
all 7925
spec 34 7654 2600
spec 7926 51 7927
spec 7921 251 7928
+ 251 51
+ 7654 7930
+ 436 51
+ 7673 7932
= 7933 7836
+ 1 436
= 714 7935
spec 15 251 2600
spec 7936 51 7937
refl 7931
law 7939
subst 7934 7930 7917 7938 7940
+ 7785 1
+ 7673 714
= 7942 7943
+ 7714 5
+ 7945 1
= 7946 7922
all 7947
spec 23 7654 2600
spec 7948 251 7949
spec 7944 51 7950
subst 7916 7931 7918 7941 7951
subst 7916 7918 7782 7929 7952
s 7781
= 1 7915
+ 7781 0
s 7956
+ 7785 0
s 7958
= 7959 193
add0 7781
law 7961
refl 7957
law 7963
subst 7960 7956 7781 7962 7964
addS 7781 0
law 7966
subst 7916 7957 7954 7965 7967
refl 7914
law 7969
subst 7955 7914 7954 7968 7970
= 5829 193
= 5828 1
+ 51 127
* 7974 251
* 7917 436
= 7976 1
+ 251 7654
spec 7936 7654 7937
+ 2742 7654
+ 2770 7673
+ 1 7673
= 7981 7982
spec 56 251 2600
refl 7980
law 7985
subst 7983 2742 251 7984 7986
* 7917 1
* 251 1
+ 55 7989
= 7988 7990
+ 51 5
* 7992 1
+ 55 59
= 7993 7994
all 7995
spec 80 51 2600
spec 7996 127 7997
spec 7991 251 7998
subst 7977 7980 7978 7987 7999
subst 7977 7978 7781 7979 8000
* 1 436
= 5828 8002
= 252 1
+ 127 51
= 297 6570
spec 15 127 2600
spec 8006 51 8007
= 1 7930
= 7930 1
+ 127 0
s 8011
+ 251 0
s 8013
= 8014 193
add0 127
law 8016
refl 8012
law 8018
subst 8015 8011 127 8017 8019
addS 127 0
law 8021
subst 8010 8012 234 8020 8022
refl 8005
law 8024
subst 8009 8005 234 8023 8025
subst 8004 8005 7974 8008 8026
refl 5793
law 8028
subst 8003 234 7974 8027 8029
subst 7973 7975 7781 8001 8030
refl 5794
law 8032
subst 7972 5793 7781 8031 8033
subst 7913 7954 7914 7971 8034
subst 7913 7914 7782 7953 8035
refl 7910
law 8037
subst 7912 5794 7782 8036 8038
= 7630 5834
spec 7142 1 7143
refl 7626
law 8042
subst 8040 8 13 8041 8043
subst 7780 7910 7783 8039 8044
subst 7780 7783 7671 7909 8045
refl 7627
law 8047
subst 7779 7626 7671 8046 8048
subst 7666 7672 7664 7778 8049
subst 7665 7627 7664 8050 8048
+ 7661 7790
+ 7677 127
+ 7676 8053
+ 17 8054
+ 8055 7793
= 8056 1
+ 7656 7660
+ 7655 8058
+ 1 8059
+ 5 8060
+ 7675 8054
+ 7674 8062
+ 5 8063
+ 17 8064
= 8065 1
+ 5 8059
+ 1 8067
+ 17 8063
+ 5 8069
= 8070 8
= 8069 1
+ 5 8058
+ 7655 8073
+ 17 8062
+ 7674 8075
= 8076 7695
+ 17 7702
+ 7675 25
= 8078 8079
+ 5 113
= 7730 8081
all 8082
spec 34 5 2600
spec 8083 7656 8084
spec 8080 7660 8085
refl 8074
law 8087
subst 8077 8073 7662 8086 8088
+ 17 7695
+ 7674 25
= 8090 8091
spec 8083 7655 8084
spec 8092 8058 8093
subst 8072 8074 7663 8089 8094
refl 8068
law 8096
subst 8071 8067 7663 8095 8097
spec 8083 1 8084
spec 32 8059 8099
subst 8066 8068 7664 8098 8100
+ 7660 7790
+ 5 8102
+ 8054 7793
+ 17 8104
= 8105 25
= 8104 1
+ 7656 7659
+ 7655 8108
+ 1 8109
+ 7657 8110
+ 7675 8053
+ 7674 8112
+ 5 8113
+ 7676 8114
= 8115 1
+ 7657 8109
+ 1 8117
+ 7676 8113
+ 5 8119
= 8120 8
= 8119 1
+ 7657 8108
+ 7655 8123
+ 7676 8112
+ 7674 8125
= 8126 7695
+ 7676 7702
+ 7676 1
+ 7675 8129
= 8128 8130
+ 7715 1
+ 5 8132
= 7718 8133
all 8134
spec 34 7657 2600
spec 8135 7656 8136
spec 8131 7659 8137
refl 8124
law 8139
subst 8127 8123 8058 8138 8140
+ 7676 7695
+ 7674 8129
= 8142 8143
spec 8135 7655 8136
spec 8144 8108 8145
subst 8122 8124 8059 8141 8146
refl 8118
law 8148
subst 8121 8117 8059 8147 8149
+ 7676 8
+ 5 8129
= 8151 8152
spec 8135 1 8136
spec 8153 8109 8154
subst 8116 8118 8060 8150 8155
+ 7659 7790
+ 7657 8157
+ 8053 7793
+ 7676 8159
= 8160 8129
= 8159 1
+ 7656 112
+ 7655 8163
+ 1 8164
+ 7658 8165
+ 7675 127
+ 7674 8167
+ 5 8168
+ 7677 8169
= 8170 1
+ 7658 8164
+ 1 8172
+ 7677 8168
+ 5 8174
= 8175 8
= 8174 1
+ 7658 8163
+ 7655 8178
+ 7677 8167
+ 7674 8180
= 8181 7695
+ 7677 7702
+ 7675 7711
= 8183 8184
* 112 564
+ 8186 8
+ 8186 1
+ 5 8188
= 8187 8189
all 8190
spec 34 7658 2600
spec 8191 7656 8192
spec 8185 112 8193
refl 8179
law 8195
subst 8182 8178 8108 8194 8196
+ 7677 7695
+ 7674 7711
= 8198 8199
spec 8191 7655 8192
spec 8200 8163 8201
subst 8177 8179 8109 8197 8202
refl 8173
law 8204
subst 8176 8172 8109 8203 8205
+ 7677 8
+ 5 7711
= 8207 8208
spec 8191 1 8192
spec 8209 8164 8210
subst 8171 8173 8110 8206 8211
+ 112 7790
+ 7658 8213
+ 127 7793
+ 7677 8215
= 8216 7711
= 8215 1
+ 112 7789
+ 1 8219
+ 127 7792
+ 5 8221
= 8222 8
= 8221 1
+ 112 7656
+ 7655 8225
+ 127 7675
+ 7674 8227
= 8228 7695
= 128 6566
spec 15 112 2600
spec 8230 7656 8231
refl 8226
law 8233
subst 8229 8225 8163 8232 8234
+ 127 7695
+ 7674 128
= 8236 8237
+ 251 8
+ 5 297
= 8239 8240
all 8241
spec 34 112 2600
spec 8242 7655 8243
spec 8238 7656 8244
subst 8224 8226 8164 8235 8245
refl 8220
law 8247
subst 8223 8219 8164 8246 8248
+ 127 8
+ 5 128
= 8250 8251
spec 8242 1 8243
spec 8252 7789 8253
subst 8218 8220 8165 8249 8254
refl 8214
law 8256
subst 8217 8213 8165 8255 8257
+ 8053 1
+ 7677 128
= 8259 8260
+ 8186 5
+ 8262 1
= 8263 8187
all 8264
spec 23 7658 2600
spec 8265 112 8266
spec 8261 7790 8267
subst 8162 8214 8166 8258 8268
subst 8162 8166 8110 8212 8269
refl 8158
law 8271
subst 8161 8157 8110 8270 8272
+ 8054 1
+ 7676 8259
= 8274 8275
spec 7720 7659 7721
spec 8276 7790 8277
subst 8107 8158 8111 8273 8278
subst 8107 8111 8060 8156 8279
refl 8103
law 8281
subst 8106 8102 8060 8280 8282
+ 8055 1
+ 17 8274
= 8284 8285
spec 7732 7660 7733
spec 8286 7790 8287
subst 8057 8103 8061 8283 8288
subst 8057 8061 7664 8101 8289
+ 7661 6391
+ 8055 7644
= 8292 8284
= 7644 1
* 7782 1
* 7786 5
= 8296 1
* 7781 1
+ 55 8298
* 7785 5
+ 217 8300
= 8301 1
+ 1 8298
+ 5 8300
= 8304 8
= 8300 1
* 7654 1
+ 8307 7989
* 7673 5
* 436 5
+ 8309 8310
= 8311 1
+ 7655 7989
+ 7674 8310
= 8314 7695
* 436 1
= 8316 8002
spec 66 251 2600
spec 8317 1 8318
refl 8313
law 8320
subst 8315 7989 7656 8319 8321
+ 1 8310
= 8311 8323
= 8309 1
* 127 7656
* 251 7675
= 8327 1
* 2785 251
* 7658 1
* 5 7989
= 8330 8331
spec 86 1 2600
spec 85 127 8333
spec 8332 251 8334
* 127 1
* 8336 251
* 251 5
* 8338 436
= 8339 8002
= 7989 7656
spec 66 127 2600
spec 8341 1 8342
refl 8337
law 8344
subst 8340 8336 2785 8343 8345
= 1 8339
* 8338 1
* 251 59
= 8348 8349
* 8310 1
* 436 59
= 8351 8352
all 8353
spec 86 127 2600
spec 8354 1 8355
spec 8350 251 8356
subst 8347 8337 8326 8357 8345
subst 8328 8337 8329 8346 8358
subst 8328 8329 7655 8335 8359
* 127 7989
* 251 8310
= 8362 7989
refl 8361
law 8364
subst 8363 7989 7656 8319 8365
* 7673 1
* 251 8316
= 8367 8368
spec 8354 251 8355
spec 8369 1 8370
subst 8325 8361 8326 8366 8371
subst 8325 8326 7655 8360 8372
refl 8308
law 8374
subst 8324 8307 7655 8373 8375
subst 8312 8313 7789 8322 8376
* 7785 1
+ 8367 8316
= 8378 8379
* 7945 1
* 7714 1
+ 8382 59
= 8381 8383
all 8384
spec 80 7654 2600
spec 8385 251 8386
spec 8380 1 8387
subst 8306 8308 7789 8377 8388
refl 8303
law 8390
subst 8305 8298 7789 8389 8391
+ 1 8300
= 8301 8393
refl 8299
law 8395
subst 8394 55 1 3578 8396
subst 8302 8303 7790 8392 8397
* 7786 1
+ 55 8378
= 8399 8400
spec 7996 7781 7997
spec 8401 1 8402
subst 8297 8299 7790 8398 8403
= 7644 64
subst 8405 5794 7782 8036 7647
subst 8294 8295 7790 8404 8406
refl 8291
law 8408
subst 8293 6391 7790 8407 8409
+ 1 7644
= 7652 8411
= 7640 1
= 7640 6566
= 7639 1
= 7639 70
refl 7633
law 8417
subst 8416 5794 7782 8036 8418
subst 8415 7816 7668 7862 8419
refl 7634
law 8421
subst 8414 7633 7668 8420 8422
subst 8413 7698 7661 7736 8423
+ 7634 6391
refl 8425
law 8426
subst 8412 7634 7661 8424 8427
subst 7653 8291 8052 8410 8428
subst 7653 8052 7664 8290 8429
subst 7653 7664 7627 8051 8430
subst 7642 6391 17 7651 8431
subst 7632 7634 436 7638 8432
mp 7628 7629 8433
intro 8434
mp 7625 2600 8435
intro 8436
gen 8437
mp 7620 2600 8438
intro 8439
dne 8440
mp 7617 2600 8441
intro 8442
gen 8443
mp 267 7612 8444
intro 8445
dne 8446
mp 1369 7606 8447
intro 8448
intro 8449
intro 8450
gen 8451
gen 8452
gen 8453
gen 8454
gen 8455
mp 1379 7599 8456
intro 8457
* 127 112
+ 8459 17
* 1550 8460
+ 112 8461
= 8462 1
* 5 112
* 1 8464
* 17 112
* 1 8466
* 112 112
* 17 8468
* 1 8469
+ 17 8466
+ 5 8471
+ 8470 8472
+ 8467 8473
+ 8465 8474
+ 64 8475
* 5 8460
+ 8477 112
* 8478 234
+ 8479 17
= 1 8480
= 8480 1
+ 8470 8471
+ 8467 8483
+ 8465 8484
+ 64 8485
+ 8486 5
* 5 17
* 17 127
* 5 8489
* 112 127
* 5 8491
* 127 127
* 112 8493
* 5 8494
+ 112 8491
+ 8495 8496
+ 8492 8497
+ 8490 8498
+ 8488 8499
+ 8500 17
= 8501 1
+ 8485 5
+ 64 8503
+ 8499 17
+ 8488 8505
+ 8488 1
= 8506 8507
= 8505 1
+ 8484 5
+ 8465 8510
+ 8498 17
+ 8490 8512
+ 8490 1
= 8513 8514
= 8512 1
+ 8483 5
+ 8467 8517
+ 8497 17
+ 8492 8519
+ 8492 1
= 8520 8521
= 8519 1
+ 8471 5
+ 8470 8524
+ 8496 17
+ 8495 8526
+ 8495 1
= 8527 8528
= 8526 1
+ 5 8466
+ 17 8531
+ 112 25
+ 17 113
= 8533 8534
all 8252
spec 34 17 2600
spec 8536 5 8537
spec 8535 8466 8538
+ 8466 5
+ 17 8540
+ 8491 17
+ 112 8542
= 8543 113
+ 8491 1
+ 1 8491
= 8545 8546
spec 15 8466 2600
spec 8547 5 8548
refl 8541
law 8550
subst 8544 8540 8531 8549 8551
+ 8496 1
+ 112 8545
= 8553 8554
+ 5295 1
= 8556 8250
all 8557
spec 23 17 2600
spec 8558 8466 8559
spec 8555 5 8560
subst 8530 8541 8532 8552 8561
subst 8530 8532 8472 8539 8562
refl 8525
law 8564
subst 8529 8524 8472 8563 8565
+ 8497 1
+ 8495 8553
= 8567 8568
* 251 251
* 127 8570
* 17 8571
+ 8572 5
+ 8573 1
+ 8572 8
= 8574 8575
all 8576
spec 23 8470 2600
spec 8577 8471 8578
spec 8569 5 8579
subst 8523 8525 8473 8566 8580
refl 8518
law 8582
subst 8522 8517 8473 8581 8583
+ 8498 1
+ 8492 8567
= 8585 8586
* 17 7654
+ 8588 5
+ 8589 1
+ 8588 8
= 8590 8591
all 8592
spec 23 8467 2600
spec 8593 8483 8594
spec 8587 5 8595
subst 8516 8518 8474 8584 8596
refl 8511
law 8598
subst 8515 8510 8474 8597 8599
+ 8499 1
+ 8490 8585
= 8601 8602
* 112 251
* 17 8604
+ 8605 5
+ 8606 1
+ 8605 8
= 8607 8608
all 8609
spec 23 8465 2600
spec 8610 8484 8611
spec 8603 5 8612
subst 8509 8511 8475 8600 8613
refl 8504
law 8615
subst 8508 8503 8475 8614 8616
+ 8500 1
+ 8488 8601
= 8618 8619
+ 8540 1
+ 8466 8
= 8621 8622
all 8623
spec 23 64 2600
spec 8624 8485 8625
spec 8620 5 8626
subst 8502 8504 8476 8617 8627
= 8480 42
= 8479 1
+ 8467 17
+ 64 8631
+ 51 112
* 8632 8633
+ 8492 112
+ 8488 8635
* 8636 7974
= 8637 1
+ 64 8465
+ 8639 8484
+ 8488 8490
+ 8641 1
+ 8488 8514
= 8642 8643
spec 8624 8465 8625
spec 8644 8484 8645
* 64 8633
* 8631 8633
+ 8647 8648
* 8488 7974
* 8635 7974
+ 8650 8651
= 8652 1
+ 8639 8648
+ 8641 8651
= 8655 8642
= 8651 1
+ 8467 8470
+ 8658 8471
+ 8492 8495
+ 8660 1
+ 8492 8528
= 8661 8662
spec 8593 8470 8594
spec 8663 8471 8664
* 8467 8633
* 17 8633
+ 8666 8667
* 8492 7974
* 112 7974
+ 8669 8670
= 8671 1
+ 8658 8667
+ 8660 8670
= 8674 8661
= 8670 1
+ 7829 8466
* 112 51
+ 8678 8491
= 8679 8546
spec 53 17 2600
refl 8677
law 8682
subst 8680 7829 17 8681 8683
* 112 216
+ 8678 1160
= 8685 8686
* 127 8
* 127 5
+ 8689 8336
= 8688 8690
all 8691
spec 74 17 2600
spec 8692 51 8693
spec 8687 112 8694
subst 8676 8677 8471 8684 8695
refl 8673
law 8697
subst 8675 8667 8471 8696 8698
+ 1 8670
= 8671 8700
= 8669 1
* 8467 51
* 8467 112
+ 8703 8704
* 8492 51
* 8492 127
+ 8706 8707
= 8708 1
+ 8467 8704
+ 8492 8707
= 8711 8521
= 8707 1
* 8466 112
* 1 8714
* 8491 127
* 5 8716
= 8717 59
* 8491 1
* 112 8336
= 8719 8720
* 8689 1
* 127 59
= 8722 8723
all 8724
spec 86 17 2600
spec 8725 112 8726
spec 8721 112 8727
refl 8715
law 8729
subst 8718 8714 8469 8728 8730
* 8492 1
* 5 8719
= 8732 8733
spec 85 8466 8333
spec 8734 112 8735
subst 8713 8715 8470 8731 8736
refl 8710
law 8738
subst 8712 8704 8470 8737 8739
+ 1 8707
= 8708 8741
spec 53 8467 2600
refl 8705
law 8744
subst 8742 8703 8467 8743 8745
subst 8709 8710 8658 8740 8746
* 8492 216
+ 8706 8732
= 8748 8749
* 8588 8
* 8588 5
* 8588 1
+ 8752 8753
= 8751 8754
all 8755
spec 74 8467 2600
spec 8756 51 8757
spec 8750 112 8758
subst 8702 8705 8658 8747 8759
refl 8668
law 8761
subst 8701 8666 8658 8760 8762
subst 8672 8673 8659 8699 8763
* 8635 1
+ 8732 1160
= 8765 8766
* 8589 1
+ 8753 59
= 8768 8769
all 8770
spec 80 8467 2600
spec 8771 17 8772
spec 8767 8633 8773
subst 8657 8668 8659 8764 8774
subst 8657 8659 8484 8665 8775
refl 8654
law 8777
subst 8656 8648 8484 8776 8778
+ 1 8651
= 8652 8780
= 8650 1
* 64 51
* 64 112
+ 8783 8784
* 8488 51
* 8488 127
+ 8786 8787
= 8788 1
+ 64 8784
+ 8488 8787
= 8791 8507
* 8488 1
* 5 70
= 8793 8794
spec 85 5 8333
spec 8795 112 8796
refl 8790
law 8798
subst 8792 8784 8465 8797 8799
+ 1 8787
= 8788 8801
spec 53 64 2600
refl 8785
law 8804
subst 8802 8783 64 8803 8805
subst 8789 8790 8639 8800 8806
* 8488 216
+ 8786 8793
= 8808 8809
* 8466 8
* 8466 5
* 8466 1
+ 8812 8813
= 8811 8814
all 8815
spec 74 64 2600
spec 8816 51 8817
spec 8810 112 8818
subst 8782 8785 8639 8807 8819
refl 8649
law 8821
subst 8781 8647 8639 8820 8822
subst 8653 8654 8640 8779 8823
* 8636 1
+ 8793 8765
= 8825 8826
* 8540 1
+ 8813 59
= 8828 8829
all 8830
spec 80 64 2600
spec 8831 8631 8832
spec 8827 8633 8833
subst 8638 8649 8640 8824 8834
subst 8638 8640 8486 8646 8835
* 8632 232
* 8636 234
= 8838 8825
= 234 1
+ 112 51
spec 8230 51 8231
= 1 8005
= 8005 1
+ 112 0
s 8845
= 8012 193
add0 112
law 8848
refl 8846
law 8850
subst 8847 8845 112 8849 8851
addS 112 0
law 8853
subst 8844 8846 232 8852 8854
refl 8841
law 8856
subst 8843 8841 232 8855 8857
subst 8840 8841 8633 8842 8858
refl 8837
law 8860
subst 8839 232 8633 8859 8861
* 1 234
= 8479 8863
= 8478 1
+ 64 8467
+ 8866 17
+ 8488 8492
+ 8868 1
+ 8488 8521
= 8869 8870
spec 8624 8467 8625
spec 8871 17 8872
= 8478 5479
= 8477 1
* 1 8531
* 5 25
+ 8488 59
= 8877 8878
spec 73 5 7880
spec 8879 8466 8880
= 8477 59
= 8460 1
= 8460 42
= 8336 2785
spec 66 112 2600
spec 8885 17 8886
refl 1348
law 8888
subst 8884 1254 8466 8887 8889
subst 8883 8540 8531 8549 8890
refl 1351
law 8892
subst 8882 1348 8531 8891 8893
subst 8875 8876 8866 8881 8894
refl 1352
law 8896
subst 8874 1351 8866 8895 8897
subst 8865 8867 8632 8873 8898
refl 1353
law 8900
subst 8864 1352 8632 8899 8901
subst 8630 8837 8634 8862 8902
subst 8630 8634 8486 8836 8903
refl 1354
law 8905
subst 8629 1353 8486 8904 8906
subst 8482 8487 8476 8628 8907
subst 8481 1354 8476 8908 8906
+ 8470 8531
+ 8467 8910
+ 8465 8911
+ 64 8912
+ 17 8913
+ 17 8491
+ 8495 8915
+ 8492 8916
+ 8490 8917
+ 8488 8918
+ 112 8919
= 8920 1
+ 17 8912
+ 64 8922
+ 112 8918
+ 8488 8924
= 8925 8507
= 8924 1
+ 17 8911
+ 8465 8928
+ 112 8917
+ 8490 8930
= 8931 8514
= 8930 1
+ 17 8910
+ 8467 8934
+ 112 8916
+ 8492 8936
= 8937 8521
= 8936 1
+ 8470 8532
+ 112 8915
+ 8495 8941
= 8942 8528
refl 8940
law 8944
subst 8943 8532 8472 8539 8945
+ 112 8528
+ 8495 113
= 8947 8948
spec 8536 8470 8537
spec 8949 8531 8950
subst 8939 8940 8473 8946 8951
refl 8935
law 8953
subst 8938 8934 8473 8952 8954
+ 112 8521
+ 8492 113
= 8956 8957
spec 8536 8467 8537
spec 8958 8910 8959
subst 8933 8935 8474 8955 8960
refl 8929
law 8962
subst 8932 8928 8474 8961 8963
+ 112 8514
+ 8490 113
= 8965 8966
spec 8536 8465 8537
spec 8967 8911 8968
subst 8927 8929 8475 8964 8969
refl 8923
law 8971
subst 8926 8922 8475 8970 8972
+ 112 8507
+ 8488 113
= 8974 8975
spec 8536 64 8537
spec 8976 8912 8977
subst 8921 8923 8476 8973 8978
= 8462 113
= 8461 1
* 1 112
+ 1 8982
+ 51 8983
* 8984 8531
* 5 127
+ 5 8986
+ 51 8987
* 8988 8915
= 8989 1
+ 8465 8658
+ 64 8991
+ 8531 8992
+ 8490 8660
+ 8488 8994
+ 8915 8995
= 8996 1
+ 8470 8466
+ 8467 8998
+ 8465 8999
+ 64 9000
+ 5 9001
+ 8495 8491
+ 8492 9003
+ 8490 9004
+ 8488 9005
+ 17 9006
= 9007 1
+ 5 9000
+ 64 9009
+ 17 9005
+ 8488 9011
= 9012 8507
= 9011 1
+ 5 8999
+ 8465 9015
+ 17 9004
+ 8490 9017
= 9018 8514
= 9017 1
+ 5 8998
+ 8467 9021
+ 17 9003
+ 8492 9023
= 9024 8521
+ 17 8528
+ 8495 25
= 9026 9027
spec 8083 8470 8084
spec 9028 8466 9029
refl 9022
law 9031
subst 9025 9021 8910 9030 9032
+ 17 8521
+ 8492 25
= 9034 9035
spec 8083 8467 8084
spec 9036 8998 9037
subst 9020 9022 8911 9033 9038
refl 9016
law 9040
subst 9019 9015 8911 9039 9041
+ 17 8514
+ 8490 25
= 9043 9044
spec 8083 8465 8084
spec 9045 8999 9046
subst 9014 9016 8912 9042 9047
refl 9010
law 9049
subst 9013 9009 8912 9048 9050
+ 17 8507
+ 8488 25
= 9052 9053
spec 8083 64 8084
spec 9054 9000 9055
subst 9008 9010 8913 9051 9056
+ 8466 8992
+ 5 9058
+ 8491 8995
+ 17 9060
= 9061 25
= 9060 1
+ 8466 8991
+ 64 9064
+ 8491 8994
+ 8488 9066
= 9067 8507
= 9066 1
+ 8466 8658
+ 8465 9070
+ 8491 8660
+ 8490 9072
= 9073 8514
= 9072 1
+ 8466 8470
+ 8467 9076
+ 8491 8495
+ 8492 9078
= 9079 8521
spec 8547 8470 8548
refl 9077
law 9082
subst 9080 9076 8998 9081 9083
+ 8491 8521
+ 8492 8545
= 9085 9086
+ 7654 8
+ 7654 1
+ 5 9089
= 9088 9090
all 9091
spec 34 8466 2600
spec 9092 8467 9093
spec 9087 8470 9094
subst 9075 9077 8999 9084 9095
refl 9071
law 9097
subst 9074 9070 8999 9096 9098
+ 8491 8514
+ 8490 8545
= 9100 9101
spec 9092 8465 9093
spec 9102 8658 9103
subst 9069 9071 9000 9099 9104
refl 9065
law 9106
subst 9068 9064 9000 9105 9107
+ 8491 8507
+ 8488 8545
= 9109 9110
spec 9092 64 9093
spec 9111 8991 9112
subst 9063 9065 9001 9108 9113
refl 9059
law 9115
subst 9062 9058 9001 9114 9116
+ 8915 1
+ 17 8545
= 9118 9119
spec 7732 8466 7733
spec 9120 8992 9121
subst 8997 9059 9002 9117 9122
subst 8997 9002 8913 9057 9123
* 51 8531
* 8983 8531
+ 9125 9126
* 51 8915
* 8987 8915
+ 9128 9129
= 9130 1
+ 8531 9126
+ 8915 9129
= 9133 9118
= 9129 1
+ 8465 8470
+ 8866 9136
+ 8490 8495
+ 8868 9138
= 9139 1
+ 8467 9136
+ 64 9141
+ 8492 9138
+ 8488 9143
= 9144 8507
+ 8492 8514
+ 8490 8521
= 9146 9147
+ 8588 1
+ 5 9149
= 8591 9150
all 9151
spec 34 8467 2600
spec 9152 8465 9153
spec 9148 8470 9154
refl 9142
law 9156
subst 9145 9141 8991 9155 9157
spec 8871 9136 8872
subst 9140 9142 8992 9158 9159
* 8982 8531
+ 8876 9161
* 5 8915
* 8986 8915
+ 9163 9164
= 9165 1
+ 8866 9161
+ 8868 9164
= 9168 8869
= 9164 1
* 8982 5
* 8982 8466
+ 9171 9172
* 8986 17
* 8986 8491
+ 9174 9175
= 9176 1
+ 8465 9172
+ 8490 9175
= 9179 8514
= 9175 1
* 112 8466
* 1 9182
* 127 8491
* 5 9184
= 9185 59
= 9184 1
* 1254 112
* 8459 127
= 9189 2785
refl 9188
law 9191
subst 9190 1254 8466 8887 9192
= 1 9189
* 8459 1
* 127 1160
= 9195 9196
all 8350
spec 86 112 2600
spec 9198 17 9199
spec 9197 112 9200
subst 9194 9188 9182 9201 9192
subst 9187 9188 8714 9193 9202
subst 9187 8714 8469 8728 9203
refl 9183
law 9205
subst 9186 9182 8469 9204 9206
* 8986 1
* 5 8336
= 9208 9209
spec 85 112 8333
spec 9210 8466 9211
subst 9181 9183 8470 9207 9212
refl 9178
law 9214
subst 9180 9172 8470 9213 9215
+ 1 9175
= 9176 9217
= 9174 1
* 1 148
* 5 146
= 9221 59
spec 8885 5 8886
refl 9220
law 9224
subst 9222 148 8464 9223 9225
spec 9210 5 9211
subst 9219 9220 8465 9226 9227
refl 9173
law 9229
subst 9218 9171 8465 9228 9230
subst 9177 9178 9136 9216 9231
* 8986 25
+ 9174 9208
= 9233 9234
* 17 251
* 9236 8
* 9236 5
* 9236 1
+ 9238 9239
= 9237 9240
all 9241
spec 74 8982 2600
spec 9242 5 9243
spec 9235 8466 9244
subst 9170 9173 9136 9232 9245
refl 9167
law 9247
subst 9169 9161 9136 9246 9248
+ 1 9164
= 9165 9250
refl 9162
law 9252
subst 9251 8876 8866 8881 9253
subst 9166 9167 9137 9249 9254
* 8987 1
+ 59 9208
= 9256 9257
spec 79 8982 7905
spec 9258 8531 9259
subst 9135 9162 9137 9255 9260
subst 9135 9137 8992 9160 9261
refl 9132
law 9263
subst 9134 9126 8992 9262 9264
+ 1 9129
= 9130 9266
= 9128 1
* 51 8466
+ 217 9269
* 51 8491
+ 2608 9271
= 9272 1
+ 5 9269
+ 17 9271
= 9275 25
spec 56 8466 2600
refl 9274
law 9278
subst 9276 9269 8466 9277 9279
+ 1 9271
= 9272 9281
spec 56 5 2600
refl 9270
law 9284
subst 9282 217 5 9283 9285
subst 9273 9274 8531 9280 9286
* 51 25
+ 2608 55
= 9288 9289
* 51 8
+ 217 55
= 9291 9292
all 9293
spec 74 51 2600
spec 9294 5 9295
spec 9290 8466 9296
subst 9268 9270 8531 9287 9297
refl 9127
law 9299
subst 9267 9125 8531 9298 9300
subst 9131 9132 8993 9265 9301
* 8988 1
+ 55 9256
= 9303 9304
spec 7996 8983 7997
spec 9305 8531 9306
subst 8990 9127 8993 9302 9307
subst 8990 8993 8913 9124 9308
* 8984 1348
* 8988 8460
= 9311 9303
refl 9310
law 9313
subst 9312 1348 8531 8891 9314
* 1 8460
= 8461 9316
= 1550 1
+ 8983 51
+ 8987 51
= 9320 1
+ 51 8982
+ 1 9322
+ 5 216
+ 51 8
= 9324 9325
spec 34 1 2600
spec 33 51 9327
spec 9326 8982 9328
+ 8982 51
+ 1 9330
+ 8986 51
+ 5 9332
= 9333 8
+ 8986 1
+ 1 8986
= 9335 9336
spec 15 8982 2600
spec 9337 51 9338
refl 9331
law 9340
subst 9334 9330 9322 9339 9341
+ 8987 1
+ 5 9335
= 9343 9344
spec 22 8982 7775
spec 9345 51 9346
subst 9321 9331 9323 9342 9347
subst 9321 9323 8984 9329 9348
s 8983
= 1 9320
+ 8983 0
s 9352
+ 8987 0
s 9354
= 9355 193
add0 8983
law 9357
refl 9353
law 9359
subst 9356 9352 8983 9358 9360
addS 8983 0
law 9362
subst 9321 9353 9350 9361 9363
refl 9319
law 9365
subst 9351 9319 9350 9364 9366
= 1550 193
= 1453 1
* 8633 1
* 7974 5
= 9371 1
+ 55 1160
+ 217 8689
= 9374 1
+ 1 1160
+ 5 8689
= 9377 8
spec 8885 1 8886
refl 9376
law 9380
subst 9378 1160 8982 9379 9381
+ 1 8689
= 9374 9383
refl 9373
law 9385
subst 9384 55 1 3578 9386
subst 9375 9376 8983 9382 9387
* 7974 1
+ 55 8336
= 9389 9390
spec 7996 112 7997
spec 9391 1 9392
subst 9372 9373 8983 9388 9393
= 1453 64
refl 1209
law 9396
subst 9395 232 8633 8859 9397
subst 9369 9370 8983 9394 9398
refl 1347
law 9400
subst 9368 1209 8983 9399 9401
subst 9318 9350 9319 9367 9402
subst 9318 9319 8984 9349 9403
refl 1349
law 9405
subst 9317 1347 8984 9404 9406
subst 8981 9310 8985 9315 9407
subst 8981 8985 8913 9309 9408
refl 1350
law 9410
subst 8980 1349 8913 9409 9411
subst 8463 8914 8476 8979 9412
subst 8463 8476 1354 8909 9413
gen 9414
gen 9415
gen 9416
gen 9417
mp 1359 8458 9418
intro 9419
imp 1328 7173
all 9421
imp 9422 89
all 9423
imp 9424 89
imp 204 9425
all 9426
spec 9426 1 2600
spec 92 1 2600
mp 92 9428 9429
intro 9430
imp 1208 7173
all 9432
imp 9433 89
all 9434
imp 9435 89
imp 1284 9436
imp 9426 9437
all 9438
imp 860 1337
all 9440
imp 9441 89
all 9442
imp 9443 89
imp 97 9444
ind 9426
* 6 112
s 9447
* 9448 1
* 326 0
s 9450
= 9449 9451
imp 9452 89
all 9453
imp 9454 89
imp 860 9455
all 9456
spec 9442 0 2600
spec 181 1 2600
imp 97 186
imp 1123 9460
= 233 17
imp 9462 89
all 9463
imp 9464 89
imp 108 4351
imp 9465 9466
all 9467
spec 125 193 2600
spec 9468 0 9469
spec 9461 1 9470
mp 860 9471 2600
spec 97 1 2600
mp 97 9472 9473
mp 180 9459 9474
intro 9475
dne 9476
intro 9477
gen 9478
mp 9457 9458 9479
intro 9480
intro 9481
mp 9445 9446 9482
spec 6350 5 6351
mp 102 9484 6353
mp 1284 9485 2600
mp 204 2600 9486
= 7 234
imp 9488 89
all 9489
imp 9490 89
* 5829 17
s 9492
= 7183 9493
imp 9494 89
all 9495
imp 9496 89
imp 9491 9497
all 9498
imp 9499 89
all 9500
imp 9501 89
* 1289 5
= 9503 7394
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
all 9508
= 113 112
imp 9510 89
all 9511
imp 9512 89
* 1403 5
= 9514 7405
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
imp 7164 9521
imp 7333 9522
imp 5827 9523
imp 5820 9524
imp 5363 5877
imp 1151 9526
all 9527
* 1569 5
s 7430
= 9529 9530
imp 9531 89
all 9532
imp 9533 89
imp 9534 89
all 9535
imp 9536 89
imp 1284 9537
imp 5958 9538
imp 9528 9539
imp 5873 9540
all 9541
= 216 564
imp 9543 89
all 9544
imp 9545 89
= 59 302
imp 9547 89
all 9548
imp 9549 89
imp 1269 9550
imp 1151 9551
all 9552
* 1601 5
* 5068 1
s 9555
= 9554 9556
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
imp 1284 9563
imp 1280 9564
imp 9553 9565
imp 9546 9566
all 9567
all 9568
spec 1305 112 2600
spec 9569 17 9570
spec 9542 17 9571
spec 9525 5 9572
mp 1265 9573 2600
mp 1276 9574 2600
spec 92 17 2600
mp 9513 9575 9576
mp 1622 9577 2600
* 7535 17
s 9579
= 7567 9580
imp 9581 89
all 9582
imp 9583 89
imp 256 9584
all 9585
imp 9586 89
all 9587
imp 9588 89
= 7 437
imp 9590 89
all 9591
imp 9592 89
* 6102 1
* 6130 17
s 9595
= 9594 9596
imp 9597 89
all 9598
imp 9599 89
imp 9593 9600
all 9601
imp 9602 89
all 9603
imp 9604 89
* 127 9580
+ 9606 17
* 7535 9607
s 9608
= 7567 9609
imp 9610 89
all 9611
imp 9612 89
imp 256 9613
all 9614
* 17 7394
+ 9616 1
spec 9603 9617 2600
* 1601 1
= 9619 5
imp 9620 89
all 9621
imp 9622 89
s 7644
* 7232 9624
* 112 9624
+ 9626 5
* 5829 9627
s 9628
= 1 9609
* 7535 1
s 9631
* 127 9632
+ 9633 1
* 7535 9634
s 9635
* 7537 9632
= 9636 9637
* 6130 1
s 9639
* 5 9640
+ 9641 1
* 6130 9642
s 9643
* 6130 5
s 9645
* 9646 9640
= 9644 9647
all 9648
spec 1316 5829 2600
spec 9649 112 9650
spec 9638 5 9651
refl 9629
law 9653
subst 9630 9629 9625 9652 9654
= 1 127
imp 9656 89
* 7537 9580
= 7567 9658
imp 9659 89
all 9660
imp 9661 89
* 6130 251
s 9663
= 9619 9664
imp 9665 89
all 9666
imp 9667 89
* 9664 5
= 9619 9669
imp 9670 89
all 9671
imp 9672 89
imp 9668 9673
= 7487 17
imp 9675 89
all 9676
imp 9677 89
= 7487 69
imp 9679 89
all 9680
imp 9681 89
imp 9678 9682
all 9683
* 193 436
s 9685
spec 1171 9686 2600
spec 9684 7232 9687
spec 9674 9624 9688
= 7 251
imp 9690 89
all 9691
imp 9692 89
= 9594 9664
imp 9694 89
all 9695
imp 9696 89
imp 7564 9697
spec 9698 1 2600
spec 209 127 7116
spec 1174 1 2600
spec 1173 127 9701
mp 256 9702 2600
mp 5219 9700 9703
mp 9657 9704 2600
mp 9693 9699 9705
mp 7571 9689 9706
mp 9662 2600 9707
intro 9708
* 6130 112
s 9710
* 9664 9711
= 9594 9712
imp 9713 89
all 9714
imp 9715 89
subst 2719 1 127 2600 3011
* 692 1
= 9718 5
imp 9719 89
all 9720
imp 9721 89
* 9624 7232
= 1 9658
* 7537 1
* 1 7537
= 9725 9726
spec 66 7232 2600
spec 9727 9624 9728
refl 9625
law 9730
subst 9724 9625 9723 9729 9731
* 5038 1
= 9733 9580
imp 9734 89
all 9735
imp 9736 89
= 9718 9711
imp 9738 89
all 9739
imp 9740 89
* 9711 5
= 9718 9742
imp 9743 89
all 9744
imp 9745 89
imp 9741 9746
* 707 697
s 9748
* 9749 1
= 9750 17
imp 9751 89
all 9752
imp 9753 89
= 9750 69
imp 9755 89
all 9756
imp 9757 89
imp 9754 9758
all 9759
spec 1171 1001 2600
spec 9760 9624 9761
spec 9747 7232 9762
* 1001 17
= 9764 9624
spec 9735 17 2600
mp 9765 9766 2600
intro 9767
mp 9737 9763 9768
subst 9722 9723 9625 9732 9769
subst 9716 127 1 9717 9770
mp 9662 2600 9771
intro 9772
mp 9657 9709 9773
intro 9774
dne 9775
subst 9623 9625 9629 9655 9776
intro 9777
gen 9778
mp 9615 9618 9779
intro 9780
mp 9605 2600 9781
intro 9782
gen 9783
mp 9506 2600 9784
intro 9785
dne 9786
mp 9589 2600 9787
intro 9788
gen 9789
mp 9509 9578 9790
intro 9791
dne 9792
mp 9502 2600 9793
intro 9794
gen 9795
mp 9424 9487 9796
intro 9797
dne 9798
intro 9799
intro 9800
gen 9801
mp 9439 9483 9802
mp 9427 9431 9803
intro 9804
intro 9805
gen 9806
gen 9807
mp 1346 9420 9808
intro 9809
s 148
* 17 9811
+ 9812 5
* 112 9813
s 9814
= 9815 1
* 17 17
* 5 9817
* 1 9818
* 1 17
+ 9820 8488
+ 9819 9821
+ 51 9822
s 1254
* 9824 9811
= 1 9825
= 9825 1
+ 51 8488
+ 51 9820
* 9828 9829
+ 51 8466
+ 51 8464
* 9831 9832
= 9833 1
+ 9819 8488
+ 9829 9835
* 5 8469
+ 9837 8466
+ 9832 9838
= 9839 1
+ 9820 9835
+ 51 9841
+ 8464 9838
+ 51 9843
= 9844 216
+ 9837 1
+ 8464 9846
+ 8464 1
+ 9837 9848
= 9847 9849
+ 8489 8
+ 8489 1
+ 5 9852
= 9851 9853
all 9854
spec 34 9820 2600
spec 9855 9819 9856
spec 9850 8488 9857
refl 9842
law 9859
subst 9845 9841 9822 9858 9860
+ 9832 1
+ 51 9848
= 9862 9863
+ 7992 1
= 9865 9325
all 9866
spec 23 51 2600
spec 9867 9820 9868
spec 9864 9835 9869
subst 9840 9842 9823 9861 9870
* 51 9829
* 8488 9829
+ 9872 9873
* 51 9832
* 8466 9832
+ 9875 9876
= 9877 1
+ 9829 9873
+ 9832 9876
= 9880 9862
= 9876 1
+ 8488 9819
+ 8466 1
+ 1 8466
= 9884 9885
spec 15 8488 2600
spec 9886 9819 9887
* 8488 9820
+ 8786 9889
* 8466 51
* 8466 8464
+ 9891 9892
= 9893 1
+ 8488 9889
+ 8466 9892
= 9896 9884
= 9892 1
* 1 9817
* 5 9899
* 5 8468
* 17 9901
= 9902 1
* 64 9817
spec 8795 9817 8796
* 59 9817
* 69 8468
* 1 8468
= 9907 9908
= 70 9820
spec 66 5 2600
spec 9910 1 9911
refl 9906
law 9913
subst 9909 59 64 9912 9914
= 1 9907
* 148 1
* 112 59
= 9917 9918
all 9919
spec 86 5 2600
spec 9920 1 9921
spec 84 9817 9922
subst 9916 9906 9900 9923 9914
subst 9903 9906 9904 9915 9924
subst 9903 9904 9819 9905 9925
* 17 9820
* 5 9927
* 112 8464
* 17 9929
= 9930 70
= 9929 1
* 9820 17
* 8464 1
* 5 1160
= 9934 9935
spec 85 17 8333
spec 9936 17 9937
* 70 17
* 148 112
= 9940 8982
= 1160 8982
spec 66 17 2600
spec 9942 1 9943
refl 9939
law 9945
subst 9941 70 9820 9944 9946
= 1 9940
spec 8725 1 8726
spec 9919 17 9949
subst 9948 9939 9927 9950 9946
subst 9932 9939 9933 9947 9951
subst 9932 9933 9899 9938 9952
refl 9928
law 9954
subst 9931 9927 9899 9953 9955
* 17 1160
= 8813 9957
spec 9920 17 9921
spec 9958 9820 9959
subst 9898 9928 9900 9956 9960
subst 9898 9900 9819 9926 9961
refl 9895
law 9963
subst 9897 9889 9819 9962 9964
+ 1 9892
= 9893 9966
spec 53 8488 2600
refl 9890
law 9969
subst 9967 8786 8488 9968 9970
subst 9894 9895 9883 9965 9971
* 8466 216
+ 9891 8813
= 9973 9974
* 8491 8
* 8491 5
+ 9977 8719
= 9976 9978
all 9979
spec 74 8488 2600
spec 9980 51 9981
spec 9975 9820 9982
subst 9882 9890 9883 9972 9983
subst 9882 9883 9835 9888 9984
refl 9879
law 9986
subst 9881 9873 9835 9985 9987
+ 1 9876
= 9877 9989
= 9875 1
* 51 51
* 51 9820
+ 9992 9993
* 51 8464
+ 9992 9995
= 9996 1
+ 51 9993
+ 51 9995
= 9999 216
spec 56 9820 2600
refl 9998
law 10002
subst 10000 9993 9820 10001 10003
+ 1 9995
= 9996 10005
spec 56 51 2600
refl 9994
law 10008
subst 10006 9992 51 10007 10009
subst 9997 9998 9829 10004 10010
* 51 216
+ 9992 55
= 10012 10013
spec 9294 51 9295
spec 10014 9820 10015
subst 9991 9994 9829 10011 10016
refl 9874
law 10018
subst 9990 9872 9829 10017 10019
subst 9878 9879 9836 9988 10020
* 9831 1
+ 55 8813
= 10022 10023
spec 7996 8488 7997
spec 10024 9829 10025
subst 9834 9874 9836 10021 10026
subst 9834 9836 9823 9871 10027
* 9828 1307
* 9831 9811
= 10030 10022
= 9811 1
+ 9820 51
+ 1 8464
= 9848 10034
spec 15 9820 2600
spec 10035 51 10036
s 9820
+ 8464 51
= 1 10039
= 10039 1
+ 9820 0
s 10042
+ 8464 0
s 10044
= 10045 193
add0 9820
law 10047
refl 10043
law 10049
subst 10046 10042 9820 10048 10050
addS 9820 0
law 10052
subst 10041 10043 10038 10051 10053
refl 10033
law 10055
subst 10040 10033 10038 10054 10056
= 9811 193
refl 1307
law 10059
subst 10058 70 9820 9944 10060
subst 10032 10038 10033 10057 10061
subst 10032 10033 9829 10037 10062
refl 10029
law 10064
subst 10031 1307 9829 10063 10065
* 1 9811
= 9825 10067
= 9824 1
+ 8488 51
spec 9886 51 9887
s 8488
+ 8466 51
= 1 10073
= 10073 1
+ 8488 0
s 10076
+ 8466 0
s 10078
= 10079 193
add0 8488
law 10081
refl 10077
law 10083
subst 10080 10076 8488 10082 10084
addS 8488 0
law 10086
subst 10075 10077 10072 10085 10087
refl 10070
law 10089
subst 10074 10070 10072 10088 10090
= 9824 193
spec 9942 5 9943
refl 1312
law 10094
subst 10092 69 8488 10093 10095
subst 10069 10072 10070 10091 10096
subst 10069 10070 9828 10071 10097
refl 1313
law 10099
subst 10068 1312 9828 10098 10100
subst 9827 10029 9830 10066 10101
subst 9827 9830 9823 10028 10102
subst 9826 1313 9823 10103 10100
+ 9822 51
+ 8464 8466
+ 9837 10106
+ 10107 51
= 10108 1
+ 51 9821
+ 9819 10110
+ 9837 216
+ 51 9846
= 10112 10113
* 17 8494
+ 10115 8
+ 10115 1
+ 5 10117
= 10116 10118
all 10119
spec 34 9819 2600
spec 10120 51 10121
spec 10114 9821 10122
+ 9821 51
+ 9819 10124
+ 10106 51
+ 9837 10126
= 10127 9846
= 10126 1
+ 9820 9828
+ 8464 216
= 10131 9863
spec 9855 51 9856
spec 10132 8488 10133
+ 9820 10070
+ 8464 10073
= 10136 9848
refl 10135
law 10138
subst 10137 10070 9828 10071 10139
+ 10106 1
+ 8464 9884
= 10141 10142
+ 8489 5
+ 10144 1
= 10145 9851
all 10146
spec 23 9820 2600
spec 10147 8488 10148
spec 10143 51 10149
subst 10129 10135 10130 10140 10150
subst 10129 10130 10110 10134 10151
refl 10125
law 10153
subst 10128 10124 10110 10152 10154
+ 10107 1
+ 9837 10141
= 10156 10157
+ 10115 5
+ 10159 1
= 10160 10116
all 10161
spec 23 9819 2600
spec 10162 9821 10163
spec 10158 51 10164
subst 10109 10125 10111 10155 10165
subst 10109 10111 9823 10123 10166
s 9822
= 1 10108
+ 9822 0
s 10170
+ 10107 0
s 10172
= 10173 193
add0 9822
law 10175
refl 10171
law 10177
subst 10174 10170 9822 10176 10178
addS 9822 0
law 10180
subst 10109 10171 10168 10179 10181
refl 10105
law 10183
subst 10169 10105 10168 10182 10184
= 9815 193
= 9814 1
* 1 8488
+ 10188 5
+ 1 10189
* 17 10190
* 5 8466
+ 10192 17
+ 5 10193
* 112 10194
= 10195 1
* 17 10189
+ 70 10197
* 112 10193
+ 148 10199
= 10200 1
+ 9820 10197
+ 8464 10199
= 10203 9848
= 10199 1
* 17 10188
+ 10206 69
* 112 10192
+ 10208 1254
= 10209 1
+ 9819 69
+ 9837 1254
= 10212 9846
refl 10211
law 10214
subst 10213 69 8488 10093 10215
+ 1 1254
= 10209 10217
= 10208 1
* 17 8488
* 1 10220
* 5 9182
= 10222 59
= 9182 1
* 8488 17
spec 9958 17 9959
* 69 17
= 9188 8982
refl 10227
law 10229
subst 10228 69 8488 10093 10230
= 1 9188
* 1254 1
* 112 70
= 10233 10234
spec 8725 5 8726
spec 10235 17 10236
subst 10232 10227 10220 10237 10230
subst 10224 10227 10225 10231 10238
subst 10224 10225 9818 10226 10239
refl 10221
law 10241
subst 10223 10220 9818 10240 10242
* 9820 8488
spec 9936 8488 9937
* 70 8488
* 148 8466
= 10247 8467
refl 10246
law 10249
subst 10248 70 9820 9944 10250
= 1 10247
spec 9919 8488 9949
subst 10252 10246 10206 10253 10250
subst 10219 10246 10244 10251 10254
subst 10219 10244 10221 10245 10255
subst 10219 10221 9819 10243 10256
refl 10207
law 10258
subst 10218 10206 9819 10257 10259
subst 10210 10211 9835 10216 10260
+ 10192 1
* 112 10262
+ 10208 1160
= 10263 10264
spec 8692 10188 8693
spec 10265 5 10266
subst 10205 10207 9835 10261 10267
refl 10202
law 10269
subst 10204 10197 9835 10268 10270
+ 1 10199
= 10200 10272
refl 10198
law 10274
subst 10273 70 9820 9944 10275
subst 10201 10202 9841 10271 10276
spec 8692 1 8693
spec 7842 10189 10278
subst 10196 10198 9841 10277 10279
subst 10196 9841 9822 9858 10280
= 9814 1160
= 9813 1
+ 10189 1
+ 10193 5
= 10285 1
+ 10188 13
+ 10192 8
+ 5 10262
= 10288 10289
* 17 8491
+ 10291 8
+ 10291 1
+ 5 10293
= 10292 10294
all 10295
spec 34 10188 2600
spec 10296 1 10297
spec 10290 5 10298
+ 10188 8
+ 10192 18
= 10301 10262
refl 10300
law 10303
subst 10302 8 13 8041 10304
+ 10193 1
+ 10192 25
= 10306 10307
+ 10291 5
+ 10309 1
= 10310 10292
all 10311
spec 23 10188 2600
spec 10312 5 10313
spec 10308 1 10314
subst 10286 10300 10287 10305 10315
subst 10286 10287 10190 10299 10316
= 9813 13
= 9812 1
* 5 9829
* 17 9832
= 10321 1
+ 5 10188
spec 7142 10188 7143
* 5 9820
+ 7826 10325
* 17 8464
+ 7829 10327
= 10328 1
+ 5 10325
+ 17 10327
= 10331 25
= 10327 1
* 64 17
spec 8795 17 8796
* 59 17
* 69 112
= 10337 8982
refl 10336
law 10339
subst 10338 59 64 9912 10340
= 1 10337
spec 84 17 9922
subst 10342 10336 10325 10343 10340
subst 10333 10336 10334 10341 10344
subst 10333 10334 10188 10335 10345
refl 10330
law 10347
subst 10332 10325 10188 10346 10348
+ 1 10327
= 10328 10350
refl 10326
law 10352
subst 10351 7826 5 7852 10353
subst 10329 10330 10323 10349 10354
spec 7859 9820 7860
subst 10322 10326 10323 10355 10356
subst 10322 10323 10189 10324 10357
= 9812 70
refl 1308
law 10360
subst 10359 1307 9829 10063 10361
subst 10319 10320 10189 10358 10362
refl 1309
law 10364
subst 10318 1308 10189 10363 10365
subst 10283 10284 10190 10317 10366
refl 1310
law 10368
subst 10282 1309 10190 10367 10369
subst 10187 10191 9822 10281 10370
refl 1311
law 10372
subst 10186 1310 9822 10371 10373
subst 9816 10168 10105 10185 10374
subst 9816 10105 9823 10167 10375
subst 9816 9823 1313 10104 10376
gen 10377
gen 10378
gen 10379
mp 1317 9810 10380
intro 10381
* 4366 5
* 1001 1
s 10384
= 10383 10385
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
= 58 251
imp 10393 89
all 10394
spec 5826 193 2600
spec 1142 1 2600
mp 1142 10396 10397
= 113 127
imp 10399 89
all 10400
imp 10401 89
imp 1520 186
imp 5669 10403
spec 9468 17 9469
spec 10404 112 10405
+ 193 5
= 10407 17
spec 1326 5 2600
+ 6 17
= 10410 1
+ 51 13
+ 168 5
= 1 10413
= 10413 1
+ 51 17
+ 10416 5
= 10417 1
+ 51 18
= 10419 216
refl 9325
law 10421
subst 10420 8 13 8041 10422
+ 10416 1
+ 51 25
= 10424 10425
spec 9867 5 9868
spec 10426 1 10427
subst 10418 9325 10412 10423 10428
= 10413 13
= 168 1
+ 5 51
spec 7142 51 7143
+ 17 51
= 1 10434
= 10434 1
+ 5 0
s 10437
+ 17 0
s 10439
= 10440 193
add0 5
law 10442
refl 10438
law 10444
subst 10441 10437 5 10443 10445
addS 5 0
law 10447
subst 10436 10438 6 10446 10448
refl 10432
law 10450
subst 10435 10432 6 10449 10451
subst 10431 10432 7992 10433 10452
refl 7
law 10454
subst 10430 6 7992 10453 10455
subst 10415 9865 10412 10429 10456
subst 10414 7 10412 10457 10455
+ 216 5
spec 9867 1 9868
spec 9866 5 10460
= 10410 42
= 6 1
+ 1 51
spec 15 1 2600
spec 14 51 10465
= 1 10432
= 10432 1
+ 1 0
s 10469
= 10438 193
add0 1
law 10472
refl 10470
law 10474
subst 10471 10469 1 10473 10475
addS 1 0
law 10477
subst 10468 10470 193 10476 10478
refl 10464
law 10480
subst 10467 10464 193 10479 10481
subst 10463 10464 216 10466 10482
refl 10407
law 10484
subst 10462 193 216 10483 10485
subst 10411 10459 10412 10461 10486
subst 10411 10412 7 10458 10487
subst 10411 7 17 2600 10488
mp 10408 10409 10489
intro 10490
mp 1328 10406 10491
mp 10402 10492 2600
mp 7164 10398 10493
* 5980 5
s 9733
= 10495 10496
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
* 4366 1
* 4365 4365
* 4365 10505
s 10506
= 10504 10507
imp 10508 89
all 10509
= 216 4365
imp 10511 89
all 10512
imp 10513 89
spec 1252 1285 2600
= 216 1453
imp 10516 89
all 10517
imp 10518 89
imp 1151 10519
imp 7341 10520
spec 1158 168 2600
spec 10521 251 10522
mp 7337 10523 7372
mp 5873 10524 2600
mp 10514 10515 10525
* 252 302
s 10527
* 10528 5
s 9718
= 10529 10530
imp 10531 89
all 10532
imp 10533 89
imp 10534 89
all 10535
imp 10536 89
* 234 17
* 234 5979
* 10538 10539
+ 10540 5
* 5980 10541
= 10542 10496
imp 10543 89
all 10544
imp 10545 89
* 232 4365
* 4380 10547
+ 10548 1
spec 10535 10549 2600
* 4366 10549
* 1001 10548
s 10552
= 10551 10553
spec 10544 10548 2600
= 10542 1
* 4366 10548
+ 10557 10504
* 5980 10540
+ 10559 10495
= 10560 1
+ 10557 10507
* 5979 5979
* 5979 10563
s 10564
+ 10559 10565
= 10566 1
* 1402 10548
s 10568
+ 10557 10569
* 4937 10540
s 10571
+ 10559 10572
= 10573 1
+ 4366 1402
* 10575 10548
s 10576
+ 5980 4937
* 10578 10540
s 10579
* 1 10540
s 10581
= 10580 10582
= 1 5038
= 5038 1
+ 232 168
* 10586 436
s 10587
+ 234 232
* 10589 564
s 10590
= 10591 1
+ 4365 1402
s 10593
= 1 10578
+ 5980 1
+ 5979 1
s 10597
= 10596 10598
spec 11 4365 2600
spec 10599 1402 10600
refl 10575
law 10602
subst 10595 10575 10594 10601 10603
= 10591 193
* 10589 1
+ 1456 1209
= 10606 10607
+ 252 5
* 10609 1
+ 6582 59
= 10610 10611
all 10612
spec 80 232 2600
spec 10613 168 10614
spec 10608 436 10615
refl 10588
law 10617
subst 10605 10587 10593 10616 10618
subst 10592 10594 10575 10604 10619
* 1 564
s 10621
= 5038 10622
+ 232 17
s 10624
= 1 10589
addS 232 17
law 10627
refl 10586
law 10629
subst 10626 10586 10625 10628 10630
= 252 193
+ 234 112
= 1 10633
refl 10624
law 10635
subst 10634 10624 127 2600 10636
refl 234
law 10638
subst 10632 127 10624 10637 10639
subst 8004 10625 10586 10631 10640
refl 1001
law 10642
subst 10623 234 10586 10641 10643
subst 10585 10588 10575 10620 10644
subst 10584 1001 10575 10645 10643
refl 10577
law 10647
subst 10583 10575 1001 10646 10648
+ 10557 10568
s 10650
+ 10559 10571
s 10652
= 10653 193
= 1 10579
* 10578 1
* 5980 1
* 4937 1
+ 10657 10658
= 10656 10659
+ 10528 5
* 10661 1
* 10528 1
+ 10663 59
= 10662 10664
all 10665
spec 80 4366 2600
spec 10666 1402 10667
spec 10660 10548 10668
refl 10576
law 10670
subst 10655 10576 10650 10669 10671
refl 10651
law 10673
subst 10654 10650 10576 10672 10674
addS 10557 10568
law 10676
subst 10574 10651 10577 10675 10677
subst 10574 10577 10553 10649 10678
+ 10559 193
= 10566 10680
= 1 10571
= 10571 1
* 168 4380
* 436 10547
* 10684 10685
* 564 10539
* 1 10687
= 10688 10564
* 232 10538
= 1 10690
= 10690 1
* 232 340
* 234 4091
= 10694 1456
refl 10693
law 10696
subst 10695 340 436 2600 10697
+ 10192 8464
+ 8488 10699
+ 5 10700
= 1 10694
= 10694 1
+ 5 8488
* 8633 10704
* 7974 8471
= 10706 1
+ 10704 10699
+ 8471 1
+ 17 9884
= 10709 10710
spec 7732 8488 7733
spec 10711 10699 10712
* 51 10704
* 112 10704
+ 10714 10715
* 51 8471
* 127 8471
+ 10717 10718
= 10719 1
+ 10704 10715
+ 8471 10718
= 10722 10709
= 10718 1
+ 8464 10192
+ 1 8489
= 9852 10726
spec 15 8464 2600
spec 10727 10192 10728
* 112 8488
+ 148 10730
* 127 8466
+ 146 10732
= 10733 1
+ 8464 10730
+ 8489 10732
= 10736 9852
= 10732 1
* 5 1254
* 17 8459
= 10740 70
refl 10739
law 10742
subst 10741 1254 8466 8887 10743
* 8464 17
* 8489 1
* 17 8336
= 10746 10747
spec 9920 112 9921
spec 10748 17 10749
* 148 17
* 146 112
= 10752 8982
refl 10751
law 10754
subst 10753 148 8464 9223 10755
= 1 10752
* 146 1
* 127 70
= 10758 10759
spec 9198 5 9199
spec 10760 17 10761
subst 10757 10751 10730 10762 10755
subst 10738 10751 10745 10756 10763
subst 10738 10745 10739 10750 10764
subst 10738 10739 10192 10744 10765
refl 10735
law 10767
subst 10737 10730 10192 10766 10768
+ 1 10732
= 10733 10770
refl 10731
law 10772
subst 10771 148 8464 9223 10773
subst 10734 10735 10725 10769 10774
* 127 25
+ 146 8336
= 10776 10777
* 251 8
+ 8338 7989
= 10779 10780
all 10781
spec 74 112 2600
spec 10782 5 10783
spec 10778 8488 10784
subst 10724 10731 10725 10775 10785
subst 10724 10725 10699 10729 10786
refl 10721
law 10788
subst 10723 10715 10699 10787 10789
+ 1 10718
= 10719 10791
= 10717 1
* 51 8488
+ 217 10794
+ 2608 9269
= 10796 1
+ 5 10794
+ 17 9269
= 10799 25
spec 56 8488 2600
refl 10798
law 10802
subst 10800 10794 8488 10801 10803
+ 1 9269
= 10796 10805
refl 10795
law 10807
subst 10806 217 5 9283 10808
subst 10797 10798 10704 10804 10809
spec 9290 8488 9296
subst 10793 10795 10704 10810 10811
refl 10716
law 10813
subst 10792 10714 10704 10812 10814
subst 10720 10721 10708 10790 10815
spec 9391 10704 9392
subst 10707 10716 10708 10816 10817
subst 10707 10708 10701 10713 10818
* 8633 340
* 7974 4091
= 10821 9389
= 4091 1
* 10416 5
* 8633 17
= 10825 1
+ 217 69
+ 2608 1254
= 10828 1
+ 5 69
+ 17 1254
= 10831 25
refl 10830
law 10833
subst 10832 69 8488 10093 10834
= 10828 10217
refl 10827
law 10837
subst 10836 217 5 9283 10838
subst 10829 10830 10704 10835 10839
= 9370 9373
spec 7996 17 7997
spec 10841 5 10842
subst 10826 10827 10704 10840 10843
= 4091 9820
= 232 1
spec 5480 51 5481
= 1 8841
= 8841 1
= 8846 193
add0 17
law 10851
refl 10440
law 10853
subst 10850 10439 17 10852 10854
addS 17 0
law 10856
subst 10849 10440 168 10855 10857
refl 10434
law 10859
subst 10848 10434 168 10858 10860
subst 10846 10434 10416 10847 10861
refl 340
law 10863
subst 10845 168 10416 10862 10864
subst 10823 10824 10704 10844 10865
refl 10820
law 10867
subst 10822 340 10704 10866 10868
* 1 4091
= 10694 10870
subst 10871 232 8633 8859 10697
subst 10703 10820 10705 10869 10872
subst 10703 10705 10701 10819 10873
subst 10702 10693 10701 10874 10697
+ 5 8464
* 10416 10876
+ 17 8489
* 8633 10878
= 10879 1
+ 8488 10192
+ 10876 10881
+ 8466 10291
+ 10878 10883
= 10884 1
+ 8464 10881
+ 5 10886
+ 8489 10883
+ 17 10888
= 10889 25
= 10888 1
+ 8488 10725
+ 8489 10291
+ 8466 10893
= 10894 9884
refl 10892
law 10896
subst 10895 10725 10699 10729 10897
+ 8489 9884
+ 8466 9852
= 10899 10900
+ 8604 8
+ 8604 1
+ 5 10903
= 10902 10904
all 10905
spec 34 8464 2600
spec 10906 8488 10907
spec 10901 10192 10908
subst 10891 10892 10700 10898 10909
refl 10887
law 10911
subst 10890 10886 10700 10910 10912
+ 10878 1
+ 17 9852
= 10914 10915
spec 7732 8464 7733
spec 10916 10881 10917
subst 10885 10887 10701 10913 10918
* 51 10876
* 17 10876
+ 10920 10921
* 51 10878
* 112 10878
+ 10923 10924
= 10925 1
+ 10876 10921
+ 10878 10924
= 10928 10914
= 10924 1
+ 69 10327
* 112 8489
+ 1254 10932
= 10933 1
+ 8488 10327
+ 8466 10932
= 10936 9884
= 10932 1
* 8488 112
spec 9958 112 9959
* 1254 127
= 10941 2785
refl 10337
law 10943
subst 10942 69 8488 10093 10944
= 1 10941
spec 10235 112 10236
subst 10946 10337 10327 10947 10944
subst 10938 10337 10939 10945 10948
subst 10938 10939 10192 10940 10949
refl 10935
law 10951
subst 10937 10327 10192 10950 10952
+ 1 10932
= 10933 10954
refl 10931
law 10956
subst 10955 69 8488 10093 10957
subst 10934 10935 10881 10953 10958
* 112 25
+ 1254 1160
= 10960 10961
spec 8692 5 8693
spec 10962 8464 10963
subst 10930 10931 10881 10959 10964
refl 10927
law 10966
subst 10929 10921 10881 10965 10967
+ 1 10924
= 10925 10969
= 10923 1
+ 217 9995
* 51 8489
+ 2608 10973
= 10974 1
+ 5 9995
+ 17 10973
= 10977 25
spec 56 8464 2600
refl 10976
law 10980
subst 10978 9995 8464 10979 10981
+ 1 10973
= 10974 10983
refl 10972
law 10985
subst 10984 217 5 9283 10986
subst 10975 10976 10876 10982 10987
spec 9290 8464 9296
subst 10971 10972 10876 10988 10989
refl 10922
law 10991
subst 10970 10920 10876 10990 10992
subst 10926 10927 10882 10968 10993
spec 10841 10876 10842
subst 10880 10922 10882 10994 10995
subst 10880 10882 10701 10919 10996
* 10416 4380
* 8633 10538
= 10999 9370
= 10538 1
* 8633 5
* 7974 17
= 11003 1
+ 217 148
+ 2608 146
= 11006 1
+ 5 148
+ 17 146
= 11009 25
refl 11008
law 11011
subst 11010 148 8464 9223 11012
+ 1 146
= 11006 11014
refl 11005
law 11016
subst 11015 217 5 9283 11017
subst 11007 11008 10876 11013 11018
spec 9391 5 9392
subst 11004 11005 10876 11019 11020
= 10538 9820
refl 4380
law 11023
subst 11022 232 8633 8859 11024
subst 11001 11002 10876 11021 11025
refl 10998
law 11027
subst 11000 4380 10876 11026 11028
* 1 10538
= 10690 11030
refl 10684
law 11032
subst 11031 168 10416 10862 11033
subst 10692 10998 10877 11029 11034
subst 10692 10877 10701 10997 11035
subst 10692 10701 10693 10875 11036
subst 10692 10693 4365 10698 11037
subst 10691 10684 4365 11038 11033
* 5979 1
= 11040 10564
= 1 10687
= 10687 1
* 436 232
* 11044 4365
* 564 234
* 11046 5979
* 1 5979
= 11047 11048
* 564 1
= 11050 10621
spec 66 436 2600
spec 11051 232 11052
refl 11045
law 11054
subst 11049 11044 4365 11053 11055
= 1 11047
* 11046 1
* 564 1456
= 11058 11059
* 302 5
* 11061 1
* 302 59
= 11062 11063
all 11064
spec 86 436 2600
spec 11065 232 11066
spec 11060 4365 11067
subst 11057 11045 10685 11068 11055
subst 11043 11045 10505 11056 11069
refl 10685
law 11071
subst 11042 10685 10505 11070 11072
refl 10506
law 11074
subst 11041 10505 10685 11073 11075
subst 10689 4365 10684 11039 11076
* 10538 1
* 4937 11078
* 10690 11050
= 11079 11080
* 4983 59
* 302 1
* 1453 11083
= 11082 11084
all 11085
* 6578 59
* 3139 70
= 11087 11088
all 11089
all 11090
spec 1260 168 2600
spec 11091 436 11092
spec 11086 4380 11093
spec 11081 10547 11094
subst 10683 10686 10506 11077 11095
refl 10568
law 11097
subst 10682 10568 10506 11096 11098
refl 10562
law 11100
subst 10681 10506 10568 11099 11101
subst 10567 10570 10553 10679 11102
+ 10559 1
= 10560 11104
refl 10558
law 11106
subst 11105 10504 10507 2600 11107
subst 10561 10562 10553 11103 11108
+ 10540 1
* 5980 11110
+ 10559 10657
= 11111 11112
* 10528 8
+ 10529 10663
= 11114 11115
all 11116
spec 74 4366 2600
spec 11117 10548 11118
spec 11113 1 11119
subst 10556 10558 10553 11109 11120
mp 10554 10555 11121
intro 11122
mp 10546 10550 11123
intro 11124
mp 10537 2600 11125
intro 11126
gen 11127
mp 10510 10526 11128
intro 11129
dne 11130
mp 10503 2600 11131
intro 11132
gen 11133
mp 10395 10494 11134
intro 11135
dne 11136
mp 10392 2600 11137
intro 11138
gen 11139
mp 1283 2600 11140
intro 11141
dne 11142
intro 11143
intro 11144
intro 11145
intro 11146
gen 11147
gen 11148
gen 11149
gen 11150
mp 1306 10382 11151
intro 11152
* 8459 69
= 11154 1
* 112 83
* 112 69
* 127 11157
= 11158 1
* 112 8794
* 146 148
= 1 11161
spec 10760 70 10761
refl 1256
law 11164
subst 11162 1256 11160 11163 11165
= 11158 8336
= 11157 1
* 17 148
= 1 11169
= 11169 1
= 11169 70
refl 8794
law 11173
subst 11172 70 9820 9944 11174
subst 11171 10325 10188 10346 11175
subst 11170 8794 10188 11176 11174
* 17 64
= 10730 1
* 1 69
= 10739 59
refl 11180
law 11182
subst 11181 69 8488 10093 11183
* 9820 5
spec 9936 5 9937
* 70 5
= 10751 9820
refl 11187
law 11189
subst 11188 70 9820 9944 11190
= 1 10751
spec 9919 5 9949
subst 11192 11187 11178 11193 11190
subst 11179 11187 11185 11191 11194
subst 11179 11185 11180 11186 11195
subst 11179 11180 10188 11184 11196
= 11157 1160
refl 83
law 11199
subst 11198 59 64 9912 11200
subst 11168 11178 10188 11197 11201
subst 11168 10188 8794 11177 11202
refl 11156
law 11204
subst 11167 83 8794 11203 11205
subst 11159 11160 1256 11166 11206
spec 9197 59 9200
subst 11155 11156 1256 11207 11208
gen 11209
gen 11210
gen 11211
gen 11212
mp 1261 11153 11213
intro 11214
spec 1243 1 2600
mp 1151 11216 2600
* 168 1
* 17 9817
s 11219
= 11218 11220
imp 11221 89
all 11222
imp 11223 89
s 59
* 6 11225
= 11226 1247
spec 11222 11225 2600
s 64
* 193 11229
* 1 1
* 1 11231
s 11232
= 11230 11233
subst 2618 5 193 2600 2716
* 6 5
s 11236
* 4614 11237
= 11238 1
+ 11231 11232
+ 11231 11240
+ 11231 11241
+ 1 11242
+ 1 11243
+ 1 11244
+ 51 11245
+ 51 11246
* 193 193
* 193 11248
s 11249
* 6 6
* 6 11251
s 11252
= 1 11253
= 11253 1
+ 11246 51
+ 1245 1246
+ 1245 11257
+ 1245 11258
+ 5 11259
+ 5 11260
+ 5 11261
+ 51 11262
+ 11263 51
= 11264 1
+ 11245 51
+ 51 11266
+ 11262 51
+ 51 11268
= 11269 216
= 11268 1
+ 51 11244
+ 1 11272
spec 9326 11244 9328
+ 11244 51
+ 1 11275
+ 11261 51
+ 5 11277
= 11278 8
= 11277 1
+ 51 11243
+ 1 11281
spec 9326 11243 9328
+ 11243 51
+ 1 11284
+ 11260 51
+ 5 11286
= 11287 8
= 11286 1
+ 51 11242
+ 1 11290
spec 9326 11242 9328
+ 11242 51
+ 1 11293
+ 11259 51
+ 5 11295
= 11296 8
= 11295 1
+ 51 11241
+ 11231 11299
+ 1245 216
+ 1245 1
+ 51 11302
= 11301 11303
+ 9817 8
+ 9817 1
+ 5 11306
= 11305 11307
all 11308
spec 34 11231 2600
spec 11309 51 11310
spec 11304 11241 11311
+ 11241 51
+ 11231 11313
+ 11258 51
+ 1245 11315
= 11316 11302
= 11315 1
+ 51 11240
+ 11231 11319
spec 11304 11240 11311
+ 11240 51
+ 11231 11322
+ 11257 51
+ 1245 11324
= 11325 11302
= 11324 1
+ 51 11232
+ 11231 11328
spec 11304 11232 11311
+ 11232 51
+ 11231 11331
+ 1246 51
+ 1245 11333
= 11334 11302
+ 1246 1
+ 1 1246
= 11336 11337
spec 15 11232 2600
spec 11338 51 11339
refl 11332
law 11341
subst 11335 11331 11328 11340 11342
+ 11257 1
+ 1245 11336
= 11344 11345
+ 9817 5
+ 11347 1
= 11348 11305
all 11349
spec 23 11231 2600
spec 11350 11232 11351
spec 11346 51 11352
subst 11327 11332 11329 11343 11353
subst 11327 11329 11319 11330 11354
refl 11323
law 11356
subst 11326 11322 11319 11355 11357
+ 11258 1
+ 1245 11344
= 11359 11360
spec 11350 11240 11351
spec 11361 51 11362
subst 11318 11323 11320 11358 11363
subst 11318 11320 11299 11321 11364
refl 11314
law 11366
subst 11317 11313 11299 11365 11367
+ 11259 1
+ 1245 11359
= 11369 11370
spec 11350 11241 11351
spec 11371 51 11372
subst 11298 11314 11300 11368 11373
subst 11298 11300 11290 11312 11374
refl 11294
law 11376
subst 11297 11293 11290 11375 11377
+ 11260 1
+ 5 11369
= 11379 11380
spec 22 11242 7775
spec 11381 51 11382
subst 11289 11294 11291 11378 11383
subst 11289 11291 11281 11292 11384
refl 11285
law 11386
subst 11288 11284 11281 11385 11387
+ 11261 1
+ 5 11379
= 11389 11390
spec 22 11243 7775
spec 11391 51 11392
subst 11280 11285 11282 11388 11393
subst 11280 11282 11272 11283 11394
refl 11276
law 11396
subst 11279 11275 11272 11395 11397
+ 11262 1
+ 5 11389
= 11399 11400
spec 22 11244 7775
spec 11401 51 11402
subst 11271 11276 11273 11398 11403
subst 11271 11273 11246 11274 11404
refl 11267
law 11406
subst 11270 11266 11246 11405 11407
+ 11263 1
+ 51 11399
= 11409 11410
spec 9867 11245 9868
spec 11411 51 11412
subst 11265 11267 11247 11408 11413
s 11246
= 1 11264
+ 11246 0
s 11417
+ 11263 0
s 11419
= 11420 193
add0 11246
law 11422
refl 11418
law 11424
subst 11421 11417 11246 11423 11425
addS 11246 0
law 11427
subst 11265 11418 11415 11426 11428
refl 11256
law 11430
subst 11416 11256 11415 11429 11431
= 11253 193
= 11252 1
+ 1 11231
+ 1 11435
+ 51 11436
* 216 11437
+ 5 1245
+ 5 11439
+ 51 11440
* 7992 11441
= 11442 1
+ 1 11241
+ 11437 11444
+ 5 11258
+ 11441 11446
= 11447 1
+ 11436 11444
+ 51 11449
+ 11440 11446
+ 51 11451
= 11452 216
= 11451 1
+ 11435 11444
+ 1 11455
+ 11439 11446
+ 5 11457
= 11458 8
= 11457 1
+ 11231 11444
+ 1 11461
+ 1245 11446
+ 5 11463
= 11464 8
+ 1245 8
+ 5 11302
= 11466 11467
spec 11309 1 11310
spec 11468 11241 11469
refl 11462
law 11471
subst 11465 11461 11243 11470 11472
+ 11439 1
= 11474 11467
spec 22 11231 7775
spec 11475 11444 11476
subst 11460 11462 11244 11473 11477
refl 11456
law 11479
subst 11459 11455 11244 11478 11480
+ 11440 1
+ 5 11474
= 11482 11483
spec 22 11435 7775
spec 11484 11444 11485
subst 11454 11456 11245 11481 11486
refl 11450
law 11488
subst 11453 11449 11245 11487 11489
+ 11441 1
+ 51 11482
= 11491 11492
spec 9867 11436 9868
spec 11493 11444 11494
subst 11448 11450 11246 11490 11495
* 51 11437
* 1 11437
+ 11497 11498
* 51 11441
* 5 11441
+ 11500 11501
= 11502 1
+ 11437 11498
+ 11441 11501
= 11505 11491
= 11501 1
* 1 11436
+ 52 11508
* 5 11440
+ 7826 11510
= 11511 1
+ 1 11508
+ 5 11510
= 11514 8
= 11510 1
* 1 11435
+ 11231 11517
* 5 11439
+ 1245 11519
= 11520 11302
* 5 8
+ 1245 59
= 11522 11523
spec 73 1 7880
spec 11524 11231 11525
refl 11518
law 11527
subst 11521 11517 11240 11526 11528
spec 11524 11435 11525
subst 11516 11518 11241 11529 11530
refl 11513
law 11532
subst 11515 11508 11241 11531 11533
+ 1 11510
= 11511 11535
refl 11509
law 11537
subst 11536 52 1 3576 11538
subst 11512 11513 11444 11534 11539
spec 7894 11436 7895
subst 11507 11509 11444 11540 11541
refl 11504
law 11543
subst 11506 11498 11444 11542 11544
+ 1 11501
= 11502 11546
= 11500 1
* 51 11436
+ 9992 11549
* 51 11440
+ 9992 11551
= 11552 1
+ 51 11549
+ 51 11551
= 11555 216
= 11551 1
* 51 11435
+ 55 11558
* 51 11439
+ 217 11560
= 11561 1
+ 1 11558
+ 5 11560
= 11564 8
= 11560 1
* 51 11231
+ 55 11567
* 51 1245
+ 217 11569
= 11570 1
+ 1 11567
+ 5 11569
= 11573 8
spec 56 11231 2600
refl 11572
law 11576
subst 11574 11567 11231 11575 11577
+ 1 11569
= 11570 11579
refl 11568
law 11581
subst 11580 55 1 3578 11582
subst 11571 11572 11435 11578 11583
spec 9294 1 9295
spec 9293 11231 11585
subst 11566 11568 11435 11584 11586
refl 11563
law 11588
subst 11565 11558 11435 11587 11589
+ 1 11560
= 11561 11591
refl 11559
law 11593
subst 11592 55 1 3578 11594
subst 11562 11563 11436 11590 11595
spec 9293 11435 11585
subst 11557 11559 11436 11596 11597
refl 11554
law 11599
subst 11556 11549 11436 11598 11600
+ 1 11551
= 11552 11602
refl 11550
law 11604
subst 11603 9992 51 10007 11605
subst 11553 11554 11437 11601 11606
spec 10014 11436 10015
subst 11548 11550 11437 11607 11608
refl 11499
law 11610
subst 11547 11497 11437 11609 11611
subst 11503 11504 11445 11545 11612
spec 7996 1 7997
spec 7995 11437 11614
subst 11443 11499 11445 11613 11615
subst 11443 11445 11246 11496 11616
* 216 11248
* 7992 11251
= 11619 7993
= 11251 1
* 216 216
* 7992 7992
= 11623 1
+ 216 11435
spec 9866 11435 10460
* 1 216
+ 10012 11627
* 51 7992
* 5 7992
+ 11629 11630
= 11631 1
+ 216 11627
+ 7992 11630
= 11634 9865
= 11630 1
+ 52 11231
+ 7826 1245
+ 1 1245
= 11638 11639
refl 11637
law 11641
subst 11640 52 1 3576 11642
spec 7894 1 7895
subst 11636 11637 11435 11643 11644
refl 11633
law 11646
subst 11635 11627 11435 11645 11647
+ 1 11630
= 11631 11649
= 11629 1
+ 9992 217
= 11652 1
+ 51 55
+ 51 217
= 11655 216
refl 11654
law 11657
subst 11656 55 1 3578 11658
+ 1 217
= 11652 11660
refl 10013
law 11662
subst 11661 9992 51 10007 11663
subst 11653 11654 216 11659 11664
spec 10014 1 10015
subst 11651 10013 216 11665 11666
refl 11628
law 11668
subst 11650 10012 216 11667 11669
subst 11632 11633 11625 11648 11670
spec 7995 216 11614
subst 11624 11628 11625 11671 11672
subst 11624 11625 11437 11626 11673
* 216 193
* 7992 6
= 11676 7993
refl 11675
law 11678
subst 11677 193 216 10483 11679
* 1 6
= 11251 11681
refl 11248
law 11683
subst 11682 193 216 10483 11684
subst 11621 11675 11622 11680 11685
subst 11621 11622 11437 11674 11686
refl 11618
law 11688
subst 11620 11248 11437 11687 11689
* 1 11251
= 11252 11691
refl 11249
law 11693
subst 11692 193 216 10483 11694
subst 11434 11618 11438 11690 11695
subst 11434 11438 11246 11617 11696
refl 11250
law 11698
subst 11433 11249 11246 11697 11699
subst 11255 11415 11256 11432 11700
subst 11255 11256 11247 11414 11701
subst 11254 11250 11247 11702 11699
+ 51 216
+ 51 11435
* 11704 11705
+ 51 7992
+ 51 11439
* 11707 11708
= 11709 1
+ 1 11444
+ 51 11711
+ 11705 11712
+ 5 11446
+ 51 11714
+ 11708 11715
= 11716 1
+ 11435 11712
+ 51 11718
+ 11439 11715
+ 51 11720
= 11721 216
= 11720 1
+ 11231 11712
+ 1 11724
+ 1245 11715
+ 5 11726
= 11727 8
= 11726 1
+ 11231 11711
+ 51 11730
+ 1245 11714
+ 51 11732
= 11733 216
= 11732 1
spec 11468 11444 11469
subst 11735 11462 11244 11473 11736
refl 11731
law 11738
subst 11734 11730 11244 11737 11739
spec 11304 11711 11311
subst 11729 11731 11272 11740 11741
refl 11725
law 11743
subst 11728 11724 11272 11742 11744
spec 11475 11712 11476
subst 11723 11725 11273 11745 11746
subst 11723 11273 11246 11274 11747
refl 11719
law 11749
subst 11722 11718 11246 11748 11750
+ 11708 1
+ 51 11474
= 11752 11753
spec 9867 11435 9868
spec 11754 11712 11755
subst 11717 11719 11247 11751 11756
* 51 11705
* 216 11705
+ 11758 11759
* 51 11708
* 7992 11708
+ 11761 11762
= 11763 1
+ 11705 11759
+ 11708 11762
= 11766 11752
= 11762 1
+ 1 11240
+ 11705 11769
+ 5 11257
+ 11708 11771
= 11772 1
+ 11435 11769
+ 51 11774
+ 11439 11771
+ 51 11776
= 11777 216
= 11776 1
+ 11231 11769
+ 1 11780
+ 1245 11771
+ 5 11782
= 11783 8
spec 11468 11240 11469
refl 11781
law 11786
subst 11784 11780 11444 11785 11787
spec 11475 11769 11476
subst 11779 11781 11711 11788 11789
refl 11775
law 11791
subst 11778 11774 11711 11790 11792
spec 11754 11769 11755
subst 11773 11775 11712 11793 11794
* 1 11705
+ 11758 11796
* 5 11708
+ 11761 11798
= 11799 1
+ 11705 11796
+ 11708 11798
= 11802 11752
= 11798 1
+ 52 11517
+ 7826 11519
= 11806 1
+ 1 11517
+ 5 11519
= 11809 8
refl 11808
law 11811
subst 11810 11517 11240 11526 11812
+ 1 11519
= 11806 11814
refl 11805
law 11816
subst 11815 52 1 3576 11817
subst 11807 11808 11769 11813 11818
spec 7894 11435 7895
subst 11804 11805 11769 11819 11820
refl 11801
law 11822
subst 11803 11796 11769 11821 11823
+ 1 11798
= 11799 11825
= 11761 1
+ 9992 11558
+ 9992 11560
= 11829 1
+ 51 11558
+ 51 11560
= 11832 216
refl 11831
law 11834
subst 11833 11558 11435 11587 11835
= 11829 11591
refl 11828
law 11838
subst 11837 9992 51 10007 11839
subst 11830 11831 11705 11836 11840
spec 10014 11435 10015
subst 11827 11828 11705 11841 11842
refl 11797
law 11844
subst 11826 11758 11705 11843 11845
subst 11800 11801 11770 11824 11846
spec 7995 11705 11614
subst 11768 11797 11770 11847 11848
subst 11768 11770 11712 11795 11849
refl 11765
law 11851
subst 11767 11759 11712 11850 11852
+ 1 11762
= 11763 11854
refl 11760
law 11856
subst 11855 11758 11705 11843 11857
subst 11764 11765 11713 11853 11858
* 11707 1
+ 55 7993
= 11860 11861
spec 7996 216 7997
spec 11862 11705 11863
subst 11710 11760 11713 11859 11864
subst 11710 11713 11247 11757 11865
* 193 1
s 11867
* 11704 11868
* 11707 11237
= 11870 11860
= 11237 1
+ 11435 51
+ 11439 51
= 11874 1
+ 51 11231
+ 1 11876
spec 9326 11231 9328
+ 11231 51
+ 1 11879
+ 1245 51
+ 5 11881
= 11882 8
= 11302 11639
spec 15 11231 2600
spec 11884 51 11885
refl 11880
law 11887
subst 11883 11879 11876 11886 11888
spec 11475 51 11476
subst 11875 11880 11877 11889 11890
subst 11875 11877 11705 11878 11891
s 11435
= 1 11874
+ 11435 0
s 11895
+ 11439 0
s 11897
= 11898 193
add0 11435
law 11900
refl 11896
law 11902
subst 11899 11895 11435 11901 11903
addS 11435 0
law 11905
subst 11875 11896 11893 11904 11906
refl 11873
law 11908
subst 11894 11873 11893 11907 11909
= 11237 193
= 11236 1
* 216 1
* 7992 5
= 11914 1
+ 55 11231
+ 217 1245
= 11917 11639
refl 11916
law 11919
subst 11918 55 1 3578 11920
spec 7995 1 11614
subst 11915 11916 11435 11921 11922
= 11236 64
refl 11867
law 11925
subst 11924 193 216 10483 11926
subst 11912 11913 11435 11923 11927
refl 11868
law 11929
subst 11911 11867 11435 11928 11930
subst 11872 11893 11873 11910 11931
subst 11872 11873 11705 11892 11932
refl 11869
law 11934
subst 11871 11868 11705 11933 11935
* 1 11237
= 11238 11937
s 193
= 4614 1
+ 216 51
+ 7992 51
= 11942 1
+ 51 10464
+ 51 10432
= 11945 216
refl 11944
law 11947
subst 11946 10464 216 10466 11948
spec 9866 51 10460
subst 11943 11944 11704 11949 11950
s 216
= 1 11942
+ 216 0
s 11954
+ 7992 0
s 11956
= 11957 193
add0 216
law 11959
refl 11955
law 11961
subst 11958 11954 216 11960 11962
addS 216 0
law 11964
subst 11943 11955 11952 11963 11965
refl 11941
law 11967
subst 11953 11941 11952 11966 11968
= 4614 193
refl 11939
law 11971
subst 11970 193 216 10483 11972
subst 11940 11952 11941 11969 11973
subst 11940 11941 11704 11951 11974
* 11939 11868
refl 11976
law 11977
subst 11938 11939 11704 11975 11978
subst 11239 11869 11706 11936 11979
subst 11239 11706 11247 11866 11980
subst 11239 11247 11250 11703 11981
subst 11234 193 5 11235 11982
mp 11227 11228 11983
intro 11984
mp 11224 2600 11985
intro 11986
gen 11987
mp 196 11217 11988
intro 11989
dne 11990
intro 11991
gen 11992
mp 1253 11215 11993
intro 11994
spec 198 1 2600
= 0 1
imp 11997 89
imp 1151 11998
spec 189 0 2600
spec 11999 1 12000
mp 1151 12001 2600
subst 2719 1 0 2600 3011
mp 11997 12002 12003
intro 12004
mp 192 11996 12005
intro 12006
gen 12007
mp 1244 11995 12008
intro 12009
imp 1231 89
all 12011
= 6371 17
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
imp 1501 12017
imp 12018 89
imp 12019 89
all 12020
imp 12021 89
* 193 5
spec 1221 12023 2600
spec 12022 17 12024
imp 1509 89
all 12026
imp 12027 89
spec 12026 1 2600
imp 6378 1509
* 1286 1
+ 12031 5
= 12032 436
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
imp 4036 12037
imp 12038 89
imp 12039 4045
all 12040
= 1224 564
imp 12042 89
all 12043
imp 12044 89
imp 12045 89
imp 330 12046
imp 12047 89
= 564 332
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
imp 330 12053
imp 12054 89
imp 12048 12055
all 12056
all 12057
spec 1235 112 2600
spec 12058 17 12059
spec 12041 5 12060
spec 12030 1 12061
mp 1231 12062 2600
mp 339 12029 12063
intro 12064
mp 12028 2600 12065
intro 12066
gen 12067
mp 12012 12025 12068
intro 12069
dne 12070
gen 12071
gen 12072
gen 12073
mp 1242 12010 12074
intro 12075
mp 1230 2600 6517
intro 12077
dne 12078
mp 330 2600 12079
mp 1228 2600 2600
intro 12081
intro 12082
mp 1230 2600 12083
intro 12084
dne 12085
spec 266 1 2600
= 251 1
= 1 6530
subst 12089 1224 127 2600 6541
subst 12088 1224 332 6542 12090
mp 333 12087 12091
intro 12092
mp 268 2600 12093
intro 12094
gen 12095
mp 1227 12086 12096
intro 12097
dne 12098
mp 336 12080 12099
intro 12100
intro 12101
gen 12102
gen 12103
gen 12104
gen 12105
mp 1236 12076 12106
intro 12107
= 1210 168
imp 12109 89
all 12110
imp 12111 89
imp 12112 89
imp 1208 12113
imp 12114 89
imp 12115 89
all 12116
imp 12117 89
imp 1220 12118
all 12119
= 7 168
imp 12121 89
all 12122
imp 12123 89
+ 11218 5
= 12125 0
imp 12126 89
all 12127
imp 12128 89
imp 12129 89
imp 12124 12130
imp 12131 89
imp 12132 89
all 12133
imp 12134 89
ind 1220
+ 58 0
= 12137 0
imp 12138 89
all 12139
imp 12140 89
imp 12141 89
imp 1142 12142
imp 12143 89
spec 12133 0 2600
mp 1142 2600 10397
* 193 0
+ 12147 0
= 12148 0
spec 12139 0 2600
* 6 0
+ 12151 0
= 12152 1
mul0 193
law 12154
add0 12147
law 12156
subst 12153 12147 0 12155 12157
mp 12149 12150 12158
intro 12159
mp 12141 12146 12160
intro 12161
mp 12144 12145 12162
intro 12163
mp 12135 12136 12164
+ 1456 5
= 12166 232
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
imp 9491 12171
imp 12172 89
imp 12173 89
all 12174
imp 12175 89
mp 1214 2600 2600
intro 12177
intro 12178
mp 1216 2600 12179
intro 12180
dne 12181
+ 6582 5
= 12183 234
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
imp 256 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
= 6 232
imp 12194 89
= 4304 234
imp 12196 89
all 12197
imp 12198 89
+ 1456 168
= 12200 232
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
imp 12199 12205
imp 12206 89
spec 12191 6 2600
imp 10431 89
= 4309 5
imp 12210 89
all 12211
imp 12212 89
imp 12209 12213
imp 4351 12214
spec 210 6 2600
spec 12215 232 12216
mp 5690 12217 2600
mp 12195 12218 2600
mp 12199 2600 12219
+ 1209 6
= 12221 168
spec 12202 1 2600
+ 1453 168
= 12224 1
s 1210
s 6564
= 12227 193
refl 12226
law 12229
subst 12228 1210 17 2600 12230
addS 1209 5
law 12232
subst 12225 12226 168 12231 12233
mp 12222 12223 12234
intro 12235
mp 12204 12220 12236
intro 12237
mp 12207 12208 12238
intro 12239
mp 12193 2600 12240
intro 12241
+ 1456 0
= 12243 232
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
imp 7341 12248
imp 12249 89
spec 12191 0 2600
spec 1142 112 2600
mp 7341 2600 12252
* 232 193
+ 12254 0
= 12255 168
spec 12245 193 2600
+ 7010 0
= 12258 1
+ 1209 232
= 6851 1
+ 64 1
+ 64 168
= 12262 12263
= 1 234
= 1 168
refl 6
law 12267
subst 12266 6 232 2600 12268
refl 232
law 12270
subst 12265 232 6 12269 12271
+ 58 6
refl 12273
law 12274
subst 12264 6 232 12272 12275
subst 12261 12221 168 12234 12276
mulS 232 1
law 12278
add0 12254
law 12280
subst 12259 12254 12260 12279 12281
subst 12259 12260 168 12277 12282
mp 12256 12257 12283
intro 12284
mp 12247 12253 12285
intro 12286
mp 12250 12251 12287
intro 12288
mp 12193 2600 12289
intro 12290
mp 12195 12242 12291
intro 12292
dne 12293
mp 12193 2600 12294
intro 12295
gen 12296
mp 1213 12182 12297
intro 12298
dne 12299
intro 12300
mp 1216 2600 6740
intro 12302
dne 12303
mp 1208 12301 12304
mp 12176 2600 12305
intro 12306
gen 12307
mp 1219 2600 12308
intro 12309
dne 12310
intro 12311
gen 12312
mp 12120 12165 12313
gen 12314
mp 1222 12108 12315
intro 12316
= 8 232
imp 12318 89
all 12319
imp 12320 89
imp 12321 1190
imp 1151 12322
all 12323
imp 12324 1194
imp 12325 89
imp 12326 89
imp 1151 12327
imp 12328 89
imp 12329 89
all 12330
imp 12331 89
imp 1202 12332
all 12333
= 8 0
imp 12335 89
all 12336
imp 12337 89
imp 12338 1190
imp 1151 12339
all 12340
imp 12341 200
imp 12342 89
imp 12343 89
imp 1151 12344
imp 12345 89
imp 12346 89
all 12347
imp 12348 89
ind 1202
= 59 168
imp 12351 89
all 12352
imp 12353 89
imp 12338 12354
imp 1151 12355
all 12356
imp 102 89
imp 12357 12358
imp 12359 89
imp 12360 89
imp 1142 12361
imp 12362 89
spec 12347 193 2600
= 216 0
imp 12365 89
all 12366
imp 12367 89
spec 181 0 2600
imp 108 1151
imp 1147 12370
all 12371
spec 125 51 2600
spec 12372 1 12373
spec 12371 0 12374
mp 1151 12375 2600
mp 12338 12376 2600
mp 12368 12369 12377
intro 12378
dne 12379
intro 12380
intro 12381
gen 12382
mp 12357 2600 12383
mp 102 12384 6353
intro 12385
mp 12360 12146 12386
intro 12387
mp 12363 12364 12388
intro 12389
mp 12349 12350 12390
= 8 234
imp 12392 89
all 12393
imp 12394 89
imp 12395 1190
imp 1151 12396
all 12397
imp 1520 89
imp 12398 12399
imp 12400 89
imp 12401 89
imp 1151 12402
imp 12403 89
imp 12404 89
all 12405
imp 12406 89
* 5 168
= 216 12408
imp 12409 89
all 12410
imp 12411 89
* 17 232
= 59 12413
imp 12414 89
all 12415
imp 12416 89
imp 12321 12417
imp 1151 12418
all 12419
= 113 12408
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
imp 12420 12425
imp 12426 89
imp 12427 89
imp 12412 12428
imp 12429 89
spec 12405 11681 2600
= 216 168
imp 12432 89
all 12433
imp 12434 89
spec 1158 1 2600
spec 1157 6 12436
mp 1151 12437 2600
spec 1142 5 2600
mp 12435 12438 12439
mp 12412 2600 12440
imp 12266 89
= 70 112
imp 12443 89
all 12444
imp 12445 89
= 70 148
imp 12447 89
all 12448
imp 12449 89
imp 12446 12450
spec 1171 1 2600
spec 1170 5 12452
spec 12451 168 12453
imp 1269 1321
imp 1151 12455
spec 12456 1 2600
mp 1151 12457 2600
spec 1173 17 9701
spec 209 168 7116
mp 12321 12460 2600
mp 12442 12461 2600
mp 1208 12459 12462
mp 1186 12458 12463
mp 1190 12454 12464
mp 12417 2600 12465
intro 12466
= 64 12408
spec 12415 5 2600
= 9820 12413
subst 2719 1 168 2600 3011
* 1 232
= 1209 12472
spec 66 168 2600
spec 12473 5 12474
subst 12470 168 1 12471 12475
mp 12468 12469 12476
intro 12477
mp 12417 2600 12478
intro 12479
mp 12442 12467 12480
intro 12481
dne 12482
intro 12483
intro 12484
gen 12485
mp 12420 2600 12486
= 8 12408
imp 12488 89
all 12489
imp 12490 89
spec 5472 1 5473
spec 7283 11681 12492
mp 121 12493 2600
spec 1181 1 2600
spec 1180 6 12495
mp 12435 12496 12439
mp 12491 12494 12497
mp 12424 12487 12498
intro 12499
mp 12427 12441 12500
intro 12501
mp 12430 12431 12502
intro 12503
intro 12504
mp 121 2600 2600
intro 12506
intro 12507
mp 1195 2600 12508
intro 12509
dne 12510
mp 121 12505 12511
intro 12512
mp 1193 2600 2600
intro 12514
intro 12515
mp 1195 2600 12516
intro 12517
dne 12518
mp 1193 12513 12519
intro 12520
mp 1196 2600 2600
intro 12522
intro 12523
mp 1198 2600 12524
intro 12525
dne 12526
mp 1196 12521 12527
intro 12528
mp 1198 2600 5647
intro 12530
dne 12531
mp 1151 12529 12532
intro 12533
mp 1199 12534 2600
mp 12407 2600 12535
intro 12536
gen 12537
mp 1201 2600 12538
intro 12539
dne 12540
intro 12541
gen 12542
mp 12334 12391 12543
gen 12544
mp 1204 12317 12545
intro 12546
+ 7829 1
= 12548 69
imp 12549 89
all 12550
imp 12551 89
= 25 7829
imp 12553 89
all 12554
imp 12555 89
= 113 8678
imp 12557 89
all 12558
imp 12559 89
+ 8678 1
= 12561 5
imp 12562 89
all 12563
imp 12564 89
imp 12565 121
imp 12560 12566
spec 7284 7826 7285
spec 12567 59 12568
= 5 7826
spec 7123 7826 7124
= 1 7829
refl 7826
law 12573
subst 12572 7826 5 7852 12574
mp 12570 12571 12575
mp 12556 12569 12576
= 12561 148
imp 12578 89
all 12579
imp 12580 89
imp 1151 12581
imp 9513 12582
= 147 8689
imp 12584 89
all 12585
imp 12586 89
imp 108 12587
imp 7333 12588
all 12589
= 297 112
imp 12591 89
all 12592
imp 12593 89
* 251 17
+ 12595 1
= 12596 148
imp 12597 89
all 12598
imp 12599 89
imp 108 12600
imp 12594 12601
all 12602
all 12603
spec 157 5 2600
spec 12604 5 12605
spec 12590 51 12606
spec 12583 1 12607
mp 5682 12608 5684
mp 1151 12609 2600
mp 12552 12577 12610
intro 12611
gen 12612
gen 12613
mp 1182 12547 12614
intro 12615
+ 10434 1
= 12617 10432
imp 12618 89
all 12619
imp 12620 89
= 8556 18
imp 12622 89
all 12623
imp 12624 89
imp 12625 7281
all 12626
spec 166 5 2600
spec 12627 1 12628
spec 164 51 12629
= 169 10432
imp 12631 89
all 12632
imp 12633 89
= 12617 168
imp 12635 89
all 12636
imp 12637 89
+ 8841 1
= 12639 232
imp 12640 89
all 12641
imp 12642 89
= 12639 5
imp 12644 89
all 12645
imp 12646 89
imp 4351 12647
imp 12643 12648
+ 8005 1
= 12650 17
imp 12651 89
all 12652
imp 12653 89
= 12650 5
imp 12655 89
all 12656
imp 12657 89
imp 108 12658
imp 12654 12659
all 12660
spec 125 10432 2600
spec 12661 6 12662
spec 12649 10464 12663
= 10432 6
imp 10436 12647
spec 110 10432 2600
spec 12666 6 12667
subst 12266 6 7992 10453 12268
subst 10436 7992 6 12669 10433
mp 12665 12668 12670
mp 12638 12664 12671
= 7 10432
imp 12673 89
all 12674
imp 12675 89
= 233 168
imp 12677 89
all 12678
imp 12679 89
imp 186 4351
imp 12680 12681
spec 5737 193 5738
spec 12682 10464 12683
mp 173 12684 2600
= 193 10464
imp 10463 186
spec 110 193 2600
spec 12687 10464 12688
subst 10467 10464 216 10466 10481
subst 10463 216 10464 12690 10483
mp 12686 12689 12691
mp 12676 12685 12692
mp 12634 12672 12693
mp 12621 12630 12694
intro 12695
gen 12696
gen 12697
mp 1175 12616 12698
intro 12699
= 8336 1254
imp 12701 89
all 12702
imp 12703 89
* 112 64
= 12705 69
spec 12702 64 2600
* 127 8488
= 12708 1
* 1160 5
* 8689 17
= 12711 9820
refl 12710
law 12713
subst 12712 1160 17 2600 12714
= 1 12711
spec 9198 1 9199
spec 8724 5 12717
subst 12716 12710 12705 12718 12714
subst 12709 12710 69 12715 12719
mp 12706 12707 12720
intro 12721
mp 12704 2600 12722
intro 12723
gen 12724
mp 1163 2600 12725
intro 12726
dne 12727
intro 12728
gen 12729
gen 12730
gen 12731
mp 1172 12700 12732
intro 12733
+ 9992 1
= 12735 69
imp 12736 89
all 12737
imp 12738 89
= 216 9992
imp 12740 89
all 12741
imp 12742 89
= 12735 5
imp 12744 89
all 12745
imp 12746 89
imp 12747 1151
imp 12743 12748
spec 12372 9992 12373
spec 12749 59 12750
= 51 9992
= 51 1
imp 12753 1151
spec 110 51 2600
spec 12754 9992 12755
= 1 9992
refl 9992
law 12758
subst 12757 9992 51 10007 12759
mp 12752 12756 12760
mp 12743 12751 12761
= 12735 148
imp 12763 89
all 12764
imp 12765 89
imp 1151 12766
imp 1383 12767
= 7352 8689
imp 12769 89
all 12770
imp 12771 89
imp 108 12772
imp 1265 12773
all 12774
spec 7367 5 7368
spec 12775 51 12776
spec 12768 1 12777
mp 1147 12778 2600
mp 1151 12779 2600
mp 12739 12762 12780
intro 12781
intro 12782
gen 12783
gen 12784
mp 1159 12734 12785
intro 12786
imp 97 1142
spec 175 0 2600
spec 12788 1 12789
mp 97 12790 9473
gen 12791
mp 1143 12787 12792
intro 12793
= 51 312
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
imp 311 12799
imp 12800 89
= 51 332
imp 12802 89
all 12803
imp 12804 89
imp 12805 89
imp 330 12806
imp 12807 89
= 51 351
imp 12809 89
all 12810
imp 12811 89
imp 12812 89
imp 349 12813
imp 12814 89
imp 12808 12815
imp 1123 12816
all 12817
all 12818
imp 12801 89
imp 12819 12820
imp 12821 89
imp 12822 89
imp 12801 12823
imp 12824 89
imp 12825 89
all 12826
imp 12827 89
spec 1136 51 2600
s 9992
= 307 12830
imp 12831 89
all 12832
imp 12833 89
* 1 12830
+ 12835 51
= 51 12836
imp 12837 89
all 12838
imp 12839 89
imp 12840 89
imp 12834 12841
imp 12842 89
* 168 51
s 12844
= 7 12845
imp 12846 89
all 12847
imp 12848 89
* 1 12845
+ 12850 5
= 51 12851
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
imp 12849 12856
imp 12857 89
* 343 51
s 12859
= 342 12860
imp 12861 89
all 12862
imp 12863 89
* 1 12860
+ 12865 340
= 51 12866
imp 12867 89
all 12868
imp 12869 89
imp 12870 89
imp 12864 12871
imp 12872 89
imp 12858 12873
imp 1123 12874
all 12875
all 12876
imp 12843 89
imp 12877 12878
imp 12879 89
imp 12880 89
imp 12843 12881
imp 12882 89
spec 12826 51 2600
+ 306 0
= 12885 12830
spec 12832 0 2600
= 12885 1
+ 51 51
= 1 12830
= 12830 1
= 1 12889
= 12889 1
+ 51 0
s 12894
= 12895 193
add0 51
law 12897
refl 12895
law 12899
subst 12896 12894 51 12898 12900
addS 51 0
law 12902
subst 12893 12895 306 12901 12903
refl 12889
law 12905
subst 12892 12889 306 12904 12906
= 12830 193
refl 12830
law 12909
subst 12908 9992 51 10007 12910
subst 12891 306 12889 12907 12911
subst 12890 12830 12889 12912 12910
+ 12889 0
add0 12889
law 12915
= 12885 10469
refl 12885
law 12918
subst 12917 306 12889 12907 12919
subst 12888 12914 12889 12916 12920
subst 12888 12889 12830 12913 12921
mp 12886 12887 12922
intro 12923
mp 12834 2600 12924
* 0 12830
+ 12926 51
= 51 12927
spec 12838 0 2600
= 1 12927
= 12927 1
+ 0 51
spec 3 51 2600
= 12927 10464
= 12926 1
* 0 12889
spec 49 12889 2600
= 12926 48
refl 12926
law 12939
subst 12938 12830 12889 12912 12940
subst 12935 12936 0 12937 12941
refl 12927
law 12943
subst 12934 12926 0 12942 12944
subst 12931 12932 51 12933 12945
subst 12930 12927 51 12946 12944
mp 12928 12929 12947
intro 12948
mp 12840 12925 12949
intro 12950
mp 12843 2600 12951
mp 12877 2600 5750
mp 12843 12953 12951
intro 12954
mp 12880 12952 12955
intro 12956
mp 12883 12884 12957
intro 12958
mp 12828 12829 12959
intro 12960
mp 1138 12794 12961
intro 12962
intro 2600
mp 1119 12963 12964
intro 12965
mp 986 12966 12964
intro 12967
mp 844 12968 12964
intro 12969
spec 5737 1 5738
spec 9467 5 12971
spec 4595 1 4596
mp 108 12973 2600
mp 187 12974 2600
mp 186 12972 12975
mp 204 12976 2600
mp 5723 5724 12977
intro 12978
dne 12979
intro 12980
intro 12981
gen 12982
gen 12983
mp 215 12970 12984
intro 12985
mp 192 11996 2600
= 400 112
imp 12988 89
all 12989
imp 12990 89
spec 12989 1 2600
+ 234 5
= 12993 1
= 1 133
refl 135
law 12996
subst 12995 135 17 2600 12997
subst 7643 17 135 12998 7650
= 12993 128
+ 51 5479
+ 112 193
+ 127 6
= 1 13003
= 13003 1
+ 112 216
+ 127 7992
= 13007 1
+ 51 113
+ 51 5295
= 13010 216
spec 8230 1 8231
refl 13009
law 13013
subst 13011 113 5479 13012 13014
+ 127 216
+ 51 128
= 13016 13017
spec 8242 51 8243
spec 13018 1 13019
subst 13008 13009 13001 13015 13020
= 13003 128
refl 13002
law 13023
subst 13022 193 216 10483 13024
subst 13005 13006 13001 13021 13025
subst 13004 13002 13001 13026 13024
+ 8633 1
+ 7974 5
= 13029 1
+ 7974 1
= 13031 13017
spec 9867 112 9868
spec 13032 1 13033
subst 13030 13009 13001 13015 13034
= 12993 13
refl 233
law 13037
subst 13036 232 8633 8859 13038
subst 12994 13028 13001 13035 13039
subst 12994 13001 13002 13027 13040
subst 13000 193 5 11235 13041
subst 12994 135 17 12999 13042
mp 9462 12992 13043
intro 13044
mp 12991 2600 13045
intro 13046
gen 13047
mp 196 12987 13048
intro 13049
dne 13050
mp 9465 2600 13051
intro 13052
= 112 113
= 1 8845
refl 10439
law 13056
subst 13055 10439 17 10852 13057
subst 13054 0 1 12003 13058
subst 2614 25 5 2600 13059
mp 37 2600 13060
intro 13061
dne 13062
mp 9465 2600 13063
intro 13064
mp 192 13053 13065
intro 13066
dne 13067
mp 9465 2600 13068
intro 13069
gen 13070
mp 107 2600 13071
intro 13072
dne 13073
intro 13074
intro 13075
gen 13076
gen 13077
mp 211 12986 13078
intro 13079
imp 186 89
= 8 168
imp 13082 89
all 13083
imp 13084 89
imp 13081 13085
all 13086
imp 206 13087
all 13088
imp 97 89
imp 13090 12338
all 13091
ind 206
mp 97 2600 9473
intro 13094
dne 13095
intro 13096
gen 13097
mp 13092 13093 13098
= 25 232
imp 13100 89
all 13101
imp 13102 89
spec 175 1 2600
spec 174 17 13104
imp 12399 1269
spec 13106 1 2600
= 400 6
imp 13108 89
all 13109
imp 13110 89
imp 1520 13111
spec 175 17 2600
spec 13112 1 13113
mp 121 13114 2600
subst 5734 193 5 11235 13115
mp 9465 2600 13116
intro 13117
mp 1194 13107 13118
mp 1186 13105 13119
subst 12395 193 5 11235 13120
mp 13103 2600 13121
intro 13122
gen 13123
mp 196 12987 13124
intro 13125
dne 13126
mp 13085 2600 13127
intro 13128
spec 97 6 2600
subst 12321 0 1 12003 13130
mp 13085 2600 13131
intro 13132
mp 192 13129 13133
intro 13134
dne 13135
intro 13136
gen 13137
intro 13138
gen 13139
mp 13089 13099 13140
mp 207 13080 13141
intro 13142
= 193 0
imp 13144 89
= 6 193
imp 13146 89
all 13147
imp 13148 89
imp 13145 13149
imp 198 13150
all 13151
= 0 0
imp 13153 89
= 0 193
imp 13155 89
all 13156
imp 13157 89
imp 13154 13158
ind 198
refl 0
law 13161
mp 13153 2600 13162
intro 13163
dne 13164
intro 13165
mp 13159 13160 13166
= 193 193
spec 13147 1 2600
refl 193
law 13170
mp 13168 13169 13171
intro 13172
intro 13173
intro 13174
gen 13175
mp 13152 13167 13176
mp 199 13143 13177
intro 13178
mp 186 12972 2600
spec 110 1 2600
spec 109 5 13181
subst 2618 5 1 2600 2716
mp 2719 13182 13183
mp 204 13180 13184
mp 5723 5724 13185
intro 13186
intro 13187
gen 13188
gen 13189
mp 190 13179 13190
intro 13191
nz 1
law 13193
+ 5 193
= 13195 10437
+ 1 6
= 13197 10469
= 6 0
imp 13198 13199
+ 1 168
= 13201 13
= 168 5
imp 13202 13203
all 13204
spec 46 193 2600
spec 13205 0 13206
spec 13200 5 13207
+ 17 6
= 13209 1
= 1 10439
refl 10437
law 13212
subst 13211 10437 5 10443 13213
subst 10415 5 10437 13214 2600
+ 17 7992
= 13216 1
+ 17 216
= 13218 10425
spec 8083 51 8084
spec 13219 1 13220
subst 13217 9325 10412 10423 13221
= 13209 25
refl 13195
law 13224
subst 13223 193 216 10483 13225
subst 13210 9324 10412 13222 13226
subst 13210 10412 7 10458 13227
subst 13210 7 10437 13215 13228
mp 13196 13208 13229
mp 13144 13194 13230
mp 89 2600 13231
intro 13232
gen 13233
mp 179 2600 13234
intro 13235
dne 13236
intro 13237
gen 13238
mp 182 13192 13239
intro 13240
spec 12678 1 2600
+ 232 5
= 13243 193
= 1 135
refl 25
law 13246
subst 13245 25 5 2600 13247
subst 2618 5 25 13248 2716
= 13243 1
+ 51 42
s 25
s 135
= 1 13253
= 13253 1
+ 42 51
+ 5 112
+ 13257 51
= 13258 1
+ 1 10416
spec 9326 17 9328
+ 1 10434
+ 5 8841
= 13263 8
refl 13262
law 13265
subst 13264 10434 10416 10847 13266
+ 13257 1
= 13268 8081
spec 22 17 7775
spec 13269 51 13270
subst 13259 13262 13260 13267 13271
subst 13259 13260 13251 13261 13272
s 42
= 1 13258
+ 42 0
s 13276
+ 13257 0
s 13278
= 13279 193
add0 42
law 13281
refl 13277
law 13283
subst 13280 13276 42 13282 13284
addS 42 0
law 13286
subst 13259 13277 13274 13285 13287
refl 13256
law 13289
subst 13275 13256 13274 13288 13290
= 13253 193
spec 5480 1 5481
refl 13252
law 13294
subst 13292 25 42 13293 13295
subst 13255 13274 13256 13291 13296
subst 13255 13256 13251 13273 13297
subst 13254 13252 13251 13298 13295
+ 8633 5
= 13300 1
+ 51 135
= 13302 216
refl 10425
law 13304
subst 13303 25 42 13293 13305
= 13028 13009
spec 9867 17 9868
spec 13307 1 13308
subst 13301 10425 13251 13306 13309
= 13243 13
refl 169
law 13312
subst 13311 168 10416 10862 13313
subst 13250 10424 13251 13310 13314
subst 13250 13251 13252 13299 13315
subst 13244 25 5 13249 13316
mp 170 13242 13317
intro 13318
mp 12680 2600 13319
intro 13320
gen 13321
mp 107 2600 13322
intro 13323
dne 13324
intro 13325
gen 13326
gen 13327
mp 176 13241 13328
intro 13329
spec 130 1 2600
+ 113 5
= 13332 18
= 8556 113
= 5295 112
imp 13334 13335
= 5163 8
= 5162 5
imp 13337 13338
all 13339
spec 40 113 2600
spec 13340 17 13341
spec 13336 5 13342
+ 5295 17
= 13344 1
+ 1 13257
+ 133 5
= 1 13347
= 13347 1
+ 17 127
+ 13350 5
= 13351 1
+ 5 5479
spec 32 112 8099
+ 17 5295
= 13355 25
refl 8081
law 13357
subst 13356 113 5479 13012 13358
+ 13350 1
+ 17 128
= 13360 13361
spec 7732 112 7733
spec 13362 1 13363
subst 13352 8081 13353 13359 13364
subst 13352 13353 13346 13354 13365
= 13347 13
spec 8230 5 8231
refl 159
law 13369
subst 13367 135 13257 13368 13370
subst 13349 13268 13346 13366 13371
subst 13348 159 13346 13372 13370
+ 5479 5
+ 5 127
+ 13375 17
= 13376 1
+ 1 135
+ 5 133
= 13379 8
refl 13378
law 13381
subst 13380 135 13257 13368 13382
+ 13375 1
= 13384 8251
spec 22 112 7775
spec 13385 5 13386
subst 13377 13378 13346 13383 13387
= 13344 42
refl 13332
law 13390
subst 13389 113 5479 13012 13391
subst 13345 13374 13346 13388 13392
subst 13345 13346 159 13373 13393
subst 13345 159 18 2600 13394
mp 13333 13343 13395
mp 114 13331 13396
intro 13397
mp 132 2600 13398
intro 13399
gen 13400
mp 162 2600 13401
intro 13402
dne 13403
intro 13404
gen 13405
gen 13406
gen 13407
mp 167 13330 13408
intro 13409
* 251 112
+ 13411 1
= 13412 146
imp 13413 89
all 13414
imp 13415 89
* 436 127
+ 13417 1
= 13418 13411
imp 13419 89
all 13420
imp 13421 89
+ 8464 8336
+ 13411 13423
= 13424 146
spec 13420 13423 2600
+ 8489 64
+ 13417 13427
= 13428 8982
= 1 7613
refl 1365
law 13431
subst 13430 1365 127 2600 13432
subst 6532 127 1365 13433 6534
* 7613 5
+ 8489 13435
+ 13417 13436
* 7613 1
= 13437 13438
= 1 5295
refl 113
law 13441
subst 13440 113 17 2600 13442
subst 7643 17 113 13443 7650
= 13437 1
+ 8464 8604
+ 7656 13446
+ 64 13447
* 1365 113
* 7613 5295
= 1 13450
= 13450 1
+ 5 251
* 13453 5479
+ 17 436
* 13455 13375
= 13456 1
+ 64 8464
+ 7656 8604
+ 13458 13459
+ 8488 8489
* 127 436
+ 7675 13462
+ 13461 13463
= 13464 1
+ 8464 13459
+ 64 13466
+ 8489 13463
+ 8488 13468
= 13469 8507
+ 8489 7702
+ 7675 9852
= 13471 13472
spec 10906 7656 10907
spec 13473 8604 13474
refl 13467
law 13476
subst 13470 13466 13447 13475 13477
+ 13461 1
+ 8488 9852
= 13479 13480
spec 8624 8464 8625
spec 13481 13459 13482
subst 13465 13467 13448 13478 13483
* 5 5479
* 251 5479
+ 13485 13486
* 17 13375
* 436 13375
+ 13488 13489
= 13490 1
+ 13458 13486
+ 13461 13489
= 13493 13479
= 13489 1
+ 7989 13411
+ 8310 13417
= 13497 1
+ 7656 13411
+ 7675 13417
= 13500 7702
spec 8317 112 8318
refl 13499
law 13503
subst 13501 13411 8604 13502 13504
+ 1 13417
= 13497 13506
refl 13496
law 13508
subst 13507 7989 7656 8319 13509
subst 13498 13499 13459 13505 13510
* 436 8
+ 8310 8316
= 13512 13513
* 564 8
* 564 5
+ 13516 11050
= 13515 13517
all 13518
spec 74 251 2600
spec 13519 1 13520
spec 13514 112 13521
subst 13495 13496 13459 13511 13522
refl 13492
law 13524
subst 13494 13486 13459 13523 13525
+ 1 13489
= 13490 13527
= 13488 1
+ 59 8464
+ 69 8489
= 13531 10726
refl 13530
law 13533
subst 13532 59 64 9912 13534
spec 7843 1 7844
spec 72 112 13536
subst 13529 13530 13458 13535 13537
refl 13487
law 13539
subst 13528 13485 13458 13538 13540
subst 13491 13492 13460 13526 13541
* 13455 1
+ 70 8316
= 13543 13544
* 135 1
+ 1160 59
= 13546 13547
all 13548
spec 80 5 2600
spec 13549 251 13550
spec 13545 5479 13551
subst 13457 13487 13460 13542 13552
subst 13457 13460 13448 13484 13553
* 13453 113
* 13455 5295
= 13556 13543
refl 13555
law 13558
subst 13557 113 5479 13012 13559
* 1 5295
= 13450 13561
spec 7936 5 7937
refl 13449
law 13564
subst 13562 1365 13453 13563 13565
subst 13452 13555 13454 13560 13566
subst 13452 13454 13448 13554 13567
subst 13451 13449 13448 13568 13565
+ 7656 8464
+ 64 13570
+ 8604 13571
+ 7675 8489
+ 8488 13573
+ 13462 13574
= 13575 1
+ 8604 13570
+ 64 13577
+ 13462 13573
+ 8488 13579
= 13580 8507
= 13579 1
+ 8604 8464
+ 7656 13583
+ 13462 8489
+ 7675 13585
= 13586 7702
+ 13462 1
+ 1 13462
= 13588 13589
spec 15 8604 2600
spec 13590 8464 13591
refl 13584
law 13593
subst 13587 13583 13446 13592 13594
+ 13462 7702
+ 7675 13588
= 13596 13597
* 251 564
+ 13599 8
+ 13599 1
+ 5 13601
= 13600 13602
all 13603
spec 34 8604 2600
spec 13604 7656 13605
spec 13598 8464 13606
subst 13582 13584 13447 13595 13607
refl 13578
law 13609
subst 13581 13577 13447 13608 13610
+ 13462 8507
+ 8488 13588
= 13612 13613
spec 13604 64 13605
spec 13614 13570 13615
subst 13576 13578 13448 13611 13616
* 1365 1
+ 8464 13618
+ 8604 13619
+ 13462 13436
= 13621 13588
= 13436 1
+ 64 7656
+ 8464 13624
+ 8488 7675
+ 8489 13626
= 13627 1
+ 8464 7656
+ 64 13629
+ 8489 7675
+ 8488 13631
= 13632 8507
spec 10727 7656 10728
refl 13630
law 13635
subst 13633 13629 13570 13634 13636
+ 8489 8507
= 13638 13480
spec 10906 64 10907
spec 13639 7656 13640
subst 13628 13630 13571 13637 13641
= 13436 9852
= 13435 1
* 13453 1
* 13455 5
= 13646 1
+ 59 7989
+ 69 8310
= 13649 1
+ 64 7989
+ 8488 8310
= 13652 8507
refl 13651
law 13654
subst 13653 7989 7656 8319 13655
= 13649 8323
refl 13648
law 13658
subst 13657 59 64 9912 13659
subst 13650 13651 13624 13656 13660
spec 13545 1 13551
subst 13647 13648 13624 13661 13662
= 13435 64
refl 13618
law 13665
subst 13664 1365 13453 13563 13666
subst 13644 13645 13624 13663 13667
refl 13619
law 13669
subst 13643 13618 13624 13668 13670
subst 13623 13625 13571 13642 13671
refl 13620
law 13673
subst 13622 13619 13571 13672 13674
+ 1 13436
= 13437 13676
+ 13411 13619
refl 13678
law 13679
subst 13677 13411 8604 13502 13680
subst 13445 13620 13572 13675 13681
subst 13445 13572 13448 13617 13682
subst 13445 13448 13449 13569 13683
subst 13439 113 17 13444 13684
subst 13429 1365 127 13434 13685
mp 13425 13426 13686
intro 13687
mp 13422 2600 13688
intro 13689
gen 13690
mp 116 2600 13691
intro 13692
dne 13693
mp 13416 2600 13694
intro 13695
gen 13696
mp 131 2600 13697
intro 13698
dne 13699
intro 13700
intro 13701
gen 13702
gen 13703
gen 13704
gen 13705
mp 158 13410 13706
intro 13707
+ 1696 1
= 13709 133
imp 13710 89
all 13711
imp 13712 89
+ 3758 1
= 13714 1696
imp 13715 89
all 13716
imp 13717 89
+ 1696 8
= 13719 133
spec 13716 8 2600
+ 3758 18
= 13722 5479
+ 7613 1
= 13722 13724
= 13722 1
+ 112 251
+ 5 13727
+ 1 13728
+ 1365 113
+ 7613 5295
= 1 13731
= 13731 1
+ 13453 5479
+ 13455 13375
= 13735 1
+ 1 13727
+ 5 13737
spec 32 13727 8099
+ 251 5479
+ 5 13740
+ 436 13375
+ 17 13742
= 13743 25
= 13742 1
+ 1 1696
+ 5 3758
= 13747 8
spec 7936 112 7937
refl 13746
law 13750
subst 13748 1696 13727 13749 13751
+ 436 8
+ 5 714
= 13753 13754
+ 564 8
+ 5 3602
= 13756 13757
all 13758
spec 34 251 2600
spec 13759 1 13760
spec 13755 112 13761
subst 13745 13746 13737 13752 13762
refl 13741
law 13764
subst 13744 13740 13737 13763 13765
+ 13455 1
+ 17 714
= 13767 13768
spec 7732 251 7733
spec 13769 5479 13770
subst 13736 13741 13738 13766 13771
subst 13736 13738 13729 13739 13772
+ 13453 113
+ 13455 5295
= 13775 13767
refl 13774
law 13777
subst 13776 113 5479 13012 13778
+ 1 5295
= 13731 13780
refl 13730
law 13782
subst 13781 1365 13453 13563 13783
subst 13733 13774 13734 13779 13784
subst 13733 13734 13729 13773 13785
subst 13732 13730 13729 13786 13783
+ 13727 13
+ 127 436
+ 13789 7784
= 13790 1
+ 1 13453
+ 112 13792
+ 5 13455
+ 127 13794
= 13795 1
+ 112 13453
+ 1 13797
+ 127 13455
+ 5 13799
= 13800 8
+ 127 25
= 13802 13361
spec 8242 5 8243
spec 13803 251 13804
refl 13798
law 13806
subst 13801 13797 13728 13805 13807
spec 8252 13453 8253
subst 13796 13798 13729 13808 13809
+ 251 13
+ 112 13811
+ 436 7784
+ 127 13813
= 13814 128
= 13813 1
+ 1 1365
+ 5 7613
= 13818 8
refl 13817
law 13820
subst 13819 1365 13453 13563 13821
spec 13755 5 13761
subst 13816 13817 13792 13822 13823
refl 13812
law 13825
subst 13815 13811 13792 13824 13826
+ 13789 1
+ 127 714
= 13828 13829
+ 1365 1
= 13831 8239
all 13832
spec 23 112 2600
spec 13833 251 13834
spec 13830 13 13835
subst 13791 13812 13793 13827 13836
subst 13791 13793 13729 13810 13837
+ 13727 8
+ 13789 18
= 13840 13828
refl 13839
law 13842
subst 13841 8 13 8041 13843
+ 1 18
= 13722 13845
refl 13719
law 13847
subst 13846 1696 13727 13749 13848
subst 13726 13839 13788 13844 13849
subst 13726 13788 13729 13838 13850
subst 13726 13729 13730 13787 13851
subst 13725 113 17 13444 13852
subst 13723 1365 127 13434 13853
mp 13720 13721 13854
intro 13855
mp 13718 2600 13856
intro 13857
gen 13858
mp 116 2600 13859
intro 13860
dne 13861
mp 13713 2600 13862
intro 13863
gen 13864
mp 131 2600 13865
intro 13866
dne 13867
intro 13868
intro 13869
gen 13870
gen 13871
gen 13872
gen 13873
mp 145 13708 13874
intro 13875
= 8250 17
spec 12592 8 2600
+ 251 18
= 13879 1
= 13879 13
= 1 5162
subst 13882 5295 112 2600 5302
refl 112
law 13884
subst 9656 112 5295 13883 13885
+ 1 13375
+ 5162 5
= 1 13888
= 13888 1
+ 5476 5
= 13891 1
+ 5 6566
spec 32 127 8099
+ 17 1365
= 13895 25
spec 8006 1 8007
refl 8251
law 13898
subst 13896 128 6566 13897 13899
+ 5476 1
+ 17 297
= 13901 13902
spec 7732 127 7733
spec 13903 1 13904
subst 13892 8251 13893 13900 13905
subst 13892 13893 13887 13894 13906
= 13888 13
spec 8006 5 8007
refl 8556
law 13910
subst 13908 5295 13375 13909 13911
subst 13890 13384 13887 13907 13912
subst 13889 8556 13887 13913 13911
+ 127 13
+ 251 7784
= 13916 1
+ 5 5162
= 13918 8
refl 13780
law 13920
subst 13919 5295 13375 13909 13921
all 13755
spec 34 127 2600
spec 13923 1 13924
spec 8241 5 13925
subst 13917 13780 13887 13922 13926
= 13879 297
refl 8250
law 13929
subst 13928 8 13 8041 13930
subst 13880 13915 13887 13927 13931
subst 13880 13887 8556 13914 13932
subst 13881 5295 112 13886 13933
subst 13880 113 17 13444 13934
mp 13877 13878 13935
intro 13936
mp 12594 2600 13937
intro 13938
gen 13939
mp 116 2600 13940
intro 13941
dne 13942
mp 7281 2600 13943
intro 13944
gen 13945
mp 116 2600 13946
intro 13947
dne 13948
intro 13949
intro 13950
gen 13951
gen 13952
gen 13953
mp 126 13876 13954
intro 13955
= 10437 1
spec 106 0 2600
= 10439 1
subst 13959 5 1 2600 10443
mp 13957 13958 13960
intro 13961
intro 13962
gen 13963
gen 13964
mp 111 13956 13965
intro 13966
= 10464 193
spec 100 51 2600
= 1 6
subst 13970 193 216 10483 13171
subst 10468 216 193 13971 10466
mp 13968 13969 13972
intro 13973
gen 13974
mp 103 13967 13975
intro 13976
spec 95 1 2600
spec 3 1 2600
mp 3 13978 13979
intro 13980
gen 13981
mp 98 13977 13982
intro 13983
= 10469 1
spec 90 0 2600
mp 13985 13986 10473
intro 13987
gen 13988
mp 93 13984 13989
intro 13990
* 69 193
* 5 193
* 17 13993
= 13992 13994
imp 84 13995
all 13996
* 59 0
* 1 0
* 5 13999
= 13998 14000
ind 84
* 69 0
= 14003 1
* 5 0
* 17 0
= 14006 70
= 1 14005
mul0 1
law 14009
refl 13999
law 14011
subst 14008 13999 0 14010 14012
refl 14005
law 14014
subst 14007 0 13999 14013 14015
= 1 14006
mul0 5
law 14018
subst 14017 14005 0 14019 14015
subst 11997 14005 14000 14016 14020
mul0 59
law 14022
subst 14004 0 14000 14021 14023
mp 14001 14002 14024
* 1254 6
= 14026 1
+ 82 69
* 1254 5
+ 14029 1254
= 14030 1
+ 83 69
+ 11157 1254
= 14033 1
+ 59 5
* 17 14035
+ 69 17
* 112 14037
= 14038 1160
* 17 6
= 1 14040
mulS 5 1
law 14042
refl 13993
law 14044
subst 14041 13993 14035 14043 14045
refl 14036
law 14047
subst 14039 14035 13993 14046 14048
= 1 14038
+ 69 1
* 112 14051
+ 11157 1160
= 14052 14053
spec 8692 59 8693
spec 14054 5 14055
subst 14050 14036 14032 14056 14048
subst 14034 14036 13994 14049 14057
= 14030 10217
refl 14028
law 14060
subst 14059 82 83 2600 14061
subst 14031 14032 13994 14058 14062
mulS 69 1
law 14064
subst 14027 14028 13994 14063 14065
intro 14066
gen 14067
mp 13997 14025 14068
gen 14069
gen 14070
mp 87 13991 14071
intro 14072
+ 112 17
* 14074 5
= 14075 1
* 1 18
* 5 14074
= 14078 1
+ 9820 64
+ 8464 8488
= 14081 1
+ 70 64
+ 148 8488
+ 148 1
= 14084 14085
spec 66 1 2600
spec 65 5 14087
refl 14083
law 14089
subst 14086 64 59 14088 14090
+ 1 8488
= 14081 14092
spec 65 17 14087
refl 14080
law 14095
subst 14093 9820 70 14094 14096
subst 14082 14083 77 14091 14097
* 5 113
+ 8464 59
= 14099 14100
spec 73 17 7880
spec 14101 5 14102
subst 14079 14080 77 14098 14103
* 14074 1
* 1 14074
= 14105 14106
spec 66 18 2600
spec 14107 1 14108
subst 14076 14077 77 14104 14109
gen 14110
gen 14111
gen 14112
mp 81 14073 14113
intro 14114
* 17 13195
* 17 193
+ 69 14117
= 14116 14118
imp 72 14119
all 14120
* 5 10469
+ 59 14005
= 14122 14123
ind 72
* 17 10437
= 14126 1
= 69 1
+ 59 0
+ 69 0
= 14130 14051
refl 14129
law 14132
subst 14131 0 14005 14020 14133
= 1 14130
add0 59
law 14136
subst 14135 14129 59 14137 14133
subst 14128 14129 14123 14134 14138
= 14126 70
refl 14122
law 14141
subst 14140 10469 1 10473 14142
subst 14127 59 14123 14139 14143
mp 14124 14125 14144
* 112 13209
= 14146 1
* 17 9
* 112 508
= 14149 1
+ 68 17
* 112 18
+ 14152 112
= 14153 1
+ 71 17
+ 1254 148
+ 14156 112
= 14157 1
+ 70 17
+ 69 14159
+ 148 112
+ 1254 14161
+ 1254 1
= 14162 14163
* 112 6
= 1 14165
mulS 17 1
law 14167
refl 14117
law 14169
subst 14166 14117 14159 14168 14170
refl 14160
law 14172
subst 14164 14159 14117 14171 14173
+ 14156 1
+ 1254 14085
= 14175 14176
+ 8459 5
+ 14178 1
+ 8459 8
= 14179 14180
all 14181
spec 23 69 2600
spec 14182 70 14183
spec 14177 17 14184
subst 14158 14160 14118 14174 14185
= 14153 5479
refl 14151
law 14188
subst 14187 68 71 2600 14189
subst 14154 14155 14118 14186 14190
mulS 17 8
law 14192
subst 14150 14151 14118 14191 14193
= 14146 1160
addS 5 1
law 14196
refl 14116
law 14198
subst 14195 13195 9 14197 14199
subst 14147 14148 14118 14194 14200
intro 14201
gen 14202
mp 14121 14145 14203
gen 14204
gen 14205
mp 75 14115 14206
intro 14207
= 13993 12023
imp 65 14209
all 14210
= 13999 48
ind 65
= 14005 1
* 0 5
= 1 14215
spec 49 1 2600
refl 48
law 14218
subst 14216 48 0 14217 14219
subst 14214 0 48 14220 14010
mp 14212 14213 14221
= 14040 1
= 14037 1
+ 64 5
= 1 4611
spec 62 1 2600
spec 61 5 14227
refl 12023
law 14229
subst 14226 12023 14225 14228 14230
= 14037 42
refl 14035
law 14233
subst 14232 59 64 2600 14234
subst 14224 14225 12023 14231 14235
subst 14223 14035 12023 14236 14043
intro 14237
gen 14238
mp 14211 14222 14239
gen 14240
mp 67 14208 14241
intro 14242
* 6 193
+ 13993 193
= 14244 14245
imp 61 14246
all 14247
+ 13999 0
= 12147 14249
ind 61
= 12151 1
+ 14005 0
= 1 14253
add0 13999
law 14255
refl 14249
law 14257
subst 14254 14249 13999 14256 14258
subst 11997 13999 14249 14259 14013
subst 14252 0 14249 14260 12155
mp 14250 14251 14261
* 168 6
= 14263 1
+ 340 168
= 14265 1
+ 60 6
+ 69 5
+ 14268 168
= 14269 1
+ 60 5
s 14271
+ 14268 17
s 14273
= 14274 1
+ 14035 1
s 14276
+ 14037 5
s 14278
= 14279 1
+ 14035 193
+ 14037 6
= 14282 13197
refl 14281
law 14284
subst 14283 14035 13993 14046 14285
= 1 14282
addS 14035 1
law 14288
subst 14287 14281 14277 14289 14285
subst 14280 14281 14245 14286 14290
= 14274 193
+ 14268 1
+ 14051 5
= 14293 14294
+ 1348 1
+ 14163 5
= 14296 14297
all 14298
spec 29 59 2600
spec 14299 1 14300
spec 14295 5 14301
refl 14272
law 14303
subst 14292 14271 14276 14302 14304
subst 14275 14277 14245 14291 14305
addS 60 5
law 14307
subst 14270 14272 14245 14306 14308
= 14265 13201
subst 14310 58 60 2600 12275
subst 14266 14267 14245 14309 14311
mulS 6 1
law 14313
subst 14264 12273 14245 14312 14314
intro 14315
gen 14316
mp 14248 14262 14317
gen 14318
mp 63 14243 14319
intro 14320
* 51 193
= 14322 193
imp 56 14323
all 14324
* 51 0
= 14326 0
ind 56
mul0 51
law 14329
mp 14327 14328 14330
* 51 6
= 14332 1
+ 55 51
+ 217 51
= 14335 1
+ 55 0
s 14337
+ 217 0
s 14339
= 14340 1
s 55
= 218 193
refl 14342
law 14344
subst 14343 55 1 2600 14345
= 14340 193
add0 55
law 14348
refl 14338
law 14350
subst 14347 14337 55 14349 14351
subst 14341 14342 193 14346 14352
addS 55 0
law 14354
subst 14336 14338 193 14353 14355
mulS 51 1
law 14357
subst 14333 14334 193 14356 14358
intro 14359
gen 14360
mp 14325 14331 14361
mp 57 14321 14362
intro 14363
= 7826 1
+ 13999 1
+ 14005 5
= 14367 1
= 14367 13
refl 14366
law 14370
subst 14369 13999 0 14010 14371
subst 14368 2 1 13979 14372
mulS 1 0
law 14374
subst 14365 14366 1 14373 14375
gen 14376
mp 54 14364 14377
intro 14378
* 0 193
= 14380 0
imp 49 14381
all 14382
* 0 0
= 14384 0
ind 49
mul0 0
law 14387
mp 14385 14386 14388
* 0 6
= 14390 1
+ 48 0
+ 14215 0
= 14393 1
add0 48
law 14395
subst 14394 48 0 2600 14396
mulS 0 1
law 14398
subst 14391 14392 0 14397 14399
intro 14400
gen 14401
mp 14383 14389 14402
mp 50 14379 14403
intro 14404
= 113 25
imp 14406 6563
= 128 8
= 127 5
imp 14408 14409
all 14410
spec 40 17 2600
spec 14411 5 14412
spec 14407 1 14413
= 135 1
= 13257 1
spec 14 5 10465
subst 14416 13 8 14417 2600
subst 14415 42 8 14418 13293
mp 36 14414 14419
intro 14420
gen 14421
gen 14422
gen 14423
mp 47 14405 14424
intro 14425
+ 17 193
= 14427 13195
imp 14428 37
imp 38 14429
all 14430
= 10437 10469
imp 14432 104
ind 38
subst 13959 10469 1 10473 2600
subst 4592 10437 1 14435 13214
intro 14436
mp 14433 14434 14437
= 13252 9
inj 25 8
law 14440
+ 112 6
= 14442 1
subst 14443 13195 9 14197 2600
= 1 14442
addS 17 1
law 14446
refl 14427
law 14448
subst 14445 14427 13252 14447 14449
subst 13255 14427 9 14444 14450
mp 14439 14441 14451
mp 36 2600 14452
intro 14453
intro 14454
gen 14455
mp 14431 14438 14456
gen 14457
gen 14458
mp 41 14426 14459
intro 14460
+ 112 18
= 14462 1
+ 14074 5
= 14464 1
+ 7784 1
+ 17 112
+ 14467 1
= 14468 8534
spec 7732 17 7733
spec 14469 1 14470
= 14464 13
spec 5480 5 5481
refl 19
law 14474
subst 14472 18 7784 14473 14475
subst 14465 14466 31 14471 14476
= 1 14464
+ 14074 1
= 14479 8533
spec 8558 5 8559
spec 14480 1 14481
subst 14478 19 20 14482 14475
subst 14463 19 31 14477 14483
gen 14484
gen 14485
gen 14486
mp 35 14461 14487
intro 14488
+ 17 13
+ 135 17
= 1 14491
spec 8558 1 8559
spec 7731 5 14493
refl 26
law 14495
subst 14492 26 14490 14494 14496
= 14462 113
refl 20
law 14499
subst 14498 8 13 8041 14500
subst 14463 14490 26 14497 14501
subst 14465 20 26 14502 14482
gen 14503
gen 14504
gen 14505
mp 30 14489 14506
intro 14507
+ 18 193
+ 17 13195
= 14509 14510
imp 21 14511
all 14512
+ 8 0
+ 5 10469
= 14514 14515
ind 21
+ 18 0
= 14518 1
= 18 25
= 1 10437
refl 10469
law 14522
subst 14521 10469 1 10473 14523
refl 8
law 14525
subst 14520 1 10469 14524 14526
add0 8
law 14528
subst 14519 8 14515 14527 14529
mp 14516 14517 14530
+ 14074 6
= 14532 1
s 19
s 14464
= 14535 1
s 20
s 14462
= 14538 1
+ 17 9
+ 112 508
= 14541 113
= 1 13209
subst 14543 13195 9 14197 13225
refl 14540
law 14545
subst 14542 9 13195 14544 14546
= 1 14541
addS 17 8
law 14549
subst 14548 14540 14537 14550 14546
subst 14539 14540 14510 14547 14551
= 14535 193
refl 14534
law 14554
subst 14553 19 20 2600 14555
subst 14536 14537 14510 14552 14556
addS 18 1
law 14558
subst 14533 14534 14510 14557 14559
intro 14560
gen 14561
mp 14513 14531 14562
gen 14563
gen 14564
mp 24 14508 14565
intro 14566
= 13195 10407
imp 14 14568
all 14569
= 10469 2
ind 14
= 1 3128
refl 2
law 14574
subst 14573 2 1 13979 14575
subst 13957 1 2 14576 10473
mp 14571 14572 14577
= 508 1
s 13
= 1 10410
spec 11 1 2600
spec 10 5 14582
subst 14581 10407 14580 14583 10485
= 508 193
refl 9
law 14586
subst 14585 8 13 2600 14587
subst 14579 14580 10407 14584 14588
subst 13210 9 10407 14589 14197
intro 14590
gen 14591
mp 14570 14578 14592
gen 14593
mp 16 14567 14594
intro 14595
+ 6 193
s 13195
= 14597 14598
imp 10 14599
all 14600
+ 193 0
= 14602 10470
ind 10
+ 6 0
= 14605 1
subst 13146 1 10469 14524 13171
add0 193
law 14608
subst 14606 193 10470 14607 14609
mp 14603 14604 14610
+ 168 6
= 14612 1
s 7
s 10413
= 14615 1
s 9
s 508
= 14618 193
refl 14617
law 14620
subst 14619 9 13195 14544 14621
= 14615 193
refl 14614
law 14624
subst 14623 7 9 2600 14625
subst 14616 14617 14598 14622 14626
addS 6 1
law 14628
subst 14613 14614 14598 14627 14629
intro 14630
gen 14631
mp 14601 14611 14632
gen 14633
mp 12 14596 14634
intro 14635
+ 0 193
= 14637 193
imp 3 14638
all 14639
+ 0 0
= 14641 0
ind 3
add0 0
law 14644
mp 14642 14643 14645
+ 0 6
= 14647 1
s 2
s 3128
= 14650 193
refl 14649
law 14652
subst 14651 2 1 2600 14653
addS 0 1
law 14655
subst 14648 14649 193 14654 14656
intro 14657
gen 14658
mp 14640 14646 14659
mp 4 14636 14660"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n3)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ n2) + n12) = n7) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = n2) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n2) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ n2) + n14) = n9) → False)) → False) → (n13 = 0)) → ((((∀ n14 : Nat, (((n9 + n14) = n2) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n9 + n14) = n2) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n2) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n9) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n13) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n11 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n3) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n3 + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n3 + n9) = n2) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n6 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n5 + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = 0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n6) * n1))) + n9)) → False)) → False) → False)) → False) → ((((((((∀ n11 : Nat, ((((Nat.succ n2) + n11) = n6) → False)) → False) → (n10 = 0)) → ((((∀ n11 : Nat, (((n6 + n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n6 + n11) = n2) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n2) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n2) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n6) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n10) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n8 = (n9 * n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = 0)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n3) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n3 + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n3 + n9) = n2) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n4 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = n3) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n3 + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n3 + n7) = n2) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n3) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n4 = (n6 * n5)))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ 0)) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n1))) → False)) → False) → (((∀ n11 : Nat, ((n0 = ((n11 * (Nat.succ ((Nat.succ n6) * n1))) + n9)) → False)) → False) → False)) → False) → ((((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = n6) → False)) → False) → (n10 = 0)) → ((((∀ n11 : Nat, (((n6 + n11) = (Nat.succ 0)) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n6 + n11) = (Nat.succ 0)) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ 0)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n6) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n10) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n8 = (n9 * n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n4 : Nat, ((n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (n3 = (0 + ((Nat.succ 0) * n2)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n3))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ n2) + n12) = n7)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = n2)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = n2) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n2)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)))) ∧ ((((∃ n14 : Nat, (((Nat.succ n2) + n14) = n9)) → (n13 = 0)) ∧ ((∃ n14 : Nat, ((n9 + n14) = n2)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n9 + n14) = n2) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n2)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n9)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n13) = n15))))))))))) ∧ (n11 = (n12 * n13)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)))) ∧ ((((∃ n9 : Nat, (((Nat.succ n2) + n9) = n3)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n3 + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n3 + n9) = n2) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ (n6 = (n7 * n8)))))) ∧ (n4 = (n5 + n6)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + n3)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = 0)) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n6) * n1))) + n9)))) ∧ ((((∃ n11 : Nat, (((Nat.succ n2) + n11) = n6)) → (n10 = 0)) ∧ ((∃ n11 : Nat, ((n6 + n11) = n2)) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n6 + n11) = n2) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n2)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n2) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n6)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n10) = n12))))))))))) ∧ (n8 = (n9 * n10)))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))))))))))))))) → (n3 = 0)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)))) ∧ ((((∃ n9 : Nat, (((Nat.succ n2) + n9) = n3)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n3 + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n3 + n9) = n2) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ (n4 = (n7 * n8)))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → ((((∃ n7 : Nat, (((Nat.succ n2) + n7) = n3)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n3 + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n3 + n7) = n2) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n3)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) → (n4 = (n6 * n5)))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + n3)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ 0))) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n6) * n1)))) ∧ (∃ n11 : Nat, (n0 = ((n11 * (Nat.succ ((Nat.succ n6) * n1))) + n9)))) ∧ ((((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = n6)) → (n10 = 0)) ∧ ((∃ n11 : Nat, ((n6 + n11) = (Nat.succ 0))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n6 + n11) = (Nat.succ 0)) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ 0))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n6)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n10) = n12))))))))))) ∧ (n8 = (n9 * n10)))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))))))))))))))) → (((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n4 : Nat, (n0 = ((n4 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (n3 = (0 + ((Nat.succ 0) * n2)))))))))))) :=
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
