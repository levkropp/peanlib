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
s 103
* 644 4
s 645
= 24 646
imp 647 8
all 648
imp 649 8
* 2 646
+ 651 22
= 12 652
imp 653 8
all 654
imp 655 8
imp 656 8
imp 650 657
imp 658 8
= 44 103
imp 660 8
all 661
imp 662 8
s 644
+ 664 2
= 665 45
imp 666 8
all 667
imp 668 8
imp 669 92
= 94 644
imp 671 8
all 672
imp 673 8
= 100 644
= 52 644
imp 676 8
all 677
imp 678 8
imp 679 156
all 680
all 681
* 664 4
s 683
= 160 684
imp 685 8
all 686
imp 687 8
* 2 684
+ 689 45
= 12 690
imp 691 8
all 692
imp 693 8
imp 694 8
imp 688 695
imp 696 8
imp 697 8
imp 682 698
imp 699 8
imp 700 8
imp 116 701
imp 702 8
imp 703 8
all 704
imp 705 8
imp 706 8
all 707
imp 708 8
imp 709 271
imp 710 8
imp 711 8
imp 675 712
imp 713 8
imp 714 8
all 715
imp 716 8
imp 717 8
all 718
imp 719 8
imp 720 8
all 721
imp 722 8
imp 723 8
all 724
imp 725 8
imp 674 726
imp 727 8
imp 670 728
imp 729 8
imp 730 294
imp 731 8
imp 732 8
imp 84 733
imp 734 8
imp 735 8
all 736
imp 737 8
imp 738 8
all 739
imp 740 8
imp 741 325
imp 742 8
imp 743 8
imp 67 744
imp 745 8
imp 746 8
all 747
imp 748 8
imp 749 8
all 750
imp 751 8
imp 663 752
all 753
imp 754 8
imp 659 755
imp 756 8
imp 757 8
imp 21 758
imp 759 8
imp 760 8
all 761
imp 762 8
imp 763 8
all 764
imp 765 8
* 1 25
s 767
= 24 768
imp 769 8
all 770
imp 771 8
* 2 768
+ 773 22
= 45 774
imp 775 8
all 776
imp 777 8
imp 778 8
imp 772 779
imp 780 8
* 103 25
s 782
= 52 783
imp 784 8
all 785
imp 786 8
* 2 783
+ 788 12
= 45 789
imp 790 8
all 791
imp 792 8
imp 793 8
imp 787 794
imp 795 8
* 1 12
+ 0 797
+ 798 645
= 2 799
imp 796 800
imp 781 801
imp 766 802
all 803
all 804
all 805
all 806
all 807
= 25 262
imp 809 8
imp 612 810
imp 811 8
imp 812 8
imp 505 813
imp 814 8
imp 815 8
all 816
imp 817 8
imp 818 8
all 819
imp 820 8
* 26 233
s 822
= 52 823
imp 824 8
all 825
imp 826 8
* 2 823
+ 828 12
= 363 829
imp 830 8
all 831
imp 832 8
imp 833 8
imp 827 834
imp 835 8
= 160 25
imp 837 8
all 838
imp 839 8
imp 840 92
+ 25 2
= 842 45
imp 843 8
all 844
imp 845 8
+ 363 22
= 847 99
= 160 200
imp 849 8
all 850
imp 851 8
+ 205 45
= 12 853
imp 854 8
all 855
imp 856 8
imp 857 8
imp 852 858
imp 859 8
imp 860 8
imp 196 861
imp 862 8
imp 863 8
imp 116 864
imp 865 8
imp 866 8
all 867
imp 868 8
imp 869 8
all 870
imp 871 8
= 52 75
imp 873 8
all 874
imp 875 8
imp 876 156
all 877
all 878
* 86 4
s 880
= 197 881
imp 882 8
all 883
imp 884 8
* 2 881
+ 886 25
= 12 887
imp 888 8
all 889
imp 890 8
imp 891 8
imp 885 892
imp 893 8
imp 894 8
imp 879 895
imp 896 8
imp 897 8
imp 116 898
imp 899 8
imp 900 8
all 901
imp 902 8
imp 903 8
all 904
imp 905 8
imp 906 268
imp 907 8
imp 908 8
imp 872 909
imp 910 8
imp 911 8
imp 848 912
imp 913 8
imp 914 8
all 915
imp 916 8
imp 917 8
all 918
imp 919 8
imp 920 8
all 921
imp 922 8
imp 923 8
all 924
imp 925 8
imp 846 926
imp 927 8
imp 841 928
imp 929 8
* 2 4
= 12 931
imp 930 932
imp 836 933
imp 821 934
all 935
all 936
all 937
all 938
all 939
all 940
all 941
= 197 22
imp 943 8
all 944
imp 945 8
= 4 0
imp 946 947
+ 22 2
= 949 25
imp 950 8
all 951
imp 952 8
+ 233 22
= 954 363
= 160 881
imp 956 8
all 957
imp 958 8
+ 886 45
= 12 960
imp 961 8
all 962
imp 963 8
imp 964 8
imp 959 965
imp 966 8
imp 967 8
imp 879 968
imp 969 8
imp 970 8
imp 116 971
imp 972 8
imp 973 8
all 974
imp 975 8
imp 976 8
all 977
imp 978 8
= 52 68
imp 980 8
all 981
imp 982 8
imp 983 156
all 984
all 985
s 496
* 987 4
s 988
= 197 989
imp 990 8
all 991
imp 992 8
* 2 989
+ 994 25
= 12 995
imp 996 8
all 997
imp 998 8
imp 999 8
imp 993 1000
imp 1001 8
imp 1002 8
imp 986 1003
imp 1004 8
imp 1005 8
imp 116 1006
imp 1007 8
imp 1008 8
all 1009
imp 1010 8
imp 1011 8
all 1012
imp 1013 8
* 262 45
= 1015 12
imp 1016 8
imp 261 1017
imp 1018 8
imp 1019 8
imp 1014 1020
imp 1021 8
imp 1022 8
imp 979 1023
imp 1024 8
imp 1025 8
imp 955 1026
imp 1027 8
imp 1028 8
all 1029
imp 1030 8
imp 1031 8
all 1032
imp 1033 8
imp 1034 8
all 1035
imp 1036 8
imp 1037 8
all 1038
imp 1039 8
imp 953 1040
imp 1041 8
imp 948 1042
imp 1043 8
= 197 23
imp 1045 8
all 1046
imp 1047 8
imp 1048 92
= 24 25
imp 1050 8
all 1051
imp 1052 8
+ 234 22
= 1054 363
= 52 198
imp 1056 8
all 1057
imp 1058 8
imp 1059 156
all 1060
all 1061
s 987
* 1063 4
s 1064
= 197 1065
imp 1066 8
all 1067
imp 1068 8
* 2 1065
+ 1070 25
= 12 1071
imp 1072 8
all 1073
imp 1074 8
imp 1075 8
imp 1069 1076
imp 1077 8
imp 1078 8
imp 1062 1079
imp 1080 8
imp 1081 8
imp 116 1082
imp 1083 8
imp 1084 8
all 1085
imp 1086 8
imp 1087 8
all 1088
imp 1089 8
imp 1090 268
imp 1091 8
imp 1092 8
imp 979 1093
imp 1094 8
imp 1095 8
imp 1055 1096
imp 1097 8
imp 1098 8
all 1099
imp 1100 8
imp 1101 8
all 1102
imp 1103 8
imp 1104 8
all 1105
imp 1106 8
imp 1107 8
all 1108
imp 1109 8
imp 1053 1110
imp 1111 8
imp 1049 1112
imp 1113 8
+ 27 2
= 1115 23
imp 1116 8
all 1117
imp 1118 8
= 624 0
imp 1119 1120
= 24 26
imp 1122 8
all 1123
imp 1124 8
= 1054 506
= 52 384
imp 1127 8
all 1128
imp 1129 8
imp 1130 156
all 1131
all 1132
s 86
* 1134 4
s 1135
= 160 1136
imp 1137 8
all 1138
imp 1139 8
* 2 1136
+ 1141 45
= 12 1142
imp 1143 8
all 1144
imp 1145 8
imp 1146 8
imp 1140 1147
imp 1148 8
imp 1149 8
imp 1133 1150
imp 1151 8
imp 1152 8
imp 116 1153
imp 1154 8
imp 1155 8
all 1156
imp 1157 8
imp 1158 8
all 1159
imp 1160 8
+ 45 25
* 262 1162
= 1163 12
imp 1164 8
imp 261 1165
imp 1166 8
imp 1167 8
imp 1090 1168
imp 1169 8
imp 1170 8
imp 1161 1171
imp 1172 8
imp 1173 8
imp 1126 1174
imp 1175 8
imp 1176 8
all 1177
imp 1178 8
imp 1179 8
all 1180
imp 1181 8
imp 1182 8
all 1183
imp 1184 8
imp 1185 8
all 1186
imp 1187 8
imp 1125 1188
imp 1189 8
imp 1121 1190
imp 1191 8
imp 1114 1192
imp 1044 1193
all 1194
all 1195
all 1196
all 1197
= 24 684
imp 1199 8
all 1200
imp 1201 8
+ 689 22
= 12 1203
imp 1204 8
all 1205
imp 1206 8
imp 1207 8
imp 1202 1208
imp 1209 8
= 44 644
imp 1211 8
all 1212
imp 1213 8
* 46 75
s 1215
= 52 1216
imp 1217 8
all 1218
imp 1219 8
* 2 1216
+ 1221 12
= 101 1222
imp 1223 8
all 1224
imp 1225 8
imp 1226 8
imp 1220 1227
imp 1228 8
imp 1229 733
imp 1230 8
imp 1231 8
all 1232
imp 1233 8
imp 1234 8
all 1235
imp 1236 8
imp 1237 325
imp 1238 8
imp 1239 8
imp 67 1240
imp 1241 8
imp 1242 8
all 1243
imp 1244 8
imp 1245 8
all 1246
imp 1247 8
imp 1214 1248
all 1249
imp 1250 8
imp 1210 1251
imp 1252 8
imp 1253 8
imp 21 1254
imp 1255 8
imp 1256 8
all 1257
imp 1258 8
imp 1259 8
all 1260
imp 1261 8
* 1 45
s 1263
= 197 1264
imp 1265 8
all 1266
imp 1267 8
* 2 1264
+ 1269 25
= 233 1270
imp 1271 8
all 1272
imp 1273 8
imp 1274 8
imp 1268 1275
imp 1276 8
* 103 45
s 1278
= 24 1279
imp 1280 8
all 1281
imp 1282 8
* 2 1279
+ 1284 22
= 233 1285
imp 1286 8
all 1287
imp 1288 8
imp 1289 8
imp 1283 1290
imp 1291 8
* 644 45
s 1293
= 52 1294
imp 1295 8
all 1296
imp 1297 8
* 2 1294
+ 1299 12
= 233 1300
imp 1301 8
all 1302
imp 1303 8
imp 1304 8
imp 1298 1305
imp 1306 8
* 1 22
+ 0 1308
* 644 12
+ 1309 1310
+ 1311 645
= 2 1312
imp 1307 1313
imp 1292 1314
imp 1277 1315
imp 1262 1316
all 1317
all 1318
all 1319
all 1320
all 1321
all 1322
imp 1198 1323
imp 942 1324
imp 808 1325
imp 643 1326"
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
s 306
* 845 5
s 846
= 233 847
imp 848 89
all 849
imp 850 89
* 1 847
+ 852 112
= 17 853
imp 854 89
all 855
imp 856 89
imp 857 89
imp 851 858
imp 859 89
= 7 306
imp 861 89
all 862
imp 863 89
s 845
+ 865 1
= 866 251
imp 867 89
all 868
imp 869 89
imp 870 191
= 297 845
imp 872 89
all 873
imp 874 89
= 303 845
= 169 845
imp 877 89
all 878
imp 879 89
imp 880 359
all 881
all 882
* 865 5
s 884
= 363 885
imp 886 89
all 887
imp 888 89
* 1 885
+ 890 251
= 17 891
imp 892 89
all 893
imp 894 89
imp 895 89
imp 889 896
imp 897 89
imp 898 89
imp 883 899
imp 900 89
imp 901 89
imp 319 902
imp 903 89
imp 904 89
all 905
imp 906 89
imp 907 89
all 908
imp 909 89
imp 910 473
imp 911 89
imp 912 89
imp 876 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 875 927
imp 928 89
imp 871 929
imp 930 89
imp 931 496
imp 932 89
imp 933 89
imp 288 934
imp 935 89
imp 936 89
all 937
imp 938 89
imp 939 89
all 940
imp 941 89
imp 942 526
imp 943 89
imp 944 89
imp 271 945
imp 946 89
imp 947 89
all 948
imp 949 89
imp 950 89
all 951
imp 952 89
imp 864 953
all 954
imp 955 89
imp 860 956
imp 957 89
imp 958 89
imp 231 959
imp 960 89
imp 961 89
all 962
imp 963 89
imp 964 89
all 965
imp 966 89
* 51 127
s 968
= 233 969
imp 970 89
all 971
imp 972 89
* 1 969
+ 974 112
= 251 975
imp 976 89
all 977
imp 978 89
imp 979 89
imp 973 980
imp 981 89
* 306 127
s 983
= 169 984
imp 985 89
all 986
imp 987 89
* 1 984
+ 989 17
= 251 990
imp 991 89
all 992
imp 993 89
imp 994 89
imp 988 995
imp 996 89
* 51 17
+ 0 998
+ 999 846
= 1 1000
imp 997 1001
imp 982 1002
imp 967 1003
all 1004
all 1005
all 1006
all 1007
all 1008
imp 1009 1009
= 127 59
imp 1011 89
imp 813 1012
imp 1013 89
imp 1014 89
imp 706 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
* 234 436
s 1024
= 169 1025
imp 1026 89
all 1027
imp 1028 89
* 1 1025
+ 1030 17
= 564 1031
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1029 1036
imp 1037 89
= 363 127
imp 1039 89
all 1040
imp 1041 89
imp 1042 191
= 128 251
imp 1044 89
all 1045
imp 1046 89
+ 564 112
= 1048 302
= 363 403
imp 1050 89
all 1051
imp 1052 89
+ 408 251
= 17 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
imp 1053 1059
imp 1060 89
imp 1061 89
imp 399 1062
imp 1063 89
imp 1064 89
imp 319 1065
imp 1066 89
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
= 169 279
imp 1074 89
all 1075
imp 1076 89
imp 1077 359
all 1078
all 1079
* 290 5
s 1081
= 400 1082
imp 1083 89
all 1084
imp 1085 89
* 1 1082
+ 1087 127
= 17 1088
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
imp 1086 1093
imp 1094 89
imp 1095 89
imp 1080 1096
imp 1097 89
imp 1098 89
imp 319 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1107 470
imp 1108 89
imp 1109 89
imp 1073 1110
imp 1111 89
imp 1112 89
imp 1049 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
imp 1047 1127
imp 1128 89
imp 1043 1129
imp 1130 89
= 17 64
imp 1131 1132
imp 1038 1133
imp 1023 1134
all 1135
all 1136
all 1137
all 1138
all 1139
all 1140
all 1141
imp 1142 1142
= 400 112
imp 1144 89
all 1145
imp 1146 89
= 5 0
imp 1147 1148
= 113 127
imp 1150 89
all 1151
imp 1152 89
+ 436 112
= 1154 564
= 363 1082
imp 1156 89
all 1157
imp 1158 89
+ 1087 251
= 17 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 1159 1165
imp 1166 89
imp 1167 89
imp 1080 1168
imp 1169 89
imp 1170 89
imp 319 1171
imp 1172 89
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
= 169 272
imp 1180 89
all 1181
imp 1182 89
imp 1183 359
all 1184
all 1185
s 697
* 1187 5
s 1188
= 400 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 127
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 319 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
* 59 251
= 1215 17
imp 1216 89
imp 464 1217
imp 1218 89
imp 1219 89
imp 1214 1220
imp 1221 89
imp 1222 89
imp 1179 1223
imp 1224 89
imp 1225 89
imp 1155 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1153 1240
imp 1241 89
imp 1149 1242
imp 1243 89
= 400 232
imp 1245 89
all 1246
imp 1247 89
imp 1248 191
= 233 127
imp 1250 89
all 1251
imp 1252 89
+ 437 112
= 1254 564
= 169 401
imp 1256 89
all 1257
imp 1258 89
imp 1259 359
all 1260
all 1261
s 1187
* 1263 5
s 1264
= 400 1265
imp 1266 89
all 1267
imp 1268 89
* 1 1265
+ 1270 127
= 17 1271
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 1269 1276
imp 1277 89
imp 1278 89
imp 1262 1279
imp 1280 89
imp 1281 89
imp 319 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 1290 470
imp 1291 89
imp 1292 89
imp 1179 1293
imp 1294 89
imp 1295 89
imp 1255 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1253 1310
imp 1311 89
imp 1249 1312
imp 1313 89
+ 235 1
= 1315 232
imp 1316 89
all 1317
imp 1318 89
= 8 0
imp 1319 1320
= 233 234
imp 1322 89
all 1323
imp 1324 89
= 1254 707
= 169 585
imp 1327 89
all 1328
imp 1329 89
imp 1330 359
all 1331
all 1332
s 290
* 1334 5
s 1335
= 363 1336
imp 1337 89
all 1338
imp 1339 89
* 1 1336
+ 1341 251
= 17 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1340 1347
imp 1348 89
imp 1349 89
imp 1333 1350
imp 1351 89
imp 1352 89
imp 319 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
+ 251 127
* 59 1362
= 1363 17
imp 1364 89
imp 464 1365
imp 1366 89
imp 1367 89
imp 1290 1368
imp 1369 89
imp 1370 89
imp 1361 1371
imp 1372 89
imp 1373 89
imp 1326 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
all 1386
imp 1387 89
imp 1325 1388
imp 1389 89
imp 1321 1390
imp 1391 89
imp 1314 1392
imp 1244 1393
all 1394
all 1395
all 1396
all 1397
imp 1398 1398
= 169 0
imp 1400 89
all 1401
imp 1402 89
imp 1403 359
all 1404
all 1405
imp 319 89
imp 1406 1407
imp 1408 89
imp 1409 89
imp 319 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
= 216 6
imp 1419 89
all 1420
imp 1421 89
all 1422
= 216 17
imp 1424 89
all 1425
imp 1426 89
= 216 5
imp 1428 89
all 1429
imp 1430 89
= 216 69
imp 1432 89
all 1433
imp 1434 89
imp 1431 1435
imp 1427 1436
all 1437
all 1438
* 112 1
= 1440 17
imp 1441 89
all 1442
imp 1443 89
= 1440 69
imp 1445 89
all 1446
imp 1447 89
imp 1444 1448
all 1449
all 1450
all 1451
imp 173 108
all 1453
all 1454
= 25 69
imp 1456 89
all 1457
imp 1458 89
imp 1431 1459
all 1460
all 1461
= 8 112
imp 1463 89
all 1464
imp 1465 89
= 59 17
imp 1467 89
all 1468
imp 1469 89
imp 1466 1470
imp 1431 1471
all 1472
imp 121 89
imp 1473 1474
imp 1475 89
imp 1476 89
imp 1431 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
all 1482
all 1483
= 7 232
imp 1485 89
all 1486
imp 1487 89
* 232 1
+ 1489 5
= 1490 17
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1488 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
all 1500
all 1501
* 326 1
+ 1503 5
= 1504 127
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 330 1509
imp 1510 89
imp 1511 339
all 1512
all 1513
all 1514
all 1515
imp 339 89
all 1517
imp 1518 89
all 1519
all 1520
all 1521
imp 1431 197
all 1523
* 5 5
* 5 1525
s 1526
= 58 1527
imp 1528 89
all 1529
imp 1530 89
imp 1431 1531
all 1532
* 112 17
* 1534 59
* 148 70
= 1535 1536
all 1537
all 1538
all 1539
all 1540
= 216 127
imp 1542 89
all 1543
imp 1544 89
= 8 127
imp 1546 89
all 1547
imp 1548 89
= 59 251
imp 1550 89
all 1551
imp 1552 89
imp 1549 1553
imp 1431 1554
all 1555
= 25 112
imp 1557 89
all 1558
imp 1559 89
= 7 17
imp 1561 89
all 1562
imp 1563 89
* 168 251
s 1565
* 1566 5
* 232 251
s 1568
* 1569 1
s 1570
= 1567 1571
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1564 1578
imp 1560 1579
imp 1556 1580
imp 1545 1581
all 1582
all 1583
all 1584
all 1585
s 70
* 5 1587
+ 1588 1
* 17 1589
s 1590
s 69
* 1592 1587
= 1591 1593
all 1594
all 1595
all 1596
= 59 112
imp 1598 89
all 1599
imp 1600 89
imp 204 1601
imp 1431 1602
all 1603
= 7 112
imp 1605 89
all 1606
imp 1607 89
* 6 127
s 1609
* 1610 1
* 258 17
s 1612
= 1611 1613
imp 1614 89
all 1615
imp 1616 89
imp 1608 1617
all 1618
imp 1619 89
all 1620
imp 1621 89
imp 1604 1622
imp 1427 1623
all 1624
all 1625
s 1489
+ 1534 5
* 1627 1628
+ 17 1629
* 1 1628
+ 1631 17
* 1632 232
+ 1633 5
= 1630 1634
all 1635
all 1636
all 1637
all 1638
* 258 1
= 1640 5
imp 1641 89
all 1642
imp 1643 89
+ 251 5
= 1645 264
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 262 1650
imp 1651 89
imp 1644 1652
imp 271 1653
all 1654
all 1655
all 1656
all 1657
all 1658
= 216 112
imp 1660 89
all 1661
imp 1662 89
= 59 127
imp 1664 89
all 1665
imp 1666 89
imp 1466 1667
imp 1431 1668
all 1669
= 5 264
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
imp 262 1675
imp 1676 89
= 169 251
imp 1678 89
all 1679
imp 1680 89
* 168 436
s 1682
= 7 1683
imp 1684 89
all 1685
imp 1686 89
* 1 1683
+ 1688 5
= 564 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1687 1694
imp 1695 89
= 112 1689
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
imp 1687 1701
imp 1702 89
imp 1696 1703
imp 1681 1704
all 1705
all 1706
imp 1707 89
imp 1677 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1466 1713
imp 1670 1714
imp 1663 1715
all 1716
all 1717
all 1718
all 1719
imp 339 1549
all 1721
all 1722
all 1723
all 1724
imp 200 1564
all 1726
all 1727
= 400 252
imp 1729 89
all 1730
imp 1731 89
* 234 5
+ 1733 112
= 1734 251
* 234 1
+ 1736 17
= 1737 251
imp 1738 204
imp 1735 1739
imp 1732 1740
all 1741
all 1742
all 1743
all 1744
all 1745
all 1746
= 169 232
imp 1748 89
all 1749
imp 1750 89
+ 1489 17
= 1752 127
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
imp 1751 1757
imp 1758 89
= 1490 127
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
imp 1488 1764
imp 1765 89
imp 1766 104
imp 1759 1767
all 1768
all 1769
all 1770
all 1771
imp 339 1511
all 1773
all 1774
all 1775
all 1776
= 7 258
imp 1778 89
all 1779
imp 1780 89
+ 263 5
= 251 1782
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
imp 1781 1787
imp 1788 89
imp 1789 104
imp 271 1790
all 1791
all 1792
all 1793
all 1794
all 1795
= 128 5
imp 1797 89
all 1798
imp 1799 89
* 168 127
s 1801
= 7 1802
imp 1803 89
all 1804
imp 1805 89
* 1 1802
+ 1807 5
= 112 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1806 1813
imp 1814 89
imp 1696 1815
imp 1681 1816
all 1817
all 1818
imp 1819 89
all 1820
imp 1821 89
imp 1800 1822
imp 1473 1823
imp 1431 1824
all 1825
all 1826
all 1827
all 1828
s 1733
= 233 1830
imp 1831 89
all 1832
imp 1833 89
* 1 1830
+ 1835 112
= 17 1836
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 1834 1841
imp 1842 89
= 169 436
imp 1844 89
all 1845
imp 1846 89
* 168 564
s 1848
= 7 1849
imp 1850 89
all 1851
imp 1852 89
* 1 1849
+ 1854 5
= 302 1855
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
imp 1853 1860
imp 1861 89
imp 1862 339
imp 1847 1863
all 1864
all 1865
imp 1866 89
imp 1843 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
all 1875
all 1876
all 1877
all 1878
* 168 302
s 1880
= 7 1881
imp 1882 89
all 1883
imp 1884 89
* 1 1881
+ 1886 5
= 697 1887
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 1885 1892
imp 1893 89
imp 1894 1696
imp 1681 1895
all 1896
all 1897
= 169 112
imp 1899 89
all 1900
imp 1901 89
= 251 1808
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
imp 1806 1907
imp 1908 89
imp 1909 1696
imp 1902 1910
imp 1898 1911
all 1912
all 1913
all 1914
all 1915
all 1916
all 1917
all 1918
imp 1847 359
all 1920
all 1921
imp 1843 89
imp 1922 1923
imp 1924 89
imp 1925 89
imp 319 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
= 169 437
imp 1935 89
all 1936
imp 1937 89
imp 1938 359
all 1939
all 1940
* 234 112
s 1942
+ 1943 1
= 1944 237
imp 1945 89
all 1946
imp 1947 89
+ 242 1942
= 17 1949
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
imp 1948 1954
imp 1955 89
imp 1956 89
imp 1941 1957
imp 1958 89
imp 1959 89
imp 319 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1934 1968
all 1969
all 1970
imp 1934 89
all 1972
imp 1973 89
all 1974
+ 251 112
= 1976 436
= 363 1189
imp 1978 89
all 1979
imp 1980 89
+ 1194 251
= 17 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1981 1987
imp 1988 89
imp 1989 89
imp 1186 1990
imp 1991 89
imp 1992 89
imp 319 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
= 169 289
imp 2002 89
all 2003
imp 2004 89
imp 2005 359
all 2006
all 2007
s 302
* 2009 5
s 2010
= 400 2011
imp 2012 89
all 2013
imp 2014 89
* 1 2011
+ 2016 127
= 17 2017
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
imp 2015 2022
imp 2023 89
imp 2024 89
imp 2008 2025
imp 2026 89
imp 2027 89
imp 319 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
= 127 0
imp 712 2037
* 59 302
= 2039 17
imp 2040 89
imp 464 2041
imp 2042 89
imp 2043 89
imp 789 2044
imp 2045 89
imp 2046 89
imp 755 2047
imp 2048 89
imp 2049 89
imp 720 2050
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
imp 718 2064
imp 2065 89
imp 2038 2066
imp 2067 89
imp 466 2068
imp 464 2069
imp 2036 2070
imp 2001 2071
imp 1977 2072
all 2073
all 2074
all 2075
all 2076
all 2077
all 2078
all 2079
= 7 0
imp 2081 89
all 2082
imp 2083 89
= 51 0
imp 2084 2085
+ 0 112
= 2087 127
= 169 697
imp 2089 89
all 2090
imp 2091 89
imp 2092 359
all 2093
all 2094
* 707 5
s 2096
= 363 2097
imp 2098 89
all 2099
imp 2100 89
* 1 2097
+ 2102 251
= 17 2103
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
imp 2101 2108
imp 2109 89
imp 2110 89
imp 2095 2111
imp 2112 89
imp 2113 89
imp 319 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
= 400 218
imp 2123 89
all 2124
imp 2125 89
+ 223 127
= 17 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2126 2132
imp 2133 89
imp 2134 89
imp 1406 2135
imp 2136 89
imp 2137 89
imp 319 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
* 59 51
= 2147 17
imp 2148 89
imp 464 2149
imp 2150 89
imp 2151 89
imp 2146 2152
imp 2153 89
imp 2154 89
imp 2122 2155
imp 2156 89
imp 2157 89
imp 2088 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 97 2172
imp 2173 89
imp 2086 2174
imp 2175 89
all 2176
imp 180 2085
+ 127 112
= 2179 127
= 400 2097
imp 2181 89
all 2182
imp 2183 89
+ 2102 127
= 17 2185
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
imp 2184 2190
imp 2191 89
imp 2192 89
imp 2095 2193
imp 2194 89
imp 2195 89
imp 319 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 2152
imp 2205 89
imp 2206 89
imp 2122 2207
imp 2208 89
imp 2209 89
imp 2180 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 92 2224
imp 2225 89
imp 2178 2226
imp 2227 89
all 2228
= 400 847
imp 2230 89
all 2231
imp 2232 89
+ 852 127
= 17 2234
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
imp 2233 2239
imp 2240 89
* 252 575
s 2242
= 169 2243
imp 2244 89
all 2245
imp 2246 89
* 1 2243
+ 2248 17
= 596 2249
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
imp 2247 2254
imp 2255 89
imp 2256 934
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 526
imp 2265 89
imp 2266 89
imp 271 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 864 2275
all 2276
imp 2277 89
imp 2241 2278
imp 2279 89
imp 2280 89
imp 231 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
* 845 697
s 2290
= 169 2291
imp 2292 89
all 2293
imp 2294 89
* 1 2291
+ 2296 17
= 289 2297
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 2295 2302
imp 2303 89
= 866 306
imp 2305 89
all 2306
imp 2307 89
imp 2308 191
= 307 845
imp 2310 89
all 2311
imp 2312 89
+ 306 112
= 2314 845
= 169 306
imp 2316 89
all 2317
imp 2318 89
imp 2319 359
all 2320
all 2321
imp 2241 89
imp 2322 2323
imp 2324 89
imp 2325 89
imp 319 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 2334 470
imp 2335 89
imp 2336 89
imp 910 2337
imp 2338 89
imp 2339 89
imp 2315 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2313 2354
imp 2355 89
imp 2309 2356
imp 2357 89
imp 2358 496
imp 2359 89
imp 2360 89
imp 2304 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 826
imp 2370 89
imp 2371 89
imp 2289 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
= 233 885
imp 2380 89
all 2381
imp 2382 89
+ 890 112
= 17 2384
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
imp 2383 2389
imp 2390 89
= 7 845
imp 2392 89
all 2393
imp 2394 89
* 252 279
s 2396
= 169 2397
imp 2398 89
all 2399
imp 2400 89
* 1 2397
+ 2402 17
= 304 2403
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
imp 2401 2408
imp 2409 89
imp 2410 934
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
imp 2418 526
imp 2419 89
imp 2420 89
imp 271 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2395 2429
all 2430
imp 2431 89
imp 2391 2432
imp 2433 89
imp 2434 89
imp 231 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 584 934
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 526
imp 2452 89
imp 2453 89
imp 271 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2395 2462
all 2463
imp 2464 89
imp 2391 2465
imp 2466 89
imp 2467 89
imp 231 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
* 252 596
s 2477
= 169 2478
imp 2479 89
all 2480
imp 2481 89
* 1 2478
+ 2483 17
= 364 2484
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
imp 2482 2489
imp 2490 89
imp 2491 934
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 526
imp 2500 89
imp 2501 89
imp 271 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 864 2510
all 2511
imp 2512 89
imp 2241 2513
imp 2514 89
imp 2515 89
imp 231 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
* 845 289
s 2525
= 169 2526
imp 2527 89
all 2528
imp 2529 89
* 1 2526
+ 2531 17
= 272 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2530 2537
imp 2538 89
imp 2539 2361
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 826
imp 2548 89
imp 2549 89
imp 2524 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2476 2558
imp 256 2275
all 2560
imp 2561 89
imp 250 2562
imp 2563 89
imp 2564 89
imp 231 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
* 252 364
s 2574
= 169 2575
imp 2576 89
all 2577
imp 2578 89
v n17
* 1 2575
+ 2581 17
= 2580 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2579 2587
imp 2588 89
imp 2589 934
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 526
imp 2598 89
imp 2599 89
imp 271 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 568 2608
all 2609
imp 2610 89
imp 563 2611
imp 2612 89
imp 2613 89
imp 231 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
* 437 272
s 2623
= 169 2624
imp 2625 89
all 2626
imp 2627 89
* 1 2624
+ 2629 17
= 279 2630
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 2628 2635
imp 2636 89
= 866 436
imp 2638 89
all 2639
imp 2640 89
imp 2641 191
= 714 845
imp 2643 89
all 2644
imp 2645 89
= 719 845
imp 910 792
imp 2648 89
imp 2649 89
imp 2647 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2646 2664
imp 2665 89
imp 2642 2666
imp 2667 89
imp 2668 496
imp 2669 89
imp 2670 89
imp 2637 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2679 826
imp 2680 89
imp 2681 89
imp 2622 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2573 2690
all 2691
imp 2491 499
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 526
imp 2701 89
imp 2702 89
imp 271 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 256 2711
all 2712
imp 2713 89
imp 250 2714
imp 2715 89
imp 2716 89
imp 231 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
* 252 2580
s 2726
= 169 2727
imp 2728 89
all 2729
imp 2730 89
* 1 2727
+ 2732 17
= 320 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2731 2738
imp 2739 89
imp 2740 657
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 526
imp 2749 89
imp 2750 89
imp 271 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 568 2759
all 2760
imp 2761 89
imp 563 2762
imp 2763 89
imp 2764 89
imp 231 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
* 437 279
s 2774
= 169 2775
imp 2776 89
all 2777
imp 2778 89
* 1 2775
+ 2780 17
= 304 2781
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 2779 2786
imp 2787 89
imp 2788 816
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 826
imp 2797 89
imp 2798 89
imp 2773 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2725 2807
all 2808
all 2809
= 2580 281
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 278 2815
imp 2816 89
imp 2817 499
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2825 526
imp 2826 89
imp 2827 89
imp 271 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 256 2836
all 2837
imp 2838 89
imp 250 2839
imp 2840 89
imp 2841 89
imp 231 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
v n19
= 2851 577
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
imp 574 2856
imp 2857 89
imp 2858 657
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 526
imp 2867 89
imp 2868 89
imp 271 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 568 2877
all 2878
imp 2879 89
imp 563 2880
imp 2881 89
imp 2882 89
imp 231 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
= 575 699
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
imp 696 2896
imp 2897 89
imp 2898 816
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 826
imp 2907 89
imp 2908 89
imp 2891 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2850 2917
all 2918
all 2919
all 2920
hyp
mp 843 2922 2922
spec 842 251 2923
spec 2921 127 2924
spec 2810 845 2925
spec 2692 306 2926
spec 2559 1 2927
mp 2443 2928 2922
+ 0 968
* 845 112
+ 2930 2931
* 845 17
+ 2932 2933
= 5 2934
* 51 251
+ 0 2936
* 845 127
+ 2937 2938
+ 2939 2931
= 17 2940
= 112 1
* 51 436
+ 0 2943
* 845 251
+ 2944 2945
+ 2946 2938
= 13 2947
= 1 17
* 306 564
s 2950
= 363 2951
imp 2952 89
all 2953
imp 2954 89
* 1 2951
+ 2956 251
= 302 2957
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 2955 2962
imp 2963 89
+ 437 1
* 51 564
s 2966
= 2965 2967
imp 2968 89
all 2969
imp 2970 89
* 1 2967
+ 2972 436
= 302 2973
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
imp 2971 2978
imp 2979 89
imp 860 2513
imp 2981 89
imp 2982 89
imp 231 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
* 51 302
s 2992
= 708 2993
imp 2994 89
all 2995
imp 2996 89
* 1 2993
+ 2998 564
= 697 2999
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
imp 2997 3004
imp 3005 89
* 306 302
s 3007
= 2965 3008
imp 3009 89
all 3010
imp 3011 89
* 1 3008
+ 3013 436
= 697 3014
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 3012 3019
imp 3020 89
= 1 2946
imp 3021 3022
imp 3006 3023
imp 2991 3024
imp 864 2608
all 3026
imp 3027 89
imp 860 3028
imp 3029 89
imp 3030 89
imp 231 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
+ 2009 1
* 51 697
s 3041
= 3040 3042
imp 3043 89
all 3044
imp 3045 89
* 1 3042
+ 3047 302
= 289 3048
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
imp 3046 3053
imp 3054 89
* 306 697
s 3056
= 169 3057
imp 3058 89
all 3059
imp 3060 89
* 1 3057
+ 3062 17
= 289 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 3061 3068
imp 3069 89
+ 0 2966
+ 3071 846
= 1 3072
imp 3070 3073
imp 3055 3074
imp 3039 3075
all 3076
imp 2740 934
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 526
imp 3086 89
imp 3087 89
imp 271 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 864 3096
all 3097
imp 3098 89
imp 860 3099
imp 3100 89
imp 3101 89
imp 231 3102
imp 3103 89
imp 3104 89
all 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
* 51 289
s 3111
= 233 3112
imp 3113 89
all 3114
imp 3115 89
* 1 3112
+ 3117 112
= 272 3118
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 3116 3123
imp 3124 89
* 306 289
s 3126
= 169 3127
imp 3128 89
all 3129
imp 3130 89
* 1 3127
+ 3132 17
= 272 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3131 3138
imp 3139 89
imp 3140 1001
imp 3125 3141
imp 3110 3142
all 3143
all 3144
= 2851 281
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 278 3150
imp 3151 89
imp 3152 934
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
imp 3160 526
imp 3161 89
imp 3162 89
imp 271 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 864 3171
all 3172
imp 3173 89
imp 860 3174
imp 3175 89
imp 3176 89
imp 231 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
= 279 975
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 973 3190
imp 3191 89
= 279 990
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
imp 988 3197
imp 3198 89
imp 3199 1001
imp 3192 3200
imp 3185 3201
all 3202
all 3203
all 3204
mp 1009 2922 2922
spec 1008 564 3206
spec 3205 436 3207
spec 3145 251 3208
spec 3077 127 3209
spec 3025 5 3210
mp 2289 3211 2922
mp 2980 3212 2922
mp 2964 3213 2922
refl 5
law 3215
subst 2949 5 2939 3214 3216
+ 2946 1
= 3218 2947
= 1 5
= 845 0
imp 2308 3221
* 59 845
= 3223 17
imp 3224 89
imp 464 3225
imp 3226 89
imp 3227 89
imp 2334 3228
imp 3229 89
imp 3230 89
imp 910 3231
imp 3232 89
imp 3233 89
imp 2315 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
imp 2313 3248
imp 3249 89
imp 3222 3250
imp 3251 89
* 845 564
s 3253
= 400 3254
imp 3255 89
all 3256
imp 3257 89
* 1 3254
+ 3259 127
= 302 3260
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
imp 3258 3265
imp 3266 89
= 112 59
imp 3268 89
imp 2358 3269
imp 3270 89
imp 3271 89
imp 2539 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
* 845 302
s 3281
= 363 3282
imp 3283 89
all 3284
imp 3285 89
* 1 3282
+ 3287 251
= 697 3288
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
imp 3286 3293
imp 3294 89
* 1 127
= 5 3296
imp 2358 3297
imp 3295 3298
imp 3280 3299
* 845 272
s 3301
= 169 3302
imp 3303 89
all 3304
imp 3305 89
* 1 3302
+ 3307 17
= 279 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 3306 3313
imp 3314 89
imp 2358 1012
imp 3316 89
imp 3317 89
imp 3315 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 2358 1132
imp 2304 3327
imp 3326 3328
all 3329
* 845 279
s 3331
= 169 3332
imp 3333 89
all 3334
imp 3335 89
* 1 3332
+ 3337 17
= 304 3338
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
imp 3336 3343
imp 3344 89
imp 3345 3318
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 2539 3327
imp 3353 3354
all 3355
all 3356
* 437 304
s 3358
= 169 3359
imp 3360 89
all 3361
imp 3362 89
* 1 3359
+ 3364 17
= 575 3365
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
imp 3363 3370
imp 3371 89
imp 2668 1012
imp 3373 89
imp 3374 89
imp 3372 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
* 234 272
s 3384
= 169 3385
imp 3386 89
all 3387
imp 3388 89
* 1 3385
+ 3390 17
= 279 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 3389 3396
imp 3397 89
= 866 127
imp 3399 89
all 3400
imp 3401 89
imp 3402 191
= 128 845
imp 3404 89
all 3405
imp 3406 89
= 1048 845
imp 910 1110
imp 3409 89
imp 3410 89
imp 3408 3411
imp 3412 89
imp 3413 89
all 3414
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
imp 3407 3425
imp 3426 89
imp 3403 3427
imp 3428 89
imp 3429 1132
imp 3398 3430
imp 3383 3431
all 3432
all 3433
all 3434
* 437 575
s 3436
= 169 3437
imp 3438 89
all 3439
imp 3440 89
* 1 3437
+ 3442 17
= 596 3443
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
imp 3441 3448
imp 3449 89
imp 3450 1015
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
* 234 279
s 3459
= 169 3460
imp 3461 89
all 3462
imp 3463 89
* 1 3460
+ 3465 17
= 304 3466
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
imp 3464 3471
imp 3472 89
imp 3473 1133
imp 3458 3474
all 3475
all 3476
all 3477
all 3478
= 364 699
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
imp 696 3484
imp 3485 89
imp 3486 1015
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
= 575 1031
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 1029 3499
imp 3500 89
imp 3501 1133
imp 3494 3502
all 3503
all 3504
all 3505
all 3506
all 3507
mp 1142 2922 2922
spec 1141 564 3509
spec 3508 436 3510
spec 3479 845 3511
spec 3435 306 3512
spec 3357 1 3513
spec 3330 112 3514
spec 3300 845 3515
mp 2369 3516 2922
mp 3267 3517 2922
+ 306 51
= 3519 1
+ 51 51
+ 51 3521
= 1 845
= 845 1
+ 3521 51
+ 3521 1
+ 51 216
= 3526 3527
+ 51 5
+ 3529 1
+ 51 8
= 3530 3531
all 3532
spec 23 51 2922
spec 3533 51 3534
spec 3528 51 3535
s 3521
= 1 3525
= 3525 1
+ 3521 0
s 3540
= 3541 193
add0 3521
law 3543
refl 3541
law 3545
subst 3542 3540 3521 3544 3546
addS 3521 0
law 3548
subst 3539 3541 3537 3547 3549
refl 3525
law 3551
subst 3538 3525 3537 3550 3552
= 845 193
= 1 3521
= 3521 1
+ 51 0
s 3557
= 3558 193
add0 51
law 3560
refl 3558
law 3562
subst 3559 3557 51 3561 3563
addS 51 0
law 3565
subst 3556 3558 306 3564 3566
refl 3521
law 3568
subst 3555 3521 306 3567 3569
refl 845
law 3571
subst 3554 306 3521 3570 3572
subst 3524 3537 3525 3553 3573
subst 3524 3525 3522 3536 3574
subst 3523 845 3522 3575 3572
+ 1 51
= 3519 3577
refl 3519
law 3579
subst 3578 306 3521 3570 3580
subst 3520 3525 3522 3536 3581
subst 3520 3522 845 3576 3582
+ 845 1
= 3584 306
imp 3585 89
all 3586
imp 3587 89
imp 3588 2085
= 307 306
imp 3590 89
all 3591
imp 3592 89
= 2314 306
= 363 847
imp 3595 89
all 3596
imp 3597 89
+ 852 251
= 17 3599
imp 3600 89
all 3601
imp 3602 89
imp 3603 89
imp 3598 3604
imp 3605 89
imp 3606 89
imp 2322 3607
imp 3608 89
imp 3609 89
imp 319 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 2334 2152
imp 3619 89
imp 3620 89
imp 3618 3621
imp 3622 89
imp 3623 89
imp 3594 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3593 3638
imp 3639 89
imp 3589 3640
imp 3641 89
= 3584 51
imp 3643 89
all 3644
imp 3645 89
= 306 0
imp 3646 3647
= 216 306
imp 3649 89
all 3650
imp 3651 89
+ 51 112
= 3653 306
= 169 51
imp 3655 89
all 3656
imp 3657 89
imp 3658 359
all 3659
all 3660
* 306 5
s 3662
= 400 3663
imp 3664 89
all 3665
imp 3666 89
* 1 3663
+ 3668 127
= 17 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
imp 3667 3674
imp 3675 89
imp 3676 89
imp 3661 3677
imp 3678 89
imp 3679 89
imp 319 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
* 59 306
= 3689 17
imp 3690 89
imp 464 3691
imp 3692 89
imp 3693 89
imp 3688 3694
imp 3695 89
imp 3696 89
imp 3618 3697
imp 3698 89
imp 3699 89
imp 3654 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3652 3714
imp 3715 89
imp 3648 3716
imp 3717 89
imp 3588 191
imp 3618 2337
imp 3720 89
imp 3721 89
imp 3594 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3593 3736
imp 3737 89
imp 3719 3738
imp 3739 89
= 307 0
imp 2308 3741
+ 306 127
* 59 3743
= 3744 17
imp 3745 89
imp 464 3746
imp 3747 89
imp 3748 89
imp 2334 3749
imp 3750 89
imp 3751 89
imp 910 3752
imp 3753 89
imp 3754 89
imp 2315 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 2313 3769
imp 3770 89
imp 3742 3771
imp 3772 89
imp 3740 3773
imp 3718 3774
imp 3646 1148
imp 3688 1220
imp 3777 89
imp 3778 89
imp 3618 3779
imp 3780 89
imp 3781 89
imp 3654 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3652 3796
imp 3797 89
imp 3776 3798
imp 3799 89
imp 2308 1320
imp 2334 1368
imp 3802 89
imp 3803 89
imp 910 3804
imp 3805 89
imp 3806 89
imp 2315 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
all 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 2313 3821
imp 3822 89
imp 3801 3823
imp 3824 89
imp 3740 3825
imp 3800 3826
all 3827
= 3584 112
imp 3829 89
all 3830
imp 3831 89
imp 3832 1148
= 113 306
imp 3834 89
all 3835
imp 3836 89
= 1154 306
imp 3618 1223
imp 3839 89
imp 3840 89
imp 3838 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3837 3855
imp 3856 89
imp 3833 3857
imp 3858 89
= 3584 232
imp 3860 89
all 3861
imp 3862 89
imp 3863 191
= 233 306
imp 3865 89
all 3866
imp 3867 89
= 1254 306
imp 3618 1293
imp 3870 89
imp 3871 89
imp 3869 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3868 3886
imp 3887 89
imp 3864 3888
imp 3889 89
= 866 232
imp 3891 89
all 3892
imp 3893 89
imp 3894 1320
= 233 845
imp 3896 89
all 3897
imp 3898 89
= 1254 845
imp 910 1371
imp 3901 89
imp 3902 89
imp 3900 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3899 3917
imp 3918 89
imp 3895 3919
imp 3920 89
imp 3890 3921
imp 3859 3922
all 3923
all 3924
mp 1398 2922 2922
spec 1397 306 3926
spec 3925 51 3927
spec 3828 306 3928
spec 3775 51 3929
imp 3646 191
imp 3688 470
imp 3932 89
imp 3933 89
imp 3618 3934
imp 3935 89
imp 3936 89
imp 3654 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3652 3951
imp 3952 89
imp 3931 3953
imp 3954 89
= 1 306
refl 306
law 3957
subst 3956 306 3521 3570 3958
= 307 51
imp 3960 89
all 3961
imp 3962 89
imp 3963 2085
= 216 51
imp 3965 89
all 3966
imp 3967 89
= 3653 51
= 363 3663
imp 3970 89
all 3971
imp 3972 89
+ 3668 251
= 17 3974
imp 3975 89
all 3976
imp 3977 89
imp 3978 89
imp 3973 3979
imp 3980 89
imp 3981 89
imp 3661 3982
imp 3983 89
imp 3984 89
imp 319 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3688 2152
imp 3994 89
imp 3995 89
imp 3993 3996
imp 3997 89
imp 3998 89
imp 3969 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 3968 4013
imp 4014 89
imp 3964 4015
imp 4016 89
imp 3741 89
all 4018
imp 4019 89
imp 4020 2085
= 2 51
imp 4022 89
all 4023
imp 4024 89
= 2087 51
imp 3993 2155
imp 4027 89
imp 4028 89
imp 4026 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4025 4043
imp 4044 89
imp 4021 4045
imp 4046 89
imp 3963 191
imp 3993 3934
imp 4049 89
imp 4050 89
imp 3969 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 3968 4065
imp 4066 89
imp 4048 4067
imp 4068 89
= 216 0
imp 3646 4070
+ 51 127
* 59 4072
= 4073 17
imp 4074 89
imp 464 4075
imp 4076 89
imp 4077 89
imp 3688 4078
imp 4079 89
imp 4080 89
imp 3618 4081
imp 4082 89
imp 4083 89
imp 3654 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 3652 4098
imp 4099 89
imp 4071 4100
imp 4101 89
imp 4069 4102
imp 4047 4103
imp 4020 1148
imp 2146 1220
imp 4106 89
imp 4107 89
imp 3993 4108
imp 4109 89
imp 4110 89
imp 4026 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4025 4125
imp 4126 89
imp 4105 4127
imp 4128 89
imp 3646 1320
imp 3688 1368
imp 4131 89
imp 4132 89
imp 3618 4133
imp 4134 89
imp 4135 89
imp 3654 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 3652 4150
imp 4151 89
imp 4130 4152
imp 4153 89
imp 4069 4154
imp 4129 4155
all 4156
= 307 112
imp 4158 89
all 4159
imp 4160 89
imp 4161 1148
= 113 51
imp 4163 89
all 4164
imp 4165 89
= 1154 51
imp 3993 1223
imp 4168 89
imp 4169 89
imp 4167 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4166 4184
imp 4185 89
imp 4162 4186
imp 4187 89
= 307 232
imp 4189 89
all 4190
imp 4191 89
imp 4192 191
= 233 51
imp 4194 89
all 4195
imp 4196 89
= 1254 51
imp 3993 1293
imp 4199 89
imp 4200 89
imp 4198 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4197 4215
imp 4216 89
imp 4193 4217
imp 4218 89
imp 3863 1320
imp 3618 1371
imp 4221 89
imp 4222 89
imp 3869 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 3868 4237
imp 4238 89
imp 4220 4239
imp 4240 89
imp 4219 4241
imp 4188 4242
all 4243
all 4244
spec 1397 51 3926
spec 4245 0 4246
spec 4157 51 4247
spec 4104 51 4248
spec 2176 51 2922
mp 4047 4249 4250
spec 2228 51 2922
mp 4017 4251 4252
subst 3955 3521 306 3959 4253
mp 3718 3930 4254
spec 2228 306 2922
mp 3642 4255 4256
subst 2358 3519 845 3583 4257
mp 3252 3518 4258
refl 1
law 4260
subst 3220 1 2931 4259 4261
refl 2940
law 4263
subst 3219 2931 1 4262 4264
subst 2948 2939 5 3217 4265
subst 2942 8 2940 4266 2922
intro 4267
mp 825 2922 2922
intro 4269
intro 4270
mp 2370 2922 4271
intro 4272
dne 4273
mp 825 4268 4274
intro 4275
mp 2369 2922 2922
intro 4277
intro 4278
mp 2370 2922 4279
intro 4280
dne 4281
mp 2369 4276 4282
intro 4283
mp 2371 2922 2922
intro 4285
intro 4286
mp 2373 2922 4287
intro 4288
dne 4289
mp 2371 4284 4290
intro 4291
mp 2289 2922 2922
intro 4293
intro 4294
mp 2373 2922 4295
intro 4296
dne 4297
mp 2289 4292 4298
intro 4299
mp 2374 4300 2922
mp 2941 2922 4301
intro 4302
gen 4303
mp 2376 2922 4304
intro 4305
dne 4306
mp 2935 2922 4307
intro 4308
gen 4309
mp 2379 2929 4310
intro 4311
dne 4312
intro 4313
intro 4314
intro 4315
intro 4316
gen 4317
gen 4318
gen 4319
gen 4320
gen 4321
gen 4322
intro 4323
intro 4324
intro 4325
intro 4326
intro 4327
spec 1974 1 2922
= 169 17
imp 4330 89
all 4331
imp 4332 89
imp 4333 2085
= 25 17
imp 4335 89
all 4336
imp 4337 89
= 1976 251
= 363 2011
imp 4340 89
all 4341
imp 4342 89
+ 2016 251
= 17 4344
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
imp 4343 4349
imp 4350 89
imp 4351 89
imp 2008 4352
imp 4353 89
imp 4354 89
imp 319 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 2036 2152
imp 4364 89
imp 4365 89
imp 4363 4366
imp 4367 89
imp 4368 89
imp 4339 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4338 4383
imp 4384 89
imp 4334 4385
imp 4386 89
* 52 51
= 4388 1
+ 5 0
= 4390 5
+ 17 0
= 4392 17
= 169 564
imp 4394 89
all 4395
imp 4396 89
imp 4397 359
all 4398
all 4399
* 252 5
s 4401
= 400 4402
imp 4403 89
all 4404
imp 4405 89
* 1 4402
+ 4407 127
= 17 4408
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
imp 4406 4413
imp 4414 89
imp 4415 89
imp 4400 4416
imp 4417 89
imp 4418 89
imp 319 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
= 233 218
imp 4428 89
all 4429
imp 4430 89
+ 223 112
= 17 4432
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 4431 4437
imp 4438 89
imp 4439 89
imp 1406 4440
imp 4441 89
imp 4442 89
imp 319 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
= 2147 5
= 233 112
imp 4453 89
all 4454
imp 4455 89
imp 4456 2085
= 113 112
imp 4458 89
all 4459
imp 4460 89
= 1154 436
imp 1214 2152
imp 4463 89
imp 4464 89
imp 2001 4465
imp 4466 89
imp 4467 89
imp 4462 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4461 4482
imp 4483 89
imp 4457 4484
imp 4485 89
imp 4452 4486
imp 4451 4487
imp 4427 4488
imp 4427 4489
imp 4393 4490
+ 112 0
= 4492 112
= 363 439
imp 4494 89
all 4495
imp 4496 89
+ 444 251
= 17 4498
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 4497 4503
imp 4504 89
imp 4505 89
imp 435 4506
imp 4507 89
imp 4508 89
imp 319 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 563 89
imp 435 4518
imp 4519 89
imp 4520 89
imp 319 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
= 400 127
imp 4530 89
all 4531
imp 4532 89
imp 4533 2085
= 128 127
imp 4535 89
all 4536
imp 4537 89
= 1048 564
imp 1107 2152
imp 4540 89
imp 4541 89
imp 1179 4542
imp 4543 89
imp 4544 89
imp 4539 4545
imp 4546 89
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 4538 4559
imp 4560 89
imp 4534 4561
imp 4562 89
imp 2148 4563
imp 4451 4564
imp 4529 4565
imp 4517 4566
imp 4493 4567
all 4568
+ 127 0
= 4570 127
= 363 251
imp 4572 89
all 4573
imp 4574 89
imp 4575 2085
= 297 251
imp 4577 89
all 4578
imp 4579 89
= 303 302
imp 428 2152
imp 4582 89
imp 4583 89
imp 1073 4584
imp 4585 89
imp 4586 89
imp 4581 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
all 4599
imp 4600 89
imp 4580 4601
imp 4602 89
imp 4576 4603
imp 4604 89
imp 2148 4605
imp 4451 4606
imp 2204 4607
imp 2122 4608
imp 4571 4609
all 4610
all 4611
= 2965 436
imp 4613 89
all 4614
imp 4615 89
imp 4616 2085
= 714 436
imp 4618 89
all 4619
imp 4620 89
= 719 697
= 363 764
imp 4623 89
all 4624
imp 4625 89
+ 769 251
= 17 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 4626 4632
imp 4633 89
imp 4634 89
imp 762 4635
imp 4636 89
imp 4637 89
imp 319 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 789 2152
imp 4647 89
imp 4648 89
imp 4646 4649
imp 4650 89
imp 4651 89
imp 4622 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4621 4666
imp 4667 89
imp 4617 4668
imp 4669 89
imp 2148 4670
imp 464 4671
imp 2036 4672
imp 4363 4673
imp 4339 4674
all 4675
all 4676
all 4677
= 708 564
imp 4679 89
all 4680
imp 4681 89
imp 4682 2037
+ 564 1
= 4684 564
imp 4685 89
all 4686
imp 4687 89
+ 289 112
= 4689 289
= 400 730
imp 4691 89
all 4692
imp 4693 89
+ 735 127
= 17 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
imp 4694 4700
imp 4701 89
imp 4702 89
imp 727 4703
imp 4704 89
imp 4705 89
imp 319 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 2044
imp 4715 89
imp 4716 89
imp 755 4717
imp 4718 89
imp 4719 89
imp 4690 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4688 4734
imp 4735 89
imp 4683 4736
imp 4737 89
imp 466 4738
imp 464 4739
imp 1214 4740
imp 2001 4741
imp 4462 4742
all 4743
all 4744
all 4745
all 4746
= 1976 564
= 3040 436
imp 4749 89
all 4750
imp 4751 89
imp 4752 2037
= 714 302
imp 4754 89
all 4755
imp 4756 89
= 719 272
= 169 364
imp 4759 89
all 4760
imp 4761 89
imp 4762 359
all 4763
all 4764
s 575
* 4766 5
s 4767
= 363 4768
imp 4769 89
all 4770
imp 4771 89
* 1 4768
+ 4773 251
= 17 4774
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
imp 4772 4779
imp 4780 89
imp 4781 89
imp 4765 4782
imp 4783 89
imp 4784 89
imp 319 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 2047
imp 4794 89
imp 4795 89
imp 4758 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4757 4810
imp 4811 89
imp 4753 4812
imp 4813 89
imp 466 4814
imp 464 4815
imp 2036 4816
imp 1179 4817
imp 4748 4818
all 4819
all 4820
all 4821
all 4822
all 4823
spec 2079 5 2922
spec 4824 5 4825
spec 4747 51 4826
spec 4678 0 4827
spec 4612 1 4828
spec 4569 1 4829
spec 4491 51 4830
add0 5
law 4832
mp 4391 4831 4833
mp 1934 4834 2922
mp 1934 4835 2922
mp 1418 4836 2922
* 5 51
* 4838 51
= 4839 1
spec 53 1 2922
= 4839 52
refl 4388
law 4843
subst 4842 52 1 4841 4844
subst 4840 52 1 4841 4845
mp 4389 4837 4846
mp 4387 2922 4847
intro 4848
gen 4849
mp 1973 4329 4850
intro 4851
dne 4852
gen 4853
mp 2229 4328 4854
intro 4855
imp 1403 2085
= 2 17
imp 4858 89
all 4859
imp 4860 89
= 2087 251
imp 4363 2155
imp 4863 89
imp 4864 89
imp 4862 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
imp 4861 4879
imp 4880 89
imp 4857 4881
imp 4882 89
* 55 51
= 4884 1
+ 0 5
= 4886 5
+ 0 17
= 4888 17
= 233 4402
imp 4890 89
all 4891
imp 4892 89
+ 4407 112
= 17 4894
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
imp 4893 4899
imp 4900 89
imp 4901 89
imp 4400 4902
imp 4903 89
imp 4904 89
imp 319 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
= 4884 5
= 233 0
imp 4915 89
all 4916
imp 4917 89
imp 4918 2085
= 2 112
imp 4920 89
all 4921
imp 4922 89
= 2087 436
imp 2001 2155
imp 4925 89
imp 4926 89
imp 4924 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4923 4941
imp 4942 89
imp 4919 4943
imp 4944 89
imp 4914 4945
imp 4913 4946
imp 1418 4947
imp 4427 4948
imp 4889 4949
= 2087 112
= 400 0
imp 4952 89
all 4953
imp 4954 89
imp 4955 2085
= 2 127
imp 4957 89
all 4958
imp 4959 89
= 2087 564
imp 1179 2155
imp 4962 89
imp 4963 89
imp 4961 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4960 4978
imp 4979 89
imp 4956 4980
imp 4981 89
imp 2148 4982
imp 464 4983
imp 2146 4984
imp 4517 4985
imp 4951 4986
all 4987
+ 0 127
= 4989 127
= 233 2097
imp 4991 89
all 4992
imp 4993 89
+ 2102 112
= 17 4995
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
imp 4994 5000
imp 5001 89
imp 5002 89
imp 2095 5003
imp 5004 89
imp 5005 89
imp 319 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
= 363 0
imp 5015 89
all 5016
imp 5017 89
imp 5018 2085
= 2 251
imp 5020 89
all 5021
imp 5022 89
= 2087 302
imp 1073 2155
imp 5025 89
imp 5026 89
imp 5024 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5023 5041
imp 5042 89
imp 5019 5043
imp 5044 89
imp 2148 5045
imp 5014 5046
imp 2146 5047
imp 2122 5048
imp 4990 5049
all 5050
all 5051
= 2965 0
imp 5053 89
all 5054
imp 5055 89
imp 5056 2085
= 2 436
imp 5058 89
all 5059
imp 5060 89
= 2087 697
imp 4646 2155
imp 5063 89
imp 5064 89
imp 5062 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 5061 5079
imp 5080 89
imp 5057 5081
imp 5082 89
imp 2148 5083
imp 464 5084
imp 2146 5085
imp 4363 5086
imp 4862 5087
all 5088
all 5089
all 5090
= 708 0
imp 5092 89
all 5093
imp 5094 89
imp 5095 2037
= 2 564
imp 5097 89
all 5098
imp 5099 89
= 2087 289
imp 2146 2044
imp 5102 89
imp 5103 89
imp 755 5104
imp 5105 89
imp 5106 89
imp 5101 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5100 5121
imp 5122 89
imp 5096 5123
imp 5124 89
imp 466 5125
imp 464 5126
imp 2146 5127
imp 2001 5128
imp 4924 5129
all 5130
all 5131
all 5132
all 5133
spec 4824 0 4825
spec 5134 51 5135
spec 5091 5 5136
spec 5052 1 5137
spec 4988 51 5138
spec 4950 1 5139
spec 3 5 2922
mp 4887 5140 5141
mp 1934 5142 2922
mp 1418 5143 2922
mp 1934 5144 2922
* 217 51
= 5146 1
= 5146 52
spec 56 1 2922
refl 4884
law 5150
subst 5148 55 1 5149 5151
subst 5147 52 1 4841 5152
mp 4885 5145 5153
mp 4883 2922 5154
intro 5155
gen 5156
mp 1973 4329 5157
intro 5158
dne 5159
gen 5160
mp 2177 4856 5161
intro 5162
spec 181 436 2922
= 3040 564
imp 5165 89
all 5166
imp 5167 89
= 4684 5
imp 5169 89
all 5170
imp 5171 89
= 3040 5
imp 5173 89
all 5174
imp 5175 89
imp 5172 5176
imp 5168 5177
+ 1187 1
= 5179 17
imp 5180 89
all 5181
imp 5182 89
= 5179 5
imp 5184 89
all 5185
imp 5186 89
imp 108 5187
imp 5183 5188
all 5189
spec 125 437 2922
spec 5190 251 5191
spec 5178 436 5192
mp 712 5193 2922
spec 716 112 2922
mp 1977 5195 2922
intro 5196
mp 718 5194 5197
mp 4682 5164 5198
intro 5199
dne 5200
intro 5201
mp 2038 2922 5202
+ 302 436
= 5204 697
= 233 1189
imp 5206 89
all 5207
imp 5208 89
+ 1194 112
= 17 5210
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 5209 5215
imp 5216 89
imp 5217 89
imp 1186 5218
imp 5219 89
imp 5220 89
imp 319 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
* 59 564
= 5230 17
imp 5231 89
imp 5229 5232
imp 5233 89
imp 5234 89
imp 428 5235
imp 5236 89
imp 5237 89
imp 4646 5238
imp 5239 89
imp 5240 89
imp 5205 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
spec 2062 112 2922
+ 564 251
= 5254 302
= 708 403
imp 5256 89
all 5257
imp 5258 89
+ 408 564
= 17 5260
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
imp 5259 5265
imp 5266 89
imp 5267 89
imp 399 5268
imp 5269 89
imp 5270 89
imp 319 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
= 233 2011
imp 5280 89
all 5281
imp 5282 89
+ 2016 112
= 17 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5283 5289
imp 5290 89
imp 5291 89
imp 2008 5292
imp 5293 89
imp 5294 89
imp 319 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
* 59 436
= 5304 127
imp 5305 89
imp 5303 5306
imp 5307 89
imp 5308 89
imp 1107 5309
imp 5310 89
imp 5311 89
imp 5279 5312
imp 5313 89
imp 5314 89
imp 5255 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
spec 5250 17 2922
+ 436 127
= 5325 564
= 2965 1082
imp 5327 89
all 5328
imp 5329 89
+ 1087 436
= 17 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
imp 5330 5336
imp 5337 89
imp 5338 89
imp 1080 5339
imp 5340 89
imp 5341 89
imp 319 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
* 70 251
= 5351 112
imp 5352 89
imp 5014 5353
imp 5354 89
imp 5355 89
imp 2001 5356
imp 5357 89
imp 5358 89
imp 5350 5359
imp 5360 89
imp 5361 89
imp 5326 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
spec 5321 5 2922
imp 2036 470
imp 5369 89
imp 5370 89
imp 2001 5371
imp 5372 89
imp 5373 89
imp 1977 5374
imp 5375 89
spec 5365 1 2922
mp 1977 2922 2922
mp 2001 2922 2922
mp 2036 2922 2922
mp 464 2922 2922
mp 466 5381 2922
intro 5382
mp 469 5380 5383
intro 5384
mp 5370 5379 5385
intro 5386
mp 5373 5378 5387
intro 5388
mp 5376 5377 5389
intro 5390
mp 5367 5368 5391
intro 5392
mp 5323 5324 5393
intro 5394
mp 5252 5253 5395
intro 5396
intro 5397
mp 2065 5203 5398
intro 5399
intro 5400
intro 5401
intro 5402
intro 5403
intro 5404
gen 5405
gen 5406
gen 5407
gen 5408
gen 5409
gen 5410
gen 5411
mp 2080 5163 5412
intro 5413
imp 250 89
imp 1941 5415
imp 5416 89
imp 5417 89
imp 319 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 1974 5429
all 5430
imp 4451 89
all 5432
imp 5433 89
ind 1974
spec 5432 51 2922
mp 1418 5436 2922
intro 5437
mp 5434 5435 5438
= 169 707
imp 5440 89
all 5441
imp 5442 89
imp 5443 359
all 5444
all 5445
s 252
* 5447 5
s 5448
= 233 5449
imp 5450 89
all 5451
imp 5452 89
* 1 5449
+ 5454 112
= 17 5455
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
imp 5453 5460
imp 5461 89
imp 5462 89
imp 5446 5463
imp 5464 89
imp 5465 89
imp 319 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
spec 5475 58 2922
* 252 112
s 5479
+ 5480 1
= 5481 5449
imp 5482 89
all 5483
imp 5484 89
+ 5454 5479
= 17 5486
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
imp 5485 5491
imp 5492 89
imp 5493 89
imp 5446 5494
imp 5495 89
imp 5496 89
imp 319 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 4913 5505
spec 1970 5 2922
spec 5506 1 5507
mp 1934 5508 2922
mp 1968 5478 5509
intro 5510
mp 5477 2922 5511
intro 5512
gen 5513
mp 1973 2922 5514
intro 5515
dne 5516
intro 5517
gen 5518
mp 5431 5439 5519
mp 1975 5414 5520
intro 5521
* 252 127
s 5523
+ 5524 1
= 5525 5449
imp 5526 89
all 5527
imp 5528 89
+ 5454 5523
= 17 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
imp 5529 5535
imp 5536 89
imp 5537 89
imp 5446 5538
imp 5539 89
imp 5540 89
imp 319 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
= 169 2009
imp 5550 89
all 5551
imp 5552 89
imp 5553 359
all 5554
all 5555
* 437 251
s 5557
+ 5558 1
s 437
* 5560 5
s 5561
= 5559 5562
imp 5563 89
all 5564
imp 5565 89
* 1 5562
+ 5567 5557
= 17 5568
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 5566 5573
imp 5574 89
imp 5575 89
imp 5556 5576
imp 5577 89
imp 5578 89
imp 319 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
all 5585
imp 5586 89
= 7 1566
imp 5588 89
all 5589
imp 5590 89
* 1 1566
+ 5592 5
= 436 5593
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
imp 5591 5598
imp 5599 89
imp 5600 339
imp 5553 5601
all 5602
all 5603
imp 5604 89
imp 5575 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
s 707
* 5613 5
s 5614
= 233 5615
imp 5616 89
all 5617
imp 5618 89
* 1 5615
+ 5620 112
= 17 5621
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
imp 5619 5626
imp 5627 89
= 169 1187
imp 5629 89
all 5630
imp 5631 89
imp 1696 339
imp 5632 5633
all 5634
all 5635
imp 5636 89
imp 5628 5637
imp 5638 89
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
* 232 17
= 697 1855
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
imp 1853 5651
imp 5652 89
imp 5653 339
imp 1847 5654
all 5655
all 5656
imp 5657 89
imp 1843 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
all 5666
all 5667
spec 1878 5 2922
spec 5668 1 5669
spec 1876 232 5670
spec 5645 5646 5671
imp 5632 359
all 5673
all 5674
* 707 436
s 5676
+ 5677 1
= 5678 5615
imp 5679 89
all 5680
imp 5681 89
+ 5620 5676
= 17 5683
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 5682 5688
imp 5689 89
imp 5690 89
imp 5675 5691
imp 5692 89
imp 5693 89
imp 319 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
= 169 290
imp 5703 89
all 5704
imp 5705 89
imp 5706 359
all 5707
all 5708
* 2009 564
s 5710
+ 5711 1
s 2009
* 5713 5
s 5714
= 5712 5715
imp 5716 89
all 5717
imp 5718 89
* 1 5715
+ 5720 5710
= 17 5721
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
imp 5719 5726
imp 5727 89
imp 5728 89
imp 5709 5729
imp 5730 89
imp 5731 89
imp 319 5732
imp 5733 89
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
all 5738
imp 5739 89
= 112 312
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
imp 311 5745
imp 5746 89
= 251 332
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 330 5752
imp 5753 89
= 251 351
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
imp 349 5759
imp 5760 89
imp 5754 5761
imp 5632 5762
all 5763
all 5764
= 112 5683
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
imp 5682 5770
imp 5771 89
imp 5772 89
imp 5765 5773
imp 5774 89
imp 5775 89
imp 5747 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
spec 5738 5 2922
spec 5779 1 2922
* 51 112
s 5784
= 307 5785
imp 5786 89
all 5787
imp 5788 89
* 1 5785
+ 5790 51
= 127 5791
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
imp 5789 5796
imp 5797 89
= 216 437
imp 5799 89
all 5800
imp 5801 89
= 216 707
imp 5803 89
all 5804
imp 5805 89
= 7 969
imp 5807 89
all 5808
imp 5809 89
+ 974 5
= 251 5811
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
imp 5810 5816
imp 5817 89
s 998
= 7 5819
imp 5820 89
all 5821
imp 5822 89
* 1 5819
+ 5824 5
= 112 5825
imp 5826 89
all 5827
imp 5828 89
imp 5829 89
imp 5823 5830
imp 5831 89
imp 5818 5832
imp 5806 5833
spec 5603 0 2922
spec 5834 51 5835
spec 1422 251 2922
mp 5802 5836 5837
mp 5798 5838 2922
mp 319 2922 5839
= 5 564
imp 5841 89
* 343 251
s 5843
= 342 5844
imp 5845 89
all 5846
imp 5847 89
* 1 5844
+ 5849 340
= 436 5850
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
imp 5848 5855
imp 5856 89
+ 343 1
= 5858 2009
imp 5859 89
all 5860
imp 5861 89
+ 510 1
= 5863 1187
imp 5864 89
all 5865
imp 5866 89
* 510 436
s 5868
= 7 5869
imp 5870 89
all 5871
imp 5872 89
* 1 5869
+ 5874 5
= 564 5875
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
imp 5873 5880
imp 5881 89
= 7 512
imp 5883 89
all 5884
imp 5885 89
+ 517 5
= 251 5887
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
imp 5886 5892
imp 5893 89
imp 5882 5894
imp 5867 5895
imp 1862 5600
imp 5706 5897
all 5898
spec 5899 6 2922
spec 5896 58 5900
= 233 5
imp 5902 89
all 5903
imp 5904 89
= 5863 6
imp 5906 89
all 5907
imp 5908 89
imp 5905 5909
spec 175 6 2922
spec 5910 564 5911
mp 432 5912 2922
mp 5862 5901 5913
= 233 697
imp 5915 89
all 5916
imp 5917 89
* 232 436
s 5919
= 7 5920
imp 5921 89
all 5922
imp 5923 89
* 1 5920
+ 5925 5
= 564 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
imp 5924 5931
imp 5932 89
* 232 5
s 5934
+ 5935 1
= 5936 5869
imp 5937 89
all 5938
imp 5939 89
+ 5874 5934
= 564 5941
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 5940 5946
imp 5947 89
imp 5933 5948
imp 5918 5949
* 343 564
s 5951
= 342 5952
imp 5953 89
all 5954
imp 5955 89
* 1 5952
+ 5957 340
= 302 5958
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
imp 5956 5963
imp 5964 89
imp 1862 5965
imp 2005 5966
all 5967
spec 5968 5 2922
spec 5950 1 5969
mp 432 5970 2922
all 5899
imp 1259 1895
all 5973
all 5974
= 233 1187
imp 5976 89
all 5977
imp 5978 89
imp 1789 5933
imp 5979 5980
imp 5975 5981
* 168 697
s 5983
= 7 5984
imp 5985 89
all 5986
imp 5987 89
* 1 5984
+ 5989 5
= 289 5990
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
imp 5988 5995
imp 5996 89
imp 5997 1862
imp 1330 5998
all 5999
all 6000
imp 5600 1862
imp 5706 6002
imp 6001 6003
all 6004
* 168 289
s 6006
= 7 6007
imp 6008 89
all 6009
imp 6010 89
* 1 6007
+ 6012 5
= 272 6013
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
imp 6011 6018
imp 6019 89
imp 6020 1894
imp 1681 6021
all 6022
all 6023
imp 1696 1894
imp 1902 6025
imp 6024 6026
all 6027
all 6028
* 168 272
s 6030
= 7 6031
imp 6032 89
all 6033
imp 6034 89
* 1 6031
+ 6036 5
= 279 6037
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
imp 6035 6042
imp 6043 89
= 289 1689
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 1687 6049
imp 6050 89
imp 6044 6051
imp 1681 6052
all 6053
all 6054
= 302 1808
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 1806 6060
imp 6061 89
imp 6062 5997
imp 1902 6063
imp 6055 6064
all 6065
all 6066
all 6067
* 168 279
s 6069
= 7 6070
imp 6071 89
all 6072
imp 6073 89
* 1 6070
+ 6075 5
= 304 6076
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 6074 6081
imp 6082 89
imp 6083 1696
imp 1681 6084
all 6085
all 6086
imp 1909 6020
imp 1902 6088
imp 6087 6089
all 6090
all 6091
all 6092
all 6093
= 575 1887
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 1885 6099
imp 6100 89
imp 6101 1696
imp 1681 6102
all 6103
all 6104
= 279 1689
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
imp 1687 6110
imp 6111 89
imp 1909 6112
imp 1902 6113
imp 6105 6114
all 6115
all 6116
all 6117
all 6118
all 6119
spec 1918 251 2922
spec 6120 127 6121
spec 6094 112 6122
spec 6068 17 6123
spec 6029 707 6124
spec 6005 5 6125
spec 5982 1 6126
mp 5972 6127 2922
mp 5553 6128 2922
mp 339 6129 2922
mp 5600 5971 6130
mp 5857 5914 6131
intro 6132
= 25 302
imp 6134 89
all 6135
imp 6136 89
= 17 1
imp 6138 89
imp 6139 5905
imp 121 6140
spec 210 5 2922
spec 6141 564 6142
= 233 6
imp 6144 89
all 6145
imp 6146 89
imp 6147 121
spec 1454 5 2922
spec 6148 564 6149
mp 5553 6150 2922
mp 6137 6143 6151
mp 5842 6152 2922
mp 432 6133 6153
mp 358 2922 6154
intro 6155
* 6 17
s 6157
+ 6158 1
s 6
* 6160 127
s 6161
= 6159 6162
imp 6163 89
all 6164
imp 6165 89
* 1 6162
+ 6167 6157
= 251 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6166 6173
imp 6174 89
subst 2949 5 564 2922 3216
+ 1189 1
* 1263 127
s 6178
= 6177 6179
imp 6180 89
all 6181
imp 6182 89
* 1 6179
+ 6184 1188
= 251 6185
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
imp 6183 6190
imp 6191 89
* 2009 112
s 6193
= 7 6194
imp 6195 89
all 6196
imp 6197 89
* 1 6194
+ 6199 5
= 127 6200
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
imp 6198 6205
imp 6206 89
= 708 6194
imp 6208 89
all 6209
imp 6210 89
+ 6199 564
= 127 6212
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
imp 6211 6217
imp 6218 89
* 1187 127
s 6220
= 3040 6221
imp 6222 89
all 6223
imp 6224 89
* 1 6221
+ 6226 302
= 251 6227
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
imp 6225 6232
imp 6233 89
= 7 6221
imp 6235 89
all 6236
imp 6237 89
+ 6226 5
= 251 6239
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 6238 6244
imp 6245 89
= 564 1
imp 6246 6247
imp 6234 6248
* 290 251
s 6250
= 169 6251
imp 6252 89
all 6253
imp 6254 89
* 1 6251
+ 6256 17
= 436 6257
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
imp 6255 6262
imp 6263 89
= 7 6251
imp 6265 89
all 6266
imp 6267 89
+ 6256 5
= 436 6269
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 6268 6274
imp 6275 89
imp 6276 104
imp 6264 6277
all 6278
= 169 5920
imp 6280 89
all 6281
imp 6282 89
+ 5925 17
= 564 6284
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
imp 6283 6289
imp 6290 89
imp 5933 104
imp 6291 6292
all 6293
all 6294
= 302 264
imp 6296 89
all 6297
imp 6298 89
imp 6299 89
imp 262 6300
imp 6301 89
= 302 1782
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
imp 1781 6307
imp 6308 89
imp 6309 104
imp 6302 6310
all 6311
all 6312
all 6313
spec 1795 112 2922
spec 6314 17 6315
spec 6295 564 6316
spec 6279 436 6317
spec 6249 1 6318
* 2009 251
s 6320
= 708 6321
imp 6322 89
all 6323
imp 6324 89
* 1 6321
+ 6326 564
= 436 6327
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
imp 6325 6332
imp 6333 89
= 3040 2009
imp 6335 89
all 6336
imp 6337 89
= 5179 1187
imp 6339 89
all 6340
imp 6341 89
* 1187 436
s 6343
= 7 6344
imp 6345 89
all 6346
imp 6347 89
* 1 6344
+ 6349 5
= 564 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 6348 6355
imp 6356 89
imp 6357 6246
imp 6342 6358
spec 5899 564 2922
spec 6359 436 6360
spec 92 707 2922
mp 6338 6361 6362
mp 6334 6363 2922
mp 6219 6319 6364
= 169 1610
imp 6366 89
all 6367
imp 6368 89
* 1 1610
+ 6370 17
= 251 6371
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
imp 6369 6376
imp 6377 89
subst 6378 5 564 2922 2922
mp 6207 6365 6379
subst 6192 436 1 6380 2922
subst 6175 564 5 6176 6381
mp 358 2922 6382
intro 6383
mp 5842 6156 6384
intro 6385
dne 6386
intro 6387
intro 6388
gen 6389
gen 6390
mp 5556 2922 6391
mp 5575 6392 2922
intro 6393
mp 5578 5840 6394
intro 6395
mp 5581 5783 6396
intro 6397
mp 5781 5782 6398
intro 6399
intro 6400
mp 5604 2922 2922
intro 6402
intro 6403
mp 5606 2922 6404
intro 6405
dne 6406
mp 5604 6401 6407
intro 6408
mp 5575 2922 2922
intro 6410
intro 6411
mp 5606 2922 6412
intro 6413
dne 6414
mp 5575 6409 6415
intro 6416
mp 5607 6417 2922
mp 5740 2922 6418
intro 6419
gen 6420
mp 5609 2922 6421
intro 6422
dne 6423
mp 5702 2922 6424
intro 6425
gen 6426
mp 5612 5672 6427
intro 6428
dne 6429
intro 6430
mp 1843 2922 2922
intro 6432
intro 6433
mp 1924 2922 6434
intro 6435
dne 6436
mp 1843 6431 6437
intro 6438
mp 1922 2922 2922
intro 6440
intro 6441
mp 1924 2922 6442
intro 6443
dne 6444
mp 1922 6439 6445
intro 6446
mp 1925 2922 2922
intro 6448
intro 6449
mp 1927 2922 6450
intro 6451
dne 6452
mp 1925 6447 6453
intro 6454
mp 319 2922 2922
intro 6456
intro 6457
mp 1927 2922 6458
intro 6459
dne 6460
mp 319 6455 6461
intro 6462
mp 1928 6463 2922
mp 5587 2922 6464
intro 6465
gen 6466
mp 1930 2922 6467
intro 6468
dne 6469
mp 5549 2922 6470
intro 6471
gen 6472
mp 1933 2922 6473
intro 6474
dne 6475
intro 6476
gen 6477
gen 6478
mp 1971 5522 6479
intro 6480
* 232 564
s 6482
= 7 6483
imp 6484 89
all 6485
imp 6486 89
* 1 6483
+ 6488 5
= 302 6489
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
imp 6487 6494
imp 6495 89
imp 6496 89
all 6497
imp 1894 89
all 6499
imp 6500 89
= 289 332
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
imp 330 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
all 6511
spec 1521 436 2922
spec 6512 251 6513
spec 6501 5 6514
= 169 6483
imp 6516 89
all 6517
imp 6518 89
+ 6488 17
= 302 6520
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
imp 6519 6525
imp 6526 89
* 234 302
s 6528
= 7 6529
imp 6530 89
all 6531
imp 6532 89
* 1 6529
+ 6534 5
= 697 6535
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
imp 6533 6540
imp 6541 89
= 169 1569
imp 6543 89
all 6544
imp 6545 89
* 1 1569
+ 6547 17
= 436 6548
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
imp 6546 6553
imp 6554 89
= 7 1569
imp 6556 89
all 6557
imp 6558 89
+ 6547 5
= 436 6560
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
imp 6559 6565
imp 6566 89
= 7 1025
imp 6568 89
all 6569
imp 6570 89
+ 1030 5
= 564 6572
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 6571 6577
imp 6578 89
imp 6579 104
imp 1038 6580
* 252 564
s 6582
= 169 6583
imp 6584 89
all 6585
imp 6586 89
* 1 6583
+ 6588 17
= 302 6589
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 6587 6594
imp 6595 89
= 7 6583
imp 6597 89
all 6598
imp 6599 89
+ 6588 5
= 302 6601
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
imp 6600 6606
imp 6607 89
imp 6608 104
imp 6596 6609
all 6610
* 232 302
s 6612
= 169 6613
imp 6614 89
all 6615
imp 6616 89
* 1 6613
+ 6618 17
= 697 6619
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
imp 6617 6624
imp 6625 89
= 7 6613
imp 6627 89
all 6628
imp 6629 89
+ 6618 5
= 697 6631
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
imp 6630 6636
imp 6637 89
imp 6638 104
imp 6626 6639
all 6640
all 6641
= 289 264
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
imp 262 6647
imp 6648 89
= 289 1782
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 1781 6654
imp 6655 89
imp 6656 104
imp 6649 6657
all 6658
all 6659
all 6660
spec 1795 251 2922
spec 6661 127 6662
spec 6642 17 6663
spec 6611 1 6664
spec 6581 5 6665
= 400 251
imp 6667 89
all 6668
imp 6669 89
imp 6542 6579
imp 6670 6671
imp 1847 5998
all 6673
spec 6674 17 2922
spec 6672 1 6675
mp 1253 6676 2922
mp 6496 6677 2922
mp 6567 6666 6678
mp 6555 6679 2922
subst 6542 1 5 6680 2922
mp 6527 2922 6681
intro 6682
gen 6683
mp 6498 6515 6684
intro 6685
dne 6686
intro 6687
intro 6688
intro 6689
gen 6690
gen 6691
gen 6692
gen 6693
gen 6694
gen 6695
gen 6696
mp 1919 6481 6697
intro 6698
imp 1549 1470
imp 1431 6700
all 6701
+ 251 17
+ 6703 1
= 6704 5
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
imp 6702 6709
imp 6710 89
imp 6711 89
imp 1431 6712
imp 6713 89
imp 6714 89
all 6715
+ 1154 1
= 6717 5
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
imp 1473 6722
imp 6723 89
imp 6724 89
imp 1431 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
spec 1483 113 2922
spec 6730 5 6731
imp 1894 339
imp 4397 6733
all 6734
all 6735
imp 6736 89
imp 4415 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 1862 1815
imp 1847 6746
all 6747
all 6748
imp 6749 89
all 6750
= 297 5
imp 6752 89
all 6753
imp 6754 89
= 8 251
imp 6756 89
all 6757
imp 6758 89
imp 6759 1470
imp 1431 6760
all 6761
= 714 5
imp 6763 89
all 6764
imp 6765 89
imp 1894 1815
imp 4397 6767
all 6768
all 6769
imp 6770 89
all 6771
imp 6772 89
imp 6766 6773
imp 6762 6774
imp 1431 6775
imp 5997 1815
imp 1681 6777
all 6778
all 6779
imp 6780 89
all 6781
imp 6782 89
imp 5172 6783
imp 1473 6784
imp 1431 6785
all 6786
+ 302 1
= 6788 5
imp 6789 89
all 6790
imp 6791 89
= 272 1689
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
imp 1687 6797
imp 6798 89
imp 6799 1815
imp 1681 6800
all 6801
all 6802
imp 6803 89
all 6804
imp 6805 89
imp 6792 6806
imp 1473 6807
imp 1431 6808
all 6809
all 6810
spec 1828 127 2922
spec 6811 112 6812
spec 6787 17 6813
spec 6776 1 6814
mp 1431 6815 2922
mp 6702 6816 2922
= 297 6703
imp 6818 89
all 6819
imp 6820 89
= 714 1154
imp 6822 89
all 6823
imp 6824 89
imp 6721 6766
imp 6825 6826
= 4684 17
imp 6828 89
all 6829
imp 6830 89
imp 108 5172
imp 6831 6832
all 6833
+ 127 5
spec 125 127 2922
spec 6834 6835 6836
spec 6827 1 6837
= 6835 6835
spec 6819 5 2922
refl 6835
law 6841
mp 6839 6840 6842
intro 6843
mp 6821 6838 6844
mp 6708 6845 2922
mp 6755 6817 6846
imp 5997 339
imp 432 6848
all 6849
all 6850
imp 6851 89
imp 4505 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
= 400 5480
imp 6861 89
all 6862
imp 6863 89
* 1 5480
+ 6865 127
= 5 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 6864 6871
imp 6872 89
= 127 5593
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 5591 6878
imp 6879 89
= 112 5593
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
imp 5591 6885
imp 6886 89
imp 6880 6887
imp 4397 6888
all 6889
all 6890
imp 6891 89
imp 6873 6892
imp 6893 89
imp 6894 89
all 6895
imp 6759 1601
imp 1431 6897
all 6898
= 8 436
imp 6900 89
all 6901
imp 6902 89
imp 6903 1667
imp 1431 6904
all 6905
* 437 127
s 6907
= 169 6908
imp 6909 89
all 6910
imp 6911 89
* 1 6908
+ 6913 17
= 5 6914
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
imp 6912 6919
imp 6920 89
= 251 1689
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 1687 6926
imp 6927 89
imp 6928 1703
imp 432 6929
all 6930
all 6931
imp 6932 89
imp 6921 6933
imp 6934 89
imp 6935 89
all 6936
imp 6937 89
imp 1466 6938
imp 6906 6939
imp 1663 6940
imp 1466 1553
imp 1431 6942
all 6943
= 5 6548
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 6546 6949
imp 6950 89
= 436 1855
imp 6952 89
all 6953
imp 6954 89
imp 6955 89
imp 1853 6956
imp 6957 89
= 112 1855
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
imp 1853 6963
imp 6964 89
imp 6958 6965
imp 1681 6966
all 6967
all 6968
imp 6969 89
imp 6951 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 1549 6975
imp 6944 6976
imp 1545 6977
all 6978
spec 1719 1 2922
spec 1718 5 6980
spec 6979 112 6981
spec 6941 17 6982
mp 1427 6983 2922
mp 6899 6984 2922
= 6717 17
imp 6986 89
all 6987
imp 6988 89
= 113 1154
imp 6990 89
all 6991
imp 6992 89
+ 564 127
= 128 6994
imp 6995 89
all 6996
imp 6997 89
+ 6994 1
= 6999 5
imp 7000 89
all 7001
imp 7002 89
imp 7003 1800
imp 6998 7004
= 297 17
imp 7006 89
all 7007
imp 7008 89
imp 108 6755
imp 7009 7010
all 7011
spec 125 17 2922
spec 7012 6703 7013
spec 7005 5 7014
+ 17 251
= 7016 6703
spec 6991 251 2922
+ 1 112
= 113 7019
spec 15 17 2922
spec 7020 251 7021
mp 7017 7018 7022
intro 7023
mp 6993 7015 7024
mp 6989 7025 2922
mp 117 6985 7026
= 2965 2097
imp 7028 89
all 7029
imp 7030 89
+ 2102 436
= 17 7032
imp 7033 89
all 7034
imp 7035 89
imp 7036 89
imp 7031 7037
imp 7038 89
imp 6020 339
imp 2092 7040
all 7041
all 7042
imp 7043 89
imp 7039 7044
imp 7045 89
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
spec 7050 1 2922
imp 1894 6887
imp 4397 7054
all 7055
all 7056
imp 7057 89
imp 6873 7058
imp 7059 89
spec 6855 17 2922
mp 6873 2922 2922
= 233 302
imp 7063 89
all 7064
imp 7065 89
= 251 5926
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
imp 5924 7071
imp 7072 89
= 127 5926
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
imp 5924 7078
imp 7079 89
imp 7073 7080
imp 7066 7081
= 251 1855
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
imp 1853 7087
imp 7088 89
imp 6958 7089
imp 2092 7090
all 7091
spec 7092 5 2922
spec 7082 1 7093
mp 4397 7094 2922
* 232 697
s 7096
= 7 7097
imp 7098 89
all 7099
imp 7100 89
* 1 7097
+ 7102 5
= 289 7103
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
imp 7101 7108
imp 7109 89
imp 7110 7073
imp 7066 7111
imp 6020 6958
imp 2092 7113
all 7114
spec 7115 5 2922
spec 7112 1 7116
mp 4397 7117 2922
mp 1894 7118 2922
mp 6880 7095 7119
intro 7120
intro 7121
gen 7122
gen 7123
mp 7057 7062 7124
intro 7125
mp 7060 7061 7126
intro 7127
mp 6857 7053 7128
intro 7129
intro 7130
mp 6891 2922 2922
intro 7132
intro 7133
mp 6893 2922 7134
intro 7135
dne 7136
mp 6891 7131 7137
intro 7138
intro 7062
intro 7140
mp 6893 2922 7141
intro 7142
dne 7143
mp 6873 7139 7144
intro 7145
mp 6894 7146 2922
mp 7052 2922 7147
intro 7148
gen 7149
mp 6896 7027 7150
intro 7151
dne 7152
mp 6860 2922 7153
intro 7154
gen 7155
mp 6751 6847 7156
intro 7157
dne 7158
intro 7159
mp 6708 2922 2922
intro 7161
intro 7162
mp 6710 2922 7163
intro 7164
dne 7165
mp 6708 7160 7166
intro 7167
mp 6702 2922 2922
intro 7169
intro 7170
mp 6710 2922 7171
intro 7172
dne 7173
mp 6702 7168 7174
intro 7175
mp 6711 2922 2922
intro 7177
intro 7178
mp 6713 2922 7179
intro 7180
dne 7181
mp 6711 7176 7182
intro 7183
mp 1431 2922 2922
intro 7185
intro 7186
mp 6713 2922 7187
intro 7188
dne 7189
mp 1431 7184 7190
intro 7191
mp 6714 7192 2922
mp 6745 2922 7193
intro 7194
gen 7195
mp 6716 6732 7196
intro 7197
dne 7198
gen 7199
gen 7200
gen 7201
gen 7202
mp 1879 6699 7203
intro 7204
= 169 127
imp 7206 89
all 7207
imp 7208 89
imp 1862 6887
imp 7209 7210
all 7211
all 7212
imp 7213 89
all 7214
imp 7215 89
imp 1466 7216
all 7217
spec 7217 5 2922
spec 92 5 2922
mp 4338 7219 7220
intro 7221
= 169 234
imp 7223 89
all 7224
imp 7225 89
imp 7226 7210
all 7227
all 7228
imp 7229 89
all 7230
imp 7231 89
imp 1608 7232
imp 7217 7233
all 7234
imp 1403 1816
all 7236
all 7237
imp 7238 89
all 7239
imp 7240 89
imp 4861 7241
ind 7217
= 0 332
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
imp 330 7248
imp 7249 89
imp 5600 7250
imp 1403 7251
all 7252
all 7253
spec 7239 0 2922
spec 181 5 2922
imp 97 5905
imp 4918 7257
= 400 17
imp 7259 89
all 7260
imp 7261 89
= 400 5
imp 7263 89
all 7264
imp 7265 89
imp 108 7266
imp 7262 7267
all 7268
spec 125 6 2922
spec 7269 0 7270
spec 7258 5 7271
mp 1403 7272 2922
spec 97 5 2922
mp 4861 7273 7274
mp 4333 7256 7275
intro 7276
dne 7277
intro 7278
intro 7279
gen 7280
gen 7281
mp 7254 7255 7282
intro 7283
intro 7284
mp 7242 7243 7285
mp 1466 2922 2922
= 169 252
imp 7288 89
all 7289
imp 7290 89
imp 1894 1703
imp 7291 7292
all 7293
all 7294
imp 7295 89
all 7296
imp 7297 89
imp 5933 89
all 7299
imp 1862 89
all 7301
imp 7302 89
= 697 332
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
imp 330 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
all 7313
spec 1521 251 2922
spec 7314 127 7315
spec 7303 5 7316
imp 5997 6965
imp 1938 7318
all 7319
all 7320
imp 7321 89
all 7322
imp 7323 89
* 234 251
s 7325
= 169 7326
imp 7327 89
all 7328
imp 7329 89
* 1 7326
+ 7331 17
= 5 7332
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
imp 7330 7337
imp 7338 89
imp 7089 6965
imp 1847 7340
all 7341
all 7342
imp 7343 89
imp 7339 7344
imp 7345 89
imp 7346 89
all 7347
= 216 251
imp 7349 89
all 7350
imp 7351 89
= 59 436
imp 7353 89
all 7354
imp 7355 89
imp 6759 7356
imp 1431 7357
all 7358
* 252 436
s 7360
= 169 7361
imp 7362 89
all 7363
imp 7364 89
* 1 7361
+ 7366 17
= 5 7367
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
imp 7365 7372
imp 7373 89
= 436 1887
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
imp 1885 7379
imp 7380 89
= 112 1887
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 1885 7386
imp 7387 89
imp 7381 7388
imp 4397 7389
all 7390
all 7391
imp 7392 89
imp 7374 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 6759 7398
imp 7359 7399
imp 7352 7400
= 216 436
imp 7402 89
all 7403
imp 7404 89
= 59 564
imp 7406 89
all 7407
imp 7408 89
imp 1466 7409
imp 1431 7410
all 7411
= 5 6520
imp 7413 89
all 7414
imp 7415 89
imp 7416 89
imp 6519 7417
imp 7418 89
= 564 5990
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
imp 5988 7424
imp 7425 89
= 112 5990
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
imp 5988 7431
imp 7432 89
imp 7426 7433
imp 1681 7434
all 7435
all 7436
imp 7437 89
imp 7419 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 6903 7443
imp 7412 7444
imp 7405 7445
all 7446
= 302 1689
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
imp 1687 7452
imp 7453 89
imp 7454 1703
imp 1681 7455
all 7456
all 7457
imp 7458 89
imp 1677 7459
imp 7460 89
imp 7461 89
all 7462
imp 7463 89
imp 1466 7464
imp 1670 7465
imp 1663 7466
all 7467
all 7468
spec 1719 5 2922
spec 7469 112 7470
spec 7447 17 7471
spec 7401 1 7472
mp 1545 7473 2922
= 8 564
imp 7475 89
all 7476
imp 7477 89
imp 7478 7356
imp 1431 7479
spec 7480 1 2922
mp 1431 7481 2922
= 128 436
imp 7483 89
all 7484
imp 7485 89
= 25 251
imp 7487 89
all 7488
imp 7489 89
imp 6755 108
imp 7490 7491
spec 125 1 2922
spec 124 112 7493
spec 7492 251 7494
mp 1549 7495 2922
mp 7486 7496 2922
mp 6903 7482 7497
intro 7498
intro 7499
gen 7500
mp 1556 7474 7501
= 4684 127
imp 7503 89
all 7504
imp 7505 89
imp 6792 108
imp 6137 7507
spec 124 436 7493
spec 7508 112 7509
* 234 564
s 7511
= 7 7512
imp 7513 89
all 7514
imp 7515 89
* 1 7512
+ 7517 5
= 302 7518
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7516 7523
imp 7524 89
= 8 302
imp 7526 89
all 7527
imp 7528 89
imp 7525 7529
= 8 697
imp 7531 89
all 7532
imp 7533 89
imp 1894 7534
all 7535
= 8 289
imp 7537 89
all 7538
imp 7539 89
imp 6508 7540
all 7541
all 7542
spec 1724 436 2922
spec 7543 251 7544
spec 7536 17 7545
spec 7530 1 7546
mp 5933 7547 2922
mp 7478 7510 7548
mp 7506 7549 2922
mp 1549 7502 7550
imp 6020 7388
imp 5443 7552
all 7553
all 7554
imp 7555 89
all 7556
imp 7557 89
spec 7556 1 2922
= 5 251
imp 7560 89
= 233 564
imp 7562 89
all 7563
imp 7564 89
= 436 6631
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
imp 6630 7570
imp 7571 89
= 127 6631
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
imp 6630 7577
imp 7578 89
imp 7572 7579
imp 7565 7580
= 251 5990
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 5988 7586
imp 7587 89
imp 7426 7588
imp 432 7589
all 7590
spec 7591 5 2922
spec 7581 1 7592
mp 1847 7593 2922
* 232 289
s 7595
= 7 7596
imp 7597 89
all 7598
imp 7599 89
* 1 7596
+ 7601 5
= 272 7602
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 7600 7607
imp 7608 89
imp 7609 7572
imp 7565 7610
imp 6044 7426
imp 432 7612
all 7613
spec 7614 5 2922
spec 7611 1 7615
mp 1847 7616 2922
mp 5997 7617 2922
mp 7089 7594 7618
intro 7619
= 25 436
imp 7621 89
all 7622
imp 7623 89
spec 6141 251 6142
spec 6148 251 6149
mp 1938 7626 2922
mp 7624 7625 7627
mp 7561 7628 2922
mp 1847 7620 7629
mp 6965 2922 7630
intro 7631
* 6 302
s 7633
= 169 7634
imp 7635 89
all 7636
imp 7637 89
* 1 7634
+ 7639 17
= 127 7640
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
imp 7638 7645
imp 7646 89
subst 2949 5 251 2922 3216
* 437 697
s 7649
= 7 7650
imp 7651 89
all 7652
imp 7653 89
* 1 7650
+ 7655 5
= 289 7656
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
imp 7654 7661
imp 7662 89
* 707 302
s 7664
= 7 7665
imp 7666 89
all 7667
imp 7668 89
* 1 7665
+ 7670 5
= 127 7671
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
imp 7669 7676
imp 7677 89
= 400 7650
imp 7679 89
all 7680
imp 7681 89
+ 7655 127
= 289 7683
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
imp 7682 7688
imp 7689 89
* 707 289
s 7691
= 363 7692
imp 7693 89
all 7694
imp 7695 89
* 1 7692
+ 7697 251
= 272 7698
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
imp 7696 7703
imp 7704 89
= 7 7692
imp 7706 89
all 7707
imp 7708 89
+ 7697 5
= 272 7710
imp 7711 89
all 7712
imp 7713 89
imp 7714 89
imp 7709 7715
imp 7716 89
= 127 1
imp 7717 7718
imp 7705 7719
* 2009 272
s 7721
= 169 7722
imp 7723 89
all 7724
imp 7725 89
* 1 7722
+ 7727 17
= 279 7728
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
imp 7726 7733
imp 7734 89
= 7 7722
imp 7736 89
all 7737
imp 7738 89
+ 7727 5
= 279 7740
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
imp 7739 7745
imp 7746 89
imp 7747 104
imp 7735 7748
all 7749
* 232 279
s 7751
= 169 7752
imp 7753 89
all 7754
imp 7755 89
* 1 7752
+ 7757 17
= 304 7758
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
imp 7756 7763
imp 7764 89
= 7 7752
imp 7766 89
all 7767
imp 7768 89
+ 7757 5
= 304 7770
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
imp 7769 7775
imp 7776 89
imp 7777 104
imp 7765 7778
all 7779
all 7780
= 575 264
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 262 7786
imp 7787 89
= 575 1782
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
imp 1781 7793
imp 7794 89
imp 7795 104
imp 7788 7796
all 7797
all 7798
all 7799
spec 1795 697 2922
spec 7800 302 7801
spec 7781 251 7802
spec 7750 112 7803
spec 7720 1 7804
mp 7690 7805 2922
mp 7663 7806 2922
subst 7678 112 1 7807 2922
intro 7808
* 6 289
s 7810
= 169 7811
imp 7812 89
all 7813
imp 7814 89
* 1 7811
+ 7816 17
= 272 7817
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
imp 7815 7822
imp 7823 89
= 1 436
refl 251
law 7826
subst 7825 251 5 7648 7827
subst 7824 5 251 7828 2922
mp 7663 7809 7829
subst 7647 251 5 7648 7830
mp 6965 2922 7831
intro 7832
mp 7561 7632 7833
intro 7834
dne 7835
intro 7836
intro 7837
gen 7838
gen 7839
mp 7321 7559 7840
intro 7841
intro 7842
mp 7343 2922 2922
intro 7844
intro 7845
mp 7345 2922 7846
intro 7847
dne 7848
mp 7343 7843 7849
intro 7850
mp 7339 2922 2922
intro 7852
intro 7853
mp 7345 2922 7854
intro 7855
dne 7856
mp 7339 7851 7857
intro 7858
mp 7346 7859 2922
mp 7558 2922 7860
intro 7861
gen 7862
mp 7348 7551 7863
intro 7864
dne 7865
mp 7324 2922 7866
intro 7867
gen 7868
mp 7300 7317 7869
intro 7870
dne 7871
mp 7298 2922 7872
intro 7873
gen 7874
mp 7215 7287 7875
intro 7876
dne 7877
intro 7878
= 25 168
imp 7880 89
all 7881
imp 7882 89
imp 186 108
imp 7883 7884
spec 124 193 7493
spec 7885 17 7886
spec 102 1 2922
mp 102 7887 7888
mp 1608 7889 2922
mp 1466 7879 7890
intro 7891
intro 7892
gen 7893
mp 7235 7286 7894
mp 7218 7222 7895
intro 7896
intro 7897
intro 7898
gen 7899
gen 7900
gen 7901
gen 7902
mp 1829 7205 7903
intro 7904
+ 1640 5
= 7906 251
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
imp 1781 7911
imp 7912 89
+ 1640 17
= 7914 251
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
imp 262 7919
imp 7920 89
= 233 7326
imp 7922 89
all 7923
imp 7924 89
* 7326 1
+ 7926 112
= 7927 436
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
imp 7925 7932
imp 7933 89
= 7 7326
imp 7935 89
all 7936
imp 7937 89
+ 7926 5
= 7939 436
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
imp 7938 7944
imp 7945 89
imp 7946 6138
imp 7934 7947
* 7361 1
+ 7949 17
= 7950 564
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
imp 7365 7955
imp 7956 89
= 7 7361
imp 7958 89
all 7959
imp 7960 89
+ 7949 5
= 7962 564
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
imp 7961 7967
imp 7968 89
imp 7969 104
imp 7957 7970
all 7971
= 1752 302
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
imp 1751 7977
imp 7978 89
= 1490 302
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
imp 1488 7984
imp 7985 89
imp 7986 104
imp 7979 7987
all 7988
all 7989
spec 1771 127 2922
spec 7990 325 7991
spec 7972 5 7992
spec 7948 1 7993
+ 7331 5
= 436 7995
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
imp 7938 8000
imp 8001 89
imp 8002 7946
* 1683 1
+ 8004 5
= 8005 564
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
imp 1687 8010
imp 8011 89
imp 1696 8012
all 8013
= 302 332
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 330 8019
imp 8020 89
= 1504 302
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
imp 330 8026
imp 8027 89
imp 8021 8028
all 8029
all 8030
spec 1776 127 2922
spec 8031 112 8032
spec 8014 17 8033
spec 8003 5 8034
mp 271 8035 2922
mp 7921 7994 8036
spec 8003 1 8034
mp 1789 8038 2922
mp 7913 8037 8039
intro 8040
intro 8041
gen 8042
gen 8043
gen 8044
gen 8045
gen 8046
mp 1796 7905 8047
intro 8048
mp 330 2922 2922
intro 8050
intro 8051
mp 338 2922 8052
intro 8053
dne 8054
mp 330 2922 8055
mp 336 2922 2922
intro 8057
intro 8058
mp 338 2922 8059
intro 8060
dne 8061
spec 7916 1 2922
* 258 5
+ 8064 17
= 8065 1
= 1 251
refl 127
law 8068
subst 8067 127 332 2922 8069
= 8065 42
= 1640 263
spec 66 326 2922
spec 8072 1 8073
refl 1504
law 8075
subst 8071 1503 331 8074 8076
subst 8066 332 127 8070 8077
mp 1505 8063 8078
intro 8079
mp 7918 2922 8080
intro 8081
gen 8082
mp 335 8062 8083
intro 8084
dne 8085
mp 1508 8056 8086
intro 8087
intro 8088
gen 8089
gen 8090
gen 8091
gen 8092
mp 1777 8049 8093
intro 8094
imp 1738 89
all 8096
= 112 17
+ 1733 17
= 1734 8099
+ 1 127
= 8101 7019
= 127 112
imp 8102 8103
+ 1 251
= 8105 13
= 251 5
imp 8106 8107
all 8108
spec 46 112 2922
spec 8109 17 8110
spec 8104 1733 8111
* 252 17
+ 8113 127
= 8114 1
= 436 1
* 252 1
+ 8117 112
+ 8113 112
= 8118 8119
imp 1466 6138
imp 121 8121
spec 214 5 2922
spec 8122 1 8123
= 233 252
imp 8125 89
all 8126
imp 8127 89
= 400 437
imp 8129 89
all 8130
imp 8131 89
+ 4401 112
= 8133 436
+ 8117 127
= 8135 436
imp 8136 204
imp 8134 8137
imp 8132 8138
= 363 707
imp 8140 89
all 8141
imp 8142 89
+ 438 127
= 8144 564
* 437 1
+ 8146 251
= 8147 564
imp 8148 204
imp 8145 8149
imp 8143 8150
all 8151
= 2965 2009
imp 8153 89
all 8154
imp 8155 89
+ 2096 251
= 8157 302
* 707 1
+ 8159 17
= 8160 302
imp 8161 204
imp 8158 8162
imp 8156 8163
all 8164
all 8165
= 400 1187
imp 8167 89
all 8168
imp 8169 89
+ 2010 112
= 8171 697
* 2009 1
+ 8173 17
= 8174 697
imp 8175 204
imp 8172 8176
imp 8170 8177
all 8178
all 8179
all 8180
= 1734 289
= 1737 289
imp 8183 204
imp 8182 8184
imp 1732 8185
all 8186
all 8187
all 8188
all 8189
spec 1746 251 2922
spec 8190 127 8191
spec 8181 17 8192
spec 8166 112 8193
spec 8152 1 8194
spec 8139 5 8195
mp 8128 8196 2922
mp 1738 8197 2922
mp 1735 8198 2922
mp 108 8124 8199
= 363 437
imp 8201 89
all 8202
imp 8203 89
= 8114 436
= 8118 436
imp 8206 1466
imp 8205 8207
imp 8204 8208
= 2965 707
imp 8210 89
all 8211
imp 8212 89
+ 438 251
= 8214 564
+ 8146 127
= 8216 564
imp 8217 204
imp 8215 8218
imp 8213 8219
all 8220
= 708 2009
imp 8222 89
all 8223
imp 8224 89
+ 2096 436
= 8226 302
imp 8227 8162
imp 8225 8228
all 8229
all 8230
spec 8181 112 8192
spec 8231 17 8232
spec 8221 5 8233
spec 8209 1 8234
mp 1732 8235 2922
mp 1735 8236 2922
mp 1738 8237 2922
mp 204 8200 8238
subst 2949 5 1 8239 3216
subst 3220 1 5 8240 4261
refl 8099
law 8242
subst 8120 5 1 8241 8243
= 1 8133
refl 1737
law 8246
subst 8245 1737 251 2922 8247
subst 8116 1737 8099 8244 8248
subst 8115 251 8099 8249 2922
mp 8100 8112 8250
mp 8098 2922 8251
intro 8252
gen 8253
mp 8097 2922 8254
intro 8255
dne 8256
mp 37 2922 8257
intro 8258
gen 8259
mp 1755 2922 8260
intro 8261
dne 8262
intro 8263
mp 1763 2922 2922
intro 8265
intro 8266
mp 1765 2922 8267
intro 8268
dne 8269
mp 1763 8264 8270
intro 8271
mp 1488 2922 2922
intro 8273
intro 8274
mp 1765 2922 8275
intro 8276
dne 8277
mp 1488 8272 8278
intro 8279
mp 1766 8280 2922
intro 8281
mp 1756 2922 2922
intro 8283
intro 8284
mp 1758 2922 8285
intro 8286
dne 8287
mp 1756 8282 8288
intro 8289
mp 1751 2922 2922
intro 8291
intro 8292
mp 1758 2922 8293
intro 8294
dne 8295
mp 1751 8290 8296
intro 8297
mp 1759 8298 2922
intro 8299
intro 8300
gen 8301
gen 8302
gen 8303
gen 8304
mp 1772 8095 8305
intro 8306
s 8114
+ 8308 1
= 8309 8114
imp 8310 89
all 8311
imp 8312 89
spec 181 1734 2922
+ 8133 1
= 8315 8114
imp 8316 89
all 8317
imp 8318 89
= 8309 8133
imp 8320 89
all 8321
imp 8322 89
* 437 112
+ 8324 251
s 8325
+ 8326 1
* 437 17
+ 8328 127
= 8327 8329
imp 8330 89
all 8331
imp 8332 89
+ 8329 1
= 8334 5
imp 8335 89
all 8336
imp 8337 89
= 8327 5
imp 8339 89
all 8340
imp 8341 89
imp 8338 8342
imp 8333 8343
* 707 127
+ 8345 436
s 8346
+ 8347 1
= 8348 17
imp 8349 89
all 8350
imp 8351 89
= 8348 5
imp 8353 89
all 8354
imp 8355 89
imp 108 8356
imp 8352 8357
all 8358
s 1734
spec 125 8360 2922
spec 8359 1737 8361
spec 8344 1734 8362
+ 8113 252
+ 8364 1
= 8365 8133
imp 8366 89
all 8367
imp 8368 89
= 8309 8364
imp 8370 89
all 8371
imp 8372 89
+ 8324 437
= 8327 8374
imp 8375 89
all 8376
imp 8377 89
+ 8374 1
= 8379 5
imp 8380 89
all 8381
imp 8382 89
imp 8383 8342
imp 8378 8384
+ 1733 234
spec 8359 8386 8361
spec 8385 1737 8387
+ 8113 234
+ 8389 1
= 8390 8364
imp 8391 89
all 8392
imp 8393 89
= 8309 8389
imp 8395 89
all 8396
imp 8397 89
+ 8324 252
= 8327 8399
imp 8400 89
all 8401
imp 8402 89
+ 8399 1
= 8404 5
imp 8405 89
all 8406
imp 8407 89
imp 8408 8342
imp 8403 8409
+ 1733 232
spec 8359 8411 8361
spec 8410 8386 8412
= 8360 8411
= 8308 1
imp 8415 8342
spec 110 8360 2922
spec 8416 8411 8417
= 1 8389
addS 1733 112
law 8420
refl 8411
law 8422
subst 8419 8411 8360 8421 8423
mp 8414 8418 8424
mp 8398 8413 8425
+ 8113 1
= 8427 8113
imp 8428 89
all 8429
imp 8430 89
+ 8324 1
= 8432 8324
imp 8433 89
all 8434
imp 8435 89
= 363 5
imp 8437 89
all 8438
imp 8439 89
+ 8324 5
= 8404 8441
imp 8442 89
all 8443
imp 8444 89
imp 8440 8445
imp 8436 8446
+ 8345 1
= 8448 8345
imp 8449 89
all 8450
imp 8451 89
+ 8345 17
+ 8453 1
+ 8345 5
= 8454 8455
imp 8456 89
all 8457
imp 8458 89
imp 108 8459
imp 8452 8460
all 8461
+ 6320 1
= 8463 112
imp 8464 89
all 8465
imp 8466 89
+ 6320 17
+ 8468 1
= 8469 135
imp 8470 89
all 8471
imp 8472 89
imp 108 8473
imp 8467 8474
all 8475
all 8476
spec 144 1733 2922
spec 8477 1733 8478
spec 8462 232 8479
spec 8447 234 8480
spec 92 1733 2922
mp 8431 8481 8482
mp 1732 8483 2922
mp 8394 8426 8484
mp 8373 8388 8485
+ 4401 1
= 8487 8133
imp 8488 89
all 8489
imp 8490 89
= 8365 4401
imp 8492 89
all 8493
imp 8494 89
= 8379 8328
imp 8496 89
all 8497
imp 8498 89
+ 8328 1
= 8500 5
imp 8501 89
all 8502
imp 8503 89
imp 8504 8383
imp 8499 8505
+ 8345 707
+ 8507 1
= 8508 17
imp 8509 89
all 8510
imp 8511 89
= 8508 5
imp 8513 89
all 8514
imp 8515 89
imp 108 8516
imp 8512 8517
all 8518
spec 125 8386 2922
spec 8519 1736 8520
spec 8506 1737 8521
* 252 168
+ 8523 1
= 8524 4401
imp 8525 89
all 8526
imp 8527 89
= 8365 8523
imp 8529 89
all 8530
imp 8531 89
* 437 232
= 8379 8533
imp 8534 89
all 8535
imp 8536 89
+ 8533 1
= 8538 5
imp 8539 89
all 8540
imp 8541 89
imp 8542 8383
imp 8537 8543
* 234 6
spec 8519 8545 8520
spec 8544 1736 8546
= 8386 8545
= 8364 1
imp 8549 8383
spec 110 8386 2922
spec 8550 8545 8551
= 1 8523
mulS 234 5
law 8554
refl 8545
law 8556
subst 8553 8545 8386 8555 8557
mp 8548 8552 8558
mp 8532 8547 8559
= 363 252
imp 8561 89
all 8562
imp 8563 89
= 2965 437
imp 8565 89
all 8566
imp 8567 89
= 8538 438
imp 8569 89
all 8570
imp 8571 89
imp 5905 8572
imp 8568 8573
= 708 707
imp 8575 89
all 8576
imp 8577 89
* 707 17
+ 8579 1
= 8580 2096
imp 8581 89
all 8582
imp 8583 89
imp 108 8584
imp 8578 8585
all 8586
= 3040 112
imp 8588 89
all 8589
imp 8590 89
* 2009 17
+ 8592 1
= 8593 148
imp 8594 89
all 8595
imp 8596 89
imp 108 8597
imp 8591 8598
all 8599
all 8600
spec 157 234 2922
spec 8601 234 8602
spec 8587 6 8603
spec 8574 1 8604
spec 92 234 2922
mp 8564 8605 8606
mp 186 8607 2922
mp 8528 8560 8608
mp 8495 8522 8609
= 1737 1737
spec 8489 17 2922
mp 8611 8612 8247
intro 8613
mp 8491 8610 8614
mp 8369 8486 8615
mp 8323 8363 8616
= 1737 1734
= 8133 1
imp 8619 8338
spec 110 1737 2922
spec 8620 1734 8621
= 1 8114
refl 1734
law 8624
subst 8623 1734 251 2922 8625
subst 8619 251 1734 8626 2922
mp 8618 8622 8627
mp 8319 8617 8628
mp 8313 8314 8629
intro 8630
imp 204 89
spec 1727 1 2922
spec 1726 5 8633
mp 8632 8634 2922
mp 186 8631 8635
intro 8636
dne 8637
intro 8638
intro 8639
intro 8640
gen 8641
gen 8642
gen 8643
gen 8644
gen 8645
gen 8646
mp 1747 8307 8647
intro 8648
imp 3220 89
spec 210 1 2922
spec 209 5 8651
imp 1474 1466
spec 206 5 2922
spec 8653 1 8654
mp 200 8655 2922
mp 204 8652 8656
imp 6138 121
spec 110 5 2922
spec 8658 1 8659
subst 3220 1 5 2922 4261
mp 104 8660 8661
mp 108 2922 8662
intro 8663
mp 8650 8657 8664
intro 8665
gen 8666
gen 8667
mp 1728 8649 8668
intro 8669
+ 5 331
= 8671 127
spec 7488 331 2922
* 5 258
+ 17 8674
= 8675 1
= 25 42
spec 15 5 2922
spec 8677 331 8678
subst 8676 332 127 8070 8679
mp 8672 8673 8680
intro 8681
mp 7490 2922 8682
intro 8683
gen 8684
mp 335 8062 8685
intro 8686
dne 8687
intro 8688
gen 8689
gen 8690
gen 8691
gen 8692
mp 1725 8670 8693
intro 8694
= 7 127
imp 8696 89
all 8697
imp 8698 89
* 6 251
s 8700
* 8701 1
* 7326 17
s 8703
= 8702 8704
imp 8705 89
all 8706
imp 8707 89
imp 8699 8708
all 8709
imp 8710 89
all 8711
imp 204 1553
imp 1431 8713
all 8714
* 6 436
s 8716
* 8717 1
* 5920 17
s 8719
= 8718 8720
imp 8721 89
all 8722
imp 8723 89
imp 1608 8724
all 8725
imp 8726 89
all 8727
imp 8728 89
imp 8715 8729
imp 1545 8730
spec 1625 17 2922
spec 8731 5 8732
mp 1663 8733 2922
mp 1670 8734 2922
+ 7331 112
= 5 8736
imp 8737 89
all 8738
imp 8739 89
imp 8740 89
imp 7925 8741
imp 8742 89
imp 1862 6965
imp 1847 8744
all 8745
all 8746
imp 8747 89
imp 8743 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
s 8064
* 257 251
+ 8755 17
* 8754 8756
+ 251 8757
= 8758 264
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
imp 262 8763
imp 8764 89
* 7361 112
s 8766
* 7360 564
+ 8768 127
* 8767 8769
+ 564 8770
= 8771 1689
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 1687 8776
imp 8777 89
imp 1696 8778
imp 1681 8779
all 8780
all 8781
imp 8782 89
imp 8765 8783
imp 8784 89
s 1503
* 325 127
+ 8787 5
* 8786 8788
+ 127 8789
spec 8751 8790 2922
= 25 257
imp 8792 89
all 8793
imp 8794 89
imp 121 6147
spec 175 5 2922
spec 8796 325 8797
= 128 257
imp 8799 89
all 8800
imp 8801 89
= 25 127
imp 8803 89
all 8804
imp 8805 89
= 113 251
imp 8807 89
all 8808
imp 8809 89
imp 6755 121
imp 8810 8811
= 128 17
imp 8813 89
all 8814
imp 8815 89
imp 108 1800
imp 8816 8817
all 8818
spec 125 5 2922
spec 8819 112 8820
spec 8812 325 8821
mp 8806 8822 2922
+ 968 1
= 8824 257
imp 8825 89
all 8826
imp 8827 89
= 128 968
imp 8829 89
all 8830
imp 8831 89
= 297 2936
imp 8833 89
all 8834
imp 8835 89
+ 2936 1
= 8837 5
imp 8838 89
all 8839
imp 8840 89
imp 8841 6755
imp 8836 8842
= 714 17
imp 8844 89
all 8845
imp 8846 89
imp 108 6766
imp 8847 8848
all 8849
spec 125 112 2922
spec 8850 5784 8851
spec 8843 325 8852
= 112 5784
imp 7718 6755
spec 110 112 2922
spec 8855 5784 8856
= 1 968
spec 56 112 2922
refl 5784
law 8860
subst 8858 5784 112 8859 8861
mp 8854 8857 8862
mp 8832 8853 8863
= 216 232
imp 8865 89
all 8866
imp 8867 89
= 216 234
imp 8869 89
all 8870
imp 8871 89
= 8837 1733
imp 8873 89
all 8874
imp 8875 89
imp 6755 8876
imp 8872 8877
= 216 252
imp 8879 89
all 8880
imp 8881 89
+ 998 1
= 8883 4401
imp 8884 89
all 8885
imp 8886 89
imp 108 8887
imp 8882 8888
all 8889
= 8883 148
imp 8891 89
all 8892
imp 8893 89
imp 108 8894
imp 1663 8895
all 8896
all 8897
spec 157 51 2922
spec 8898 168 8899
spec 8890 112 8900
spec 8878 112 8901
spec 1422 17 2922
mp 8868 8902 8903
spec 92 112 2922
mp 4538 8904 8905
mp 8828 8864 8906
mp 8802 8823 8907
mp 8795 8798 8908
mp 262 2922 8909
* 1 8788
+ 8911 127
* 8912 326
+ 8913 5
= 8790 8914
spec 8760 8912 2922
s 1640
* 8917 8756
+ 251 8918
* 1 8756
+ 8920 251
* 8921 258
+ 8922 17
= 8919 8923
s 7926
* 7325 436
+ 8926 5
* 8925 8927
+ 436 8928
* 1 8927
+ 8930 436
* 8931 7326
+ 8932 5
= 8929 8933
all 8934
s 7949
* 7360 17
+ 8937 5
* 8936 8938
+ 17 8939
* 1 8938
+ 8941 17
* 8942 7361
+ 8943 5
= 8940 8944
all 8945
all 8946
spec 1638 325 2922
spec 8947 127 8948
spec 8935 5 8949
spec 8924 1 8950
mp 8915 8916 8951
intro 8952
mp 8762 8910 8953
intro 8954
mp 8765 2922 8955
= 8004 8770
imp 8957 89
all 8958
imp 8959 89
* 6483 1
= 8961 5
imp 8962 89
all 8963
imp 8964 89
+ 302 5
= 8966 6520
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
imp 6519 8971
imp 8972 89
imp 8965 8973
imp 6527 8974
+ 8926 112
* 8704 8976
= 169 6529
imp 8978 89
all 8979
imp 8980 89
+ 6534 17
= 697 8982
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
imp 8981 8987
imp 8988 89
* 6529 1
= 8990 5
imp 8991 89
all 8992
imp 8993 89
+ 697 5
= 8995 8982
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
imp 8981 9000
imp 9001 89
imp 8994 9002
imp 8989 9003
all 9004
= 169 7097
imp 9006 89
all 9007
imp 9008 89
+ 7102 17
= 289 9010
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
imp 9009 9015
imp 9016 89
* 7097 1
= 9018 5
imp 9019 89
all 9020
imp 9021 89
+ 289 5
= 9023 9010
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
imp 9009 9028
imp 9029 89
imp 9022 9030
imp 9017 9031
all 9032
all 9033
= 272 264
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
imp 262 9039
imp 9040 89
+ 272 5
= 9042 264
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
imp 262 9047
imp 9048 89
imp 1644 9049
imp 9041 9050
all 9051
all 9052
all 9053
spec 1658 436 2922
spec 9054 251 9055
spec 9034 5 9056
spec 9005 1 9057
spec 8975 8977 9058
mp 1696 9059 2922
= 8004 8767
imp 9061 89
all 9062
imp 9063 89
* 437 564
s 9065
* 9066 127
s 9067
= 8961 9068
imp 9069 89
all 9070
imp 9071 89
* 9068 5
= 8961 9073
imp 9074 89
all 9075
imp 9076 89
imp 9072 9077
= 8990 17
imp 9079 89
all 9080
imp 9081 89
= 8990 69
imp 9083 89
all 9084
imp 9085 89
imp 9082 9086
all 9087
spec 1451 8701 2922
spec 9088 8704 9089
spec 9078 8976 9090
= 7 436
imp 9092 89
all 9093
imp 9094 89
* 6 564
s 9096
* 9097 1
= 9098 9068
imp 9099 89
all 9100
imp 9101 89
imp 9095 9102
spec 9103 5 2922
mp 1681 9104 2922
mp 9064 9091 9105
mp 8960 9060 9106
intro 9107
intro 9108
gen 9109
gen 9110
mp 8782 8956 9111
intro 9112
mp 8785 8791 9113
intro 9114
mp 8753 2922 9115
intro 9116
gen 9117
mp 8712 8735 9118
intro 9119
dne 9120
intro 9121
intro 9122
intro 9123
gen 9124
gen 9125
gen 9126
gen 9127
mp 1720 8695 9128
intro 9129
mp 262 2922 2922
intro 9131
intro 9132
mp 270 2922 9133
intro 9134
dne 9135
mp 262 2922 9136
mp 268 2922 2922
intro 9138
intro 9139
mp 270 2922 9140
intro 9141
dne 9142
+ 436 17
= 9144 8736
imp 9145 89
all 9146
imp 9147 89
= 7926 17
imp 9149 89
all 9150
+ 7366 127
= 1048 9152
imp 9153 89
all 9154
imp 9155 89
* 8 7326
+ 9157 112
= 9144 9158
spec 9154 8 2922
* 18 7361
+ 9161 127
= 7019 9162
* 5 7326
+ 9164 112
= 1 564
refl 436
law 9167
subst 9166 436 9165 2922 9168
* 17 7361
+ 9170 127
+ 9171 1
= 9172 9162
= 1 112
* 7361 5
= 1 9175
refl 7926
law 9177
subst 9176 7926 17 2922 9178
refl 17
law 9180
subst 9174 17 7926 9179 9181
+ 9171 9175
= 9183 1
* 127 251
* 1 9185
* 1 251
* 5 9185
* 5 251
+ 9189 112
+ 9188 9190
+ 5 9191
+ 9187 9192
+ 9186 9193
+ 1 9194
= 1 9162
= 9162 1
+ 9188 9189
+ 5 9198
+ 9187 9199
+ 9186 9200
+ 1 9201
+ 9202 112
* 251 436
* 5 9204
* 5 436
* 17 9204
* 17 436
+ 9207 9208
+ 17 9209
+ 9206 9210
+ 9205 9211
+ 5 9212
+ 9213 127
= 9214 1
+ 9201 112
+ 1 9216
+ 9212 127
+ 5 9218
= 9219 8
= 9218 1
+ 9200 112
+ 9186 9222
+ 9211 127
+ 9205 9224
+ 9205 1
= 9225 9226
= 9224 1
+ 9199 112
+ 9187 9229
+ 9210 127
+ 9206 9231
+ 9206 1
= 9232 9233
= 9231 1
+ 9198 112
+ 5 9236
+ 9209 127
+ 17 9238
= 9239 25
+ 9209 1
+ 9208 1
+ 9207 9242
= 9241 9243
* 436 564
* 112 9245
+ 9246 5
+ 9247 1
+ 9246 8
= 9248 9249
all 9250
spec 23 9188 2922
spec 9251 9189 9252
spec 9244 112 9253
refl 9237
law 9255
subst 9240 9236 9191 9254 9256
+ 9210 1
+ 17 9241
= 9258 9259
+ 112 8
= 159 9261
all 9262
spec 23 5 2922
spec 9263 9198 9264
spec 9260 112 9265
subst 9235 9237 9192 9257 9266
refl 9230
law 9268
subst 9234 9229 9192 9267 9269
+ 9211 1
+ 9206 9258
= 9271 9272
* 17 564
+ 9274 5
+ 9275 1
+ 9274 8
= 9276 9277
all 9278
spec 23 9187 2922
spec 9279 9199 9280
spec 9273 112 9281
subst 9228 9230 9193 9270 9282
refl 9223
law 9284
subst 9227 9222 9193 9283 9285
+ 9212 1
+ 9205 9271
= 9287 9288
* 17 9245
+ 9290 5
+ 9291 1
+ 9290 8
= 9292 9293
all 9294
spec 23 9186 2922
spec 9295 9200 9296
spec 9289 112 9297
subst 9221 9223 9194 9286 9298
refl 9217
law 9300
subst 9220 9216 9194 9299 9301
+ 9213 1
+ 5 9287
= 9303 9304
spec 23 1 2922
spec 22 9201 9306
spec 9305 112 9307
subst 9215 9217 9195 9302 9308
= 9162 8101
= 9161 1
+ 9185 251
+ 51 9312
* 13 9313
+ 5 17
+ 9204 436
+ 51 9316
* 9315 9317
= 9318 1
+ 9186 9187
+ 1 9320
+ 9321 9199
+ 9205 9206
+ 5 9323
+ 9324 9210
= 9325 1
+ 9320 9199
+ 1 9327
+ 9323 9210
+ 5 9329
= 9330 8
+ 9323 1
+ 9205 9233
= 9332 9333
spec 9295 9187 9296
spec 9334 9199 9335
refl 9328
law 9337
subst 9331 9327 9201 9336 9338
+ 9324 1
+ 5 9332
= 9340 9341
spec 22 9320 9306
spec 9342 9199 9343
subst 9326 9328 9202 9339 9344
* 1 9313
* 5 9313
+ 9346 9347
* 5 9317
* 17 9317
+ 9349 9350
= 9351 1
+ 9321 9347
+ 9324 9350
= 9354 9340
= 9350 1
* 5 9312
+ 4838 9357
* 17 51
* 17 9316
+ 9359 9360
= 9361 1
+ 5 9357
+ 17 9360
= 9364 25
+ 9204 1
* 17 9366
+ 9207 70
= 9367 9368
* 112 8
+ 148 1440
= 9370 9371
all 9372
spec 74 5 2922
spec 9373 9185 9374
spec 9369 251 9375
refl 9363
law 9377
subst 9365 9357 9198 9376 9378
+ 1 9360
= 9361 9380
spec 53 5 2922
refl 9358
law 9383
subst 9381 4838 5 9382 9384
subst 9362 9363 9199 9379 9385
* 17 216
+ 9359 70
= 9387 9388
spec 9373 51 9374
spec 9389 9312 9390
subst 9356 9358 9199 9386 9391
refl 9353
law 9393
subst 9355 9347 9199 9392 9394
+ 1 9350
= 9351 9396
= 9349 1
* 1 9312
+ 52 9399
* 5 9316
+ 4838 9401
= 9402 1
+ 1 9399
+ 5 9401
= 9405 8
* 5 9366
+ 9205 59
= 9407 9408
spec 74 1 2922
spec 73 9185 9410
spec 9409 251 9411
refl 9404
law 9413
subst 9406 9399 9320 9412 9414
+ 1 9401
= 9402 9416
refl 9400
law 9418
subst 9417 52 1 4841 9419
subst 9403 9404 9321 9415 9420
* 5 216
+ 4838 59
= 9422 9423
spec 73 51 9410
spec 9424 9312 9425
subst 9398 9400 9321 9421 9426
refl 9348
law 9428
subst 9397 9346 9321 9427 9429
subst 9352 9353 9322 9395 9430
* 9315 1
+ 59 70
= 9432 9433
spec 80 1 2922
spec 79 5 9435
spec 9434 9313 9436
subst 9319 9348 9322 9431 9437
subst 9319 9322 9202 9345 9438
* 13 7326
* 9315 7361
= 9441 9432
= 7361 1
+ 9312 51
+ 9316 51
= 9445 1
+ 51 251
+ 9185 9447
+ 9204 216
+ 51 9366
= 9449 9450
+ 9245 8
+ 9245 1
+ 5 9453
= 9452 9454
all 9455
spec 34 9185 2922
spec 9456 51 9457
spec 9451 251 9458
+ 251 51
+ 9185 9460
+ 436 51
+ 9204 9462
= 9463 9366
+ 1 436
= 714 9465
spec 15 251 2922
spec 9466 51 9467
refl 9461
law 9469
subst 9464 9460 9447 9468 9470
+ 9316 1
+ 9204 714
= 9472 9473
+ 9245 5
+ 9475 1
= 9476 9452
all 9477
spec 23 9185 2922
spec 9478 251 9479
spec 9474 51 9480
subst 9446 9461 9448 9471 9481
subst 9446 9448 9313 9459 9482
s 9312
= 1 9445
+ 9312 0
s 9486
+ 9316 0
s 9488
= 9489 193
add0 9312
law 9491
refl 9487
law 9493
subst 9490 9486 9312 9492 9494
addS 9312 0
law 9496
subst 9446 9487 9484 9495 9497
refl 9444
law 9499
subst 9485 9444 9484 9498 9500
= 7361 193
= 7360 1
* 4072 251
* 9447 436
= 9505 1
+ 251 9185
spec 9466 9185 9467
+ 2936 9185
+ 2943 9204
+ 1 9204
= 9510 9511
spec 56 251 2922
refl 9509
law 9514
subst 9512 2936 251 9513 9515
* 9447 1
* 251 1
+ 55 9518
= 9517 9519
* 3529 1
+ 55 59
= 9521 9522
all 9523
spec 80 51 2922
spec 9524 127 9525
spec 9520 251 9526
subst 9506 9509 9507 9516 9527
subst 9506 9507 9312 9508 9528
* 1 436
= 7360 9530
= 252 1
+ 127 51
= 297 8105
spec 15 127 2922
spec 9534 51 9535
= 1 9460
= 9460 1
s 4570
+ 251 0
s 9540
= 9541 193
add0 127
law 9543
refl 9539
law 9545
subst 9542 4570 127 9544 9546
addS 127 0
law 9548
subst 9538 9539 234 9547 9549
refl 9533
law 9551
subst 9537 9533 234 9550 9552
subst 9532 9533 4072 9536 9553
refl 7325
law 9555
subst 9531 234 4072 9554 9556
subst 9503 9504 9312 9529 9557
refl 7326
law 9559
subst 9502 7325 9312 9558 9560
subst 9443 9484 9444 9501 9561
subst 9443 9444 9313 9483 9562
refl 9440
law 9564
subst 9442 7326 9313 9563 9565
= 9161 7366
spec 8677 1 8678
refl 9157
law 9569
subst 9567 8 13 9568 9570
subst 9311 9440 9314 9566 9571
subst 9311 9314 9202 9439 9572
refl 9158
law 9574
subst 9310 9157 9202 9573 9575
subst 9197 9203 9195 9309 9576
subst 9196 9158 9195 9577 9575
+ 9192 9321
+ 9208 127
+ 9207 9580
+ 17 9581
+ 9582 9324
= 9583 1
+ 9187 9191
+ 9186 9585
+ 1 9586
+ 5 9587
+ 9206 9581
+ 9205 9589
+ 5 9590
+ 17 9591
= 9592 1
+ 5 9586
+ 1 9594
+ 17 9590
+ 5 9596
= 9597 8
= 9596 1
+ 5 9585
+ 9186 9600
+ 17 9589
+ 9205 9602
= 9603 9226
+ 17 9233
+ 9206 25
= 9605 9606
+ 5 113
= 9261 9608
all 9609
spec 34 5 2922
spec 9610 9187 9611
spec 9607 9191 9612
refl 9601
law 9614
subst 9604 9600 9193 9613 9615
+ 17 9226
+ 9205 25
= 9617 9618
spec 9610 9186 9611
spec 9619 9585 9620
subst 9599 9601 9194 9616 9621
refl 9595
law 9623
subst 9598 9594 9194 9622 9624
spec 9610 1 9611
spec 32 9586 9626
subst 9593 9595 9195 9625 9627
+ 9191 9321
+ 5 9629
+ 9581 9324
+ 17 9631
= 9632 25
= 9631 1
+ 9187 9190
+ 9186 9635
+ 1 9636
+ 9188 9637
+ 9206 9580
+ 9205 9639
+ 5 9640
+ 9207 9641
= 9642 1
+ 9188 9636
+ 1 9644
+ 9207 9640
+ 5 9646
= 9647 8
= 9646 1
+ 9188 9635
+ 9186 9650
+ 9207 9639
+ 9205 9652
= 9653 9226
+ 9207 9233
+ 9207 1
+ 9206 9656
= 9655 9657
+ 9246 1
+ 5 9659
= 9249 9660
all 9661
spec 34 9188 2922
spec 9662 9187 9663
spec 9658 9190 9664
refl 9651
law 9666
subst 9654 9650 9585 9665 9667
+ 9207 9226
+ 9205 9656
= 9669 9670
spec 9662 9186 9663
spec 9671 9635 9672
subst 9649 9651 9586 9668 9673
refl 9645
law 9675
subst 9648 9644 9586 9674 9676
+ 9207 8
+ 5 9656
= 9678 9679
spec 9662 1 9663
spec 9680 9636 9681
subst 9643 9645 9587 9677 9682
+ 9190 9321
+ 9188 9684
+ 9580 9324
+ 9207 9686
= 9687 9656
= 9686 1
+ 9187 112
+ 9186 9690
+ 1 9691
+ 9189 9692
+ 9206 127
+ 9205 9694
+ 5 9695
+ 9208 9696
= 9697 1
+ 9189 9691
+ 1 9699
+ 9208 9695
+ 5 9701
= 9702 8
= 9701 1
+ 9189 9690
+ 9186 9705
+ 9208 9694
+ 9205 9707
= 9708 9226
+ 9208 9233
+ 9206 9242
= 9710 9711
* 112 564
+ 9713 8
+ 9713 1
+ 5 9715
= 9714 9716
all 9717
spec 34 9189 2922
spec 9718 9187 9719
spec 9712 112 9720
refl 9706
law 9722
subst 9709 9705 9635 9721 9723
+ 9208 9226
+ 9205 9242
= 9725 9726
spec 9718 9186 9719
spec 9727 9690 9728
subst 9704 9706 9636 9724 9729
refl 9700
law 9731
subst 9703 9699 9636 9730 9732
+ 9208 8
+ 5 9242
= 9734 9735
spec 9718 1 9719
spec 9736 9691 9737
subst 9698 9700 9637 9733 9738
+ 112 9321
+ 9189 9740
+ 127 9324
+ 9208 9742
= 9743 9242
= 9742 1
+ 112 9320
+ 1 9746
+ 127 9323
+ 5 9748
= 9749 8
= 9748 1
+ 112 9187
+ 9186 9752
+ 127 9206
+ 9205 9754
= 9755 9226
= 128 8101
spec 15 112 2922
spec 9757 9187 9758
refl 9753
law 9760
subst 9756 9752 9690 9759 9761
+ 127 9226
+ 9205 128
= 9763 9764
+ 251 8
+ 5 297
= 9766 9767
all 9768
spec 34 112 2922
spec 9769 9186 9770
spec 9765 9187 9771
subst 9751 9753 9691 9762 9772
refl 9747
law 9774
subst 9750 9746 9691 9773 9775
+ 127 8
+ 5 128
= 9777 9778
spec 9769 1 9770
spec 9779 9320 9780
subst 9745 9747 9692 9776 9781
refl 9741
law 9783
subst 9744 9740 9692 9782 9784
+ 9580 1
+ 9208 128
= 9786 9787
+ 9713 5
+ 9789 1
= 9790 9714
all 9791
spec 23 9189 2922
spec 9792 112 9793
spec 9788 9321 9794
subst 9689 9741 9693 9785 9795
subst 9689 9693 9637 9739 9796
refl 9685
law 9798
subst 9688 9684 9637 9797 9799
+ 9581 1
+ 9207 9786
= 9801 9802
spec 9251 9190 9252
spec 9803 9321 9804
subst 9634 9685 9638 9800 9805
subst 9634 9638 9587 9683 9806
refl 9630
law 9808
subst 9633 9629 9587 9807 9809
+ 9582 1
+ 17 9801
= 9811 9812
spec 9263 9191 9264
spec 9813 9321 9814
subst 9584 9630 9588 9810 9815
subst 9584 9588 9195 9628 9816
+ 9192 7926
+ 9582 9175
= 9819 9811
= 9175 1
* 9313 1
* 9317 5
= 9823 1
* 9312 1
+ 55 9825
* 9316 5
+ 217 9827
= 9828 1
+ 1 9825
+ 5 9827
= 9831 8
= 9827 1
* 9185 1
+ 9834 9518
* 9204 5
* 436 5
+ 9836 9837
= 9838 1
+ 9186 9518
+ 9205 9837
= 9841 9226
* 436 1
= 9843 9530
spec 66 251 2922
spec 9844 1 9845
refl 9840
law 9847
subst 9842 9518 9187 9846 9848
+ 1 9837
= 9838 9850
= 9836 1
* 127 9187
* 251 9206
= 9854 1
* 3296 251
* 9189 1
* 5 9518
= 9857 9858
spec 86 1 2922
spec 85 127 9860
spec 9859 251 9861
* 127 1
* 9863 251
* 251 5
* 9865 436
= 9866 9530
= 9518 9187
spec 66 127 2922
spec 9868 1 9869
refl 9864
law 9871
subst 9867 9863 3296 9870 9872
= 1 9866
* 9865 1
* 251 59
= 9875 9876
* 9837 1
* 436 59
= 9878 9879
all 9880
spec 86 127 2922
spec 9881 1 9882
spec 9877 251 9883
subst 9874 9864 9853 9884 9872
subst 9855 9864 9856 9873 9885
subst 9855 9856 9186 9862 9886
* 127 9518
* 251 9837
= 9889 9518
refl 9888
law 9891
subst 9890 9518 9187 9846 9892
* 9204 1
* 251 9843
= 9894 9895
spec 9881 251 9882
spec 9896 1 9897
subst 9852 9888 9853 9893 9898
subst 9852 9853 9186 9887 9899
refl 9835
law 9901
subst 9851 9834 9186 9900 9902
subst 9839 9840 9320 9849 9903
* 9316 1
+ 9894 9843
= 9905 9906
* 9475 1
* 9245 1
+ 9909 59
= 9908 9910
all 9911
spec 80 9185 2922
spec 9912 251 9913
spec 9907 1 9914
subst 9833 9835 9320 9904 9915
refl 9830
law 9917
subst 9832 9825 9320 9916 9918
+ 1 9827
= 9828 9920
refl 9826
law 9922
subst 9921 55 1 5149 9923
subst 9829 9830 9321 9919 9924
* 9317 1
+ 55 9905
= 9926 9927
spec 9524 9312 9525
spec 9928 1 9929
subst 9824 9826 9321 9925 9930
= 9175 64
subst 9932 7326 9313 9563 9178
subst 9821 9822 9321 9931 9933
refl 9818
law 9935
subst 9820 7926 9321 9934 9936
+ 1 9175
= 9183 9938
= 9171 1
= 9171 8101
= 9170 1
= 9170 70
refl 9164
law 9944
subst 9943 7326 9313 9563 9945
subst 9942 9347 9199 9392 9946
refl 9165
law 9948
subst 9941 9164 9199 9947 9949
subst 9940 9229 9192 9267 9950
+ 9165 7926
refl 9952
law 9953
subst 9939 9165 9192 9951 9954
subst 9184 9818 9579 9937 9955
subst 9184 9579 9195 9817 9956
subst 9184 9195 9158 9578 9957
subst 9173 7926 17 9182 9958
subst 9163 9165 436 9169 9959
mp 9159 9160 9960
intro 9961
mp 9156 2922 9962
intro 9963
gen 9964
mp 9151 2922 9965
intro 9966
dne 9967
mp 9148 2922 9968
intro 9969
gen 9970
mp 267 9143 9971
intro 9972
dne 9973
mp 1649 9137 9974
intro 9975
intro 9976
intro 9977
gen 9978
gen 9979
gen 9980
gen 9981
gen 9982
mp 1659 9130 9983
intro 9984
* 127 112
+ 9986 17
* 1830 9987
+ 112 9988
= 9989 1
* 5 112
* 1 9991
* 17 112
* 1 9993
* 112 112
* 17 9995
* 1 9996
+ 17 9993
+ 5 9998
+ 9997 9999
+ 9994 10000
+ 9992 10001
+ 64 10002
* 5 9987
+ 10004 112
* 10005 234
+ 10006 17
= 1 10007
= 10007 1
+ 9997 9998
+ 9994 10010
+ 9992 10011
+ 64 10012
+ 10013 5
* 5 17
* 17 127
* 5 10016
* 112 127
* 5 10018
* 127 127
* 112 10020
* 5 10021
+ 112 10018
+ 10022 10023
+ 10019 10024
+ 10017 10025
+ 10015 10026
+ 10027 17
= 10028 1
+ 10012 5
+ 64 10030
+ 10026 17
+ 10015 10032
+ 10015 1
= 10033 10034
= 10032 1
+ 10011 5
+ 9992 10037
+ 10025 17
+ 10017 10039
+ 10017 1
= 10040 10041
= 10039 1
+ 10010 5
+ 9994 10044
+ 10024 17
+ 10019 10046
+ 10019 1
= 10047 10048
= 10046 1
+ 9998 5
+ 9997 10051
+ 10023 17
+ 10022 10053
+ 10022 1
= 10054 10055
= 10053 1
+ 5 9993
+ 17 10058
+ 112 25
+ 17 113
= 10060 10061
all 9779
spec 34 17 2922
spec 10063 5 10064
spec 10062 9993 10065
+ 9993 5
+ 17 10067
+ 10018 17
+ 112 10069
= 10070 113
+ 10018 1
+ 1 10018
= 10072 10073
spec 15 9993 2922
spec 10074 5 10075
refl 10068
law 10077
subst 10071 10067 10058 10076 10078
+ 10023 1
+ 112 10072
= 10080 10081
+ 6835 1
= 10083 9777
all 10084
spec 23 17 2922
spec 10085 9993 10086
spec 10082 5 10087
subst 10057 10068 10059 10079 10088
subst 10057 10059 9999 10066 10089
refl 10052
law 10091
subst 10056 10051 9999 10090 10092
+ 10024 1
+ 10022 10080
= 10094 10095
* 251 251
* 127 10097
* 17 10098
+ 10099 5
+ 10100 1
+ 10099 8
= 10101 10102
all 10103
spec 23 9997 2922
spec 10104 9998 10105
spec 10096 5 10106
subst 10050 10052 10000 10093 10107
refl 10045
law 10109
subst 10049 10044 10000 10108 10110
+ 10025 1
+ 10019 10094
= 10112 10113
* 17 9185
+ 10115 5
+ 10116 1
+ 10115 8
= 10117 10118
all 10119
spec 23 9994 2922
spec 10120 10010 10121
spec 10114 5 10122
subst 10043 10045 10001 10111 10123
refl 10038
law 10125
subst 10042 10037 10001 10124 10126
+ 10026 1
+ 10017 10112
= 10128 10129
* 112 251
* 17 10131
+ 10132 5
+ 10133 1
+ 10132 8
= 10134 10135
all 10136
spec 23 9992 2922
spec 10137 10011 10138
spec 10130 5 10139
subst 10036 10038 10002 10127 10140
refl 10031
law 10142
subst 10035 10030 10002 10141 10143
+ 10027 1
+ 10015 10128
= 10145 10146
+ 10067 1
+ 9993 8
= 10148 10149
all 10150
spec 23 64 2922
spec 10151 10012 10152
spec 10147 5 10153
subst 10029 10031 10003 10144 10154
= 10007 42
= 10006 1
+ 9994 17
+ 64 10158
* 10159 3653
+ 10019 112
+ 10015 10161
* 10162 4072
= 10163 1
+ 64 9992
+ 10165 10011
+ 10015 10017
+ 10167 1
+ 10015 10041
= 10168 10169
spec 10151 9992 10152
spec 10170 10011 10171
* 64 3653
* 10158 3653
+ 10173 10174
* 10015 4072
* 10161 4072
+ 10176 10177
= 10178 1
+ 10165 10174
+ 10167 10177
= 10181 10168
= 10177 1
+ 9994 9997
+ 10184 9998
+ 10019 10022
+ 10186 1
+ 10019 10055
= 10187 10188
spec 10120 9997 10121
spec 10189 9998 10190
* 9994 3653
* 17 3653
+ 10192 10193
* 10019 4072
* 112 4072
+ 10195 10196
= 10197 1
+ 10184 10193
+ 10186 10196
= 10200 10187
= 10196 1
+ 9359 9993
* 112 51
+ 10204 10018
= 10205 10073
spec 53 17 2922
refl 10203
law 10208
subst 10206 9359 17 10207 10209
* 112 216
+ 10204 1440
= 10211 10212
* 127 8
* 127 5
+ 10215 9863
= 10214 10216
all 10217
spec 74 17 2922
spec 10218 51 10219
spec 10213 112 10220
subst 10202 10203 9998 10210 10221
refl 10199
law 10223
subst 10201 10193 9998 10222 10224
+ 1 10196
= 10197 10226
= 10195 1
* 9994 51
* 9994 112
+ 10229 10230
* 10019 51
* 10019 127
+ 10232 10233
= 10234 1
+ 9994 10230
+ 10019 10233
= 10237 10048
= 10233 1
* 9993 112
* 1 10240
* 10018 127
* 5 10242
= 10243 59
* 10018 1
* 112 9863
= 10245 10246
* 10215 1
* 127 59
= 10248 10249
all 10250
spec 86 17 2922
spec 10251 112 10252
spec 10247 112 10253
refl 10241
law 10255
subst 10244 10240 9996 10254 10256
* 10019 1
* 5 10245
= 10258 10259
spec 85 9993 9860
spec 10260 112 10261
subst 10239 10241 9997 10257 10262
refl 10236
law 10264
subst 10238 10230 9997 10263 10265
+ 1 10233
= 10234 10267
spec 53 9994 2922
refl 10231
law 10270
subst 10268 10229 9994 10269 10271
subst 10235 10236 10184 10266 10272
* 10019 216
+ 10232 10258
= 10274 10275
* 10115 8
* 10115 5
* 10115 1
+ 10278 10279
= 10277 10280
all 10281
spec 74 9994 2922
spec 10282 51 10283
spec 10276 112 10284
subst 10228 10231 10184 10273 10285
refl 10194
law 10287
subst 10227 10192 10184 10286 10288
subst 10198 10199 10185 10225 10289
* 10161 1
+ 10258 1440
= 10291 10292
* 10116 1
+ 10279 59
= 10294 10295
all 10296
spec 80 9994 2922
spec 10297 17 10298
spec 10293 3653 10299
subst 10183 10194 10185 10290 10300
subst 10183 10185 10011 10191 10301
refl 10180
law 10303
subst 10182 10174 10011 10302 10304
+ 1 10177
= 10178 10306
= 10176 1
* 64 51
* 64 112
+ 10309 10310
* 10015 51
* 10015 127
+ 10312 10313
= 10314 1
+ 64 10310
+ 10015 10313
= 10317 10034
* 10015 1
* 5 70
= 10319 10320
spec 85 5 9860
spec 10321 112 10322
refl 10316
law 10324
subst 10318 10310 9992 10323 10325
+ 1 10313
= 10314 10327
spec 53 64 2922
refl 10311
law 10330
subst 10328 10309 64 10329 10331
subst 10315 10316 10165 10326 10332
* 10015 216
+ 10312 10319
= 10334 10335
* 9993 8
* 9993 5
* 9993 1
+ 10338 10339
= 10337 10340
all 10341
spec 74 64 2922
spec 10342 51 10343
spec 10336 112 10344
subst 10308 10311 10165 10333 10345
refl 10175
law 10347
subst 10307 10173 10165 10346 10348
subst 10179 10180 10166 10305 10349
* 10162 1
+ 10319 10291
= 10351 10352
* 10067 1
+ 10339 59
= 10354 10355
all 10356
spec 80 64 2922
spec 10357 10158 10358
spec 10353 3653 10359
subst 10164 10175 10166 10350 10360
subst 10164 10166 10013 10172 10361
* 10159 232
* 10162 234
= 10364 10351
= 234 1
+ 112 51
spec 9757 51 9758
= 1 9533
= 9533 1
s 4492
= 9539 193
add0 112
law 10373
refl 10371
law 10375
subst 10372 4492 112 10374 10376
addS 112 0
law 10378
subst 10370 10371 232 10377 10379
refl 10367
law 10381
subst 10369 10367 232 10380 10382
subst 10366 10367 3653 10368 10383
refl 10363
law 10385
subst 10365 232 3653 10384 10386
* 1 234
= 10006 10388
= 10005 1
+ 64 9994
+ 10391 17
+ 10015 10019
+ 10393 1
+ 10015 10048
= 10394 10395
spec 10151 9994 10152
spec 10396 17 10397
= 10005 7019
= 10004 1
* 1 10058
* 5 25
+ 10015 59
= 10402 10403
spec 73 5 9410
spec 10404 9993 10405
= 10004 59
= 9987 1
= 9987 42
= 9863 3296
spec 66 112 2922
spec 10410 17 10411
refl 1628
law 10413
subst 10409 1534 9993 10412 10414
subst 10408 10067 10058 10076 10415
refl 1631
law 10417
subst 10407 1628 10058 10416 10418
subst 10400 10401 10391 10406 10419
refl 1632
law 10421
subst 10399 1631 10391 10420 10422
subst 10390 10392 10159 10398 10423
refl 1633
law 10425
subst 10389 1632 10159 10424 10426
subst 10157 10363 10160 10387 10427
subst 10157 10160 10013 10362 10428
refl 1634
law 10430
subst 10156 1633 10013 10429 10431
subst 10009 10014 10003 10155 10432
subst 10008 1634 10003 10433 10431
+ 9997 10058
+ 9994 10435
+ 9992 10436
+ 64 10437
+ 17 10438
+ 17 10018
+ 10022 10440
+ 10019 10441
+ 10017 10442
+ 10015 10443
+ 112 10444
= 10445 1
+ 17 10437
+ 64 10447
+ 112 10443
+ 10015 10449
= 10450 10034
= 10449 1
+ 17 10436
+ 9992 10453
+ 112 10442
+ 10017 10455
= 10456 10041
= 10455 1
+ 17 10435
+ 9994 10459
+ 112 10441
+ 10019 10461
= 10462 10048
= 10461 1
+ 9997 10059
+ 112 10440
+ 10022 10466
= 10467 10055
refl 10465
law 10469
subst 10468 10059 9999 10066 10470
+ 112 10055
+ 10022 113
= 10472 10473
spec 10063 9997 10064
spec 10474 10058 10475
subst 10464 10465 10000 10471 10476
refl 10460
law 10478
subst 10463 10459 10000 10477 10479
+ 112 10048
+ 10019 113
= 10481 10482
spec 10063 9994 10064
spec 10483 10435 10484
subst 10458 10460 10001 10480 10485
refl 10454
law 10487
subst 10457 10453 10001 10486 10488
+ 112 10041
+ 10017 113
= 10490 10491
spec 10063 9992 10064
spec 10492 10436 10493
subst 10452 10454 10002 10489 10494
refl 10448
law 10496
subst 10451 10447 10002 10495 10497
+ 112 10034
+ 10015 113
= 10499 10500
spec 10063 64 10064
spec 10501 10437 10502
subst 10446 10448 10003 10498 10503
= 9989 113
= 9988 1
* 1 112
+ 1 10507
+ 51 10508
* 10509 10058
* 5 127
+ 5 10511
+ 51 10512
* 10513 10440
= 10514 1
+ 9992 10184
+ 64 10516
+ 10058 10517
+ 10017 10186
+ 10015 10519
+ 10440 10520
= 10521 1
+ 9997 9993
+ 9994 10523
+ 9992 10524
+ 64 10525
+ 5 10526
+ 10022 10018
+ 10019 10528
+ 10017 10529
+ 10015 10530
+ 17 10531
= 10532 1
+ 5 10525
+ 64 10534
+ 17 10530
+ 10015 10536
= 10537 10034
= 10536 1
+ 5 10524
+ 9992 10540
+ 17 10529
+ 10017 10542
= 10543 10041
= 10542 1
+ 5 10523
+ 9994 10546
+ 17 10528
+ 10019 10548
= 10549 10048
+ 17 10055
+ 10022 25
= 10551 10552
spec 9610 9997 9611
spec 10553 9993 10554
refl 10547
law 10556
subst 10550 10546 10435 10555 10557
+ 17 10048
+ 10019 25
= 10559 10560
spec 9610 9994 9611
spec 10561 10523 10562
subst 10545 10547 10436 10558 10563
refl 10541
law 10565
subst 10544 10540 10436 10564 10566
+ 17 10041
+ 10017 25
= 10568 10569
spec 9610 9992 9611
spec 10570 10524 10571
subst 10539 10541 10437 10567 10572
refl 10535
law 10574
subst 10538 10534 10437 10573 10575
+ 17 10034
+ 10015 25
= 10577 10578
spec 9610 64 9611
spec 10579 10525 10580
subst 10533 10535 10438 10576 10581
+ 9993 10517
+ 5 10583
+ 10018 10520
+ 17 10585
= 10586 25
= 10585 1
+ 9993 10516
+ 64 10589
+ 10018 10519
+ 10015 10591
= 10592 10034
= 10591 1
+ 9993 10184
+ 9992 10595
+ 10018 10186
+ 10017 10597
= 10598 10041
= 10597 1
+ 9993 9997
+ 9994 10601
+ 10018 10022
+ 10019 10603
= 10604 10048
spec 10074 9997 10075
refl 10602
law 10607
subst 10605 10601 10523 10606 10608
+ 10018 10048
+ 10019 10072
= 10610 10611
+ 9185 8
+ 9185 1
+ 5 10614
= 10613 10615
all 10616
spec 34 9993 2922
spec 10617 9994 10618
spec 10612 9997 10619
subst 10600 10602 10524 10609 10620
refl 10596
law 10622
subst 10599 10595 10524 10621 10623
+ 10018 10041
+ 10017 10072
= 10625 10626
spec 10617 9992 10618
spec 10627 10184 10628
subst 10594 10596 10525 10624 10629
refl 10590
law 10631
subst 10593 10589 10525 10630 10632
+ 10018 10034
+ 10015 10072
= 10634 10635
spec 10617 64 10618
spec 10636 10516 10637
subst 10588 10590 10526 10633 10638
refl 10584
law 10640
subst 10587 10583 10526 10639 10641
+ 10440 1
+ 17 10072
= 10643 10644
spec 9263 9993 9264
spec 10645 10517 10646
subst 10522 10584 10527 10642 10647
subst 10522 10527 10438 10582 10648
* 51 10058
* 10508 10058
+ 10650 10651
* 51 10440
* 10512 10440
+ 10653 10654
= 10655 1
+ 10058 10651
+ 10440 10654
= 10658 10643
= 10654 1
+ 9992 9997
+ 10391 10661
+ 10017 10022
+ 10393 10663
= 10664 1
+ 9994 10661
+ 64 10666
+ 10019 10663
+ 10015 10668
= 10669 10034
+ 10019 10041
+ 10017 10048
= 10671 10672
+ 10115 1
+ 5 10674
= 10118 10675
all 10676
spec 34 9994 2922
spec 10677 9992 10678
spec 10673 9997 10679
refl 10667
law 10681
subst 10670 10666 10516 10680 10682
spec 10396 10661 10397
subst 10665 10667 10517 10683 10684
* 10507 10058
+ 10401 10686
* 5 10440
* 10511 10440
+ 10688 10689
= 10690 1
+ 10391 10686
+ 10393 10689
= 10693 10394
= 10689 1
* 10507 5
* 10507 9993
+ 10696 10697
* 10511 17
* 10511 10018
+ 10699 10700
= 10701 1
+ 9992 10697
+ 10017 10700
= 10704 10041
= 10700 1
* 112 9993
* 1 10707
* 127 10018
* 5 10709
= 10710 59
= 10709 1
* 1534 112
* 9986 127
= 10714 3296
refl 10713
law 10716
subst 10715 1534 9993 10412 10717
= 1 10714
* 9986 1
* 127 1440
= 10720 10721
all 9877
spec 86 112 2922
spec 10723 17 10724
spec 10722 112 10725
subst 10719 10713 10707 10726 10717
subst 10712 10713 10240 10718 10727
subst 10712 10240 9996 10254 10728
refl 10708
law 10730
subst 10711 10707 9996 10729 10731
* 10511 1
* 5 9863
= 10733 10734
spec 85 112 9860
spec 10735 9993 10736
subst 10706 10708 9997 10732 10737
refl 10703
law 10739
subst 10705 10697 9997 10738 10740
+ 1 10700
= 10701 10742
= 10699 1
* 1 148
* 5 146
= 10746 59
spec 10410 5 10411
refl 10745
law 10749
subst 10747 148 9991 10748 10750
spec 10735 5 10736
subst 10744 10745 9992 10751 10752
refl 10698
law 10754
subst 10743 10696 9992 10753 10755
subst 10702 10703 10661 10741 10756
* 10511 25
+ 10699 10733
= 10758 10759
* 17 251
* 10761 8
* 10761 5
* 10761 1
+ 10763 10764
= 10762 10765
all 10766
spec 74 10507 2922
spec 10767 5 10768
spec 10760 9993 10769
subst 10695 10698 10661 10757 10770
refl 10692
law 10772
subst 10694 10686 10661 10771 10773
+ 1 10689
= 10690 10775
refl 10687
law 10777
subst 10776 10401 10391 10406 10778
subst 10691 10692 10662 10774 10779
* 10512 1
+ 59 10733
= 10781 10782
spec 79 10507 9435
spec 10783 10058 10784
subst 10660 10687 10662 10780 10785
subst 10660 10662 10517 10685 10786
refl 10657
law 10788
subst 10659 10651 10517 10787 10789
+ 1 10654
= 10655 10791
= 10653 1
* 51 9993
+ 217 10794
* 51 10018
+ 998 10796
= 10797 1
+ 5 10794
+ 17 10796
= 10800 25
spec 56 9993 2922
refl 10799
law 10803
subst 10801 10794 9993 10802 10804
+ 1 10796
= 10797 10806
spec 56 5 2922
refl 10795
law 10809
subst 10807 217 5 10808 10810
subst 10798 10799 10058 10805 10811
* 51 25
+ 998 55
= 10813 10814
* 51 8
+ 217 55
= 10816 10817
all 10818
spec 74 51 2922
spec 10819 5 10820
spec 10815 9993 10821
subst 10793 10795 10058 10812 10822
refl 10652
law 10824
subst 10792 10650 10058 10823 10825
subst 10656 10657 10518 10790 10826
* 10513 1
+ 55 10781
= 10828 10829
spec 9524 10508 9525
spec 10830 10058 10831
subst 10515 10652 10518 10827 10832
subst 10515 10518 10438 10649 10833
* 10509 1628
* 10513 9987
= 10836 10828
refl 10835
law 10838
subst 10837 1628 10058 10416 10839
* 1 9987
= 9988 10841
= 1830 1
+ 10508 51
+ 10512 51
= 10845 1
+ 51 10507
+ 1 10847
+ 5 216
= 10849 3531
spec 34 1 2922
spec 33 51 10851
spec 10850 10507 10852
+ 10507 51
+ 1 10854
+ 10511 51
+ 5 10856
= 10857 8
+ 10511 1
+ 1 10511
= 10859 10860
spec 15 10507 2922
spec 10861 51 10862
refl 10855
law 10864
subst 10858 10854 10847 10863 10865
+ 10512 1
+ 5 10859
= 10867 10868
spec 22 10507 9306
spec 10869 51 10870
subst 10846 10855 10848 10866 10871
subst 10846 10848 10509 10853 10872
s 10508
= 1 10845
+ 10508 0
s 10876
+ 10512 0
s 10878
= 10879 193
add0 10508
law 10881
refl 10877
law 10883
subst 10880 10876 10508 10882 10884
addS 10508 0
law 10886
subst 10846 10877 10874 10885 10887
refl 10844
law 10889
subst 10875 10844 10874 10888 10890
= 1830 193
= 1733 1
* 3653 1
* 4072 5
= 10895 1
+ 55 1440
+ 217 10215
= 10898 1
+ 1 1440
+ 5 10215
= 10901 8
spec 10410 1 10411
refl 10900
law 10904
subst 10902 1440 10507 10903 10905
+ 1 10215
= 10898 10907
refl 10897
law 10909
subst 10908 55 1 5149 10910
subst 10899 10900 10508 10906 10911
* 4072 1
+ 55 9863
= 10913 10914
spec 9524 112 9525
spec 10915 1 10916
subst 10896 10897 10508 10912 10917
= 1733 64
refl 1489
law 10920
subst 10919 232 3653 10384 10921
subst 10893 10894 10508 10918 10922
refl 1627
law 10924
subst 10892 1489 10508 10923 10925
subst 10843 10874 10844 10891 10926
subst 10843 10844 10509 10873 10927
refl 1629
law 10929
subst 10842 1627 10509 10928 10930
subst 10506 10835 10510 10840 10931
subst 10506 10510 10438 10834 10932
refl 1630
law 10934
subst 10505 1629 10438 10933 10935
subst 9990 10439 10003 10504 10936
subst 9990 10003 1634 10434 10937
gen 10938
gen 10939
gen 10940
gen 10941
mp 1639 9985 10942
intro 10943
imp 1608 8708
all 10945
imp 10946 89
all 10947
imp 10948 89
imp 204 10949
all 10950
spec 10950 1 2922
spec 92 1 2922
mp 92 10952 10953
intro 10954
imp 1488 8708
all 10956
imp 10957 89
all 10958
imp 10959 89
imp 1564 10960
imp 10950 10961
all 10962
imp 2084 1617
all 10964
imp 10965 89
all 10966
imp 10967 89
imp 97 10968
ind 10950
* 6 112
s 10971
* 10972 1
* 326 0
s 10974
= 10973 10975
imp 10976 89
all 10977
imp 10978 89
imp 2084 10979
all 10980
spec 10966 0 2922
spec 181 1 2922
imp 97 186
imp 1403 10984
= 233 17
imp 10986 89
all 10987
imp 10988 89
imp 108 5905
imp 10989 10990
all 10991
spec 125 193 2922
spec 10992 0 10993
spec 10985 1 10994
mp 2084 10995 2922
spec 97 1 2922
mp 97 10996 10997
mp 180 10983 10998
intro 10999
dne 11000
intro 11001
gen 11002
mp 10981 10982 11003
intro 11004
intro 11005
mp 10969 10970 11006
spec 7885 5 7886
mp 102 11008 7888
mp 1564 11009 2922
mp 204 2922 11010
= 7 234
imp 11012 89
all 11013
imp 11014 89
* 7361 17
s 11016
= 8718 11017
imp 11018 89
all 11019
imp 11020 89
imp 11015 11021
all 11022
imp 11023 89
all 11024
imp 11025 89
* 1569 5
= 11027 8925
imp 11028 89
all 11029
imp 11030 89
imp 11031 89
all 11032
* 1683 5
= 11034 8936
imp 11035 89
all 11036
imp 11037 89
imp 11038 89
all 11039
imp 11040 89
imp 8699 11041
imp 4538 11042
imp 7359 11043
imp 7352 11044
imp 6903 7409
imp 1431 11046
all 11047
* 1849 5
s 8961
= 11049 11050
imp 11051 89
all 11052
imp 11053 89
imp 11054 89
all 11055
imp 11056 89
imp 1564 11057
imp 7490 11058
imp 11048 11059
imp 7405 11060
all 11061
= 216 564
imp 11063 89
all 11064
imp 11065 89
= 59 302
imp 11067 89
all 11068
imp 11069 89
imp 1549 11070
imp 1431 11071
all 11072
* 1881 5
* 6613 1
s 11075
= 11074 11076
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
all 11081
imp 11082 89
imp 1564 11083
imp 1560 11084
imp 11073 11085
imp 11066 11086
all 11087
all 11088
spec 1585 112 2922
spec 11089 17 11090
spec 11062 17 11091
spec 11045 5 11092
mp 1545 11093 2922
mp 1556 11094 2922
spec 92 17 2922
mp 4461 11095 11096
mp 1902 11097 2922
* 9066 17
s 11099
= 9098 11100
imp 11101 89
all 11102
imp 11103 89
imp 256 11104
all 11105
imp 11106 89
all 11107
imp 11108 89
= 7 437
imp 11110 89
all 11111
imp 11112 89
* 7634 1
* 7665 17
s 11115
= 11114 11116
imp 11117 89
all 11118
imp 11119 89
imp 11113 11120
all 11121
imp 11122 89
all 11123
imp 11124 89
* 127 11100
+ 11126 17
* 9066 11127
s 11128
= 9098 11129
imp 11130 89
all 11131
imp 11132 89
imp 256 11133
all 11134
* 17 8925
+ 11136 1
spec 11123 11137 2922
* 1881 1
= 11139 5
imp 11140 89
all 11141
imp 11142 89
s 9175
* 8767 11144
* 112 11144
+ 11146 5
* 7361 11147
s 11148
= 1 11129
* 9066 1
s 11151
* 127 11152
+ 11153 1
* 9066 11154
s 11155
* 9068 11152
= 11156 11157
* 7665 1
s 11159
* 5 11160
+ 11161 1
* 7665 11162
s 11163
* 7665 5
s 11165
* 11166 11160
= 11164 11167
all 11168
spec 1596 7361 2922
spec 11169 112 11170
spec 11158 5 11171
refl 11149
law 11173
subst 11150 11149 11145 11172 11174
= 1 127
imp 11176 89
* 9068 11100
= 9098 11178
imp 11179 89
all 11180
imp 11181 89
* 7665 251
s 11183
= 11139 11184
imp 11185 89
all 11186
imp 11187 89
* 11184 5
= 11139 11189
imp 11190 89
all 11191
imp 11192 89
imp 11188 11193
= 9018 17
imp 11195 89
all 11196
imp 11197 89
= 9018 69
imp 11199 89
all 11200
imp 11201 89
imp 11198 11202
all 11203
* 193 436
s 11205
spec 1451 11206 2922
spec 11204 8767 11207
spec 11194 11144 11208
= 7 251
imp 11210 89
all 11211
imp 11212 89
= 11114 11184
imp 11214 89
all 11215
imp 11216 89
imp 9095 11217
spec 11218 1 2922
spec 209 127 8651
spec 1454 1 2922
spec 1453 127 11221
mp 256 11222 2922
mp 6759 11220 11223
mp 11177 11224 2922
mp 11213 11219 11225
mp 9102 11209 11226
mp 11182 2922 11227
intro 11228
* 7665 112
s 11230
* 11184 11231
= 11114 11232
imp 11233 89
all 11234
imp 11235 89
subst 3220 1 127 2922 4261
* 692 1
= 11238 5
imp 11239 89
all 11240
imp 11241 89
* 11144 8767
= 1 11178
* 9068 1
* 1 9068
= 11245 11246
spec 66 8767 2922
spec 11247 11144 11248
refl 11145
law 11250
subst 11244 11145 11243 11249 11251
* 6583 1
= 11253 11100
imp 11254 89
all 11255
imp 11256 89
= 11238 11231
imp 11258 89
all 11259
imp 11260 89
* 11231 5
= 11238 11262
imp 11263 89
all 11264
imp 11265 89
imp 11261 11266
* 707 697
s 11268
* 11269 1
= 11270 17
imp 11271 89
all 11272
imp 11273 89
= 11270 69
imp 11275 89
all 11276
imp 11277 89
imp 11274 11278
all 11279
spec 1451 1025 2922
spec 11280 11144 11281
spec 11267 8767 11282
* 1025 17
= 11284 11144
spec 11255 17 2922
mp 11285 11286 2922
intro 11287
mp 11257 11283 11288
subst 11242 11243 11145 11252 11289
subst 11236 127 1 11237 11290
mp 11182 2922 11291
intro 11292
mp 11177 11229 11293
intro 11294
dne 11295
subst 11143 11145 11149 11175 11296
intro 11297
gen 11298
mp 11135 11138 11299
intro 11300
mp 11125 2922 11301
intro 11302
gen 11303
mp 11030 2922 11304
intro 11305
dne 11306
mp 11109 2922 11307
intro 11308
gen 11309
mp 11033 11098 11310
intro 11311
dne 11312
mp 11026 2922 11313
intro 11314
gen 11315
mp 10948 11011 11316
intro 11317
dne 11318
intro 11319
intro 11320
gen 11321
mp 10963 11007 11322
mp 10951 10955 11323
intro 11324
intro 11325
gen 11326
gen 11327
mp 1626 10944 11328
intro 11329
s 148
* 17 11331
+ 11332 5
* 112 11333
s 11334
= 11335 1
* 17 17
* 5 11337
* 1 11338
* 1 17
+ 11340 10015
+ 11339 11341
+ 51 11342
s 1534
* 11344 11331
= 1 11345
= 11345 1
+ 51 10015
+ 51 11340
* 11348 11349
+ 51 9993
+ 51 9991
* 11351 11352
= 11353 1
+ 11339 10015
+ 11349 11355
* 5 9996
+ 11357 9993
+ 11352 11358
= 11359 1
+ 11340 11355
+ 51 11361
+ 9991 11358
+ 51 11363
= 11364 216
+ 11357 1
+ 9991 11366
+ 9991 1
+ 11357 11368
= 11367 11369
+ 10016 8
+ 10016 1
+ 5 11372
= 11371 11373
all 11374
spec 34 11340 2922
spec 11375 11339 11376
spec 11370 10015 11377
refl 11362
law 11379
subst 11365 11361 11342 11378 11380
+ 11352 1
+ 51 11368
= 11382 11383
spec 3533 11340 3534
spec 11384 11355 11385
subst 11360 11362 11343 11381 11386
* 51 11349
* 10015 11349
+ 11388 11389
* 51 11352
* 9993 11352
+ 11391 11392
= 11393 1
+ 11349 11389
+ 11352 11392
= 11396 11382
= 11392 1
+ 10015 11339
+ 9993 1
+ 1 9993
= 11400 11401
spec 15 10015 2922
spec 11402 11339 11403
* 10015 11340
+ 10312 11405
* 9993 51
* 9993 9991
+ 11407 11408
= 11409 1
+ 10015 11405
+ 9993 11408
= 11412 11400
= 11408 1
* 1 11337
* 5 11415
* 5 9995
* 17 11417
= 11418 1
* 64 11337
spec 10321 11337 10322
* 59 11337
* 69 9995
* 1 9995
= 11423 11424
= 70 11340
spec 66 5 2922
spec 11426 1 11427
refl 11422
law 11429
subst 11425 59 64 11428 11430
= 1 11423
* 148 1
* 112 59
= 11433 11434
all 11435
spec 86 5 2922
spec 11436 1 11437
spec 84 11337 11438
subst 11432 11422 11416 11439 11430
subst 11419 11422 11420 11431 11440
subst 11419 11420 11339 11421 11441
* 17 11340
* 5 11443
* 112 9991
* 17 11445
= 11446 70
= 11445 1
* 11340 17
* 9991 1
* 5 1440
= 11450 11451
spec 85 17 9860
spec 11452 17 11453
* 70 17
* 148 112
= 11456 10507
= 1440 10507
spec 66 17 2922
spec 11458 1 11459
refl 11455
law 11461
subst 11457 70 11340 11460 11462
= 1 11456
spec 10251 1 10252
spec 11435 17 11465
subst 11464 11455 11443 11466 11462
subst 11448 11455 11449 11463 11467
subst 11448 11449 11415 11454 11468
refl 11444
law 11470
subst 11447 11443 11415 11469 11471
* 17 1440
= 10339 11473
spec 11436 17 11437
spec 11474 11340 11475
subst 11414 11444 11416 11472 11476
subst 11414 11416 11339 11442 11477
refl 11411
law 11479
subst 11413 11405 11339 11478 11480
+ 1 11408
= 11409 11482
spec 53 10015 2922
refl 11406
law 11485
subst 11483 10312 10015 11484 11486
subst 11410 11411 11399 11481 11487
* 9993 216
+ 11407 10339
= 11489 11490
* 10018 8
* 10018 5
+ 11493 10245
= 11492 11494
all 11495
spec 74 10015 2922
spec 11496 51 11497
spec 11491 11340 11498
subst 11398 11406 11399 11488 11499
subst 11398 11399 11355 11404 11500
refl 11395
law 11502
subst 11397 11389 11355 11501 11503
+ 1 11392
= 11393 11505
= 11391 1
* 51 51
* 51 11340
+ 11508 11509
* 51 9991
+ 11508 11511
= 11512 1
+ 51 11509
+ 51 11511
= 11515 216
spec 56 11340 2922
refl 11514
law 11518
subst 11516 11509 11340 11517 11519
+ 1 11511
= 11512 11521
spec 56 51 2922
refl 11510
law 11524
subst 11522 11508 51 11523 11525
subst 11513 11514 11349 11520 11526
* 51 216
+ 11508 55
= 11528 11529
spec 10819 51 10820
spec 11530 11340 11531
subst 11507 11510 11349 11527 11532
refl 11390
law 11534
subst 11506 11388 11349 11533 11535
subst 11394 11395 11356 11504 11536
* 11351 1
+ 55 10339
= 11538 11539
spec 9524 10015 9525
spec 11540 11349 11541
subst 11354 11390 11356 11537 11542
subst 11354 11356 11343 11387 11543
* 11348 1587
* 11351 11331
= 11546 11538
= 11331 1
+ 11340 51
+ 1 9991
= 11368 11550
spec 15 11340 2922
spec 11551 51 11552
s 11340
+ 9991 51
= 1 11555
= 11555 1
+ 11340 0
s 11558
+ 9991 0
s 11560
= 11561 193
add0 11340
law 11563
refl 11559
law 11565
subst 11562 11558 11340 11564 11566
addS 11340 0
law 11568
subst 11557 11559 11554 11567 11569
refl 11549
law 11571
subst 11556 11549 11554 11570 11572
= 11331 193
refl 1587
law 11575
subst 11574 70 11340 11460 11576
subst 11548 11554 11549 11573 11577
subst 11548 11549 11349 11553 11578
refl 11545
law 11580
subst 11547 1587 11349 11579 11581
* 1 11331
= 11345 11583
= 11344 1
+ 10015 51
spec 11402 51 11403
s 10015
+ 9993 51
= 1 11589
= 11589 1
+ 10015 0
s 11592
+ 9993 0
s 11594
= 11595 193
add0 10015
law 11597
refl 11593
law 11599
subst 11596 11592 10015 11598 11600
addS 10015 0
law 11602
subst 11591 11593 11588 11601 11603
refl 11586
law 11605
subst 11590 11586 11588 11604 11606
= 11344 193
spec 11458 5 11459
refl 1592
law 11610
subst 11608 69 10015 11609 11611
subst 11585 11588 11586 11607 11612
subst 11585 11586 11348 11587 11613
refl 1593
law 11615
subst 11584 1592 11348 11614 11616
subst 11347 11545 11350 11582 11617
subst 11347 11350 11343 11544 11618
subst 11346 1593 11343 11619 11616
+ 11342 51
+ 9991 9993
+ 11357 11622
+ 11623 51
= 11624 1
+ 51 11341
+ 11339 11626
+ 11357 216
+ 51 11366
= 11628 11629
* 17 10021
+ 11631 8
+ 11631 1
+ 5 11633
= 11632 11634
all 11635
spec 34 11339 2922
spec 11636 51 11637
spec 11630 11341 11638
+ 11341 51
+ 11339 11640
+ 11622 51
+ 11357 11642
= 11643 11366
= 11642 1
+ 11340 11348
+ 9991 216
= 11647 11383
spec 11375 51 11376
spec 11648 10015 11649
+ 11340 11586
+ 9991 11589
= 11652 11368
refl 11651
law 11654
subst 11653 11586 11348 11587 11655
+ 11622 1
+ 9991 11400
= 11657 11658
+ 10016 5
+ 11660 1
= 11661 11371
all 11662
spec 23 11340 2922
spec 11663 10015 11664
spec 11659 51 11665
subst 11645 11651 11646 11656 11666
subst 11645 11646 11626 11650 11667
refl 11641
law 11669
subst 11644 11640 11626 11668 11670
+ 11623 1
+ 11357 11657
= 11672 11673
+ 11631 5
+ 11675 1
= 11676 11632
all 11677
spec 23 11339 2922
spec 11678 11341 11679
spec 11674 51 11680
subst 11625 11641 11627 11671 11681
subst 11625 11627 11343 11639 11682
s 11342
= 1 11624
+ 11342 0
s 11686
+ 11623 0
s 11688
= 11689 193
add0 11342
law 11691
refl 11687
law 11693
subst 11690 11686 11342 11692 11694
addS 11342 0
law 11696
subst 11625 11687 11684 11695 11697
refl 11621
law 11699
subst 11685 11621 11684 11698 11700
= 11335 193
= 11334 1
* 1 10015
+ 11704 5
+ 1 11705
* 17 11706
* 5 9993
+ 11708 17
+ 5 11709
* 112 11710
= 11711 1
* 17 11705
+ 70 11713
* 112 11709
+ 148 11715
= 11716 1
+ 11340 11713
+ 9991 11715
= 11719 11368
= 11715 1
* 17 11704
+ 11722 69
* 112 11708
+ 11724 1534
= 11725 1
+ 11339 69
+ 11357 1534
= 11728 11366
refl 11727
law 11730
subst 11729 69 10015 11609 11731
+ 1 1534
= 11725 11733
= 11724 1
* 17 10015
* 1 11736
* 5 10707
= 11738 59
= 10707 1
* 10015 17
spec 11474 17 11475
* 69 17
= 10713 10507
refl 11743
law 11745
subst 11744 69 10015 11609 11746
= 1 10713
* 1534 1
* 112 70
= 11749 11750
spec 10251 5 10252
spec 11751 17 11752
subst 11748 11743 11736 11753 11746
subst 11740 11743 11741 11747 11754
subst 11740 11741 11338 11742 11755
refl 11737
law 11757
subst 11739 11736 11338 11756 11758
* 11340 10015
spec 11452 10015 11453
* 70 10015
* 148 9993
= 11763 9994
refl 11762
law 11765
subst 11764 70 11340 11460 11766
= 1 11763
spec 11435 10015 11465
subst 11768 11762 11722 11769 11766
subst 11735 11762 11760 11767 11770
subst 11735 11760 11737 11761 11771
subst 11735 11737 11339 11759 11772
refl 11723
law 11774
subst 11734 11722 11339 11773 11775
subst 11726 11727 11355 11732 11776
+ 11708 1
* 112 11778
+ 11724 1440
= 11779 11780
spec 10218 11704 10219
spec 11781 5 11782
subst 11721 11723 11355 11777 11783
refl 11718
law 11785
subst 11720 11713 11355 11784 11786
+ 1 11715
= 11716 11788
refl 11714
law 11790
subst 11789 70 11340 11460 11791
subst 11717 11718 11361 11787 11792
spec 10218 1 10219
spec 9372 11705 11794
subst 11712 11714 11361 11793 11795
subst 11712 11361 11342 11378 11796
= 11334 1440
= 11333 1
+ 11705 1
+ 11709 5
= 11801 1
+ 11704 13
+ 11708 8
+ 5 11778
= 11804 11805
* 17 10018
+ 11807 8
+ 11807 1
+ 5 11809
= 11808 11810
all 11811
spec 34 11704 2922
spec 11812 1 11813
spec 11806 5 11814
+ 11704 8
+ 11708 18
= 11817 11778
refl 11816
law 11819
subst 11818 8 13 9568 11820
+ 11709 1
+ 11708 25
= 11822 11823
+ 11807 5
+ 11825 1
= 11826 11808
all 11827
spec 23 11704 2922
spec 11828 5 11829
spec 11824 1 11830
subst 11802 11816 11803 11821 11831
subst 11802 11803 11706 11815 11832
= 11333 13
= 11332 1
* 5 11349
* 17 11352
= 11837 1
+ 5 11704
spec 8677 11704 8678
* 5 11340
+ 4838 11841
* 17 9991
+ 9359 11843
= 11844 1
+ 5 11841
+ 17 11843
= 11847 25
= 11843 1
* 64 17
spec 10321 17 10322
* 59 17
* 69 112
= 11853 10507
refl 11852
law 11855
subst 11854 59 64 11428 11856
= 1 11853
spec 84 17 11438
subst 11858 11852 11841 11859 11856
subst 11849 11852 11850 11857 11860
subst 11849 11850 11704 11851 11861
refl 11846
law 11863
subst 11848 11841 11704 11862 11864
+ 1 11843
= 11844 11866
refl 11842
law 11868
subst 11867 4838 5 9382 11869
subst 11845 11846 11839 11865 11870
spec 9389 11340 9390
subst 11838 11842 11839 11871 11872
subst 11838 11839 11705 11840 11873
= 11332 70
refl 1588
law 11876
subst 11875 1587 11349 11579 11877
subst 11835 11836 11705 11874 11878
refl 1589
law 11880
subst 11834 1588 11705 11879 11881
subst 11799 11800 11706 11833 11882
refl 1590
law 11884
subst 11798 1589 11706 11883 11885
subst 11703 11707 11342 11797 11886
refl 1591
law 11888
subst 11702 1590 11342 11887 11889
subst 11336 11684 11621 11701 11890
subst 11336 11621 11343 11683 11891
subst 11336 11343 1593 11620 11892
gen 11893
gen 11894
gen 11895
mp 1597 11330 11896
intro 11897
* 5920 5
* 1025 1
s 11900
= 11899 11901
imp 11902 89
all 11903
imp 11904 89
imp 11905 89
all 11906
imp 11907 89
= 58 251
imp 11909 89
all 11910
spec 7358 193 2922
spec 1422 1 2922
mp 1422 11912 11913
imp 1800 186
imp 7209 11915
spec 10992 17 10993
spec 11916 112 11917
+ 193 5
= 11919 17
spec 1606 5 2922
+ 6 17
= 11922 1
+ 51 13
+ 168 5
= 1 11925
= 11925 1
+ 51 17
+ 11928 5
= 11929 1
+ 51 18
= 11931 216
refl 3531
law 11933
subst 11932 8 13 9568 11934
+ 11928 1
+ 51 25
= 11936 11937
spec 3533 5 3534
spec 11938 1 11939
subst 11930 3531 11924 11935 11940
= 11925 13
= 168 1
+ 5 51
spec 8677 51 8678
+ 17 51
= 1 11946
= 11946 1
s 4390
s 4392
= 11950 193
refl 11949
law 11952
subst 11951 4390 5 4833 11953
addS 5 0
law 11955
subst 11948 11949 6 11954 11956
refl 11944
law 11958
subst 11947 11944 6 11957 11959
subst 11943 11944 3529 11945 11960
refl 7
law 11962
subst 11942 6 3529 11961 11963
subst 11927 3530 11924 11941 11964
subst 11926 7 11924 11965 11963
+ 216 5
spec 3533 1 3534
spec 3532 5 11968
= 11922 42
= 6 1
spec 15 1 2922
spec 14 51 11972
= 1 11944
= 11944 1
+ 1 0
s 11976
= 11949 193
add0 1
law 11979
refl 11977
law 11981
subst 11978 11976 1 11980 11982
addS 1 0
law 11984
subst 11975 11977 193 11983 11985
refl 3577
law 11987
subst 11974 3577 193 11986 11988
subst 11971 3577 216 11973 11989
refl 11919
law 11991
subst 11970 193 216 11990 11992
subst 11923 11967 11924 11969 11993
subst 11923 11924 7 11966 11994
subst 11923 7 17 2922 11995
mp 11920 11921 11996
intro 11997
mp 1608 11918 11998
mp 1153 11999 2922
mp 8699 11914 12000
* 7512 5
s 11253
= 12002 12003
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
all 12008
imp 12009 89
* 5920 1
* 5919 5919
* 5919 12012
s 12013
= 12011 12014
imp 12015 89
all 12016
= 216 5919
imp 12018 89
all 12019
imp 12020 89
spec 1532 1565 2922
= 216 1733
imp 12023 89
all 12024
imp 12025 89
imp 1431 12026
imp 8872 12027
spec 1438 168 2922
spec 12028 251 12029
mp 8868 12030 8903
mp 7405 12031 2922
mp 12021 12022 12032
* 252 302
s 12034
* 12035 5
s 11238
= 12036 12037
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
* 234 17
* 234 7511
* 12045 12046
+ 12047 5
* 7512 12048
= 12049 12003
imp 12050 89
all 12051
imp 12052 89
* 232 5919
* 5934 12054
+ 12055 1
spec 12042 12056 2922
* 5920 12056
* 1025 12055
s 12059
= 12058 12060
spec 12051 12055 2922
= 12049 1
* 5920 12055
+ 12064 12011
* 7512 12047
+ 12066 12002
= 12067 1
+ 12064 12014
* 7511 7511
* 7511 12070
s 12071
+ 12066 12072
= 12073 1
* 1682 12055
s 12075
+ 12064 12076
* 6482 12047
s 12078
+ 12066 12079
= 12080 1
+ 5920 1682
* 12082 12055
s 12083
+ 7512 6482
* 12085 12047
s 12086
* 1 12047
s 12088
= 12087 12089
= 1 6583
= 6583 1
+ 232 168
* 12093 436
s 12094
+ 234 232
* 12096 564
s 12097
= 12098 1
+ 5919 1682
s 12100
= 1 12085
+ 7512 1
+ 7511 1
s 12104
= 12103 12105
spec 11 5919 2922
spec 12106 1682 12107
refl 12082
law 12109
subst 12102 12082 12101 12108 12110
= 12098 193
* 12096 1
+ 1736 1489
= 12113 12114
+ 252 5
* 12116 1
+ 8117 59
= 12117 12118
all 12119
spec 80 232 2922
spec 12120 168 12121
spec 12115 436 12122
refl 12095
law 12124
subst 12112 12094 12100 12123 12125
subst 12099 12101 12082 12111 12126
* 1 564
s 12128
= 6583 12129
+ 232 17
s 12131
= 1 12096
addS 232 17
law 12134
refl 12093
law 12136
subst 12133 12093 12132 12135 12137
= 252 193
+ 234 112
= 1 12140
refl 12131
law 12142
subst 12141 12131 127 2922 12143
refl 234
law 12145
subst 12139 127 12131 12144 12146
subst 9532 12132 12093 12138 12147
refl 1025
law 12149
subst 12130 234 12093 12148 12150
subst 12092 12095 12082 12127 12151
subst 12091 1025 12082 12152 12150
refl 12084
law 12154
subst 12090 12082 1025 12153 12155
+ 12064 12075
s 12157
+ 12066 12078
s 12159
= 12160 193
= 1 12086
* 12085 1
* 7512 1
* 6482 1
+ 12164 12165
= 12163 12166
+ 12035 5
* 12168 1
* 12035 1
+ 12170 59
= 12169 12171
all 12172
spec 80 5920 2922
spec 12173 1682 12174
spec 12167 12055 12175
refl 12083
law 12177
subst 12162 12083 12157 12176 12178
refl 12158
law 12180
subst 12161 12157 12083 12179 12181
addS 12064 12075
law 12183
subst 12081 12158 12084 12182 12184
subst 12081 12084 12060 12156 12185
+ 12066 193
= 12073 12187
= 1 12078
= 12078 1
* 168 5934
* 436 12054
* 12191 12192
* 564 12046
* 1 12194
= 12195 12071
* 232 12045
= 1 12197
= 12197 1
* 232 340
* 234 5646
= 12201 1736
refl 12200
law 12203
subst 12202 340 436 2922 12204
+ 11708 9991
+ 10015 12206
+ 5 12207
= 1 12201
= 12201 1
+ 5 10015
* 3653 12211
* 4072 9998
= 12213 1
+ 12211 12206
+ 9998 1
+ 17 11400
= 12216 12217
spec 9263 10015 9264
spec 12218 12206 12219
* 51 12211
* 112 12211
+ 12221 12222
* 51 9998
* 127 9998
+ 12224 12225
= 12226 1
+ 12211 12222
+ 9998 12225
= 12229 12216
= 12225 1
+ 9991 11708
+ 1 10016
= 11372 12233
spec 15 9991 2922
spec 12234 11708 12235
* 112 10015
+ 148 12237
* 127 9993
+ 146 12239
= 12240 1
+ 9991 12237
+ 10016 12239
= 12243 11372
= 12239 1
* 5 1534
* 17 9986
= 12247 70
refl 12246
law 12249
subst 12248 1534 9993 10412 12250
* 9991 17
* 10016 1
* 17 9863
= 12253 12254
spec 11436 112 11437
spec 12255 17 12256
* 148 17
* 146 112
= 12259 10507
refl 12258
law 12261
subst 12260 148 9991 10748 12262
= 1 12259
* 146 1
* 127 70
= 12265 12266
spec 10723 5 10724
spec 12267 17 12268
subst 12264 12258 12237 12269 12262
subst 12245 12258 12252 12263 12270
subst 12245 12252 12246 12257 12271
subst 12245 12246 11708 12251 12272
refl 12242
law 12274
subst 12244 12237 11708 12273 12275
+ 1 12239
= 12240 12277
refl 12238
law 12279
subst 12278 148 9991 10748 12280
subst 12241 12242 12232 12276 12281
* 127 25
+ 146 9863
= 12283 12284
* 251 8
+ 9865 9518
= 12286 12287
all 12288
spec 74 112 2922
spec 12289 5 12290
spec 12285 10015 12291
subst 12231 12238 12232 12282 12292
subst 12231 12232 12206 12236 12293
refl 12228
law 12295
subst 12230 12222 12206 12294 12296
+ 1 12225
= 12226 12298
= 12224 1
* 51 10015
+ 217 12301
+ 998 10794
= 12303 1
+ 5 12301
+ 17 10794
= 12306 25
spec 56 10015 2922
refl 12305
law 12309
subst 12307 12301 10015 12308 12310
+ 1 10794
= 12303 12312
refl 12302
law 12314
subst 12313 217 5 10808 12315
subst 12304 12305 12211 12311 12316
spec 10815 10015 10821
subst 12300 12302 12211 12317 12318
refl 12223
law 12320
subst 12299 12221 12211 12319 12321
subst 12227 12228 12215 12297 12322
spec 10915 12211 10916
subst 12214 12223 12215 12323 12324
subst 12214 12215 12208 12220 12325
* 3653 340
* 4072 5646
= 12328 10913
= 5646 1
* 11928 5
* 3653 17
= 12332 1
+ 217 69
+ 998 1534
= 12335 1
+ 5 69
+ 17 1534
= 12338 25
refl 12337
law 12340
subst 12339 69 10015 11609 12341
= 12335 11733
refl 12334
law 12344
subst 12343 217 5 10808 12345
subst 12336 12337 12211 12342 12346
= 10894 10897
spec 9524 17 9525
spec 12348 5 12349
subst 12333 12334 12211 12347 12350
= 5646 11340
= 232 1
spec 7020 51 7021
= 1 10367
= 10367 1
= 10371 193
add0 17
law 12358
refl 11950
law 12360
subst 12357 4392 17 12359 12361
addS 17 0
law 12363
subst 12356 11950 168 12362 12364
refl 11946
law 12366
subst 12355 11946 168 12365 12367
subst 12353 11946 11928 12354 12368
refl 340
law 12370
subst 12352 168 11928 12369 12371
subst 12330 12331 12211 12351 12372
refl 12327
law 12374
subst 12329 340 12211 12373 12375
* 1 5646
= 12201 12377
subst 12378 232 3653 10384 12204
subst 12210 12327 12212 12376 12379
subst 12210 12212 12208 12326 12380
subst 12209 12200 12208 12381 12204
+ 5 9991
* 11928 12383
+ 17 10016
* 3653 12385
= 12386 1
+ 10015 11708
+ 12383 12388
+ 9993 11807
+ 12385 12390
= 12391 1
+ 9991 12388
+ 5 12393
+ 10016 12390
+ 17 12395
= 12396 25
= 12395 1
+ 10015 12232
+ 10016 11807
+ 9993 12400
= 12401 11400
refl 12399
law 12403
subst 12402 12232 12206 12236 12404
+ 10016 11400
+ 9993 11372
= 12406 12407
+ 10131 8
+ 10131 1
+ 5 12410
= 12409 12411
all 12412
spec 34 9991 2922
spec 12413 10015 12414
spec 12408 11708 12415
subst 12398 12399 12207 12405 12416
refl 12394
law 12418
subst 12397 12393 12207 12417 12419
+ 12385 1
+ 17 11372
= 12421 12422
spec 9263 9991 9264
spec 12423 12388 12424
subst 12392 12394 12208 12420 12425
* 51 12383
* 17 12383
+ 12427 12428
* 51 12385
* 112 12385
+ 12430 12431
= 12432 1
+ 12383 12428
+ 12385 12431
= 12435 12421
= 12431 1
+ 69 11843
* 112 10016
+ 1534 12439
= 12440 1
+ 10015 11843
+ 9993 12439
= 12443 11400
= 12439 1
* 10015 112
spec 11474 112 11475
* 1534 127
= 12448 3296
refl 11853
law 12450
subst 12449 69 10015 11609 12451
= 1 12448
spec 11751 112 11752
subst 12453 11853 11843 12454 12451
subst 12445 11853 12446 12452 12455
subst 12445 12446 11708 12447 12456
refl 12442
law 12458
subst 12444 11843 11708 12457 12459
+ 1 12439
= 12440 12461
refl 12438
law 12463
subst 12462 69 10015 11609 12464
subst 12441 12442 12388 12460 12465
* 112 25
+ 1534 1440
= 12467 12468
spec 10218 5 10219
spec 12469 9991 12470
subst 12437 12438 12388 12466 12471
refl 12434
law 12473
subst 12436 12428 12388 12472 12474
+ 1 12431
= 12432 12476
= 12430 1
+ 217 11511
* 51 10016
+ 998 12480
= 12481 1
+ 5 11511
+ 17 12480
= 12484 25
spec 56 9991 2922
refl 12483
law 12487
subst 12485 11511 9991 12486 12488
+ 1 12480
= 12481 12490
refl 12479
law 12492
subst 12491 217 5 10808 12493
subst 12482 12483 12383 12489 12494
spec 10815 9991 10821
subst 12478 12479 12383 12495 12496
refl 12429
law 12498
subst 12477 12427 12383 12497 12499
subst 12433 12434 12389 12475 12500
spec 12348 12383 12349
subst 12387 12429 12389 12501 12502
subst 12387 12389 12208 12426 12503
* 11928 5934
* 3653 12045
= 12506 10894
= 12045 1
* 3653 5
* 4072 17
= 12510 1
+ 217 148
+ 998 146
= 12513 1
+ 5 148
+ 17 146
= 12516 25
refl 12515
law 12518
subst 12517 148 9991 10748 12519
+ 1 146
= 12513 12521
refl 12512
law 12523
subst 12522 217 5 10808 12524
subst 12514 12515 12383 12520 12525
spec 10915 5 10916
subst 12511 12512 12383 12526 12527
= 12045 11340
refl 5934
law 12530
subst 12529 232 3653 10384 12531
subst 12508 12509 12383 12528 12532
refl 12505
law 12534
subst 12507 5934 12383 12533 12535
* 1 12045
= 12197 12537
refl 12191
law 12539
subst 12538 168 11928 12369 12540
subst 12199 12505 12384 12536 12541
subst 12199 12384 12208 12504 12542
subst 12199 12208 12200 12382 12543
subst 12199 12200 5919 12205 12544
subst 12198 12191 5919 12545 12540
* 7511 1
= 12547 12071
= 1 12194
= 12194 1
* 436 232
* 12551 5919
* 564 234
* 12553 7511
* 1 7511
= 12554 12555
* 564 1
= 12557 12128
spec 66 436 2922
spec 12558 232 12559
refl 12552
law 12561
subst 12556 12551 5919 12560 12562
= 1 12554
* 12553 1
* 564 1736
= 12565 12566
* 302 5
* 12568 1
* 302 59
= 12569 12570
all 12571
spec 86 436 2922
spec 12572 232 12573
spec 12567 5919 12574
subst 12564 12552 12192 12575 12562
subst 12550 12552 12012 12563 12576
refl 12192
law 12578
subst 12549 12192 12012 12577 12579
refl 12013
law 12581
subst 12548 12012 12192 12580 12582
subst 12196 5919 12191 12546 12583
* 12045 1
* 6482 12585
* 12197 12557
= 12586 12587
* 6528 59
* 302 1
* 1733 12590
= 12589 12591
all 12592
* 8113 59
* 4401 70
= 12594 12595
all 12596
all 12597
spec 1540 168 2922
spec 12598 436 12599
spec 12593 5934 12600
spec 12588 12054 12601
subst 12190 12193 12013 12584 12602
refl 12075
law 12604
subst 12189 12075 12013 12603 12605
refl 12069
law 12607
subst 12188 12013 12075 12606 12608
subst 12074 12077 12060 12186 12609
+ 12066 1
= 12067 12611
refl 12065
law 12613
subst 12612 12011 12014 2922 12614
subst 12068 12069 12060 12610 12615
+ 12047 1
* 7512 12617
+ 12066 12164
= 12618 12619
* 12035 8
+ 12036 12170
= 12621 12622
all 12623
spec 74 5920 2922
spec 12624 12055 12625
spec 12620 1 12626
subst 12063 12065 12060 12616 12627
mp 12061 12062 12628
intro 12629
mp 12053 12057 12630
intro 12631
mp 12044 2922 12632
intro 12633
gen 12634
mp 12017 12033 12635
intro 12636
dne 12637
mp 12010 2922 12638
intro 12639
gen 12640
mp 11911 12001 12641
intro 12642
dne 12643
mp 11908 2922 12644
intro 12645
gen 12646
mp 1563 2922 12647
intro 12648
dne 12649
intro 12650
intro 12651
intro 12652
intro 12653
gen 12654
gen 12655
gen 12656
gen 12657
mp 1586 11898 12658
intro 12659
* 9986 69
= 12661 1
* 112 83
* 112 69
* 127 12664
= 12665 1
* 112 10320
* 146 148
= 1 12668
spec 12267 70 12268
refl 1536
law 12671
subst 12669 1536 12667 12670 12672
= 12665 9863
= 12664 1
* 17 148
= 1 12676
= 12676 1
= 12676 70
refl 10320
law 12680
subst 12679 70 11340 11460 12681
subst 12678 11841 11704 11862 12682
subst 12677 10320 11704 12683 12681
* 17 64
= 12237 1
* 1 69
= 12246 59
refl 12687
law 12689
subst 12688 69 10015 11609 12690
* 11340 5
spec 11452 5 11453
* 70 5
= 12258 11340
refl 12694
law 12696
subst 12695 70 11340 11460 12697
= 1 12258
spec 11435 5 11465
subst 12699 12694 12685 12700 12697
subst 12686 12694 12692 12698 12701
subst 12686 12692 12687 12693 12702
subst 12686 12687 11704 12691 12703
= 12664 1440
refl 83
law 12706
subst 12705 59 64 11428 12707
subst 12675 12685 11704 12704 12708
subst 12675 11704 10320 12684 12709
refl 12663
law 12711
subst 12674 83 10320 12710 12712
subst 12666 12667 1536 12673 12713
spec 10722 59 10725
subst 12662 12663 1536 12714 12715
gen 12716
gen 12717
gen 12718
gen 12719
mp 1541 12660 12720
intro 12721
spec 1523 1 2922
mp 1431 12723 2922
* 168 1
* 17 11337
s 12726
= 12725 12727
imp 12728 89
all 12729
imp 12730 89
s 59
* 6 12732
= 12733 1527
spec 12729 12732 2922
s 64
* 193 12736
* 1 1
* 1 12738
s 12739
= 12737 12740
subst 2949 5 193 2922 3216
* 6 5
s 12743
* 6160 12744
= 12745 1
+ 12738 12739
+ 12738 12747
+ 12738 12748
+ 1 12749
+ 1 12750
+ 1 12751
+ 51 12752
+ 51 12753
* 193 193
* 193 12755
s 12756
* 6 6
* 6 12758
s 12759
= 1 12760
= 12760 1
+ 12753 51
+ 1525 1526
+ 1525 12764
+ 1525 12765
+ 5 12766
+ 5 12767
+ 5 12768
+ 51 12769
+ 12770 51
= 12771 1
+ 12752 51
+ 51 12773
+ 12769 51
+ 51 12775
= 12776 216
= 12775 1
+ 51 12751
+ 1 12779
spec 10850 12751 10852
+ 12751 51
+ 1 12782
+ 12768 51
+ 5 12784
= 12785 8
= 12784 1
+ 51 12750
+ 1 12788
spec 10850 12750 10852
+ 12750 51
+ 1 12791
+ 12767 51
+ 5 12793
= 12794 8
= 12793 1
+ 51 12749
+ 1 12797
spec 10850 12749 10852
+ 12749 51
+ 1 12800
+ 12766 51
+ 5 12802
= 12803 8
= 12802 1
+ 51 12748
+ 12738 12806
+ 1525 216
+ 1525 1
+ 51 12809
= 12808 12810
+ 11337 8
+ 11337 1
+ 5 12813
= 12812 12814
all 12815
spec 34 12738 2922
spec 12816 51 12817
spec 12811 12748 12818
+ 12748 51
+ 12738 12820
+ 12765 51
+ 1525 12822
= 12823 12809
= 12822 1
+ 51 12747
+ 12738 12826
spec 12811 12747 12818
+ 12747 51
+ 12738 12829
+ 12764 51
+ 1525 12831
= 12832 12809
= 12831 1
+ 51 12739
+ 12738 12835
spec 12811 12739 12818
+ 12739 51
+ 12738 12838
+ 1526 51
+ 1525 12840
= 12841 12809
+ 1526 1
+ 1 1526
= 12843 12844
spec 15 12739 2922
spec 12845 51 12846
refl 12839
law 12848
subst 12842 12838 12835 12847 12849
+ 12764 1
+ 1525 12843
= 12851 12852
+ 11337 5
+ 12854 1
= 12855 12812
all 12856
spec 23 12738 2922
spec 12857 12739 12858
spec 12853 51 12859
subst 12834 12839 12836 12850 12860
subst 12834 12836 12826 12837 12861
refl 12830
law 12863
subst 12833 12829 12826 12862 12864
+ 12765 1
+ 1525 12851
= 12866 12867
spec 12857 12747 12858
spec 12868 51 12869
subst 12825 12830 12827 12865 12870
subst 12825 12827 12806 12828 12871
refl 12821
law 12873
subst 12824 12820 12806 12872 12874
+ 12766 1
+ 1525 12866
= 12876 12877
spec 12857 12748 12858
spec 12878 51 12879
subst 12805 12821 12807 12875 12880
subst 12805 12807 12797 12819 12881
refl 12801
law 12883
subst 12804 12800 12797 12882 12884
+ 12767 1
+ 5 12876
= 12886 12887
spec 22 12749 9306
spec 12888 51 12889
subst 12796 12801 12798 12885 12890
subst 12796 12798 12788 12799 12891
refl 12792
law 12893
subst 12795 12791 12788 12892 12894
+ 12768 1
+ 5 12886
= 12896 12897
spec 22 12750 9306
spec 12898 51 12899
subst 12787 12792 12789 12895 12900
subst 12787 12789 12779 12790 12901
refl 12783
law 12903
subst 12786 12782 12779 12902 12904
+ 12769 1
+ 5 12896
= 12906 12907
spec 22 12751 9306
spec 12908 51 12909
subst 12778 12783 12780 12905 12910
subst 12778 12780 12753 12781 12911
refl 12774
law 12913
subst 12777 12773 12753 12912 12914
+ 12770 1
+ 51 12906
= 12916 12917
spec 3533 12752 3534
spec 12918 51 12919
subst 12772 12774 12754 12915 12920
s 12753
= 1 12771
+ 12753 0
s 12924
+ 12770 0
s 12926
= 12927 193
add0 12753
law 12929
refl 12925
law 12931
subst 12928 12924 12753 12930 12932
addS 12753 0
law 12934
subst 12772 12925 12922 12933 12935
refl 12763
law 12937
subst 12923 12763 12922 12936 12938
= 12760 193
= 12759 1
+ 1 12738
+ 1 12942
+ 51 12943
* 216 12944
+ 5 1525
+ 5 12946
+ 51 12947
* 3529 12948
= 12949 1
+ 1 12748
+ 12944 12951
+ 5 12765
+ 12948 12953
= 12954 1
+ 12943 12951
+ 51 12956
+ 12947 12953
+ 51 12958
= 12959 216
= 12958 1
+ 12942 12951
+ 1 12962
+ 12946 12953
+ 5 12964
= 12965 8
= 12964 1
+ 12738 12951
+ 1 12968
+ 1525 12953
+ 5 12970
= 12971 8
+ 1525 8
+ 5 12809
= 12973 12974
spec 12816 1 12817
spec 12975 12748 12976
refl 12969
law 12978
subst 12972 12968 12750 12977 12979
+ 12946 1
= 12981 12974
spec 22 12738 9306
spec 12982 12951 12983
subst 12967 12969 12751 12980 12984
refl 12963
law 12986
subst 12966 12962 12751 12985 12987
+ 12947 1
+ 5 12981
= 12989 12990
spec 22 12942 9306
spec 12991 12951 12992
subst 12961 12963 12752 12988 12993
refl 12957
law 12995
subst 12960 12956 12752 12994 12996
+ 12948 1
+ 51 12989
= 12998 12999
spec 3533 12943 3534
spec 13000 12951 13001
subst 12955 12957 12753 12997 13002
* 51 12944
* 1 12944
+ 13004 13005
* 51 12948
* 5 12948
+ 13007 13008
= 13009 1
+ 12944 13005
+ 12948 13008
= 13012 12998
= 13008 1
* 1 12943
+ 52 13015
* 5 12947
+ 4838 13017
= 13018 1
+ 1 13015
+ 5 13017
= 13021 8
= 13017 1
* 1 12942
+ 12738 13024
* 5 12946
+ 1525 13026
= 13027 12809
* 5 8
+ 1525 59
= 13029 13030
spec 73 1 9410
spec 13031 12738 13032
refl 13025
law 13034
subst 13028 13024 12747 13033 13035
spec 13031 12942 13032
subst 13023 13025 12748 13036 13037
refl 13020
law 13039
subst 13022 13015 12748 13038 13040
+ 1 13017
= 13018 13042
refl 13016
law 13044
subst 13043 52 1 4841 13045
subst 13019 13020 12951 13041 13046
spec 9424 12943 9425
subst 13014 13016 12951 13047 13048
refl 13011
law 13050
subst 13013 13005 12951 13049 13051
+ 1 13008
= 13009 13053
= 13007 1
* 51 12943
+ 11508 13056
* 51 12947
+ 11508 13058
= 13059 1
+ 51 13056
+ 51 13058
= 13062 216
= 13058 1
* 51 12942
+ 55 13065
* 51 12946
+ 217 13067
= 13068 1
+ 1 13065
+ 5 13067
= 13071 8
= 13067 1
* 51 12738
+ 55 13074
* 51 1525
+ 217 13076
= 13077 1
+ 1 13074
+ 5 13076
= 13080 8
spec 56 12738 2922
refl 13079
law 13083
subst 13081 13074 12738 13082 13084
+ 1 13076
= 13077 13086
refl 13075
law 13088
subst 13087 55 1 5149 13089
subst 13078 13079 12942 13085 13090
spec 10819 1 10820
spec 10818 12738 13092
subst 13073 13075 12942 13091 13093
refl 13070
law 13095
subst 13072 13065 12942 13094 13096
+ 1 13067
= 13068 13098
refl 13066
law 13100
subst 13099 55 1 5149 13101
subst 13069 13070 12943 13097 13102
spec 10818 12942 13092
subst 13064 13066 12943 13103 13104
refl 13061
law 13106
subst 13063 13056 12943 13105 13107
+ 1 13058
= 13059 13109
refl 13057
law 13111
subst 13110 11508 51 11523 13112
subst 13060 13061 12944 13108 13113
spec 11530 12943 11531
subst 13055 13057 12944 13114 13115
refl 13006
law 13117
subst 13054 13004 12944 13116 13118
subst 13010 13011 12952 13052 13119
spec 9524 1 9525
spec 9523 12944 13121
subst 12950 13006 12952 13120 13122
subst 12950 12952 12753 13003 13123
* 216 12755
* 3529 12758
= 13126 9521
= 12758 1
* 216 216
* 3529 3529
= 13130 1
+ 216 12942
spec 3532 12942 11968
* 1 216
+ 11528 13134
* 51 3529
* 5 3529
+ 13136 13137
= 13138 1
+ 216 13134
+ 3529 13137
= 13141 3530
= 13137 1
+ 52 12738
+ 4838 1525
+ 1 1525
= 13145 13146
refl 13144
law 13148
subst 13147 52 1 4841 13149
spec 9424 1 9425
subst 13143 13144 12942 13150 13151
refl 13140
law 13153
subst 13142 13134 12942 13152 13154
+ 1 13137
= 13138 13156
= 13136 1
+ 11508 217
= 13159 1
+ 51 55
+ 51 217
= 13162 216
refl 13161
law 13164
subst 13163 55 1 5149 13165
+ 1 217
= 13159 13167
refl 11529
law 13169
subst 13168 11508 51 11523 13170
subst 13160 13161 216 13166 13171
spec 11530 1 11531
subst 13158 11529 216 13172 13173
refl 13135
law 13175
subst 13157 11528 216 13174 13176
subst 13139 13140 13132 13155 13177
spec 9523 216 13121
subst 13131 13135 13132 13178 13179
subst 13131 13132 12944 13133 13180
* 216 193
* 3529 6
= 13183 9521
refl 13182
law 13185
subst 13184 193 216 11990 13186
* 1 6
= 12758 13188
refl 12755
law 13190
subst 13189 193 216 11990 13191
subst 13128 13182 13129 13187 13192
subst 13128 13129 12944 13181 13193
refl 13125
law 13195
subst 13127 12755 12944 13194 13196
* 1 12758
= 12759 13198
refl 12756
law 13200
subst 13199 193 216 11990 13201
subst 12941 13125 12945 13197 13202
subst 12941 12945 12753 13124 13203
refl 12757
law 13205
subst 12940 12756 12753 13204 13206
subst 12762 12922 12763 12939 13207
subst 12762 12763 12754 12921 13208
subst 12761 12757 12754 13209 13206
+ 51 12942
* 3527 13211
+ 51 3529
+ 51 12946
* 13213 13214
= 13215 1
+ 1 12951
+ 51 13217
+ 13211 13218
+ 5 12953
+ 51 13220
+ 13214 13221
= 13222 1
+ 12942 13218
+ 51 13224
+ 12946 13221
+ 51 13226
= 13227 216
= 13226 1
+ 12738 13218
+ 1 13230
+ 1525 13221
+ 5 13232
= 13233 8
= 13232 1
+ 12738 13217
+ 51 13236
+ 1525 13220
+ 51 13238
= 13239 216
= 13238 1
spec 12975 12951 12976
subst 13241 12969 12751 12980 13242
refl 13237
law 13244
subst 13240 13236 12751 13243 13245
spec 12811 13217 12818
subst 13235 13237 12779 13246 13247
refl 13231
law 13249
subst 13234 13230 12779 13248 13250
spec 12982 13218 12983
subst 13229 13231 12780 13251 13252
subst 13229 12780 12753 12781 13253
refl 13225
law 13255
subst 13228 13224 12753 13254 13256
+ 13214 1
+ 51 12981
= 13258 13259
spec 3533 12942 3534
spec 13260 13218 13261
subst 13223 13225 12754 13257 13262
* 51 13211
* 216 13211
+ 13264 13265
* 51 13214
* 3529 13214
+ 13267 13268
= 13269 1
+ 13211 13265
+ 13214 13268
= 13272 13258
= 13268 1
+ 1 12747
+ 13211 13275
+ 5 12764
+ 13214 13277
= 13278 1
+ 12942 13275
+ 51 13280
+ 12946 13277
+ 51 13282
= 13283 216
= 13282 1
+ 12738 13275
+ 1 13286
+ 1525 13277
+ 5 13288
= 13289 8
spec 12975 12747 12976
refl 13287
law 13292
subst 13290 13286 12951 13291 13293
spec 12982 13275 12983
subst 13285 13287 13217 13294 13295
refl 13281
law 13297
subst 13284 13280 13217 13296 13298
spec 13260 13275 13261
subst 13279 13281 13218 13299 13300
* 1 13211
+ 13264 13302
* 5 13214
+ 13267 13304
= 13305 1
+ 13211 13302
+ 13214 13304
= 13308 13258
= 13304 1
+ 52 13024
+ 4838 13026
= 13312 1
+ 1 13024
+ 5 13026
= 13315 8
refl 13314
law 13317
subst 13316 13024 12747 13033 13318
+ 1 13026
= 13312 13320
refl 13311
law 13322
subst 13321 52 1 4841 13323
subst 13313 13314 13275 13319 13324
spec 9424 12942 9425
subst 13310 13311 13275 13325 13326
refl 13307
law 13328
subst 13309 13302 13275 13327 13329
+ 1 13304
= 13305 13331
= 13267 1
+ 11508 13065
+ 11508 13067
= 13335 1
+ 51 13065
+ 51 13067
= 13338 216
refl 13337
law 13340
subst 13339 13065 12942 13094 13341
= 13335 13098
refl 13334
law 13344
subst 13343 11508 51 11523 13345
subst 13336 13337 13211 13342 13346
spec 11530 12942 11531
subst 13333 13334 13211 13347 13348
refl 13303
law 13350
subst 13332 13264 13211 13349 13351
subst 13306 13307 13276 13330 13352
spec 9523 13211 13121
subst 13274 13303 13276 13353 13354
subst 13274 13276 13218 13301 13355
refl 13271
law 13357
subst 13273 13265 13218 13356 13358
+ 1 13268
= 13269 13360
refl 13266
law 13362
subst 13361 13264 13211 13349 13363
subst 13270 13271 13219 13359 13364
* 13213 1
+ 55 9521
= 13366 13367
spec 9524 216 9525
spec 13368 13211 13369
subst 13216 13266 13219 13365 13370
subst 13216 13219 12754 13263 13371
* 193 1
s 13373
* 3527 13374
* 13213 12744
= 13376 13366
= 12744 1
+ 12942 51
+ 12946 51
= 13380 1
+ 51 12738
+ 1 13382
spec 10850 12738 10852
+ 12738 51
+ 1 13385
+ 1525 51
+ 5 13387
= 13388 8
= 12809 13146
spec 15 12738 2922
spec 13390 51 13391
refl 13386
law 13393
subst 13389 13385 13382 13392 13394
spec 12982 51 12983
subst 13381 13386 13383 13395 13396
subst 13381 13383 13211 13384 13397
s 12942
= 1 13380
+ 12942 0
s 13401
+ 12946 0
s 13403
= 13404 193
add0 12942
law 13406
refl 13402
law 13408
subst 13405 13401 12942 13407 13409
addS 12942 0
law 13411
subst 13381 13402 13399 13410 13412
refl 13379
law 13414
subst 13400 13379 13399 13413 13415
= 12744 193
= 12743 1
* 216 1
* 3529 5
= 13420 1
+ 55 12738
+ 217 1525
= 13423 13146
refl 13422
law 13425
subst 13424 55 1 5149 13426
spec 9523 1 13121
subst 13421 13422 12942 13427 13428
= 12743 64
refl 13373
law 13431
subst 13430 193 216 11990 13432
subst 13418 13419 12942 13429 13433
refl 13374
law 13435
subst 13417 13373 12942 13434 13436
subst 13378 13399 13379 13416 13437
subst 13378 13379 13211 13398 13438
refl 13375
law 13440
subst 13377 13374 13211 13439 13441
* 1 12744
= 12745 13443
s 193
= 6160 1
+ 216 51
+ 3529 51
= 13448 1
+ 51 3577
+ 51 11944
= 13451 216
refl 13450
law 13453
subst 13452 3577 216 11973 13454
spec 3532 51 11968
subst 13449 13450 3527 13455 13456
s 216
= 1 13448
+ 216 0
s 13460
+ 3529 0
s 13462
= 13463 193
add0 216
law 13465
refl 13461
law 13467
subst 13464 13460 216 13466 13468
addS 216 0
law 13470
subst 13449 13461 13458 13469 13471
refl 13447
law 13473
subst 13459 13447 13458 13472 13474
= 6160 193
refl 13445
law 13477
subst 13476 193 216 11990 13478
subst 13446 13458 13447 13475 13479
subst 13446 13447 3527 13457 13480
* 13445 13374
refl 13482
law 13483
subst 13444 13445 3527 13481 13484
subst 12746 13375 13212 13442 13485
subst 12746 13212 12754 13372 13486
subst 12746 12754 12757 13210 13487
subst 12741 193 5 12742 13488
mp 12734 12735 13489
intro 13490
mp 12731 2922 13491
intro 13492
gen 13493
mp 196 12724 13494
intro 13495
dne 13496
intro 13497
gen 13498
mp 1533 12722 13499
intro 13500
spec 198 1 2922
= 0 1
imp 13503 89
imp 1431 13504
spec 189 0 2922
spec 13505 1 13506
mp 1431 13507 2922
subst 3220 1 0 2922 4261
mp 13503 13508 13509
intro 13510
mp 192 13502 13511
intro 13512
gen 13513
mp 1524 13501 13514
intro 13515
imp 1511 89
all 13517
= 7906 17
imp 13519 89
all 13520
imp 13521 89
imp 13522 89
imp 1781 13523
imp 13524 89
imp 13525 89
all 13526
imp 13527 89
* 193 5
spec 1501 13529 2922
spec 13528 17 13530
imp 1789 89
all 13532
imp 13533 89
spec 13532 1 2922
imp 7913 1789
* 1566 1
+ 13537 5
= 13538 436
imp 13539 89
all 13540
imp 13541 89
imp 13542 89
imp 5591 13543
imp 13544 89
imp 13545 5600
all 13546
= 1504 564
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
imp 330 13552
imp 13553 89
= 564 332
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
imp 330 13559
imp 13560 89
imp 13554 13561
all 13562
all 13563
spec 1515 112 2922
spec 13564 17 13565
spec 13547 5 13566
spec 13536 1 13567
mp 1511 13568 2922
mp 339 13535 13569
intro 13570
mp 13534 2922 13571
intro 13572
gen 13573
mp 13518 13531 13574
intro 13575
dne 13576
gen 13577
gen 13578
gen 13579
mp 1522 13516 13580
intro 13581
mp 1510 2922 8052
intro 13583
dne 13584
mp 330 2922 13585
mp 1508 2922 2922
intro 13587
intro 13588
mp 1510 2922 13589
intro 13590
dne 13591
spec 266 1 2922
= 251 1
= 1 8065
subst 13595 1504 127 2922 8076
subst 13594 1504 332 8077 13596
mp 333 13593 13597
intro 13598
mp 268 2922 13599
intro 13600
gen 13601
mp 1507 13592 13602
intro 13603
dne 13604
mp 336 13586 13605
intro 13606
intro 13607
gen 13608
gen 13609
gen 13610
gen 13611
mp 1516 13582 13612
intro 13613
= 1490 168
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 1488 13619
imp 13620 89
imp 13621 89
all 13622
imp 13623 89
imp 1500 13624
all 13625
= 7 168
imp 13627 89
all 13628
imp 13629 89
+ 12725 5
= 13631 0
imp 13632 89
all 13633
imp 13634 89
imp 13635 89
imp 13630 13636
imp 13637 89
imp 13638 89
all 13639
imp 13640 89
ind 1500
+ 58 0
= 13643 0
imp 13644 89
all 13645
imp 13646 89
imp 13647 89
imp 1422 13648
imp 13649 89
spec 13639 0 2922
mp 1422 2922 11913
* 193 0
+ 13653 0
= 13654 0
spec 13645 0 2922
* 6 0
+ 13657 0
= 13658 1
mul0 193
law 13660
add0 13653
law 13662
subst 13659 13653 0 13661 13663
mp 13655 13656 13664
intro 13665
mp 13647 13652 13666
intro 13667
mp 13650 13651 13668
intro 13669
mp 13641 13642 13670
+ 1736 5
= 13672 232
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
imp 11015 13677
imp 13678 89
imp 13679 89
all 13680
imp 13681 89
mp 1494 2922 2922
intro 13683
intro 13684
mp 1496 2922 13685
intro 13686
dne 13687
+ 8117 5
= 13689 234
imp 13690 89
all 13691
imp 13692 89
imp 13693 89
imp 256 13694
imp 13695 89
imp 13696 89
all 13697
imp 13698 89
= 6 232
imp 13700 89
= 5858 234
imp 13702 89
all 13703
imp 13704 89
+ 1736 168
= 13706 232
imp 13707 89
all 13708
imp 13709 89
imp 13710 89
imp 13705 13711
imp 13712 89
spec 13697 6 2922
imp 11943 89
= 5863 5
imp 13716 89
all 13717
imp 13718 89
imp 13715 13719
imp 5905 13720
spec 210 6 2922
spec 13721 232 13722
mp 7226 13723 2922
mp 13701 13724 2922
mp 13705 2922 13725
+ 1489 6
= 13727 168
spec 13708 1 2922
+ 1733 168
= 13730 1
s 1490
s 8099
= 13733 193
refl 13732
law 13735
subst 13734 1490 17 2922 13736
addS 1489 5
law 13738
subst 13731 13732 168 13737 13739
mp 13728 13729 13740
intro 13741
mp 13710 13726 13742
intro 13743
mp 13713 13714 13744
intro 13745
mp 13699 2922 13746
intro 13747
+ 1736 0
= 13749 232
imp 13750 89
all 13751
imp 13752 89
imp 13753 89
imp 8872 13754
imp 13755 89
spec 13697 0 2922
spec 1422 112 2922
mp 8872 2922 13758
* 232 193
+ 13760 0
= 13761 168
spec 13751 193 2922
+ 8545 0
= 13764 1
+ 1489 232
= 8386 1
+ 64 1
+ 64 168
= 13768 13769
= 1 234
= 1 168
refl 6
law 13773
subst 13772 6 232 2922 13774
refl 232
law 13776
subst 13771 232 6 13775 13777
+ 58 6
refl 13779
law 13780
subst 13770 6 232 13778 13781
subst 13767 13727 168 13740 13782
mulS 232 1
law 13784
add0 13760
law 13786
subst 13765 13760 13766 13785 13787
subst 13765 13766 168 13783 13788
mp 13762 13763 13789
intro 13790
mp 13753 13759 13791
intro 13792
mp 13756 13757 13793
intro 13794
mp 13699 2922 13795
intro 13796
mp 13701 13748 13797
intro 13798
dne 13799
mp 13699 2922 13800
intro 13801
gen 13802
mp 1493 13688 13803
intro 13804
dne 13805
intro 13806
mp 1496 2922 8275
intro 13808
dne 13809
mp 1488 13807 13810
mp 13682 2922 13811
intro 13812
gen 13813
mp 1499 2922 13814
intro 13815
dne 13816
intro 13817
gen 13818
mp 13626 13671 13819
gen 13820
mp 1502 13614 13821
intro 13822
= 8 232
imp 13824 89
all 13825
imp 13826 89
imp 13827 1470
imp 1431 13828
all 13829
imp 13830 1474
imp 13831 89
imp 13832 89
imp 1431 13833
imp 13834 89
imp 13835 89
all 13836
imp 13837 89
imp 1482 13838
all 13839
imp 1320 89
all 13841
imp 13842 89
imp 13843 1470
imp 1431 13844
all 13845
imp 13846 200
imp 13847 89
imp 13848 89
imp 1431 13849
imp 13850 89
imp 13851 89
all 13852
imp 13853 89
ind 1482
= 59 168
imp 13856 89
all 13857
imp 13858 89
imp 13843 13859
imp 1431 13860
all 13861
imp 102 89
imp 13862 13863
imp 13864 89
imp 13865 89
imp 1422 13866
imp 13867 89
spec 13852 193 2922
imp 4070 89
all 13870
imp 13871 89
spec 181 0 2922
imp 108 1431
imp 1427 13874
all 13875
spec 125 51 2922
spec 13876 1 13877
spec 13875 0 13878
mp 1431 13879 2922
mp 13843 13880 2922
mp 13872 13873 13881
intro 13882
dne 13883
intro 13884
intro 13885
gen 13886
mp 13862 2922 13887
mp 102 13888 7888
intro 13889
mp 13865 13652 13890
intro 13891
mp 13868 13869 13892
intro 13893
mp 13854 13855 13894
= 8 234
imp 13896 89
all 13897
imp 13898 89
imp 13899 1470
imp 1431 13900
all 13901
imp 1800 89
imp 13902 13903
imp 13904 89
imp 13905 89
imp 1431 13906
imp 13907 89
imp 13908 89
all 13909
imp 13910 89
* 5 168
= 216 13912
imp 13913 89
all 13914
imp 13915 89
* 17 232
= 59 13917
imp 13918 89
all 13919
imp 13920 89
imp 13827 13921
imp 1431 13922
all 13923
= 113 13912
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
imp 13924 13929
imp 13930 89
imp 13931 89
imp 13916 13932
imp 13933 89
spec 13909 13188 2922
= 216 168
imp 13936 89
all 13937
imp 13938 89
spec 1438 1 2922
spec 1437 6 13940
mp 1431 13941 2922
spec 1422 5 2922
mp 13939 13942 13943
mp 13916 2922 13944
imp 13772 89
= 70 112
imp 13947 89
all 13948
imp 13949 89
= 70 148
imp 13951 89
all 13952
imp 13953 89
imp 13950 13954
spec 1451 1 2922
spec 1450 5 13956
spec 13955 168 13957
imp 1549 1601
imp 1431 13959
spec 13960 1 2922
mp 1431 13961 2922
spec 1453 17 11221
spec 209 168 8651
mp 13827 13964 2922
mp 13946 13965 2922
mp 1488 13963 13966
mp 1466 13962 13967
mp 1470 13958 13968
mp 13921 2922 13969
intro 13970
= 64 13912
spec 13919 5 2922
= 11340 13917
subst 3220 1 168 2922 4261
* 1 232
= 1489 13976
spec 66 168 2922
spec 13977 5 13978
subst 13974 168 1 13975 13979
mp 13972 13973 13980
intro 13981
mp 13921 2922 13982
intro 13983
mp 13946 13971 13984
intro 13985
dne 13986
intro 13987
intro 13988
gen 13989
mp 13924 2922 13990
= 8 13912
imp 13992 89
all 13993
imp 13994 89
spec 7012 1 7013
spec 8818 13188 13996
mp 121 13997 2922
spec 1461 1 2922
spec 1460 6 13999
mp 13939 14000 13943
mp 13995 13998 14001
mp 13928 13991 14002
intro 14003
mp 13931 13945 14004
intro 14005
mp 13934 13935 14006
intro 14007
intro 14008
mp 121 2922 2922
intro 14010
intro 14011
mp 1475 2922 14012
intro 14013
dne 14014
mp 121 14009 14015
intro 14016
mp 1473 2922 2922
intro 14018
intro 14019
mp 1475 2922 14020
intro 14021
dne 14022
mp 1473 14017 14023
intro 14024
mp 1476 2922 2922
intro 14026
intro 14027
mp 1478 2922 14028
intro 14029
dne 14030
mp 1476 14025 14031
intro 14032
mp 1478 2922 7187
intro 14034
dne 14035
mp 1431 14033 14036
intro 14037
mp 1479 14038 2922
mp 13911 2922 14039
intro 14040
gen 14041
mp 1481 2922 14042
intro 14043
dne 14044
intro 14045
gen 14046
mp 13840 13895 14047
gen 14048
mp 1484 13823 14049
intro 14050
+ 9359 1
= 14052 69
imp 14053 89
all 14054
imp 14055 89
= 25 9359
imp 14057 89
all 14058
imp 14059 89
= 113 10204
imp 14061 89
all 14062
imp 14063 89
+ 10204 1
= 14065 5
imp 14066 89
all 14067
imp 14068 89
imp 14069 121
imp 14064 14070
spec 8819 4838 8820
spec 14071 59 14072
= 5 4838
spec 8658 4838 8659
= 1 9359
refl 4838
law 14077
subst 14076 4838 5 9382 14078
mp 14074 14075 14079
mp 14060 14073 14080
= 14065 148
imp 14082 89
all 14083
imp 14084 89
imp 1431 14085
imp 4461 14086
= 147 10215
imp 14088 89
all 14089
imp 14090 89
imp 108 14091
imp 4538 14092
all 14093
= 297 112
imp 14095 89
all 14096
imp 14097 89
* 251 17
+ 14099 1
= 14100 148
imp 14101 89
all 14102
imp 14103 89
imp 108 14104
imp 14098 14105
all 14106
all 14107
spec 157 5 2922
spec 14108 5 14109
spec 14094 51 14110
spec 14087 1 14111
mp 4338 14112 7220
mp 1431 14113 2922
mp 14056 14081 14114
intro 14115
gen 14116
gen 14117
mp 1462 14051 14118
intro 14119
+ 11946 1
= 14121 11944
imp 14122 89
all 14123
imp 14124 89
= 10083 18
imp 14126 89
all 14127
imp 14128 89
imp 14129 8816
all 14130
spec 166 5 2922
spec 14131 1 14132
spec 164 51 14133
= 169 11944
imp 14135 89
all 14136
imp 14137 89
= 14121 168
imp 14139 89
all 14140
imp 14141 89
+ 10367 1
= 14143 232
imp 14144 89
all 14145
imp 14146 89
= 14143 5
imp 14148 89
all 14149
imp 14150 89
imp 5905 14151
imp 14147 14152
+ 9533 1
= 14154 17
imp 14155 89
all 14156
imp 14157 89
= 14154 5
imp 14159 89
all 14160
imp 14161 89
imp 108 14162
imp 14158 14163
all 14164
spec 125 11944 2922
spec 14165 6 14166
spec 14153 3577 14167
= 11944 6
imp 11948 14151
spec 110 11944 2922
spec 14170 6 14171
subst 13772 6 3529 11961 13774
subst 11948 3529 6 14173 11945
mp 14169 14172 14174
mp 14142 14168 14175
= 7 11944
imp 14177 89
all 14178
imp 14179 89
= 233 168
imp 14181 89
all 14182
imp 14183 89
imp 186 5905
imp 14184 14185
spec 7269 193 7270
spec 14186 3577 14187
mp 173 14188 2922
= 193 3577
imp 11971 186
spec 110 193 2922
spec 14191 3577 14192
subst 11974 3577 216 11973 11988
subst 11971 216 3577 14194 11990
mp 14190 14193 14195
mp 14180 14189 14196
mp 14138 14176 14197
mp 14125 14134 14198
intro 14199
gen 14200
gen 14201
mp 1455 14120 14202
intro 14203
= 9863 1534
imp 14205 89
all 14206
imp 14207 89
* 112 64
= 14209 69
spec 14206 64 2922
* 127 10015
= 14212 1
* 1440 5
* 10215 17
= 14215 11340
refl 14214
law 14217
subst 14216 1440 17 2922 14218
= 1 14215
spec 10723 1 10724
spec 10250 5 14221
subst 14220 14214 14209 14222 14218
subst 14213 14214 69 14219 14223
mp 14210 14211 14224
intro 14225
mp 14208 2922 14226
intro 14227
gen 14228
mp 1443 2922 14229
intro 14230
dne 14231
intro 14232
gen 14233
gen 14234
gen 14235
mp 1452 14204 14236
intro 14237
+ 11508 1
= 14239 69
imp 14240 89
all 14241
imp 14242 89
= 216 11508
imp 14244 89
all 14245
imp 14246 89
= 14239 5
imp 14248 89
all 14249
imp 14250 89
imp 14251 1431
imp 14247 14252
spec 13876 11508 13877
spec 14253 59 14254
= 51 11508
= 51 1
imp 14257 1431
spec 110 51 2922
spec 14258 11508 14259
= 1 11508
refl 11508
law 14262
subst 14261 11508 51 11523 14263
mp 14256 14260 14264
mp 14247 14255 14265
= 14239 148
imp 14267 89
all 14268
imp 14269 89
imp 1431 14270
imp 1663 14271
= 8883 10215
imp 14273 89
all 14274
imp 14275 89
imp 108 14276
imp 1545 14277
all 14278
spec 8898 5 8899
spec 14279 51 14280
spec 14272 1 14281
mp 1427 14282 2922
mp 1431 14283 2922
mp 14243 14266 14284
intro 14285
intro 14286
gen 14287
gen 14288
mp 1439 14238 14289
intro 14290
imp 97 1422
spec 175 0 2922
spec 14292 1 14293
mp 97 14294 10997
gen 14295
mp 1423 14291 14296
intro 14297
= 51 312
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
imp 311 14303
imp 14304 89
= 51 332
imp 14306 89
all 14307
imp 14308 89
imp 14309 89
imp 330 14310
imp 14311 89
= 51 351
imp 14313 89
all 14314
imp 14315 89
imp 14316 89
imp 349 14317
imp 14318 89
imp 14312 14319
imp 1403 14320
all 14321
all 14322
imp 14305 89
imp 14323 14324
imp 14325 89
imp 14326 89
imp 14305 14327
imp 14328 89
imp 14329 89
all 14330
imp 14331 89
spec 1416 51 2922
s 11508
= 307 14334
imp 14335 89
all 14336
imp 14337 89
* 1 14334
+ 14339 51
= 51 14340
imp 14341 89
all 14342
imp 14343 89
imp 14344 89
imp 14338 14345
imp 14346 89
* 168 51
s 14348
= 7 14349
imp 14350 89
all 14351
imp 14352 89
* 1 14349
+ 14354 5
= 51 14355
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
imp 14353 14360
imp 14361 89
* 343 51
s 14363
= 342 14364
imp 14365 89
all 14366
imp 14367 89
* 1 14364
+ 14369 340
= 51 14370
imp 14371 89
all 14372
imp 14373 89
imp 14374 89
imp 14368 14375
imp 14376 89
imp 14362 14377
imp 1403 14378
all 14379
all 14380
imp 14347 89
imp 14381 14382
imp 14383 89
imp 14384 89
imp 14347 14385
imp 14386 89
spec 14330 51 2922
+ 306 0
= 14389 14334
spec 14336 0 2922
= 14389 1
= 1 14334
= 14334 1
= 14334 193
refl 14334
law 14396
subst 14395 11508 51 11523 14397
subst 14394 306 3521 3570 14398
subst 14393 14334 3521 14399 14397
= 14389 11976
refl 14389
law 14402
subst 14401 306 3521 3570 14403
subst 14392 3540 3521 3544 14404
subst 14392 3521 14334 14400 14405
mp 14390 14391 14406
intro 14407
mp 14338 2922 14408
* 0 14334
+ 14410 51
= 51 14411
spec 14342 0 2922
= 1 14411
= 14411 1
+ 0 51
spec 3 51 2922
= 14411 3577
= 14410 1
* 0 3521
spec 49 3521 2922
= 14410 48
refl 14410
law 14423
subst 14422 14334 3521 14399 14424
subst 14419 14420 0 14421 14425
refl 14411
law 14427
subst 14418 14410 0 14426 14428
subst 14415 14416 51 14417 14429
subst 14414 14411 51 14430 14428
mp 14412 14413 14431
intro 14432
mp 14344 14409 14433
intro 14434
mp 14347 2922 14435
mp 14381 2922 7282
mp 14347 14437 14435
intro 14438
mp 14384 14436 14439
intro 14440
mp 14387 14388 14441
intro 14442
mp 14332 14333 14443
intro 14444
mp 1418 14298 14445
intro 14446
intro 2922
mp 1399 14447 14448
intro 14449
mp 1143 14450 14448
intro 14451
mp 1010 14452 14448
intro 14453
mp 844 14454 14448
intro 14455
spec 7269 1 7270
spec 10991 5 14457
spec 6141 1 6142
mp 108 14459 2922
mp 187 14460 2922
mp 186 14458 14461
mp 204 14462 2922
mp 4333 7256 14463
intro 14464
dne 14465
intro 14466
intro 14467
gen 14468
gen 14469
mp 215 14456 14470
intro 14471
mp 192 13502 2922
spec 1145 1 2922
+ 234 5
= 14475 1
= 1 133
refl 135
law 14478
subst 14477 135 17 2922 14479
subst 9174 17 135 14480 9181
= 14475 128
+ 51 7019
+ 112 193
+ 127 6
= 1 14485
= 14485 1
+ 112 216
+ 127 3529
= 14489 1
+ 51 113
+ 51 6835
= 14492 216
spec 9757 1 9758
refl 14491
law 14495
subst 14493 113 7019 14494 14496
+ 127 216
+ 51 128
= 14498 14499
spec 9769 51 9770
spec 14500 1 14501
subst 14490 14491 14483 14497 14502
= 14485 128
refl 14484
law 14505
subst 14504 193 216 11990 14506
subst 14487 14488 14483 14503 14507
subst 14486 14484 14483 14508 14506
+ 3653 1
+ 4072 5
= 14511 1
+ 4072 1
= 14513 14499
spec 3533 112 3534
spec 14514 1 14515
subst 14512 14491 14483 14497 14516
= 14475 13
refl 233
law 14519
subst 14518 232 3653 10384 14520
subst 14476 14510 14483 14517 14521
subst 14476 14483 14484 14509 14522
subst 14482 193 5 12742 14523
subst 14476 135 17 14481 14524
mp 10986 14474 14525
intro 14526
mp 1147 2922 14527
intro 14528
gen 14529
mp 196 14473 14530
intro 14531
dne 14532
mp 10989 2922 14533
intro 14534
= 112 113
= 1 4492
refl 4392
law 14538
subst 14537 4392 17 12359 14539
subst 14536 0 1 13509 14540
subst 2942 25 5 2922 14541
mp 37 2922 14542
intro 14543
dne 14544
mp 10989 2922 14545
intro 14546
mp 192 14535 14547
intro 14548
dne 14549
mp 10989 2922 14550
intro 14551
gen 14552
mp 107 2922 14553
intro 14554
dne 14555
intro 14556
intro 14557
gen 14558
gen 14559
mp 211 14472 14560
intro 14561
imp 186 89
= 8 168
imp 14564 89
all 14565
imp 14566 89
imp 14563 14567
all 14568
imp 206 14569
all 14570
imp 97 89
imp 14572 13843
all 14573
ind 206
mp 97 2922 10997
intro 14576
dne 14577
intro 14578
gen 14579
mp 14574 14575 14580
= 25 232
imp 14582 89
all 14583
imp 14584 89
spec 175 1 2922
spec 174 17 14586
imp 13903 1549
spec 14588 1 2922
= 400 6
imp 14590 89
all 14591
imp 14592 89
imp 1800 14593
spec 175 17 2922
spec 14594 1 14595
mp 121 14596 2922
subst 7266 193 5 12742 14597
mp 10989 2922 14598
intro 14599
mp 1474 14589 14600
mp 1466 14587 14601
subst 13899 193 5 12742 14602
mp 14585 2922 14603
intro 14604
gen 14605
mp 196 14473 14606
intro 14607
dne 14608
mp 14567 2922 14609
intro 14610
spec 97 6 2922
subst 13827 0 1 13509 14612
mp 14567 2922 14613
intro 14614
mp 192 14611 14615
intro 14616
dne 14617
intro 14618
gen 14619
intro 14620
gen 14621
mp 14571 14581 14622
mp 207 14562 14623
intro 14624
= 193 0
imp 14626 89
= 6 193
imp 14628 89
all 14629
imp 14630 89
imp 14627 14631
imp 198 14632
all 14633
= 0 0
imp 14635 89
= 0 193
imp 14637 89
all 14638
imp 14639 89
imp 14636 14640
ind 198
refl 0
law 14643
mp 14635 2922 14644
intro 14645
dne 14646
intro 14647
mp 14641 14642 14648
= 193 193
spec 14629 1 2922
refl 193
law 14652
mp 14650 14651 14653
intro 14654
intro 14655
intro 14656
gen 14657
mp 14634 14649 14658
mp 199 14625 14659
intro 14660
mp 186 14458 2922
spec 110 1 2922
spec 109 5 14663
subst 2949 5 1 2922 3216
mp 3220 14664 14665
mp 204 14662 14666
mp 4333 7256 14667
intro 14668
intro 14669
gen 14670
gen 14671
mp 190 14661 14672
intro 14673
nz 1
law 14675
+ 5 193
= 14677 4390
+ 1 6
= 14679 11976
= 6 0
imp 14680 14681
+ 1 168
= 14683 13
= 168 5
imp 14684 14685
all 14686
spec 46 193 2922
spec 14687 0 14688
spec 14682 5 14689
+ 17 6
= 14691 1
= 1 4392
refl 4390
law 14694
subst 14693 4390 5 4833 14695
subst 11927 5 4390 14696 2922
+ 17 3529
= 14698 1
+ 17 216
= 14700 11937
spec 9610 51 9611
spec 14701 1 14702
subst 14699 3531 11924 11935 14703
= 14691 25
refl 14677
law 14706
subst 14705 193 216 11990 14707
subst 14692 10849 11924 14704 14708
subst 14692 11924 7 11966 14709
subst 14692 7 4390 14697 14710
mp 14678 14690 14711
mp 14626 14676 14712
mp 89 2922 14713
intro 14714
gen 14715
mp 179 2922 14716
intro 14717
dne 14718
intro 14719
gen 14720
mp 182 14674 14721
intro 14722
spec 14182 1 2922
+ 232 5
= 14725 193
= 1 135
refl 25
law 14728
subst 14727 25 5 2922 14729
subst 2949 5 25 14730 3216
= 14725 1
+ 51 42
s 25
s 135
= 1 14735
= 14735 1
+ 42 51
+ 5 112
+ 14739 51
= 14740 1
+ 1 11928
spec 10850 17 10852
+ 1 11946
+ 5 10367
= 14745 8
refl 14744
law 14747
subst 14746 11946 11928 12354 14748
+ 14739 1
= 14750 9608
spec 22 17 9306
spec 14751 51 14752
subst 14741 14744 14742 14749 14753
subst 14741 14742 14733 14743 14754
s 42
= 1 14740
+ 42 0
s 14758
+ 14739 0
s 14760
= 14761 193
add0 42
law 14763
refl 14759
law 14765
subst 14762 14758 42 14764 14766
addS 42 0
law 14768
subst 14741 14759 14756 14767 14769
refl 14738
law 14771
subst 14757 14738 14756 14770 14772
= 14735 193
spec 7020 1 7021
refl 14734
law 14776
subst 14774 25 42 14775 14777
subst 14737 14756 14738 14773 14778
subst 14737 14738 14733 14755 14779
subst 14736 14734 14733 14780 14777
+ 3653 5
= 14782 1
+ 51 135
= 14784 216
refl 11937
law 14786
subst 14785 25 42 14775 14787
= 14510 14491
spec 3533 17 3534
spec 14789 1 14790
subst 14783 11937 14733 14788 14791
= 14725 13
refl 169
law 14794
subst 14793 168 11928 12369 14795
subst 14732 11936 14733 14792 14796
subst 14732 14733 14734 14781 14797
subst 14726 25 5 14731 14798
mp 170 14724 14799
intro 14800
mp 14184 2922 14801
intro 14802
gen 14803
mp 107 2922 14804
intro 14805
dne 14806
intro 14807
gen 14808
gen 14809
mp 176 14723 14810
intro 14811
spec 130 1 2922
+ 113 5
= 14814 18
= 10083 113
= 6835 112
imp 14816 14817
= 6704 8
= 6703 5
imp 14819 14820
all 14821
spec 40 113 2922
spec 14822 17 14823
spec 14818 5 14824
+ 6835 17
= 14826 1
+ 1 14739
+ 133 5
= 1 14829
= 14829 1
+ 17 127
+ 14832 5
= 14833 1
+ 5 7019
spec 32 112 9626
+ 17 6835
= 14837 25
refl 9608
law 14839
subst 14838 113 7019 14494 14840
+ 14832 1
+ 17 128
= 14842 14843
spec 9263 112 9264
spec 14844 1 14845
subst 14834 9608 14835 14841 14846
subst 14834 14835 14828 14836 14847
= 14829 13
spec 9757 5 9758
refl 159
law 14851
subst 14849 135 14739 14850 14852
subst 14831 14750 14828 14848 14853
subst 14830 159 14828 14854 14852
+ 7019 5
+ 5 127
+ 14857 17
= 14858 1
+ 1 135
+ 5 133
= 14861 8
refl 14860
law 14863
subst 14862 135 14739 14850 14864
+ 14857 1
= 14866 9778
spec 22 112 9306
spec 14867 5 14868
subst 14859 14860 14828 14865 14869
= 14826 42
refl 14814
law 14872
subst 14871 113 7019 14494 14873
subst 14827 14856 14828 14870 14874
subst 14827 14828 159 14855 14875
subst 14827 159 18 2922 14876
mp 14815 14825 14877
mp 114 14813 14878
intro 14879
mp 132 2922 14880
intro 14881
gen 14882
mp 162 2922 14883
intro 14884
dne 14885
intro 14886
gen 14887
gen 14888
gen 14889
mp 167 14812 14890
intro 14891
* 251 112
+ 14893 1
= 14894 146
imp 14895 89
all 14896
imp 14897 89
* 436 127
+ 14899 1
= 14900 14893
imp 14901 89
all 14902
imp 14903 89
+ 9991 9863
+ 14893 14905
= 14906 146
spec 14902 14905 2922
+ 10016 64
+ 14899 14909
= 14910 10507
= 1 9144
refl 1645
law 14913
subst 14912 1645 127 2922 14914
subst 8067 127 1645 14915 8069
* 9144 5
+ 10016 14917
+ 14899 14918
* 9144 1
= 14919 14920
= 1 6835
refl 113
law 14923
subst 14922 113 17 2922 14924
subst 9174 17 113 14925 9181
= 14919 1
+ 9991 10131
+ 9187 14928
+ 64 14929
* 1645 113
* 9144 6835
= 1 14932
= 14932 1
+ 5 251
* 14935 7019
+ 17 436
* 14937 14857
= 14938 1
+ 64 9991
+ 9187 10131
+ 14940 14941
+ 10015 10016
* 127 436
+ 9206 14944
+ 14943 14945
= 14946 1
+ 9991 14941
+ 64 14948
+ 10016 14945
+ 10015 14950
= 14951 10034
+ 10016 9233
+ 9206 11372
= 14953 14954
spec 12413 9187 12414
spec 14955 10131 14956
refl 14949
law 14958
subst 14952 14948 14929 14957 14959
+ 14943 1
+ 10015 11372
= 14961 14962
spec 10151 9991 10152
spec 14963 14941 14964
subst 14947 14949 14930 14960 14965
* 5 7019
* 251 7019
+ 14967 14968
* 17 14857
* 436 14857
+ 14970 14971
= 14972 1
+ 14940 14968
+ 14943 14971
= 14975 14961
= 14971 1
+ 9518 14893
+ 9837 14899
= 14979 1
+ 9187 14893
+ 9206 14899
= 14982 9233
spec 9844 112 9845
refl 14981
law 14985
subst 14983 14893 10131 14984 14986
+ 1 14899
= 14979 14988
refl 14978
law 14990
subst 14989 9518 9187 9846 14991
subst 14980 14981 14941 14987 14992
* 436 8
+ 9837 9843
= 14994 14995
* 564 8
* 564 5
+ 14998 12557
= 14997 14999
all 15000
spec 74 251 2922
spec 15001 1 15002
spec 14996 112 15003
subst 14977 14978 14941 14993 15004
refl 14974
law 15006
subst 14976 14968 14941 15005 15007
+ 1 14971
= 14972 15009
= 14970 1
+ 59 9991
+ 69 10016
= 15013 12233
refl 15012
law 15015
subst 15014 59 64 11428 15016
spec 9373 1 9374
spec 72 112 15018
subst 15011 15012 14940 15017 15019
refl 14969
law 15021
subst 15010 14967 14940 15020 15022
subst 14973 14974 14942 15008 15023
* 14937 1
+ 70 9843
= 15025 15026
* 135 1
+ 1440 59
= 15028 15029
all 15030
spec 80 5 2922
spec 15031 251 15032
spec 15027 7019 15033
subst 14939 14969 14942 15024 15034
subst 14939 14942 14930 14966 15035
* 14935 113
* 14937 6835
= 15038 15025
refl 15037
law 15040
subst 15039 113 7019 14494 15041
* 1 6835
= 14932 15043
spec 9466 5 9467
refl 14931
law 15046
subst 15044 1645 14935 15045 15047
subst 14934 15037 14936 15042 15048
subst 14934 14936 14930 15036 15049
subst 14933 14931 14930 15050 15047
+ 9187 9991
+ 64 15052
+ 10131 15053
+ 9206 10016
+ 10015 15055
+ 14944 15056
= 15057 1
+ 10131 15052
+ 64 15059
+ 14944 15055
+ 10015 15061
= 15062 10034
= 15061 1
+ 10131 9991
+ 9187 15065
+ 14944 10016
+ 9206 15067
= 15068 9233
+ 14944 1
+ 1 14944
= 15070 15071
spec 15 10131 2922
spec 15072 9991 15073
refl 15066
law 15075
subst 15069 15065 14928 15074 15076
+ 14944 9233
+ 9206 15070
= 15078 15079
* 251 564
+ 15081 8
+ 15081 1
+ 5 15083
= 15082 15084
all 15085
spec 34 10131 2922
spec 15086 9187 15087
spec 15080 9991 15088
subst 15064 15066 14929 15077 15089
refl 15060
law 15091
subst 15063 15059 14929 15090 15092
+ 14944 10034
+ 10015 15070
= 15094 15095
spec 15086 64 15087
spec 15096 15052 15097
subst 15058 15060 14930 15093 15098
* 1645 1
+ 9991 15100
+ 10131 15101
+ 14944 14918
= 15103 15070
= 14918 1
+ 64 9187
+ 9991 15106
+ 10015 9206
+ 10016 15108
= 15109 1
+ 9991 9187
+ 64 15111
+ 10016 9206
+ 10015 15113
= 15114 10034
spec 12234 9187 12235
refl 15112
law 15117
subst 15115 15111 15052 15116 15118
+ 10016 10034
= 15120 14962
spec 12413 64 12414
spec 15121 9187 15122
subst 15110 15112 15053 15119 15123
= 14918 11372
= 14917 1
* 14935 1
* 14937 5
= 15128 1
+ 59 9518
+ 69 9837
= 15131 1
+ 64 9518
+ 10015 9837
= 15134 10034
refl 15133
law 15136
subst 15135 9518 9187 9846 15137
= 15131 9850
refl 15130
law 15140
subst 15139 59 64 11428 15141
subst 15132 15133 15106 15138 15142
spec 15027 1 15033
subst 15129 15130 15106 15143 15144
= 14917 64
refl 15100
law 15147
subst 15146 1645 14935 15045 15148
subst 15126 15127 15106 15145 15149
refl 15101
law 15151
subst 15125 15100 15106 15150 15152
subst 15105 15107 15053 15124 15153
refl 15102
law 15155
subst 15104 15101 15053 15154 15156
+ 1 14918
= 14919 15158
+ 14893 15101
refl 15160
law 15161
subst 15159 14893 10131 14984 15162
subst 14927 15102 15054 15157 15163
subst 14927 15054 14930 15099 15164
subst 14927 14930 14931 15051 15165
subst 14921 113 17 14926 15166
subst 14911 1645 127 14916 15167
mp 14907 14908 15168
intro 15169
mp 14904 2922 15170
intro 15171
gen 15172
mp 116 2922 15173
intro 15174
dne 15175
mp 14898 2922 15176
intro 15177
gen 15178
mp 131 2922 15179
intro 15180
dne 15181
intro 15182
intro 15183
gen 15184
gen 15185
gen 15186
gen 15187
mp 158 14892 15188
intro 15189
+ 1976 1
= 15191 133
imp 15192 89
all 15193
imp 15194 89
+ 5325 1
= 15196 1976
imp 15197 89
all 15198
imp 15199 89
+ 1976 8
= 15201 133
spec 15198 8 2922
+ 5325 18
= 15204 7019
+ 9144 1
= 15204 15206
= 15204 1
+ 112 251
+ 5 15209
+ 1 15210
+ 1645 113
+ 9144 6835
= 1 15213
= 15213 1
+ 14935 7019
+ 14937 14857
= 15217 1
+ 1 15209
+ 5 15219
spec 32 15209 9626
+ 251 7019
+ 5 15222
+ 436 14857
+ 17 15224
= 15225 25
= 15224 1
+ 1 1976
+ 5 5325
= 15229 8
spec 9466 112 9467
refl 15228
law 15232
subst 15230 1976 15209 15231 15233
+ 436 8
+ 5 714
= 15235 15236
+ 564 8
+ 5 4684
= 15238 15239
all 15240
spec 34 251 2922
spec 15241 1 15242
spec 15237 112 15243
subst 15227 15228 15219 15234 15244
refl 15223
law 15246
subst 15226 15222 15219 15245 15247
+ 14937 1
+ 17 714
= 15249 15250
spec 9263 251 9264
spec 15251 7019 15252
subst 15218 15223 15220 15248 15253
subst 15218 15220 15211 15221 15254
+ 14935 113
+ 14937 6835
= 15257 15249
refl 15256
law 15259
subst 15258 113 7019 14494 15260
+ 1 6835
= 15213 15262
refl 15212
law 15264
subst 15263 1645 14935 15045 15265
subst 15215 15256 15216 15261 15266
subst 15215 15216 15211 15255 15267
subst 15214 15212 15211 15268 15265
+ 15209 13
+ 127 436
+ 15271 9315
= 15272 1
+ 1 14935
+ 112 15274
+ 5 14937
+ 127 15276
= 15277 1
+ 112 14935
+ 1 15279
+ 127 14937
+ 5 15281
= 15282 8
+ 127 25
= 15284 14843
spec 9769 5 9770
spec 15285 251 15286
refl 15280
law 15288
subst 15283 15279 15210 15287 15289
spec 9779 14935 9780
subst 15278 15280 15211 15290 15291
+ 251 13
+ 112 15293
+ 436 9315
+ 127 15295
= 15296 128
= 15295 1
+ 1 1645
+ 5 9144
= 15300 8
refl 15299
law 15302
subst 15301 1645 14935 15045 15303
spec 15237 5 15243
subst 15298 15299 15274 15304 15305
refl 15294
law 15307
subst 15297 15293 15274 15306 15308
+ 15271 1
+ 127 714
= 15310 15311
+ 1645 1
= 15313 9766
all 15314
spec 23 112 2922
spec 15315 251 15316
spec 15312 13 15317
subst 15273 15294 15275 15309 15318
subst 15273 15275 15211 15292 15319
+ 15209 8
+ 15271 18
= 15322 15310
refl 15321
law 15324
subst 15323 8 13 9568 15325
+ 1 18
= 15204 15327
refl 15201
law 15329
subst 15328 1976 15209 15231 15330
subst 15208 15321 15270 15326 15331
subst 15208 15270 15211 15320 15332
subst 15208 15211 15212 15269 15333
subst 15207 113 17 14926 15334
subst 15205 1645 127 14916 15335
mp 15202 15203 15336
intro 15337
mp 15200 2922 15338
intro 15339
gen 15340
mp 116 2922 15341
intro 15342
dne 15343
mp 15195 2922 15344
intro 15345
gen 15346
mp 131 2922 15347
intro 15348
dne 15349
intro 15350
intro 15351
gen 15352
gen 15353
gen 15354
gen 15355
mp 145 15190 15356
intro 15357
= 9777 17
spec 14096 8 2922
+ 251 18
= 15361 1
= 15361 13
= 1 6703
subst 15364 6835 112 2922 6842
refl 112
law 15366
subst 11176 112 6835 15365 15367
+ 1 14857
+ 6703 5
= 1 15370
= 15370 1
+ 7016 5
= 15373 1
+ 5 8101
spec 32 127 9626
+ 17 1645
= 15377 25
spec 9534 1 9535
refl 9778
law 15380
subst 15378 128 8101 15379 15381
+ 7016 1
+ 17 297
= 15383 15384
spec 9263 127 9264
spec 15385 1 15386
subst 15374 9778 15375 15382 15387
subst 15374 15375 15369 15376 15388
= 15370 13
spec 9534 5 9535
refl 10083
law 15392
subst 15390 6835 14857 15391 15393
subst 15372 14866 15369 15389 15394
subst 15371 10083 15369 15395 15393
+ 127 13
+ 251 9315
= 15398 1
+ 5 6703
= 15400 8
refl 15262
law 15402
subst 15401 6835 14857 15391 15403
all 15237
spec 34 127 2922
spec 15405 1 15406
spec 9768 5 15407
subst 15399 15262 15369 15404 15408
= 15361 297
refl 9777
law 15411
subst 15410 8 13 9568 15412
subst 15362 15397 15369 15409 15413
subst 15362 15369 10083 15396 15414
subst 15363 6835 112 15368 15415
subst 15362 113 17 14926 15416
mp 15359 15360 15417
intro 15418
mp 14098 2922 15419
intro 15420
gen 15421
mp 116 2922 15422
intro 15423
dne 15424
mp 8816 2922 15425
intro 15426
gen 15427
mp 116 2922 15428
intro 15429
dne 15430
intro 15431
intro 15432
gen 15433
gen 15434
gen 15435
mp 126 15358 15436
intro 15437
= 4390 1
spec 106 0 2922
= 4392 1
subst 15441 5 1 2922 4833
mp 15439 15440 15442
intro 15443
intro 15444
gen 15445
gen 15446
mp 111 15438 15447
intro 15448
= 3577 193
spec 100 51 2922
= 1 6
subst 15452 193 216 11990 14653
subst 11975 216 193 15453 11973
mp 15450 15451 15454
intro 15455
gen 15456
mp 103 15449 15457
intro 15458
spec 95 1 2922
spec 3 1 2922
mp 3 15460 15461
intro 15462
gen 15463
mp 98 15459 15464
intro 15465
= 11976 1
spec 90 0 2922
mp 15467 15468 11980
intro 15469
gen 15470
mp 93 15466 15471
intro 15472
* 69 193
* 5 193
* 17 15475
= 15474 15476
imp 84 15477
all 15478
* 59 0
* 1 0
* 5 15481
= 15480 15482
ind 84
* 69 0
= 15485 1
* 5 0
* 17 0
= 15488 70
= 1 15487
mul0 1
law 15491
refl 15481
law 15493
subst 15490 15481 0 15492 15494
refl 15487
law 15496
subst 15489 0 15481 15495 15497
= 1 15488
mul0 5
law 15500
subst 15499 15487 0 15501 15497
subst 13503 15487 15482 15498 15502
mul0 59
law 15504
subst 15486 0 15482 15503 15505
mp 15483 15484 15506
* 1534 6
= 15508 1
+ 82 69
* 1534 5
+ 15511 1534
= 15512 1
+ 83 69
+ 12664 1534
= 15515 1
+ 59 5
* 17 15517
+ 69 17
* 112 15519
= 15520 1440
* 17 6
= 1 15522
mulS 5 1
law 15524
refl 15475
law 15526
subst 15523 15475 15517 15525 15527
refl 15518
law 15529
subst 15521 15517 15475 15528 15530
= 1 15520
+ 69 1
* 112 15533
+ 12664 1440
= 15534 15535
spec 10218 59 10219
spec 15536 5 15537
subst 15532 15518 15514 15538 15530
subst 15516 15518 15476 15531 15539
= 15512 11733
refl 15510
law 15542
subst 15541 82 83 2922 15543
subst 15513 15514 15476 15540 15544
mulS 69 1
law 15546
subst 15509 15510 15476 15545 15547
intro 15548
gen 15549
mp 15479 15507 15550
gen 15551
gen 15552
mp 87 15473 15553
intro 15554
+ 112 17
* 15556 5
= 15557 1
* 1 18
* 5 15556
= 15560 1
+ 11340 64
+ 9991 10015
= 15563 1
+ 70 64
+ 148 10015
+ 148 1
= 15566 15567
spec 66 1 2922
spec 65 5 15569
refl 15565
law 15571
subst 15568 64 59 15570 15572
+ 1 10015
= 15563 15574
spec 65 17 15569
refl 15562
law 15577
subst 15575 11340 70 15576 15578
subst 15564 15565 77 15573 15579
* 5 113
+ 9991 59
= 15581 15582
spec 73 17 9410
spec 15583 5 15584
subst 15561 15562 77 15580 15585
* 15556 1
* 1 15556
= 15587 15588
spec 66 18 2922
spec 15589 1 15590
subst 15558 15559 77 15586 15591
gen 15592
gen 15593
gen 15594
mp 81 15555 15595
intro 15596
* 17 14677
* 17 193
+ 69 15599
= 15598 15600
imp 72 15601
all 15602
* 5 11976
+ 59 15487
= 15604 15605
ind 72
* 17 4390
= 15608 1
= 69 1
+ 59 0
+ 69 0
= 15612 15533
refl 15611
law 15614
subst 15613 0 15487 15502 15615
= 1 15612
add0 59
law 15618
subst 15617 15611 59 15619 15615
subst 15610 15611 15605 15616 15620
= 15608 70
refl 15604
law 15623
subst 15622 11976 1 11980 15624
subst 15609 59 15605 15621 15625
mp 15606 15607 15626
* 112 14691
= 15628 1
* 17 9
* 112 508
= 15631 1
+ 68 17
* 112 18
+ 15634 112
= 15635 1
+ 71 17
+ 1534 148
+ 15638 112
= 15639 1
+ 70 17
+ 69 15641
+ 148 112
+ 1534 15643
+ 1534 1
= 15644 15645
* 112 6
= 1 15647
mulS 17 1
law 15649
refl 15599
law 15651
subst 15648 15599 15641 15650 15652
refl 15642
law 15654
subst 15646 15641 15599 15653 15655
+ 15638 1
+ 1534 15567
= 15657 15658
+ 9986 5
+ 15660 1
+ 9986 8
= 15661 15662
all 15663
spec 23 69 2922
spec 15664 70 15665
spec 15659 17 15666
subst 15640 15642 15600 15656 15667
= 15635 7019
refl 15633
law 15670
subst 15669 68 71 2922 15671
subst 15636 15637 15600 15668 15672
mulS 17 8
law 15674
subst 15632 15633 15600 15673 15675
= 15628 1440
addS 5 1
law 15678
refl 15598
law 15680
subst 15677 14677 9 15679 15681
subst 15629 15630 15600 15676 15682
intro 15683
gen 15684
mp 15603 15627 15685
gen 15686
gen 15687
mp 75 15597 15688
intro 15689
= 15475 13529
imp 65 15691
all 15692
= 15481 48
ind 65
= 15487 1
* 0 5
= 1 15697
spec 49 1 2922
refl 48
law 15700
subst 15698 48 0 15699 15701
subst 15696 0 48 15702 15492
mp 15694 15695 15703
= 15522 1
= 15519 1
+ 64 5
= 1 6157
spec 62 1 2922
spec 61 5 15709
refl 13529
law 15711
subst 15708 13529 15707 15710 15712
= 15519 42
refl 15517
law 15715
subst 15714 59 64 2922 15716
subst 15706 15707 13529 15713 15717
subst 15705 15517 13529 15718 15525
intro 15719
gen 15720
mp 15693 15704 15721
gen 15722
mp 67 15690 15723
intro 15724
* 6 193
+ 15475 193
= 15726 15727
imp 61 15728
all 15729
+ 15481 0
= 13653 15731
ind 61
= 13657 1
+ 15487 0
= 1 15735
add0 15481
law 15737
refl 15731
law 15739
subst 15736 15731 15481 15738 15740
subst 13503 15481 15731 15741 15495
subst 15734 0 15731 15742 13661
mp 15732 15733 15743
* 168 6
= 15745 1
+ 340 168
= 15747 1
+ 60 6
+ 69 5
+ 15750 168
= 15751 1
+ 60 5
s 15753
+ 15750 17
s 15755
= 15756 1
+ 15517 1
s 15758
+ 15519 5
s 15760
= 15761 1
+ 15517 193
+ 15519 6
= 15764 14679
refl 15763
law 15766
subst 15765 15517 15475 15528 15767
= 1 15764
addS 15517 1
law 15770
subst 15769 15763 15759 15771 15767
subst 15762 15763 15727 15768 15772
= 15756 193
+ 15750 1
+ 15533 5
= 15775 15776
+ 1628 1
+ 15645 5
= 15778 15779
all 15780
spec 29 59 2922
spec 15781 1 15782
spec 15777 5 15783
refl 15754
law 15785
subst 15774 15753 15758 15784 15786
subst 15757 15759 15727 15773 15787
addS 60 5
law 15789
subst 15752 15754 15727 15788 15790
= 15747 14683
subst 15792 58 60 2922 13781
subst 15748 15749 15727 15791 15793
mulS 6 1
law 15795
subst 15746 13779 15727 15794 15796
intro 15797
gen 15798
mp 15730 15744 15799
gen 15800
mp 63 15725 15801
intro 15802
* 51 193
= 15804 193
imp 56 15805
all 15806
* 51 0
= 15808 0
ind 56
mul0 51
law 15811
mp 15809 15810 15812
* 51 6
= 15814 1
+ 55 51
+ 217 51
= 15817 1
+ 55 0
s 15819
+ 217 0
s 15821
= 15822 1
s 55
= 218 193
refl 15824
law 15826
subst 15825 55 1 2922 15827
= 15822 193
add0 55
law 15830
refl 15820
law 15832
subst 15829 15819 55 15831 15833
subst 15823 15824 193 15828 15834
addS 55 0
law 15836
subst 15818 15820 193 15835 15837
mulS 51 1
law 15839
subst 15815 15816 193 15838 15840
intro 15841
gen 15842
mp 15807 15813 15843
mp 57 15803 15844
intro 15845
= 4838 1
+ 15481 1
+ 15487 5
= 15849 1
= 15849 13
refl 15848
law 15852
subst 15851 15481 0 15492 15853
subst 15850 2 1 15461 15854
mulS 1 0
law 15856
subst 15847 15848 1 15855 15857
gen 15858
mp 54 15846 15859
intro 15860
* 0 193
= 15862 0
imp 49 15863
all 15864
* 0 0
= 15866 0
ind 49
mul0 0
law 15869
mp 15867 15868 15870
* 0 6
= 15872 1
+ 48 0
+ 15697 0
= 15875 1
add0 48
law 15877
subst 15876 48 0 2922 15878
mulS 0 1
law 15880
subst 15873 15874 0 15879 15881
intro 15882
gen 15883
mp 15865 15871 15884
mp 50 15861 15885
intro 15886
= 113 25
imp 15888 8098
= 128 8
= 127 5
imp 15890 15891
all 15892
spec 40 17 2922
spec 15893 5 15894
spec 15889 1 15895
= 135 1
= 14739 1
spec 14 5 11972
subst 15898 13 8 15899 2922
subst 15897 42 8 15900 14775
mp 36 15896 15901
intro 15902
gen 15903
gen 15904
gen 15905
mp 47 15887 15906
intro 15907
+ 17 193
= 15909 14677
imp 15910 37
imp 38 15911
all 15912
= 4390 11976
imp 15914 104
ind 38
subst 15441 11976 1 11980 2922
subst 6138 4390 1 15917 14696
intro 15918
mp 15915 15916 15919
= 14734 9
inj 25 8
law 15922
+ 112 6
= 15924 1
subst 15925 14677 9 15679 2922
= 1 15924
addS 17 1
law 15928
refl 15909
law 15930
subst 15927 15909 14734 15929 15931
subst 14737 15909 9 15926 15932
mp 15921 15923 15933
mp 36 2922 15934
intro 15935
intro 15936
gen 15937
mp 15913 15920 15938
gen 15939
gen 15940
mp 41 15908 15941
intro 15942
+ 112 18
= 15944 1
+ 15556 5
= 15946 1
+ 9315 1
+ 17 112
+ 15949 1
= 15950 10061
spec 9263 17 9264
spec 15951 1 15952
= 15946 13
spec 7020 5 7021
refl 19
law 15956
subst 15954 18 9315 15955 15957
subst 15947 15948 31 15953 15958
= 1 15946
+ 15556 1
= 15961 10060
spec 10085 5 10086
spec 15962 1 15963
subst 15960 19 20 15964 15957
subst 15945 19 31 15959 15965
gen 15966
gen 15967
gen 15968
mp 35 15943 15969
intro 15970
+ 17 13
+ 135 17
= 1 15973
spec 10085 1 10086
spec 9262 5 15975
refl 26
law 15977
subst 15974 26 15972 15976 15978
= 15944 113
refl 20
law 15981
subst 15980 8 13 9568 15982
subst 15945 15972 26 15979 15983
subst 15947 20 26 15984 15964
gen 15985
gen 15986
gen 15987
mp 30 15971 15988
intro 15989
+ 18 193
+ 17 14677
= 15991 15992
imp 21 15993
all 15994
+ 8 0
+ 5 11976
= 15996 15997
ind 21
+ 18 0
= 16000 1
= 18 25
= 1 4390
refl 11976
law 16004
subst 16003 11976 1 11980 16005
refl 8
law 16007
subst 16002 1 11976 16006 16008
add0 8
law 16010
subst 16001 8 15997 16009 16011
mp 15998 15999 16012
+ 15556 6
= 16014 1
s 19
s 15946
= 16017 1
s 20
s 15944
= 16020 1
+ 17 9
+ 112 508
= 16023 113
= 1 14691
subst 16025 14677 9 15679 14707
refl 16022
law 16027
subst 16024 9 14677 16026 16028
= 1 16023
addS 17 8
law 16031
subst 16030 16022 16019 16032 16028
subst 16021 16022 15992 16029 16033
= 16017 193
refl 16016
law 16036
subst 16035 19 20 2922 16037
subst 16018 16019 15992 16034 16038
addS 18 1
law 16040
subst 16015 16016 15992 16039 16041
intro 16042
gen 16043
mp 15995 16013 16044
gen 16045
gen 16046
mp 24 15990 16047
intro 16048
= 14677 11919
imp 14 16050
all 16051
= 11976 2
ind 14
= 1 4886
refl 2
law 16056
subst 16055 2 1 15461 16057
subst 15439 1 2 16058 11980
mp 16053 16054 16059
= 508 1
s 13
= 1 11922
spec 11 1 2922
spec 10 5 16064
subst 16063 11919 16062 16065 11992
= 508 193
refl 9
law 16068
subst 16067 8 13 2922 16069
subst 16061 16062 11919 16066 16070
subst 14692 9 11919 16071 15679
intro 16072
gen 16073
mp 16052 16060 16074
gen 16075
mp 16 16049 16076
intro 16077
+ 6 193
s 14677
= 16079 16080
imp 10 16081
all 16082
+ 193 0
= 16084 11977
ind 10
+ 6 0
= 16087 1
subst 14628 1 11976 16006 14653
add0 193
law 16090
subst 16088 193 11977 16089 16091
mp 16085 16086 16092
+ 168 6
= 16094 1
s 7
s 11925
= 16097 1
s 9
s 508
= 16100 193
refl 16099
law 16102
subst 16101 9 14677 16026 16103
= 16097 193
refl 16096
law 16106
subst 16105 7 9 2922 16107
subst 16098 16099 16080 16104 16108
addS 6 1
law 16110
subst 16095 16096 16080 16109 16111
intro 16112
gen 16113
mp 16083 16093 16114
gen 16115
mp 12 16078 16116
intro 16117
+ 0 193
= 16119 193
imp 3 16120
all 16121
+ 0 0
= 16123 0
ind 3
add0 0
law 16126
mp 16124 16125 16127
+ 0 6
= 16129 1
s 2
s 4886
= 16132 193
refl 16131
law 16134
subst 16133 2 1 2922 16135
addS 0 1
law 16137
subst 16130 16131 193 16136 16138
intro 16139
gen 16140
mp 16122 16128 16141
mp 4 16118 16142"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n3)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ n2) + n12) = n7) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = n2) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n2) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ n2) + n14) = n9) → False)) → False) → (n13 = 0)) → ((((∀ n14 : Nat, (((n9 + n14) = n2) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n9 + n14) = n2) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n2) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n9) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n13) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n11 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n3) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n3 + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n3 + n9) = n2) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n6 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n5 + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n12) = n7) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = (Nat.succ (Nat.succ (Nat.succ 0)))) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)) → False)) → False) → False)) → False) → (n4 = ((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n3) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n3 + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n3 + n9) = n2) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n4 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = n3) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n3 + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n3 + n7) = n2) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n3) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n4 = (n6 * n5)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (Nat.succ n1)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ n1) + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1)) → False)) → False) → ((n2 + n3) = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ n1) + n4) = (Nat.succ n0)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * (n2 + n3)) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)) → False)) → False) → False)) → False) → ((((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n13) = n8) → False)) → False) → (n12 = 0)) → ((((∀ n13 : Nat, (((n8 + n13) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n8 + n13) = (Nat.succ (Nat.succ (Nat.succ 0)))) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n8) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n12) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n10 = (n11 * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n4)) → False)) → False) → False)) → False) → (n5 = (((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n3))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ n2) + n12) = n7)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = n2)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = n2) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n2)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)))) ∧ ((((∃ n14 : Nat, (((Nat.succ n2) + n14) = n9)) → (n13 = 0)) ∧ ((∃ n14 : Nat, ((n9 + n14) = n2)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n9 + n14) = n2) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n2)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n9)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n13) = n15))))))))))) ∧ (n11 = (n12 * n13)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)))) ∧ ((((∃ n9 : Nat, (((Nat.succ n2) + n9) = n3)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n3 + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n3 + n9) = n2) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ (n6 = (n7 * n8)))))) ∧ (n4 = (n5 + n6)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ (Nat.succ 0)))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n12) = n7)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = (Nat.succ (Nat.succ (Nat.succ 0)))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)))) → (n4 = ((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)))) ∧ ((((∃ n9 : Nat, (((Nat.succ n2) + n9) = n3)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n3 + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n3 + n9) = n2) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ (n4 = (n7 * n8)))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → ((((∃ n7 : Nat, (((Nat.succ n2) + n7) = n3)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n3 + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n3 + n7) = n2) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n3)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) → (n4 = (n6 * n5)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = (Nat.succ n1))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ n1) + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1))) → ((n2 + n3) = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ n0))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n0))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * (n2 + n3)) = n5))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7))) + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)))) ∧ ((((∃ n13 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) + n13) = n8)) → (n12 = 0)) ∧ ((∃ n13 : Nat, ((n8 + n13) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n8 + n13) = (Nat.succ (Nat.succ (Nat.succ 0)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n8)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n12) = n14))))))))))) ∧ (n10 = (n11 * n12)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → (((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)))) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n4)))) → (n5 = (((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ 0))) * n4))))))))))))))))) :=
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
