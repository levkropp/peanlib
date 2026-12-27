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
s 644
* 645 4
s 646
= 24 647
imp 648 8
all 649
imp 650 8
* 2 647
+ 652 22
= 12 653
imp 654 8
all 655
imp 656 8
imp 657 8
imp 651 658
imp 659 8
= 44 644
imp 661 8
all 662
imp 663 8
* 46 75
s 665
= 52 666
imp 667 8
all 668
imp 669 8
* 2 666
+ 671 12
= 101 672
imp 673 8
all 674
imp 675 8
imp 676 8
imp 670 677
imp 678 8
s 645
+ 680 2
= 681 45
imp 682 8
all 683
imp 684 8
imp 685 92
= 94 645
imp 687 8
all 688
imp 689 8
= 100 645
= 52 645
imp 692 8
all 693
imp 694 8
imp 695 156
all 696
all 697
* 680 4
s 699
= 160 700
imp 701 8
all 702
imp 703 8
* 2 700
+ 705 45
= 12 706
imp 707 8
all 708
imp 709 8
imp 710 8
imp 704 711
imp 712 8
imp 713 8
imp 698 714
imp 715 8
imp 716 8
imp 116 717
imp 718 8
imp 719 8
all 720
imp 721 8
imp 722 8
all 723
imp 724 8
imp 725 271
imp 726 8
imp 727 8
imp 691 728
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
imp 739 8
all 740
imp 741 8
imp 690 742
imp 743 8
imp 686 744
imp 745 8
imp 746 294
imp 747 8
imp 748 8
imp 679 749
imp 750 8
imp 751 8
all 752
imp 753 8
imp 754 8
all 755
imp 756 8
imp 757 325
imp 758 8
imp 759 8
imp 67 760
imp 761 8
imp 762 8
all 763
imp 764 8
imp 765 8
all 766
imp 767 8
imp 664 768
all 769
imp 770 8
imp 660 771
imp 772 8
imp 773 8
imp 21 774
imp 775 8
imp 776 8
all 777
imp 778 8
imp 779 8
all 780
imp 781 8
* 1 45
s 783
= 197 784
imp 785 8
all 786
imp 787 8
* 2 784
+ 789 25
= 233 790
imp 791 8
all 792
imp 793 8
imp 794 8
imp 788 795
imp 796 8
* 103 45
s 798
= 24 799
imp 800 8
all 801
imp 802 8
* 2 799
+ 804 22
= 233 805
imp 806 8
all 807
imp 808 8
imp 809 8
imp 803 810
imp 811 8
* 644 45
s 813
= 52 814
imp 815 8
all 816
imp 817 8
* 2 814
+ 819 12
= 233 820
imp 821 8
all 822
imp 823 8
imp 824 8
imp 818 825
imp 826 8
* 1 22
+ 0 828
* 645 12
+ 829 830
s 680
* 832 4
+ 831 833
= 2 834
imp 827 835
imp 812 836
imp 797 837
imp 782 838
all 839
all 840
all 841
all 842
all 843
all 844
= 25 262
imp 846 8
imp 612 847
imp 848 8
imp 849 8
imp 505 850
imp 851 8
imp 852 8
all 853
imp 854 8
imp 855 8
all 856
imp 857 8
* 26 233
s 859
= 52 860
imp 861 8
all 862
imp 863 8
* 2 860
+ 865 12
= 363 866
imp 867 8
all 868
imp 869 8
imp 870 8
imp 864 871
imp 872 8
= 160 25
imp 874 8
all 875
imp 876 8
imp 877 92
+ 25 2
= 879 45
imp 880 8
all 881
imp 882 8
+ 363 22
= 884 99
= 160 200
imp 886 8
all 887
imp 888 8
+ 205 45
= 12 890
imp 891 8
all 892
imp 893 8
imp 894 8
imp 889 895
imp 896 8
imp 897 8
imp 196 898
imp 899 8
imp 900 8
imp 116 901
imp 902 8
imp 903 8
all 904
imp 905 8
imp 906 8
all 907
imp 908 8
= 52 75
imp 910 8
all 911
imp 912 8
imp 913 156
all 914
all 915
* 86 4
s 917
= 197 918
imp 919 8
all 920
imp 921 8
* 2 918
+ 923 25
= 12 924
imp 925 8
all 926
imp 927 8
imp 928 8
imp 922 929
imp 930 8
imp 931 8
imp 916 932
imp 933 8
imp 934 8
imp 116 935
imp 936 8
imp 937 8
all 938
imp 939 8
imp 940 8
all 941
imp 942 8
imp 943 268
imp 944 8
imp 945 8
imp 909 946
imp 947 8
imp 948 8
imp 885 949
imp 950 8
imp 951 8
all 952
imp 953 8
imp 954 8
all 955
imp 956 8
imp 957 8
all 958
imp 959 8
imp 960 8
all 961
imp 962 8
imp 883 963
imp 964 8
imp 878 965
imp 966 8
* 2 4
= 12 968
imp 967 969
imp 873 970
imp 858 971
all 972
all 973
all 974
all 975
all 976
all 977
all 978
= 197 22
imp 980 8
all 981
imp 982 8
= 4 0
imp 983 984
+ 22 2
= 986 25
imp 987 8
all 988
imp 989 8
+ 233 22
= 991 363
= 160 918
imp 993 8
all 994
imp 995 8
+ 923 45
= 12 997
imp 998 8
all 999
imp 1000 8
imp 1001 8
imp 996 1002
imp 1003 8
imp 1004 8
imp 916 1005
imp 1006 8
imp 1007 8
imp 116 1008
imp 1009 8
imp 1010 8
all 1011
imp 1012 8
imp 1013 8
all 1014
imp 1015 8
= 52 68
imp 1017 8
all 1018
imp 1019 8
imp 1020 156
all 1021
all 1022
s 496
* 1024 4
s 1025
= 197 1026
imp 1027 8
all 1028
imp 1029 8
* 2 1026
+ 1031 25
= 12 1032
imp 1033 8
all 1034
imp 1035 8
imp 1036 8
imp 1030 1037
imp 1038 8
imp 1039 8
imp 1023 1040
imp 1041 8
imp 1042 8
imp 116 1043
imp 1044 8
imp 1045 8
all 1046
imp 1047 8
imp 1048 8
all 1049
imp 1050 8
* 262 45
= 1052 12
imp 1053 8
imp 261 1054
imp 1055 8
imp 1056 8
imp 1051 1057
imp 1058 8
imp 1059 8
imp 1016 1060
imp 1061 8
imp 1062 8
imp 992 1063
imp 1064 8
imp 1065 8
all 1066
imp 1067 8
imp 1068 8
all 1069
imp 1070 8
imp 1071 8
all 1072
imp 1073 8
imp 1074 8
all 1075
imp 1076 8
imp 990 1077
imp 1078 8
imp 985 1079
imp 1080 8
= 197 23
imp 1082 8
all 1083
imp 1084 8
imp 1085 92
= 24 25
imp 1087 8
all 1088
imp 1089 8
+ 234 22
= 1091 363
= 52 198
imp 1093 8
all 1094
imp 1095 8
imp 1096 156
all 1097
all 1098
s 1024
* 1100 4
s 1101
= 197 1102
imp 1103 8
all 1104
imp 1105 8
* 2 1102
+ 1107 25
= 12 1108
imp 1109 8
all 1110
imp 1111 8
imp 1112 8
imp 1106 1113
imp 1114 8
imp 1115 8
imp 1099 1116
imp 1117 8
imp 1118 8
imp 116 1119
imp 1120 8
imp 1121 8
all 1122
imp 1123 8
imp 1124 8
all 1125
imp 1126 8
imp 1127 268
imp 1128 8
imp 1129 8
imp 1016 1130
imp 1131 8
imp 1132 8
imp 1092 1133
imp 1134 8
imp 1135 8
all 1136
imp 1137 8
imp 1138 8
all 1139
imp 1140 8
imp 1141 8
all 1142
imp 1143 8
imp 1144 8
all 1145
imp 1146 8
imp 1090 1147
imp 1148 8
imp 1086 1149
imp 1150 8
+ 27 2
= 1152 23
imp 1153 8
all 1154
imp 1155 8
= 624 0
imp 1156 1157
= 24 26
imp 1159 8
all 1160
imp 1161 8
= 1091 506
= 52 384
imp 1164 8
all 1165
imp 1166 8
imp 1167 156
all 1168
all 1169
s 86
* 1171 4
s 1172
= 160 1173
imp 1174 8
all 1175
imp 1176 8
* 2 1173
+ 1178 45
= 12 1179
imp 1180 8
all 1181
imp 1182 8
imp 1183 8
imp 1177 1184
imp 1185 8
imp 1186 8
imp 1170 1187
imp 1188 8
imp 1189 8
imp 116 1190
imp 1191 8
imp 1192 8
all 1193
imp 1194 8
imp 1195 8
all 1196
imp 1197 8
+ 45 25
* 262 1199
= 1200 12
imp 1201 8
imp 261 1202
imp 1203 8
imp 1204 8
imp 1127 1205
imp 1206 8
imp 1207 8
imp 1198 1208
imp 1209 8
imp 1210 8
imp 1163 1211
imp 1212 8
imp 1213 8
all 1214
imp 1215 8
imp 1216 8
all 1217
imp 1218 8
imp 1219 8
all 1220
imp 1221 8
imp 1222 8
all 1223
imp 1224 8
imp 1162 1225
imp 1226 8
imp 1158 1227
imp 1228 8
imp 1151 1229
imp 1081 1230
all 1231
all 1232
all 1233
all 1234
= 24 700
imp 1236 8
all 1237
imp 1238 8
+ 705 22
= 12 1240
imp 1241 8
all 1242
imp 1243 8
imp 1244 8
imp 1239 1245
imp 1246 8
= 44 645
imp 1248 8
all 1249
imp 1250 8
imp 383 749
imp 1252 8
imp 1253 8
all 1254
imp 1255 8
imp 1256 8
all 1257
imp 1258 8
imp 1259 325
imp 1260 8
imp 1261 8
imp 67 1262
imp 1263 8
imp 1264 8
all 1265
imp 1266 8
imp 1267 8
all 1268
imp 1269 8
imp 1251 1270
all 1271
imp 1272 8
imp 1247 1273
imp 1274 8
imp 1275 8
imp 21 1276
imp 1277 8
imp 1278 8
all 1279
imp 1280 8
imp 1281 8
all 1282
imp 1283 8
* 1 233
s 1285
= 160 1286
imp 1287 8
all 1288
imp 1289 8
* 2 1286
+ 1291 45
= 363 1292
imp 1293 8
all 1294
imp 1295 8
imp 1296 8
imp 1290 1297
imp 1298 8
* 103 233
s 1300
= 197 1301
imp 1302 8
all 1303
imp 1304 8
* 2 1301
+ 1306 25
= 363 1307
imp 1308 8
all 1309
imp 1310 8
imp 1311 8
imp 1305 1312
imp 1313 8
* 644 233
s 1315
= 24 1316
imp 1317 8
all 1318
imp 1319 8
* 2 1316
+ 1321 22
= 363 1322
imp 1323 8
all 1324
imp 1325 8
imp 1326 8
imp 1320 1327
imp 1328 8
* 645 233
s 1330
= 52 1331
imp 1332 8
all 1333
imp 1334 8
* 2 1331
+ 1336 12
= 363 1337
imp 1338 8
all 1339
imp 1340 8
imp 1341 8
imp 1335 1342
imp 1343 8
* 1 25
+ 0 1345
* 645 22
+ 1346 1347
* 832 12
+ 1348 1349
+ 1350 646
= 2 1351
imp 1344 1352
imp 1329 1353
imp 1314 1354
imp 1299 1355
imp 1284 1356
all 1357
all 1358
all 1359
all 1360
all 1361
all 1362
all 1363
imp 1235 1364
imp 979 1365
imp 845 1366
imp 643 1367"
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
s 845
* 846 5
s 847
= 233 848
imp 849 89
all 850
imp 851 89
* 1 848
+ 853 112
= 17 854
imp 855 89
all 856
imp 857 89
imp 858 89
imp 852 859
imp 860 89
= 7 845
imp 862 89
all 863
imp 864 89
* 252 279
s 866
= 169 867
imp 868 89
all 869
imp 870 89
* 1 867
+ 872 17
= 304 873
imp 874 89
all 875
imp 876 89
imp 877 89
imp 871 878
imp 879 89
s 846
+ 881 1
= 882 251
imp 883 89
all 884
imp 885 89
imp 886 191
= 297 846
imp 888 89
all 889
imp 890 89
= 303 846
= 169 846
imp 893 89
all 894
imp 895 89
imp 896 359
all 897
all 898
* 881 5
s 900
= 363 901
imp 902 89
all 903
imp 904 89
* 1 901
+ 906 251
= 17 907
imp 908 89
all 909
imp 910 89
imp 911 89
imp 905 912
imp 913 89
imp 914 89
imp 899 915
imp 916 89
imp 917 89
imp 319 918
imp 919 89
imp 920 89
all 921
imp 922 89
imp 923 89
all 924
imp 925 89
imp 926 473
imp 927 89
imp 928 89
imp 892 929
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
imp 940 89
all 941
imp 942 89
imp 891 943
imp 944 89
imp 887 945
imp 946 89
imp 947 496
imp 948 89
imp 949 89
imp 880 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 958 526
imp 959 89
imp 960 89
imp 271 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 865 969
all 970
imp 971 89
imp 861 972
imp 973 89
imp 974 89
imp 231 975
imp 976 89
imp 977 89
all 978
imp 979 89
imp 980 89
all 981
imp 982 89
* 51 251
s 984
= 400 985
imp 986 89
all 987
imp 988 89
* 1 985
+ 990 127
= 436 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 989 996
imp 997 89
* 306 251
s 999
= 233 1000
imp 1001 89
all 1002
imp 1003 89
* 1 1000
+ 1005 112
= 436 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1004 1011
imp 1012 89
* 845 251
s 1014
= 169 1015
imp 1016 89
all 1017
imp 1018 89
* 1 1015
+ 1020 17
= 436 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
imp 1019 1026
imp 1027 89
* 51 112
+ 0 1029
* 846 17
+ 1030 1031
s 881
* 1033 5
+ 1032 1034
= 1 1035
imp 1028 1036
imp 1013 1037
imp 998 1038
imp 983 1039
all 1040
all 1041
all 1042
all 1043
all 1044
all 1045
imp 1046 1046
= 127 59
imp 1048 89
imp 813 1049
imp 1050 89
imp 1051 89
imp 706 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
all 1058
imp 1059 89
* 234 436
s 1061
= 169 1062
imp 1063 89
all 1064
imp 1065 89
* 1 1062
+ 1067 17
= 564 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
imp 1066 1073
imp 1074 89
= 363 127
imp 1076 89
all 1077
imp 1078 89
imp 1079 191
= 128 251
imp 1081 89
all 1082
imp 1083 89
+ 564 112
= 1085 302
= 363 403
imp 1087 89
all 1088
imp 1089 89
+ 408 251
= 17 1091
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
imp 1090 1096
imp 1097 89
imp 1098 89
imp 399 1099
imp 1100 89
imp 1101 89
imp 319 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
= 169 279
imp 1111 89
all 1112
imp 1113 89
imp 1114 359
all 1115
all 1116
* 290 5
s 1118
= 400 1119
imp 1120 89
all 1121
imp 1122 89
* 1 1119
+ 1124 127
= 17 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1123 1130
imp 1131 89
imp 1132 89
imp 1117 1133
imp 1134 89
imp 1135 89
imp 319 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 470
imp 1145 89
imp 1146 89
imp 1110 1147
imp 1148 89
imp 1149 89
imp 1086 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1084 1164
imp 1165 89
imp 1080 1166
imp 1167 89
= 17 64
imp 1168 1169
imp 1075 1170
imp 1060 1171
all 1172
all 1173
all 1174
all 1175
all 1176
all 1177
all 1178
imp 1179 1179
= 400 112
imp 1181 89
all 1182
imp 1183 89
= 5 0
imp 1184 1185
= 113 127
imp 1187 89
all 1188
imp 1189 89
+ 436 112
= 1191 564
= 363 1119
imp 1193 89
all 1194
imp 1195 89
+ 1124 251
= 17 1197
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
imp 1196 1202
imp 1203 89
imp 1204 89
imp 1117 1205
imp 1206 89
imp 1207 89
imp 319 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
= 169 272
imp 1217 89
all 1218
imp 1219 89
imp 1220 359
all 1221
all 1222
s 697
* 1224 5
s 1225
= 400 1226
imp 1227 89
all 1228
imp 1229 89
* 1 1226
+ 1231 127
= 17 1232
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
imp 1230 1237
imp 1238 89
imp 1239 89
imp 1223 1240
imp 1241 89
imp 1242 89
imp 319 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
* 59 251
= 1252 17
imp 1253 89
imp 464 1254
imp 1255 89
imp 1256 89
imp 1251 1257
imp 1258 89
imp 1259 89
imp 1216 1260
imp 1261 89
imp 1262 89
imp 1192 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
imp 1190 1277
imp 1278 89
imp 1186 1279
imp 1280 89
= 400 232
imp 1282 89
all 1283
imp 1284 89
imp 1285 191
= 233 127
imp 1287 89
all 1288
imp 1289 89
+ 437 112
= 1291 564
= 169 401
imp 1293 89
all 1294
imp 1295 89
imp 1296 359
all 1297
all 1298
s 1224
* 1300 5
s 1301
= 400 1302
imp 1303 89
all 1304
imp 1305 89
* 1 1302
+ 1307 127
= 17 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1306 1313
imp 1314 89
imp 1315 89
imp 1299 1316
imp 1317 89
imp 1318 89
imp 319 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 470
imp 1328 89
imp 1329 89
imp 1216 1330
imp 1331 89
imp 1332 89
imp 1292 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1290 1347
imp 1348 89
imp 1286 1349
imp 1350 89
+ 235 1
= 1352 232
imp 1353 89
all 1354
imp 1355 89
= 8 0
imp 1356 1357
= 233 234
imp 1359 89
all 1360
imp 1361 89
= 1291 707
= 169 585
imp 1364 89
all 1365
imp 1366 89
imp 1367 359
all 1368
all 1369
s 290
* 1371 5
s 1372
= 363 1373
imp 1374 89
all 1375
imp 1376 89
* 1 1373
+ 1378 251
= 17 1379
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
imp 1377 1384
imp 1385 89
imp 1386 89
imp 1370 1387
imp 1388 89
imp 1389 89
imp 319 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
+ 251 127
* 59 1399
= 1400 17
imp 1401 89
imp 464 1402
imp 1403 89
imp 1404 89
imp 1327 1405
imp 1406 89
imp 1407 89
imp 1398 1408
imp 1409 89
imp 1410 89
imp 1363 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1362 1425
imp 1426 89
imp 1358 1427
imp 1428 89
imp 1351 1429
imp 1281 1430
all 1431
all 1432
all 1433
all 1434
imp 1435 1435
= 169 0
imp 1437 89
all 1438
imp 1439 89
imp 1440 359
all 1441
all 1442
imp 319 89
imp 1443 1444
imp 1445 89
imp 1446 89
imp 319 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
= 216 6
imp 1456 89
all 1457
imp 1458 89
all 1459
= 216 17
imp 1461 89
all 1462
imp 1463 89
= 216 5
imp 1465 89
all 1466
imp 1467 89
= 216 69
imp 1469 89
all 1470
imp 1471 89
imp 1468 1472
imp 1464 1473
all 1474
all 1475
* 112 1
= 1477 17
imp 1478 89
all 1479
imp 1480 89
= 1477 69
imp 1482 89
all 1483
imp 1484 89
imp 1481 1485
all 1486
all 1487
all 1488
imp 173 108
all 1490
all 1491
= 25 69
imp 1493 89
all 1494
imp 1495 89
imp 1468 1496
all 1497
all 1498
= 8 112
imp 1500 89
all 1501
imp 1502 89
= 59 17
imp 1504 89
all 1505
imp 1506 89
imp 1503 1507
imp 1468 1508
all 1509
imp 121 89
imp 1510 1511
imp 1512 89
imp 1513 89
imp 1468 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
all 1519
all 1520
= 7 232
imp 1522 89
all 1523
imp 1524 89
* 232 1
+ 1526 5
= 1527 17
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
imp 1525 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
all 1537
all 1538
* 326 1
+ 1540 5
= 1541 127
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 330 1546
imp 1547 89
imp 1548 339
all 1549
all 1550
all 1551
all 1552
imp 339 89
all 1554
imp 1555 89
all 1556
all 1557
all 1558
imp 1468 197
all 1560
* 5 5
* 5 1562
s 1563
= 58 1564
imp 1565 89
all 1566
imp 1567 89
imp 1468 1568
all 1569
* 112 17
* 1571 59
* 148 70
= 1572 1573
all 1574
all 1575
all 1576
all 1577
= 216 127
imp 1579 89
all 1580
imp 1581 89
= 8 127
imp 1583 89
all 1584
imp 1585 89
= 59 251
imp 1587 89
all 1588
imp 1589 89
imp 1586 1590
imp 1468 1591
all 1592
= 25 112
imp 1594 89
all 1595
imp 1596 89
= 7 17
imp 1598 89
all 1599
imp 1600 89
* 168 251
s 1602
* 1603 5
* 232 251
s 1605
* 1606 1
s 1607
= 1604 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1601 1615
imp 1597 1616
imp 1593 1617
imp 1582 1618
all 1619
all 1620
all 1621
all 1622
s 70
* 5 1624
+ 1625 1
* 17 1626
s 1627
s 69
* 1629 1624
= 1628 1630
all 1631
all 1632
all 1633
= 59 112
imp 1635 89
all 1636
imp 1637 89
imp 204 1638
imp 1468 1639
all 1640
= 7 112
imp 1642 89
all 1643
imp 1644 89
* 6 127
s 1646
* 1647 1
* 258 17
s 1649
= 1648 1650
imp 1651 89
all 1652
imp 1653 89
imp 1645 1654
all 1655
imp 1656 89
all 1657
imp 1658 89
imp 1641 1659
imp 1464 1660
all 1661
all 1662
s 1526
+ 1571 5
* 1664 1665
+ 17 1666
* 1 1665
+ 1668 17
* 1669 232
+ 1670 5
= 1667 1671
all 1672
all 1673
all 1674
all 1675
* 258 1
= 1677 5
imp 1678 89
all 1679
imp 1680 89
+ 251 5
= 1682 264
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
imp 262 1687
imp 1688 89
imp 1681 1689
imp 271 1690
all 1691
all 1692
all 1693
all 1694
all 1695
= 216 112
imp 1697 89
all 1698
imp 1699 89
= 59 127
imp 1701 89
all 1702
imp 1703 89
imp 1503 1704
imp 1468 1705
all 1706
= 5 264
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 262 1712
imp 1713 89
= 169 251
imp 1715 89
all 1716
imp 1717 89
* 168 436
s 1719
= 7 1720
imp 1721 89
all 1722
imp 1723 89
* 1 1720
+ 1725 5
= 564 1726
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
imp 1724 1731
imp 1732 89
= 112 1726
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
imp 1724 1738
imp 1739 89
imp 1733 1740
imp 1718 1741
all 1742
all 1743
imp 1744 89
imp 1714 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1503 1750
imp 1707 1751
imp 1700 1752
all 1753
all 1754
all 1755
all 1756
imp 339 1586
all 1758
all 1759
all 1760
all 1761
imp 200 1601
all 1763
all 1764
= 400 252
imp 1766 89
all 1767
imp 1768 89
* 234 5
+ 1770 112
= 1771 251
* 234 1
+ 1773 17
= 1774 251
imp 1775 204
imp 1772 1776
imp 1769 1777
all 1778
all 1779
all 1780
all 1781
all 1782
all 1783
= 169 232
imp 1785 89
all 1786
imp 1787 89
+ 1526 17
= 1789 127
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
imp 1788 1794
imp 1795 89
= 1527 127
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1525 1801
imp 1802 89
imp 1803 104
imp 1796 1804
all 1805
all 1806
all 1807
all 1808
imp 339 1548
all 1810
all 1811
all 1812
all 1813
= 7 258
imp 1815 89
all 1816
imp 1817 89
+ 263 5
= 251 1819
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
imp 1818 1824
imp 1825 89
imp 1826 104
imp 271 1827
all 1828
all 1829
all 1830
all 1831
all 1832
= 128 5
imp 1834 89
all 1835
imp 1836 89
* 168 127
s 1838
= 7 1839
imp 1840 89
all 1841
imp 1842 89
* 1 1839
+ 1844 5
= 112 1845
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
imp 1843 1850
imp 1851 89
imp 1733 1852
imp 1718 1853
all 1854
all 1855
imp 1856 89
all 1857
imp 1858 89
imp 1837 1859
imp 1510 1860
imp 1468 1861
all 1862
all 1863
all 1864
all 1865
s 1770
= 233 1867
imp 1868 89
all 1869
imp 1870 89
* 1 1867
+ 1872 112
= 17 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1871 1878
imp 1879 89
= 169 436
imp 1881 89
all 1882
imp 1883 89
* 168 564
s 1885
= 7 1886
imp 1887 89
all 1888
imp 1889 89
* 1 1886
+ 1891 5
= 302 1892
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
imp 1890 1897
imp 1898 89
imp 1899 339
imp 1884 1900
all 1901
all 1902
imp 1903 89
imp 1880 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
all 1912
all 1913
all 1914
all 1915
* 168 302
s 1917
= 7 1918
imp 1919 89
all 1920
imp 1921 89
* 1 1918
+ 1923 5
= 697 1924
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 1922 1929
imp 1930 89
imp 1931 1733
imp 1718 1932
all 1933
all 1934
= 169 112
imp 1936 89
all 1937
imp 1938 89
= 251 1845
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1843 1944
imp 1945 89
imp 1946 1733
imp 1939 1947
imp 1935 1948
all 1949
all 1950
all 1951
all 1952
all 1953
all 1954
all 1955
imp 1884 359
all 1957
all 1958
imp 1880 89
imp 1959 1960
imp 1961 89
imp 1962 89
imp 319 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
= 169 437
imp 1972 89
all 1973
imp 1974 89
imp 1975 359
all 1976
all 1977
* 234 112
s 1979
+ 1980 1
= 1981 237
imp 1982 89
all 1983
imp 1984 89
+ 242 1979
= 17 1986
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
imp 1985 1991
imp 1992 89
imp 1993 89
imp 1978 1994
imp 1995 89
imp 1996 89
imp 319 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 1971 2005
all 2006
all 2007
imp 1971 89
all 2009
imp 2010 89
all 2011
+ 251 112
= 2013 436
= 363 1226
imp 2015 89
all 2016
imp 2017 89
+ 1231 251
= 17 2019
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
imp 2018 2024
imp 2025 89
imp 2026 89
imp 1223 2027
imp 2028 89
imp 2029 89
imp 319 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
= 169 289
imp 2039 89
all 2040
imp 2041 89
imp 2042 359
all 2043
all 2044
s 302
* 2046 5
s 2047
= 400 2048
imp 2049 89
all 2050
imp 2051 89
* 1 2048
+ 2053 127
= 17 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2052 2059
imp 2060 89
imp 2061 89
imp 2045 2062
imp 2063 89
imp 2064 89
imp 319 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
= 127 0
imp 712 2074
* 59 302
= 2076 17
imp 2077 89
imp 464 2078
imp 2079 89
imp 2080 89
imp 789 2081
imp 2082 89
imp 2083 89
imp 755 2084
imp 2085 89
imp 2086 89
imp 720 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 718 2101
imp 2102 89
imp 2075 2103
imp 2104 89
imp 466 2105
imp 464 2106
imp 2073 2107
imp 2038 2108
imp 2014 2109
all 2110
all 2111
all 2112
all 2113
all 2114
all 2115
all 2116
= 7 0
imp 2118 89
all 2119
imp 2120 89
= 51 0
imp 2121 2122
+ 0 112
= 2124 127
= 169 697
imp 2126 89
all 2127
imp 2128 89
imp 2129 359
all 2130
all 2131
* 707 5
s 2133
= 363 2134
imp 2135 89
all 2136
imp 2137 89
* 1 2134
+ 2139 251
= 17 2140
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
imp 2138 2145
imp 2146 89
imp 2147 89
imp 2132 2148
imp 2149 89
imp 2150 89
imp 319 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
= 400 218
imp 2160 89
all 2161
imp 2162 89
+ 223 127
= 17 2164
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
imp 2163 2169
imp 2170 89
imp 2171 89
imp 1443 2172
imp 2173 89
imp 2174 89
imp 319 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
* 59 51
= 2184 17
imp 2185 89
imp 464 2186
imp 2187 89
imp 2188 89
imp 2183 2189
imp 2190 89
imp 2191 89
imp 2159 2192
imp 2193 89
imp 2194 89
imp 2125 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 97 2209
imp 2210 89
imp 2123 2211
imp 2212 89
all 2213
imp 180 2122
+ 127 112
= 2216 127
= 400 2134
imp 2218 89
all 2219
imp 2220 89
+ 2139 127
= 17 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 2221 2227
imp 2228 89
imp 2229 89
imp 2132 2230
imp 2231 89
imp 2232 89
imp 319 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 2189
imp 2242 89
imp 2243 89
imp 2159 2244
imp 2245 89
imp 2246 89
imp 2217 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 92 2261
imp 2262 89
imp 2215 2263
imp 2264 89
all 2265
= 400 848
imp 2267 89
all 2268
imp 2269 89
+ 853 127
= 17 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2270 2276
imp 2277 89
* 252 596
s 2279
= 169 2280
imp 2281 89
all 2282
imp 2283 89
* 1 2280
+ 2285 17
= 364 2286
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
imp 2284 2291
imp 2292 89
imp 2293 950
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2301 526
imp 2302 89
imp 2303 89
imp 271 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 865 2312
all 2313
imp 2314 89
imp 2278 2315
imp 2316 89
imp 2317 89
imp 231 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
* 846 289
s 2327
= 169 2328
imp 2329 89
all 2330
imp 2331 89
* 1 2328
+ 2333 17
= 272 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2332 2339
imp 2340 89
= 882 845
imp 2342 89
all 2343
imp 2344 89
imp 2345 191
+ 845 1
= 2347 846
imp 2348 89
all 2349
imp 2350 89
+ 845 112
= 2352 846
= 169 845
imp 2354 89
all 2355
imp 2356 89
imp 2357 359
all 2358
all 2359
imp 2278 89
imp 2360 2361
imp 2362 89
imp 2363 89
imp 319 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 470
imp 2373 89
imp 2374 89
imp 926 2375
imp 2376 89
imp 2377 89
imp 2353 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2351 2392
imp 2393 89
imp 2346 2394
imp 2395 89
imp 2396 496
imp 2397 89
imp 2398 89
imp 2341 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 826
imp 2408 89
imp 2409 89
imp 2326 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
= 233 901
imp 2418 89
all 2419
imp 2420 89
+ 906 112
= 17 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2421 2427
imp 2428 89
= 7 846
imp 2430 89
all 2431
imp 2432 89
imp 584 950
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 526
imp 2442 89
imp 2443 89
imp 271 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2433 2452
all 2453
imp 2454 89
imp 2429 2455
imp 2456 89
imp 2457 89
imp 231 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
* 252 575
s 2467
= 169 2468
imp 2469 89
all 2470
imp 2471 89
* 1 2468
+ 2473 17
= 596 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
imp 2472 2479
imp 2480 89
imp 2481 950
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 526
imp 2490 89
imp 2491 89
imp 271 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2433 2500
all 2501
imp 2502 89
imp 2429 2503
imp 2504 89
imp 2505 89
imp 231 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
* 252 364
s 2515
= 169 2516
imp 2517 89
all 2518
imp 2519 89
v n17
* 1 2516
+ 2522 17
= 2521 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2520 2528
imp 2529 89
imp 2530 950
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 526
imp 2539 89
imp 2540 89
imp 271 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 865 2549
all 2550
imp 2551 89
imp 2278 2552
imp 2553 89
imp 2554 89
imp 231 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
* 846 272
s 2564
= 169 2565
imp 2566 89
all 2567
imp 2568 89
* 1 2565
+ 2570 17
= 279 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2569 2576
imp 2577 89
imp 2578 2399
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 826
imp 2587 89
imp 2588 89
imp 2563 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2514 2597
imp 256 2312
all 2599
imp 2600 89
imp 250 2601
imp 2602 89
imp 2603 89
imp 231 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
* 252 2521
s 2613
= 169 2614
imp 2615 89
all 2616
imp 2617 89
* 1 2614
+ 2619 17
= 320 2620
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
imp 2618 2625
imp 2626 89
imp 2627 950
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 526
imp 2636 89
imp 2637 89
imp 271 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 568 2646
all 2647
imp 2648 89
imp 563 2649
imp 2650 89
imp 2651 89
imp 231 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
* 437 279
s 2661
= 169 2662
imp 2663 89
all 2664
imp 2665 89
* 1 2662
+ 2667 17
= 304 2668
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
imp 2666 2673
imp 2674 89
= 882 436
imp 2676 89
all 2677
imp 2678 89
imp 2679 191
= 714 846
imp 2681 89
all 2682
imp 2683 89
= 719 846
imp 926 792
imp 2686 89
imp 2687 89
imp 2685 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2684 2702
imp 2703 89
imp 2680 2704
imp 2705 89
imp 2706 496
imp 2707 89
imp 2708 89
imp 2675 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 826
imp 2718 89
imp 2719 89
imp 2660 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2612 2728
all 2729
imp 2530 499
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2738 526
imp 2739 89
imp 2740 89
imp 271 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 256 2749
all 2750
imp 2751 89
imp 250 2752
imp 2753 89
imp 2754 89
imp 231 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
* 252 320
s 2764
= 169 2765
imp 2766 89
all 2767
imp 2768 89
v n19
* 1 2765
+ 2771 17
= 2770 2772
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
imp 2769 2777
imp 2778 89
imp 2779 657
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 526
imp 2788 89
imp 2789 89
imp 271 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 568 2798
all 2799
imp 2800 89
imp 563 2801
imp 2802 89
imp 2803 89
imp 231 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
* 437 304
s 2813
= 169 2814
imp 2815 89
all 2816
imp 2817 89
* 1 2814
+ 2819 17
= 575 2820
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
imp 2818 2825
imp 2826 89
imp 2827 816
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 826
imp 2836 89
imp 2837 89
imp 2812 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2763 2846
all 2847
all 2848
= 320 281
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
imp 278 2854
imp 2855 89
imp 2856 499
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 526
imp 2865 89
imp 2866 89
imp 271 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 256 2875
all 2876
imp 2877 89
imp 250 2878
imp 2879 89
imp 2880 89
imp 231 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
= 598 577
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 574 2894
imp 2895 89
imp 2896 657
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 526
imp 2905 89
imp 2906 89
imp 271 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 568 2915
all 2916
imp 2917 89
imp 563 2918
imp 2919 89
imp 2920 89
imp 231 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
= 596 699
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 696 2934
imp 2935 89
imp 2936 816
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 826
imp 2945 89
imp 2946 89
imp 2929 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2889 2955
all 2956
all 2957
all 2958
hyp
mp 843 2960 2960
spec 842 436 2961
spec 2959 251 2962
spec 2849 846 2963
spec 2730 845 2964
spec 2598 1 2965
mp 2466 2966 2960
+ 0 984
* 846 127
+ 2968 2969
* 1033 112
+ 2970 2971
+ 2972 1031
= 5 2973
* 51 436
+ 0 2975
* 846 251
+ 2976 2977
* 1033 127
+ 2978 2979
* 846 112
+ 2980 2981
= 17 2982
= 112 1
* 51 564
+ 0 2985
* 846 436
+ 2986 2987
* 1033 251
+ 2988 2989
+ 2990 2969
= 13 2991
= 1 17
* 845 302
s 2994
= 363 2995
imp 2996 89
all 2997
imp 2998 89
* 1 2995
+ 3000 251
= 697 3001
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
imp 2999 3006
imp 3007 89
+ 437 1
* 306 302
s 3010
= 3009 3011
imp 3012 89
all 3013
imp 3014 89
* 1 3011
+ 3016 436
= 697 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 3015 3022
imp 3023 89
* 51 302
s 3025
= 708 3026
imp 3027 89
all 3028
imp 3029 89
* 1 3026
+ 3031 564
= 697 3032
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
imp 3030 3037
imp 3038 89
imp 861 2552
imp 3040 89
imp 3041 89
imp 231 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
+ 2046 1
* 51 697
s 3052
= 3051 3053
imp 3054 89
all 3055
imp 3056 89
* 1 3053
+ 3058 302
= 289 3059
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
imp 3057 3064
imp 3065 89
* 306 697
s 3067
= 708 3068
imp 3069 89
all 3070
imp 3071 89
* 1 3068
+ 3073 564
= 289 3074
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
imp 3072 3079
imp 3080 89
* 845 697
s 3082
= 3009 3083
imp 3084 89
all 3085
imp 3086 89
* 1 3083
+ 3088 436
= 289 3089
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
imp 3087 3094
imp 3095 89
= 1 2990
imp 3096 3097
imp 3081 3098
imp 3066 3099
imp 3050 3100
imp 865 2646
all 3102
imp 3103 89
imp 861 3104
imp 3105 89
imp 3106 89
imp 231 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
+ 1224 1
* 51 289
s 3117
= 3116 3118
imp 3119 89
all 3120
imp 3121 89
* 1 3118
+ 3123 697
= 272 3124
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
imp 3122 3129
imp 3130 89
* 306 289
s 3132
= 3051 3133
imp 3134 89
all 3135
imp 3136 89
* 1 3133
+ 3138 302
= 272 3139
imp 3140 89
all 3141
imp 3142 89
imp 3143 89
imp 3137 3144
imp 3145 89
* 845 289
s 3147
= 169 3148
imp 3149 89
all 3150
imp 3151 89
* 1 3148
+ 3153 17
= 272 3154
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 3152 3159
imp 3160 89
+ 0 3025
* 846 564
+ 3162 3163
+ 3164 1034
= 1 3165
imp 3161 3166
imp 3146 3167
imp 3131 3168
imp 3115 3169
all 3170
imp 2779 950
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 526
imp 3180 89
imp 3181 89
imp 271 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 865 3190
all 3191
imp 3192 89
imp 861 3193
imp 3194 89
imp 3195 89
imp 231 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
* 51 272
s 3205
= 291 3206
imp 3207 89
all 3208
imp 3209 89
* 1 3206
+ 3211 289
= 279 3212
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
imp 3210 3217
imp 3218 89
* 306 272
s 3220
= 233 3221
imp 3222 89
all 3223
imp 3224 89
* 1 3221
+ 3226 112
= 279 3227
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 3225 3232
imp 3233 89
* 845 272
s 3235
= 169 3236
imp 3237 89
all 3238
imp 3239 89
* 1 3236
+ 3241 17
= 279 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
imp 3240 3247
imp 3248 89
+ 0 3052
+ 3250 1031
+ 3251 1034
= 1 3252
imp 3249 3253
imp 3234 3254
imp 3219 3255
imp 3204 3256
all 3257
all 3258
* 252 2770
s 3260
= 169 3261
imp 3262 89
all 3263
imp 3264 89
* 1 3261
+ 3266 17
= 598 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3265 3272
imp 3273 89
imp 3274 950
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 526
imp 3283 89
imp 3284 89
imp 271 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 865 3293
all 3294
imp 3295 89
imp 861 3296
imp 3297 89
imp 3298 89
imp 231 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
* 51 279
s 3308
= 400 3309
imp 3310 89
all 3311
imp 3312 89
* 1 3309
+ 3314 127
= 304 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 3313 3320
imp 3321 89
* 306 279
s 3323
= 233 3324
imp 3325 89
all 3326
imp 3327 89
* 1 3324
+ 3329 112
= 304 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 3328 3335
imp 3336 89
* 845 279
s 3338
= 169 3339
imp 3340 89
all 3341
imp 3342 89
* 1 3339
+ 3344 17
= 304 3345
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 3343 3350
imp 3351 89
imp 3352 1036
imp 3337 3353
imp 3322 3354
imp 3307 3355
all 3356
all 3357
all 3358
v n21
= 3360 873
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
imp 871 3365
imp 3366 89
imp 3367 950
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 526
imp 3376 89
imp 3377 89
imp 271 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 865 3386
all 3387
imp 3388 89
imp 861 3389
imp 3390 89
imp 3391 89
imp 231 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
= 575 991
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 989 3405
imp 3406 89
= 575 1006
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 1004 3412
imp 3413 89
= 575 1021
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 1019 3419
imp 3420 89
imp 3421 1036
imp 3414 3422
imp 3407 3423
imp 3400 3424
all 3425
all 3426
all 3427
all 3428
mp 1046 2960 2960
spec 1045 302 3430
spec 3429 564 3431
spec 3359 436 3432
spec 3259 251 3433
spec 3171 127 3434
spec 3101 5 3435
mp 2326 3436 2960
mp 3039 3437 2960
mp 3024 3438 2960
mp 3008 3439 2960
refl 5
law 3441
subst 2993 5 2980 3440 3442
+ 2990 1
= 3444 2991
= 1 5
= 846 0
imp 2345 3447
* 59 846
= 3449 17
imp 3450 89
imp 464 3451
imp 3452 89
imp 3453 89
imp 2372 3454
imp 3455 89
imp 3456 89
imp 926 3457
imp 3458 89
imp 3459 89
imp 2353 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 2351 3474
imp 3475 89
imp 3448 3476
imp 3477 89
* 846 302
s 3479
= 400 3480
imp 3481 89
all 3482
imp 3483 89
* 1 3480
+ 3485 127
= 697 3486
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 3484 3491
imp 3492 89
= 112 59
imp 3494 89
imp 2396 3495
imp 3496 89
imp 3497 89
imp 2578 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
* 846 697
s 3507
= 363 3508
imp 3509 89
all 3510
imp 3511 89
* 1 3508
+ 3513 251
= 289 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3512 3519
imp 3520 89
* 1 127
= 5 3522
imp 2396 3523
imp 3521 3524
imp 3506 3525
* 846 279
s 3527
= 169 3528
imp 3529 89
all 3530
imp 3531 89
* 1 3528
+ 3533 17
= 304 3534
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 3532 3539
imp 3540 89
imp 2396 1049
imp 3542 89
imp 3543 89
imp 3541 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 2396 1169
imp 2341 3553
imp 3552 3554
all 3555
* 846 304
s 3557
= 169 3558
imp 3559 89
all 3560
imp 3561 89
* 1 3558
+ 3563 17
= 575 3564
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
imp 3562 3569
imp 3570 89
imp 3571 3544
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 2578 3553
imp 3579 3580
all 3581
all 3582
* 437 575
s 3584
= 169 3585
imp 3586 89
all 3587
imp 3588 89
* 1 3585
+ 3590 17
= 596 3591
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
imp 3589 3596
imp 3597 89
imp 2706 1049
imp 3599 89
imp 3600 89
imp 3598 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
* 234 279
s 3610
= 169 3611
imp 3612 89
all 3613
imp 3614 89
* 1 3611
+ 3616 17
= 304 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 3615 3622
imp 3623 89
= 882 127
imp 3625 89
all 3626
imp 3627 89
imp 3628 191
= 128 846
imp 3630 89
all 3631
imp 3632 89
= 1085 846
imp 926 1147
imp 3635 89
imp 3636 89
imp 3634 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3633 3651
imp 3652 89
imp 3629 3653
imp 3654 89
imp 3655 1169
imp 3624 3656
imp 3609 3657
all 3658
all 3659
all 3660
* 437 596
s 3662
= 169 3663
imp 3664 89
all 3665
imp 3666 89
* 1 3663
+ 3668 17
= 364 3669
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
imp 3667 3674
imp 3675 89
imp 3676 1052
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
* 234 304
s 3685
= 169 3686
imp 3687 89
all 3688
imp 3689 89
* 1 3686
+ 3691 17
= 575 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3690 3697
imp 3698 89
imp 3699 1170
imp 3684 3700
all 3701
all 3702
all 3703
all 3704
= 2521 699
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
imp 696 3710
imp 3711 89
imp 3712 1052
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
= 596 1068
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 1066 3725
imp 3726 89
imp 3727 1170
imp 3720 3728
all 3729
all 3730
all 3731
all 3732
all 3733
mp 1179 2960 2960
spec 1178 302 3735
spec 3734 564 3736
spec 3705 846 3737
spec 3661 845 3738
spec 3583 1 3739
spec 3556 112 3740
spec 3526 846 3741
mp 2407 3742 2960
mp 3493 3743 2960
+ 845 51
= 3745 1
+ 51 51
+ 51 3747
+ 51 3748
= 1 846
= 846 1
+ 3748 51
= 3752 1
+ 3747 51
+ 51 3754
= 3755 216
+ 3747 1
+ 51 216
= 3757 3758
+ 51 5
+ 3760 1
+ 51 8
= 3761 3762
all 3763
spec 23 51 2960
spec 3764 51 3765
spec 3759 51 3766
refl 3755
law 3768
subst 3756 3754 3748 3767 3769
+ 3748 1
+ 51 3757
= 3771 3772
spec 3764 3747 3765
spec 3773 51 3774
subst 3753 3755 3749 3770 3775
s 3748
= 1 3752
+ 3748 0
s 3779
= 3780 193
add0 3748
law 3782
refl 3780
law 3784
subst 3781 3779 3748 3783 3785
addS 3748 0
law 3787
subst 3753 3780 3777 3786 3788
refl 3752
law 3790
subst 3778 3752 3777 3789 3791
= 846 193
= 845 1
s 3747
= 1 3754
= 3754 1
+ 3747 0
s 3798
= 3799 193
add0 3747
law 3801
refl 3799
law 3803
subst 3800 3798 3747 3802 3804
addS 3747 0
law 3806
subst 3797 3799 3795 3805 3807
refl 3754
law 3809
subst 3796 3754 3795 3808 3810
= 845 193
= 1 3747
= 3747 1
+ 51 0
s 3815
= 3816 193
add0 51
law 3818
refl 3816
law 3820
subst 3817 3815 51 3819 3821
addS 51 0
law 3823
subst 3814 3816 306 3822 3824
refl 3747
law 3826
subst 3813 3747 306 3825 3827
refl 845
law 3829
subst 3812 306 3747 3828 3830
subst 3794 3795 3754 3811 3831
subst 3794 3754 3748 3767 3832
refl 846
law 3834
subst 3793 845 3748 3833 3835
subst 3751 3777 3752 3792 3836
subst 3751 3752 3749 3776 3837
subst 3750 846 3749 3838 3835
+ 1 51
= 3745 3840
refl 3745
law 3842
subst 3841 845 3748 3833 3843
subst 3746 3752 3749 3776 3844
subst 3746 3749 846 3839 3845
+ 846 1
= 3847 845
imp 3848 89
all 3849
imp 3850 89
imp 3851 2122
= 2347 845
imp 3853 89
all 3854
imp 3855 89
= 2352 845
= 363 848
imp 3858 89
all 3859
imp 3860 89
+ 853 251
= 17 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3861 3867
imp 3868 89
imp 3869 89
imp 2360 3870
imp 3871 89
imp 3872 89
imp 319 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 2372 2189
imp 3882 89
imp 3883 89
imp 3881 3884
imp 3885 89
imp 3886 89
imp 3857 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3856 3901
imp 3902 89
imp 3852 3903
imp 3904 89
= 3847 306
imp 3906 89
all 3907
imp 3908 89
= 845 0
imp 3909 3910
= 307 845
imp 3912 89
all 3913
imp 3914 89
+ 306 112
= 3916 845
= 169 306
imp 3918 89
all 3919
imp 3920 89
imp 3921 359
all 3922
all 3923
* 845 5
s 3925
= 400 3926
imp 3927 89
all 3928
imp 3929 89
* 1 3926
+ 3931 127
= 17 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
imp 3930 3937
imp 3938 89
imp 3939 89
imp 3924 3940
imp 3941 89
imp 3942 89
imp 319 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
* 59 845
= 3952 17
imp 3953 89
imp 464 3954
imp 3955 89
imp 3956 89
imp 3951 3957
imp 3958 89
imp 3959 89
imp 3881 3960
imp 3961 89
imp 3962 89
imp 3917 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3915 3977
imp 3978 89
imp 3911 3979
imp 3980 89
imp 3851 191
imp 3881 2375
imp 3983 89
imp 3984 89
imp 3857 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3856 3999
imp 4000 89
imp 3982 4001
imp 4002 89
= 2347 0
imp 2345 4004
+ 845 127
* 59 4006
= 4007 17
imp 4008 89
imp 464 4009
imp 4010 89
imp 4011 89
imp 2372 4012
imp 4013 89
imp 4014 89
imp 926 4015
imp 4016 89
imp 4017 89
imp 2353 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 2351 4032
imp 4033 89
imp 4005 4034
imp 4035 89
imp 4003 4036
imp 3981 4037
imp 3909 1185
imp 3951 1257
imp 4040 89
imp 4041 89
imp 3881 4042
imp 4043 89
imp 4044 89
imp 3917 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 3915 4059
imp 4060 89
imp 4039 4061
imp 4062 89
imp 2345 1357
imp 2372 1405
imp 4065 89
imp 4066 89
imp 926 4067
imp 4068 89
imp 4069 89
imp 2353 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 2351 4084
imp 4085 89
imp 4064 4086
imp 4087 89
imp 4003 4088
imp 4063 4089
all 4090
= 3847 112
imp 4092 89
all 4093
imp 4094 89
imp 4095 1185
= 113 845
imp 4097 89
all 4098
imp 4099 89
= 1191 845
imp 3881 1260
imp 4102 89
imp 4103 89
imp 4101 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4100 4118
imp 4119 89
imp 4096 4120
imp 4121 89
= 3847 232
imp 4123 89
all 4124
imp 4125 89
imp 4126 191
= 233 845
imp 4128 89
all 4129
imp 4130 89
= 1291 845
imp 3881 1330
imp 4133 89
imp 4134 89
imp 4132 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4131 4149
imp 4150 89
imp 4127 4151
imp 4152 89
= 882 232
imp 4154 89
all 4155
imp 4156 89
imp 4157 1357
= 233 846
imp 4159 89
all 4160
imp 4161 89
= 1291 846
imp 926 1408
imp 4164 89
imp 4165 89
imp 4163 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4162 4180
imp 4181 89
imp 4158 4182
imp 4183 89
imp 4153 4184
imp 4122 4185
all 4186
all 4187
mp 1435 2960 2960
spec 1434 845 4189
spec 4188 306 4190
spec 4091 845 4191
spec 4038 51 4192
imp 3909 191
imp 3951 470
imp 4195 89
imp 4196 89
imp 3881 4197
imp 4198 89
imp 4199 89
imp 3917 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 3915 4214
imp 4215 89
imp 4194 4216
imp 4217 89
+ 306 51
= 4219 1
= 1 845
subst 4221 845 3748 3833 3830
= 4219 3840
refl 4219
law 4224
subst 4223 306 3747 3828 4225
subst 4220 3754 3748 3767 4226
subst 4220 3748 845 4222 4227
= 2347 306
imp 4229 89
all 4230
imp 4231 89
imp 4232 2122
= 307 306
imp 4234 89
all 4235
imp 4236 89
= 3916 306
= 363 3926
imp 4239 89
all 4240
imp 4241 89
+ 3931 251
= 17 4243
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
imp 4242 4248
imp 4249 89
imp 4250 89
imp 3924 4251
imp 4252 89
imp 4253 89
imp 319 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 3951 2189
imp 4263 89
imp 4264 89
imp 4262 4265
imp 4266 89
imp 4267 89
imp 4238 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4237 4282
imp 4283 89
imp 4233 4284
imp 4285 89
= 2347 51
imp 4287 89
all 4288
imp 4289 89
= 306 0
imp 4290 4291
= 216 306
imp 4293 89
all 4294
imp 4295 89
+ 51 112
= 4297 306
= 169 51
imp 4299 89
all 4300
imp 4301 89
imp 4302 359
all 4303
all 4304
* 306 5
s 4306
= 400 4307
imp 4308 89
all 4309
imp 4310 89
* 1 4307
+ 4312 127
= 17 4313
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
imp 4311 4318
imp 4319 89
imp 4320 89
imp 4305 4321
imp 4322 89
imp 4323 89
imp 319 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
* 59 306
= 4333 17
imp 4334 89
imp 464 4335
imp 4336 89
imp 4337 89
imp 4332 4338
imp 4339 89
imp 4340 89
imp 4262 4341
imp 4342 89
imp 4343 89
imp 4298 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4296 4358
imp 4359 89
imp 4292 4360
imp 4361 89
imp 4232 191
imp 4262 4197
imp 4364 89
imp 4365 89
imp 4238 4366
imp 4367 89
imp 4368 89
all 4369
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
imp 4237 4380
imp 4381 89
imp 4363 4382
imp 4383 89
= 307 0
imp 3909 4385
+ 306 127
* 59 4387
= 4388 17
imp 4389 89
imp 464 4390
imp 4391 89
imp 4392 89
imp 3951 4393
imp 4394 89
imp 4395 89
imp 3881 4396
imp 4397 89
imp 4398 89
imp 3917 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 3915 4413
imp 4414 89
imp 4386 4415
imp 4416 89
imp 4384 4417
imp 4362 4418
imp 4290 1185
imp 4332 1257
imp 4421 89
imp 4422 89
imp 4262 4423
imp 4424 89
imp 4425 89
imp 4298 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4296 4440
imp 4441 89
imp 4420 4442
imp 4443 89
imp 3909 1357
imp 3951 1405
imp 4446 89
imp 4447 89
imp 3881 4448
imp 4449 89
imp 4450 89
imp 3917 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 3915 4465
imp 4466 89
imp 4445 4467
imp 4468 89
imp 4384 4469
imp 4444 4470
all 4471
= 2347 112
imp 4473 89
all 4474
imp 4475 89
imp 4476 1185
= 113 306
imp 4478 89
all 4479
imp 4480 89
= 1191 306
imp 4262 1260
imp 4483 89
imp 4484 89
imp 4482 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 4481 4499
imp 4500 89
imp 4477 4501
imp 4502 89
= 2347 232
imp 4504 89
all 4505
imp 4506 89
imp 4507 191
= 233 306
imp 4509 89
all 4510
imp 4511 89
= 1291 306
imp 4262 1330
imp 4514 89
imp 4515 89
imp 4513 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4512 4530
imp 4531 89
imp 4508 4532
imp 4533 89
imp 4126 1357
imp 3881 1408
imp 4536 89
imp 4537 89
imp 4132 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4131 4552
imp 4553 89
imp 4535 4554
imp 4555 89
imp 4534 4556
imp 4503 4557
all 4558
all 4559
spec 1434 306 4189
spec 4560 51 4561
spec 4472 306 4562
spec 4419 51 4563
imp 4290 191
imp 4332 470
imp 4566 89
imp 4567 89
imp 4262 4568
imp 4569 89
imp 4570 89
imp 4298 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4296 4585
imp 4586 89
imp 4565 4587
imp 4588 89
= 1 306
refl 306
law 4591
subst 4590 306 3747 3828 4592
= 307 51
imp 4594 89
all 4595
imp 4596 89
imp 4597 2122
= 216 51
imp 4599 89
all 4600
imp 4601 89
= 4297 51
= 363 4307
imp 4604 89
all 4605
imp 4606 89
+ 4312 251
= 17 4608
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
imp 4607 4613
imp 4614 89
imp 4615 89
imp 4305 4616
imp 4617 89
imp 4618 89
imp 319 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4332 2189
imp 4628 89
imp 4629 89
imp 4627 4630
imp 4631 89
imp 4632 89
imp 4603 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4602 4647
imp 4648 89
imp 4598 4649
imp 4650 89
imp 4385 89
all 4652
imp 4653 89
imp 4654 2122
= 2 51
imp 4656 89
all 4657
imp 4658 89
= 2124 51
imp 4627 2192
imp 4661 89
imp 4662 89
imp 4660 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4659 4677
imp 4678 89
imp 4655 4679
imp 4680 89
imp 4597 191
imp 4627 4568
imp 4683 89
imp 4684 89
imp 4603 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4602 4699
imp 4700 89
imp 4682 4701
imp 4702 89
= 216 0
imp 4290 4704
+ 51 127
* 59 4706
= 4707 17
imp 4708 89
imp 464 4709
imp 4710 89
imp 4711 89
imp 4332 4712
imp 4713 89
imp 4714 89
imp 4262 4715
imp 4716 89
imp 4717 89
imp 4298 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4296 4732
imp 4733 89
imp 4705 4734
imp 4735 89
imp 4703 4736
imp 4681 4737
imp 4654 1185
imp 2183 1257
imp 4740 89
imp 4741 89
imp 4627 4742
imp 4743 89
imp 4744 89
imp 4660 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4659 4759
imp 4760 89
imp 4739 4761
imp 4762 89
imp 4290 1357
imp 4332 1405
imp 4765 89
imp 4766 89
imp 4262 4767
imp 4768 89
imp 4769 89
imp 4298 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4296 4784
imp 4785 89
imp 4764 4786
imp 4787 89
imp 4703 4788
imp 4763 4789
all 4790
= 307 112
imp 4792 89
all 4793
imp 4794 89
imp 4795 1185
= 113 51
imp 4797 89
all 4798
imp 4799 89
= 1191 51
imp 4627 1260
imp 4802 89
imp 4803 89
imp 4801 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4800 4818
imp 4819 89
imp 4796 4820
imp 4821 89
= 307 232
imp 4823 89
all 4824
imp 4825 89
imp 4826 191
= 233 51
imp 4828 89
all 4829
imp 4830 89
= 1291 51
imp 4627 1330
imp 4833 89
imp 4834 89
imp 4832 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4831 4849
imp 4850 89
imp 4827 4851
imp 4852 89
imp 4507 1357
imp 4262 1408
imp 4855 89
imp 4856 89
imp 4513 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4512 4871
imp 4872 89
imp 4854 4873
imp 4874 89
imp 4853 4875
imp 4822 4876
all 4877
all 4878
spec 1434 51 4189
spec 4879 0 4880
spec 4791 51 4881
spec 4738 51 4882
spec 2213 51 2960
mp 4681 4883 4884
spec 2265 51 2960
mp 4651 4885 4886
subst 4589 3747 306 4593 4887
mp 4362 4564 4888
spec 2265 306 2960
mp 4286 4889 4890
subst 4218 4219 845 4228 4891
mp 3981 4193 4892
spec 2265 845 2960
mp 3905 4893 4894
subst 2396 3745 846 3846 4895
mp 3478 3744 4896
refl 1
law 4898
subst 3446 1 2981 4897 4899
refl 2982
law 4901
subst 3445 2981 1 4900 4902
subst 2992 2980 5 3443 4903
subst 2984 8 2982 4904 2960
intro 4905
mp 825 2960 2960
intro 4907
intro 4908
mp 2408 2960 4909
intro 4910
dne 4911
mp 825 4906 4912
intro 4913
mp 2407 2960 2960
intro 4915
intro 4916
mp 2408 2960 4917
intro 4918
dne 4919
mp 2407 4914 4920
intro 4921
mp 2409 2960 2960
intro 4923
intro 4924
mp 2411 2960 4925
intro 4926
dne 4927
mp 2409 4922 4928
intro 4929
mp 2326 2960 2960
intro 4931
intro 4932
mp 2411 2960 4933
intro 4934
dne 4935
mp 2326 4930 4936
intro 4937
mp 2412 4938 2960
mp 2983 2960 4939
intro 4940
gen 4941
mp 2414 2960 4942
intro 4943
dne 4944
mp 2974 2960 4945
intro 4946
gen 4947
mp 2417 2967 4948
intro 4949
dne 4950
intro 4951
intro 4952
intro 4953
intro 4954
intro 4955
gen 4956
gen 4957
gen 4958
gen 4959
gen 4960
gen 4961
gen 4962
intro 4963
intro 4964
intro 4965
intro 4966
intro 4967
spec 2011 1 2960
= 169 17
imp 4970 89
all 4971
imp 4972 89
imp 4973 2122
= 25 17
imp 4975 89
all 4976
imp 4977 89
= 2013 251
= 363 2048
imp 4980 89
all 4981
imp 4982 89
+ 2053 251
= 17 4984
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 4983 4989
imp 4990 89
imp 4991 89
imp 2045 4992
imp 4993 89
imp 4994 89
imp 319 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 2073 2189
imp 5004 89
imp 5005 89
imp 5003 5006
imp 5007 89
imp 5008 89
imp 4979 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
imp 4978 5023
imp 5024 89
imp 4974 5025
imp 5026 89
* 52 51
= 5028 1
+ 5 0
= 5030 5
+ 17 0
= 5032 17
= 169 564
imp 5034 89
all 5035
imp 5036 89
imp 5037 359
all 5038
all 5039
* 252 5
s 5041
= 400 5042
imp 5043 89
all 5044
imp 5045 89
* 1 5042
+ 5047 127
= 17 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 5046 5053
imp 5054 89
imp 5055 89
imp 5040 5056
imp 5057 89
imp 5058 89
imp 319 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
= 233 218
imp 5068 89
all 5069
imp 5070 89
+ 223 112
= 17 5072
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
imp 5071 5077
imp 5078 89
imp 5079 89
imp 1443 5080
imp 5081 89
imp 5082 89
imp 319 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
= 2184 5
= 233 112
imp 5093 89
all 5094
imp 5095 89
imp 5096 2122
= 113 112
imp 5098 89
all 5099
imp 5100 89
= 1191 436
imp 1251 2189
imp 5103 89
imp 5104 89
imp 2038 5105
imp 5106 89
imp 5107 89
imp 5102 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
all 5120
imp 5121 89
imp 5101 5122
imp 5123 89
imp 5097 5124
imp 5125 89
imp 5092 5126
imp 5091 5127
imp 5067 5128
imp 5067 5129
imp 5033 5130
+ 112 0
= 5132 112
= 363 439
imp 5134 89
all 5135
imp 5136 89
+ 444 251
= 17 5138
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
imp 5137 5143
imp 5144 89
imp 5145 89
imp 435 5146
imp 5147 89
imp 5148 89
imp 319 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 563 89
imp 435 5158
imp 5159 89
imp 5160 89
imp 319 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
= 400 127
imp 5170 89
all 5171
imp 5172 89
imp 5173 2122
= 128 127
imp 5175 89
all 5176
imp 5177 89
= 1085 564
imp 1144 2189
imp 5180 89
imp 5181 89
imp 1216 5182
imp 5183 89
imp 5184 89
imp 5179 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5178 5199
imp 5200 89
imp 5174 5201
imp 5202 89
imp 2185 5203
imp 5091 5204
imp 5169 5205
imp 5157 5206
imp 5133 5207
all 5208
+ 127 0
= 5210 127
= 363 251
imp 5212 89
all 5213
imp 5214 89
imp 5215 2122
= 297 251
imp 5217 89
all 5218
imp 5219 89
= 303 302
imp 428 2189
imp 5222 89
imp 5223 89
imp 1110 5224
imp 5225 89
imp 5226 89
imp 5221 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5220 5241
imp 5242 89
imp 5216 5243
imp 5244 89
imp 2185 5245
imp 5091 5246
imp 2241 5247
imp 2159 5248
imp 5211 5249
all 5250
all 5251
= 3009 436
imp 5253 89
all 5254
imp 5255 89
imp 5256 2122
= 714 436
imp 5258 89
all 5259
imp 5260 89
= 719 697
= 363 764
imp 5263 89
all 5264
imp 5265 89
+ 769 251
= 17 5267
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
imp 5266 5272
imp 5273 89
imp 5274 89
imp 762 5275
imp 5276 89
imp 5277 89
imp 319 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 789 2189
imp 5287 89
imp 5288 89
imp 5286 5289
imp 5290 89
imp 5291 89
imp 5262 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 5261 5306
imp 5307 89
imp 5257 5308
imp 5309 89
imp 2185 5310
imp 464 5311
imp 2073 5312
imp 5003 5313
imp 4979 5314
all 5315
all 5316
all 5317
= 708 564
imp 5319 89
all 5320
imp 5321 89
imp 5322 2074
+ 564 1
= 5324 564
imp 5325 89
all 5326
imp 5327 89
+ 289 112
= 5329 289
= 400 730
imp 5331 89
all 5332
imp 5333 89
+ 735 127
= 17 5335
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 5334 5340
imp 5341 89
imp 5342 89
imp 727 5343
imp 5344 89
imp 5345 89
imp 319 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 5354 2081
imp 5355 89
imp 5356 89
imp 755 5357
imp 5358 89
imp 5359 89
imp 5330 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 5328 5374
imp 5375 89
imp 5323 5376
imp 5377 89
imp 466 5378
imp 464 5379
imp 1251 5380
imp 2038 5381
imp 5102 5382
all 5383
all 5384
all 5385
all 5386
= 2013 564
= 3051 436
imp 5389 89
all 5390
imp 5391 89
imp 5392 2074
= 714 302
imp 5394 89
all 5395
imp 5396 89
= 719 272
= 169 364
imp 5399 89
all 5400
imp 5401 89
imp 5402 359
all 5403
all 5404
s 575
* 5406 5
s 5407
= 363 5408
imp 5409 89
all 5410
imp 5411 89
* 1 5408
+ 5413 251
= 17 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 5412 5419
imp 5420 89
imp 5421 89
imp 5405 5422
imp 5423 89
imp 5424 89
imp 319 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 2084
imp 5434 89
imp 5435 89
imp 5398 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 5397 5450
imp 5451 89
imp 5393 5452
imp 5453 89
imp 466 5454
imp 464 5455
imp 2073 5456
imp 1216 5457
imp 5388 5458
all 5459
all 5460
all 5461
all 5462
all 5463
spec 2116 5 2960
spec 5464 5 5465
spec 5387 51 5466
spec 5318 0 5467
spec 5252 1 5468
spec 5209 1 5469
spec 5131 51 5470
add0 5
law 5472
mp 5031 5471 5473
mp 1971 5474 2960
mp 1971 5475 2960
mp 1455 5476 2960
* 5 51
* 5478 51
= 5479 1
spec 53 1 2960
= 5479 52
refl 5028
law 5483
subst 5482 52 1 5481 5484
subst 5480 52 1 5481 5485
mp 5029 5477 5486
mp 5027 2960 5487
intro 5488
gen 5489
mp 2010 4969 5490
intro 5491
dne 5492
gen 5493
mp 2266 4968 5494
intro 5495
imp 1440 2122
= 2 17
imp 5498 89
all 5499
imp 5500 89
= 2124 251
imp 5003 2192
imp 5503 89
imp 5504 89
imp 5502 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5501 5519
imp 5520 89
imp 5497 5521
imp 5522 89
* 55 51
= 5524 1
+ 0 5
= 5526 5
+ 0 17
= 5528 17
= 233 5042
imp 5530 89
all 5531
imp 5532 89
+ 5047 112
= 17 5534
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
imp 5533 5539
imp 5540 89
imp 5541 89
imp 5040 5542
imp 5543 89
imp 5544 89
imp 319 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
= 5524 5
= 233 0
imp 5555 89
all 5556
imp 5557 89
imp 5558 2122
= 2 112
imp 5560 89
all 5561
imp 5562 89
= 2124 436
imp 2038 2192
imp 5565 89
imp 5566 89
imp 5564 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5563 5581
imp 5582 89
imp 5559 5583
imp 5584 89
imp 5554 5585
imp 5553 5586
imp 1455 5587
imp 5067 5588
imp 5529 5589
= 2124 112
= 400 0
imp 5592 89
all 5593
imp 5594 89
imp 5595 2122
= 2 127
imp 5597 89
all 5598
imp 5599 89
= 2124 564
imp 1216 2192
imp 5602 89
imp 5603 89
imp 5601 5604
imp 5605 89
imp 5606 89
all 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5600 5618
imp 5619 89
imp 5596 5620
imp 5621 89
imp 2185 5622
imp 464 5623
imp 2183 5624
imp 5157 5625
imp 5591 5626
all 5627
+ 0 127
= 5629 127
= 233 2134
imp 5631 89
all 5632
imp 5633 89
+ 2139 112
= 17 5635
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
imp 5634 5640
imp 5641 89
imp 5642 89
imp 2132 5643
imp 5644 89
imp 5645 89
imp 319 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
= 363 0
imp 5655 89
all 5656
imp 5657 89
imp 5658 2122
= 2 251
imp 5660 89
all 5661
imp 5662 89
= 2124 302
imp 1110 2192
imp 5665 89
imp 5666 89
imp 5664 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5663 5681
imp 5682 89
imp 5659 5683
imp 5684 89
imp 2185 5685
imp 5654 5686
imp 2183 5687
imp 2159 5688
imp 5630 5689
all 5690
all 5691
= 3009 0
imp 5693 89
all 5694
imp 5695 89
imp 5696 2122
= 2 436
imp 5698 89
all 5699
imp 5700 89
= 2124 697
imp 5286 2192
imp 5703 89
imp 5704 89
imp 5702 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
all 5717
imp 5718 89
imp 5701 5719
imp 5720 89
imp 5697 5721
imp 5722 89
imp 2185 5723
imp 464 5724
imp 2183 5725
imp 5003 5726
imp 5502 5727
all 5728
all 5729
all 5730
= 708 0
imp 5732 89
all 5733
imp 5734 89
imp 5735 2074
= 2 564
imp 5737 89
all 5738
imp 5739 89
= 2124 289
imp 2183 2081
imp 5742 89
imp 5743 89
imp 755 5744
imp 5745 89
imp 5746 89
imp 5741 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5740 5761
imp 5762 89
imp 5736 5763
imp 5764 89
imp 466 5765
imp 464 5766
imp 2183 5767
imp 2038 5768
imp 5564 5769
all 5770
all 5771
all 5772
all 5773
spec 5464 0 5465
spec 5774 51 5775
spec 5731 5 5776
spec 5692 1 5777
spec 5628 51 5778
spec 5590 1 5779
spec 3 5 2960
mp 5527 5780 5781
mp 1971 5782 2960
mp 1455 5783 2960
mp 1971 5784 2960
* 217 51
= 5786 1
= 5786 52
spec 56 1 2960
refl 5524
law 5790
subst 5788 55 1 5789 5791
subst 5787 52 1 5481 5792
mp 5525 5785 5793
mp 5523 2960 5794
intro 5795
gen 5796
mp 2010 4969 5797
intro 5798
dne 5799
gen 5800
mp 2214 5496 5801
intro 5802
spec 181 436 2960
= 3051 564
imp 5805 89
all 5806
imp 5807 89
= 5324 5
imp 5809 89
all 5810
imp 5811 89
= 3051 5
imp 5813 89
all 5814
imp 5815 89
imp 5812 5816
imp 5808 5817
= 3116 17
imp 5819 89
all 5820
imp 5821 89
= 3116 5
imp 5823 89
all 5824
imp 5825 89
imp 108 5826
imp 5822 5827
all 5828
spec 125 437 2960
spec 5829 251 5830
spec 5818 436 5831
mp 712 5832 2960
spec 716 112 2960
mp 2014 5834 2960
intro 5835
mp 718 5833 5836
mp 5322 5804 5837
intro 5838
dne 5839
intro 5840
mp 2075 2960 5841
+ 302 436
= 5843 697
= 233 1226
imp 5845 89
all 5846
imp 5847 89
+ 1231 112
= 17 5849
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 5848 5854
imp 5855 89
imp 5856 89
imp 1223 5857
imp 5858 89
imp 5859 89
imp 319 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
* 59 564
= 5869 17
imp 5870 89
imp 5868 5871
imp 5872 89
imp 5873 89
imp 428 5874
imp 5875 89
imp 5876 89
imp 5286 5877
imp 5878 89
imp 5879 89
imp 5844 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
spec 2099 112 2960
+ 564 251
= 5893 302
= 708 403
imp 5895 89
all 5896
imp 5897 89
+ 408 564
= 17 5899
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 5898 5904
imp 5905 89
imp 5906 89
imp 399 5907
imp 5908 89
imp 5909 89
imp 319 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
= 233 2048
imp 5919 89
all 5920
imp 5921 89
+ 2053 112
= 17 5923
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
imp 5922 5928
imp 5929 89
imp 5930 89
imp 2045 5931
imp 5932 89
imp 5933 89
imp 319 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
* 59 436
= 5943 127
imp 5944 89
imp 5942 5945
imp 5946 89
imp 5947 89
imp 1144 5948
imp 5949 89
imp 5950 89
imp 5918 5951
imp 5952 89
imp 5953 89
imp 5894 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
spec 5889 17 2960
+ 436 127
= 5964 564
= 3009 1119
imp 5966 89
all 5967
imp 5968 89
+ 1124 436
= 17 5970
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
imp 5969 5975
imp 5976 89
imp 5977 89
imp 1117 5978
imp 5979 89
imp 5980 89
imp 319 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
all 5987
imp 5988 89
* 70 251
= 5990 112
imp 5991 89
imp 5654 5992
imp 5993 89
imp 5994 89
imp 2038 5995
imp 5996 89
imp 5997 89
imp 5989 5998
imp 5999 89
imp 6000 89
imp 5965 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
spec 5960 5 2960
imp 2073 470
imp 6008 89
imp 6009 89
imp 2038 6010
imp 6011 89
imp 6012 89
imp 2014 6013
imp 6014 89
spec 6004 1 2960
mp 2014 2960 2960
mp 2038 2960 2960
mp 2073 2960 2960
mp 464 2960 2960
mp 466 6020 2960
intro 6021
mp 469 6019 6022
intro 6023
mp 6009 6018 6024
intro 6025
mp 6012 6017 6026
intro 6027
mp 6015 6016 6028
intro 6029
mp 6006 6007 6030
intro 6031
mp 5962 5963 6032
intro 6033
mp 5891 5892 6034
intro 6035
intro 6036
mp 2102 5842 6037
intro 6038
intro 6039
intro 6040
intro 6041
intro 6042
intro 6043
gen 6044
gen 6045
gen 6046
gen 6047
gen 6048
gen 6049
gen 6050
mp 2117 5803 6051
intro 6052
imp 250 89
imp 1978 6054
imp 6055 89
imp 6056 89
imp 319 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 2011 6068
all 6069
imp 5091 89
all 6071
imp 6072 89
ind 2011
spec 6071 51 2960
mp 1455 6075 2960
intro 6076
mp 6073 6074 6077
= 169 707
imp 6079 89
all 6080
imp 6081 89
imp 6082 359
all 6083
all 6084
s 252
* 6086 5
s 6087
= 233 6088
imp 6089 89
all 6090
imp 6091 89
* 1 6088
+ 6093 112
= 17 6094
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 6092 6099
imp 6100 89
imp 6101 89
imp 6085 6102
imp 6103 89
imp 6104 89
imp 319 6105
imp 6106 89
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
spec 6114 58 2960
* 252 112
s 6118
+ 6119 1
= 6120 6088
imp 6121 89
all 6122
imp 6123 89
+ 6093 6118
= 17 6125
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
imp 6124 6130
imp 6131 89
imp 6132 89
imp 6085 6133
imp 6134 89
imp 6135 89
imp 319 6136
imp 6137 89
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 5553 6144
spec 2007 5 2960
spec 6145 1 6146
mp 1971 6147 2960
mp 2005 6117 6148
intro 6149
mp 6116 2960 6150
intro 6151
gen 6152
mp 2010 2960 6153
intro 6154
dne 6155
intro 6156
gen 6157
mp 6070 6078 6158
mp 2012 6053 6159
intro 6160
* 252 127
s 6162
+ 6163 1
= 6164 6088
imp 6165 89
all 6166
imp 6167 89
+ 6093 6162
= 17 6169
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
imp 6168 6174
imp 6175 89
imp 6176 89
imp 6085 6177
imp 6178 89
imp 6179 89
imp 319 6180
imp 6181 89
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
all 6186
imp 6187 89
= 169 2046
imp 6189 89
all 6190
imp 6191 89
imp 6192 359
all 6193
all 6194
* 437 251
s 6196
+ 6197 1
s 437
* 6199 5
s 6200
= 6198 6201
imp 6202 89
all 6203
imp 6204 89
* 1 6201
+ 6206 6196
= 17 6207
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
imp 6205 6212
imp 6213 89
imp 6214 89
imp 6195 6215
imp 6216 89
imp 6217 89
imp 319 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
= 7 1603
imp 6227 89
all 6228
imp 6229 89
* 1 1603
+ 6231 5
= 436 6232
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
imp 6230 6237
imp 6238 89
imp 6239 339
imp 6192 6240
all 6241
all 6242
imp 6243 89
imp 6214 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
all 6250
s 707
* 6252 5
s 6253
= 233 6254
imp 6255 89
all 6256
imp 6257 89
* 1 6254
+ 6259 112
= 17 6260
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
imp 6258 6265
imp 6266 89
= 169 1224
imp 6268 89
all 6269
imp 6270 89
imp 1733 339
imp 6271 6272
all 6273
all 6274
imp 6275 89
imp 6267 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
* 232 17
= 697 1892
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
imp 1890 6290
imp 6291 89
imp 6292 339
imp 1884 6293
all 6294
all 6295
imp 6296 89
imp 1880 6297
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
all 6305
all 6306
spec 1915 5 2960
spec 6307 1 6308
spec 1913 232 6309
spec 6284 6285 6310
imp 6271 359
all 6312
all 6313
* 707 436
s 6315
+ 6316 1
= 6317 6254
imp 6318 89
all 6319
imp 6320 89
+ 6259 6315
= 17 6322
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
imp 6321 6327
imp 6328 89
imp 6329 89
imp 6314 6330
imp 6331 89
imp 6332 89
imp 319 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
= 169 290
imp 6342 89
all 6343
imp 6344 89
imp 6345 359
all 6346
all 6347
* 2046 564
s 6349
+ 6350 1
s 2046
* 6352 5
s 6353
= 6351 6354
imp 6355 89
all 6356
imp 6357 89
* 1 6354
+ 6359 6349
= 17 6360
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
imp 6358 6365
imp 6366 89
imp 6367 89
imp 6348 6368
imp 6369 89
imp 6370 89
imp 319 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
= 112 312
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
imp 311 6384
imp 6385 89
= 251 332
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
imp 330 6391
imp 6392 89
= 251 351
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
imp 349 6398
imp 6399 89
imp 6393 6400
imp 6271 6401
all 6402
all 6403
= 112 6322
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
imp 6321 6409
imp 6410 89
imp 6411 89
imp 6404 6412
imp 6413 89
imp 6414 89
imp 6386 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
spec 6377 5 2960
spec 6418 1 2960
s 1029
= 307 6423
imp 6424 89
all 6425
imp 6426 89
* 1 6423
+ 6428 51
= 127 6429
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
imp 6427 6434
imp 6435 89
= 216 437
imp 6437 89
all 6438
imp 6439 89
= 216 707
imp 6441 89
all 6442
imp 6443 89
* 51 127
s 6445
= 7 6446
imp 6447 89
all 6448
imp 6449 89
* 1 6446
+ 6451 5
= 251 6452
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
imp 6450 6457
imp 6458 89
* 51 17
s 6460
= 7 6461
imp 6462 89
all 6463
imp 6464 89
* 1 6461
+ 6466 5
= 112 6467
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
imp 6465 6472
imp 6473 89
imp 6459 6474
imp 6444 6475
spec 6242 0 2960
spec 6476 51 6477
spec 1459 251 2960
mp 6440 6478 6479
mp 6436 6480 2960
mp 319 2960 6481
= 5 564
imp 6483 89
* 343 251
s 6485
= 342 6486
imp 6487 89
all 6488
imp 6489 89
* 1 6486
+ 6491 340
= 436 6492
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
imp 6490 6497
imp 6498 89
+ 343 1
= 6500 2046
imp 6501 89
all 6502
imp 6503 89
+ 510 1
= 6505 1224
imp 6506 89
all 6507
imp 6508 89
* 510 436
s 6510
= 7 6511
imp 6512 89
all 6513
imp 6514 89
* 1 6511
+ 6516 5
= 564 6517
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
imp 6515 6522
imp 6523 89
= 7 512
imp 6525 89
all 6526
imp 6527 89
+ 517 5
= 251 6529
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
imp 6528 6534
imp 6535 89
imp 6524 6536
imp 6509 6537
imp 1899 6239
imp 6345 6539
all 6540
spec 6541 6 2960
spec 6538 58 6542
= 233 5
imp 6544 89
all 6545
imp 6546 89
= 6505 6
imp 6548 89
all 6549
imp 6550 89
imp 6547 6551
spec 175 6 2960
spec 6552 564 6553
mp 432 6554 2960
mp 6504 6543 6555
= 233 697
imp 6557 89
all 6558
imp 6559 89
* 232 436
s 6561
= 7 6562
imp 6563 89
all 6564
imp 6565 89
* 1 6562
+ 6567 5
= 564 6568
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
imp 6566 6573
imp 6574 89
* 232 5
s 6576
+ 6577 1
= 6578 6511
imp 6579 89
all 6580
imp 6581 89
+ 6516 6576
= 564 6583
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
imp 6582 6588
imp 6589 89
imp 6575 6590
imp 6560 6591
* 343 564
s 6593
= 342 6594
imp 6595 89
all 6596
imp 6597 89
* 1 6594
+ 6599 340
= 302 6600
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
imp 6598 6605
imp 6606 89
imp 1899 6607
imp 2042 6608
all 6609
spec 6610 5 2960
spec 6592 1 6611
mp 432 6612 2960
all 6541
imp 1296 1932
all 6615
all 6616
= 233 1224
imp 6618 89
all 6619
imp 6620 89
imp 1826 6575
imp 6621 6622
imp 6617 6623
* 168 697
s 6625
= 7 6626
imp 6627 89
all 6628
imp 6629 89
* 1 6626
+ 6631 5
= 289 6632
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
imp 6630 6637
imp 6638 89
imp 6639 1899
imp 1367 6640
all 6641
all 6642
imp 6239 1899
imp 6345 6644
imp 6643 6645
all 6646
* 168 289
s 6648
= 7 6649
imp 6650 89
all 6651
imp 6652 89
* 1 6649
+ 6654 5
= 272 6655
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
imp 6653 6660
imp 6661 89
imp 6662 1931
imp 1718 6663
all 6664
all 6665
imp 1733 1931
imp 1939 6667
imp 6666 6668
all 6669
all 6670
* 168 272
s 6672
= 7 6673
imp 6674 89
all 6675
imp 6676 89
* 1 6673
+ 6678 5
= 279 6679
imp 6680 89
all 6681
imp 6682 89
imp 6683 89
imp 6677 6684
imp 6685 89
= 289 1726
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
imp 1724 6691
imp 6692 89
imp 6686 6693
imp 1718 6694
all 6695
all 6696
= 302 1845
imp 6698 89
all 6699
imp 6700 89
imp 6701 89
imp 1843 6702
imp 6703 89
imp 6704 6639
imp 1939 6705
imp 6697 6706
all 6707
all 6708
all 6709
* 168 279
s 6711
= 7 6712
imp 6713 89
all 6714
imp 6715 89
* 1 6712
+ 6717 5
= 304 6718
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
imp 6716 6723
imp 6724 89
imp 6725 1733
imp 1718 6726
all 6727
all 6728
imp 1946 6662
imp 1939 6730
imp 6729 6731
all 6732
all 6733
all 6734
all 6735
= 575 1924
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
imp 1922 6741
imp 6742 89
imp 6743 1733
imp 1718 6744
all 6745
all 6746
= 279 1726
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
imp 1724 6752
imp 6753 89
imp 1946 6754
imp 1939 6755
imp 6747 6756
all 6757
all 6758
all 6759
all 6760
all 6761
spec 1955 251 2960
spec 6762 127 6763
spec 6736 112 6764
spec 6710 17 6765
spec 6671 707 6766
spec 6647 5 6767
spec 6624 1 6768
mp 6614 6769 2960
mp 6192 6770 2960
mp 339 6771 2960
mp 6239 6613 6772
mp 6499 6556 6773
intro 6774
= 25 302
imp 6776 89
all 6777
imp 6778 89
= 17 1
imp 6780 89
imp 6781 6547
imp 121 6782
spec 210 5 2960
spec 6783 564 6784
= 233 6
imp 6786 89
all 6787
imp 6788 89
imp 6789 121
spec 1491 5 2960
spec 6790 564 6791
mp 6192 6792 2960
mp 6779 6785 6793
mp 6484 6794 2960
mp 432 6775 6795
mp 358 2960 6796
intro 6797
* 6 17
s 6799
+ 6800 1
s 6
* 6802 127
s 6803
= 6801 6804
imp 6805 89
all 6806
imp 6807 89
* 1 6804
+ 6809 6799
= 251 6810
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
imp 6808 6815
imp 6816 89
subst 2993 5 564 2960 3442
+ 1226 1
* 1300 127
s 6820
= 6819 6821
imp 6822 89
all 6823
imp 6824 89
* 1 6821
+ 6826 1225
= 251 6827
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 6825 6832
imp 6833 89
* 2046 112
s 6835
= 7 6836
imp 6837 89
all 6838
imp 6839 89
* 1 6836
+ 6841 5
= 127 6842
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
imp 6840 6847
imp 6848 89
= 708 6836
imp 6850 89
all 6851
imp 6852 89
+ 6841 564
= 127 6854
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
imp 6853 6859
imp 6860 89
* 1224 127
s 6862
= 3051 6863
imp 6864 89
all 6865
imp 6866 89
* 1 6863
+ 6868 302
= 251 6869
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
imp 6867 6874
imp 6875 89
= 7 6863
imp 6877 89
all 6878
imp 6879 89
+ 6868 5
= 251 6881
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
imp 6880 6886
imp 6887 89
= 564 1
imp 6888 6889
imp 6876 6890
* 290 251
s 6892
= 169 6893
imp 6894 89
all 6895
imp 6896 89
* 1 6893
+ 6898 17
= 436 6899
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
imp 6897 6904
imp 6905 89
= 7 6893
imp 6907 89
all 6908
imp 6909 89
+ 6898 5
= 436 6911
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
imp 6910 6916
imp 6917 89
imp 6918 104
imp 6906 6919
all 6920
= 169 6562
imp 6922 89
all 6923
imp 6924 89
+ 6567 17
= 564 6926
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 6925 6931
imp 6932 89
imp 6575 104
imp 6933 6934
all 6935
all 6936
= 302 264
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 262 6942
imp 6943 89
= 302 1819
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 1818 6949
imp 6950 89
imp 6951 104
imp 6944 6952
all 6953
all 6954
all 6955
spec 1832 112 2960
spec 6956 17 6957
spec 6937 564 6958
spec 6921 436 6959
spec 6891 1 6960
* 2046 251
s 6962
= 708 6963
imp 6964 89
all 6965
imp 6966 89
* 1 6963
+ 6968 564
= 436 6969
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
imp 6967 6974
imp 6975 89
= 3051 2046
imp 6977 89
all 6978
imp 6979 89
= 3116 1224
imp 6981 89
all 6982
imp 6983 89
* 1224 436
s 6985
= 7 6986
imp 6987 89
all 6988
imp 6989 89
* 1 6986
+ 6991 5
= 564 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 6990 6997
imp 6998 89
imp 6999 6888
imp 6984 7000
spec 6541 564 2960
spec 7001 436 7002
spec 92 707 2960
mp 6980 7003 7004
mp 6976 7005 2960
mp 6861 6961 7006
= 169 1647
imp 7008 89
all 7009
imp 7010 89
* 1 1647
+ 7012 17
= 251 7013
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
imp 7011 7018
imp 7019 89
subst 7020 5 564 2960 2960
mp 6849 7007 7021
subst 6834 436 1 7022 2960
subst 6817 564 5 6818 7023
mp 358 2960 7024
intro 7025
mp 6484 6798 7026
intro 7027
dne 7028
intro 7029
intro 7030
gen 7031
gen 7032
mp 6195 2960 7033
mp 6214 7034 2960
intro 7035
mp 6217 6482 7036
intro 7037
mp 6220 6422 7038
intro 7039
mp 6420 6421 7040
intro 7041
intro 7042
mp 6243 2960 2960
intro 7044
intro 7045
mp 6245 2960 7046
intro 7047
dne 7048
mp 6243 7043 7049
intro 7050
mp 6214 2960 2960
intro 7052
intro 7053
mp 6245 2960 7054
intro 7055
dne 7056
mp 6214 7051 7057
intro 7058
mp 6246 7059 2960
mp 6379 2960 7060
intro 7061
gen 7062
mp 6248 2960 7063
intro 7064
dne 7065
mp 6341 2960 7066
intro 7067
gen 7068
mp 6251 6311 7069
intro 7070
dne 7071
intro 7072
mp 1880 2960 2960
intro 7074
intro 7075
mp 1961 2960 7076
intro 7077
dne 7078
mp 1880 7073 7079
intro 7080
mp 1959 2960 2960
intro 7082
intro 7083
mp 1961 2960 7084
intro 7085
dne 7086
mp 1959 7081 7087
intro 7088
mp 1962 2960 2960
intro 7090
intro 7091
mp 1964 2960 7092
intro 7093
dne 7094
mp 1962 7089 7095
intro 7096
mp 319 2960 2960
intro 7098
intro 7099
mp 1964 2960 7100
intro 7101
dne 7102
mp 319 7097 7103
intro 7104
mp 1965 7105 2960
mp 6226 2960 7106
intro 7107
gen 7108
mp 1967 2960 7109
intro 7110
dne 7111
mp 6188 2960 7112
intro 7113
gen 7114
mp 1970 2960 7115
intro 7116
dne 7117
intro 7118
gen 7119
gen 7120
mp 2008 6161 7121
intro 7122
* 232 564
s 7124
= 7 7125
imp 7126 89
all 7127
imp 7128 89
* 1 7125
+ 7130 5
= 302 7131
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
imp 7129 7136
imp 7137 89
imp 7138 89
all 7139
imp 1931 89
all 7141
imp 7142 89
= 289 332
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
imp 330 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
all 7153
spec 1558 436 2960
spec 7154 251 7155
spec 7143 5 7156
= 169 7125
imp 7158 89
all 7159
imp 7160 89
+ 7130 17
= 302 7162
imp 7163 89
all 7164
imp 7165 89
imp 7166 89
imp 7161 7167
imp 7168 89
* 234 302
s 7170
= 7 7171
imp 7172 89
all 7173
imp 7174 89
* 1 7171
+ 7176 5
= 697 7177
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
imp 7175 7182
imp 7183 89
= 169 1606
imp 7185 89
all 7186
imp 7187 89
* 1 1606
+ 7189 17
= 436 7190
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
imp 7188 7195
imp 7196 89
= 7 1606
imp 7198 89
all 7199
imp 7200 89
+ 7189 5
= 436 7202
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
imp 7201 7207
imp 7208 89
= 7 1062
imp 7210 89
all 7211
imp 7212 89
+ 1067 5
= 564 7214
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 7213 7219
imp 7220 89
imp 7221 104
imp 1075 7222
* 252 564
s 7224
= 169 7225
imp 7226 89
all 7227
imp 7228 89
* 1 7225
+ 7230 17
= 302 7231
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
imp 7229 7236
imp 7237 89
= 7 7225
imp 7239 89
all 7240
imp 7241 89
+ 7230 5
= 302 7243
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
imp 7242 7248
imp 7249 89
imp 7250 104
imp 7238 7251
all 7252
* 232 302
s 7254
= 169 7255
imp 7256 89
all 7257
imp 7258 89
* 1 7255
+ 7260 17
= 697 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
imp 7259 7266
imp 7267 89
= 7 7255
imp 7269 89
all 7270
imp 7271 89
+ 7260 5
= 697 7273
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
imp 7272 7278
imp 7279 89
imp 7280 104
imp 7268 7281
all 7282
all 7283
= 289 264
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
imp 262 7289
imp 7290 89
= 289 1819
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
imp 1818 7296
imp 7297 89
imp 7298 104
imp 7291 7299
all 7300
all 7301
all 7302
spec 1832 251 2960
spec 7303 127 7304
spec 7284 17 7305
spec 7253 1 7306
spec 7223 5 7307
= 400 251
imp 7309 89
all 7310
imp 7311 89
imp 7184 7221
imp 7312 7313
imp 1884 6640
all 7315
spec 7316 17 2960
spec 7314 1 7317
mp 1290 7318 2960
mp 7138 7319 2960
mp 7209 7308 7320
mp 7197 7321 2960
subst 7184 1 5 7322 2960
mp 7169 2960 7323
intro 7324
gen 7325
mp 7140 7157 7326
intro 7327
dne 7328
intro 7329
intro 7330
intro 7331
gen 7332
gen 7333
gen 7334
gen 7335
gen 7336
gen 7337
gen 7338
mp 1956 7123 7339
intro 7340
imp 1586 1507
imp 1468 7342
all 7343
+ 251 17
+ 7345 1
= 7346 5
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
imp 7344 7351
imp 7352 89
imp 7353 89
imp 1468 7354
imp 7355 89
imp 7356 89
all 7357
+ 1191 1
= 7359 5
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
imp 1510 7364
imp 7365 89
imp 7366 89
imp 1468 7367
imp 7368 89
imp 7369 89
all 7370
imp 7371 89
spec 1520 113 2960
spec 7372 5 7373
imp 1931 339
imp 5037 7375
all 7376
all 7377
imp 7378 89
imp 5055 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
imp 1899 1852
imp 1884 7388
all 7389
all 7390
imp 7391 89
all 7392
= 297 5
imp 7394 89
all 7395
imp 7396 89
= 8 251
imp 7398 89
all 7399
imp 7400 89
imp 7401 1507
imp 1468 7402
all 7403
= 714 5
imp 7405 89
all 7406
imp 7407 89
imp 1931 1852
imp 5037 7409
all 7410
all 7411
imp 7412 89
all 7413
imp 7414 89
imp 7408 7415
imp 7404 7416
imp 1468 7417
imp 6639 1852
imp 1718 7419
all 7420
all 7421
imp 7422 89
all 7423
imp 7424 89
imp 5812 7425
imp 1510 7426
imp 1468 7427
all 7428
+ 302 1
= 7430 5
imp 7431 89
all 7432
imp 7433 89
= 272 1726
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 1724 7439
imp 7440 89
imp 7441 1852
imp 1718 7442
all 7443
all 7444
imp 7445 89
all 7446
imp 7447 89
imp 7434 7448
imp 1510 7449
imp 1468 7450
all 7451
all 7452
spec 1865 127 2960
spec 7453 112 7454
spec 7429 17 7455
spec 7418 1 7456
mp 1468 7457 2960
mp 7344 7458 2960
= 297 7345
imp 7460 89
all 7461
imp 7462 89
= 714 1191
imp 7464 89
all 7465
imp 7466 89
imp 7363 7408
imp 7467 7468
= 5324 17
imp 7470 89
all 7471
imp 7472 89
imp 108 5812
imp 7473 7474
all 7475
+ 127 5
spec 125 127 2960
spec 7476 7477 7478
spec 7469 1 7479
= 7477 7477
spec 7461 5 2960
refl 7477
law 7483
mp 7481 7482 7484
intro 7485
mp 7463 7480 7486
mp 7350 7487 2960
mp 7397 7459 7488
imp 6639 339
imp 432 7490
all 7491
all 7492
imp 7493 89
imp 5145 7494
imp 7495 89
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
= 400 6119
imp 7503 89
all 7504
imp 7505 89
* 1 6119
+ 7507 127
= 5 7508
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
imp 7506 7513
imp 7514 89
= 127 6232
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
imp 6230 7520
imp 7521 89
= 112 6232
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 6230 7527
imp 7528 89
imp 7522 7529
imp 5037 7530
all 7531
all 7532
imp 7533 89
imp 7515 7534
imp 7535 89
imp 7536 89
all 7537
imp 7401 1638
imp 1468 7539
all 7540
= 8 436
imp 7542 89
all 7543
imp 7544 89
imp 7545 1704
imp 1468 7546
all 7547
* 437 127
s 7549
= 169 7550
imp 7551 89
all 7552
imp 7553 89
* 1 7550
+ 7555 17
= 5 7556
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
imp 7554 7561
imp 7562 89
= 251 1726
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
imp 1724 7568
imp 7569 89
imp 7570 1740
imp 432 7571
all 7572
all 7573
imp 7574 89
imp 7563 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
imp 1503 7580
imp 7548 7581
imp 1700 7582
imp 1503 1590
imp 1468 7584
all 7585
= 5 7190
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 7188 7591
imp 7592 89
= 436 1892
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
imp 1890 7598
imp 7599 89
= 112 1892
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 1890 7605
imp 7606 89
imp 7600 7607
imp 1718 7608
all 7609
all 7610
imp 7611 89
imp 7593 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 1586 7617
imp 7586 7618
imp 1582 7619
all 7620
spec 1756 1 2960
spec 1755 5 7622
spec 7621 112 7623
spec 7583 17 7624
mp 1464 7625 2960
mp 7541 7626 2960
= 7359 17
imp 7628 89
all 7629
imp 7630 89
= 113 1191
imp 7632 89
all 7633
imp 7634 89
+ 564 127
= 128 7636
imp 7637 89
all 7638
imp 7639 89
+ 7636 1
= 7641 5
imp 7642 89
all 7643
imp 7644 89
imp 7645 1837
imp 7640 7646
= 297 17
imp 7648 89
all 7649
imp 7650 89
imp 108 7397
imp 7651 7652
all 7653
spec 125 17 2960
spec 7654 7345 7655
spec 7647 5 7656
+ 17 251
= 7658 7345
spec 7633 251 2960
+ 1 112
= 113 7661
spec 15 17 2960
spec 7662 251 7663
mp 7659 7660 7664
intro 7665
mp 7635 7657 7666
mp 7631 7667 2960
mp 117 7627 7668
= 3009 2134
imp 7670 89
all 7671
imp 7672 89
+ 2139 436
= 17 7674
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 7673 7679
imp 7680 89
imp 6662 339
imp 2129 7682
all 7683
all 7684
imp 7685 89
imp 7681 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
spec 7692 1 2960
imp 1931 7529
imp 5037 7696
all 7697
all 7698
imp 7699 89
imp 7515 7700
imp 7701 89
spec 7497 17 2960
mp 7515 2960 2960
= 233 302
imp 7705 89
all 7706
imp 7707 89
= 251 6568
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
imp 6566 7713
imp 7714 89
= 127 6568
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
imp 6566 7720
imp 7721 89
imp 7715 7722
imp 7708 7723
= 251 1892
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
imp 1890 7729
imp 7730 89
imp 7600 7731
imp 2129 7732
all 7733
spec 7734 5 2960
spec 7724 1 7735
mp 5037 7736 2960
* 232 697
s 7738
= 7 7739
imp 7740 89
all 7741
imp 7742 89
* 1 7739
+ 7744 5
= 289 7745
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
imp 7743 7750
imp 7751 89
imp 7752 7715
imp 7708 7753
imp 6662 7600
imp 2129 7755
all 7756
spec 7757 5 2960
spec 7754 1 7758
mp 5037 7759 2960
mp 1931 7760 2960
mp 7522 7737 7761
intro 7762
intro 7763
gen 7764
gen 7765
mp 7699 7704 7766
intro 7767
mp 7702 7703 7768
intro 7769
mp 7499 7695 7770
intro 7771
intro 7772
mp 7533 2960 2960
intro 7774
intro 7775
mp 7535 2960 7776
intro 7777
dne 7778
mp 7533 7773 7779
intro 7780
intro 7704
intro 7782
mp 7535 2960 7783
intro 7784
dne 7785
mp 7515 7781 7786
intro 7787
mp 7536 7788 2960
mp 7694 2960 7789
intro 7790
gen 7791
mp 7538 7669 7792
intro 7793
dne 7794
mp 7502 2960 7795
intro 7796
gen 7797
mp 7393 7489 7798
intro 7799
dne 7800
intro 7801
mp 7350 2960 2960
intro 7803
intro 7804
mp 7352 2960 7805
intro 7806
dne 7807
mp 7350 7802 7808
intro 7809
mp 7344 2960 2960
intro 7811
intro 7812
mp 7352 2960 7813
intro 7814
dne 7815
mp 7344 7810 7816
intro 7817
mp 7353 2960 2960
intro 7819
intro 7820
mp 7355 2960 7821
intro 7822
dne 7823
mp 7353 7818 7824
intro 7825
mp 1468 2960 2960
intro 7827
intro 7828
mp 7355 2960 7829
intro 7830
dne 7831
mp 1468 7826 7832
intro 7833
mp 7356 7834 2960
mp 7387 2960 7835
intro 7836
gen 7837
mp 7358 7374 7838
intro 7839
dne 7840
gen 7841
gen 7842
gen 7843
gen 7844
mp 1916 7341 7845
intro 7846
= 169 127
imp 7848 89
all 7849
imp 7850 89
imp 1899 7529
imp 7851 7852
all 7853
all 7854
imp 7855 89
all 7856
imp 7857 89
imp 1503 7858
all 7859
spec 7859 5 2960
spec 92 5 2960
mp 4978 7861 7862
intro 7863
= 169 234
imp 7865 89
all 7866
imp 7867 89
imp 7868 7852
all 7869
all 7870
imp 7871 89
all 7872
imp 7873 89
imp 1645 7874
imp 7859 7875
all 7876
imp 1440 1853
all 7878
all 7879
imp 7880 89
all 7881
imp 7882 89
imp 5501 7883
ind 7859
= 0 332
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 330 7890
imp 7891 89
imp 6239 7892
imp 1440 7893
all 7894
all 7895
spec 7881 0 2960
spec 181 5 2960
imp 97 6547
imp 5558 7899
= 400 17
imp 7901 89
all 7902
imp 7903 89
= 400 5
imp 7905 89
all 7906
imp 7907 89
imp 108 7908
imp 7904 7909
all 7910
spec 125 6 2960
spec 7911 0 7912
spec 7900 5 7913
mp 1440 7914 2960
spec 97 5 2960
mp 5501 7915 7916
mp 4973 7898 7917
intro 7918
dne 7919
intro 7920
intro 7921
gen 7922
gen 7923
mp 7896 7897 7924
intro 7925
intro 7926
mp 7884 7885 7927
mp 1503 2960 2960
= 169 252
imp 7930 89
all 7931
imp 7932 89
imp 1931 1740
imp 7933 7934
all 7935
all 7936
imp 7937 89
all 7938
imp 7939 89
imp 6575 89
all 7941
imp 1899 89
all 7943
imp 7944 89
= 697 332
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 330 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
all 7955
spec 1558 251 2960
spec 7956 127 7957
spec 7945 5 7958
imp 6639 7607
imp 1975 7960
all 7961
all 7962
imp 7963 89
all 7964
imp 7965 89
* 234 251
s 7967
= 169 7968
imp 7969 89
all 7970
imp 7971 89
* 1 7968
+ 7973 17
= 5 7974
imp 7975 89
all 7976
imp 7977 89
imp 7978 89
imp 7972 7979
imp 7980 89
imp 7731 7607
imp 1884 7982
all 7983
all 7984
imp 7985 89
imp 7981 7986
imp 7987 89
imp 7988 89
all 7989
= 216 251
imp 7991 89
all 7992
imp 7993 89
= 59 436
imp 7995 89
all 7996
imp 7997 89
imp 7401 7998
imp 1468 7999
all 8000
* 252 436
s 8002
= 169 8003
imp 8004 89
all 8005
imp 8006 89
* 1 8003
+ 8008 17
= 5 8009
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 8007 8014
imp 8015 89
= 436 1924
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
imp 1922 8021
imp 8022 89
= 112 1924
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
imp 1922 8028
imp 8029 89
imp 8023 8030
imp 5037 8031
all 8032
all 8033
imp 8034 89
imp 8016 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 7401 8040
imp 8001 8041
imp 7994 8042
= 216 436
imp 8044 89
all 8045
imp 8046 89
= 59 564
imp 8048 89
all 8049
imp 8050 89
imp 1503 8051
imp 1468 8052
all 8053
= 5 7162
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
imp 7161 8059
imp 8060 89
= 564 6632
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
imp 6630 8066
imp 8067 89
= 112 6632
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 6630 8073
imp 8074 89
imp 8068 8075
imp 1718 8076
all 8077
all 8078
imp 8079 89
imp 8061 8080
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
imp 7545 8085
imp 8054 8086
imp 8047 8087
all 8088
= 302 1726
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
imp 1724 8094
imp 8095 89
imp 8096 1740
imp 1718 8097
all 8098
all 8099
imp 8100 89
imp 1714 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
imp 1503 8106
imp 1707 8107
imp 1700 8108
all 8109
all 8110
spec 1756 5 2960
spec 8111 112 8112
spec 8089 17 8113
spec 8043 1 8114
mp 1582 8115 2960
= 8 564
imp 8117 89
all 8118
imp 8119 89
imp 8120 7998
imp 1468 8121
spec 8122 1 2960
mp 1468 8123 2960
= 128 436
imp 8125 89
all 8126
imp 8127 89
= 25 251
imp 8129 89
all 8130
imp 8131 89
imp 7397 108
imp 8132 8133
spec 125 1 2960
spec 124 112 8135
spec 8134 251 8136
mp 1586 8137 2960
mp 8128 8138 2960
mp 7545 8124 8139
intro 8140
intro 8141
gen 8142
mp 1593 8116 8143
= 5324 127
imp 8145 89
all 8146
imp 8147 89
imp 7434 108
imp 6779 8149
spec 124 436 8135
spec 8150 112 8151
* 234 564
s 8153
= 7 8154
imp 8155 89
all 8156
imp 8157 89
* 1 8154
+ 8159 5
= 302 8160
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
imp 8158 8165
imp 8166 89
= 8 302
imp 8168 89
all 8169
imp 8170 89
imp 8167 8171
= 8 697
imp 8173 89
all 8174
imp 8175 89
imp 1931 8176
all 8177
= 8 289
imp 8179 89
all 8180
imp 8181 89
imp 7150 8182
all 8183
all 8184
spec 1761 436 2960
spec 8185 251 8186
spec 8178 17 8187
spec 8172 1 8188
mp 6575 8189 2960
mp 8120 8152 8190
mp 8148 8191 2960
mp 1586 8144 8192
imp 6662 8030
imp 6082 8194
all 8195
all 8196
imp 8197 89
all 8198
imp 8199 89
spec 8198 1 2960
= 5 251
imp 8202 89
= 233 564
imp 8204 89
all 8205
imp 8206 89
= 436 7273
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 7272 8212
imp 8213 89
= 127 7273
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
imp 7272 8219
imp 8220 89
imp 8214 8221
imp 8207 8222
= 251 6632
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
imp 6630 8228
imp 8229 89
imp 8068 8230
imp 432 8231
all 8232
spec 8233 5 2960
spec 8223 1 8234
mp 1884 8235 2960
* 232 289
s 8237
= 7 8238
imp 8239 89
all 8240
imp 8241 89
* 1 8238
+ 8243 5
= 272 8244
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
imp 8242 8249
imp 8250 89
imp 8251 8214
imp 8207 8252
imp 6686 8068
imp 432 8254
all 8255
spec 8256 5 2960
spec 8253 1 8257
mp 1884 8258 2960
mp 6639 8259 2960
mp 7731 8236 8260
intro 8261
= 25 436
imp 8263 89
all 8264
imp 8265 89
spec 6783 251 6784
spec 6790 251 6791
mp 1975 8268 2960
mp 8266 8267 8269
mp 8203 8270 2960
mp 1884 8262 8271
mp 7607 2960 8272
intro 8273
* 6 302
s 8275
= 169 8276
imp 8277 89
all 8278
imp 8279 89
* 1 8276
+ 8281 17
= 127 8282
imp 8283 89
all 8284
imp 8285 89
imp 8286 89
imp 8280 8287
imp 8288 89
subst 2993 5 251 2960 3442
* 437 697
s 8291
= 7 8292
imp 8293 89
all 8294
imp 8295 89
* 1 8292
+ 8297 5
= 289 8298
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
imp 8296 8303
imp 8304 89
* 707 302
s 8306
= 7 8307
imp 8308 89
all 8309
imp 8310 89
* 1 8307
+ 8312 5
= 127 8313
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
imp 8311 8318
imp 8319 89
= 400 8292
imp 8321 89
all 8322
imp 8323 89
+ 8297 127
= 289 8325
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
imp 8324 8330
imp 8331 89
* 707 289
s 8333
= 363 8334
imp 8335 89
all 8336
imp 8337 89
* 1 8334
+ 8339 251
= 272 8340
imp 8341 89
all 8342
imp 8343 89
imp 8344 89
imp 8338 8345
imp 8346 89
= 7 8334
imp 8348 89
all 8349
imp 8350 89
+ 8339 5
= 272 8352
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 8351 8357
imp 8358 89
= 127 1
imp 8359 8360
imp 8347 8361
* 2046 272
s 8363
= 169 8364
imp 8365 89
all 8366
imp 8367 89
* 1 8364
+ 8369 17
= 279 8370
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
imp 8368 8375
imp 8376 89
= 7 8364
imp 8378 89
all 8379
imp 8380 89
+ 8369 5
= 279 8382
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 8381 8387
imp 8388 89
imp 8389 104
imp 8377 8390
all 8391
* 232 279
s 8393
= 169 8394
imp 8395 89
all 8396
imp 8397 89
* 1 8394
+ 8399 17
= 304 8400
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
imp 8398 8405
imp 8406 89
= 7 8394
imp 8408 89
all 8409
imp 8410 89
+ 8399 5
= 304 8412
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
imp 8411 8417
imp 8418 89
imp 8419 104
imp 8407 8420
all 8421
all 8422
= 575 264
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
imp 262 8428
imp 8429 89
= 575 1819
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
imp 1818 8435
imp 8436 89
imp 8437 104
imp 8430 8438
all 8439
all 8440
all 8441
spec 1832 697 2960
spec 8442 302 8443
spec 8423 251 8444
spec 8392 112 8445
spec 8362 1 8446
mp 8332 8447 2960
mp 8305 8448 2960
subst 8320 112 1 8449 2960
intro 8450
* 6 289
s 8452
= 169 8453
imp 8454 89
all 8455
imp 8456 89
* 1 8453
+ 8458 17
= 272 8459
imp 8460 89
all 8461
imp 8462 89
imp 8463 89
imp 8457 8464
imp 8465 89
= 1 436
refl 251
law 8468
subst 8467 251 5 8290 8469
subst 8466 5 251 8470 2960
mp 8305 8451 8471
subst 8289 251 5 8290 8472
mp 7607 2960 8473
intro 8474
mp 8203 8274 8475
intro 8476
dne 8477
intro 8478
intro 8479
gen 8480
gen 8481
mp 7963 8201 8482
intro 8483
intro 8484
mp 7985 2960 2960
intro 8486
intro 8487
mp 7987 2960 8488
intro 8489
dne 8490
mp 7985 8485 8491
intro 8492
mp 7981 2960 2960
intro 8494
intro 8495
mp 7987 2960 8496
intro 8497
dne 8498
mp 7981 8493 8499
intro 8500
mp 7988 8501 2960
mp 8200 2960 8502
intro 8503
gen 8504
mp 7990 8193 8505
intro 8506
dne 8507
mp 7966 2960 8508
intro 8509
gen 8510
mp 7942 7959 8511
intro 8512
dne 8513
mp 7940 2960 8514
intro 8515
gen 8516
mp 7857 7929 8517
intro 8518
dne 8519
intro 8520
= 25 168
imp 8522 89
all 8523
imp 8524 89
imp 186 108
imp 8525 8526
spec 124 193 8135
spec 8527 17 8528
spec 102 1 2960
mp 102 8529 8530
mp 1645 8531 2960
mp 1503 8521 8532
intro 8533
intro 8534
gen 8535
mp 7877 7928 8536
mp 7860 7864 8537
intro 8538
intro 8539
intro 8540
gen 8541
gen 8542
gen 8543
gen 8544
mp 1866 7847 8545
intro 8546
+ 1677 5
= 8548 251
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
imp 1818 8553
imp 8554 89
+ 1677 17
= 8556 251
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
imp 262 8561
imp 8562 89
= 233 7968
imp 8564 89
all 8565
imp 8566 89
* 7968 1
+ 8568 112
= 8569 436
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
imp 8567 8574
imp 8575 89
= 7 7968
imp 8577 89
all 8578
imp 8579 89
+ 8568 5
= 8581 436
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
imp 8580 8586
imp 8587 89
imp 8588 6780
imp 8576 8589
* 8003 1
+ 8591 17
= 8592 564
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
imp 8007 8597
imp 8598 89
= 7 8003
imp 8600 89
all 8601
imp 8602 89
+ 8591 5
= 8604 564
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
imp 8603 8609
imp 8610 89
imp 8611 104
imp 8599 8612
all 8613
= 1789 302
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
imp 1788 8619
imp 8620 89
= 1527 302
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
imp 1525 8626
imp 8627 89
imp 8628 104
imp 8621 8629
all 8630
all 8631
spec 1808 127 2960
spec 8632 325 8633
spec 8614 5 8634
spec 8590 1 8635
+ 7973 5
= 436 8637
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
imp 8580 8642
imp 8643 89
imp 8644 8588
* 1720 1
+ 8646 5
= 8647 564
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
imp 1724 8652
imp 8653 89
imp 1733 8654
all 8655
= 302 332
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
imp 330 8661
imp 8662 89
= 1541 302
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
imp 330 8668
imp 8669 89
imp 8663 8670
all 8671
all 8672
spec 1813 127 2960
spec 8673 112 8674
spec 8656 17 8675
spec 8645 5 8676
mp 271 8677 2960
mp 8563 8636 8678
spec 8645 1 8676
mp 1826 8680 2960
mp 8555 8679 8681
intro 8682
intro 8683
gen 8684
gen 8685
gen 8686
gen 8687
gen 8688
mp 1833 8547 8689
intro 8690
mp 330 2960 2960
intro 8692
intro 8693
mp 338 2960 8694
intro 8695
dne 8696
mp 330 2960 8697
mp 336 2960 2960
intro 8699
intro 8700
mp 338 2960 8701
intro 8702
dne 8703
spec 8558 1 2960
* 258 5
+ 8706 17
= 8707 1
= 1 251
refl 127
law 8710
subst 8709 127 332 2960 8711
= 8707 42
= 1677 263
spec 66 326 2960
spec 8714 1 8715
refl 1541
law 8717
subst 8713 1540 331 8716 8718
subst 8708 332 127 8712 8719
mp 1542 8705 8720
intro 8721
mp 8560 2960 8722
intro 8723
gen 8724
mp 335 8704 8725
intro 8726
dne 8727
mp 1545 8698 8728
intro 8729
intro 8730
gen 8731
gen 8732
gen 8733
gen 8734
mp 1814 8691 8735
intro 8736
imp 1775 89
all 8738
= 112 17
+ 1770 17
= 1771 8741
+ 1 127
= 8743 7661
= 127 112
imp 8744 8745
+ 1 251
= 8747 13
= 251 5
imp 8748 8749
all 8750
spec 46 112 2960
spec 8751 17 8752
spec 8746 1770 8753
* 252 17
+ 8755 127
= 8756 1
= 436 1
* 252 1
+ 8759 112
+ 8755 112
= 8760 8761
imp 1503 6780
imp 121 8763
spec 214 5 2960
spec 8764 1 8765
= 233 252
imp 8767 89
all 8768
imp 8769 89
= 400 437
imp 8771 89
all 8772
imp 8773 89
+ 5041 112
= 8775 436
+ 8759 127
= 8777 436
imp 8778 204
imp 8776 8779
imp 8774 8780
= 363 707
imp 8782 89
all 8783
imp 8784 89
+ 438 127
= 8786 564
* 437 1
+ 8788 251
= 8789 564
imp 8790 204
imp 8787 8791
imp 8785 8792
all 8793
= 3009 2046
imp 8795 89
all 8796
imp 8797 89
+ 2133 251
= 8799 302
* 707 1
+ 8801 17
= 8802 302
imp 8803 204
imp 8800 8804
imp 8798 8805
all 8806
all 8807
= 400 1224
imp 8809 89
all 8810
imp 8811 89
+ 2047 112
= 8813 697
* 2046 1
+ 8815 17
= 8816 697
imp 8817 204
imp 8814 8818
imp 8812 8819
all 8820
all 8821
all 8822
= 1771 289
= 1774 289
imp 8825 204
imp 8824 8826
imp 1769 8827
all 8828
all 8829
all 8830
all 8831
spec 1783 251 2960
spec 8832 127 8833
spec 8823 17 8834
spec 8808 112 8835
spec 8794 1 8836
spec 8781 5 8837
mp 8770 8838 2960
mp 1775 8839 2960
mp 1772 8840 2960
mp 108 8766 8841
= 363 437
imp 8843 89
all 8844
imp 8845 89
= 8756 436
= 8760 436
imp 8848 1503
imp 8847 8849
imp 8846 8850
= 3009 707
imp 8852 89
all 8853
imp 8854 89
+ 438 251
= 8856 564
+ 8788 127
= 8858 564
imp 8859 204
imp 8857 8860
imp 8855 8861
all 8862
= 708 2046
imp 8864 89
all 8865
imp 8866 89
+ 2133 436
= 8868 302
imp 8869 8804
imp 8867 8870
all 8871
all 8872
spec 8823 112 8834
spec 8873 17 8874
spec 8863 5 8875
spec 8851 1 8876
mp 1769 8877 2960
mp 1772 8878 2960
mp 1775 8879 2960
mp 204 8842 8880
subst 2993 5 1 8881 3442
subst 3446 1 5 8882 4899
refl 8741
law 8884
subst 8762 5 1 8883 8885
= 1 8775
refl 1774
law 8888
subst 8887 1774 251 2960 8889
subst 8758 1774 8741 8886 8890
subst 8757 251 8741 8891 2960
mp 8742 8754 8892
mp 8740 2960 8893
intro 8894
gen 8895
mp 8739 2960 8896
intro 8897
dne 8898
mp 37 2960 8899
intro 8900
gen 8901
mp 1792 2960 8902
intro 8903
dne 8904
intro 8905
mp 1800 2960 2960
intro 8907
intro 8908
mp 1802 2960 8909
intro 8910
dne 8911
mp 1800 8906 8912
intro 8913
mp 1525 2960 2960
intro 8915
intro 8916
mp 1802 2960 8917
intro 8918
dne 8919
mp 1525 8914 8920
intro 8921
mp 1803 8922 2960
intro 8923
mp 1793 2960 2960
intro 8925
intro 8926
mp 1795 2960 8927
intro 8928
dne 8929
mp 1793 8924 8930
intro 8931
mp 1788 2960 2960
intro 8933
intro 8934
mp 1795 2960 8935
intro 8936
dne 8937
mp 1788 8932 8938
intro 8939
mp 1796 8940 2960
intro 8941
intro 8942
gen 8943
gen 8944
gen 8945
gen 8946
mp 1809 8737 8947
intro 8948
s 8756
+ 8950 1
= 8951 8756
imp 8952 89
all 8953
imp 8954 89
spec 181 1771 2960
+ 8775 1
= 8957 8756
imp 8958 89
all 8959
imp 8960 89
= 8951 8775
imp 8962 89
all 8963
imp 8964 89
* 437 112
+ 8966 251
s 8967
+ 8968 1
* 437 17
+ 8970 127
= 8969 8971
imp 8972 89
all 8973
imp 8974 89
+ 8971 1
= 8976 5
imp 8977 89
all 8978
imp 8979 89
= 8969 5
imp 8981 89
all 8982
imp 8983 89
imp 8980 8984
imp 8975 8985
* 707 127
+ 8987 436
s 8988
+ 8989 1
= 8990 17
imp 8991 89
all 8992
imp 8993 89
= 8990 5
imp 8995 89
all 8996
imp 8997 89
imp 108 8998
imp 8994 8999
all 9000
s 1771
spec 125 9002 2960
spec 9001 1774 9003
spec 8986 1771 9004
+ 8755 252
+ 9006 1
= 9007 8775
imp 9008 89
all 9009
imp 9010 89
= 8951 9006
imp 9012 89
all 9013
imp 9014 89
+ 8966 437
= 8969 9016
imp 9017 89
all 9018
imp 9019 89
+ 9016 1
= 9021 5
imp 9022 89
all 9023
imp 9024 89
imp 9025 8984
imp 9020 9026
+ 1770 234
spec 9001 9028 9003
spec 9027 1774 9029
+ 8755 234
+ 9031 1
= 9032 9006
imp 9033 89
all 9034
imp 9035 89
= 8951 9031
imp 9037 89
all 9038
imp 9039 89
+ 8966 252
= 8969 9041
imp 9042 89
all 9043
imp 9044 89
+ 9041 1
= 9046 5
imp 9047 89
all 9048
imp 9049 89
imp 9050 8984
imp 9045 9051
+ 1770 232
spec 9001 9053 9003
spec 9052 9028 9054
= 9002 9053
= 8950 1
imp 9057 8984
spec 110 9002 2960
spec 9058 9053 9059
= 1 9031
addS 1770 112
law 9062
refl 9053
law 9064
subst 9061 9053 9002 9063 9065
mp 9056 9060 9066
mp 9040 9055 9067
+ 8755 1
= 9069 8755
imp 9070 89
all 9071
imp 9072 89
+ 8966 1
= 9074 8966
imp 9075 89
all 9076
imp 9077 89
= 363 5
imp 9079 89
all 9080
imp 9081 89
+ 8966 5
= 9046 9083
imp 9084 89
all 9085
imp 9086 89
imp 9082 9087
imp 9078 9088
+ 8987 1
= 9090 8987
imp 9091 89
all 9092
imp 9093 89
+ 8987 17
+ 9095 1
+ 8987 5
= 9096 9097
imp 9098 89
all 9099
imp 9100 89
imp 108 9101
imp 9094 9102
all 9103
+ 6962 1
= 9105 112
imp 9106 89
all 9107
imp 9108 89
+ 6962 17
+ 9110 1
= 9111 135
imp 9112 89
all 9113
imp 9114 89
imp 108 9115
imp 9109 9116
all 9117
all 9118
spec 144 1770 2960
spec 9119 1770 9120
spec 9104 232 9121
spec 9089 234 9122
spec 92 1770 2960
mp 9073 9123 9124
mp 1769 9125 2960
mp 9036 9068 9126
mp 9015 9030 9127
+ 5041 1
= 9129 8775
imp 9130 89
all 9131
imp 9132 89
= 9007 5041
imp 9134 89
all 9135
imp 9136 89
= 9021 8970
imp 9138 89
all 9139
imp 9140 89
+ 8970 1
= 9142 5
imp 9143 89
all 9144
imp 9145 89
imp 9146 9025
imp 9141 9147
+ 8987 707
+ 9149 1
= 9150 17
imp 9151 89
all 9152
imp 9153 89
= 9150 5
imp 9155 89
all 9156
imp 9157 89
imp 108 9158
imp 9154 9159
all 9160
spec 125 9028 2960
spec 9161 1773 9162
spec 9148 1774 9163
* 252 168
+ 9165 1
= 9166 5041
imp 9167 89
all 9168
imp 9169 89
= 9007 9165
imp 9171 89
all 9172
imp 9173 89
* 437 232
= 9021 9175
imp 9176 89
all 9177
imp 9178 89
+ 9175 1
= 9180 5
imp 9181 89
all 9182
imp 9183 89
imp 9184 9025
imp 9179 9185
* 234 6
spec 9161 9187 9162
spec 9186 1773 9188
= 9028 9187
= 9006 1
imp 9191 9025
spec 110 9028 2960
spec 9192 9187 9193
= 1 9165
mulS 234 5
law 9196
refl 9187
law 9198
subst 9195 9187 9028 9197 9199
mp 9190 9194 9200
mp 9174 9189 9201
= 363 252
imp 9203 89
all 9204
imp 9205 89
= 3009 437
imp 9207 89
all 9208
imp 9209 89
= 9180 438
imp 9211 89
all 9212
imp 9213 89
imp 6547 9214
imp 9210 9215
= 708 707
imp 9217 89
all 9218
imp 9219 89
* 707 17
+ 9221 1
= 9222 2133
imp 9223 89
all 9224
imp 9225 89
imp 108 9226
imp 9220 9227
all 9228
= 3051 112
imp 9230 89
all 9231
imp 9232 89
* 2046 17
+ 9234 1
= 9235 148
imp 9236 89
all 9237
imp 9238 89
imp 108 9239
imp 9233 9240
all 9241
all 9242
spec 157 234 2960
spec 9243 234 9244
spec 9229 6 9245
spec 9216 1 9246
spec 92 234 2960
mp 9206 9247 9248
mp 186 9249 2960
mp 9170 9202 9250
mp 9137 9164 9251
= 1774 1774
spec 9131 17 2960
mp 9253 9254 8889
intro 9255
mp 9133 9252 9256
mp 9011 9128 9257
mp 8965 9005 9258
= 1774 1771
= 8775 1
imp 9261 8980
spec 110 1774 2960
spec 9262 1771 9263
= 1 8756
refl 1771
law 9266
subst 9265 1771 251 2960 9267
subst 9261 251 1771 9268 2960
mp 9260 9264 9269
mp 8961 9259 9270
mp 8955 8956 9271
intro 9272
imp 204 89
spec 1764 1 2960
spec 1763 5 9275
mp 9274 9276 2960
mp 186 9273 9277
intro 9278
dne 9279
intro 9280
intro 9281
intro 9282
gen 9283
gen 9284
gen 9285
gen 9286
gen 9287
gen 9288
mp 1784 8949 9289
intro 9290
imp 3446 89
spec 210 1 2960
spec 209 5 9293
imp 1511 1503
spec 206 5 2960
spec 9295 1 9296
mp 200 9297 2960
mp 204 9294 9298
imp 6780 121
spec 110 5 2960
spec 9300 1 9301
subst 3446 1 5 2960 4899
mp 104 9302 9303
mp 108 2960 9304
intro 9305
mp 9292 9299 9306
intro 9307
gen 9308
gen 9309
mp 1765 9291 9310
intro 9311
+ 5 331
= 9313 127
spec 8130 331 2960
* 5 258
+ 17 9316
= 9317 1
= 25 42
spec 15 5 2960
spec 9319 331 9320
subst 9318 332 127 8712 9321
mp 9314 9315 9322
intro 9323
mp 8132 2960 9324
intro 9325
gen 9326
mp 335 8704 9327
intro 9328
dne 9329
intro 9330
gen 9331
gen 9332
gen 9333
gen 9334
mp 1762 9312 9335
intro 9336
= 7 127
imp 9338 89
all 9339
imp 9340 89
* 6 251
s 9342
* 9343 1
* 7968 17
s 9345
= 9344 9346
imp 9347 89
all 9348
imp 9349 89
imp 9341 9350
all 9351
imp 9352 89
all 9353
imp 204 1590
imp 1468 9355
all 9356
* 6 436
s 9358
* 9359 1
* 6562 17
s 9361
= 9360 9362
imp 9363 89
all 9364
imp 9365 89
imp 1645 9366
all 9367
imp 9368 89
all 9369
imp 9370 89
imp 9357 9371
imp 1582 9372
spec 1662 17 2960
spec 9373 5 9374
mp 1700 9375 2960
mp 1707 9376 2960
+ 7973 112
= 5 9378
imp 9379 89
all 9380
imp 9381 89
imp 9382 89
imp 8567 9383
imp 9384 89
imp 1899 7607
imp 1884 9386
all 9387
all 9388
imp 9389 89
imp 9385 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
s 8706
* 257 251
+ 9397 17
* 9396 9398
+ 251 9399
= 9400 264
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
imp 262 9405
imp 9406 89
* 8003 112
s 9408
* 8002 564
+ 9410 127
* 9409 9411
+ 564 9412
= 9413 1726
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
imp 1724 9418
imp 9419 89
imp 1733 9420
imp 1718 9421
all 9422
all 9423
imp 9424 89
imp 9407 9425
imp 9426 89
s 1540
* 325 127
+ 9429 5
* 9428 9430
+ 127 9431
spec 9393 9432 2960
= 25 257
imp 9434 89
all 9435
imp 9436 89
imp 121 6789
spec 175 5 2960
spec 9438 325 9439
= 128 257
imp 9441 89
all 9442
imp 9443 89
= 25 127
imp 9445 89
all 9446
imp 9447 89
= 113 251
imp 9449 89
all 9450
imp 9451 89
imp 7397 121
imp 9452 9453
= 128 17
imp 9455 89
all 9456
imp 9457 89
imp 108 1837
imp 9458 9459
all 9460
spec 125 5 2960
spec 9461 112 9462
spec 9454 325 9463
mp 9448 9464 2960
+ 6445 1
= 9466 257
imp 9467 89
all 9468
imp 9469 89
= 128 6445
imp 9471 89
all 9472
imp 9473 89
= 297 984
imp 9475 89
all 9476
imp 9477 89
+ 984 1
= 9479 5
imp 9480 89
all 9481
imp 9482 89
imp 9483 7397
imp 9478 9484
= 714 17
imp 9486 89
all 9487
imp 9488 89
imp 108 7408
imp 9489 9490
all 9491
spec 125 112 2960
spec 9492 1029 9493
spec 9485 325 9494
= 112 1029
imp 8360 7397
spec 110 112 2960
spec 9497 1029 9498
= 1 6445
spec 56 112 2960
refl 1029
law 9502
subst 9500 1029 112 9501 9503
mp 9496 9499 9504
mp 9474 9495 9505
= 216 232
imp 9507 89
all 9508
imp 9509 89
= 216 234
imp 9511 89
all 9512
imp 9513 89
= 9479 1770
imp 9515 89
all 9516
imp 9517 89
imp 7397 9518
imp 9514 9519
= 216 252
imp 9521 89
all 9522
imp 9523 89
+ 6460 1
= 9525 5041
imp 9526 89
all 9527
imp 9528 89
imp 108 9529
imp 9524 9530
all 9531
= 9525 148
imp 9533 89
all 9534
imp 9535 89
imp 108 9536
imp 1700 9537
all 9538
all 9539
spec 157 51 2960
spec 9540 168 9541
spec 9532 112 9542
spec 9520 112 9543
spec 1459 17 2960
mp 9510 9544 9545
spec 92 112 2960
mp 5178 9546 9547
mp 9470 9506 9548
mp 9444 9465 9549
mp 9437 9440 9550
mp 262 2960 9551
* 1 9430
+ 9553 127
* 9554 326
+ 9555 5
= 9432 9556
spec 9402 9554 2960
s 1677
* 9559 9398
+ 251 9560
* 1 9398
+ 9562 251
* 9563 258
+ 9564 17
= 9561 9565
s 8568
* 7967 436
+ 9568 5
* 9567 9569
+ 436 9570
* 1 9569
+ 9572 436
* 9573 7968
+ 9574 5
= 9571 9575
all 9576
s 8591
* 8002 17
+ 9579 5
* 9578 9580
+ 17 9581
* 1 9580
+ 9583 17
* 9584 8003
+ 9585 5
= 9582 9586
all 9587
all 9588
spec 1675 325 2960
spec 9589 127 9590
spec 9577 5 9591
spec 9566 1 9592
mp 9557 9558 9593
intro 9594
mp 9404 9552 9595
intro 9596
mp 9407 2960 9597
= 8646 9412
imp 9599 89
all 9600
imp 9601 89
* 7125 1
= 9603 5
imp 9604 89
all 9605
imp 9606 89
+ 302 5
= 9608 7162
imp 9609 89
all 9610
imp 9611 89
imp 9612 89
imp 7161 9613
imp 9614 89
imp 9607 9615
imp 7169 9616
+ 9568 112
* 9346 9618
= 169 7171
imp 9620 89
all 9621
imp 9622 89
+ 7176 17
= 697 9624
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
imp 9623 9629
imp 9630 89
* 7171 1
= 9632 5
imp 9633 89
all 9634
imp 9635 89
+ 697 5
= 9637 9624
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
imp 9623 9642
imp 9643 89
imp 9636 9644
imp 9631 9645
all 9646
= 169 7739
imp 9648 89
all 9649
imp 9650 89
+ 7744 17
= 289 9652
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
imp 9651 9657
imp 9658 89
* 7739 1
= 9660 5
imp 9661 89
all 9662
imp 9663 89
+ 289 5
= 9665 9652
imp 9666 89
all 9667
imp 9668 89
imp 9669 89
imp 9651 9670
imp 9671 89
imp 9664 9672
imp 9659 9673
all 9674
all 9675
= 272 264
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
imp 262 9681
imp 9682 89
+ 272 5
= 9684 264
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
imp 262 9689
imp 9690 89
imp 1681 9691
imp 9683 9692
all 9693
all 9694
all 9695
spec 1695 436 2960
spec 9696 251 9697
spec 9676 5 9698
spec 9647 1 9699
spec 9617 9619 9700
mp 1733 9701 2960
= 8646 9409
imp 9703 89
all 9704
imp 9705 89
* 437 564
s 9707
* 9708 127
s 9709
= 9603 9710
imp 9711 89
all 9712
imp 9713 89
* 9710 5
= 9603 9715
imp 9716 89
all 9717
imp 9718 89
imp 9714 9719
= 9632 17
imp 9721 89
all 9722
imp 9723 89
= 9632 69
imp 9725 89
all 9726
imp 9727 89
imp 9724 9728
all 9729
spec 1488 9343 2960
spec 9730 9346 9731
spec 9720 9618 9732
= 7 436
imp 9734 89
all 9735
imp 9736 89
* 6 564
s 9738
* 9739 1
= 9740 9710
imp 9741 89
all 9742
imp 9743 89
imp 9737 9744
spec 9745 5 2960
mp 1718 9746 2960
mp 9706 9733 9747
mp 9602 9702 9748
intro 9749
intro 9750
gen 9751
gen 9752
mp 9424 9598 9753
intro 9754
mp 9427 9433 9755
intro 9756
mp 9395 2960 9757
intro 9758
gen 9759
mp 9354 9377 9760
intro 9761
dne 9762
intro 9763
intro 9764
intro 9765
gen 9766
gen 9767
gen 9768
gen 9769
mp 1757 9337 9770
intro 9771
mp 262 2960 2960
intro 9773
intro 9774
mp 270 2960 9775
intro 9776
dne 9777
mp 262 2960 9778
mp 268 2960 2960
intro 9780
intro 9781
mp 270 2960 9782
intro 9783
dne 9784
+ 436 17
= 9786 9378
imp 9787 89
all 9788
imp 9789 89
= 8568 17
imp 9791 89
all 9792
+ 8008 127
= 1085 9794
imp 9795 89
all 9796
imp 9797 89
* 8 7968
+ 9799 112
= 9786 9800
spec 9796 8 2960
* 18 8003
+ 9803 127
= 7661 9804
* 5 7968
+ 9806 112
= 1 564
refl 436
law 9809
subst 9808 436 9807 2960 9810
* 17 8003
+ 9812 127
+ 9813 1
= 9814 9804
= 1 112
* 8003 5
= 1 9817
refl 8568
law 9819
subst 9818 8568 17 2960 9820
refl 17
law 9822
subst 9816 17 8568 9821 9823
+ 9813 9817
= 9825 1
* 127 251
* 1 9827
* 1 251
* 5 9827
* 5 251
+ 9831 112
+ 9830 9832
+ 5 9833
+ 9829 9834
+ 9828 9835
+ 1 9836
= 1 9804
= 9804 1
+ 9830 9831
+ 5 9840
+ 9829 9841
+ 9828 9842
+ 1 9843
+ 9844 112
* 251 436
* 5 9846
* 5 436
* 17 9846
* 17 436
+ 9849 9850
+ 17 9851
+ 9848 9852
+ 9847 9853
+ 5 9854
+ 9855 127
= 9856 1
+ 9843 112
+ 1 9858
+ 9854 127
+ 5 9860
= 9861 8
= 9860 1
+ 9842 112
+ 9828 9864
+ 9853 127
+ 9847 9866
+ 9847 1
= 9867 9868
= 9866 1
+ 9841 112
+ 9829 9871
+ 9852 127
+ 9848 9873
+ 9848 1
= 9874 9875
= 9873 1
+ 9840 112
+ 5 9878
+ 9851 127
+ 17 9880
= 9881 25
+ 9851 1
+ 9850 1
+ 9849 9884
= 9883 9885
* 436 564
* 112 9887
+ 9888 5
+ 9889 1
+ 9888 8
= 9890 9891
all 9892
spec 23 9830 2960
spec 9893 9831 9894
spec 9886 112 9895
refl 9879
law 9897
subst 9882 9878 9833 9896 9898
+ 9852 1
+ 17 9883
= 9900 9901
+ 112 8
= 159 9903
all 9904
spec 23 5 2960
spec 9905 9840 9906
spec 9902 112 9907
subst 9877 9879 9834 9899 9908
refl 9872
law 9910
subst 9876 9871 9834 9909 9911
+ 9853 1
+ 9848 9900
= 9913 9914
* 17 564
+ 9916 5
+ 9917 1
+ 9916 8
= 9918 9919
all 9920
spec 23 9829 2960
spec 9921 9841 9922
spec 9915 112 9923
subst 9870 9872 9835 9912 9924
refl 9865
law 9926
subst 9869 9864 9835 9925 9927
+ 9854 1
+ 9847 9913
= 9929 9930
* 17 9887
+ 9932 5
+ 9933 1
+ 9932 8
= 9934 9935
all 9936
spec 23 9828 2960
spec 9937 9842 9938
spec 9931 112 9939
subst 9863 9865 9836 9928 9940
refl 9859
law 9942
subst 9862 9858 9836 9941 9943
+ 9855 1
+ 5 9929
= 9945 9946
spec 23 1 2960
spec 22 9843 9948
spec 9947 112 9949
subst 9857 9859 9837 9944 9950
= 9804 8743
= 9803 1
+ 9827 251
+ 51 9954
* 13 9955
+ 5 17
+ 9846 436
+ 51 9958
* 9957 9959
= 9960 1
+ 9828 9829
+ 1 9962
+ 9963 9841
+ 9847 9848
+ 5 9965
+ 9966 9852
= 9967 1
+ 9962 9841
+ 1 9969
+ 9965 9852
+ 5 9971
= 9972 8
+ 9965 1
+ 9847 9875
= 9974 9975
spec 9937 9829 9938
spec 9976 9841 9977
refl 9970
law 9979
subst 9973 9969 9843 9978 9980
+ 9966 1
+ 5 9974
= 9982 9983
spec 22 9962 9948
spec 9984 9841 9985
subst 9968 9970 9844 9981 9986
* 1 9955
* 5 9955
+ 9988 9989
* 5 9959
* 17 9959
+ 9991 9992
= 9993 1
+ 9963 9989
+ 9966 9992
= 9996 9982
= 9992 1
* 5 9954
+ 5478 9999
* 17 51
* 17 9958
+ 10001 10002
= 10003 1
+ 5 9999
+ 17 10002
= 10006 25
+ 9846 1
* 17 10008
+ 9849 70
= 10009 10010
* 112 8
+ 148 1477
= 10012 10013
all 10014
spec 74 5 2960
spec 10015 9827 10016
spec 10011 251 10017
refl 10005
law 10019
subst 10007 9999 9840 10018 10020
+ 1 10002
= 10003 10022
spec 53 5 2960
refl 10000
law 10025
subst 10023 5478 5 10024 10026
subst 10004 10005 9841 10021 10027
* 17 216
+ 10001 70
= 10029 10030
spec 10015 51 10016
spec 10031 9954 10032
subst 9998 10000 9841 10028 10033
refl 9995
law 10035
subst 9997 9989 9841 10034 10036
+ 1 9992
= 9993 10038
= 9991 1
* 1 9954
+ 52 10041
* 5 9958
+ 5478 10043
= 10044 1
+ 1 10041
+ 5 10043
= 10047 8
* 5 10008
+ 9847 59
= 10049 10050
spec 74 1 2960
spec 73 9827 10052
spec 10051 251 10053
refl 10046
law 10055
subst 10048 10041 9962 10054 10056
+ 1 10043
= 10044 10058
refl 10042
law 10060
subst 10059 52 1 5481 10061
subst 10045 10046 9963 10057 10062
* 5 216
+ 5478 59
= 10064 10065
spec 73 51 10052
spec 10066 9954 10067
subst 10040 10042 9963 10063 10068
refl 9990
law 10070
subst 10039 9988 9963 10069 10071
subst 9994 9995 9964 10037 10072
* 9957 1
+ 59 70
= 10074 10075
spec 80 1 2960
spec 79 5 10077
spec 10076 9955 10078
subst 9961 9990 9964 10073 10079
subst 9961 9964 9844 9987 10080
* 13 7968
* 9957 8003
= 10083 10074
= 8003 1
+ 9954 51
+ 9958 51
= 10087 1
+ 51 251
+ 9827 10089
+ 9846 216
+ 51 10008
= 10091 10092
+ 9887 8
+ 9887 1
+ 5 10095
= 10094 10096
all 10097
spec 34 9827 2960
spec 10098 51 10099
spec 10093 251 10100
+ 251 51
+ 9827 10102
+ 436 51
+ 9846 10104
= 10105 10008
+ 1 436
= 714 10107
spec 15 251 2960
spec 10108 51 10109
refl 10103
law 10111
subst 10106 10102 10089 10110 10112
+ 9958 1
+ 9846 714
= 10114 10115
+ 9887 5
+ 10117 1
= 10118 10094
all 10119
spec 23 9827 2960
spec 10120 251 10121
spec 10116 51 10122
subst 10088 10103 10090 10113 10123
subst 10088 10090 9955 10101 10124
s 9954
= 1 10087
+ 9954 0
s 10128
+ 9958 0
s 10130
= 10131 193
add0 9954
law 10133
refl 10129
law 10135
subst 10132 10128 9954 10134 10136
addS 9954 0
law 10138
subst 10088 10129 10126 10137 10139
refl 10086
law 10141
subst 10127 10086 10126 10140 10142
= 8003 193
= 8002 1
* 4706 251
* 10089 436
= 10147 1
+ 251 9827
spec 10108 9827 10109
+ 984 9827
+ 2975 9846
+ 1 9846
= 10152 10153
spec 56 251 2960
refl 10151
law 10156
subst 10154 984 251 10155 10157
* 10089 1
* 251 1
+ 55 10160
= 10159 10161
* 3760 1
+ 55 59
= 10163 10164
all 10165
spec 80 51 2960
spec 10166 127 10167
spec 10162 251 10168
subst 10148 10151 10149 10158 10169
subst 10148 10149 9954 10150 10170
* 1 436
= 8002 10172
= 252 1
+ 127 51
= 297 8747
spec 15 127 2960
spec 10176 51 10177
= 1 10102
= 10102 1
s 5210
+ 251 0
s 10182
= 10183 193
add0 127
law 10185
refl 10181
law 10187
subst 10184 5210 127 10186 10188
addS 127 0
law 10190
subst 10180 10181 234 10189 10191
refl 10175
law 10193
subst 10179 10175 234 10192 10194
subst 10174 10175 4706 10178 10195
refl 7967
law 10197
subst 10173 234 4706 10196 10198
subst 10145 10146 9954 10171 10199
refl 7968
law 10201
subst 10144 7967 9954 10200 10202
subst 10085 10126 10086 10143 10203
subst 10085 10086 9955 10125 10204
refl 10082
law 10206
subst 10084 7968 9955 10205 10207
= 9803 8008
spec 9319 1 9320
refl 9799
law 10211
subst 10209 8 13 10210 10212
subst 9953 10082 9956 10208 10213
subst 9953 9956 9844 10081 10214
refl 9800
law 10216
subst 9952 9799 9844 10215 10217
subst 9839 9845 9837 9951 10218
subst 9838 9800 9837 10219 10217
+ 9834 9963
+ 9850 127
+ 9849 10222
+ 17 10223
+ 10224 9966
= 10225 1
+ 9829 9833
+ 9828 10227
+ 1 10228
+ 5 10229
+ 9848 10223
+ 9847 10231
+ 5 10232
+ 17 10233
= 10234 1
+ 5 10228
+ 1 10236
+ 17 10232
+ 5 10238
= 10239 8
= 10238 1
+ 5 10227
+ 9828 10242
+ 17 10231
+ 9847 10244
= 10245 9868
+ 17 9875
+ 9848 25
= 10247 10248
+ 5 113
= 9903 10250
all 10251
spec 34 5 2960
spec 10252 9829 10253
spec 10249 9833 10254
refl 10243
law 10256
subst 10246 10242 9835 10255 10257
+ 17 9868
+ 9847 25
= 10259 10260
spec 10252 9828 10253
spec 10261 10227 10262
subst 10241 10243 9836 10258 10263
refl 10237
law 10265
subst 10240 10236 9836 10264 10266
spec 10252 1 10253
spec 32 10228 10268
subst 10235 10237 9837 10267 10269
+ 9833 9963
+ 5 10271
+ 10223 9966
+ 17 10273
= 10274 25
= 10273 1
+ 9829 9832
+ 9828 10277
+ 1 10278
+ 9830 10279
+ 9848 10222
+ 9847 10281
+ 5 10282
+ 9849 10283
= 10284 1
+ 9830 10278
+ 1 10286
+ 9849 10282
+ 5 10288
= 10289 8
= 10288 1
+ 9830 10277
+ 9828 10292
+ 9849 10281
+ 9847 10294
= 10295 9868
+ 9849 9875
+ 9849 1
+ 9848 10298
= 10297 10299
+ 9888 1
+ 5 10301
= 9891 10302
all 10303
spec 34 9830 2960
spec 10304 9829 10305
spec 10300 9832 10306
refl 10293
law 10308
subst 10296 10292 10227 10307 10309
+ 9849 9868
+ 9847 10298
= 10311 10312
spec 10304 9828 10305
spec 10313 10277 10314
subst 10291 10293 10228 10310 10315
refl 10287
law 10317
subst 10290 10286 10228 10316 10318
+ 9849 8
+ 5 10298
= 10320 10321
spec 10304 1 10305
spec 10322 10278 10323
subst 10285 10287 10229 10319 10324
+ 9832 9963
+ 9830 10326
+ 10222 9966
+ 9849 10328
= 10329 10298
= 10328 1
+ 9829 112
+ 9828 10332
+ 1 10333
+ 9831 10334
+ 9848 127
+ 9847 10336
+ 5 10337
+ 9850 10338
= 10339 1
+ 9831 10333
+ 1 10341
+ 9850 10337
+ 5 10343
= 10344 8
= 10343 1
+ 9831 10332
+ 9828 10347
+ 9850 10336
+ 9847 10349
= 10350 9868
+ 9850 9875
+ 9848 9884
= 10352 10353
* 112 564
+ 10355 8
+ 10355 1
+ 5 10357
= 10356 10358
all 10359
spec 34 9831 2960
spec 10360 9829 10361
spec 10354 112 10362
refl 10348
law 10364
subst 10351 10347 10277 10363 10365
+ 9850 9868
+ 9847 9884
= 10367 10368
spec 10360 9828 10361
spec 10369 10332 10370
subst 10346 10348 10278 10366 10371
refl 10342
law 10373
subst 10345 10341 10278 10372 10374
+ 9850 8
+ 5 9884
= 10376 10377
spec 10360 1 10361
spec 10378 10333 10379
subst 10340 10342 10279 10375 10380
+ 112 9963
+ 9831 10382
+ 127 9966
+ 9850 10384
= 10385 9884
= 10384 1
+ 112 9962
+ 1 10388
+ 127 9965
+ 5 10390
= 10391 8
= 10390 1
+ 112 9829
+ 9828 10394
+ 127 9848
+ 9847 10396
= 10397 9868
= 128 8743
spec 15 112 2960
spec 10399 9829 10400
refl 10395
law 10402
subst 10398 10394 10332 10401 10403
+ 127 9868
+ 9847 128
= 10405 10406
+ 251 8
+ 5 297
= 10408 10409
all 10410
spec 34 112 2960
spec 10411 9828 10412
spec 10407 9829 10413
subst 10393 10395 10333 10404 10414
refl 10389
law 10416
subst 10392 10388 10333 10415 10417
+ 127 8
+ 5 128
= 10419 10420
spec 10411 1 10412
spec 10421 9962 10422
subst 10387 10389 10334 10418 10423
refl 10383
law 10425
subst 10386 10382 10334 10424 10426
+ 10222 1
+ 9850 128
= 10428 10429
+ 10355 5
+ 10431 1
= 10432 10356
all 10433
spec 23 9831 2960
spec 10434 112 10435
spec 10430 9963 10436
subst 10331 10383 10335 10427 10437
subst 10331 10335 10279 10381 10438
refl 10327
law 10440
subst 10330 10326 10279 10439 10441
+ 10223 1
+ 9849 10428
= 10443 10444
spec 9893 9832 9894
spec 10445 9963 10446
subst 10276 10327 10280 10442 10447
subst 10276 10280 10229 10325 10448
refl 10272
law 10450
subst 10275 10271 10229 10449 10451
+ 10224 1
+ 17 10443
= 10453 10454
spec 9905 9833 9906
spec 10455 9963 10456
subst 10226 10272 10230 10452 10457
subst 10226 10230 9837 10270 10458
+ 9834 8568
+ 10224 9817
= 10461 10453
= 9817 1
* 9955 1
* 9959 5
= 10465 1
* 9954 1
+ 55 10467
* 9958 5
+ 217 10469
= 10470 1
+ 1 10467
+ 5 10469
= 10473 8
= 10469 1
* 9827 1
+ 10476 10160
* 9846 5
* 436 5
+ 10478 10479
= 10480 1
+ 9828 10160
+ 9847 10479
= 10483 9868
* 436 1
= 10485 10172
spec 66 251 2960
spec 10486 1 10487
refl 10482
law 10489
subst 10484 10160 9829 10488 10490
+ 1 10479
= 10480 10492
= 10478 1
* 127 9829
* 251 9848
= 10496 1
* 3522 251
* 9831 1
* 5 10160
= 10499 10500
spec 86 1 2960
spec 85 127 10502
spec 10501 251 10503
* 127 1
* 10505 251
* 251 5
* 10507 436
= 10508 10172
= 10160 9829
spec 66 127 2960
spec 10510 1 10511
refl 10506
law 10513
subst 10509 10505 3522 10512 10514
= 1 10508
* 10507 1
* 251 59
= 10517 10518
* 10479 1
* 436 59
= 10520 10521
all 10522
spec 86 127 2960
spec 10523 1 10524
spec 10519 251 10525
subst 10516 10506 10495 10526 10514
subst 10497 10506 10498 10515 10527
subst 10497 10498 9828 10504 10528
* 127 10160
* 251 10479
= 10531 10160
refl 10530
law 10533
subst 10532 10160 9829 10488 10534
* 9846 1
* 251 10485
= 10536 10537
spec 10523 251 10524
spec 10538 1 10539
subst 10494 10530 10495 10535 10540
subst 10494 10495 9828 10529 10541
refl 10477
law 10543
subst 10493 10476 9828 10542 10544
subst 10481 10482 9962 10491 10545
* 9958 1
+ 10536 10485
= 10547 10548
* 10117 1
* 9887 1
+ 10551 59
= 10550 10552
all 10553
spec 80 9827 2960
spec 10554 251 10555
spec 10549 1 10556
subst 10475 10477 9962 10546 10557
refl 10472
law 10559
subst 10474 10467 9962 10558 10560
+ 1 10469
= 10470 10562
refl 10468
law 10564
subst 10563 55 1 5789 10565
subst 10471 10472 9963 10561 10566
* 9959 1
+ 55 10547
= 10568 10569
spec 10166 9954 10167
spec 10570 1 10571
subst 10466 10468 9963 10567 10572
= 9817 64
subst 10574 7968 9955 10205 9820
subst 10463 10464 9963 10573 10575
refl 10460
law 10577
subst 10462 8568 9963 10576 10578
+ 1 9817
= 9825 10580
= 9813 1
= 9813 8743
= 9812 1
= 9812 70
refl 9806
law 10586
subst 10585 7968 9955 10205 10587
subst 10584 9989 9841 10034 10588
refl 9807
law 10590
subst 10583 9806 9841 10589 10591
subst 10582 9871 9834 9909 10592
+ 9807 8568
refl 10594
law 10595
subst 10581 9807 9834 10593 10596
subst 9826 10460 10221 10579 10597
subst 9826 10221 9837 10459 10598
subst 9826 9837 9800 10220 10599
subst 9815 8568 17 9824 10600
subst 9805 9807 436 9811 10601
mp 9801 9802 10602
intro 10603
mp 9798 2960 10604
intro 10605
gen 10606
mp 9793 2960 10607
intro 10608
dne 10609
mp 9790 2960 10610
intro 10611
gen 10612
mp 267 9785 10613
intro 10614
dne 10615
mp 1686 9779 10616
intro 10617
intro 10618
intro 10619
gen 10620
gen 10621
gen 10622
gen 10623
gen 10624
mp 1696 9772 10625
intro 10626
* 127 112
+ 10628 17
* 1867 10629
+ 112 10630
= 10631 1
* 5 112
* 1 10633
* 17 112
* 1 10635
* 112 112
* 17 10637
* 1 10638
+ 17 10635
+ 5 10640
+ 10639 10641
+ 10636 10642
+ 10634 10643
+ 64 10644
* 5 10629
+ 10646 112
* 10647 234
+ 10648 17
= 1 10649
= 10649 1
+ 10639 10640
+ 10636 10652
+ 10634 10653
+ 64 10654
+ 10655 5
* 5 17
* 17 127
* 5 10658
* 112 127
* 5 10660
* 127 127
* 112 10662
* 5 10663
+ 112 10660
+ 10664 10665
+ 10661 10666
+ 10659 10667
+ 10657 10668
+ 10669 17
= 10670 1
+ 10654 5
+ 64 10672
+ 10668 17
+ 10657 10674
+ 10657 1
= 10675 10676
= 10674 1
+ 10653 5
+ 10634 10679
+ 10667 17
+ 10659 10681
+ 10659 1
= 10682 10683
= 10681 1
+ 10652 5
+ 10636 10686
+ 10666 17
+ 10661 10688
+ 10661 1
= 10689 10690
= 10688 1
+ 10640 5
+ 10639 10693
+ 10665 17
+ 10664 10695
+ 10664 1
= 10696 10697
= 10695 1
+ 5 10635
+ 17 10700
+ 112 25
+ 17 113
= 10702 10703
all 10421
spec 34 17 2960
spec 10705 5 10706
spec 10704 10635 10707
+ 10635 5
+ 17 10709
+ 10660 17
+ 112 10711
= 10712 113
+ 10660 1
+ 1 10660
= 10714 10715
spec 15 10635 2960
spec 10716 5 10717
refl 10710
law 10719
subst 10713 10709 10700 10718 10720
+ 10665 1
+ 112 10714
= 10722 10723
+ 7477 1
= 10725 10419
all 10726
spec 23 17 2960
spec 10727 10635 10728
spec 10724 5 10729
subst 10699 10710 10701 10721 10730
subst 10699 10701 10641 10708 10731
refl 10694
law 10733
subst 10698 10693 10641 10732 10734
+ 10666 1
+ 10664 10722
= 10736 10737
* 251 251
* 127 10739
* 17 10740
+ 10741 5
+ 10742 1
+ 10741 8
= 10743 10744
all 10745
spec 23 10639 2960
spec 10746 10640 10747
spec 10738 5 10748
subst 10692 10694 10642 10735 10749
refl 10687
law 10751
subst 10691 10686 10642 10750 10752
+ 10667 1
+ 10661 10736
= 10754 10755
* 17 9827
+ 10757 5
+ 10758 1
+ 10757 8
= 10759 10760
all 10761
spec 23 10636 2960
spec 10762 10652 10763
spec 10756 5 10764
subst 10685 10687 10643 10753 10765
refl 10680
law 10767
subst 10684 10679 10643 10766 10768
+ 10668 1
+ 10659 10754
= 10770 10771
* 112 251
* 17 10773
+ 10774 5
+ 10775 1
+ 10774 8
= 10776 10777
all 10778
spec 23 10634 2960
spec 10779 10653 10780
spec 10772 5 10781
subst 10678 10680 10644 10769 10782
refl 10673
law 10784
subst 10677 10672 10644 10783 10785
+ 10669 1
+ 10657 10770
= 10787 10788
+ 10709 1
+ 10635 8
= 10790 10791
all 10792
spec 23 64 2960
spec 10793 10654 10794
spec 10789 5 10795
subst 10671 10673 10645 10786 10796
= 10649 42
= 10648 1
+ 10636 17
+ 64 10800
* 10801 4297
+ 10661 112
+ 10657 10803
* 10804 4706
= 10805 1
+ 64 10634
+ 10807 10653
+ 10657 10659
+ 10809 1
+ 10657 10683
= 10810 10811
spec 10793 10634 10794
spec 10812 10653 10813
* 64 4297
* 10800 4297
+ 10815 10816
* 10657 4706
* 10803 4706
+ 10818 10819
= 10820 1
+ 10807 10816
+ 10809 10819
= 10823 10810
= 10819 1
+ 10636 10639
+ 10826 10640
+ 10661 10664
+ 10828 1
+ 10661 10697
= 10829 10830
spec 10762 10639 10763
spec 10831 10640 10832
* 10636 4297
* 17 4297
+ 10834 10835
* 10661 4706
* 112 4706
+ 10837 10838
= 10839 1
+ 10826 10835
+ 10828 10838
= 10842 10829
= 10838 1
+ 10001 10635
* 112 51
+ 10846 10660
= 10847 10715
spec 53 17 2960
refl 10845
law 10850
subst 10848 10001 17 10849 10851
* 112 216
+ 10846 1477
= 10853 10854
* 127 8
* 127 5
+ 10857 10505
= 10856 10858
all 10859
spec 74 17 2960
spec 10860 51 10861
spec 10855 112 10862
subst 10844 10845 10640 10852 10863
refl 10841
law 10865
subst 10843 10835 10640 10864 10866
+ 1 10838
= 10839 10868
= 10837 1
* 10636 51
* 10636 112
+ 10871 10872
* 10661 51
* 10661 127
+ 10874 10875
= 10876 1
+ 10636 10872
+ 10661 10875
= 10879 10690
= 10875 1
* 10635 112
* 1 10882
* 10660 127
* 5 10884
= 10885 59
* 10660 1
* 112 10505
= 10887 10888
* 10857 1
* 127 59
= 10890 10891
all 10892
spec 86 17 2960
spec 10893 112 10894
spec 10889 112 10895
refl 10883
law 10897
subst 10886 10882 10638 10896 10898
* 10661 1
* 5 10887
= 10900 10901
spec 85 10635 10502
spec 10902 112 10903
subst 10881 10883 10639 10899 10904
refl 10878
law 10906
subst 10880 10872 10639 10905 10907
+ 1 10875
= 10876 10909
spec 53 10636 2960
refl 10873
law 10912
subst 10910 10871 10636 10911 10913
subst 10877 10878 10826 10908 10914
* 10661 216
+ 10874 10900
= 10916 10917
* 10757 8
* 10757 5
* 10757 1
+ 10920 10921
= 10919 10922
all 10923
spec 74 10636 2960
spec 10924 51 10925
spec 10918 112 10926
subst 10870 10873 10826 10915 10927
refl 10836
law 10929
subst 10869 10834 10826 10928 10930
subst 10840 10841 10827 10867 10931
* 10803 1
+ 10900 1477
= 10933 10934
* 10758 1
+ 10921 59
= 10936 10937
all 10938
spec 80 10636 2960
spec 10939 17 10940
spec 10935 4297 10941
subst 10825 10836 10827 10932 10942
subst 10825 10827 10653 10833 10943
refl 10822
law 10945
subst 10824 10816 10653 10944 10946
+ 1 10819
= 10820 10948
= 10818 1
* 64 51
* 64 112
+ 10951 10952
* 10657 51
* 10657 127
+ 10954 10955
= 10956 1
+ 64 10952
+ 10657 10955
= 10959 10676
* 10657 1
* 5 70
= 10961 10962
spec 85 5 10502
spec 10963 112 10964
refl 10958
law 10966
subst 10960 10952 10634 10965 10967
+ 1 10955
= 10956 10969
spec 53 64 2960
refl 10953
law 10972
subst 10970 10951 64 10971 10973
subst 10957 10958 10807 10968 10974
* 10657 216
+ 10954 10961
= 10976 10977
* 10635 8
* 10635 5
* 10635 1
+ 10980 10981
= 10979 10982
all 10983
spec 74 64 2960
spec 10984 51 10985
spec 10978 112 10986
subst 10950 10953 10807 10975 10987
refl 10817
law 10989
subst 10949 10815 10807 10988 10990
subst 10821 10822 10808 10947 10991
* 10804 1
+ 10961 10933
= 10993 10994
* 10709 1
+ 10981 59
= 10996 10997
all 10998
spec 80 64 2960
spec 10999 10800 11000
spec 10995 4297 11001
subst 10806 10817 10808 10992 11002
subst 10806 10808 10655 10814 11003
* 10801 232
* 10804 234
= 11006 10993
= 234 1
+ 112 51
spec 10399 51 10400
= 1 10175
= 10175 1
s 5132
= 10181 193
add0 112
law 11015
refl 11013
law 11017
subst 11014 5132 112 11016 11018
addS 112 0
law 11020
subst 11012 11013 232 11019 11021
refl 11009
law 11023
subst 11011 11009 232 11022 11024
subst 11008 11009 4297 11010 11025
refl 11005
law 11027
subst 11007 232 4297 11026 11028
* 1 234
= 10648 11030
= 10647 1
+ 64 10636
+ 11033 17
+ 10657 10661
+ 11035 1
+ 10657 10690
= 11036 11037
spec 10793 10636 10794
spec 11038 17 11039
= 10647 7661
= 10646 1
* 1 10700
* 5 25
+ 10657 59
= 11044 11045
spec 73 5 10052
spec 11046 10635 11047
= 10646 59
= 10629 1
= 10629 42
= 10505 3522
spec 66 112 2960
spec 11052 17 11053
refl 1665
law 11055
subst 11051 1571 10635 11054 11056
subst 11050 10709 10700 10718 11057
refl 1668
law 11059
subst 11049 1665 10700 11058 11060
subst 11042 11043 11033 11048 11061
refl 1669
law 11063
subst 11041 1668 11033 11062 11064
subst 11032 11034 10801 11040 11065
refl 1670
law 11067
subst 11031 1669 10801 11066 11068
subst 10799 11005 10802 11029 11069
subst 10799 10802 10655 11004 11070
refl 1671
law 11072
subst 10798 1670 10655 11071 11073
subst 10651 10656 10645 10797 11074
subst 10650 1671 10645 11075 11073
+ 10639 10700
+ 10636 11077
+ 10634 11078
+ 64 11079
+ 17 11080
+ 17 10660
+ 10664 11082
+ 10661 11083
+ 10659 11084
+ 10657 11085
+ 112 11086
= 11087 1
+ 17 11079
+ 64 11089
+ 112 11085
+ 10657 11091
= 11092 10676
= 11091 1
+ 17 11078
+ 10634 11095
+ 112 11084
+ 10659 11097
= 11098 10683
= 11097 1
+ 17 11077
+ 10636 11101
+ 112 11083
+ 10661 11103
= 11104 10690
= 11103 1
+ 10639 10701
+ 112 11082
+ 10664 11108
= 11109 10697
refl 11107
law 11111
subst 11110 10701 10641 10708 11112
+ 112 10697
+ 10664 113
= 11114 11115
spec 10705 10639 10706
spec 11116 10700 11117
subst 11106 11107 10642 11113 11118
refl 11102
law 11120
subst 11105 11101 10642 11119 11121
+ 112 10690
+ 10661 113
= 11123 11124
spec 10705 10636 10706
spec 11125 11077 11126
subst 11100 11102 10643 11122 11127
refl 11096
law 11129
subst 11099 11095 10643 11128 11130
+ 112 10683
+ 10659 113
= 11132 11133
spec 10705 10634 10706
spec 11134 11078 11135
subst 11094 11096 10644 11131 11136
refl 11090
law 11138
subst 11093 11089 10644 11137 11139
+ 112 10676
+ 10657 113
= 11141 11142
spec 10705 64 10706
spec 11143 11079 11144
subst 11088 11090 10645 11140 11145
= 10631 113
= 10630 1
* 1 112
+ 1 11149
+ 51 11150
* 11151 10700
* 5 127
+ 5 11153
+ 51 11154
* 11155 11082
= 11156 1
+ 10634 10826
+ 64 11158
+ 10700 11159
+ 10659 10828
+ 10657 11161
+ 11082 11162
= 11163 1
+ 10639 10635
+ 10636 11165
+ 10634 11166
+ 64 11167
+ 5 11168
+ 10664 10660
+ 10661 11170
+ 10659 11171
+ 10657 11172
+ 17 11173
= 11174 1
+ 5 11167
+ 64 11176
+ 17 11172
+ 10657 11178
= 11179 10676
= 11178 1
+ 5 11166
+ 10634 11182
+ 17 11171
+ 10659 11184
= 11185 10683
= 11184 1
+ 5 11165
+ 10636 11188
+ 17 11170
+ 10661 11190
= 11191 10690
+ 17 10697
+ 10664 25
= 11193 11194
spec 10252 10639 10253
spec 11195 10635 11196
refl 11189
law 11198
subst 11192 11188 11077 11197 11199
+ 17 10690
+ 10661 25
= 11201 11202
spec 10252 10636 10253
spec 11203 11165 11204
subst 11187 11189 11078 11200 11205
refl 11183
law 11207
subst 11186 11182 11078 11206 11208
+ 17 10683
+ 10659 25
= 11210 11211
spec 10252 10634 10253
spec 11212 11166 11213
subst 11181 11183 11079 11209 11214
refl 11177
law 11216
subst 11180 11176 11079 11215 11217
+ 17 10676
+ 10657 25
= 11219 11220
spec 10252 64 10253
spec 11221 11167 11222
subst 11175 11177 11080 11218 11223
+ 10635 11159
+ 5 11225
+ 10660 11162
+ 17 11227
= 11228 25
= 11227 1
+ 10635 11158
+ 64 11231
+ 10660 11161
+ 10657 11233
= 11234 10676
= 11233 1
+ 10635 10826
+ 10634 11237
+ 10660 10828
+ 10659 11239
= 11240 10683
= 11239 1
+ 10635 10639
+ 10636 11243
+ 10660 10664
+ 10661 11245
= 11246 10690
spec 10716 10639 10717
refl 11244
law 11249
subst 11247 11243 11165 11248 11250
+ 10660 10690
+ 10661 10714
= 11252 11253
+ 9827 8
+ 9827 1
+ 5 11256
= 11255 11257
all 11258
spec 34 10635 2960
spec 11259 10636 11260
spec 11254 10639 11261
subst 11242 11244 11166 11251 11262
refl 11238
law 11264
subst 11241 11237 11166 11263 11265
+ 10660 10683
+ 10659 10714
= 11267 11268
spec 11259 10634 11260
spec 11269 10826 11270
subst 11236 11238 11167 11266 11271
refl 11232
law 11273
subst 11235 11231 11167 11272 11274
+ 10660 10676
+ 10657 10714
= 11276 11277
spec 11259 64 11260
spec 11278 11158 11279
subst 11230 11232 11168 11275 11280
refl 11226
law 11282
subst 11229 11225 11168 11281 11283
+ 11082 1
+ 17 10714
= 11285 11286
spec 9905 10635 9906
spec 11287 11159 11288
subst 11164 11226 11169 11284 11289
subst 11164 11169 11080 11224 11290
* 51 10700
* 11150 10700
+ 11292 11293
* 51 11082
* 11154 11082
+ 11295 11296
= 11297 1
+ 10700 11293
+ 11082 11296
= 11300 11285
= 11296 1
+ 10634 10639
+ 11033 11303
+ 10659 10664
+ 11035 11305
= 11306 1
+ 10636 11303
+ 64 11308
+ 10661 11305
+ 10657 11310
= 11311 10676
+ 10661 10683
+ 10659 10690
= 11313 11314
+ 10757 1
+ 5 11316
= 10760 11317
all 11318
spec 34 10636 2960
spec 11319 10634 11320
spec 11315 10639 11321
refl 11309
law 11323
subst 11312 11308 11158 11322 11324
spec 11038 11303 11039
subst 11307 11309 11159 11325 11326
* 11149 10700
+ 11043 11328
* 5 11082
* 11153 11082
+ 11330 11331
= 11332 1
+ 11033 11328
+ 11035 11331
= 11335 11036
= 11331 1
* 11149 5
* 11149 10635
+ 11338 11339
* 11153 17
* 11153 10660
+ 11341 11342
= 11343 1
+ 10634 11339
+ 10659 11342
= 11346 10683
= 11342 1
* 112 10635
* 1 11349
* 127 10660
* 5 11351
= 11352 59
= 11351 1
* 1571 112
* 10628 127
= 11356 3522
refl 11355
law 11358
subst 11357 1571 10635 11054 11359
= 1 11356
* 10628 1
* 127 1477
= 11362 11363
all 10519
spec 86 112 2960
spec 11365 17 11366
spec 11364 112 11367
subst 11361 11355 11349 11368 11359
subst 11354 11355 10882 11360 11369
subst 11354 10882 10638 10896 11370
refl 11350
law 11372
subst 11353 11349 10638 11371 11373
* 11153 1
* 5 10505
= 11375 11376
spec 85 112 10502
spec 11377 10635 11378
subst 11348 11350 10639 11374 11379
refl 11345
law 11381
subst 11347 11339 10639 11380 11382
+ 1 11342
= 11343 11384
= 11341 1
* 1 148
* 5 146
= 11388 59
spec 11052 5 11053
refl 11387
law 11391
subst 11389 148 10633 11390 11392
spec 11377 5 11378
subst 11386 11387 10634 11393 11394
refl 11340
law 11396
subst 11385 11338 10634 11395 11397
subst 11344 11345 11303 11383 11398
* 11153 25
+ 11341 11375
= 11400 11401
* 17 251
* 11403 8
* 11403 5
* 11403 1
+ 11405 11406
= 11404 11407
all 11408
spec 74 11149 2960
spec 11409 5 11410
spec 11402 10635 11411
subst 11337 11340 11303 11399 11412
refl 11334
law 11414
subst 11336 11328 11303 11413 11415
+ 1 11331
= 11332 11417
refl 11329
law 11419
subst 11418 11043 11033 11048 11420
subst 11333 11334 11304 11416 11421
* 11154 1
+ 59 11375
= 11423 11424
spec 79 11149 10077
spec 11425 10700 11426
subst 11302 11329 11304 11422 11427
subst 11302 11304 11159 11327 11428
refl 11299
law 11430
subst 11301 11293 11159 11429 11431
+ 1 11296
= 11297 11433
= 11295 1
* 51 10635
+ 217 11436
* 51 10660
+ 6460 11438
= 11439 1
+ 5 11436
+ 17 11438
= 11442 25
spec 56 10635 2960
refl 11441
law 11445
subst 11443 11436 10635 11444 11446
+ 1 11438
= 11439 11448
spec 56 5 2960
refl 11437
law 11451
subst 11449 217 5 11450 11452
subst 11440 11441 10700 11447 11453
* 51 25
+ 6460 55
= 11455 11456
* 51 8
+ 217 55
= 11458 11459
all 11460
spec 74 51 2960
spec 11461 5 11462
spec 11457 10635 11463
subst 11435 11437 10700 11454 11464
refl 11294
law 11466
subst 11434 11292 10700 11465 11467
subst 11298 11299 11160 11432 11468
* 11155 1
+ 55 11423
= 11470 11471
spec 10166 11150 10167
spec 11472 10700 11473
subst 11157 11294 11160 11469 11474
subst 11157 11160 11080 11291 11475
* 11151 1665
* 11155 10629
= 11478 11470
refl 11477
law 11480
subst 11479 1665 10700 11058 11481
* 1 10629
= 10630 11483
= 1867 1
+ 11150 51
+ 11154 51
= 11487 1
+ 51 11149
+ 1 11489
+ 5 216
= 11491 3762
spec 34 1 2960
spec 33 51 11493
spec 11492 11149 11494
+ 11149 51
+ 1 11496
+ 11153 51
+ 5 11498
= 11499 8
+ 11153 1
+ 1 11153
= 11501 11502
spec 15 11149 2960
spec 11503 51 11504
refl 11497
law 11506
subst 11500 11496 11489 11505 11507
+ 11154 1
+ 5 11501
= 11509 11510
spec 22 11149 9948
spec 11511 51 11512
subst 11488 11497 11490 11508 11513
subst 11488 11490 11151 11495 11514
s 11150
= 1 11487
+ 11150 0
s 11518
+ 11154 0
s 11520
= 11521 193
add0 11150
law 11523
refl 11519
law 11525
subst 11522 11518 11150 11524 11526
addS 11150 0
law 11528
subst 11488 11519 11516 11527 11529
refl 11486
law 11531
subst 11517 11486 11516 11530 11532
= 1867 193
= 1770 1
* 4297 1
* 4706 5
= 11537 1
+ 55 1477
+ 217 10857
= 11540 1
+ 1 1477
+ 5 10857
= 11543 8
spec 11052 1 11053
refl 11542
law 11546
subst 11544 1477 11149 11545 11547
+ 1 10857
= 11540 11549
refl 11539
law 11551
subst 11550 55 1 5789 11552
subst 11541 11542 11150 11548 11553
* 4706 1
+ 55 10505
= 11555 11556
spec 10166 112 10167
spec 11557 1 11558
subst 11538 11539 11150 11554 11559
= 1770 64
refl 1526
law 11562
subst 11561 232 4297 11026 11563
subst 11535 11536 11150 11560 11564
refl 1664
law 11566
subst 11534 1526 11150 11565 11567
subst 11485 11516 11486 11533 11568
subst 11485 11486 11151 11515 11569
refl 1666
law 11571
subst 11484 1664 11151 11570 11572
subst 11148 11477 11152 11482 11573
subst 11148 11152 11080 11476 11574
refl 1667
law 11576
subst 11147 1666 11080 11575 11577
subst 10632 11081 10645 11146 11578
subst 10632 10645 1671 11076 11579
gen 11580
gen 11581
gen 11582
gen 11583
mp 1676 10627 11584
intro 11585
imp 1645 9350
all 11587
imp 11588 89
all 11589
imp 11590 89
imp 204 11591
all 11592
spec 11592 1 2960
spec 92 1 2960
mp 92 11594 11595
intro 11596
imp 1525 9350
all 11598
imp 11599 89
all 11600
imp 11601 89
imp 1601 11602
imp 11592 11603
all 11604
imp 2121 1654
all 11606
imp 11607 89
all 11608
imp 11609 89
imp 97 11610
ind 11592
* 6 112
s 11613
* 11614 1
* 326 0
s 11616
= 11615 11617
imp 11618 89
all 11619
imp 11620 89
imp 2121 11621
all 11622
spec 11608 0 2960
spec 181 1 2960
imp 97 186
imp 1440 11626
= 233 17
imp 11628 89
all 11629
imp 11630 89
imp 108 6547
imp 11631 11632
all 11633
spec 125 193 2960
spec 11634 0 11635
spec 11627 1 11636
mp 2121 11637 2960
spec 97 1 2960
mp 97 11638 11639
mp 180 11625 11640
intro 11641
dne 11642
intro 11643
gen 11644
mp 11623 11624 11645
intro 11646
intro 11647
mp 11611 11612 11648
spec 8527 5 8528
mp 102 11650 8530
mp 1601 11651 2960
mp 204 2960 11652
= 7 234
imp 11654 89
all 11655
imp 11656 89
* 8003 17
s 11658
= 9360 11659
imp 11660 89
all 11661
imp 11662 89
imp 11657 11663
all 11664
imp 11665 89
all 11666
imp 11667 89
* 1606 5
= 11669 9567
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
all 11674
* 1720 5
= 11676 9578
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
imp 9341 11683
imp 5178 11684
imp 8001 11685
imp 7994 11686
imp 7545 8051
imp 1468 11688
all 11689
* 1886 5
s 9603
= 11691 11692
imp 11693 89
all 11694
imp 11695 89
imp 11696 89
all 11697
imp 11698 89
imp 1601 11699
imp 8132 11700
imp 11690 11701
imp 8047 11702
all 11703
= 216 564
imp 11705 89
all 11706
imp 11707 89
= 59 302
imp 11709 89
all 11710
imp 11711 89
imp 1586 11712
imp 1468 11713
all 11714
* 1918 5
* 7255 1
s 11717
= 11716 11718
imp 11719 89
all 11720
imp 11721 89
imp 11722 89
all 11723
imp 11724 89
imp 1601 11725
imp 1597 11726
imp 11715 11727
imp 11708 11728
all 11729
all 11730
spec 1622 112 2960
spec 11731 17 11732
spec 11704 17 11733
spec 11687 5 11734
mp 1582 11735 2960
mp 1593 11736 2960
spec 92 17 2960
mp 5101 11737 11738
mp 1939 11739 2960
* 9708 17
s 11741
= 9740 11742
imp 11743 89
all 11744
imp 11745 89
imp 256 11746
all 11747
imp 11748 89
all 11749
imp 11750 89
= 7 437
imp 11752 89
all 11753
imp 11754 89
* 8276 1
* 8307 17
s 11757
= 11756 11758
imp 11759 89
all 11760
imp 11761 89
imp 11755 11762
all 11763
imp 11764 89
all 11765
imp 11766 89
* 127 11742
+ 11768 17
* 9708 11769
s 11770
= 9740 11771
imp 11772 89
all 11773
imp 11774 89
imp 256 11775
all 11776
* 17 9567
+ 11778 1
spec 11765 11779 2960
* 1918 1
= 11781 5
imp 11782 89
all 11783
imp 11784 89
s 9817
* 9409 11786
* 112 11786
+ 11788 5
* 8003 11789
s 11790
= 1 11771
* 9708 1
s 11793
* 127 11794
+ 11795 1
* 9708 11796
s 11797
* 9710 11794
= 11798 11799
* 8307 1
s 11801
* 5 11802
+ 11803 1
* 8307 11804
s 11805
* 8307 5
s 11807
* 11808 11802
= 11806 11809
all 11810
spec 1633 8003 2960
spec 11811 112 11812
spec 11800 5 11813
refl 11791
law 11815
subst 11792 11791 11787 11814 11816
= 1 127
imp 11818 89
* 9710 11742
= 9740 11820
imp 11821 89
all 11822
imp 11823 89
* 8307 251
s 11825
= 11781 11826
imp 11827 89
all 11828
imp 11829 89
* 11826 5
= 11781 11831
imp 11832 89
all 11833
imp 11834 89
imp 11830 11835
= 9660 17
imp 11837 89
all 11838
imp 11839 89
= 9660 69
imp 11841 89
all 11842
imp 11843 89
imp 11840 11844
all 11845
* 193 436
s 11847
spec 1488 11848 2960
spec 11846 9409 11849
spec 11836 11786 11850
= 7 251
imp 11852 89
all 11853
imp 11854 89
= 11756 11826
imp 11856 89
all 11857
imp 11858 89
imp 9737 11859
spec 11860 1 2960
spec 209 127 9293
spec 1491 1 2960
spec 1490 127 11863
mp 256 11864 2960
mp 7401 11862 11865
mp 11819 11866 2960
mp 11855 11861 11867
mp 9744 11851 11868
mp 11824 2960 11869
intro 11870
* 8307 112
s 11872
* 11826 11873
= 11756 11874
imp 11875 89
all 11876
imp 11877 89
subst 3446 1 127 2960 4899
* 692 1
= 11880 5
imp 11881 89
all 11882
imp 11883 89
* 11786 9409
= 1 11820
* 9710 1
* 1 9710
= 11887 11888
spec 66 9409 2960
spec 11889 11786 11890
refl 11787
law 11892
subst 11886 11787 11885 11891 11893
* 7225 1
= 11895 11742
imp 11896 89
all 11897
imp 11898 89
= 11880 11873
imp 11900 89
all 11901
imp 11902 89
* 11873 5
= 11880 11904
imp 11905 89
all 11906
imp 11907 89
imp 11903 11908
* 707 697
s 11910
* 11911 1
= 11912 17
imp 11913 89
all 11914
imp 11915 89
= 11912 69
imp 11917 89
all 11918
imp 11919 89
imp 11916 11920
all 11921
spec 1488 1062 2960
spec 11922 11786 11923
spec 11909 9409 11924
* 1062 17
= 11926 11786
spec 11897 17 2960
mp 11927 11928 2960
intro 11929
mp 11899 11925 11930
subst 11884 11885 11787 11894 11931
subst 11878 127 1 11879 11932
mp 11824 2960 11933
intro 11934
mp 11819 11871 11935
intro 11936
dne 11937
subst 11785 11787 11791 11817 11938
intro 11939
gen 11940
mp 11777 11780 11941
intro 11942
mp 11767 2960 11943
intro 11944
gen 11945
mp 11672 2960 11946
intro 11947
dne 11948
mp 11751 2960 11949
intro 11950
gen 11951
mp 11675 11740 11952
intro 11953
dne 11954
mp 11668 2960 11955
intro 11956
gen 11957
mp 11590 11653 11958
intro 11959
dne 11960
intro 11961
intro 11962
gen 11963
mp 11605 11649 11964
mp 11593 11597 11965
intro 11966
intro 11967
gen 11968
gen 11969
mp 1663 11586 11970
intro 11971
s 148
* 17 11973
+ 11974 5
* 112 11975
s 11976
= 11977 1
* 17 17
* 5 11979
* 1 11980
* 1 17
+ 11982 10657
+ 11981 11983
+ 51 11984
s 1571
* 11986 11973
= 1 11987
= 11987 1
+ 51 10657
+ 51 11982
* 11990 11991
+ 51 10635
+ 51 10633
* 11993 11994
= 11995 1
+ 11981 10657
+ 11991 11997
* 5 10638
+ 11999 10635
+ 11994 12000
= 12001 1
+ 11982 11997
+ 51 12003
+ 10633 12000
+ 51 12005
= 12006 216
+ 11999 1
+ 10633 12008
+ 10633 1
+ 11999 12010
= 12009 12011
+ 10658 8
+ 10658 1
+ 5 12014
= 12013 12015
all 12016
spec 34 11982 2960
spec 12017 11981 12018
spec 12012 10657 12019
refl 12004
law 12021
subst 12007 12003 11984 12020 12022
+ 11994 1
+ 51 12010
= 12024 12025
spec 3764 11982 3765
spec 12026 11997 12027
subst 12002 12004 11985 12023 12028
* 51 11991
* 10657 11991
+ 12030 12031
* 51 11994
* 10635 11994
+ 12033 12034
= 12035 1
+ 11991 12031
+ 11994 12034
= 12038 12024
= 12034 1
+ 10657 11981
+ 10635 1
+ 1 10635
= 12042 12043
spec 15 10657 2960
spec 12044 11981 12045
* 10657 11982
+ 10954 12047
* 10635 51
* 10635 10633
+ 12049 12050
= 12051 1
+ 10657 12047
+ 10635 12050
= 12054 12042
= 12050 1
* 1 11979
* 5 12057
* 5 10637
* 17 12059
= 12060 1
* 64 11979
spec 10963 11979 10964
* 59 11979
* 69 10637
* 1 10637
= 12065 12066
= 70 11982
spec 66 5 2960
spec 12068 1 12069
refl 12064
law 12071
subst 12067 59 64 12070 12072
= 1 12065
* 148 1
* 112 59
= 12075 12076
all 12077
spec 86 5 2960
spec 12078 1 12079
spec 84 11979 12080
subst 12074 12064 12058 12081 12072
subst 12061 12064 12062 12073 12082
subst 12061 12062 11981 12063 12083
* 17 11982
* 5 12085
* 112 10633
* 17 12087
= 12088 70
= 12087 1
* 11982 17
* 10633 1
* 5 1477
= 12092 12093
spec 85 17 10502
spec 12094 17 12095
* 70 17
* 148 112
= 12098 11149
= 1477 11149
spec 66 17 2960
spec 12100 1 12101
refl 12097
law 12103
subst 12099 70 11982 12102 12104
= 1 12098
spec 10893 1 10894
spec 12077 17 12107
subst 12106 12097 12085 12108 12104
subst 12090 12097 12091 12105 12109
subst 12090 12091 12057 12096 12110
refl 12086
law 12112
subst 12089 12085 12057 12111 12113
* 17 1477
= 10981 12115
spec 12078 17 12079
spec 12116 11982 12117
subst 12056 12086 12058 12114 12118
subst 12056 12058 11981 12084 12119
refl 12053
law 12121
subst 12055 12047 11981 12120 12122
+ 1 12050
= 12051 12124
spec 53 10657 2960
refl 12048
law 12127
subst 12125 10954 10657 12126 12128
subst 12052 12053 12041 12123 12129
* 10635 216
+ 12049 10981
= 12131 12132
* 10660 8
* 10660 5
+ 12135 10887
= 12134 12136
all 12137
spec 74 10657 2960
spec 12138 51 12139
spec 12133 11982 12140
subst 12040 12048 12041 12130 12141
subst 12040 12041 11997 12046 12142
refl 12037
law 12144
subst 12039 12031 11997 12143 12145
+ 1 12034
= 12035 12147
= 12033 1
* 51 51
* 51 11982
+ 12150 12151
* 51 10633
+ 12150 12153
= 12154 1
+ 51 12151
+ 51 12153
= 12157 216
spec 56 11982 2960
refl 12156
law 12160
subst 12158 12151 11982 12159 12161
+ 1 12153
= 12154 12163
spec 56 51 2960
refl 12152
law 12166
subst 12164 12150 51 12165 12167
subst 12155 12156 11991 12162 12168
* 51 216
+ 12150 55
= 12170 12171
spec 11461 51 11462
spec 12172 11982 12173
subst 12149 12152 11991 12169 12174
refl 12032
law 12176
subst 12148 12030 11991 12175 12177
subst 12036 12037 11998 12146 12178
* 11993 1
+ 55 10981
= 12180 12181
spec 10166 10657 10167
spec 12182 11991 12183
subst 11996 12032 11998 12179 12184
subst 11996 11998 11985 12029 12185
* 11990 1624
* 11993 11973
= 12188 12180
= 11973 1
+ 11982 51
+ 1 10633
= 12010 12192
spec 15 11982 2960
spec 12193 51 12194
s 11982
+ 10633 51
= 1 12197
= 12197 1
+ 11982 0
s 12200
+ 10633 0
s 12202
= 12203 193
add0 11982
law 12205
refl 12201
law 12207
subst 12204 12200 11982 12206 12208
addS 11982 0
law 12210
subst 12199 12201 12196 12209 12211
refl 12191
law 12213
subst 12198 12191 12196 12212 12214
= 11973 193
refl 1624
law 12217
subst 12216 70 11982 12102 12218
subst 12190 12196 12191 12215 12219
subst 12190 12191 11991 12195 12220
refl 12187
law 12222
subst 12189 1624 11991 12221 12223
* 1 11973
= 11987 12225
= 11986 1
+ 10657 51
spec 12044 51 12045
s 10657
+ 10635 51
= 1 12231
= 12231 1
+ 10657 0
s 12234
+ 10635 0
s 12236
= 12237 193
add0 10657
law 12239
refl 12235
law 12241
subst 12238 12234 10657 12240 12242
addS 10657 0
law 12244
subst 12233 12235 12230 12243 12245
refl 12228
law 12247
subst 12232 12228 12230 12246 12248
= 11986 193
spec 12100 5 12101
refl 1629
law 12252
subst 12250 69 10657 12251 12253
subst 12227 12230 12228 12249 12254
subst 12227 12228 11990 12229 12255
refl 1630
law 12257
subst 12226 1629 11990 12256 12258
subst 11989 12187 11992 12224 12259
subst 11989 11992 11985 12186 12260
subst 11988 1630 11985 12261 12258
+ 11984 51
+ 10633 10635
+ 11999 12264
+ 12265 51
= 12266 1
+ 51 11983
+ 11981 12268
+ 11999 216
+ 51 12008
= 12270 12271
* 17 10663
+ 12273 8
+ 12273 1
+ 5 12275
= 12274 12276
all 12277
spec 34 11981 2960
spec 12278 51 12279
spec 12272 11983 12280
+ 11983 51
+ 11981 12282
+ 12264 51
+ 11999 12284
= 12285 12008
= 12284 1
+ 11982 11990
+ 10633 216
= 12289 12025
spec 12017 51 12018
spec 12290 10657 12291
+ 11982 12228
+ 10633 12231
= 12294 12010
refl 12293
law 12296
subst 12295 12228 11990 12229 12297
+ 12264 1
+ 10633 12042
= 12299 12300
+ 10658 5
+ 12302 1
= 12303 12013
all 12304
spec 23 11982 2960
spec 12305 10657 12306
spec 12301 51 12307
subst 12287 12293 12288 12298 12308
subst 12287 12288 12268 12292 12309
refl 12283
law 12311
subst 12286 12282 12268 12310 12312
+ 12265 1
+ 11999 12299
= 12314 12315
+ 12273 5
+ 12317 1
= 12318 12274
all 12319
spec 23 11981 2960
spec 12320 11983 12321
spec 12316 51 12322
subst 12267 12283 12269 12313 12323
subst 12267 12269 11985 12281 12324
s 11984
= 1 12266
+ 11984 0
s 12328
+ 12265 0
s 12330
= 12331 193
add0 11984
law 12333
refl 12329
law 12335
subst 12332 12328 11984 12334 12336
addS 11984 0
law 12338
subst 12267 12329 12326 12337 12339
refl 12263
law 12341
subst 12327 12263 12326 12340 12342
= 11977 193
= 11976 1
* 1 10657
+ 12346 5
+ 1 12347
* 17 12348
* 5 10635
+ 12350 17
+ 5 12351
* 112 12352
= 12353 1
* 17 12347
+ 70 12355
* 112 12351
+ 148 12357
= 12358 1
+ 11982 12355
+ 10633 12357
= 12361 12010
= 12357 1
* 17 12346
+ 12364 69
* 112 12350
+ 12366 1571
= 12367 1
+ 11981 69
+ 11999 1571
= 12370 12008
refl 12369
law 12372
subst 12371 69 10657 12251 12373
+ 1 1571
= 12367 12375
= 12366 1
* 17 10657
* 1 12378
* 5 11349
= 12380 59
= 11349 1
* 10657 17
spec 12116 17 12117
* 69 17
= 11355 11149
refl 12385
law 12387
subst 12386 69 10657 12251 12388
= 1 11355
* 1571 1
* 112 70
= 12391 12392
spec 10893 5 10894
spec 12393 17 12394
subst 12390 12385 12378 12395 12388
subst 12382 12385 12383 12389 12396
subst 12382 12383 11980 12384 12397
refl 12379
law 12399
subst 12381 12378 11980 12398 12400
* 11982 10657
spec 12094 10657 12095
* 70 10657
* 148 10635
= 12405 10636
refl 12404
law 12407
subst 12406 70 11982 12102 12408
= 1 12405
spec 12077 10657 12107
subst 12410 12404 12364 12411 12408
subst 12377 12404 12402 12409 12412
subst 12377 12402 12379 12403 12413
subst 12377 12379 11981 12401 12414
refl 12365
law 12416
subst 12376 12364 11981 12415 12417
subst 12368 12369 11997 12374 12418
+ 12350 1
* 112 12420
+ 12366 1477
= 12421 12422
spec 10860 12346 10861
spec 12423 5 12424
subst 12363 12365 11997 12419 12425
refl 12360
law 12427
subst 12362 12355 11997 12426 12428
+ 1 12357
= 12358 12430
refl 12356
law 12432
subst 12431 70 11982 12102 12433
subst 12359 12360 12003 12429 12434
spec 10860 1 10861
spec 10014 12347 12436
subst 12354 12356 12003 12435 12437
subst 12354 12003 11984 12020 12438
= 11976 1477
= 11975 1
+ 12347 1
+ 12351 5
= 12443 1
+ 12346 13
+ 12350 8
+ 5 12420
= 12446 12447
* 17 10660
+ 12449 8
+ 12449 1
+ 5 12451
= 12450 12452
all 12453
spec 34 12346 2960
spec 12454 1 12455
spec 12448 5 12456
+ 12346 8
+ 12350 18
= 12459 12420
refl 12458
law 12461
subst 12460 8 13 10210 12462
+ 12351 1
+ 12350 25
= 12464 12465
+ 12449 5
+ 12467 1
= 12468 12450
all 12469
spec 23 12346 2960
spec 12470 5 12471
spec 12466 1 12472
subst 12444 12458 12445 12463 12473
subst 12444 12445 12348 12457 12474
= 11975 13
= 11974 1
* 5 11991
* 17 11994
= 12479 1
+ 5 12346
spec 9319 12346 9320
* 5 11982
+ 5478 12483
* 17 10633
+ 10001 12485
= 12486 1
+ 5 12483
+ 17 12485
= 12489 25
= 12485 1
* 64 17
spec 10963 17 10964
* 59 17
* 69 112
= 12495 11149
refl 12494
law 12497
subst 12496 59 64 12070 12498
= 1 12495
spec 84 17 12080
subst 12500 12494 12483 12501 12498
subst 12491 12494 12492 12499 12502
subst 12491 12492 12346 12493 12503
refl 12488
law 12505
subst 12490 12483 12346 12504 12506
+ 1 12485
= 12486 12508
refl 12484
law 12510
subst 12509 5478 5 10024 12511
subst 12487 12488 12481 12507 12512
spec 10031 11982 10032
subst 12480 12484 12481 12513 12514
subst 12480 12481 12347 12482 12515
= 11974 70
refl 1625
law 12518
subst 12517 1624 11991 12221 12519
subst 12477 12478 12347 12516 12520
refl 1626
law 12522
subst 12476 1625 12347 12521 12523
subst 12441 12442 12348 12475 12524
refl 1627
law 12526
subst 12440 1626 12348 12525 12527
subst 12345 12349 11984 12439 12528
refl 1628
law 12530
subst 12344 1627 11984 12529 12531
subst 11978 12326 12263 12343 12532
subst 11978 12263 11985 12325 12533
subst 11978 11985 1630 12262 12534
gen 12535
gen 12536
gen 12537
mp 1634 11972 12538
intro 12539
* 6562 5
* 1062 1
s 12542
= 12541 12543
imp 12544 89
all 12545
imp 12546 89
imp 12547 89
all 12548
imp 12549 89
= 58 251
imp 12551 89
all 12552
spec 8000 193 2960
spec 1459 1 2960
mp 1459 12554 12555
imp 1837 186
imp 7851 12557
spec 11634 17 11635
spec 12558 112 12559
+ 193 5
= 12561 17
spec 1643 5 2960
+ 6 17
= 12564 1
+ 51 13
+ 168 5
= 1 12567
= 12567 1
+ 51 17
+ 12570 5
= 12571 1
+ 51 18
= 12573 216
refl 3762
law 12575
subst 12574 8 13 10210 12576
+ 12570 1
+ 51 25
= 12578 12579
spec 3764 5 3765
spec 12580 1 12581
subst 12572 3762 12566 12577 12582
= 12567 13
= 168 1
+ 5 51
spec 9319 51 9320
+ 17 51
= 1 12588
= 12588 1
s 5030
s 5032
= 12592 193
refl 12591
law 12594
subst 12593 5030 5 5473 12595
addS 5 0
law 12597
subst 12590 12591 6 12596 12598
refl 12586
law 12600
subst 12589 12586 6 12599 12601
subst 12585 12586 3760 12587 12602
refl 7
law 12604
subst 12584 6 3760 12603 12605
subst 12569 3761 12566 12583 12606
subst 12568 7 12566 12607 12605
+ 216 5
spec 3764 1 3765
spec 3763 5 12610
= 12564 42
= 6 1
spec 15 1 2960
spec 14 51 12614
= 1 12586
= 12586 1
+ 1 0
s 12618
= 12591 193
add0 1
law 12621
refl 12619
law 12623
subst 12620 12618 1 12622 12624
addS 1 0
law 12626
subst 12617 12619 193 12625 12627
refl 3840
law 12629
subst 12616 3840 193 12628 12630
subst 12613 3840 216 12615 12631
refl 12561
law 12633
subst 12612 193 216 12632 12634
subst 12565 12609 12566 12611 12635
subst 12565 12566 7 12608 12636
subst 12565 7 17 2960 12637
mp 12562 12563 12638
intro 12639
mp 1645 12560 12640
mp 1190 12641 2960
mp 9341 12556 12642
* 8154 5
s 11895
= 12644 12645
imp 12646 89
all 12647
imp 12648 89
imp 12649 89
all 12650
imp 12651 89
* 6562 1
* 6561 6561
* 6561 12654
s 12655
= 12653 12656
imp 12657 89
all 12658
= 216 6561
imp 12660 89
all 12661
imp 12662 89
spec 1569 1602 2960
= 216 1770
imp 12665 89
all 12666
imp 12667 89
imp 1468 12668
imp 9514 12669
spec 1475 168 2960
spec 12670 251 12671
mp 9510 12672 9545
mp 8047 12673 2960
mp 12663 12664 12674
* 252 302
s 12676
* 12677 5
s 11880
= 12678 12679
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
all 12684
imp 12685 89
* 234 17
* 234 8153
* 12687 12688
+ 12689 5
* 8154 12690
= 12691 12645
imp 12692 89
all 12693
imp 12694 89
* 232 6561
* 6576 12696
+ 12697 1
spec 12684 12698 2960
* 6562 12698
* 1062 12697
s 12701
= 12700 12702
spec 12693 12697 2960
= 12691 1
* 6562 12697
+ 12706 12653
* 8154 12689
+ 12708 12644
= 12709 1
+ 12706 12656
* 8153 8153
* 8153 12712
s 12713
+ 12708 12714
= 12715 1
* 1719 12697
s 12717
+ 12706 12718
* 7124 12689
s 12720
+ 12708 12721
= 12722 1
+ 6562 1719
* 12724 12697
s 12725
+ 8154 7124
* 12727 12689
s 12728
* 1 12689
s 12730
= 12729 12731
= 1 7225
= 7225 1
+ 232 168
* 12735 436
s 12736
+ 234 232
* 12738 564
s 12739
= 12740 1
+ 6561 1719
s 12742
= 1 12727
+ 8154 1
+ 8153 1
s 12746
= 12745 12747
spec 11 6561 2960
spec 12748 1719 12749
refl 12724
law 12751
subst 12744 12724 12743 12750 12752
= 12740 193
* 12738 1
+ 1773 1526
= 12755 12756
+ 252 5
* 12758 1
+ 8759 59
= 12759 12760
all 12761
spec 80 232 2960
spec 12762 168 12763
spec 12757 436 12764
refl 12737
law 12766
subst 12754 12736 12742 12765 12767
subst 12741 12743 12724 12753 12768
* 1 564
s 12770
= 7225 12771
+ 232 17
s 12773
= 1 12738
addS 232 17
law 12776
refl 12735
law 12778
subst 12775 12735 12774 12777 12779
= 252 193
+ 234 112
= 1 12782
refl 12773
law 12784
subst 12783 12773 127 2960 12785
refl 234
law 12787
subst 12781 127 12773 12786 12788
subst 10174 12774 12735 12780 12789
refl 1062
law 12791
subst 12772 234 12735 12790 12792
subst 12734 12737 12724 12769 12793
subst 12733 1062 12724 12794 12792
refl 12726
law 12796
subst 12732 12724 1062 12795 12797
+ 12706 12717
s 12799
+ 12708 12720
s 12801
= 12802 193
= 1 12728
* 12727 1
* 8154 1
* 7124 1
+ 12806 12807
= 12805 12808
+ 12677 5
* 12810 1
* 12677 1
+ 12812 59
= 12811 12813
all 12814
spec 80 6562 2960
spec 12815 1719 12816
spec 12809 12697 12817
refl 12725
law 12819
subst 12804 12725 12799 12818 12820
refl 12800
law 12822
subst 12803 12799 12725 12821 12823
addS 12706 12717
law 12825
subst 12723 12800 12726 12824 12826
subst 12723 12726 12702 12798 12827
+ 12708 193
= 12715 12829
= 1 12720
= 12720 1
* 168 6576
* 436 12696
* 12833 12834
* 564 12688
* 1 12836
= 12837 12713
* 232 12687
= 1 12839
= 12839 1
* 232 340
* 234 6285
= 12843 1773
refl 12842
law 12845
subst 12844 340 436 2960 12846
+ 12350 10633
+ 10657 12848
+ 5 12849
= 1 12843
= 12843 1
+ 5 10657
* 4297 12853
* 4706 10640
= 12855 1
+ 12853 12848
+ 10640 1
+ 17 12042
= 12858 12859
spec 9905 10657 9906
spec 12860 12848 12861
* 51 12853
* 112 12853
+ 12863 12864
* 51 10640
* 127 10640
+ 12866 12867
= 12868 1
+ 12853 12864
+ 10640 12867
= 12871 12858
= 12867 1
+ 10633 12350
+ 1 10658
= 12014 12875
spec 15 10633 2960
spec 12876 12350 12877
* 112 10657
+ 148 12879
* 127 10635
+ 146 12881
= 12882 1
+ 10633 12879
+ 10658 12881
= 12885 12014
= 12881 1
* 5 1571
* 17 10628
= 12889 70
refl 12888
law 12891
subst 12890 1571 10635 11054 12892
* 10633 17
* 10658 1
* 17 10505
= 12895 12896
spec 12078 112 12079
spec 12897 17 12898
* 148 17
* 146 112
= 12901 11149
refl 12900
law 12903
subst 12902 148 10633 11390 12904
= 1 12901
* 146 1
* 127 70
= 12907 12908
spec 11365 5 11366
spec 12909 17 12910
subst 12906 12900 12879 12911 12904
subst 12887 12900 12894 12905 12912
subst 12887 12894 12888 12899 12913
subst 12887 12888 12350 12893 12914
refl 12884
law 12916
subst 12886 12879 12350 12915 12917
+ 1 12881
= 12882 12919
refl 12880
law 12921
subst 12920 148 10633 11390 12922
subst 12883 12884 12874 12918 12923
* 127 25
+ 146 10505
= 12925 12926
* 251 8
+ 10507 10160
= 12928 12929
all 12930
spec 74 112 2960
spec 12931 5 12932
spec 12927 10657 12933
subst 12873 12880 12874 12924 12934
subst 12873 12874 12848 12878 12935
refl 12870
law 12937
subst 12872 12864 12848 12936 12938
+ 1 12867
= 12868 12940
= 12866 1
* 51 10657
+ 217 12943
+ 6460 11436
= 12945 1
+ 5 12943
+ 17 11436
= 12948 25
spec 56 10657 2960
refl 12947
law 12951
subst 12949 12943 10657 12950 12952
+ 1 11436
= 12945 12954
refl 12944
law 12956
subst 12955 217 5 11450 12957
subst 12946 12947 12853 12953 12958
spec 11457 10657 11463
subst 12942 12944 12853 12959 12960
refl 12865
law 12962
subst 12941 12863 12853 12961 12963
subst 12869 12870 12857 12939 12964
spec 11557 12853 11558
subst 12856 12865 12857 12965 12966
subst 12856 12857 12850 12862 12967
* 4297 340
* 4706 6285
= 12970 11555
= 6285 1
* 12570 5
* 4297 17
= 12974 1
+ 217 69
+ 6460 1571
= 12977 1
+ 5 69
+ 17 1571
= 12980 25
refl 12979
law 12982
subst 12981 69 10657 12251 12983
= 12977 12375
refl 12976
law 12986
subst 12985 217 5 11450 12987
subst 12978 12979 12853 12984 12988
= 11536 11539
spec 10166 17 10167
spec 12990 5 12991
subst 12975 12976 12853 12989 12992
= 6285 11982
= 232 1
spec 7662 51 7663
= 1 11009
= 11009 1
= 11013 193
add0 17
law 13000
refl 12592
law 13002
subst 12999 5032 17 13001 13003
addS 17 0
law 13005
subst 12998 12592 168 13004 13006
refl 12588
law 13008
subst 12997 12588 168 13007 13009
subst 12995 12588 12570 12996 13010
refl 340
law 13012
subst 12994 168 12570 13011 13013
subst 12972 12973 12853 12993 13014
refl 12969
law 13016
subst 12971 340 12853 13015 13017
* 1 6285
= 12843 13019
subst 13020 232 4297 11026 12846
subst 12852 12969 12854 13018 13021
subst 12852 12854 12850 12968 13022
subst 12851 12842 12850 13023 12846
+ 5 10633
* 12570 13025
+ 17 10658
* 4297 13027
= 13028 1
+ 10657 12350
+ 13025 13030
+ 10635 12449
+ 13027 13032
= 13033 1
+ 10633 13030
+ 5 13035
+ 10658 13032
+ 17 13037
= 13038 25
= 13037 1
+ 10657 12874
+ 10658 12449
+ 10635 13042
= 13043 12042
refl 13041
law 13045
subst 13044 12874 12848 12878 13046
+ 10658 12042
+ 10635 12014
= 13048 13049
+ 10773 8
+ 10773 1
+ 5 13052
= 13051 13053
all 13054
spec 34 10633 2960
spec 13055 10657 13056
spec 13050 12350 13057
subst 13040 13041 12849 13047 13058
refl 13036
law 13060
subst 13039 13035 12849 13059 13061
+ 13027 1
+ 17 12014
= 13063 13064
spec 9905 10633 9906
spec 13065 13030 13066
subst 13034 13036 12850 13062 13067
* 51 13025
* 17 13025
+ 13069 13070
* 51 13027
* 112 13027
+ 13072 13073
= 13074 1
+ 13025 13070
+ 13027 13073
= 13077 13063
= 13073 1
+ 69 12485
* 112 10658
+ 1571 13081
= 13082 1
+ 10657 12485
+ 10635 13081
= 13085 12042
= 13081 1
* 10657 112
spec 12116 112 12117
* 1571 127
= 13090 3522
refl 12495
law 13092
subst 13091 69 10657 12251 13093
= 1 13090
spec 12393 112 12394
subst 13095 12495 12485 13096 13093
subst 13087 12495 13088 13094 13097
subst 13087 13088 12350 13089 13098
refl 13084
law 13100
subst 13086 12485 12350 13099 13101
+ 1 13081
= 13082 13103
refl 13080
law 13105
subst 13104 69 10657 12251 13106
subst 13083 13084 13030 13102 13107
* 112 25
+ 1571 1477
= 13109 13110
spec 10860 5 10861
spec 13111 10633 13112
subst 13079 13080 13030 13108 13113
refl 13076
law 13115
subst 13078 13070 13030 13114 13116
+ 1 13073
= 13074 13118
= 13072 1
+ 217 12153
* 51 10658
+ 6460 13122
= 13123 1
+ 5 12153
+ 17 13122
= 13126 25
spec 56 10633 2960
refl 13125
law 13129
subst 13127 12153 10633 13128 13130
+ 1 13122
= 13123 13132
refl 13121
law 13134
subst 13133 217 5 11450 13135
subst 13124 13125 13025 13131 13136
spec 11457 10633 11463
subst 13120 13121 13025 13137 13138
refl 13071
law 13140
subst 13119 13069 13025 13139 13141
subst 13075 13076 13031 13117 13142
spec 12990 13025 12991
subst 13029 13071 13031 13143 13144
subst 13029 13031 12850 13068 13145
* 12570 6576
* 4297 12687
= 13148 11536
= 12687 1
* 4297 5
* 4706 17
= 13152 1
+ 217 148
+ 6460 146
= 13155 1
+ 5 148
+ 17 146
= 13158 25
refl 13157
law 13160
subst 13159 148 10633 11390 13161
+ 1 146
= 13155 13163
refl 13154
law 13165
subst 13164 217 5 11450 13166
subst 13156 13157 13025 13162 13167
spec 11557 5 11558
subst 13153 13154 13025 13168 13169
= 12687 11982
refl 6576
law 13172
subst 13171 232 4297 11026 13173
subst 13150 13151 13025 13170 13174
refl 13147
law 13176
subst 13149 6576 13025 13175 13177
* 1 12687
= 12839 13179
refl 12833
law 13181
subst 13180 168 12570 13011 13182
subst 12841 13147 13026 13178 13183
subst 12841 13026 12850 13146 13184
subst 12841 12850 12842 13024 13185
subst 12841 12842 6561 12847 13186
subst 12840 12833 6561 13187 13182
* 8153 1
= 13189 12713
= 1 12836
= 12836 1
* 436 232
* 13193 6561
* 564 234
* 13195 8153
* 1 8153
= 13196 13197
* 564 1
= 13199 12770
spec 66 436 2960
spec 13200 232 13201
refl 13194
law 13203
subst 13198 13193 6561 13202 13204
= 1 13196
* 13195 1
* 564 1773
= 13207 13208
* 302 5
* 13210 1
* 302 59
= 13211 13212
all 13213
spec 86 436 2960
spec 13214 232 13215
spec 13209 6561 13216
subst 13206 13194 12834 13217 13204
subst 13192 13194 12654 13205 13218
refl 12834
law 13220
subst 13191 12834 12654 13219 13221
refl 12655
law 13223
subst 13190 12654 12834 13222 13224
subst 12838 6561 12833 13188 13225
* 12687 1
* 7124 13227
* 12839 13199
= 13228 13229
* 7170 59
* 302 1
* 1770 13232
= 13231 13233
all 13234
* 8755 59
* 5041 70
= 13236 13237
all 13238
all 13239
spec 1577 168 2960
spec 13240 436 13241
spec 13235 6576 13242
spec 13230 12696 13243
subst 12832 12835 12655 13226 13244
refl 12717
law 13246
subst 12831 12717 12655 13245 13247
refl 12711
law 13249
subst 12830 12655 12717 13248 13250
subst 12716 12719 12702 12828 13251
+ 12708 1
= 12709 13253
refl 12707
law 13255
subst 13254 12653 12656 2960 13256
subst 12710 12711 12702 13252 13257
+ 12689 1
* 8154 13259
+ 12708 12806
= 13260 13261
* 12677 8
+ 12678 12812
= 13263 13264
all 13265
spec 74 6562 2960
spec 13266 12697 13267
spec 13262 1 13268
subst 12705 12707 12702 13258 13269
mp 12703 12704 13270
intro 13271
mp 12695 12699 13272
intro 13273
mp 12686 2960 13274
intro 13275
gen 13276
mp 12659 12675 13277
intro 13278
dne 13279
mp 12652 2960 13280
intro 13281
gen 13282
mp 12553 12643 13283
intro 13284
dne 13285
mp 12550 2960 13286
intro 13287
gen 13288
mp 1600 2960 13289
intro 13290
dne 13291
intro 13292
intro 13293
intro 13294
intro 13295
gen 13296
gen 13297
gen 13298
gen 13299
mp 1623 12540 13300
intro 13301
* 10628 69
= 13303 1
* 112 83
* 112 69
* 127 13306
= 13307 1
* 112 10962
* 146 148
= 1 13310
spec 12909 70 12910
refl 1573
law 13313
subst 13311 1573 13309 13312 13314
= 13307 10505
= 13306 1
* 17 148
= 1 13318
= 13318 1
= 13318 70
refl 10962
law 13322
subst 13321 70 11982 12102 13323
subst 13320 12483 12346 12504 13324
subst 13319 10962 12346 13325 13323
* 17 64
= 12879 1
* 1 69
= 12888 59
refl 13329
law 13331
subst 13330 69 10657 12251 13332
* 11982 5
spec 12094 5 12095
* 70 5
= 12900 11982
refl 13336
law 13338
subst 13337 70 11982 12102 13339
= 1 12900
spec 12077 5 12107
subst 13341 13336 13327 13342 13339
subst 13328 13336 13334 13340 13343
subst 13328 13334 13329 13335 13344
subst 13328 13329 12346 13333 13345
= 13306 1477
refl 83
law 13348
subst 13347 59 64 12070 13349
subst 13317 13327 12346 13346 13350
subst 13317 12346 10962 13326 13351
refl 13305
law 13353
subst 13316 83 10962 13352 13354
subst 13308 13309 1573 13315 13355
spec 11364 59 11367
subst 13304 13305 1573 13356 13357
gen 13358
gen 13359
gen 13360
gen 13361
mp 1578 13302 13362
intro 13363
spec 1560 1 2960
mp 1468 13365 2960
* 168 1
* 17 11979
s 13368
= 13367 13369
imp 13370 89
all 13371
imp 13372 89
s 59
* 6 13374
= 13375 1564
spec 13371 13374 2960
s 64
* 193 13378
* 1 1
* 1 13380
s 13381
= 13379 13382
subst 2993 5 193 2960 3442
* 6 5
s 13385
* 6802 13386
= 13387 1
+ 13380 13381
+ 13380 13389
+ 13380 13390
+ 1 13391
+ 1 13392
+ 1 13393
+ 51 13394
+ 51 13395
* 193 193
* 193 13397
s 13398
* 6 6
* 6 13400
s 13401
= 1 13402
= 13402 1
+ 13395 51
+ 1562 1563
+ 1562 13406
+ 1562 13407
+ 5 13408
+ 5 13409
+ 5 13410
+ 51 13411
+ 13412 51
= 13413 1
+ 13394 51
+ 51 13415
+ 13411 51
+ 51 13417
= 13418 216
= 13417 1
+ 51 13393
+ 1 13421
spec 11492 13393 11494
+ 13393 51
+ 1 13424
+ 13410 51
+ 5 13426
= 13427 8
= 13426 1
+ 51 13392
+ 1 13430
spec 11492 13392 11494
+ 13392 51
+ 1 13433
+ 13409 51
+ 5 13435
= 13436 8
= 13435 1
+ 51 13391
+ 1 13439
spec 11492 13391 11494
+ 13391 51
+ 1 13442
+ 13408 51
+ 5 13444
= 13445 8
= 13444 1
+ 51 13390
+ 13380 13448
+ 1562 216
+ 1562 1
+ 51 13451
= 13450 13452
+ 11979 8
+ 11979 1
+ 5 13455
= 13454 13456
all 13457
spec 34 13380 2960
spec 13458 51 13459
spec 13453 13390 13460
+ 13390 51
+ 13380 13462
+ 13407 51
+ 1562 13464
= 13465 13451
= 13464 1
+ 51 13389
+ 13380 13468
spec 13453 13389 13460
+ 13389 51
+ 13380 13471
+ 13406 51
+ 1562 13473
= 13474 13451
= 13473 1
+ 51 13381
+ 13380 13477
spec 13453 13381 13460
+ 13381 51
+ 13380 13480
+ 1563 51
+ 1562 13482
= 13483 13451
+ 1563 1
+ 1 1563
= 13485 13486
spec 15 13381 2960
spec 13487 51 13488
refl 13481
law 13490
subst 13484 13480 13477 13489 13491
+ 13406 1
+ 1562 13485
= 13493 13494
+ 11979 5
+ 13496 1
= 13497 13454
all 13498
spec 23 13380 2960
spec 13499 13381 13500
spec 13495 51 13501
subst 13476 13481 13478 13492 13502
subst 13476 13478 13468 13479 13503
refl 13472
law 13505
subst 13475 13471 13468 13504 13506
+ 13407 1
+ 1562 13493
= 13508 13509
spec 13499 13389 13500
spec 13510 51 13511
subst 13467 13472 13469 13507 13512
subst 13467 13469 13448 13470 13513
refl 13463
law 13515
subst 13466 13462 13448 13514 13516
+ 13408 1
+ 1562 13508
= 13518 13519
spec 13499 13390 13500
spec 13520 51 13521
subst 13447 13463 13449 13517 13522
subst 13447 13449 13439 13461 13523
refl 13443
law 13525
subst 13446 13442 13439 13524 13526
+ 13409 1
+ 5 13518
= 13528 13529
spec 22 13391 9948
spec 13530 51 13531
subst 13438 13443 13440 13527 13532
subst 13438 13440 13430 13441 13533
refl 13434
law 13535
subst 13437 13433 13430 13534 13536
+ 13410 1
+ 5 13528
= 13538 13539
spec 22 13392 9948
spec 13540 51 13541
subst 13429 13434 13431 13537 13542
subst 13429 13431 13421 13432 13543
refl 13425
law 13545
subst 13428 13424 13421 13544 13546
+ 13411 1
+ 5 13538
= 13548 13549
spec 22 13393 9948
spec 13550 51 13551
subst 13420 13425 13422 13547 13552
subst 13420 13422 13395 13423 13553
refl 13416
law 13555
subst 13419 13415 13395 13554 13556
+ 13412 1
+ 51 13548
= 13558 13559
spec 3764 13394 3765
spec 13560 51 13561
subst 13414 13416 13396 13557 13562
s 13395
= 1 13413
+ 13395 0
s 13566
+ 13412 0
s 13568
= 13569 193
add0 13395
law 13571
refl 13567
law 13573
subst 13570 13566 13395 13572 13574
addS 13395 0
law 13576
subst 13414 13567 13564 13575 13577
refl 13405
law 13579
subst 13565 13405 13564 13578 13580
= 13402 193
= 13401 1
+ 1 13380
+ 1 13584
+ 51 13585
* 216 13586
+ 5 1562
+ 5 13588
+ 51 13589
* 3760 13590
= 13591 1
+ 1 13390
+ 13586 13593
+ 5 13407
+ 13590 13595
= 13596 1
+ 13585 13593
+ 51 13598
+ 13589 13595
+ 51 13600
= 13601 216
= 13600 1
+ 13584 13593
+ 1 13604
+ 13588 13595
+ 5 13606
= 13607 8
= 13606 1
+ 13380 13593
+ 1 13610
+ 1562 13595
+ 5 13612
= 13613 8
+ 1562 8
+ 5 13451
= 13615 13616
spec 13458 1 13459
spec 13617 13390 13618
refl 13611
law 13620
subst 13614 13610 13392 13619 13621
+ 13588 1
= 13623 13616
spec 22 13380 9948
spec 13624 13593 13625
subst 13609 13611 13393 13622 13626
refl 13605
law 13628
subst 13608 13604 13393 13627 13629
+ 13589 1
+ 5 13623
= 13631 13632
spec 22 13584 9948
spec 13633 13593 13634
subst 13603 13605 13394 13630 13635
refl 13599
law 13637
subst 13602 13598 13394 13636 13638
+ 13590 1
+ 51 13631
= 13640 13641
spec 3764 13585 3765
spec 13642 13593 13643
subst 13597 13599 13395 13639 13644
* 51 13586
* 1 13586
+ 13646 13647
* 51 13590
* 5 13590
+ 13649 13650
= 13651 1
+ 13586 13647
+ 13590 13650
= 13654 13640
= 13650 1
* 1 13585
+ 52 13657
* 5 13589
+ 5478 13659
= 13660 1
+ 1 13657
+ 5 13659
= 13663 8
= 13659 1
* 1 13584
+ 13380 13666
* 5 13588
+ 1562 13668
= 13669 13451
* 5 8
+ 1562 59
= 13671 13672
spec 73 1 10052
spec 13673 13380 13674
refl 13667
law 13676
subst 13670 13666 13389 13675 13677
spec 13673 13584 13674
subst 13665 13667 13390 13678 13679
refl 13662
law 13681
subst 13664 13657 13390 13680 13682
+ 1 13659
= 13660 13684
refl 13658
law 13686
subst 13685 52 1 5481 13687
subst 13661 13662 13593 13683 13688
spec 10066 13585 10067
subst 13656 13658 13593 13689 13690
refl 13653
law 13692
subst 13655 13647 13593 13691 13693
+ 1 13650
= 13651 13695
= 13649 1
* 51 13585
+ 12150 13698
* 51 13589
+ 12150 13700
= 13701 1
+ 51 13698
+ 51 13700
= 13704 216
= 13700 1
* 51 13584
+ 55 13707
* 51 13588
+ 217 13709
= 13710 1
+ 1 13707
+ 5 13709
= 13713 8
= 13709 1
* 51 13380
+ 55 13716
* 51 1562
+ 217 13718
= 13719 1
+ 1 13716
+ 5 13718
= 13722 8
spec 56 13380 2960
refl 13721
law 13725
subst 13723 13716 13380 13724 13726
+ 1 13718
= 13719 13728
refl 13717
law 13730
subst 13729 55 1 5789 13731
subst 13720 13721 13584 13727 13732
spec 11461 1 11462
spec 11460 13380 13734
subst 13715 13717 13584 13733 13735
refl 13712
law 13737
subst 13714 13707 13584 13736 13738
+ 1 13709
= 13710 13740
refl 13708
law 13742
subst 13741 55 1 5789 13743
subst 13711 13712 13585 13739 13744
spec 11460 13584 13734
subst 13706 13708 13585 13745 13746
refl 13703
law 13748
subst 13705 13698 13585 13747 13749
+ 1 13700
= 13701 13751
refl 13699
law 13753
subst 13752 12150 51 12165 13754
subst 13702 13703 13586 13750 13755
spec 12172 13585 12173
subst 13697 13699 13586 13756 13757
refl 13648
law 13759
subst 13696 13646 13586 13758 13760
subst 13652 13653 13594 13694 13761
spec 10166 1 10167
spec 10165 13586 13763
subst 13592 13648 13594 13762 13764
subst 13592 13594 13395 13645 13765
* 216 13397
* 3760 13400
= 13768 10163
= 13400 1
* 216 216
* 3760 3760
= 13772 1
+ 216 13584
spec 3763 13584 12610
* 1 216
+ 12170 13776
* 51 3760
* 5 3760
+ 13778 13779
= 13780 1
+ 216 13776
+ 3760 13779
= 13783 3761
= 13779 1
+ 52 13380
+ 5478 1562
+ 1 1562
= 13787 13788
refl 13786
law 13790
subst 13789 52 1 5481 13791
spec 10066 1 10067
subst 13785 13786 13584 13792 13793
refl 13782
law 13795
subst 13784 13776 13584 13794 13796
+ 1 13779
= 13780 13798
= 13778 1
+ 12150 217
= 13801 1
+ 51 55
+ 51 217
= 13804 216
refl 13803
law 13806
subst 13805 55 1 5789 13807
+ 1 217
= 13801 13809
refl 12171
law 13811
subst 13810 12150 51 12165 13812
subst 13802 13803 216 13808 13813
spec 12172 1 12173
subst 13800 12171 216 13814 13815
refl 13777
law 13817
subst 13799 12170 216 13816 13818
subst 13781 13782 13774 13797 13819
spec 10165 216 13763
subst 13773 13777 13774 13820 13821
subst 13773 13774 13586 13775 13822
* 216 193
* 3760 6
= 13825 10163
refl 13824
law 13827
subst 13826 193 216 12632 13828
* 1 6
= 13400 13830
refl 13397
law 13832
subst 13831 193 216 12632 13833
subst 13770 13824 13771 13829 13834
subst 13770 13771 13586 13823 13835
refl 13767
law 13837
subst 13769 13397 13586 13836 13838
* 1 13400
= 13401 13840
refl 13398
law 13842
subst 13841 193 216 12632 13843
subst 13583 13767 13587 13839 13844
subst 13583 13587 13395 13766 13845
refl 13399
law 13847
subst 13582 13398 13395 13846 13848
subst 13404 13564 13405 13581 13849
subst 13404 13405 13396 13563 13850
subst 13403 13399 13396 13851 13848
+ 51 13584
* 3758 13853
+ 51 3760
+ 51 13588
* 13855 13856
= 13857 1
+ 1 13593
+ 51 13859
+ 13853 13860
+ 5 13595
+ 51 13862
+ 13856 13863
= 13864 1
+ 13584 13860
+ 51 13866
+ 13588 13863
+ 51 13868
= 13869 216
= 13868 1
+ 13380 13860
+ 1 13872
+ 1562 13863
+ 5 13874
= 13875 8
= 13874 1
+ 13380 13859
+ 51 13878
+ 1562 13862
+ 51 13880
= 13881 216
= 13880 1
spec 13617 13593 13618
subst 13883 13611 13393 13622 13884
refl 13879
law 13886
subst 13882 13878 13393 13885 13887
spec 13453 13859 13460
subst 13877 13879 13421 13888 13889
refl 13873
law 13891
subst 13876 13872 13421 13890 13892
spec 13624 13860 13625
subst 13871 13873 13422 13893 13894
subst 13871 13422 13395 13423 13895
refl 13867
law 13897
subst 13870 13866 13395 13896 13898
+ 13856 1
+ 51 13623
= 13900 13901
spec 3764 13584 3765
spec 13902 13860 13903
subst 13865 13867 13396 13899 13904
* 51 13853
* 216 13853
+ 13906 13907
* 51 13856
* 3760 13856
+ 13909 13910
= 13911 1
+ 13853 13907
+ 13856 13910
= 13914 13900
= 13910 1
+ 1 13389
+ 13853 13917
+ 5 13406
+ 13856 13919
= 13920 1
+ 13584 13917
+ 51 13922
+ 13588 13919
+ 51 13924
= 13925 216
= 13924 1
+ 13380 13917
+ 1 13928
+ 1562 13919
+ 5 13930
= 13931 8
spec 13617 13389 13618
refl 13929
law 13934
subst 13932 13928 13593 13933 13935
spec 13624 13917 13625
subst 13927 13929 13859 13936 13937
refl 13923
law 13939
subst 13926 13922 13859 13938 13940
spec 13902 13917 13903
subst 13921 13923 13860 13941 13942
* 1 13853
+ 13906 13944
* 5 13856
+ 13909 13946
= 13947 1
+ 13853 13944
+ 13856 13946
= 13950 13900
= 13946 1
+ 52 13666
+ 5478 13668
= 13954 1
+ 1 13666
+ 5 13668
= 13957 8
refl 13956
law 13959
subst 13958 13666 13389 13675 13960
+ 1 13668
= 13954 13962
refl 13953
law 13964
subst 13963 52 1 5481 13965
subst 13955 13956 13917 13961 13966
spec 10066 13584 10067
subst 13952 13953 13917 13967 13968
refl 13949
law 13970
subst 13951 13944 13917 13969 13971
+ 1 13946
= 13947 13973
= 13909 1
+ 12150 13707
+ 12150 13709
= 13977 1
+ 51 13707
+ 51 13709
= 13980 216
refl 13979
law 13982
subst 13981 13707 13584 13736 13983
= 13977 13740
refl 13976
law 13986
subst 13985 12150 51 12165 13987
subst 13978 13979 13853 13984 13988
spec 12172 13584 12173
subst 13975 13976 13853 13989 13990
refl 13945
law 13992
subst 13974 13906 13853 13991 13993
subst 13948 13949 13918 13972 13994
spec 10165 13853 13763
subst 13916 13945 13918 13995 13996
subst 13916 13918 13860 13943 13997
refl 13913
law 13999
subst 13915 13907 13860 13998 14000
+ 1 13910
= 13911 14002
refl 13908
law 14004
subst 14003 13906 13853 13991 14005
subst 13912 13913 13861 14001 14006
* 13855 1
+ 55 10163
= 14008 14009
spec 10166 216 10167
spec 14010 13853 14011
subst 13858 13908 13861 14007 14012
subst 13858 13861 13396 13905 14013
* 193 1
s 14015
* 3758 14016
* 13855 13386
= 14018 14008
= 13386 1
+ 13584 51
+ 13588 51
= 14022 1
+ 51 13380
+ 1 14024
spec 11492 13380 11494
+ 13380 51
+ 1 14027
+ 1562 51
+ 5 14029
= 14030 8
= 13451 13788
spec 15 13380 2960
spec 14032 51 14033
refl 14028
law 14035
subst 14031 14027 14024 14034 14036
spec 13624 51 13625
subst 14023 14028 14025 14037 14038
subst 14023 14025 13853 14026 14039
s 13584
= 1 14022
+ 13584 0
s 14043
+ 13588 0
s 14045
= 14046 193
add0 13584
law 14048
refl 14044
law 14050
subst 14047 14043 13584 14049 14051
addS 13584 0
law 14053
subst 14023 14044 14041 14052 14054
refl 14021
law 14056
subst 14042 14021 14041 14055 14057
= 13386 193
= 13385 1
* 216 1
* 3760 5
= 14062 1
+ 55 13380
+ 217 1562
= 14065 13788
refl 14064
law 14067
subst 14066 55 1 5789 14068
spec 10165 1 13763
subst 14063 14064 13584 14069 14070
= 13385 64
refl 14015
law 14073
subst 14072 193 216 12632 14074
subst 14060 14061 13584 14071 14075
refl 14016
law 14077
subst 14059 14015 13584 14076 14078
subst 14020 14041 14021 14058 14079
subst 14020 14021 13853 14040 14080
refl 14017
law 14082
subst 14019 14016 13853 14081 14083
* 1 13386
= 13387 14085
s 193
= 6802 1
+ 216 51
+ 3760 51
= 14090 1
+ 51 3840
+ 51 12586
= 14093 216
refl 14092
law 14095
subst 14094 3840 216 12615 14096
spec 3763 51 12610
subst 14091 14092 3758 14097 14098
s 216
= 1 14090
+ 216 0
s 14102
+ 3760 0
s 14104
= 14105 193
add0 216
law 14107
refl 14103
law 14109
subst 14106 14102 216 14108 14110
addS 216 0
law 14112
subst 14091 14103 14100 14111 14113
refl 14089
law 14115
subst 14101 14089 14100 14114 14116
= 6802 193
refl 14087
law 14119
subst 14118 193 216 12632 14120
subst 14088 14100 14089 14117 14121
subst 14088 14089 3758 14099 14122
* 14087 14016
refl 14124
law 14125
subst 14086 14087 3758 14123 14126
subst 13388 14017 13854 14084 14127
subst 13388 13854 13396 14014 14128
subst 13388 13396 13399 13852 14129
subst 13383 193 5 13384 14130
mp 13376 13377 14131
intro 14132
mp 13373 2960 14133
intro 14134
gen 14135
mp 196 13366 14136
intro 14137
dne 14138
intro 14139
gen 14140
mp 1570 13364 14141
intro 14142
spec 198 1 2960
= 0 1
imp 14145 89
imp 1468 14146
spec 189 0 2960
spec 14147 1 14148
mp 1468 14149 2960
subst 3446 1 0 2960 4899
mp 14145 14150 14151
intro 14152
mp 192 14144 14153
intro 14154
gen 14155
mp 1561 14143 14156
intro 14157
imp 1548 89
all 14159
= 8548 17
imp 14161 89
all 14162
imp 14163 89
imp 14164 89
imp 1818 14165
imp 14166 89
imp 14167 89
all 14168
imp 14169 89
* 193 5
spec 1538 14171 2960
spec 14170 17 14172
imp 1826 89
all 14174
imp 14175 89
spec 14174 1 2960
imp 8555 1826
* 1603 1
+ 14179 5
= 14180 436
imp 14181 89
all 14182
imp 14183 89
imp 14184 89
imp 6230 14185
imp 14186 89
imp 14187 6239
all 14188
= 1541 564
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
imp 330 14194
imp 14195 89
= 564 332
imp 14197 89
all 14198
imp 14199 89
imp 14200 89
imp 330 14201
imp 14202 89
imp 14196 14203
all 14204
all 14205
spec 1552 112 2960
spec 14206 17 14207
spec 14189 5 14208
spec 14178 1 14209
mp 1548 14210 2960
mp 339 14177 14211
intro 14212
mp 14176 2960 14213
intro 14214
gen 14215
mp 14160 14173 14216
intro 14217
dne 14218
gen 14219
gen 14220
gen 14221
mp 1559 14158 14222
intro 14223
mp 1547 2960 8694
intro 14225
dne 14226
mp 330 2960 14227
mp 1545 2960 2960
intro 14229
intro 14230
mp 1547 2960 14231
intro 14232
dne 14233
spec 266 1 2960
= 251 1
= 1 8707
subst 14237 1541 127 2960 8718
subst 14236 1541 332 8719 14238
mp 333 14235 14239
intro 14240
mp 268 2960 14241
intro 14242
gen 14243
mp 1544 14234 14244
intro 14245
dne 14246
mp 336 14228 14247
intro 14248
intro 14249
gen 14250
gen 14251
gen 14252
gen 14253
mp 1553 14224 14254
intro 14255
= 1527 168
imp 14257 89
all 14258
imp 14259 89
imp 14260 89
imp 1525 14261
imp 14262 89
imp 14263 89
all 14264
imp 14265 89
imp 1537 14266
all 14267
= 7 168
imp 14269 89
all 14270
imp 14271 89
+ 13367 5
= 14273 0
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
imp 14272 14278
imp 14279 89
imp 14280 89
all 14281
imp 14282 89
ind 1537
+ 58 0
= 14285 0
imp 14286 89
all 14287
imp 14288 89
imp 14289 89
imp 1459 14290
imp 14291 89
spec 14281 0 2960
mp 1459 2960 12555
* 193 0
+ 14295 0
= 14296 0
spec 14287 0 2960
* 6 0
+ 14299 0
= 14300 1
mul0 193
law 14302
add0 14295
law 14304
subst 14301 14295 0 14303 14305
mp 14297 14298 14306
intro 14307
mp 14289 14294 14308
intro 14309
mp 14292 14293 14310
intro 14311
mp 14283 14284 14312
+ 1773 5
= 14314 232
imp 14315 89
all 14316
imp 14317 89
imp 14318 89
imp 11657 14319
imp 14320 89
imp 14321 89
all 14322
imp 14323 89
mp 1531 2960 2960
intro 14325
intro 14326
mp 1533 2960 14327
intro 14328
dne 14329
+ 8759 5
= 14331 234
imp 14332 89
all 14333
imp 14334 89
imp 14335 89
imp 256 14336
imp 14337 89
imp 14338 89
all 14339
imp 14340 89
= 6 232
imp 14342 89
= 6500 234
imp 14344 89
all 14345
imp 14346 89
+ 1773 168
= 14348 232
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
imp 14347 14353
imp 14354 89
spec 14339 6 2960
imp 12585 89
= 6505 5
imp 14358 89
all 14359
imp 14360 89
imp 14357 14361
imp 6547 14362
spec 210 6 2960
spec 14363 232 14364
mp 7868 14365 2960
mp 14343 14366 2960
mp 14347 2960 14367
+ 1526 6
= 14369 168
spec 14350 1 2960
+ 1770 168
= 14372 1
s 1527
s 8741
= 14375 193
refl 14374
law 14377
subst 14376 1527 17 2960 14378
addS 1526 5
law 14380
subst 14373 14374 168 14379 14381
mp 14370 14371 14382
intro 14383
mp 14352 14368 14384
intro 14385
mp 14355 14356 14386
intro 14387
mp 14341 2960 14388
intro 14389
+ 1773 0
= 14391 232
imp 14392 89
all 14393
imp 14394 89
imp 14395 89
imp 9514 14396
imp 14397 89
spec 14339 0 2960
spec 1459 112 2960
mp 9514 2960 14400
* 232 193
+ 14402 0
= 14403 168
spec 14393 193 2960
+ 9187 0
= 14406 1
+ 1526 232
= 9028 1
+ 64 1
+ 64 168
= 14410 14411
= 1 234
= 1 168
refl 6
law 14415
subst 14414 6 232 2960 14416
refl 232
law 14418
subst 14413 232 6 14417 14419
+ 58 6
refl 14421
law 14422
subst 14412 6 232 14420 14423
subst 14409 14369 168 14382 14424
mulS 232 1
law 14426
add0 14402
law 14428
subst 14407 14402 14408 14427 14429
subst 14407 14408 168 14425 14430
mp 14404 14405 14431
intro 14432
mp 14395 14401 14433
intro 14434
mp 14398 14399 14435
intro 14436
mp 14341 2960 14437
intro 14438
mp 14343 14390 14439
intro 14440
dne 14441
mp 14341 2960 14442
intro 14443
gen 14444
mp 1530 14330 14445
intro 14446
dne 14447
intro 14448
mp 1533 2960 8917
intro 14450
dne 14451
mp 1525 14449 14452
mp 14324 2960 14453
intro 14454
gen 14455
mp 1536 2960 14456
intro 14457
dne 14458
intro 14459
gen 14460
mp 14268 14313 14461
gen 14462
mp 1539 14256 14463
intro 14464
= 8 232
imp 14466 89
all 14467
imp 14468 89
imp 14469 1507
imp 1468 14470
all 14471
imp 14472 1511
imp 14473 89
imp 14474 89
imp 1468 14475
imp 14476 89
imp 14477 89
all 14478
imp 14479 89
imp 1519 14480
all 14481
imp 1357 89
all 14483
imp 14484 89
imp 14485 1507
imp 1468 14486
all 14487
imp 14488 200
imp 14489 89
imp 14490 89
imp 1468 14491
imp 14492 89
imp 14493 89
all 14494
imp 14495 89
ind 1519
= 59 168
imp 14498 89
all 14499
imp 14500 89
imp 14485 14501
imp 1468 14502
all 14503
imp 102 89
imp 14504 14505
imp 14506 89
imp 14507 89
imp 1459 14508
imp 14509 89
spec 14494 193 2960
imp 4704 89
all 14512
imp 14513 89
spec 181 0 2960
imp 108 1468
imp 1464 14516
all 14517
spec 125 51 2960
spec 14518 1 14519
spec 14517 0 14520
mp 1468 14521 2960
mp 14485 14522 2960
mp 14514 14515 14523
intro 14524
dne 14525
intro 14526
intro 14527
gen 14528
mp 14504 2960 14529
mp 102 14530 8530
intro 14531
mp 14507 14294 14532
intro 14533
mp 14510 14511 14534
intro 14535
mp 14496 14497 14536
= 8 234
imp 14538 89
all 14539
imp 14540 89
imp 14541 1507
imp 1468 14542
all 14543
imp 1837 89
imp 14544 14545
imp 14546 89
imp 14547 89
imp 1468 14548
imp 14549 89
imp 14550 89
all 14551
imp 14552 89
* 5 168
= 216 14554
imp 14555 89
all 14556
imp 14557 89
* 17 232
= 59 14559
imp 14560 89
all 14561
imp 14562 89
imp 14469 14563
imp 1468 14564
all 14565
= 113 14554
imp 14567 89
all 14568
imp 14569 89
imp 14570 89
imp 14566 14571
imp 14572 89
imp 14573 89
imp 14558 14574
imp 14575 89
spec 14551 13830 2960
= 216 168
imp 14578 89
all 14579
imp 14580 89
spec 1475 1 2960
spec 1474 6 14582
mp 1468 14583 2960
spec 1459 5 2960
mp 14581 14584 14585
mp 14558 2960 14586
imp 14414 89
= 70 112
imp 14589 89
all 14590
imp 14591 89
= 70 148
imp 14593 89
all 14594
imp 14595 89
imp 14592 14596
spec 1488 1 2960
spec 1487 5 14598
spec 14597 168 14599
imp 1586 1638
imp 1468 14601
spec 14602 1 2960
mp 1468 14603 2960
spec 1490 17 11863
spec 209 168 9293
mp 14469 14606 2960
mp 14588 14607 2960
mp 1525 14605 14608
mp 1503 14604 14609
mp 1507 14600 14610
mp 14563 2960 14611
intro 14612
= 64 14554
spec 14561 5 2960
= 11982 14559
subst 3446 1 168 2960 4899
* 1 232
= 1526 14618
spec 66 168 2960
spec 14619 5 14620
subst 14616 168 1 14617 14621
mp 14614 14615 14622
intro 14623
mp 14563 2960 14624
intro 14625
mp 14588 14613 14626
intro 14627
dne 14628
intro 14629
intro 14630
gen 14631
mp 14566 2960 14632
= 8 14554
imp 14634 89
all 14635
imp 14636 89
spec 7654 1 7655
spec 9460 13830 14638
mp 121 14639 2960
spec 1498 1 2960
spec 1497 6 14641
mp 14581 14642 14585
mp 14637 14640 14643
mp 14570 14633 14644
intro 14645
mp 14573 14587 14646
intro 14647
mp 14576 14577 14648
intro 14649
intro 14650
mp 121 2960 2960
intro 14652
intro 14653
mp 1512 2960 14654
intro 14655
dne 14656
mp 121 14651 14657
intro 14658
mp 1510 2960 2960
intro 14660
intro 14661
mp 1512 2960 14662
intro 14663
dne 14664
mp 1510 14659 14665
intro 14666
mp 1513 2960 2960
intro 14668
intro 14669
mp 1515 2960 14670
intro 14671
dne 14672
mp 1513 14667 14673
intro 14674
mp 1515 2960 7829
intro 14676
dne 14677
mp 1468 14675 14678
intro 14679
mp 1516 14680 2960
mp 14553 2960 14681
intro 14682
gen 14683
mp 1518 2960 14684
intro 14685
dne 14686
intro 14687
gen 14688
mp 14482 14537 14689
gen 14690
mp 1521 14465 14691
intro 14692
+ 10001 1
= 14694 69
imp 14695 89
all 14696
imp 14697 89
= 25 10001
imp 14699 89
all 14700
imp 14701 89
= 113 10846
imp 14703 89
all 14704
imp 14705 89
+ 10846 1
= 14707 5
imp 14708 89
all 14709
imp 14710 89
imp 14711 121
imp 14706 14712
spec 9461 5478 9462
spec 14713 59 14714
= 5 5478
spec 9300 5478 9301
= 1 10001
refl 5478
law 14719
subst 14718 5478 5 10024 14720
mp 14716 14717 14721
mp 14702 14715 14722
= 14707 148
imp 14724 89
all 14725
imp 14726 89
imp 1468 14727
imp 5101 14728
= 147 10857
imp 14730 89
all 14731
imp 14732 89
imp 108 14733
imp 5178 14734
all 14735
= 297 112
imp 14737 89
all 14738
imp 14739 89
* 251 17
+ 14741 1
= 14742 148
imp 14743 89
all 14744
imp 14745 89
imp 108 14746
imp 14740 14747
all 14748
all 14749
spec 157 5 2960
spec 14750 5 14751
spec 14736 51 14752
spec 14729 1 14753
mp 4978 14754 7862
mp 1468 14755 2960
mp 14698 14723 14756
intro 14757
gen 14758
gen 14759
mp 1499 14693 14760
intro 14761
+ 12588 1
= 14763 12586
imp 14764 89
all 14765
imp 14766 89
= 10725 18
imp 14768 89
all 14769
imp 14770 89
imp 14771 9458
all 14772
spec 166 5 2960
spec 14773 1 14774
spec 164 51 14775
= 169 12586
imp 14777 89
all 14778
imp 14779 89
= 14763 168
imp 14781 89
all 14782
imp 14783 89
+ 11009 1
= 14785 232
imp 14786 89
all 14787
imp 14788 89
= 14785 5
imp 14790 89
all 14791
imp 14792 89
imp 6547 14793
imp 14789 14794
+ 10175 1
= 14796 17
imp 14797 89
all 14798
imp 14799 89
= 14796 5
imp 14801 89
all 14802
imp 14803 89
imp 108 14804
imp 14800 14805
all 14806
spec 125 12586 2960
spec 14807 6 14808
spec 14795 3840 14809
= 12586 6
imp 12590 14793
spec 110 12586 2960
spec 14812 6 14813
subst 14414 6 3760 12603 14416
subst 12590 3760 6 14815 12587
mp 14811 14814 14816
mp 14784 14810 14817
= 7 12586
imp 14819 89
all 14820
imp 14821 89
= 233 168
imp 14823 89
all 14824
imp 14825 89
imp 186 6547
imp 14826 14827
spec 7911 193 7912
spec 14828 3840 14829
mp 173 14830 2960
= 193 3840
imp 12613 186
spec 110 193 2960
spec 14833 3840 14834
subst 12616 3840 216 12615 12630
subst 12613 216 3840 14836 12632
mp 14832 14835 14837
mp 14822 14831 14838
mp 14780 14818 14839
mp 14767 14776 14840
intro 14841
gen 14842
gen 14843
mp 1492 14762 14844
intro 14845
= 10505 1571
imp 14847 89
all 14848
imp 14849 89
* 112 64
= 14851 69
spec 14848 64 2960
* 127 10657
= 14854 1
* 1477 5
* 10857 17
= 14857 11982
refl 14856
law 14859
subst 14858 1477 17 2960 14860
= 1 14857
spec 11365 1 11366
spec 10892 5 14863
subst 14862 14856 14851 14864 14860
subst 14855 14856 69 14861 14865
mp 14852 14853 14866
intro 14867
mp 14850 2960 14868
intro 14869
gen 14870
mp 1480 2960 14871
intro 14872
dne 14873
intro 14874
gen 14875
gen 14876
gen 14877
mp 1489 14846 14878
intro 14879
+ 12150 1
= 14881 69
imp 14882 89
all 14883
imp 14884 89
= 216 12150
imp 14886 89
all 14887
imp 14888 89
= 14881 5
imp 14890 89
all 14891
imp 14892 89
imp 14893 1468
imp 14889 14894
spec 14518 12150 14519
spec 14895 59 14896
= 51 12150
= 51 1
imp 14899 1468
spec 110 51 2960
spec 14900 12150 14901
= 1 12150
refl 12150
law 14904
subst 14903 12150 51 12165 14905
mp 14898 14902 14906
mp 14889 14897 14907
= 14881 148
imp 14909 89
all 14910
imp 14911 89
imp 1468 14912
imp 1700 14913
= 9525 10857
imp 14915 89
all 14916
imp 14917 89
imp 108 14918
imp 1582 14919
all 14920
spec 9540 5 9541
spec 14921 51 14922
spec 14914 1 14923
mp 1464 14924 2960
mp 1468 14925 2960
mp 14885 14908 14926
intro 14927
intro 14928
gen 14929
gen 14930
mp 1476 14880 14931
intro 14932
imp 97 1459
spec 175 0 2960
spec 14934 1 14935
mp 97 14936 11639
gen 14937
mp 1460 14933 14938
intro 14939
= 51 312
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
imp 311 14945
imp 14946 89
= 51 332
imp 14948 89
all 14949
imp 14950 89
imp 14951 89
imp 330 14952
imp 14953 89
= 51 351
imp 14955 89
all 14956
imp 14957 89
imp 14958 89
imp 349 14959
imp 14960 89
imp 14954 14961
imp 1440 14962
all 14963
all 14964
imp 14947 89
imp 14965 14966
imp 14967 89
imp 14968 89
imp 14947 14969
imp 14970 89
imp 14971 89
all 14972
imp 14973 89
spec 1453 51 2960
s 12150
= 307 14976
imp 14977 89
all 14978
imp 14979 89
* 1 14976
+ 14981 51
= 51 14982
imp 14983 89
all 14984
imp 14985 89
imp 14986 89
imp 14980 14987
imp 14988 89
* 168 51
s 14990
= 7 14991
imp 14992 89
all 14993
imp 14994 89
* 1 14991
+ 14996 5
= 51 14997
imp 14998 89
all 14999
imp 15000 89
imp 15001 89
imp 14995 15002
imp 15003 89
* 343 51
s 15005
= 342 15006
imp 15007 89
all 15008
imp 15009 89
* 1 15006
+ 15011 340
= 51 15012
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
imp 15010 15017
imp 15018 89
imp 15004 15019
imp 1440 15020
all 15021
all 15022
imp 14989 89
imp 15023 15024
imp 15025 89
imp 15026 89
imp 14989 15027
imp 15028 89
spec 14972 51 2960
+ 306 0
= 15031 14976
spec 14978 0 2960
= 15031 1
= 1 14976
= 14976 1
= 14976 193
refl 14976
law 15038
subst 15037 12150 51 12165 15039
subst 15036 306 3747 3828 15040
subst 15035 14976 3747 15041 15039
= 15031 12618
refl 15031
law 15044
subst 15043 306 3747 3828 15045
subst 15034 3798 3747 3802 15046
subst 15034 3747 14976 15042 15047
mp 15032 15033 15048
intro 15049
mp 14980 2960 15050
* 0 14976
+ 15052 51
= 51 15053
spec 14984 0 2960
= 1 15053
= 15053 1
+ 0 51
spec 3 51 2960
= 15053 3840
= 15052 1
* 0 3747
spec 49 3747 2960
= 15052 48
refl 15052
law 15065
subst 15064 14976 3747 15041 15066
subst 15061 15062 0 15063 15067
refl 15053
law 15069
subst 15060 15052 0 15068 15070
subst 15057 15058 51 15059 15071
subst 15056 15053 51 15072 15070
mp 15054 15055 15073
intro 15074
mp 14986 15051 15075
intro 15076
mp 14989 2960 15077
mp 15023 2960 7924
mp 14989 15079 15077
intro 15080
mp 15026 15078 15081
intro 15082
mp 15029 15030 15083
intro 15084
mp 14974 14975 15085
intro 15086
mp 1455 14940 15087
intro 15088
intro 2960
mp 1436 15089 15090
intro 15091
mp 1180 15092 15090
intro 15093
mp 1047 15094 15090
intro 15095
mp 844 15096 15090
intro 15097
spec 7911 1 7912
spec 11633 5 15099
spec 6783 1 6784
mp 108 15101 2960
mp 187 15102 2960
mp 186 15100 15103
mp 204 15104 2960
mp 4973 7898 15105
intro 15106
dne 15107
intro 15108
intro 15109
gen 15110
gen 15111
mp 215 15098 15112
intro 15113
mp 192 14144 2960
spec 1182 1 2960
+ 234 5
= 15117 1
= 1 133
refl 135
law 15120
subst 15119 135 17 2960 15121
subst 9816 17 135 15122 9823
= 15117 128
+ 51 7661
+ 112 193
+ 127 6
= 1 15127
= 15127 1
+ 112 216
+ 127 3760
= 15131 1
+ 51 113
+ 51 7477
= 15134 216
spec 10399 1 10400
refl 15133
law 15137
subst 15135 113 7661 15136 15138
+ 127 216
+ 51 128
= 15140 15141
spec 10411 51 10412
spec 15142 1 15143
subst 15132 15133 15125 15139 15144
= 15127 128
refl 15126
law 15147
subst 15146 193 216 12632 15148
subst 15129 15130 15125 15145 15149
subst 15128 15126 15125 15150 15148
+ 4297 1
+ 4706 5
= 15153 1
+ 4706 1
= 15155 15141
spec 3764 112 3765
spec 15156 1 15157
subst 15154 15133 15125 15139 15158
= 15117 13
refl 233
law 15161
subst 15160 232 4297 11026 15162
subst 15118 15152 15125 15159 15163
subst 15118 15125 15126 15151 15164
subst 15124 193 5 13384 15165
subst 15118 135 17 15123 15166
mp 11628 15116 15167
intro 15168
mp 1184 2960 15169
intro 15170
gen 15171
mp 196 15115 15172
intro 15173
dne 15174
mp 11631 2960 15175
intro 15176
= 112 113
= 1 5132
refl 5032
law 15180
subst 15179 5032 17 13001 15181
subst 15178 0 1 14151 15182
subst 2984 25 5 2960 15183
mp 37 2960 15184
intro 15185
dne 15186
mp 11631 2960 15187
intro 15188
mp 192 15177 15189
intro 15190
dne 15191
mp 11631 2960 15192
intro 15193
gen 15194
mp 107 2960 15195
intro 15196
dne 15197
intro 15198
intro 15199
gen 15200
gen 15201
mp 211 15114 15202
intro 15203
imp 186 89
= 8 168
imp 15206 89
all 15207
imp 15208 89
imp 15205 15209
all 15210
imp 206 15211
all 15212
imp 97 89
imp 15214 14485
all 15215
ind 206
mp 97 2960 11639
intro 15218
dne 15219
intro 15220
gen 15221
mp 15216 15217 15222
= 25 232
imp 15224 89
all 15225
imp 15226 89
spec 175 1 2960
spec 174 17 15228
imp 14545 1586
spec 15230 1 2960
= 400 6
imp 15232 89
all 15233
imp 15234 89
imp 1837 15235
spec 175 17 2960
spec 15236 1 15237
mp 121 15238 2960
subst 7908 193 5 13384 15239
mp 11631 2960 15240
intro 15241
mp 1511 15231 15242
mp 1503 15229 15243
subst 14541 193 5 13384 15244
mp 15227 2960 15245
intro 15246
gen 15247
mp 196 15115 15248
intro 15249
dne 15250
mp 15209 2960 15251
intro 15252
spec 97 6 2960
subst 14469 0 1 14151 15254
mp 15209 2960 15255
intro 15256
mp 192 15253 15257
intro 15258
dne 15259
intro 15260
gen 15261
intro 15262
gen 15263
mp 15213 15223 15264
mp 207 15204 15265
intro 15266
= 193 0
imp 15268 89
= 6 193
imp 15270 89
all 15271
imp 15272 89
imp 15269 15273
imp 198 15274
all 15275
= 0 0
imp 15277 89
= 0 193
imp 15279 89
all 15280
imp 15281 89
imp 15278 15282
ind 198
refl 0
law 15285
mp 15277 2960 15286
intro 15287
dne 15288
intro 15289
mp 15283 15284 15290
= 193 193
spec 15271 1 2960
refl 193
law 15294
mp 15292 15293 15295
intro 15296
intro 15297
intro 15298
gen 15299
mp 15276 15291 15300
mp 199 15267 15301
intro 15302
mp 186 15100 2960
spec 110 1 2960
spec 109 5 15305
subst 2993 5 1 2960 3442
mp 3446 15306 15307
mp 204 15304 15308
mp 4973 7898 15309
intro 15310
intro 15311
gen 15312
gen 15313
mp 190 15303 15314
intro 15315
nz 1
law 15317
+ 5 193
= 15319 5030
+ 1 6
= 15321 12618
= 6 0
imp 15322 15323
+ 1 168
= 15325 13
= 168 5
imp 15326 15327
all 15328
spec 46 193 2960
spec 15329 0 15330
spec 15324 5 15331
+ 17 6
= 15333 1
= 1 5032
refl 5030
law 15336
subst 15335 5030 5 5473 15337
subst 12569 5 5030 15338 2960
+ 17 3760
= 15340 1
+ 17 216
= 15342 12579
spec 10252 51 10253
spec 15343 1 15344
subst 15341 3762 12566 12577 15345
= 15333 25
refl 15319
law 15348
subst 15347 193 216 12632 15349
subst 15334 11491 12566 15346 15350
subst 15334 12566 7 12608 15351
subst 15334 7 5030 15339 15352
mp 15320 15332 15353
mp 15268 15318 15354
mp 89 2960 15355
intro 15356
gen 15357
mp 179 2960 15358
intro 15359
dne 15360
intro 15361
gen 15362
mp 182 15316 15363
intro 15364
spec 14824 1 2960
+ 232 5
= 15367 193
= 1 135
refl 25
law 15370
subst 15369 25 5 2960 15371
subst 2993 5 25 15372 3442
= 15367 1
+ 51 42
s 25
s 135
= 1 15377
= 15377 1
+ 42 51
+ 5 112
+ 15381 51
= 15382 1
+ 1 12570
spec 11492 17 11494
+ 1 12588
+ 5 11009
= 15387 8
refl 15386
law 15389
subst 15388 12588 12570 12996 15390
+ 15381 1
= 15392 10250
spec 22 17 9948
spec 15393 51 15394
subst 15383 15386 15384 15391 15395
subst 15383 15384 15375 15385 15396
s 42
= 1 15382
+ 42 0
s 15400
+ 15381 0
s 15402
= 15403 193
add0 42
law 15405
refl 15401
law 15407
subst 15404 15400 42 15406 15408
addS 42 0
law 15410
subst 15383 15401 15398 15409 15411
refl 15380
law 15413
subst 15399 15380 15398 15412 15414
= 15377 193
spec 7662 1 7663
refl 15376
law 15418
subst 15416 25 42 15417 15419
subst 15379 15398 15380 15415 15420
subst 15379 15380 15375 15397 15421
subst 15378 15376 15375 15422 15419
+ 4297 5
= 15424 1
+ 51 135
= 15426 216
refl 12579
law 15428
subst 15427 25 42 15417 15429
= 15152 15133
spec 3764 17 3765
spec 15431 1 15432
subst 15425 12579 15375 15430 15433
= 15367 13
refl 169
law 15436
subst 15435 168 12570 13011 15437
subst 15374 12578 15375 15434 15438
subst 15374 15375 15376 15423 15439
subst 15368 25 5 15373 15440
mp 170 15366 15441
intro 15442
mp 14826 2960 15443
intro 15444
gen 15445
mp 107 2960 15446
intro 15447
dne 15448
intro 15449
gen 15450
gen 15451
mp 176 15365 15452
intro 15453
spec 130 1 2960
+ 113 5
= 15456 18
= 10725 113
= 7477 112
imp 15458 15459
= 7346 8
= 7345 5
imp 15461 15462
all 15463
spec 40 113 2960
spec 15464 17 15465
spec 15460 5 15466
+ 7477 17
= 15468 1
+ 1 15381
+ 133 5
= 1 15471
= 15471 1
+ 17 127
+ 15474 5
= 15475 1
+ 5 7661
spec 32 112 10268
+ 17 7477
= 15479 25
refl 10250
law 15481
subst 15480 113 7661 15136 15482
+ 15474 1
+ 17 128
= 15484 15485
spec 9905 112 9906
spec 15486 1 15487
subst 15476 10250 15477 15483 15488
subst 15476 15477 15470 15478 15489
= 15471 13
spec 10399 5 10400
refl 159
law 15493
subst 15491 135 15381 15492 15494
subst 15473 15392 15470 15490 15495
subst 15472 159 15470 15496 15494
+ 7661 5
+ 5 127
+ 15499 17
= 15500 1
+ 1 135
+ 5 133
= 15503 8
refl 15502
law 15505
subst 15504 135 15381 15492 15506
+ 15499 1
= 15508 10420
spec 22 112 9948
spec 15509 5 15510
subst 15501 15502 15470 15507 15511
= 15468 42
refl 15456
law 15514
subst 15513 113 7661 15136 15515
subst 15469 15498 15470 15512 15516
subst 15469 15470 159 15497 15517
subst 15469 159 18 2960 15518
mp 15457 15467 15519
mp 114 15455 15520
intro 15521
mp 132 2960 15522
intro 15523
gen 15524
mp 162 2960 15525
intro 15526
dne 15527
intro 15528
gen 15529
gen 15530
gen 15531
mp 167 15454 15532
intro 15533
* 251 112
+ 15535 1
= 15536 146
imp 15537 89
all 15538
imp 15539 89
* 436 127
+ 15541 1
= 15542 15535
imp 15543 89
all 15544
imp 15545 89
+ 10633 10505
+ 15535 15547
= 15548 146
spec 15544 15547 2960
+ 10658 64
+ 15541 15551
= 15552 11149
= 1 9786
refl 1682
law 15555
subst 15554 1682 127 2960 15556
subst 8709 127 1682 15557 8711
* 9786 5
+ 10658 15559
+ 15541 15560
* 9786 1
= 15561 15562
= 1 7477
refl 113
law 15565
subst 15564 113 17 2960 15566
subst 9816 17 113 15567 9823
= 15561 1
+ 10633 10773
+ 9829 15570
+ 64 15571
* 1682 113
* 9786 7477
= 1 15574
= 15574 1
+ 5 251
* 15577 7661
+ 17 436
* 15579 15499
= 15580 1
+ 64 10633
+ 9829 10773
+ 15582 15583
+ 10657 10658
* 127 436
+ 9848 15586
+ 15585 15587
= 15588 1
+ 10633 15583
+ 64 15590
+ 10658 15587
+ 10657 15592
= 15593 10676
+ 10658 9875
+ 9848 12014
= 15595 15596
spec 13055 9829 13056
spec 15597 10773 15598
refl 15591
law 15600
subst 15594 15590 15571 15599 15601
+ 15585 1
+ 10657 12014
= 15603 15604
spec 10793 10633 10794
spec 15605 15583 15606
subst 15589 15591 15572 15602 15607
* 5 7661
* 251 7661
+ 15609 15610
* 17 15499
* 436 15499
+ 15612 15613
= 15614 1
+ 15582 15610
+ 15585 15613
= 15617 15603
= 15613 1
+ 10160 15535
+ 10479 15541
= 15621 1
+ 9829 15535
+ 9848 15541
= 15624 9875
spec 10486 112 10487
refl 15623
law 15627
subst 15625 15535 10773 15626 15628
+ 1 15541
= 15621 15630
refl 15620
law 15632
subst 15631 10160 9829 10488 15633
subst 15622 15623 15583 15629 15634
* 436 8
+ 10479 10485
= 15636 15637
* 564 8
* 564 5
+ 15640 13199
= 15639 15641
all 15642
spec 74 251 2960
spec 15643 1 15644
spec 15638 112 15645
subst 15619 15620 15583 15635 15646
refl 15616
law 15648
subst 15618 15610 15583 15647 15649
+ 1 15613
= 15614 15651
= 15612 1
+ 59 10633
+ 69 10658
= 15655 12875
refl 15654
law 15657
subst 15656 59 64 12070 15658
spec 10015 1 10016
spec 72 112 15660
subst 15653 15654 15582 15659 15661
refl 15611
law 15663
subst 15652 15609 15582 15662 15664
subst 15615 15616 15584 15650 15665
* 15579 1
+ 70 10485
= 15667 15668
* 135 1
+ 1477 59
= 15670 15671
all 15672
spec 80 5 2960
spec 15673 251 15674
spec 15669 7661 15675
subst 15581 15611 15584 15666 15676
subst 15581 15584 15572 15608 15677
* 15577 113
* 15579 7477
= 15680 15667
refl 15679
law 15682
subst 15681 113 7661 15136 15683
* 1 7477
= 15574 15685
spec 10108 5 10109
refl 15573
law 15688
subst 15686 1682 15577 15687 15689
subst 15576 15679 15578 15684 15690
subst 15576 15578 15572 15678 15691
subst 15575 15573 15572 15692 15689
+ 9829 10633
+ 64 15694
+ 10773 15695
+ 9848 10658
+ 10657 15697
+ 15586 15698
= 15699 1
+ 10773 15694
+ 64 15701
+ 15586 15697
+ 10657 15703
= 15704 10676
= 15703 1
+ 10773 10633
+ 9829 15707
+ 15586 10658
+ 9848 15709
= 15710 9875
+ 15586 1
+ 1 15586
= 15712 15713
spec 15 10773 2960
spec 15714 10633 15715
refl 15708
law 15717
subst 15711 15707 15570 15716 15718
+ 15586 9875
+ 9848 15712
= 15720 15721
* 251 564
+ 15723 8
+ 15723 1
+ 5 15725
= 15724 15726
all 15727
spec 34 10773 2960
spec 15728 9829 15729
spec 15722 10633 15730
subst 15706 15708 15571 15719 15731
refl 15702
law 15733
subst 15705 15701 15571 15732 15734
+ 15586 10676
+ 10657 15712
= 15736 15737
spec 15728 64 15729
spec 15738 15694 15739
subst 15700 15702 15572 15735 15740
* 1682 1
+ 10633 15742
+ 10773 15743
+ 15586 15560
= 15745 15712
= 15560 1
+ 64 9829
+ 10633 15748
+ 10657 9848
+ 10658 15750
= 15751 1
+ 10633 9829
+ 64 15753
+ 10658 9848
+ 10657 15755
= 15756 10676
spec 12876 9829 12877
refl 15754
law 15759
subst 15757 15753 15694 15758 15760
+ 10658 10676
= 15762 15604
spec 13055 64 13056
spec 15763 9829 15764
subst 15752 15754 15695 15761 15765
= 15560 12014
= 15559 1
* 15577 1
* 15579 5
= 15770 1
+ 59 10160
+ 69 10479
= 15773 1
+ 64 10160
+ 10657 10479
= 15776 10676
refl 15775
law 15778
subst 15777 10160 9829 10488 15779
= 15773 10492
refl 15772
law 15782
subst 15781 59 64 12070 15783
subst 15774 15775 15748 15780 15784
spec 15669 1 15675
subst 15771 15772 15748 15785 15786
= 15559 64
refl 15742
law 15789
subst 15788 1682 15577 15687 15790
subst 15768 15769 15748 15787 15791
refl 15743
law 15793
subst 15767 15742 15748 15792 15794
subst 15747 15749 15695 15766 15795
refl 15744
law 15797
subst 15746 15743 15695 15796 15798
+ 1 15560
= 15561 15800
+ 15535 15743
refl 15802
law 15803
subst 15801 15535 10773 15626 15804
subst 15569 15744 15696 15799 15805
subst 15569 15696 15572 15741 15806
subst 15569 15572 15573 15693 15807
subst 15563 113 17 15568 15808
subst 15553 1682 127 15558 15809
mp 15549 15550 15810
intro 15811
mp 15546 2960 15812
intro 15813
gen 15814
mp 116 2960 15815
intro 15816
dne 15817
mp 15540 2960 15818
intro 15819
gen 15820
mp 131 2960 15821
intro 15822
dne 15823
intro 15824
intro 15825
gen 15826
gen 15827
gen 15828
gen 15829
mp 158 15534 15830
intro 15831
+ 2013 1
= 15833 133
imp 15834 89
all 15835
imp 15836 89
+ 5964 1
= 15838 2013
imp 15839 89
all 15840
imp 15841 89
+ 2013 8
= 15843 133
spec 15840 8 2960
+ 5964 18
= 15846 7661
+ 9786 1
= 15846 15848
= 15846 1
+ 112 251
+ 5 15851
+ 1 15852
+ 1682 113
+ 9786 7477
= 1 15855
= 15855 1
+ 15577 7661
+ 15579 15499
= 15859 1
+ 1 15851
+ 5 15861
spec 32 15851 10268
+ 251 7661
+ 5 15864
+ 436 15499
+ 17 15866
= 15867 25
= 15866 1
+ 1 2013
+ 5 5964
= 15871 8
spec 10108 112 10109
refl 15870
law 15874
subst 15872 2013 15851 15873 15875
+ 436 8
+ 5 714
= 15877 15878
+ 564 8
+ 5 5324
= 15880 15881
all 15882
spec 34 251 2960
spec 15883 1 15884
spec 15879 112 15885
subst 15869 15870 15861 15876 15886
refl 15865
law 15888
subst 15868 15864 15861 15887 15889
+ 15579 1
+ 17 714
= 15891 15892
spec 9905 251 9906
spec 15893 7661 15894
subst 15860 15865 15862 15890 15895
subst 15860 15862 15853 15863 15896
+ 15577 113
+ 15579 7477
= 15899 15891
refl 15898
law 15901
subst 15900 113 7661 15136 15902
+ 1 7477
= 15855 15904
refl 15854
law 15906
subst 15905 1682 15577 15687 15907
subst 15857 15898 15858 15903 15908
subst 15857 15858 15853 15897 15909
subst 15856 15854 15853 15910 15907
+ 15851 13
+ 127 436
+ 15913 9957
= 15914 1
+ 1 15577
+ 112 15916
+ 5 15579
+ 127 15918
= 15919 1
+ 112 15577
+ 1 15921
+ 127 15579
+ 5 15923
= 15924 8
+ 127 25
= 15926 15485
spec 10411 5 10412
spec 15927 251 15928
refl 15922
law 15930
subst 15925 15921 15852 15929 15931
spec 10421 15577 10422
subst 15920 15922 15853 15932 15933
+ 251 13
+ 112 15935
+ 436 9957
+ 127 15937
= 15938 128
= 15937 1
+ 1 1682
+ 5 9786
= 15942 8
refl 15941
law 15944
subst 15943 1682 15577 15687 15945
spec 15879 5 15885
subst 15940 15941 15916 15946 15947
refl 15936
law 15949
subst 15939 15935 15916 15948 15950
+ 15913 1
+ 127 714
= 15952 15953
+ 1682 1
= 15955 10408
all 15956
spec 23 112 2960
spec 15957 251 15958
spec 15954 13 15959
subst 15915 15936 15917 15951 15960
subst 15915 15917 15853 15934 15961
+ 15851 8
+ 15913 18
= 15964 15952
refl 15963
law 15966
subst 15965 8 13 10210 15967
+ 1 18
= 15846 15969
refl 15843
law 15971
subst 15970 2013 15851 15873 15972
subst 15850 15963 15912 15968 15973
subst 15850 15912 15853 15962 15974
subst 15850 15853 15854 15911 15975
subst 15849 113 17 15568 15976
subst 15847 1682 127 15558 15977
mp 15844 15845 15978
intro 15979
mp 15842 2960 15980
intro 15981
gen 15982
mp 116 2960 15983
intro 15984
dne 15985
mp 15837 2960 15986
intro 15987
gen 15988
mp 131 2960 15989
intro 15990
dne 15991
intro 15992
intro 15993
gen 15994
gen 15995
gen 15996
gen 15997
mp 145 15832 15998
intro 15999
= 10419 17
spec 14738 8 2960
+ 251 18
= 16003 1
= 16003 13
= 1 7345
subst 16006 7477 112 2960 7484
refl 112
law 16008
subst 11818 112 7477 16007 16009
+ 1 15499
+ 7345 5
= 1 16012
= 16012 1
+ 7658 5
= 16015 1
+ 5 8743
spec 32 127 10268
+ 17 1682
= 16019 25
spec 10176 1 10177
refl 10420
law 16022
subst 16020 128 8743 16021 16023
+ 7658 1
+ 17 297
= 16025 16026
spec 9905 127 9906
spec 16027 1 16028
subst 16016 10420 16017 16024 16029
subst 16016 16017 16011 16018 16030
= 16012 13
spec 10176 5 10177
refl 10725
law 16034
subst 16032 7477 15499 16033 16035
subst 16014 15508 16011 16031 16036
subst 16013 10725 16011 16037 16035
+ 127 13
+ 251 9957
= 16040 1
+ 5 7345
= 16042 8
refl 15904
law 16044
subst 16043 7477 15499 16033 16045
all 15879
spec 34 127 2960
spec 16047 1 16048
spec 10410 5 16049
subst 16041 15904 16011 16046 16050
= 16003 297
refl 10419
law 16053
subst 16052 8 13 10210 16054
subst 16004 16039 16011 16051 16055
subst 16004 16011 10725 16038 16056
subst 16005 7477 112 16010 16057
subst 16004 113 17 15568 16058
mp 16001 16002 16059
intro 16060
mp 14740 2960 16061
intro 16062
gen 16063
mp 116 2960 16064
intro 16065
dne 16066
mp 9458 2960 16067
intro 16068
gen 16069
mp 116 2960 16070
intro 16071
dne 16072
intro 16073
intro 16074
gen 16075
gen 16076
gen 16077
mp 126 16000 16078
intro 16079
= 5030 1
spec 106 0 2960
= 5032 1
subst 16083 5 1 2960 5473
mp 16081 16082 16084
intro 16085
intro 16086
gen 16087
gen 16088
mp 111 16080 16089
intro 16090
= 3840 193
spec 100 51 2960
= 1 6
subst 16094 193 216 12632 15295
subst 12617 216 193 16095 12615
mp 16092 16093 16096
intro 16097
gen 16098
mp 103 16091 16099
intro 16100
spec 95 1 2960
spec 3 1 2960
mp 3 16102 16103
intro 16104
gen 16105
mp 98 16101 16106
intro 16107
= 12618 1
spec 90 0 2960
mp 16109 16110 12622
intro 16111
gen 16112
mp 93 16108 16113
intro 16114
* 69 193
* 5 193
* 17 16117
= 16116 16118
imp 84 16119
all 16120
* 59 0
* 1 0
* 5 16123
= 16122 16124
ind 84
* 69 0
= 16127 1
* 5 0
* 17 0
= 16130 70
= 1 16129
mul0 1
law 16133
refl 16123
law 16135
subst 16132 16123 0 16134 16136
refl 16129
law 16138
subst 16131 0 16123 16137 16139
= 1 16130
mul0 5
law 16142
subst 16141 16129 0 16143 16139
subst 14145 16129 16124 16140 16144
mul0 59
law 16146
subst 16128 0 16124 16145 16147
mp 16125 16126 16148
* 1571 6
= 16150 1
+ 82 69
* 1571 5
+ 16153 1571
= 16154 1
+ 83 69
+ 13306 1571
= 16157 1
+ 59 5
* 17 16159
+ 69 17
* 112 16161
= 16162 1477
* 17 6
= 1 16164
mulS 5 1
law 16166
refl 16117
law 16168
subst 16165 16117 16159 16167 16169
refl 16160
law 16171
subst 16163 16159 16117 16170 16172
= 1 16162
+ 69 1
* 112 16175
+ 13306 1477
= 16176 16177
spec 10860 59 10861
spec 16178 5 16179
subst 16174 16160 16156 16180 16172
subst 16158 16160 16118 16173 16181
= 16154 12375
refl 16152
law 16184
subst 16183 82 83 2960 16185
subst 16155 16156 16118 16182 16186
mulS 69 1
law 16188
subst 16151 16152 16118 16187 16189
intro 16190
gen 16191
mp 16121 16149 16192
gen 16193
gen 16194
mp 87 16115 16195
intro 16196
+ 112 17
* 16198 5
= 16199 1
* 1 18
* 5 16198
= 16202 1
+ 11982 64
+ 10633 10657
= 16205 1
+ 70 64
+ 148 10657
+ 148 1
= 16208 16209
spec 66 1 2960
spec 65 5 16211
refl 16207
law 16213
subst 16210 64 59 16212 16214
+ 1 10657
= 16205 16216
spec 65 17 16211
refl 16204
law 16219
subst 16217 11982 70 16218 16220
subst 16206 16207 77 16215 16221
* 5 113
+ 10633 59
= 16223 16224
spec 73 17 10052
spec 16225 5 16226
subst 16203 16204 77 16222 16227
* 16198 1
* 1 16198
= 16229 16230
spec 66 18 2960
spec 16231 1 16232
subst 16200 16201 77 16228 16233
gen 16234
gen 16235
gen 16236
mp 81 16197 16237
intro 16238
* 17 15319
* 17 193
+ 69 16241
= 16240 16242
imp 72 16243
all 16244
* 5 12618
+ 59 16129
= 16246 16247
ind 72
* 17 5030
= 16250 1
= 69 1
+ 59 0
+ 69 0
= 16254 16175
refl 16253
law 16256
subst 16255 0 16129 16144 16257
= 1 16254
add0 59
law 16260
subst 16259 16253 59 16261 16257
subst 16252 16253 16247 16258 16262
= 16250 70
refl 16246
law 16265
subst 16264 12618 1 12622 16266
subst 16251 59 16247 16263 16267
mp 16248 16249 16268
* 112 15333
= 16270 1
* 17 9
* 112 508
= 16273 1
+ 68 17
* 112 18
+ 16276 112
= 16277 1
+ 71 17
+ 1571 148
+ 16280 112
= 16281 1
+ 70 17
+ 69 16283
+ 148 112
+ 1571 16285
+ 1571 1
= 16286 16287
* 112 6
= 1 16289
mulS 17 1
law 16291
refl 16241
law 16293
subst 16290 16241 16283 16292 16294
refl 16284
law 16296
subst 16288 16283 16241 16295 16297
+ 16280 1
+ 1571 16209
= 16299 16300
+ 10628 5
+ 16302 1
+ 10628 8
= 16303 16304
all 16305
spec 23 69 2960
spec 16306 70 16307
spec 16301 17 16308
subst 16282 16284 16242 16298 16309
= 16277 7661
refl 16275
law 16312
subst 16311 68 71 2960 16313
subst 16278 16279 16242 16310 16314
mulS 17 8
law 16316
subst 16274 16275 16242 16315 16317
= 16270 1477
addS 5 1
law 16320
refl 16240
law 16322
subst 16319 15319 9 16321 16323
subst 16271 16272 16242 16318 16324
intro 16325
gen 16326
mp 16245 16269 16327
gen 16328
gen 16329
mp 75 16239 16330
intro 16331
= 16117 14171
imp 65 16333
all 16334
= 16123 48
ind 65
= 16129 1
* 0 5
= 1 16339
spec 49 1 2960
refl 48
law 16342
subst 16340 48 0 16341 16343
subst 16338 0 48 16344 16134
mp 16336 16337 16345
= 16164 1
= 16161 1
+ 64 5
= 1 6799
spec 62 1 2960
spec 61 5 16351
refl 14171
law 16353
subst 16350 14171 16349 16352 16354
= 16161 42
refl 16159
law 16357
subst 16356 59 64 2960 16358
subst 16348 16349 14171 16355 16359
subst 16347 16159 14171 16360 16167
intro 16361
gen 16362
mp 16335 16346 16363
gen 16364
mp 67 16332 16365
intro 16366
* 6 193
+ 16117 193
= 16368 16369
imp 61 16370
all 16371
+ 16123 0
= 14295 16373
ind 61
= 14299 1
+ 16129 0
= 1 16377
add0 16123
law 16379
refl 16373
law 16381
subst 16378 16373 16123 16380 16382
subst 14145 16123 16373 16383 16137
subst 16376 0 16373 16384 14303
mp 16374 16375 16385
* 168 6
= 16387 1
+ 340 168
= 16389 1
+ 60 6
+ 69 5
+ 16392 168
= 16393 1
+ 60 5
s 16395
+ 16392 17
s 16397
= 16398 1
+ 16159 1
s 16400
+ 16161 5
s 16402
= 16403 1
+ 16159 193
+ 16161 6
= 16406 15321
refl 16405
law 16408
subst 16407 16159 16117 16170 16409
= 1 16406
addS 16159 1
law 16412
subst 16411 16405 16401 16413 16409
subst 16404 16405 16369 16410 16414
= 16398 193
+ 16392 1
+ 16175 5
= 16417 16418
+ 1665 1
+ 16287 5
= 16420 16421
all 16422
spec 29 59 2960
spec 16423 1 16424
spec 16419 5 16425
refl 16396
law 16427
subst 16416 16395 16400 16426 16428
subst 16399 16401 16369 16415 16429
addS 60 5
law 16431
subst 16394 16396 16369 16430 16432
= 16389 15325
subst 16434 58 60 2960 14423
subst 16390 16391 16369 16433 16435
mulS 6 1
law 16437
subst 16388 14421 16369 16436 16438
intro 16439
gen 16440
mp 16372 16386 16441
gen 16442
mp 63 16367 16443
intro 16444
* 51 193
= 16446 193
imp 56 16447
all 16448
* 51 0
= 16450 0
ind 56
mul0 51
law 16453
mp 16451 16452 16454
* 51 6
= 16456 1
+ 55 51
+ 217 51
= 16459 1
+ 55 0
s 16461
+ 217 0
s 16463
= 16464 1
s 55
= 218 193
refl 16466
law 16468
subst 16467 55 1 2960 16469
= 16464 193
add0 55
law 16472
refl 16462
law 16474
subst 16471 16461 55 16473 16475
subst 16465 16466 193 16470 16476
addS 55 0
law 16478
subst 16460 16462 193 16477 16479
mulS 51 1
law 16481
subst 16457 16458 193 16480 16482
intro 16483
gen 16484
mp 16449 16455 16485
mp 57 16445 16486
intro 16487
= 5478 1
+ 16123 1
+ 16129 5
= 16491 1
= 16491 13
refl 16490
law 16494
subst 16493 16123 0 16134 16495
subst 16492 2 1 16103 16496
mulS 1 0
law 16498
subst 16489 16490 1 16497 16499
gen 16500
mp 54 16488 16501
intro 16502
* 0 193
= 16504 0
imp 49 16505
all 16506
* 0 0
= 16508 0
ind 49
mul0 0
law 16511
mp 16509 16510 16512
* 0 6
= 16514 1
+ 48 0
+ 16339 0
= 16517 1
add0 48
law 16519
subst 16518 48 0 2960 16520
mulS 0 1
law 16522
subst 16515 16516 0 16521 16523
intro 16524
gen 16525
mp 16507 16513 16526
mp 50 16503 16527
intro 16528
= 113 25
imp 16530 8740
= 128 8
= 127 5
imp 16532 16533
all 16534
spec 40 17 2960
spec 16535 5 16536
spec 16531 1 16537
= 135 1
= 15381 1
spec 14 5 12614
subst 16540 13 8 16541 2960
subst 16539 42 8 16542 15417
mp 36 16538 16543
intro 16544
gen 16545
gen 16546
gen 16547
mp 47 16529 16548
intro 16549
+ 17 193
= 16551 15319
imp 16552 37
imp 38 16553
all 16554
= 5030 12618
imp 16556 104
ind 38
subst 16083 12618 1 12622 2960
subst 6780 5030 1 16559 15338
intro 16560
mp 16557 16558 16561
= 15376 9
inj 25 8
law 16564
+ 112 6
= 16566 1
subst 16567 15319 9 16321 2960
= 1 16566
addS 17 1
law 16570
refl 16551
law 16572
subst 16569 16551 15376 16571 16573
subst 15379 16551 9 16568 16574
mp 16563 16565 16575
mp 36 2960 16576
intro 16577
intro 16578
gen 16579
mp 16555 16562 16580
gen 16581
gen 16582
mp 41 16550 16583
intro 16584
+ 112 18
= 16586 1
+ 16198 5
= 16588 1
+ 9957 1
+ 17 112
+ 16591 1
= 16592 10703
spec 9905 17 9906
spec 16593 1 16594
= 16588 13
spec 7662 5 7663
refl 19
law 16598
subst 16596 18 9957 16597 16599
subst 16589 16590 31 16595 16600
= 1 16588
+ 16198 1
= 16603 10702
spec 10727 5 10728
spec 16604 1 16605
subst 16602 19 20 16606 16599
subst 16587 19 31 16601 16607
gen 16608
gen 16609
gen 16610
mp 35 16585 16611
intro 16612
+ 17 13
+ 135 17
= 1 16615
spec 10727 1 10728
spec 9904 5 16617
refl 26
law 16619
subst 16616 26 16614 16618 16620
= 16586 113
refl 20
law 16623
subst 16622 8 13 10210 16624
subst 16587 16614 26 16621 16625
subst 16589 20 26 16626 16606
gen 16627
gen 16628
gen 16629
mp 30 16613 16630
intro 16631
+ 18 193
+ 17 15319
= 16633 16634
imp 21 16635
all 16636
+ 8 0
+ 5 12618
= 16638 16639
ind 21
+ 18 0
= 16642 1
= 18 25
= 1 5030
refl 12618
law 16646
subst 16645 12618 1 12622 16647
refl 8
law 16649
subst 16644 1 12618 16648 16650
add0 8
law 16652
subst 16643 8 16639 16651 16653
mp 16640 16641 16654
+ 16198 6
= 16656 1
s 19
s 16588
= 16659 1
s 20
s 16586
= 16662 1
+ 17 9
+ 112 508
= 16665 113
= 1 15333
subst 16667 15319 9 16321 15349
refl 16664
law 16669
subst 16666 9 15319 16668 16670
= 1 16665
addS 17 8
law 16673
subst 16672 16664 16661 16674 16670
subst 16663 16664 16634 16671 16675
= 16659 193
refl 16658
law 16678
subst 16677 19 20 2960 16679
subst 16660 16661 16634 16676 16680
addS 18 1
law 16682
subst 16657 16658 16634 16681 16683
intro 16684
gen 16685
mp 16637 16655 16686
gen 16687
gen 16688
mp 24 16632 16689
intro 16690
= 15319 12561
imp 14 16692
all 16693
= 12618 2
ind 14
= 1 5526
refl 2
law 16698
subst 16697 2 1 16103 16699
subst 16081 1 2 16700 12622
mp 16695 16696 16701
= 508 1
s 13
= 1 12564
spec 11 1 2960
spec 10 5 16706
subst 16705 12561 16704 16707 12634
= 508 193
refl 9
law 16710
subst 16709 8 13 2960 16711
subst 16703 16704 12561 16708 16712
subst 15334 9 12561 16713 16321
intro 16714
gen 16715
mp 16694 16702 16716
gen 16717
mp 16 16691 16718
intro 16719
+ 6 193
s 15319
= 16721 16722
imp 10 16723
all 16724
+ 193 0
= 16726 12619
ind 10
+ 6 0
= 16729 1
subst 15270 1 12618 16648 15295
add0 193
law 16732
subst 16730 193 12619 16731 16733
mp 16727 16728 16734
+ 168 6
= 16736 1
s 7
s 12567
= 16739 1
s 9
s 508
= 16742 193
refl 16741
law 16744
subst 16743 9 15319 16668 16745
= 16739 193
refl 16738
law 16748
subst 16747 7 9 2960 16749
subst 16740 16741 16722 16746 16750
addS 6 1
law 16752
subst 16737 16738 16722 16751 16753
intro 16754
gen 16755
mp 16725 16735 16756
gen 16757
mp 12 16720 16758
intro 16759
+ 0 193
= 16761 193
imp 3 16762
all 16763
+ 0 0
= 16765 0
ind 3
add0 0
law 16768
mp 16766 16767 16769
+ 0 6
= 16771 1
s 2
s 5526
= 16774 193
refl 16773
law 16776
subst 16775 2 1 2960 16777
addS 0 1
law 16779
subst 16772 16773 193 16778 16780
intro 16781
gen 16782
mp 16764 16770 16783
mp 4 16760 16784"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n3)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ n2) + n12) = n7) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = n2) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n2) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ n2) + n14) = n9) → False)) → False) → (n13 = 0)) → ((((∀ n14 : Nat, (((n9 + n14) = n2) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n9 + n14) = n2) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n2) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n9) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n13) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n11 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n3) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n3 + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n3 + n9) = n2) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n6 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n5 + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)) → False)) → False) → False)) → False) → ((((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n13) = n8) → False)) → False) → (n12 = 0)) → ((((∀ n13 : Nat, (((n8 + n13) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n8 + n13) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n8) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n12) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n10 = (n11 * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n4)) → False)) → False) → False)) → False) → (n5 = (((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n4))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n3) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n3 + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n3 + n9) = n2) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n4 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = n3) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n3 + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n3 + n7) = n2) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n3) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n4 = (n6 * n5)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (Nat.succ n1)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ n1) + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1)) → False)) → False) → ((n2 + n3) = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ n1) + n4) = (Nat.succ n0)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * (n2 + n3)) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n8))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n14) = n9) → False)) → False) → (n13 = 0)) → ((((∀ n14 : Nat, (((n9 + n14) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n9 + n14) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n9) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n13) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n11 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n4)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) + n5)) → False)) → False) → False)) → False) → (n6 = ((((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n4)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n3))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ n2) + n12) = n7)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = n2)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = n2) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n2)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)))) ∧ ((((∃ n14 : Nat, (((Nat.succ n2) + n14) = n9)) → (n13 = 0)) ∧ ((∃ n14 : Nat, ((n9 + n14) = n2)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n9 + n14) = n2) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n2)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n9)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n13) = n15))))))))))) ∧ (n11 = (n12 * n13)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)))) ∧ ((((∃ n9 : Nat, (((Nat.succ n2) + n9) = n3)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n3 + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n3 + n9) = n2) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ (n6 = (n7 * n8)))))) ∧ (n4 = (n5 + n6)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7))) + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)))) ∧ ((((∃ n13 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n13) = n8)) → (n12 = 0)) ∧ ((∃ n13 : Nat, ((n8 + n13) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n8 + n13) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n8)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n12) = n14))))))))))) ∧ (n10 = (n11 * n12)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → (((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)))) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n4)))) → (n5 = (((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n4))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)))) ∧ ((((∃ n9 : Nat, (((Nat.succ n2) + n9) = n3)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n3 + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n3 + n9) = n2) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ (n4 = (n7 * n8)))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → ((((∃ n7 : Nat, (((Nat.succ n2) + n7) = n3)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n3 + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n3 + n7) = n2) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n3)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) → (n4 = (n6 * n5)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = (Nat.succ n1))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ n1) + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1))) → ((n2 + n3) = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ n0))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n0))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * (n2 + n3)) = n5))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n8))) + n6)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)))) ∧ ((((∃ n14 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n14) = n9)) → (n13 = 0)) ∧ ((∃ n14 : Nat, ((n9 + n14) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n9 + n14) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n9)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n13) = n15))))))))))) ∧ (n11 = (n12 * n13)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) → (((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)))) → (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n4)))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) + n5)))) → (n6 = ((((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n4)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))))))))))))))))))) :=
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
