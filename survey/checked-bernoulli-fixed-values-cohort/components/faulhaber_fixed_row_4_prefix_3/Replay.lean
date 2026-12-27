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
s 664
+ 665 2
= 666 45
imp 667 8
all 668
imp 669 8
imp 670 92
= 94 664
imp 672 8
all 673
imp 674 8
= 100 664
= 52 664
imp 677 8
all 678
imp 679 8
imp 680 156
all 681
all 682
* 665 4
s 684
= 160 685
imp 686 8
all 687
imp 688 8
* 2 685
+ 690 45
= 12 691
imp 692 8
all 693
imp 694 8
imp 695 8
imp 689 696
imp 697 8
imp 698 8
imp 683 699
imp 700 8
imp 701 8
imp 116 702
imp 703 8
imp 704 8
all 705
imp 706 8
imp 707 8
all 708
imp 709 8
imp 710 271
imp 711 8
imp 712 8
imp 676 713
imp 714 8
imp 715 8
all 716
imp 717 8
imp 718 8
all 719
imp 720 8
imp 721 8
all 722
imp 723 8
imp 724 8
all 725
imp 726 8
imp 675 727
imp 728 8
imp 671 729
imp 730 8
imp 731 294
imp 732 8
imp 733 8
imp 84 734
imp 735 8
imp 736 8
all 737
imp 738 8
imp 739 8
all 740
imp 741 8
imp 742 325
imp 743 8
imp 744 8
imp 67 745
imp 746 8
imp 747 8
all 748
imp 749 8
imp 750 8
all 751
imp 752 8
imp 663 753
all 754
imp 755 8
imp 659 756
imp 757 8
imp 758 8
imp 21 759
imp 760 8
imp 761 8
all 762
imp 763 8
imp 764 8
all 765
imp 766 8
* 1 25
s 768
= 24 769
imp 770 8
all 771
imp 772 8
* 2 769
+ 774 22
= 45 775
imp 776 8
all 777
imp 778 8
imp 779 8
imp 773 780
imp 781 8
* 103 25
s 783
= 52 784
imp 785 8
all 786
imp 787 8
* 2 784
+ 789 12
= 45 790
imp 791 8
all 792
imp 793 8
imp 794 8
imp 788 795
imp 796 8
* 1 12
+ 0 798
* 664 4
+ 799 800
= 2 801
imp 797 802
imp 782 803
imp 767 804
all 805
all 806
all 807
all 808
all 809
= 25 262
imp 811 8
imp 612 812
imp 813 8
imp 814 8
imp 505 815
imp 816 8
imp 817 8
all 818
imp 819 8
imp 820 8
all 821
imp 822 8
* 26 233
s 824
= 52 825
imp 826 8
all 827
imp 828 8
* 2 825
+ 830 12
= 363 831
imp 832 8
all 833
imp 834 8
imp 835 8
imp 829 836
imp 837 8
= 160 25
imp 839 8
all 840
imp 841 8
imp 842 92
+ 25 2
= 844 45
imp 845 8
all 846
imp 847 8
+ 363 22
= 849 99
= 160 200
imp 851 8
all 852
imp 853 8
+ 205 45
= 12 855
imp 856 8
all 857
imp 858 8
imp 859 8
imp 854 860
imp 861 8
imp 862 8
imp 196 863
imp 864 8
imp 865 8
imp 116 866
imp 867 8
imp 868 8
all 869
imp 870 8
imp 871 8
all 872
imp 873 8
= 52 75
imp 875 8
all 876
imp 877 8
imp 878 156
all 879
all 880
* 86 4
s 882
= 197 883
imp 884 8
all 885
imp 886 8
* 2 883
+ 888 25
= 12 889
imp 890 8
all 891
imp 892 8
imp 893 8
imp 887 894
imp 895 8
imp 896 8
imp 881 897
imp 898 8
imp 899 8
imp 116 900
imp 901 8
imp 902 8
all 903
imp 904 8
imp 905 8
all 906
imp 907 8
imp 908 268
imp 909 8
imp 910 8
imp 874 911
imp 912 8
imp 913 8
imp 850 914
imp 915 8
imp 916 8
all 917
imp 918 8
imp 919 8
all 920
imp 921 8
imp 922 8
all 923
imp 924 8
imp 925 8
all 926
imp 927 8
imp 848 928
imp 929 8
imp 843 930
imp 931 8
* 2 4
= 12 933
imp 932 934
imp 838 935
imp 823 936
all 937
all 938
all 939
all 940
all 941
all 942
all 943
= 197 22
imp 945 8
all 946
imp 947 8
= 4 0
imp 948 949
+ 22 2
= 951 25
imp 952 8
all 953
imp 954 8
+ 233 22
= 956 363
= 160 883
imp 958 8
all 959
imp 960 8
+ 888 45
= 12 962
imp 963 8
all 964
imp 965 8
imp 966 8
imp 961 967
imp 968 8
imp 969 8
imp 881 970
imp 971 8
imp 972 8
imp 116 973
imp 974 8
imp 975 8
all 976
imp 977 8
imp 978 8
all 979
imp 980 8
= 52 68
imp 982 8
all 983
imp 984 8
imp 985 156
all 986
all 987
s 496
* 989 4
s 990
= 197 991
imp 992 8
all 993
imp 994 8
* 2 991
+ 996 25
= 12 997
imp 998 8
all 999
imp 1000 8
imp 1001 8
imp 995 1002
imp 1003 8
imp 1004 8
imp 988 1005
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
* 262 45
= 1017 12
imp 1018 8
imp 261 1019
imp 1020 8
imp 1021 8
imp 1016 1022
imp 1023 8
imp 1024 8
imp 981 1025
imp 1026 8
imp 1027 8
imp 957 1028
imp 1029 8
imp 1030 8
all 1031
imp 1032 8
imp 1033 8
all 1034
imp 1035 8
imp 1036 8
all 1037
imp 1038 8
imp 1039 8
all 1040
imp 1041 8
imp 955 1042
imp 1043 8
imp 950 1044
imp 1045 8
= 197 23
imp 1047 8
all 1048
imp 1049 8
imp 1050 92
= 24 25
imp 1052 8
all 1053
imp 1054 8
+ 234 22
= 1056 363
= 52 198
imp 1058 8
all 1059
imp 1060 8
imp 1061 156
all 1062
all 1063
s 989
* 1065 4
s 1066
= 197 1067
imp 1068 8
all 1069
imp 1070 8
* 2 1067
+ 1072 25
= 12 1073
imp 1074 8
all 1075
imp 1076 8
imp 1077 8
imp 1071 1078
imp 1079 8
imp 1080 8
imp 1064 1081
imp 1082 8
imp 1083 8
imp 116 1084
imp 1085 8
imp 1086 8
all 1087
imp 1088 8
imp 1089 8
all 1090
imp 1091 8
imp 1092 268
imp 1093 8
imp 1094 8
imp 981 1095
imp 1096 8
imp 1097 8
imp 1057 1098
imp 1099 8
imp 1100 8
all 1101
imp 1102 8
imp 1103 8
all 1104
imp 1105 8
imp 1106 8
all 1107
imp 1108 8
imp 1109 8
all 1110
imp 1111 8
imp 1055 1112
imp 1113 8
imp 1051 1114
imp 1115 8
+ 27 2
= 1117 23
imp 1118 8
all 1119
imp 1120 8
= 624 0
imp 1121 1122
= 24 26
imp 1124 8
all 1125
imp 1126 8
= 1056 506
= 52 384
imp 1129 8
all 1130
imp 1131 8
imp 1132 156
all 1133
all 1134
s 86
* 1136 4
s 1137
= 160 1138
imp 1139 8
all 1140
imp 1141 8
* 2 1138
+ 1143 45
= 12 1144
imp 1145 8
all 1146
imp 1147 8
imp 1148 8
imp 1142 1149
imp 1150 8
imp 1151 8
imp 1135 1152
imp 1153 8
imp 1154 8
imp 116 1155
imp 1156 8
imp 1157 8
all 1158
imp 1159 8
imp 1160 8
all 1161
imp 1162 8
+ 45 25
* 262 1164
= 1165 12
imp 1166 8
imp 261 1167
imp 1168 8
imp 1169 8
imp 1092 1170
imp 1171 8
imp 1172 8
imp 1163 1173
imp 1174 8
imp 1175 8
imp 1128 1176
imp 1177 8
imp 1178 8
all 1179
imp 1180 8
imp 1181 8
all 1182
imp 1183 8
imp 1184 8
all 1185
imp 1186 8
imp 1187 8
all 1188
imp 1189 8
imp 1127 1190
imp 1191 8
imp 1123 1192
imp 1193 8
imp 1116 1194
imp 1046 1195
all 1196
all 1197
all 1198
all 1199
s 800
= 24 1201
imp 1202 8
all 1203
imp 1204 8
* 2 1201
+ 1206 22
= 12 1207
imp 1208 8
all 1209
imp 1210 8
imp 1211 8
imp 1205 1212
imp 1213 8
= 44 644
imp 1215 8
all 1216
imp 1217 8
* 46 75
s 1219
= 52 1220
imp 1221 8
all 1222
imp 1223 8
* 2 1220
+ 1225 12
= 101 1226
imp 1227 8
all 1228
imp 1229 8
imp 1230 8
imp 1224 1231
imp 1232 8
imp 1233 734
imp 1234 8
imp 1235 8
all 1236
imp 1237 8
imp 1238 8
all 1239
imp 1240 8
imp 1241 325
imp 1242 8
imp 1243 8
imp 67 1244
imp 1245 8
imp 1246 8
all 1247
imp 1248 8
imp 1249 8
all 1250
imp 1251 8
imp 1218 1252
all 1253
imp 1254 8
imp 1214 1255
imp 1256 8
imp 1257 8
imp 21 1258
imp 1259 8
imp 1260 8
all 1261
imp 1262 8
imp 1263 8
all 1264
imp 1265 8
* 1 45
s 1267
= 197 1268
imp 1269 8
all 1270
imp 1271 8
* 2 1268
+ 1273 25
= 233 1274
imp 1275 8
all 1276
imp 1277 8
imp 1278 8
imp 1272 1279
imp 1280 8
* 103 45
s 1282
= 24 1283
imp 1284 8
all 1285
imp 1286 8
* 2 1283
+ 1288 22
= 233 1289
imp 1290 8
all 1291
imp 1292 8
imp 1293 8
imp 1287 1294
imp 1295 8
* 644 45
s 1297
= 52 1298
imp 1299 8
all 1300
imp 1301 8
* 2 1298
+ 1303 12
= 233 1304
imp 1305 8
all 1306
imp 1307 8
imp 1308 8
imp 1302 1309
imp 1310 8
* 1 22
+ 0 1312
* 664 12
+ 1313 1314
s 665
* 1316 4
+ 1315 1317
= 2 1318
imp 1311 1319
imp 1296 1320
imp 1281 1321
imp 1266 1322
all 1323
all 1324
all 1325
all 1326
all 1327
all 1328
imp 1200 1329
imp 944 1330
imp 810 1331
imp 643 1332"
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
s 865
+ 866 1
= 867 251
imp 868 89
all 869
imp 870 89
imp 871 191
= 297 865
imp 873 89
all 874
imp 875 89
= 303 865
= 169 865
imp 878 89
all 879
imp 880 89
imp 881 359
all 882
all 883
* 866 5
s 885
= 363 886
imp 887 89
all 888
imp 889 89
* 1 886
+ 891 251
= 17 892
imp 893 89
all 894
imp 895 89
imp 896 89
imp 890 897
imp 898 89
imp 899 89
imp 884 900
imp 901 89
imp 902 89
imp 319 903
imp 904 89
imp 905 89
all 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 473
imp 912 89
imp 913 89
imp 877 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 876 928
imp 929 89
imp 872 930
imp 931 89
imp 932 496
imp 933 89
imp 934 89
imp 288 935
imp 936 89
imp 937 89
all 938
imp 939 89
imp 940 89
all 941
imp 942 89
imp 943 526
imp 944 89
imp 945 89
imp 271 946
imp 947 89
imp 948 89
all 949
imp 950 89
imp 951 89
all 952
imp 953 89
imp 864 954
all 955
imp 956 89
imp 860 957
imp 958 89
imp 959 89
imp 231 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 965 89
all 966
imp 967 89
* 51 127
s 969
= 233 970
imp 971 89
all 972
imp 973 89
* 1 970
+ 975 112
= 251 976
imp 977 89
all 978
imp 979 89
imp 980 89
imp 974 981
imp 982 89
* 306 127
s 984
= 169 985
imp 986 89
all 987
imp 988 89
* 1 985
+ 990 17
= 251 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 989 996
imp 997 89
* 51 17
+ 0 999
* 865 5
+ 1000 1001
= 1 1002
imp 998 1003
imp 983 1004
imp 968 1005
all 1006
all 1007
all 1008
all 1009
all 1010
imp 1011 1011
= 127 59
imp 1013 89
imp 813 1014
imp 1015 89
imp 1016 89
imp 706 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
* 234 436
s 1026
= 169 1027
imp 1028 89
all 1029
imp 1030 89
* 1 1027
+ 1032 17
= 564 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1031 1038
imp 1039 89
= 363 127
imp 1041 89
all 1042
imp 1043 89
imp 1044 191
= 128 251
imp 1046 89
all 1047
imp 1048 89
+ 564 112
= 1050 302
= 363 403
imp 1052 89
all 1053
imp 1054 89
+ 408 251
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1055 1061
imp 1062 89
imp 1063 89
imp 399 1064
imp 1065 89
imp 1066 89
imp 319 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
= 169 279
imp 1076 89
all 1077
imp 1078 89
imp 1079 359
all 1080
all 1081
* 290 5
s 1083
= 400 1084
imp 1085 89
all 1086
imp 1087 89
* 1 1084
+ 1089 127
= 17 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
imp 1088 1095
imp 1096 89
imp 1097 89
imp 1082 1098
imp 1099 89
imp 1100 89
imp 319 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 470
imp 1110 89
imp 1111 89
imp 1075 1112
imp 1113 89
imp 1114 89
imp 1051 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
imp 1049 1129
imp 1130 89
imp 1045 1131
imp 1132 89
= 17 64
imp 1133 1134
imp 1040 1135
imp 1025 1136
all 1137
all 1138
all 1139
all 1140
all 1141
all 1142
all 1143
imp 1144 1144
= 400 112
imp 1146 89
all 1147
imp 1148 89
= 5 0
imp 1149 1150
= 113 127
imp 1152 89
all 1153
imp 1154 89
+ 436 112
= 1156 564
= 363 1084
imp 1158 89
all 1159
imp 1160 89
+ 1089 251
= 17 1162
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 1161 1167
imp 1168 89
imp 1169 89
imp 1082 1170
imp 1171 89
imp 1172 89
imp 319 1173
imp 1174 89
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
= 169 272
imp 1182 89
all 1183
imp 1184 89
imp 1185 359
all 1186
all 1187
s 697
* 1189 5
s 1190
= 400 1191
imp 1192 89
all 1193
imp 1194 89
* 1 1191
+ 1196 127
= 17 1197
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
imp 1195 1202
imp 1203 89
imp 1204 89
imp 1188 1205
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
* 59 251
= 1217 17
imp 1218 89
imp 464 1219
imp 1220 89
imp 1221 89
imp 1216 1222
imp 1223 89
imp 1224 89
imp 1181 1225
imp 1226 89
imp 1227 89
imp 1157 1228
imp 1229 89
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1155 1242
imp 1243 89
imp 1151 1244
imp 1245 89
= 400 232
imp 1247 89
all 1248
imp 1249 89
imp 1250 191
= 233 127
imp 1252 89
all 1253
imp 1254 89
+ 437 112
= 1256 564
= 169 401
imp 1258 89
all 1259
imp 1260 89
imp 1261 359
all 1262
all 1263
s 1189
* 1265 5
s 1266
= 400 1267
imp 1268 89
all 1269
imp 1270 89
* 1 1267
+ 1272 127
= 17 1273
imp 1274 89
all 1275
imp 1276 89
imp 1277 89
imp 1271 1278
imp 1279 89
imp 1280 89
imp 1264 1281
imp 1282 89
imp 1283 89
imp 319 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 1292 470
imp 1293 89
imp 1294 89
imp 1181 1295
imp 1296 89
imp 1297 89
imp 1257 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
imp 1255 1312
imp 1313 89
imp 1251 1314
imp 1315 89
+ 235 1
= 1317 232
imp 1318 89
all 1319
imp 1320 89
= 8 0
imp 1321 1322
= 233 234
imp 1324 89
all 1325
imp 1326 89
= 1256 707
= 169 585
imp 1329 89
all 1330
imp 1331 89
imp 1332 359
all 1333
all 1334
s 290
* 1336 5
s 1337
= 363 1338
imp 1339 89
all 1340
imp 1341 89
* 1 1338
+ 1343 251
= 17 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1342 1349
imp 1350 89
imp 1351 89
imp 1335 1352
imp 1353 89
imp 1354 89
imp 319 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
+ 251 127
* 59 1364
= 1365 17
imp 1366 89
imp 464 1367
imp 1368 89
imp 1369 89
imp 1292 1370
imp 1371 89
imp 1372 89
imp 1363 1373
imp 1374 89
imp 1375 89
imp 1328 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1327 1390
imp 1391 89
imp 1323 1392
imp 1393 89
imp 1316 1394
imp 1246 1395
all 1396
all 1397
all 1398
all 1399
imp 1400 1400
= 169 0
imp 1402 89
all 1403
imp 1404 89
imp 1405 359
all 1406
all 1407
imp 319 89
imp 1408 1409
imp 1410 89
imp 1411 89
imp 319 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
= 216 6
imp 1421 89
all 1422
imp 1423 89
all 1424
= 216 17
imp 1426 89
all 1427
imp 1428 89
= 216 5
imp 1430 89
all 1431
imp 1432 89
= 216 69
imp 1434 89
all 1435
imp 1436 89
imp 1433 1437
imp 1429 1438
all 1439
all 1440
* 112 1
= 1442 17
imp 1443 89
all 1444
imp 1445 89
= 1442 69
imp 1447 89
all 1448
imp 1449 89
imp 1446 1450
all 1451
all 1452
all 1453
imp 173 108
all 1455
all 1456
= 25 69
imp 1458 89
all 1459
imp 1460 89
imp 1433 1461
all 1462
all 1463
= 8 112
imp 1465 89
all 1466
imp 1467 89
= 59 17
imp 1469 89
all 1470
imp 1471 89
imp 1468 1472
imp 1433 1473
all 1474
imp 121 89
imp 1475 1476
imp 1477 89
imp 1478 89
imp 1433 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
all 1484
all 1485
= 7 232
imp 1487 89
all 1488
imp 1489 89
* 232 1
+ 1491 5
= 1492 17
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 1490 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
all 1502
all 1503
* 326 1
+ 1505 5
= 1506 127
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 330 1511
imp 1512 89
imp 1513 339
all 1514
all 1515
all 1516
all 1517
imp 339 89
all 1519
imp 1520 89
all 1521
all 1522
all 1523
imp 1433 197
all 1525
* 5 5
* 5 1527
s 1528
= 58 1529
imp 1530 89
all 1531
imp 1532 89
imp 1433 1533
all 1534
* 112 17
* 1536 59
* 148 70
= 1537 1538
all 1539
all 1540
all 1541
all 1542
= 216 127
imp 1544 89
all 1545
imp 1546 89
= 8 127
imp 1548 89
all 1549
imp 1550 89
= 59 251
imp 1552 89
all 1553
imp 1554 89
imp 1551 1555
imp 1433 1556
all 1557
= 25 112
imp 1559 89
all 1560
imp 1561 89
= 7 17
imp 1563 89
all 1564
imp 1565 89
* 168 251
s 1567
* 1568 5
* 232 251
s 1570
* 1571 1
s 1572
= 1569 1573
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1566 1580
imp 1562 1581
imp 1558 1582
imp 1547 1583
all 1584
all 1585
all 1586
all 1587
s 70
* 5 1589
+ 1590 1
* 17 1591
s 1592
s 69
* 1594 1589
= 1593 1595
all 1596
all 1597
all 1598
= 59 112
imp 1600 89
all 1601
imp 1602 89
imp 204 1603
imp 1433 1604
all 1605
= 7 112
imp 1607 89
all 1608
imp 1609 89
* 6 127
s 1611
* 1612 1
* 258 17
s 1614
= 1613 1615
imp 1616 89
all 1617
imp 1618 89
imp 1610 1619
all 1620
imp 1621 89
all 1622
imp 1623 89
imp 1606 1624
imp 1429 1625
all 1626
all 1627
s 1491
+ 1536 5
* 1629 1630
+ 17 1631
* 1 1630
+ 1633 17
* 1634 232
+ 1635 5
= 1632 1636
all 1637
all 1638
all 1639
all 1640
* 258 1
= 1642 5
imp 1643 89
all 1644
imp 1645 89
+ 251 5
= 1647 264
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
imp 262 1652
imp 1653 89
imp 1646 1654
imp 271 1655
all 1656
all 1657
all 1658
all 1659
all 1660
= 216 112
imp 1662 89
all 1663
imp 1664 89
= 59 127
imp 1666 89
all 1667
imp 1668 89
imp 1468 1669
imp 1433 1670
all 1671
= 5 264
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 262 1677
imp 1678 89
= 169 251
imp 1680 89
all 1681
imp 1682 89
* 168 436
s 1684
= 7 1685
imp 1686 89
all 1687
imp 1688 89
* 1 1685
+ 1690 5
= 564 1691
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
imp 1689 1696
imp 1697 89
= 112 1691
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
imp 1689 1703
imp 1704 89
imp 1698 1705
imp 1683 1706
all 1707
all 1708
imp 1709 89
imp 1679 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1468 1715
imp 1672 1716
imp 1665 1717
all 1718
all 1719
all 1720
all 1721
imp 339 1551
all 1723
all 1724
all 1725
all 1726
imp 200 1566
all 1728
all 1729
= 400 252
imp 1731 89
all 1732
imp 1733 89
* 234 5
+ 1735 112
= 1736 251
* 234 1
+ 1738 17
= 1739 251
imp 1740 204
imp 1737 1741
imp 1734 1742
all 1743
all 1744
all 1745
all 1746
all 1747
all 1748
= 169 232
imp 1750 89
all 1751
imp 1752 89
+ 1491 17
= 1754 127
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 1753 1759
imp 1760 89
= 1492 127
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
imp 1490 1766
imp 1767 89
imp 1768 104
imp 1761 1769
all 1770
all 1771
all 1772
all 1773
imp 339 1513
all 1775
all 1776
all 1777
all 1778
= 7 258
imp 1780 89
all 1781
imp 1782 89
+ 263 5
= 251 1784
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1783 1789
imp 1790 89
imp 1791 104
imp 271 1792
all 1793
all 1794
all 1795
all 1796
all 1797
= 128 5
imp 1799 89
all 1800
imp 1801 89
* 168 127
s 1803
= 7 1804
imp 1805 89
all 1806
imp 1807 89
* 1 1804
+ 1809 5
= 112 1810
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
imp 1808 1815
imp 1816 89
imp 1698 1817
imp 1683 1818
all 1819
all 1820
imp 1821 89
all 1822
imp 1823 89
imp 1802 1824
imp 1475 1825
imp 1433 1826
all 1827
all 1828
all 1829
all 1830
s 1735
= 233 1832
imp 1833 89
all 1834
imp 1835 89
* 1 1832
+ 1837 112
= 17 1838
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
imp 1836 1843
imp 1844 89
= 169 436
imp 1846 89
all 1847
imp 1848 89
* 168 564
s 1850
= 7 1851
imp 1852 89
all 1853
imp 1854 89
* 1 1851
+ 1856 5
= 302 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1855 1862
imp 1863 89
imp 1864 339
imp 1849 1865
all 1866
all 1867
imp 1868 89
imp 1845 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
all 1877
all 1878
all 1879
all 1880
* 168 302
s 1882
= 7 1883
imp 1884 89
all 1885
imp 1886 89
* 1 1883
+ 1888 5
= 697 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1887 1894
imp 1895 89
imp 1896 1698
imp 1683 1897
all 1898
all 1899
= 169 112
imp 1901 89
all 1902
imp 1903 89
= 251 1810
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1808 1909
imp 1910 89
imp 1911 1698
imp 1904 1912
imp 1900 1913
all 1914
all 1915
all 1916
all 1917
all 1918
all 1919
all 1920
imp 1849 359
all 1922
all 1923
imp 1845 89
imp 1924 1925
imp 1926 89
imp 1927 89
imp 319 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
= 169 437
imp 1937 89
all 1938
imp 1939 89
imp 1940 359
all 1941
all 1942
* 234 112
s 1944
+ 1945 1
= 1946 237
imp 1947 89
all 1948
imp 1949 89
+ 242 1944
= 17 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1950 1956
imp 1957 89
imp 1958 89
imp 1943 1959
imp 1960 89
imp 1961 89
imp 319 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1936 1970
all 1971
all 1972
imp 1936 89
all 1974
imp 1975 89
all 1976
+ 251 112
= 1978 436
= 363 1191
imp 1980 89
all 1981
imp 1982 89
+ 1196 251
= 17 1984
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
imp 1983 1989
imp 1990 89
imp 1991 89
imp 1188 1992
imp 1993 89
imp 1994 89
imp 319 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
= 169 289
imp 2004 89
all 2005
imp 2006 89
imp 2007 359
all 2008
all 2009
s 302
* 2011 5
s 2012
= 400 2013
imp 2014 89
all 2015
imp 2016 89
* 1 2013
+ 2018 127
= 17 2019
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
imp 2017 2024
imp 2025 89
imp 2026 89
imp 2010 2027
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
= 127 0
imp 712 2039
* 59 302
= 2041 17
imp 2042 89
imp 464 2043
imp 2044 89
imp 2045 89
imp 789 2046
imp 2047 89
imp 2048 89
imp 755 2049
imp 2050 89
imp 2051 89
imp 720 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 718 2066
imp 2067 89
imp 2040 2068
imp 2069 89
imp 466 2070
imp 464 2071
imp 2038 2072
imp 2003 2073
imp 1979 2074
all 2075
all 2076
all 2077
all 2078
all 2079
all 2080
all 2081
= 7 0
imp 2083 89
all 2084
imp 2085 89
= 51 0
imp 2086 2087
+ 0 112
= 2089 127
= 169 697
imp 2091 89
all 2092
imp 2093 89
imp 2094 359
all 2095
all 2096
* 707 5
s 2098
= 363 2099
imp 2100 89
all 2101
imp 2102 89
* 1 2099
+ 2104 251
= 17 2105
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2103 2110
imp 2111 89
imp 2112 89
imp 2097 2113
imp 2114 89
imp 2115 89
imp 319 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
= 400 218
imp 2125 89
all 2126
imp 2127 89
+ 223 127
= 17 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 2128 2134
imp 2135 89
imp 2136 89
imp 1408 2137
imp 2138 89
imp 2139 89
imp 319 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
* 59 51
= 2149 17
imp 2150 89
imp 464 2151
imp 2152 89
imp 2153 89
imp 2148 2154
imp 2155 89
imp 2156 89
imp 2124 2157
imp 2158 89
imp 2159 89
imp 2090 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 97 2174
imp 2175 89
imp 2088 2176
imp 2177 89
all 2178
imp 180 2087
+ 127 112
= 2181 127
= 400 2099
imp 2183 89
all 2184
imp 2185 89
+ 2104 127
= 17 2187
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 2186 2192
imp 2193 89
imp 2194 89
imp 2097 2195
imp 2196 89
imp 2197 89
imp 319 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 2154
imp 2207 89
imp 2208 89
imp 2124 2209
imp 2210 89
imp 2211 89
imp 2182 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 92 2226
imp 2227 89
imp 2180 2228
imp 2229 89
all 2230
= 400 847
imp 2232 89
all 2233
imp 2234 89
+ 852 127
= 17 2236
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
imp 2235 2241
imp 2242 89
* 252 575
s 2244
= 169 2245
imp 2246 89
all 2247
imp 2248 89
* 1 2245
+ 2250 17
= 596 2251
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
imp 2249 2256
imp 2257 89
imp 2258 935
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 526
imp 2267 89
imp 2268 89
imp 271 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 864 2277
all 2278
imp 2279 89
imp 2243 2280
imp 2281 89
imp 2282 89
imp 231 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
* 845 697
s 2292
= 169 2293
imp 2294 89
all 2295
imp 2296 89
* 1 2293
+ 2298 17
= 289 2299
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
imp 2297 2304
imp 2305 89
= 867 306
imp 2307 89
all 2308
imp 2309 89
imp 2310 191
= 307 865
imp 2312 89
all 2313
imp 2314 89
+ 306 112
= 2316 865
= 169 306
imp 2318 89
all 2319
imp 2320 89
imp 2321 359
all 2322
all 2323
imp 2243 89
imp 2324 2325
imp 2326 89
imp 2327 89
imp 319 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 470
imp 2337 89
imp 2338 89
imp 911 2339
imp 2340 89
imp 2341 89
imp 2317 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2315 2356
imp 2357 89
imp 2311 2358
imp 2359 89
imp 2360 496
imp 2361 89
imp 2362 89
imp 2306 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 826
imp 2372 89
imp 2373 89
imp 2291 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
all 2380
s 1001
= 233 2382
imp 2383 89
all 2384
imp 2385 89
* 1 2382
+ 2387 112
= 17 2388
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
imp 2386 2393
imp 2394 89
= 7 845
imp 2396 89
all 2397
imp 2398 89
* 252 279
s 2400
= 169 2401
imp 2402 89
all 2403
imp 2404 89
* 1 2401
+ 2406 17
= 304 2407
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 2405 2412
imp 2413 89
imp 2414 935
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 526
imp 2423 89
imp 2424 89
imp 271 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2399 2433
all 2434
imp 2435 89
imp 2395 2436
imp 2437 89
imp 2438 89
imp 231 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 584 935
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 526
imp 2456 89
imp 2457 89
imp 271 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2399 2466
all 2467
imp 2468 89
imp 2395 2469
imp 2470 89
imp 2471 89
imp 231 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
* 252 596
s 2481
= 169 2482
imp 2483 89
all 2484
imp 2485 89
* 1 2482
+ 2487 17
= 364 2488
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 2486 2493
imp 2494 89
imp 2495 935
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 526
imp 2504 89
imp 2505 89
imp 271 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 864 2514
all 2515
imp 2516 89
imp 2243 2517
imp 2518 89
imp 2519 89
imp 231 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
* 845 289
s 2529
= 169 2530
imp 2531 89
all 2532
imp 2533 89
* 1 2530
+ 2535 17
= 272 2536
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 2534 2541
imp 2542 89
imp 2543 2363
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 826
imp 2552 89
imp 2553 89
imp 2528 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2480 2562
imp 256 2277
all 2564
imp 2565 89
imp 250 2566
imp 2567 89
imp 2568 89
imp 231 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
* 252 364
s 2578
= 169 2579
imp 2580 89
all 2581
imp 2582 89
v n17
* 1 2579
+ 2585 17
= 2584 2586
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2583 2591
imp 2592 89
imp 2593 935
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 526
imp 2602 89
imp 2603 89
imp 271 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 568 2612
all 2613
imp 2614 89
imp 563 2615
imp 2616 89
imp 2617 89
imp 231 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
* 437 272
s 2627
= 169 2628
imp 2629 89
all 2630
imp 2631 89
* 1 2628
+ 2633 17
= 279 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 2632 2639
imp 2640 89
= 867 436
imp 2642 89
all 2643
imp 2644 89
imp 2645 191
= 714 865
imp 2647 89
all 2648
imp 2649 89
= 719 865
imp 911 792
imp 2652 89
imp 2653 89
imp 2651 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2650 2668
imp 2669 89
imp 2646 2670
imp 2671 89
imp 2672 496
imp 2673 89
imp 2674 89
imp 2641 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 826
imp 2684 89
imp 2685 89
imp 2626 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2577 2694
all 2695
imp 2495 499
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2704 526
imp 2705 89
imp 2706 89
imp 271 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 256 2715
all 2716
imp 2717 89
imp 250 2718
imp 2719 89
imp 2720 89
imp 231 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
* 252 2584
s 2730
= 169 2731
imp 2732 89
all 2733
imp 2734 89
* 1 2731
+ 2736 17
= 320 2737
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 2735 2742
imp 2743 89
imp 2744 657
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 526
imp 2753 89
imp 2754 89
imp 271 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 568 2763
all 2764
imp 2765 89
imp 563 2766
imp 2767 89
imp 2768 89
imp 231 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
* 437 279
s 2778
= 169 2779
imp 2780 89
all 2781
imp 2782 89
* 1 2779
+ 2784 17
= 304 2785
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
imp 2783 2790
imp 2791 89
imp 2792 816
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 826
imp 2801 89
imp 2802 89
imp 2777 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2729 2811
all 2812
all 2813
= 2584 281
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 278 2819
imp 2820 89
imp 2821 499
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 526
imp 2830 89
imp 2831 89
imp 271 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 256 2840
all 2841
imp 2842 89
imp 250 2843
imp 2844 89
imp 2845 89
imp 231 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
v n19
= 2855 577
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 574 2860
imp 2861 89
imp 2862 657
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 526
imp 2871 89
imp 2872 89
imp 271 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 568 2881
all 2882
imp 2883 89
imp 563 2884
imp 2885 89
imp 2886 89
imp 231 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
= 575 699
imp 2896 89
all 2897
imp 2898 89
imp 2899 89
imp 696 2900
imp 2901 89
imp 2902 816
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 826
imp 2911 89
imp 2912 89
imp 2895 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2854 2921
all 2922
all 2923
all 2924
hyp
mp 843 2926 2926
spec 842 251 2927
spec 2925 127 2928
spec 2814 865 2929
spec 2696 306 2930
spec 2563 1 2931
mp 2447 2932 2926
+ 0 969
* 865 112
+ 2934 2935
s 866
* 2937 17
+ 2936 2938
= 5 2939
* 51 251
+ 0 2941
* 865 127
+ 2942 2943
* 2937 112
+ 2944 2945
= 17 2946
= 112 1
* 51 436
+ 0 2949
* 865 251
+ 2950 2951
* 2937 127
+ 2952 2953
= 13 2954
= 1 17
* 306 564
s 2957
= 363 2958
imp 2959 89
all 2960
imp 2961 89
* 1 2958
+ 2963 251
= 302 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 2962 2969
imp 2970 89
+ 437 1
* 51 564
s 2973
= 2972 2974
imp 2975 89
all 2976
imp 2977 89
* 1 2974
+ 2979 436
= 302 2980
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 2978 2985
imp 2986 89
imp 860 2517
imp 2988 89
imp 2989 89
imp 231 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
* 51 302
s 2999
= 708 3000
imp 3001 89
all 3002
imp 3003 89
* 1 3000
+ 3005 564
= 697 3006
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
imp 3004 3011
imp 3012 89
* 306 302
s 3014
= 2972 3015
imp 3016 89
all 3017
imp 3018 89
* 1 3015
+ 3020 436
= 697 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3019 3026
imp 3027 89
= 1 2952
imp 3028 3029
imp 3013 3030
imp 2998 3031
imp 864 2612
all 3033
imp 3034 89
imp 860 3035
imp 3036 89
imp 3037 89
imp 231 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
+ 2011 1
* 51 697
s 3048
= 3047 3049
imp 3050 89
all 3051
imp 3052 89
* 1 3049
+ 3054 302
= 289 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3053 3060
imp 3061 89
* 306 697
s 3063
= 169 3064
imp 3065 89
all 3066
imp 3067 89
* 1 3064
+ 3069 17
= 289 3070
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 3068 3075
imp 3076 89
+ 0 2973
+ 3078 1001
= 1 3079
imp 3077 3080
imp 3062 3081
imp 3046 3082
all 3083
imp 2744 935
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 526
imp 3093 89
imp 3094 89
imp 271 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 864 3103
all 3104
imp 3105 89
imp 860 3106
imp 3107 89
imp 3108 89
imp 231 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
* 51 289
s 3118
= 233 3119
imp 3120 89
all 3121
imp 3122 89
* 1 3119
+ 3124 112
= 272 3125
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
imp 3123 3130
imp 3131 89
* 306 289
s 3133
= 169 3134
imp 3135 89
all 3136
imp 3137 89
* 1 3134
+ 3139 17
= 272 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 3138 3145
imp 3146 89
imp 3147 1003
imp 3132 3148
imp 3117 3149
all 3150
all 3151
= 2855 281
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
imp 278 3157
imp 3158 89
imp 3159 935
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 526
imp 3168 89
imp 3169 89
imp 271 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 864 3178
all 3179
imp 3180 89
imp 860 3181
imp 3182 89
imp 3183 89
imp 231 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
= 279 976
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
imp 974 3197
imp 3198 89
= 279 991
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 989 3204
imp 3205 89
imp 3206 1003
imp 3199 3207
imp 3192 3208
all 3209
all 3210
all 3211
mp 1011 2926 2926
spec 1010 564 3213
spec 3212 436 3214
spec 3152 251 3215
spec 3084 127 3216
spec 3032 5 3217
mp 2291 3218 2926
mp 2987 3219 2926
mp 2971 3220 2926
refl 5
law 3222
subst 2956 5 2944 3221 3223
+ 2952 1
= 3225 2954
= 1 5
= 2937 0
imp 2310 3228
* 59 2937
= 3230 17
imp 3231 89
imp 464 3232
imp 3233 89
imp 3234 89
imp 2336 3235
imp 3236 89
imp 3237 89
imp 911 3238
imp 3239 89
imp 3240 89
imp 2317 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 2315 3255
imp 3256 89
imp 3229 3257
imp 3258 89
* 845 564
s 3260
= 400 3261
imp 3262 89
all 3263
imp 3264 89
* 1 3261
+ 3266 127
= 302 3267
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 3265 3272
imp 3273 89
= 112 59
imp 3275 89
imp 2360 3276
imp 3277 89
imp 3278 89
imp 2543 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
* 845 302
s 3288
= 363 3289
imp 3290 89
all 3291
imp 3292 89
* 1 3289
+ 3294 251
= 697 3295
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
imp 3293 3300
imp 3301 89
* 1 127
= 5 3303
imp 2360 3304
imp 3302 3305
imp 3287 3306
* 845 272
s 3308
= 169 3309
imp 3310 89
all 3311
imp 3312 89
* 1 3309
+ 3314 17
= 279 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 3313 3320
imp 3321 89
imp 2360 1014
imp 3323 89
imp 3324 89
imp 3322 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 2360 1134
imp 2306 3334
imp 3333 3335
all 3336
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
imp 3352 3325
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 2543 3334
imp 3360 3361
all 3362
all 3363
* 437 304
s 3365
= 169 3366
imp 3367 89
all 3368
imp 3369 89
* 1 3366
+ 3371 17
= 575 3372
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
imp 3370 3377
imp 3378 89
imp 2672 1014
imp 3380 89
imp 3381 89
imp 3379 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
* 234 272
s 3391
= 169 3392
imp 3393 89
all 3394
imp 3395 89
* 1 3392
+ 3397 17
= 279 3398
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 3396 3403
imp 3404 89
= 867 127
imp 3406 89
all 3407
imp 3408 89
imp 3409 191
= 128 865
imp 3411 89
all 3412
imp 3413 89
= 1050 865
imp 911 1112
imp 3416 89
imp 3417 89
imp 3415 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3414 3432
imp 3433 89
imp 3410 3434
imp 3435 89
imp 3436 1134
imp 3405 3437
imp 3390 3438
all 3439
all 3440
all 3441
* 437 575
s 3443
= 169 3444
imp 3445 89
all 3446
imp 3447 89
* 1 3444
+ 3449 17
= 596 3450
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
imp 3448 3455
imp 3456 89
imp 3457 1017
imp 3458 89
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
* 234 279
s 3466
= 169 3467
imp 3468 89
all 3469
imp 3470 89
* 1 3467
+ 3472 17
= 304 3473
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 3471 3478
imp 3479 89
imp 3480 1135
imp 3465 3481
all 3482
all 3483
all 3484
all 3485
= 364 699
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 696 3491
imp 3492 89
imp 3493 1017
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
= 575 1033
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 1031 3506
imp 3507 89
imp 3508 1135
imp 3501 3509
all 3510
all 3511
all 3512
all 3513
all 3514
mp 1144 2926 2926
spec 1143 564 3516
spec 3515 436 3517
spec 3486 865 3518
spec 3442 306 3519
spec 3364 1 3520
spec 3337 112 3521
spec 3307 2937 3522
mp 2371 3523 2926
mp 3274 3524 2926
+ 845 845
= 3526 1
+ 51 51
+ 51 3528
+ 51 3529
+ 51 3530
+ 51 3531
= 1 2937
= 2937 1
+ 3531 51
= 3535 1
+ 3530 51
+ 51 3537
= 3538 216
= 3537 1
+ 3529 51
+ 51 3541
= 3542 216
= 3541 1
+ 3528 51
+ 51 3545
= 3546 216
+ 3528 1
+ 51 216
= 3548 3549
+ 51 5
+ 3551 1
+ 51 8
= 3552 3553
all 3554
spec 23 51 2926
spec 3555 51 3556
spec 3550 51 3557
refl 3546
law 3559
subst 3547 3545 3529 3558 3560
+ 3529 1
+ 51 3548
= 3562 3563
spec 3555 3528 3556
spec 3564 51 3565
subst 3544 3546 3530 3561 3566
refl 3542
law 3568
subst 3543 3541 3530 3567 3569
+ 3530 1
+ 51 3562
= 3571 3572
spec 3555 3529 3556
spec 3573 51 3574
subst 3540 3542 3531 3570 3575
refl 3538
law 3577
subst 3539 3537 3531 3576 3578
+ 3531 1
+ 51 3571
= 3580 3581
spec 3555 3530 3556
spec 3582 51 3583
subst 3536 3538 3532 3579 3584
s 3531
= 1 3535
+ 3531 0
s 3588
= 3589 193
add0 3531
law 3591
refl 3589
law 3593
subst 3590 3588 3531 3592 3594
addS 3531 0
law 3596
subst 3536 3589 3586 3595 3597
refl 3535
law 3599
subst 3587 3535 3586 3598 3600
= 2937 193
= 866 1
s 3530
= 1 3537
+ 3530 0
s 3606
= 3607 193
add0 3530
law 3609
refl 3607
law 3611
subst 3608 3606 3530 3610 3612
addS 3530 0
law 3614
subst 3540 3607 3604 3613 3615
refl 3537
law 3617
subst 3605 3537 3604 3616 3618
= 866 193
= 865 1
s 3529
= 1 3541
+ 3529 0
s 3624
= 3625 193
add0 3529
law 3627
refl 3625
law 3629
subst 3626 3624 3529 3628 3630
addS 3529 0
law 3632
subst 3544 3625 3622 3631 3633
refl 3541
law 3635
subst 3623 3541 3622 3634 3636
= 865 193
= 845 1
s 3528
= 1 3545
= 3545 1
+ 3528 0
s 3643
= 3644 193
add0 3528
law 3646
refl 3644
law 3648
subst 3645 3643 3528 3647 3649
addS 3528 0
law 3651
subst 3642 3644 3640 3650 3652
refl 3545
law 3654
subst 3641 3545 3640 3653 3655
= 845 193
= 1 3528
= 3528 1
+ 51 0
s 3660
= 3661 193
add0 51
law 3663
refl 3661
law 3665
subst 3662 3660 51 3664 3666
addS 51 0
law 3668
subst 3659 3661 306 3667 3669
refl 3528
law 3671
subst 3658 3528 306 3670 3672
refl 845
law 3674
subst 3657 306 3528 3673 3675
subst 3639 3640 3545 3656 3676
subst 3639 3545 3529 3558 3677
refl 865
law 3679
subst 3638 845 3529 3678 3680
subst 3621 3622 3541 3637 3681
subst 3621 3541 3530 3567 3682
refl 866
law 3684
subst 3620 865 3530 3683 3685
subst 3603 3604 3537 3619 3686
subst 3603 3537 3531 3576 3687
refl 2937
law 3689
subst 3602 866 3531 3688 3690
subst 3534 3586 3535 3601 3691
subst 3534 3535 3532 3585 3692
subst 3533 2937 3532 3693 3690
+ 3529 3529
= 3695 1
+ 3528 3529
+ 51 3697
= 3698 216
spec 3550 3529 3557
refl 3698
law 3701
subst 3699 3697 3531 3700 3702
spec 3564 3529 3565
subst 3696 3698 3532 3703 3704
+ 3529 845
= 3706 3562
refl 3706
law 3708
subst 3707 845 3529 3678 3709
+ 1 845
= 3526 3711
refl 3526
law 3713
subst 3712 845 3529 3678 3714
subst 3527 3706 3695 3710 3715
subst 3527 3695 3532 3705 3716
subst 3527 3532 2937 3694 3717
+ 865 1
= 3719 306
imp 3720 89
all 3721
imp 3722 89
= 845 0
imp 3723 3724
= 307 845
imp 3726 89
all 3727
imp 3728 89
= 2316 845
= 169 845
imp 3731 89
all 3732
imp 3733 89
imp 3734 359
all 3735
all 3736
= 363 2382
imp 3738 89
all 3739
imp 3740 89
+ 2387 251
= 17 3742
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
imp 3741 3747
imp 3748 89
imp 3749 89
imp 3737 3750
imp 3751 89
imp 3752 89
imp 319 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
* 59 845
= 3762 17
imp 3763 89
imp 464 3764
imp 3765 89
imp 3766 89
imp 2336 3767
imp 3768 89
imp 3769 89
imp 3761 3770
imp 3771 89
imp 3772 89
imp 3730 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3729 3787
imp 3788 89
imp 3725 3789
imp 3790 89
= 3719 51
imp 3792 89
all 3793
imp 3794 89
imp 3795 3724
= 216 845
imp 3797 89
all 3798
imp 3799 89
+ 51 112
= 3801 845
= 169 51
imp 3803 89
all 3804
imp 3805 89
imp 3806 359
all 3807
all 3808
* 306 5
s 3810
= 400 3811
imp 3812 89
all 3813
imp 3814 89
* 1 3811
+ 3816 127
= 17 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 3815 3822
imp 3823 89
imp 3824 89
imp 3809 3825
imp 3826 89
imp 3827 89
imp 319 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 3767
imp 3837 89
imp 3838 89
imp 3761 3839
imp 3840 89
imp 3841 89
imp 3802 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3800 3856
imp 3857 89
imp 3796 3858
imp 3859 89
imp 3723 191
imp 3761 2339
imp 3862 89
imp 3863 89
imp 3730 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3729 3878
imp 3879 89
imp 3861 3880
imp 3881 89
+ 845 1
= 3883 0
imp 2310 3884
+ 845 127
* 59 3886
= 3887 17
imp 3888 89
imp 464 3889
imp 3890 89
imp 3891 89
imp 2336 3892
imp 3893 89
imp 3894 89
imp 911 3895
imp 3896 89
imp 3897 89
imp 2317 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 2315 3912
imp 3913 89
imp 3885 3914
imp 3915 89
imp 3882 3916
imp 3860 3917
imp 3795 1150
imp 3836 1222
imp 3920 89
imp 3921 89
imp 3761 3922
imp 3923 89
imp 3924 89
imp 3802 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3800 3939
imp 3940 89
imp 3919 3941
imp 3942 89
imp 2310 1322
imp 2336 1370
imp 3945 89
imp 3946 89
imp 911 3947
imp 3948 89
imp 3949 89
imp 2317 3950
imp 3951 89
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
all 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 2315 3964
imp 3965 89
imp 3944 3966
imp 3967 89
imp 3882 3968
imp 3943 3969
all 3970
= 3719 112
imp 3972 89
all 3973
imp 3974 89
imp 3975 1150
= 113 845
imp 3977 89
all 3978
imp 3979 89
= 1156 845
imp 3761 1225
imp 3982 89
imp 3983 89
imp 3981 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3980 3998
imp 3999 89
imp 3976 4000
imp 4001 89
= 3719 232
imp 4003 89
all 4004
imp 4005 89
imp 4006 191
= 233 845
imp 4008 89
all 4009
imp 4010 89
= 1256 845
imp 3761 1295
imp 4013 89
imp 4014 89
imp 4012 4015
imp 4016 89
imp 4017 89
all 4018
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
imp 4011 4029
imp 4030 89
imp 4007 4031
imp 4032 89
= 867 232
imp 4034 89
all 4035
imp 4036 89
imp 4037 1322
= 233 865
imp 4039 89
all 4040
imp 4041 89
= 1256 865
imp 911 1373
imp 4044 89
imp 4045 89
imp 4043 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4042 4060
imp 4061 89
imp 4038 4062
imp 4063 89
imp 4033 4064
imp 4002 4065
all 4066
all 4067
mp 1400 2926 2926
spec 1399 845 4069
spec 4068 51 4070
spec 3971 845 4071
spec 3918 845 4072
imp 3795 191
imp 3836 470
imp 4075 89
imp 4076 89
imp 3761 4077
imp 4078 89
imp 4079 89
imp 3802 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 3800 4094
imp 4095 89
imp 4074 4096
imp 4097 89
+ 51 306
= 4099 1
= 1 845
subst 4101 845 3529 3678 3675
= 4099 216
refl 4099
law 4104
subst 4103 306 3528 3673 4105
subst 4100 3529 845 4102 4106
= 3883 51
imp 4108 89
all 4109
imp 4110 89
= 306 0
imp 4111 4112
= 216 306
imp 4114 89
all 4115
imp 4116 89
= 3801 306
= 363 847
imp 4119 89
all 4120
imp 4121 89
+ 852 251
= 17 4123
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
imp 4122 4128
imp 4129 89
imp 4130 89
imp 2324 4131
imp 4132 89
imp 4133 89
imp 319 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
* 59 306
= 4143 17
imp 4144 89
imp 464 4145
imp 4146 89
imp 4147 89
imp 3836 4148
imp 4149 89
imp 4150 89
imp 4142 4151
imp 4152 89
imp 4153 89
imp 4118 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4117 4168
imp 4169 89
imp 4113 4170
imp 4171 89
imp 3884 89
all 4173
imp 4174 89
imp 4175 2087
= 2 306
imp 4177 89
all 4178
imp 4179 89
= 2089 306
imp 4142 2157
imp 4182 89
imp 4183 89
imp 4181 4184
imp 4185 89
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4180 4198
imp 4199 89
imp 4176 4200
imp 4201 89
imp 4111 191
imp 4142 4077
imp 4204 89
imp 4205 89
imp 4118 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4117 4220
imp 4221 89
imp 4203 4222
imp 4223 89
= 216 0
imp 3795 4225
+ 51 127
* 59 4227
= 4228 17
imp 4229 89
imp 464 4230
imp 4231 89
imp 4232 89
imp 3836 4233
imp 4234 89
imp 4235 89
imp 3761 4236
imp 4237 89
imp 4238 89
imp 3802 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 3800 4253
imp 4254 89
imp 4226 4255
imp 4256 89
imp 4224 4257
imp 4202 4258
imp 4175 1150
imp 2148 1222
imp 4261 89
imp 4262 89
imp 4142 4263
imp 4264 89
imp 4265 89
imp 4181 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4180 4280
imp 4281 89
imp 4260 4282
imp 4283 89
imp 3795 1322
imp 3836 1370
imp 4286 89
imp 4287 89
imp 3761 4288
imp 4289 89
imp 4290 89
imp 3802 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 3800 4305
imp 4306 89
imp 4285 4307
imp 4308 89
imp 4224 4309
imp 4284 4310
all 4311
= 3883 112
imp 4313 89
all 4314
imp 4315 89
imp 4316 1150
= 113 306
imp 4318 89
all 4319
imp 4320 89
= 1156 306
imp 4142 1225
imp 4323 89
imp 4324 89
imp 4322 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4321 4339
imp 4340 89
imp 4317 4341
imp 4342 89
= 3883 232
imp 4344 89
all 4345
imp 4346 89
imp 4347 191
= 233 306
imp 4349 89
all 4350
imp 4351 89
= 1256 306
imp 4142 1295
imp 4354 89
imp 4355 89
imp 4353 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4352 4370
imp 4371 89
imp 4348 4372
imp 4373 89
imp 4006 1322
imp 3761 1373
imp 4376 89
imp 4377 89
imp 4012 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4011 4392
imp 4393 89
imp 4375 4394
imp 4395 89
imp 4374 4396
imp 4343 4397
all 4398
all 4399
spec 1399 306 4069
spec 4400 0 4401
spec 4312 51 4402
spec 4259 306 4403
spec 2178 306 2926
mp 4202 4404 4405
= 1 306
refl 306
law 4408
subst 4407 306 3528 3673 4409
= 307 51
imp 4411 89
all 4412
imp 4413 89
imp 4414 2087
= 216 51
imp 4416 89
all 4417
imp 4418 89
= 3801 51
= 363 3811
imp 4421 89
all 4422
imp 4423 89
+ 3816 251
= 17 4425
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
imp 4424 4430
imp 4431 89
imp 4432 89
imp 3809 4433
imp 4434 89
imp 4435 89
imp 319 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 3836 2154
imp 4445 89
imp 4446 89
imp 4444 4447
imp 4448 89
imp 4449 89
imp 4420 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4419 4464
imp 4465 89
imp 4415 4466
imp 4467 89
= 307 0
imp 4469 89
all 4470
imp 4471 89
imp 4472 2087
= 2 51
imp 4474 89
all 4475
imp 4476 89
= 2089 51
imp 4444 2157
imp 4479 89
imp 4480 89
imp 4478 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4477 4495
imp 4496 89
imp 4473 4497
imp 4498 89
imp 4414 191
imp 4444 4077
imp 4501 89
imp 4502 89
imp 4420 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4419 4517
imp 4518 89
imp 4500 4519
imp 4520 89
imp 4111 4225
imp 4142 4236
imp 4523 89
imp 4524 89
imp 4118 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4117 4539
imp 4540 89
imp 4522 4541
imp 4542 89
imp 4521 4543
imp 4499 4544
imp 4472 1150
imp 4444 4263
imp 4547 89
imp 4548 89
imp 4478 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4477 4563
imp 4564 89
imp 4546 4565
imp 4566 89
imp 4111 1322
imp 4142 4288
imp 4569 89
imp 4570 89
imp 4118 4571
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
imp 4117 4585
imp 4586 89
imp 4568 4587
imp 4588 89
imp 4521 4589
imp 4567 4590
all 4591
= 307 112
imp 4593 89
all 4594
imp 4595 89
imp 4596 1150
= 113 51
imp 4598 89
all 4599
imp 4600 89
= 1156 51
imp 4444 1225
imp 4603 89
imp 4604 89
imp 4602 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4601 4619
imp 4620 89
imp 4597 4621
imp 4622 89
= 307 232
imp 4624 89
all 4625
imp 4626 89
imp 4627 191
= 233 51
imp 4629 89
all 4630
imp 4631 89
= 1256 51
imp 4444 1295
imp 4634 89
imp 4635 89
imp 4633 4636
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
imp 4647 89
all 4648
imp 4649 89
imp 4632 4650
imp 4651 89
imp 4628 4652
imp 4653 89
imp 4347 1322
imp 4142 1373
imp 4656 89
imp 4657 89
imp 4353 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4352 4672
imp 4673 89
imp 4655 4674
imp 4675 89
imp 4654 4676
imp 4623 4677
all 4678
all 4679
spec 1399 51 4069
spec 4680 0 4681
spec 4592 51 4682
spec 4545 51 4683
spec 2178 51 2926
mp 4499 4684 4685
spec 2230 51 2926
mp 4468 4686 4687
subst 4224 3528 306 4410 4688
mp 4172 4406 4689
subst 4098 4099 845 4107 4690
mp 3860 4073 4691
+ 306 51
= 4693 1
+ 1 51
= 4693 4695
refl 4693
law 4697
subst 4696 306 3528 3673 4698
subst 4694 3545 3529 3558 4699
subst 4694 3529 845 4102 4700
= 3883 306
imp 4702 89
all 4703
imp 4704 89
imp 4705 2087
= 307 306
imp 4707 89
all 4708
imp 4709 89
= 2316 306
imp 2336 2154
imp 4712 89
imp 4713 89
imp 4142 4714
imp 4715 89
imp 4716 89
imp 4711 4717
imp 4718 89
imp 4719 89
all 4720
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
imp 4710 4731
imp 4732 89
imp 4706 4733
imp 4734 89
imp 4705 191
imp 4142 2339
imp 4737 89
imp 4738 89
imp 4711 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4710 4753
imp 4754 89
imp 4736 4755
imp 4756 89
imp 3723 4469
+ 306 127
* 59 4759
= 4760 17
imp 4761 89
imp 464 4762
imp 4763 89
imp 4764 89
imp 2336 4765
imp 4766 89
imp 4767 89
imp 3761 4768
imp 4769 89
imp 4770 89
imp 3730 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 3729 4785
imp 4786 89
imp 4758 4787
imp 4788 89
imp 4757 4789
imp 4172 4790
imp 4111 1150
imp 4142 3922
imp 4793 89
imp 4794 89
imp 4118 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4117 4809
imp 4810 89
imp 4792 4811
imp 4812 89
imp 3723 1322
imp 3761 3947
imp 4815 89
imp 4816 89
imp 3730 4817
imp 4818 89
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 3729 4831
imp 4832 89
imp 4814 4833
imp 4834 89
imp 4757 4835
imp 4813 4836
all 4837
spec 4400 51 4401
spec 4838 306 4839
spec 4791 51 4840
mp 4172 4841 4689
spec 2230 306 2926
mp 4735 4842 4843
subst 3882 4693 845 4701 4844
mp 3791 4692 4845
subst 2360 3526 2937 3718 4846
mp 3259 3525 4847
refl 1
law 4849
subst 3227 1 2945 4848 4850
refl 2946
law 4852
subst 3226 2945 1 4851 4853
subst 2955 2944 5 3224 4854
subst 2948 8 2946 4855 2926
intro 4856
mp 825 2926 2926
intro 4858
intro 4859
mp 2372 2926 4860
intro 4861
dne 4862
mp 825 4857 4863
intro 4864
mp 2371 2926 2926
intro 4866
intro 4867
mp 2372 2926 4868
intro 4869
dne 4870
mp 2371 4865 4871
intro 4872
mp 2373 2926 2926
intro 4874
intro 4875
mp 2375 2926 4876
intro 4877
dne 4878
mp 2373 4873 4879
intro 4880
mp 2291 2926 2926
intro 4882
intro 4883
mp 2375 2926 4884
intro 4885
dne 4886
mp 2291 4881 4887
intro 4888
mp 2376 4889 2926
mp 2947 2926 4890
intro 4891
gen 4892
mp 2378 2926 4893
intro 4894
dne 4895
mp 2940 2926 4896
intro 4897
gen 4898
mp 2381 2933 4899
intro 4900
dne 4901
intro 4902
intro 4903
intro 4904
intro 4905
gen 4906
gen 4907
gen 4908
gen 4909
gen 4910
gen 4911
intro 4912
intro 4913
intro 4914
intro 4915
intro 4916
spec 1976 1 2926
= 169 17
imp 4919 89
all 4920
imp 4921 89
imp 4922 2087
= 25 17
imp 4924 89
all 4925
imp 4926 89
= 1978 251
= 363 2013
imp 4929 89
all 4930
imp 4931 89
+ 2018 251
= 17 4933
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
imp 4932 4938
imp 4939 89
imp 4940 89
imp 2010 4941
imp 4942 89
imp 4943 89
imp 319 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 2038 2154
imp 4953 89
imp 4954 89
imp 4952 4955
imp 4956 89
imp 4957 89
imp 4928 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4927 4972
imp 4973 89
imp 4923 4974
imp 4975 89
* 52 51
= 4977 1
+ 5 0
= 4979 5
+ 17 0
= 4981 17
= 169 564
imp 4983 89
all 4984
imp 4985 89
imp 4986 359
all 4987
all 4988
* 252 5
s 4990
= 400 4991
imp 4992 89
all 4993
imp 4994 89
* 1 4991
+ 4996 127
= 17 4997
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
imp 4995 5002
imp 5003 89
imp 5004 89
imp 4989 5005
imp 5006 89
imp 5007 89
imp 319 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
= 233 218
imp 5017 89
all 5018
imp 5019 89
+ 223 112
= 17 5021
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
imp 5020 5026
imp 5027 89
imp 5028 89
imp 1408 5029
imp 5030 89
imp 5031 89
imp 319 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
= 2149 5
= 233 112
imp 5042 89
all 5043
imp 5044 89
imp 5045 2087
= 113 112
imp 5047 89
all 5048
imp 5049 89
= 1156 436
imp 1216 2154
imp 5052 89
imp 5053 89
imp 2003 5054
imp 5055 89
imp 5056 89
imp 5051 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5050 5071
imp 5072 89
imp 5046 5073
imp 5074 89
imp 5041 5075
imp 5040 5076
imp 5016 5077
imp 5016 5078
imp 4982 5079
+ 112 0
= 5081 112
= 363 439
imp 5083 89
all 5084
imp 5085 89
+ 444 251
= 17 5087
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
imp 5086 5092
imp 5093 89
imp 5094 89
imp 435 5095
imp 5096 89
imp 5097 89
imp 319 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
imp 563 89
imp 435 5107
imp 5108 89
imp 5109 89
imp 319 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
= 400 127
imp 5119 89
all 5120
imp 5121 89
imp 5122 2087
= 128 127
imp 5124 89
all 5125
imp 5126 89
= 1050 564
imp 1109 2154
imp 5129 89
imp 5130 89
imp 1181 5131
imp 5132 89
imp 5133 89
imp 5128 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5127 5148
imp 5149 89
imp 5123 5150
imp 5151 89
imp 2150 5152
imp 5040 5153
imp 5118 5154
imp 5106 5155
imp 5082 5156
all 5157
+ 127 0
= 5159 127
= 363 251
imp 5161 89
all 5162
imp 5163 89
imp 5164 2087
= 297 251
imp 5166 89
all 5167
imp 5168 89
= 303 302
imp 428 2154
imp 5171 89
imp 5172 89
imp 1075 5173
imp 5174 89
imp 5175 89
imp 5170 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5169 5190
imp 5191 89
imp 5165 5192
imp 5193 89
imp 2150 5194
imp 5040 5195
imp 2206 5196
imp 2124 5197
imp 5160 5198
all 5199
all 5200
= 2972 436
imp 5202 89
all 5203
imp 5204 89
imp 5205 2087
= 714 436
imp 5207 89
all 5208
imp 5209 89
= 719 697
= 363 764
imp 5212 89
all 5213
imp 5214 89
+ 769 251
= 17 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 5215 5221
imp 5222 89
imp 5223 89
imp 762 5224
imp 5225 89
imp 5226 89
imp 319 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 789 2154
imp 5236 89
imp 5237 89
imp 5235 5238
imp 5239 89
imp 5240 89
imp 5211 5241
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
imp 5252 89
all 5253
imp 5254 89
imp 5210 5255
imp 5256 89
imp 5206 5257
imp 5258 89
imp 2150 5259
imp 464 5260
imp 2038 5261
imp 4952 5262
imp 4928 5263
all 5264
all 5265
all 5266
= 708 564
imp 5268 89
all 5269
imp 5270 89
imp 5271 2039
+ 564 1
= 5273 564
imp 5274 89
all 5275
imp 5276 89
+ 289 112
= 5278 289
= 400 730
imp 5280 89
all 5281
imp 5282 89
+ 735 127
= 17 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5283 5289
imp 5290 89
imp 5291 89
imp 727 5292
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
imp 5303 2046
imp 5304 89
imp 5305 89
imp 755 5306
imp 5307 89
imp 5308 89
imp 5279 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5277 5323
imp 5324 89
imp 5272 5325
imp 5326 89
imp 466 5327
imp 464 5328
imp 1216 5329
imp 2003 5330
imp 5051 5331
all 5332
all 5333
all 5334
all 5335
= 1978 564
= 3047 436
imp 5338 89
all 5339
imp 5340 89
imp 5341 2039
= 714 302
imp 5343 89
all 5344
imp 5345 89
= 719 272
= 169 364
imp 5348 89
all 5349
imp 5350 89
imp 5351 359
all 5352
all 5353
s 575
* 5355 5
s 5356
= 363 5357
imp 5358 89
all 5359
imp 5360 89
* 1 5357
+ 5362 251
= 17 5363
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 5361 5368
imp 5369 89
imp 5370 89
imp 5354 5371
imp 5372 89
imp 5373 89
imp 319 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5382 2049
imp 5383 89
imp 5384 89
imp 5347 5385
imp 5386 89
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5346 5399
imp 5400 89
imp 5342 5401
imp 5402 89
imp 466 5403
imp 464 5404
imp 2038 5405
imp 1181 5406
imp 5337 5407
all 5408
all 5409
all 5410
all 5411
all 5412
spec 2081 5 2926
spec 5413 5 5414
spec 5336 51 5415
spec 5267 0 5416
spec 5201 1 5417
spec 5158 1 5418
spec 5080 51 5419
add0 5
law 5421
mp 4980 5420 5422
mp 1936 5423 2926
mp 1936 5424 2926
mp 1420 5425 2926
* 5 51
* 5427 51
= 5428 1
spec 53 1 2926
= 5428 52
refl 4977
law 5432
subst 5431 52 1 5430 5433
subst 5429 52 1 5430 5434
mp 4978 5426 5435
mp 4976 2926 5436
intro 5437
gen 5438
mp 1975 4918 5439
intro 5440
dne 5441
gen 5442
mp 2231 4917 5443
intro 5444
imp 1405 2087
= 2 17
imp 5447 89
all 5448
imp 5449 89
= 2089 251
imp 4952 2157
imp 5452 89
imp 5453 89
imp 5451 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5450 5468
imp 5469 89
imp 5446 5470
imp 5471 89
* 55 51
= 5473 1
+ 0 5
= 5475 5
+ 0 17
= 5477 17
= 233 4991
imp 5479 89
all 5480
imp 5481 89
+ 4996 112
= 17 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 5482 5488
imp 5489 89
imp 5490 89
imp 4989 5491
imp 5492 89
imp 5493 89
imp 319 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
= 5473 5
= 233 0
imp 5504 89
all 5505
imp 5506 89
imp 5507 2087
= 2 112
imp 5509 89
all 5510
imp 5511 89
= 2089 436
imp 2003 2157
imp 5514 89
imp 5515 89
imp 5513 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
all 5528
imp 5529 89
imp 5512 5530
imp 5531 89
imp 5508 5532
imp 5533 89
imp 5503 5534
imp 5502 5535
imp 1420 5536
imp 5016 5537
imp 5478 5538
= 2089 112
= 400 0
imp 5541 89
all 5542
imp 5543 89
imp 5544 2087
= 2 127
imp 5546 89
all 5547
imp 5548 89
= 2089 564
imp 1181 2157
imp 5551 89
imp 5552 89
imp 5550 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5549 5567
imp 5568 89
imp 5545 5569
imp 5570 89
imp 2150 5571
imp 464 5572
imp 2148 5573
imp 5106 5574
imp 5540 5575
all 5576
+ 0 127
= 5578 127
= 233 2099
imp 5580 89
all 5581
imp 5582 89
+ 2104 112
= 17 5584
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 5583 5589
imp 5590 89
imp 5591 89
imp 2097 5592
imp 5593 89
imp 5594 89
imp 319 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
= 363 0
imp 5604 89
all 5605
imp 5606 89
imp 5607 2087
= 2 251
imp 5609 89
all 5610
imp 5611 89
= 2089 302
imp 1075 2157
imp 5614 89
imp 5615 89
imp 5613 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5612 5630
imp 5631 89
imp 5608 5632
imp 5633 89
imp 2150 5634
imp 5603 5635
imp 2148 5636
imp 2124 5637
imp 5579 5638
all 5639
all 5640
= 2972 0
imp 5642 89
all 5643
imp 5644 89
imp 5645 2087
= 2 436
imp 5647 89
all 5648
imp 5649 89
= 2089 697
imp 5235 2157
imp 5652 89
imp 5653 89
imp 5651 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 5650 5668
imp 5669 89
imp 5646 5670
imp 5671 89
imp 2150 5672
imp 464 5673
imp 2148 5674
imp 4952 5675
imp 5451 5676
all 5677
all 5678
all 5679
= 708 0
imp 5681 89
all 5682
imp 5683 89
imp 5684 2039
= 2 564
imp 5686 89
all 5687
imp 5688 89
= 2089 289
imp 2148 2046
imp 5691 89
imp 5692 89
imp 755 5693
imp 5694 89
imp 5695 89
imp 5690 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
all 5708
imp 5709 89
imp 5689 5710
imp 5711 89
imp 5685 5712
imp 5713 89
imp 466 5714
imp 464 5715
imp 2148 5716
imp 2003 5717
imp 5513 5718
all 5719
all 5720
all 5721
all 5722
spec 5413 0 5414
spec 5723 51 5724
spec 5680 5 5725
spec 5641 1 5726
spec 5577 51 5727
spec 5539 1 5728
spec 3 5 2926
mp 5476 5729 5730
mp 1936 5731 2926
mp 1420 5732 2926
mp 1936 5733 2926
* 217 51
= 5735 1
= 5735 52
spec 56 1 2926
refl 5473
law 5739
subst 5737 55 1 5738 5740
subst 5736 52 1 5430 5741
mp 5474 5734 5742
mp 5472 2926 5743
intro 5744
gen 5745
mp 1975 4918 5746
intro 5747
dne 5748
gen 5749
mp 2179 5445 5750
intro 5751
spec 181 436 2926
= 3047 564
imp 5754 89
all 5755
imp 5756 89
= 5273 5
imp 5758 89
all 5759
imp 5760 89
= 3047 5
imp 5762 89
all 5763
imp 5764 89
imp 5761 5765
imp 5757 5766
+ 1189 1
= 5768 17
imp 5769 89
all 5770
imp 5771 89
= 5768 5
imp 5773 89
all 5774
imp 5775 89
imp 108 5776
imp 5772 5777
all 5778
spec 125 437 2926
spec 5779 251 5780
spec 5767 436 5781
mp 712 5782 2926
spec 716 112 2926
mp 1979 5784 2926
intro 5785
mp 718 5783 5786
mp 5271 5753 5787
intro 5788
dne 5789
intro 5790
mp 2040 2926 5791
+ 302 436
= 5793 697
= 233 1191
imp 5795 89
all 5796
imp 5797 89
+ 1196 112
= 17 5799
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
imp 5798 5804
imp 5805 89
imp 5806 89
imp 1188 5807
imp 5808 89
imp 5809 89
imp 319 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
* 59 564
= 5819 17
imp 5820 89
imp 5818 5821
imp 5822 89
imp 5823 89
imp 428 5824
imp 5825 89
imp 5826 89
imp 5235 5827
imp 5828 89
imp 5829 89
imp 5794 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
spec 2064 112 2926
+ 564 251
= 5843 302
= 708 403
imp 5845 89
all 5846
imp 5847 89
+ 408 564
= 17 5849
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 5848 5854
imp 5855 89
imp 5856 89
imp 399 5857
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
= 233 2013
imp 5869 89
all 5870
imp 5871 89
+ 2018 112
= 17 5873
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
imp 5872 5878
imp 5879 89
imp 5880 89
imp 2010 5881
imp 5882 89
imp 5883 89
imp 319 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
* 59 436
= 5893 127
imp 5894 89
imp 5892 5895
imp 5896 89
imp 5897 89
imp 1109 5898
imp 5899 89
imp 5900 89
imp 5868 5901
imp 5902 89
imp 5903 89
imp 5844 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
spec 5839 17 2926
+ 436 127
= 5914 564
= 2972 1084
imp 5916 89
all 5917
imp 5918 89
+ 1089 436
= 17 5920
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
imp 5919 5925
imp 5926 89
imp 5927 89
imp 1082 5928
imp 5929 89
imp 5930 89
imp 319 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
* 70 251
= 5940 112
imp 5941 89
imp 5603 5942
imp 5943 89
imp 5944 89
imp 2003 5945
imp 5946 89
imp 5947 89
imp 5939 5948
imp 5949 89
imp 5950 89
imp 5915 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
spec 5910 5 2926
imp 2038 470
imp 5958 89
imp 5959 89
imp 2003 5960
imp 5961 89
imp 5962 89
imp 1979 5963
imp 5964 89
spec 5954 1 2926
mp 1979 2926 2926
mp 2003 2926 2926
mp 2038 2926 2926
mp 464 2926 2926
mp 466 5970 2926
intro 5971
mp 469 5969 5972
intro 5973
mp 5959 5968 5974
intro 5975
mp 5962 5967 5976
intro 5977
mp 5965 5966 5978
intro 5979
mp 5956 5957 5980
intro 5981
mp 5912 5913 5982
intro 5983
mp 5841 5842 5984
intro 5985
intro 5986
mp 2067 5792 5987
intro 5988
intro 5989
intro 5990
intro 5991
intro 5992
intro 5993
gen 5994
gen 5995
gen 5996
gen 5997
gen 5998
gen 5999
gen 6000
mp 2082 5752 6001
intro 6002
imp 250 89
imp 1943 6004
imp 6005 89
imp 6006 89
imp 319 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 1976 6018
all 6019
imp 5040 89
all 6021
imp 6022 89
ind 1976
spec 6021 51 2926
mp 1420 6025 2926
intro 6026
mp 6023 6024 6027
= 169 707
imp 6029 89
all 6030
imp 6031 89
imp 6032 359
all 6033
all 6034
s 252
* 6036 5
s 6037
= 233 6038
imp 6039 89
all 6040
imp 6041 89
* 1 6038
+ 6043 112
= 17 6044
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
imp 6042 6049
imp 6050 89
imp 6051 89
imp 6035 6052
imp 6053 89
imp 6054 89
imp 319 6055
imp 6056 89
imp 6057 89
all 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
spec 6064 58 2926
* 252 112
s 6068
+ 6069 1
= 6070 6038
imp 6071 89
all 6072
imp 6073 89
+ 6043 6068
= 17 6075
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 6074 6080
imp 6081 89
imp 6082 89
imp 6035 6083
imp 6084 89
imp 6085 89
imp 319 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 5502 6094
spec 1972 5 2926
spec 6095 1 6096
mp 1936 6097 2926
mp 1970 6067 6098
intro 6099
mp 6066 2926 6100
intro 6101
gen 6102
mp 1975 2926 6103
intro 6104
dne 6105
intro 6106
gen 6107
mp 6020 6028 6108
mp 1977 6003 6109
intro 6110
* 252 127
s 6112
+ 6113 1
= 6114 6038
imp 6115 89
all 6116
imp 6117 89
+ 6043 6112
= 17 6119
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
imp 6118 6124
imp 6125 89
imp 6126 89
imp 6035 6127
imp 6128 89
imp 6129 89
imp 319 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
= 169 2011
imp 6139 89
all 6140
imp 6141 89
imp 6142 359
all 6143
all 6144
* 437 251
s 6146
+ 6147 1
s 437
* 6149 5
s 6150
= 6148 6151
imp 6152 89
all 6153
imp 6154 89
* 1 6151
+ 6156 6146
= 17 6157
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
imp 6155 6162
imp 6163 89
imp 6164 89
imp 6145 6165
imp 6166 89
imp 6167 89
imp 319 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
= 7 1568
imp 6177 89
all 6178
imp 6179 89
* 1 1568
+ 6181 5
= 436 6182
imp 6183 89
all 6184
imp 6185 89
imp 6186 89
imp 6180 6187
imp 6188 89
imp 6189 339
imp 6142 6190
all 6191
all 6192
imp 6193 89
imp 6164 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
all 6200
s 707
* 6202 5
s 6203
= 233 6204
imp 6205 89
all 6206
imp 6207 89
* 1 6204
+ 6209 112
= 17 6210
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
imp 6208 6215
imp 6216 89
= 169 1189
imp 6218 89
all 6219
imp 6220 89
imp 1698 339
imp 6221 6222
all 6223
all 6224
imp 6225 89
imp 6217 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
* 232 17
= 697 1857
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
imp 1855 6240
imp 6241 89
imp 6242 339
imp 1849 6243
all 6244
all 6245
imp 6246 89
imp 1845 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
all 6255
all 6256
spec 1880 5 2926
spec 6257 1 6258
spec 1878 232 6259
spec 6234 6235 6260
imp 6221 359
all 6262
all 6263
* 707 436
s 6265
+ 6266 1
= 6267 6204
imp 6268 89
all 6269
imp 6270 89
+ 6209 6265
= 17 6272
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
imp 6271 6277
imp 6278 89
imp 6279 89
imp 6264 6280
imp 6281 89
imp 6282 89
imp 319 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
= 169 290
imp 6292 89
all 6293
imp 6294 89
imp 6295 359
all 6296
all 6297
* 2011 564
s 6299
+ 6300 1
s 2011
* 6302 5
s 6303
= 6301 6304
imp 6305 89
all 6306
imp 6307 89
* 1 6304
+ 6309 6299
= 17 6310
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
imp 6308 6315
imp 6316 89
imp 6317 89
imp 6298 6318
imp 6319 89
imp 6320 89
imp 319 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6326 89
all 6327
imp 6328 89
= 112 312
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 311 6334
imp 6335 89
= 251 332
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
imp 330 6341
imp 6342 89
= 251 351
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 349 6348
imp 6349 89
imp 6343 6350
imp 6221 6351
all 6352
all 6353
= 112 6272
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
imp 6271 6359
imp 6360 89
imp 6361 89
imp 6354 6362
imp 6363 89
imp 6364 89
imp 6336 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
spec 6327 5 2926
spec 6368 1 2926
* 51 112
s 6373
= 307 6374
imp 6375 89
all 6376
imp 6377 89
* 1 6374
+ 6379 51
= 127 6380
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
imp 6378 6385
imp 6386 89
= 216 437
imp 6388 89
all 6389
imp 6390 89
= 216 707
imp 6392 89
all 6393
imp 6394 89
= 7 970
imp 6396 89
all 6397
imp 6398 89
+ 975 5
= 251 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 6399 6405
imp 6406 89
s 999
= 7 6408
imp 6409 89
all 6410
imp 6411 89
* 1 6408
+ 6413 5
= 112 6414
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 6412 6419
imp 6420 89
imp 6407 6421
imp 6395 6422
spec 6192 0 2926
spec 6423 51 6424
spec 1424 251 2926
mp 6391 6425 6426
mp 6387 6427 2926
mp 319 2926 6428
= 5 564
imp 6430 89
* 343 251
s 6432
= 342 6433
imp 6434 89
all 6435
imp 6436 89
* 1 6433
+ 6438 340
= 436 6439
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
imp 6437 6444
imp 6445 89
+ 343 1
= 6447 2011
imp 6448 89
all 6449
imp 6450 89
+ 510 1
= 6452 1189
imp 6453 89
all 6454
imp 6455 89
* 510 436
s 6457
= 7 6458
imp 6459 89
all 6460
imp 6461 89
* 1 6458
+ 6463 5
= 564 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 6462 6469
imp 6470 89
= 7 512
imp 6472 89
all 6473
imp 6474 89
+ 517 5
= 251 6476
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
imp 6475 6481
imp 6482 89
imp 6471 6483
imp 6456 6484
imp 1864 6189
imp 6295 6486
all 6487
spec 6488 6 2926
spec 6485 58 6489
= 233 5
imp 6491 89
all 6492
imp 6493 89
= 6452 6
imp 6495 89
all 6496
imp 6497 89
imp 6494 6498
spec 175 6 2926
spec 6499 564 6500
mp 432 6501 2926
mp 6451 6490 6502
= 233 697
imp 6504 89
all 6505
imp 6506 89
* 232 436
s 6508
= 7 6509
imp 6510 89
all 6511
imp 6512 89
* 1 6509
+ 6514 5
= 564 6515
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
imp 6513 6520
imp 6521 89
* 232 5
s 6523
+ 6524 1
= 6525 6458
imp 6526 89
all 6527
imp 6528 89
+ 6463 6523
= 564 6530
imp 6531 89
all 6532
imp 6533 89
imp 6534 89
imp 6529 6535
imp 6536 89
imp 6522 6537
imp 6507 6538
* 343 564
s 6540
= 342 6541
imp 6542 89
all 6543
imp 6544 89
* 1 6541
+ 6546 340
= 302 6547
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
imp 6545 6552
imp 6553 89
imp 1864 6554
imp 2007 6555
all 6556
spec 6557 5 2926
spec 6539 1 6558
mp 432 6559 2926
all 6488
imp 1261 1897
all 6562
all 6563
= 233 1189
imp 6565 89
all 6566
imp 6567 89
imp 1791 6522
imp 6568 6569
imp 6564 6570
* 168 697
s 6572
= 7 6573
imp 6574 89
all 6575
imp 6576 89
* 1 6573
+ 6578 5
= 289 6579
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 6577 6584
imp 6585 89
imp 6586 1864
imp 1332 6587
all 6588
all 6589
imp 6189 1864
imp 6295 6591
imp 6590 6592
all 6593
* 168 289
s 6595
= 7 6596
imp 6597 89
all 6598
imp 6599 89
* 1 6596
+ 6601 5
= 272 6602
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
imp 6600 6607
imp 6608 89
imp 6609 1896
imp 1683 6610
all 6611
all 6612
imp 1698 1896
imp 1904 6614
imp 6613 6615
all 6616
all 6617
* 168 272
s 6619
= 7 6620
imp 6621 89
all 6622
imp 6623 89
* 1 6620
+ 6625 5
= 279 6626
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 6624 6631
imp 6632 89
= 289 1691
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
imp 1689 6638
imp 6639 89
imp 6633 6640
imp 1683 6641
all 6642
all 6643
= 302 1810
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 1808 6649
imp 6650 89
imp 6651 6586
imp 1904 6652
imp 6644 6653
all 6654
all 6655
all 6656
* 168 279
s 6658
= 7 6659
imp 6660 89
all 6661
imp 6662 89
* 1 6659
+ 6664 5
= 304 6665
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
imp 6663 6670
imp 6671 89
imp 6672 1698
imp 1683 6673
all 6674
all 6675
imp 1911 6609
imp 1904 6677
imp 6676 6678
all 6679
all 6680
all 6681
all 6682
= 575 1889
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
imp 1887 6688
imp 6689 89
imp 6690 1698
imp 1683 6691
all 6692
all 6693
= 279 1691
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
imp 1689 6699
imp 6700 89
imp 1911 6701
imp 1904 6702
imp 6694 6703
all 6704
all 6705
all 6706
all 6707
all 6708
spec 1920 251 2926
spec 6709 127 6710
spec 6683 112 6711
spec 6657 17 6712
spec 6618 707 6713
spec 6594 5 6714
spec 6571 1 6715
mp 6561 6716 2926
mp 6142 6717 2926
mp 339 6718 2926
mp 6189 6560 6719
mp 6446 6503 6720
intro 6721
= 25 302
imp 6723 89
all 6724
imp 6725 89
= 17 1
imp 6727 89
imp 6728 6494
imp 121 6729
spec 210 5 2926
spec 6730 564 6731
= 233 6
imp 6733 89
all 6734
imp 6735 89
imp 6736 121
spec 1456 5 2926
spec 6737 564 6738
mp 6142 6739 2926
mp 6726 6732 6740
mp 6431 6741 2926
mp 432 6722 6742
mp 358 2926 6743
intro 6744
* 6 17
s 6746
+ 6747 1
s 6
* 6749 127
s 6750
= 6748 6751
imp 6752 89
all 6753
imp 6754 89
* 1 6751
+ 6756 6746
= 251 6757
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
imp 6755 6762
imp 6763 89
subst 2956 5 564 2926 3223
+ 1191 1
* 1265 127
s 6767
= 6766 6768
imp 6769 89
all 6770
imp 6771 89
* 1 6768
+ 6773 1190
= 251 6774
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 6772 6779
imp 6780 89
* 2011 112
s 6782
= 7 6783
imp 6784 89
all 6785
imp 6786 89
* 1 6783
+ 6788 5
= 127 6789
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
imp 6787 6794
imp 6795 89
= 708 6783
imp 6797 89
all 6798
imp 6799 89
+ 6788 564
= 127 6801
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
imp 6800 6806
imp 6807 89
* 1189 127
s 6809
= 3047 6810
imp 6811 89
all 6812
imp 6813 89
* 1 6810
+ 6815 302
= 251 6816
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
imp 6814 6821
imp 6822 89
= 7 6810
imp 6824 89
all 6825
imp 6826 89
+ 6815 5
= 251 6828
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
imp 6827 6833
imp 6834 89
= 564 1
imp 6835 6836
imp 6823 6837
* 290 251
s 6839
= 169 6840
imp 6841 89
all 6842
imp 6843 89
* 1 6840
+ 6845 17
= 436 6846
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
imp 6844 6851
imp 6852 89
= 7 6840
imp 6854 89
all 6855
imp 6856 89
+ 6845 5
= 436 6858
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 6857 6863
imp 6864 89
imp 6865 104
imp 6853 6866
all 6867
= 169 6509
imp 6869 89
all 6870
imp 6871 89
+ 6514 17
= 564 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 6872 6878
imp 6879 89
imp 6522 104
imp 6880 6881
all 6882
all 6883
= 302 264
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
imp 262 6889
imp 6890 89
= 302 1784
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
imp 1783 6896
imp 6897 89
imp 6898 104
imp 6891 6899
all 6900
all 6901
all 6902
spec 1797 112 2926
spec 6903 17 6904
spec 6884 564 6905
spec 6868 436 6906
spec 6838 1 6907
* 2011 251
s 6909
= 708 6910
imp 6911 89
all 6912
imp 6913 89
* 1 6910
+ 6915 564
= 436 6916
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 6914 6921
imp 6922 89
= 3047 2011
imp 6924 89
all 6925
imp 6926 89
= 5768 1189
imp 6928 89
all 6929
imp 6930 89
* 1189 436
s 6932
= 7 6933
imp 6934 89
all 6935
imp 6936 89
* 1 6933
+ 6938 5
= 564 6939
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 6937 6944
imp 6945 89
imp 6946 6835
imp 6931 6947
spec 6488 564 2926
spec 6948 436 6949
spec 92 707 2926
mp 6927 6950 6951
mp 6923 6952 2926
mp 6808 6908 6953
= 169 1612
imp 6955 89
all 6956
imp 6957 89
* 1 1612
+ 6959 17
= 251 6960
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
imp 6958 6965
imp 6966 89
subst 6967 5 564 2926 2926
mp 6796 6954 6968
subst 6781 436 1 6969 2926
subst 6764 564 5 6765 6970
mp 358 2926 6971
intro 6972
mp 6431 6745 6973
intro 6974
dne 6975
intro 6976
intro 6977
gen 6978
gen 6979
mp 6145 2926 6980
mp 6164 6981 2926
intro 6982
mp 6167 6429 6983
intro 6984
mp 6170 6372 6985
intro 6986
mp 6370 6371 6987
intro 6988
intro 6989
mp 6193 2926 2926
intro 6991
intro 6992
mp 6195 2926 6993
intro 6994
dne 6995
mp 6193 6990 6996
intro 6997
mp 6164 2926 2926
intro 6999
intro 7000
mp 6195 2926 7001
intro 7002
dne 7003
mp 6164 6998 7004
intro 7005
mp 6196 7006 2926
mp 6329 2926 7007
intro 7008
gen 7009
mp 6198 2926 7010
intro 7011
dne 7012
mp 6291 2926 7013
intro 7014
gen 7015
mp 6201 6261 7016
intro 7017
dne 7018
intro 7019
mp 1845 2926 2926
intro 7021
intro 7022
mp 1926 2926 7023
intro 7024
dne 7025
mp 1845 7020 7026
intro 7027
mp 1924 2926 2926
intro 7029
intro 7030
mp 1926 2926 7031
intro 7032
dne 7033
mp 1924 7028 7034
intro 7035
mp 1927 2926 2926
intro 7037
intro 7038
mp 1929 2926 7039
intro 7040
dne 7041
mp 1927 7036 7042
intro 7043
mp 319 2926 2926
intro 7045
intro 7046
mp 1929 2926 7047
intro 7048
dne 7049
mp 319 7044 7050
intro 7051
mp 1930 7052 2926
mp 6176 2926 7053
intro 7054
gen 7055
mp 1932 2926 7056
intro 7057
dne 7058
mp 6138 2926 7059
intro 7060
gen 7061
mp 1935 2926 7062
intro 7063
dne 7064
intro 7065
gen 7066
gen 7067
mp 1973 6111 7068
intro 7069
* 232 564
s 7071
= 7 7072
imp 7073 89
all 7074
imp 7075 89
* 1 7072
+ 7077 5
= 302 7078
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
imp 7076 7083
imp 7084 89
imp 7085 89
all 7086
imp 1896 89
all 7088
imp 7089 89
= 289 332
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 330 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
all 7100
spec 1523 436 2926
spec 7101 251 7102
spec 7090 5 7103
= 169 7072
imp 7105 89
all 7106
imp 7107 89
+ 7077 17
= 302 7109
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 7108 7114
imp 7115 89
* 234 302
s 7117
= 7 7118
imp 7119 89
all 7120
imp 7121 89
* 1 7118
+ 7123 5
= 697 7124
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
imp 7122 7129
imp 7130 89
= 169 1571
imp 7132 89
all 7133
imp 7134 89
* 1 1571
+ 7136 17
= 436 7137
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
imp 7135 7142
imp 7143 89
= 7 1571
imp 7145 89
all 7146
imp 7147 89
+ 7136 5
= 436 7149
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
imp 7148 7154
imp 7155 89
= 7 1027
imp 7157 89
all 7158
imp 7159 89
+ 1032 5
= 564 7161
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
imp 7160 7166
imp 7167 89
imp 7168 104
imp 1040 7169
* 252 564
s 7171
= 169 7172
imp 7173 89
all 7174
imp 7175 89
* 1 7172
+ 7177 17
= 302 7178
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
imp 7176 7183
imp 7184 89
= 7 7172
imp 7186 89
all 7187
imp 7188 89
+ 7177 5
= 302 7190
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
imp 7189 7195
imp 7196 89
imp 7197 104
imp 7185 7198
all 7199
* 232 302
s 7201
= 169 7202
imp 7203 89
all 7204
imp 7205 89
* 1 7202
+ 7207 17
= 697 7208
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
imp 7206 7213
imp 7214 89
= 7 7202
imp 7216 89
all 7217
imp 7218 89
+ 7207 5
= 697 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 7219 7225
imp 7226 89
imp 7227 104
imp 7215 7228
all 7229
all 7230
= 289 264
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
imp 262 7236
imp 7237 89
= 289 1784
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
imp 1783 7243
imp 7244 89
imp 7245 104
imp 7238 7246
all 7247
all 7248
all 7249
spec 1797 251 2926
spec 7250 127 7251
spec 7231 17 7252
spec 7200 1 7253
spec 7170 5 7254
= 400 251
imp 7256 89
all 7257
imp 7258 89
imp 7131 7168
imp 7259 7260
imp 1849 6587
all 7262
spec 7263 17 2926
spec 7261 1 7264
mp 1255 7265 2926
mp 7085 7266 2926
mp 7156 7255 7267
mp 7144 7268 2926
subst 7131 1 5 7269 2926
mp 7116 2926 7270
intro 7271
gen 7272
mp 7087 7104 7273
intro 7274
dne 7275
intro 7276
intro 7277
intro 7278
gen 7279
gen 7280
gen 7281
gen 7282
gen 7283
gen 7284
gen 7285
mp 1921 7070 7286
intro 7287
imp 1551 1472
imp 1433 7289
all 7290
+ 251 17
+ 7292 1
= 7293 5
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
imp 7291 7298
imp 7299 89
imp 7300 89
imp 1433 7301
imp 7302 89
imp 7303 89
all 7304
+ 1156 1
= 7306 5
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 1475 7311
imp 7312 89
imp 7313 89
imp 1433 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
spec 1485 113 2926
spec 7319 5 7320
imp 1896 339
imp 4986 7322
all 7323
all 7324
imp 7325 89
imp 5004 7326
imp 7327 89
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
all 7332
imp 7333 89
imp 1864 1817
imp 1849 7335
all 7336
all 7337
imp 7338 89
all 7339
= 297 5
imp 7341 89
all 7342
imp 7343 89
= 8 251
imp 7345 89
all 7346
imp 7347 89
imp 7348 1472
imp 1433 7349
all 7350
= 714 5
imp 7352 89
all 7353
imp 7354 89
imp 1896 1817
imp 4986 7356
all 7357
all 7358
imp 7359 89
all 7360
imp 7361 89
imp 7355 7362
imp 7351 7363
imp 1433 7364
imp 6586 1817
imp 1683 7366
all 7367
all 7368
imp 7369 89
all 7370
imp 7371 89
imp 5761 7372
imp 1475 7373
imp 1433 7374
all 7375
+ 302 1
= 7377 5
imp 7378 89
all 7379
imp 7380 89
= 272 1691
imp 7382 89
all 7383
imp 7384 89
imp 7385 89
imp 1689 7386
imp 7387 89
imp 7388 1817
imp 1683 7389
all 7390
all 7391
imp 7392 89
all 7393
imp 7394 89
imp 7381 7395
imp 1475 7396
imp 1433 7397
all 7398
all 7399
spec 1830 127 2926
spec 7400 112 7401
spec 7376 17 7402
spec 7365 1 7403
mp 1433 7404 2926
mp 7291 7405 2926
= 297 7292
imp 7407 89
all 7408
imp 7409 89
= 714 1156
imp 7411 89
all 7412
imp 7413 89
imp 7310 7355
imp 7414 7415
= 5273 17
imp 7417 89
all 7418
imp 7419 89
imp 108 5761
imp 7420 7421
all 7422
+ 127 5
spec 125 127 2926
spec 7423 7424 7425
spec 7416 1 7426
= 7424 7424
spec 7408 5 2926
refl 7424
law 7430
mp 7428 7429 7431
intro 7432
mp 7410 7427 7433
mp 7297 7434 2926
mp 7344 7406 7435
imp 6586 339
imp 432 7437
all 7438
all 7439
imp 7440 89
imp 5094 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 7446 89
all 7447
imp 7448 89
= 400 6069
imp 7450 89
all 7451
imp 7452 89
* 1 6069
+ 7454 127
= 5 7455
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
imp 7453 7460
imp 7461 89
= 127 6182
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
imp 6180 7467
imp 7468 89
= 112 6182
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
imp 6180 7474
imp 7475 89
imp 7469 7476
imp 4986 7477
all 7478
all 7479
imp 7480 89
imp 7462 7481
imp 7482 89
imp 7483 89
all 7484
imp 7348 1603
imp 1433 7486
all 7487
= 8 436
imp 7489 89
all 7490
imp 7491 89
imp 7492 1669
imp 1433 7493
all 7494
* 437 127
s 7496
= 169 7497
imp 7498 89
all 7499
imp 7500 89
* 1 7497
+ 7502 17
= 5 7503
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 7501 7508
imp 7509 89
= 251 1691
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
imp 1689 7515
imp 7516 89
imp 7517 1705
imp 432 7518
all 7519
all 7520
imp 7521 89
imp 7510 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
imp 1468 7527
imp 7495 7528
imp 1665 7529
imp 1468 1555
imp 1433 7531
all 7532
= 5 7137
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
imp 7135 7538
imp 7539 89
= 436 1857
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
imp 1855 7545
imp 7546 89
= 112 1857
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
imp 1855 7552
imp 7553 89
imp 7547 7554
imp 1683 7555
all 7556
all 7557
imp 7558 89
imp 7540 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
imp 1551 7564
imp 7533 7565
imp 1547 7566
all 7567
spec 1721 1 2926
spec 1720 5 7569
spec 7568 112 7570
spec 7530 17 7571
mp 1429 7572 2926
mp 7488 7573 2926
= 7306 17
imp 7575 89
all 7576
imp 7577 89
= 113 1156
imp 7579 89
all 7580
imp 7581 89
+ 564 127
= 128 7583
imp 7584 89
all 7585
imp 7586 89
+ 7583 1
= 7588 5
imp 7589 89
all 7590
imp 7591 89
imp 7592 1802
imp 7587 7593
= 297 17
imp 7595 89
all 7596
imp 7597 89
imp 108 7344
imp 7598 7599
all 7600
spec 125 17 2926
spec 7601 7292 7602
spec 7594 5 7603
+ 17 251
= 7605 7292
spec 7580 251 2926
+ 1 112
= 113 7608
spec 15 17 2926
spec 7609 251 7610
mp 7606 7607 7611
intro 7612
mp 7582 7604 7613
mp 7578 7614 2926
mp 117 7574 7615
= 2972 2099
imp 7617 89
all 7618
imp 7619 89
+ 2104 436
= 17 7621
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
imp 7620 7626
imp 7627 89
imp 6609 339
imp 2094 7629
all 7630
all 7631
imp 7632 89
imp 7628 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
spec 7639 1 2926
imp 1896 7476
imp 4986 7643
all 7644
all 7645
imp 7646 89
imp 7462 7647
imp 7648 89
spec 7444 17 2926
mp 7462 2926 2926
= 233 302
imp 7652 89
all 7653
imp 7654 89
= 251 6515
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 6513 7660
imp 7661 89
= 127 6515
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
imp 6513 7667
imp 7668 89
imp 7662 7669
imp 7655 7670
= 251 1857
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
imp 1855 7676
imp 7677 89
imp 7547 7678
imp 2094 7679
all 7680
spec 7681 5 2926
spec 7671 1 7682
mp 4986 7683 2926
* 232 697
s 7685
= 7 7686
imp 7687 89
all 7688
imp 7689 89
* 1 7686
+ 7691 5
= 289 7692
imp 7693 89
all 7694
imp 7695 89
imp 7696 89
imp 7690 7697
imp 7698 89
imp 7699 7662
imp 7655 7700
imp 6609 7547
imp 2094 7702
all 7703
spec 7704 5 2926
spec 7701 1 7705
mp 4986 7706 2926
mp 1896 7707 2926
mp 7469 7684 7708
intro 7709
intro 7710
gen 7711
gen 7712
mp 7646 7651 7713
intro 7714
mp 7649 7650 7715
intro 7716
mp 7446 7642 7717
intro 7718
intro 7719
mp 7480 2926 2926
intro 7721
intro 7722
mp 7482 2926 7723
intro 7724
dne 7725
mp 7480 7720 7726
intro 7727
intro 7651
intro 7729
mp 7482 2926 7730
intro 7731
dne 7732
mp 7462 7728 7733
intro 7734
mp 7483 7735 2926
mp 7641 2926 7736
intro 7737
gen 7738
mp 7485 7616 7739
intro 7740
dne 7741
mp 7449 2926 7742
intro 7743
gen 7744
mp 7340 7436 7745
intro 7746
dne 7747
intro 7748
mp 7297 2926 2926
intro 7750
intro 7751
mp 7299 2926 7752
intro 7753
dne 7754
mp 7297 7749 7755
intro 7756
mp 7291 2926 2926
intro 7758
intro 7759
mp 7299 2926 7760
intro 7761
dne 7762
mp 7291 7757 7763
intro 7764
mp 7300 2926 2926
intro 7766
intro 7767
mp 7302 2926 7768
intro 7769
dne 7770
mp 7300 7765 7771
intro 7772
mp 1433 2926 2926
intro 7774
intro 7775
mp 7302 2926 7776
intro 7777
dne 7778
mp 1433 7773 7779
intro 7780
mp 7303 7781 2926
mp 7334 2926 7782
intro 7783
gen 7784
mp 7305 7321 7785
intro 7786
dne 7787
gen 7788
gen 7789
gen 7790
gen 7791
mp 1881 7288 7792
intro 7793
= 169 127
imp 7795 89
all 7796
imp 7797 89
imp 1864 7476
imp 7798 7799
all 7800
all 7801
imp 7802 89
all 7803
imp 7804 89
imp 1468 7805
all 7806
spec 7806 5 2926
spec 92 5 2926
mp 4927 7808 7809
intro 7810
= 169 234
imp 7812 89
all 7813
imp 7814 89
imp 7815 7799
all 7816
all 7817
imp 7818 89
all 7819
imp 7820 89
imp 1610 7821
imp 7806 7822
all 7823
imp 1405 1818
all 7825
all 7826
imp 7827 89
all 7828
imp 7829 89
imp 5450 7830
ind 7806
= 0 332
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
imp 330 7837
imp 7838 89
imp 6189 7839
imp 1405 7840
all 7841
all 7842
spec 7828 0 2926
spec 181 5 2926
imp 97 6494
imp 5507 7846
= 400 17
imp 7848 89
all 7849
imp 7850 89
= 400 5
imp 7852 89
all 7853
imp 7854 89
imp 108 7855
imp 7851 7856
all 7857
spec 125 6 2926
spec 7858 0 7859
spec 7847 5 7860
mp 1405 7861 2926
spec 97 5 2926
mp 5450 7862 7863
mp 4922 7845 7864
intro 7865
dne 7866
intro 7867
intro 7868
gen 7869
gen 7870
mp 7843 7844 7871
intro 7872
intro 7873
mp 7831 7832 7874
mp 1468 2926 2926
= 169 252
imp 7877 89
all 7878
imp 7879 89
imp 1896 1705
imp 7880 7881
all 7882
all 7883
imp 7884 89
all 7885
imp 7886 89
imp 6522 89
all 7888
imp 1864 89
all 7890
imp 7891 89
= 697 332
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 330 7897
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
all 7902
spec 1523 251 2926
spec 7903 127 7904
spec 7892 5 7905
imp 6586 7554
imp 1940 7907
all 7908
all 7909
imp 7910 89
all 7911
imp 7912 89
* 234 251
s 7914
= 169 7915
imp 7916 89
all 7917
imp 7918 89
* 1 7915
+ 7920 17
= 5 7921
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
imp 7919 7926
imp 7927 89
imp 7678 7554
imp 1849 7929
all 7930
all 7931
imp 7932 89
imp 7928 7933
imp 7934 89
imp 7935 89
all 7936
= 216 251
imp 7938 89
all 7939
imp 7940 89
= 59 436
imp 7942 89
all 7943
imp 7944 89
imp 7348 7945
imp 1433 7946
all 7947
* 252 436
s 7949
= 169 7950
imp 7951 89
all 7952
imp 7953 89
* 1 7950
+ 7955 17
= 5 7956
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
imp 7954 7961
imp 7962 89
= 436 1889
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
imp 1887 7968
imp 7969 89
= 112 1889
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
imp 1887 7975
imp 7976 89
imp 7970 7977
imp 4986 7978
all 7979
all 7980
imp 7981 89
imp 7963 7982
imp 7983 89
imp 7984 89
all 7985
imp 7986 89
imp 7348 7987
imp 7948 7988
imp 7941 7989
= 216 436
imp 7991 89
all 7992
imp 7993 89
= 59 564
imp 7995 89
all 7996
imp 7997 89
imp 1468 7998
imp 1433 7999
all 8000
= 5 7109
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
imp 7108 8006
imp 8007 89
= 564 6579
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
imp 6577 8013
imp 8014 89
= 112 6579
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
imp 6577 8020
imp 8021 89
imp 8015 8022
imp 1683 8023
all 8024
all 8025
imp 8026 89
imp 8008 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
imp 7492 8032
imp 8001 8033
imp 7994 8034
all 8035
= 302 1691
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
imp 1689 8041
imp 8042 89
imp 8043 1705
imp 1683 8044
all 8045
all 8046
imp 8047 89
imp 1679 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
imp 1468 8053
imp 1672 8054
imp 1665 8055
all 8056
all 8057
spec 1721 5 2926
spec 8058 112 8059
spec 8036 17 8060
spec 7990 1 8061
mp 1547 8062 2926
= 8 564
imp 8064 89
all 8065
imp 8066 89
imp 8067 7945
imp 1433 8068
spec 8069 1 2926
mp 1433 8070 2926
= 128 436
imp 8072 89
all 8073
imp 8074 89
= 25 251
imp 8076 89
all 8077
imp 8078 89
imp 7344 108
imp 8079 8080
spec 125 1 2926
spec 124 112 8082
spec 8081 251 8083
mp 1551 8084 2926
mp 8075 8085 2926
mp 7492 8071 8086
intro 8087
intro 8088
gen 8089
mp 1558 8063 8090
= 5273 127
imp 8092 89
all 8093
imp 8094 89
imp 7381 108
imp 6726 8096
spec 124 436 8082
spec 8097 112 8098
* 234 564
s 8100
= 7 8101
imp 8102 89
all 8103
imp 8104 89
* 1 8101
+ 8106 5
= 302 8107
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
imp 8105 8112
imp 8113 89
= 8 302
imp 8115 89
all 8116
imp 8117 89
imp 8114 8118
= 8 697
imp 8120 89
all 8121
imp 8122 89
imp 1896 8123
all 8124
= 8 289
imp 8126 89
all 8127
imp 8128 89
imp 7097 8129
all 8130
all 8131
spec 1726 436 2926
spec 8132 251 8133
spec 8125 17 8134
spec 8119 1 8135
mp 6522 8136 2926
mp 8067 8099 8137
mp 8095 8138 2926
mp 1551 8091 8139
imp 6609 7977
imp 6032 8141
all 8142
all 8143
imp 8144 89
all 8145
imp 8146 89
spec 8145 1 2926
= 5 251
imp 8149 89
= 233 564
imp 8151 89
all 8152
imp 8153 89
= 436 7220
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
imp 7219 8159
imp 8160 89
= 127 7220
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
imp 7219 8166
imp 8167 89
imp 8161 8168
imp 8154 8169
= 251 6579
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
imp 6577 8175
imp 8176 89
imp 8015 8177
imp 432 8178
all 8179
spec 8180 5 2926
spec 8170 1 8181
mp 1849 8182 2926
* 232 289
s 8184
= 7 8185
imp 8186 89
all 8187
imp 8188 89
* 1 8185
+ 8190 5
= 272 8191
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
imp 8189 8196
imp 8197 89
imp 8198 8161
imp 8154 8199
imp 6633 8015
imp 432 8201
all 8202
spec 8203 5 2926
spec 8200 1 8204
mp 1849 8205 2926
mp 6586 8206 2926
mp 7678 8183 8207
intro 8208
= 25 436
imp 8210 89
all 8211
imp 8212 89
spec 6730 251 6731
spec 6737 251 6738
mp 1940 8215 2926
mp 8213 8214 8216
mp 8150 8217 2926
mp 1849 8209 8218
mp 7554 2926 8219
intro 8220
* 6 302
s 8222
= 169 8223
imp 8224 89
all 8225
imp 8226 89
* 1 8223
+ 8228 17
= 127 8229
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
imp 8227 8234
imp 8235 89
subst 2956 5 251 2926 3223
* 437 697
s 8238
= 7 8239
imp 8240 89
all 8241
imp 8242 89
* 1 8239
+ 8244 5
= 289 8245
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
imp 8243 8250
imp 8251 89
* 707 302
s 8253
= 7 8254
imp 8255 89
all 8256
imp 8257 89
* 1 8254
+ 8259 5
= 127 8260
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
imp 8258 8265
imp 8266 89
= 400 8239
imp 8268 89
all 8269
imp 8270 89
+ 8244 127
= 289 8272
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
imp 8271 8277
imp 8278 89
* 707 289
s 8280
= 363 8281
imp 8282 89
all 8283
imp 8284 89
* 1 8281
+ 8286 251
= 272 8287
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
imp 8285 8292
imp 8293 89
= 7 8281
imp 8295 89
all 8296
imp 8297 89
+ 8286 5
= 272 8299
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
imp 8298 8304
imp 8305 89
= 127 1
imp 8306 8307
imp 8294 8308
* 2011 272
s 8310
= 169 8311
imp 8312 89
all 8313
imp 8314 89
* 1 8311
+ 8316 17
= 279 8317
imp 8318 89
all 8319
imp 8320 89
imp 8321 89
imp 8315 8322
imp 8323 89
= 7 8311
imp 8325 89
all 8326
imp 8327 89
+ 8316 5
= 279 8329
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
imp 8328 8334
imp 8335 89
imp 8336 104
imp 8324 8337
all 8338
* 232 279
s 8340
= 169 8341
imp 8342 89
all 8343
imp 8344 89
* 1 8341
+ 8346 17
= 304 8347
imp 8348 89
all 8349
imp 8350 89
imp 8351 89
imp 8345 8352
imp 8353 89
= 7 8341
imp 8355 89
all 8356
imp 8357 89
+ 8346 5
= 304 8359
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
imp 8358 8364
imp 8365 89
imp 8366 104
imp 8354 8367
all 8368
all 8369
= 575 264
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
imp 262 8375
imp 8376 89
= 575 1784
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
imp 1783 8382
imp 8383 89
imp 8384 104
imp 8377 8385
all 8386
all 8387
all 8388
spec 1797 697 2926
spec 8389 302 8390
spec 8370 251 8391
spec 8339 112 8392
spec 8309 1 8393
mp 8279 8394 2926
mp 8252 8395 2926
subst 8267 112 1 8396 2926
intro 8397
* 6 289
s 8399
= 169 8400
imp 8401 89
all 8402
imp 8403 89
* 1 8400
+ 8405 17
= 272 8406
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 8404 8411
imp 8412 89
= 1 436
refl 251
law 8415
subst 8414 251 5 8237 8416
subst 8413 5 251 8417 2926
mp 8252 8398 8418
subst 8236 251 5 8237 8419
mp 7554 2926 8420
intro 8421
mp 8150 8221 8422
intro 8423
dne 8424
intro 8425
intro 8426
gen 8427
gen 8428
mp 7910 8148 8429
intro 8430
intro 8431
mp 7932 2926 2926
intro 8433
intro 8434
mp 7934 2926 8435
intro 8436
dne 8437
mp 7932 8432 8438
intro 8439
mp 7928 2926 2926
intro 8441
intro 8442
mp 7934 2926 8443
intro 8444
dne 8445
mp 7928 8440 8446
intro 8447
mp 7935 8448 2926
mp 8147 2926 8449
intro 8450
gen 8451
mp 7937 8140 8452
intro 8453
dne 8454
mp 7913 2926 8455
intro 8456
gen 8457
mp 7889 7906 8458
intro 8459
dne 8460
mp 7887 2926 8461
intro 8462
gen 8463
mp 7804 7876 8464
intro 8465
dne 8466
intro 8467
= 25 168
imp 8469 89
all 8470
imp 8471 89
imp 186 108
imp 8472 8473
spec 124 193 8082
spec 8474 17 8475
spec 102 1 2926
mp 102 8476 8477
mp 1610 8478 2926
mp 1468 8468 8479
intro 8480
intro 8481
gen 8482
mp 7824 7875 8483
mp 7807 7811 8484
intro 8485
intro 8486
intro 8487
gen 8488
gen 8489
gen 8490
gen 8491
mp 1831 7794 8492
intro 8493
+ 1642 5
= 8495 251
imp 8496 89
all 8497
imp 8498 89
imp 8499 89
imp 1783 8500
imp 8501 89
+ 1642 17
= 8503 251
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
imp 262 8508
imp 8509 89
= 233 7915
imp 8511 89
all 8512
imp 8513 89
* 7915 1
+ 8515 112
= 8516 436
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
imp 8514 8521
imp 8522 89
= 7 7915
imp 8524 89
all 8525
imp 8526 89
+ 8515 5
= 8528 436
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
imp 8527 8533
imp 8534 89
imp 8535 6727
imp 8523 8536
* 7950 1
+ 8538 17
= 8539 564
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
imp 7954 8544
imp 8545 89
= 7 7950
imp 8547 89
all 8548
imp 8549 89
+ 8538 5
= 8551 564
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
imp 8550 8556
imp 8557 89
imp 8558 104
imp 8546 8559
all 8560
= 1754 302
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
imp 1753 8566
imp 8567 89
= 1492 302
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
imp 1490 8573
imp 8574 89
imp 8575 104
imp 8568 8576
all 8577
all 8578
spec 1773 127 2926
spec 8579 325 8580
spec 8561 5 8581
spec 8537 1 8582
+ 7920 5
= 436 8584
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
imp 8527 8589
imp 8590 89
imp 8591 8535
* 1685 1
+ 8593 5
= 8594 564
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
imp 1689 8599
imp 8600 89
imp 1698 8601
all 8602
= 302 332
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
imp 330 8608
imp 8609 89
= 1506 302
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
imp 330 8615
imp 8616 89
imp 8610 8617
all 8618
all 8619
spec 1778 127 2926
spec 8620 112 8621
spec 8603 17 8622
spec 8592 5 8623
mp 271 8624 2926
mp 8510 8583 8625
spec 8592 1 8623
mp 1791 8627 2926
mp 8502 8626 8628
intro 8629
intro 8630
gen 8631
gen 8632
gen 8633
gen 8634
gen 8635
mp 1798 8494 8636
intro 8637
mp 330 2926 2926
intro 8639
intro 8640
mp 338 2926 8641
intro 8642
dne 8643
mp 330 2926 8644
mp 336 2926 2926
intro 8646
intro 8647
mp 338 2926 8648
intro 8649
dne 8650
spec 8505 1 2926
* 258 5
+ 8653 17
= 8654 1
= 1 251
refl 127
law 8657
subst 8656 127 332 2926 8658
= 8654 42
= 1642 263
spec 66 326 2926
spec 8661 1 8662
refl 1506
law 8664
subst 8660 1505 331 8663 8665
subst 8655 332 127 8659 8666
mp 1507 8652 8667
intro 8668
mp 8507 2926 8669
intro 8670
gen 8671
mp 335 8651 8672
intro 8673
dne 8674
mp 1510 8645 8675
intro 8676
intro 8677
gen 8678
gen 8679
gen 8680
gen 8681
mp 1779 8638 8682
intro 8683
imp 1740 89
all 8685
= 112 17
+ 1735 17
= 1736 8688
+ 1 127
= 8690 7608
= 127 112
imp 8691 8692
+ 1 251
= 8694 13
= 251 5
imp 8695 8696
all 8697
spec 46 112 2926
spec 8698 17 8699
spec 8693 1735 8700
* 252 17
+ 8702 127
= 8703 1
= 436 1
* 252 1
+ 8706 112
+ 8702 112
= 8707 8708
imp 1468 6727
imp 121 8710
spec 214 5 2926
spec 8711 1 8712
= 233 252
imp 8714 89
all 8715
imp 8716 89
= 400 437
imp 8718 89
all 8719
imp 8720 89
+ 4990 112
= 8722 436
+ 8706 127
= 8724 436
imp 8725 204
imp 8723 8726
imp 8721 8727
= 363 707
imp 8729 89
all 8730
imp 8731 89
+ 438 127
= 8733 564
* 437 1
+ 8735 251
= 8736 564
imp 8737 204
imp 8734 8738
imp 8732 8739
all 8740
= 2972 2011
imp 8742 89
all 8743
imp 8744 89
+ 2098 251
= 8746 302
* 707 1
+ 8748 17
= 8749 302
imp 8750 204
imp 8747 8751
imp 8745 8752
all 8753
all 8754
= 400 1189
imp 8756 89
all 8757
imp 8758 89
+ 2012 112
= 8760 697
* 2011 1
+ 8762 17
= 8763 697
imp 8764 204
imp 8761 8765
imp 8759 8766
all 8767
all 8768
all 8769
= 1736 289
= 1739 289
imp 8772 204
imp 8771 8773
imp 1734 8774
all 8775
all 8776
all 8777
all 8778
spec 1748 251 2926
spec 8779 127 8780
spec 8770 17 8781
spec 8755 112 8782
spec 8741 1 8783
spec 8728 5 8784
mp 8717 8785 2926
mp 1740 8786 2926
mp 1737 8787 2926
mp 108 8713 8788
= 363 437
imp 8790 89
all 8791
imp 8792 89
= 8703 436
= 8707 436
imp 8795 1468
imp 8794 8796
imp 8793 8797
= 2972 707
imp 8799 89
all 8800
imp 8801 89
+ 438 251
= 8803 564
+ 8735 127
= 8805 564
imp 8806 204
imp 8804 8807
imp 8802 8808
all 8809
= 708 2011
imp 8811 89
all 8812
imp 8813 89
+ 2098 436
= 8815 302
imp 8816 8751
imp 8814 8817
all 8818
all 8819
spec 8770 112 8781
spec 8820 17 8821
spec 8810 5 8822
spec 8798 1 8823
mp 1734 8824 2926
mp 1737 8825 2926
mp 1740 8826 2926
mp 204 8789 8827
subst 2956 5 1 8828 3223
subst 3227 1 5 8829 4850
refl 8688
law 8831
subst 8709 5 1 8830 8832
= 1 8722
refl 1739
law 8835
subst 8834 1739 251 2926 8836
subst 8705 1739 8688 8833 8837
subst 8704 251 8688 8838 2926
mp 8689 8701 8839
mp 8687 2926 8840
intro 8841
gen 8842
mp 8686 2926 8843
intro 8844
dne 8845
mp 37 2926 8846
intro 8847
gen 8848
mp 1757 2926 8849
intro 8850
dne 8851
intro 8852
mp 1765 2926 2926
intro 8854
intro 8855
mp 1767 2926 8856
intro 8857
dne 8858
mp 1765 8853 8859
intro 8860
mp 1490 2926 2926
intro 8862
intro 8863
mp 1767 2926 8864
intro 8865
dne 8866
mp 1490 8861 8867
intro 8868
mp 1768 8869 2926
intro 8870
mp 1758 2926 2926
intro 8872
intro 8873
mp 1760 2926 8874
intro 8875
dne 8876
mp 1758 8871 8877
intro 8878
mp 1753 2926 2926
intro 8880
intro 8881
mp 1760 2926 8882
intro 8883
dne 8884
mp 1753 8879 8885
intro 8886
mp 1761 8887 2926
intro 8888
intro 8889
gen 8890
gen 8891
gen 8892
gen 8893
mp 1774 8684 8894
intro 8895
s 8703
+ 8897 1
= 8898 8703
imp 8899 89
all 8900
imp 8901 89
spec 181 1736 2926
+ 8722 1
= 8904 8703
imp 8905 89
all 8906
imp 8907 89
= 8898 8722
imp 8909 89
all 8910
imp 8911 89
* 437 112
+ 8913 251
s 8914
+ 8915 1
* 437 17
+ 8917 127
= 8916 8918
imp 8919 89
all 8920
imp 8921 89
+ 8918 1
= 8923 5
imp 8924 89
all 8925
imp 8926 89
= 8916 5
imp 8928 89
all 8929
imp 8930 89
imp 8927 8931
imp 8922 8932
* 707 127
+ 8934 436
s 8935
+ 8936 1
= 8937 17
imp 8938 89
all 8939
imp 8940 89
= 8937 5
imp 8942 89
all 8943
imp 8944 89
imp 108 8945
imp 8941 8946
all 8947
s 1736
spec 125 8949 2926
spec 8948 1739 8950
spec 8933 1736 8951
+ 8702 252
+ 8953 1
= 8954 8722
imp 8955 89
all 8956
imp 8957 89
= 8898 8953
imp 8959 89
all 8960
imp 8961 89
+ 8913 437
= 8916 8963
imp 8964 89
all 8965
imp 8966 89
+ 8963 1
= 8968 5
imp 8969 89
all 8970
imp 8971 89
imp 8972 8931
imp 8967 8973
+ 1735 234
spec 8948 8975 8950
spec 8974 1739 8976
+ 8702 234
+ 8978 1
= 8979 8953
imp 8980 89
all 8981
imp 8982 89
= 8898 8978
imp 8984 89
all 8985
imp 8986 89
+ 8913 252
= 8916 8988
imp 8989 89
all 8990
imp 8991 89
+ 8988 1
= 8993 5
imp 8994 89
all 8995
imp 8996 89
imp 8997 8931
imp 8992 8998
+ 1735 232
spec 8948 9000 8950
spec 8999 8975 9001
= 8949 9000
= 8897 1
imp 9004 8931
spec 110 8949 2926
spec 9005 9000 9006
= 1 8978
addS 1735 112
law 9009
refl 9000
law 9011
subst 9008 9000 8949 9010 9012
mp 9003 9007 9013
mp 8987 9002 9014
+ 8702 1
= 9016 8702
imp 9017 89
all 9018
imp 9019 89
+ 8913 1
= 9021 8913
imp 9022 89
all 9023
imp 9024 89
= 363 5
imp 9026 89
all 9027
imp 9028 89
+ 8913 5
= 8993 9030
imp 9031 89
all 9032
imp 9033 89
imp 9029 9034
imp 9025 9035
+ 8934 1
= 9037 8934
imp 9038 89
all 9039
imp 9040 89
+ 8934 17
+ 9042 1
+ 8934 5
= 9043 9044
imp 9045 89
all 9046
imp 9047 89
imp 108 9048
imp 9041 9049
all 9050
+ 6909 1
= 9052 112
imp 9053 89
all 9054
imp 9055 89
+ 6909 17
+ 9057 1
= 9058 135
imp 9059 89
all 9060
imp 9061 89
imp 108 9062
imp 9056 9063
all 9064
all 9065
spec 144 1735 2926
spec 9066 1735 9067
spec 9051 232 9068
spec 9036 234 9069
spec 92 1735 2926
mp 9020 9070 9071
mp 1734 9072 2926
mp 8983 9015 9073
mp 8962 8977 9074
+ 4990 1
= 9076 8722
imp 9077 89
all 9078
imp 9079 89
= 8954 4990
imp 9081 89
all 9082
imp 9083 89
= 8968 8917
imp 9085 89
all 9086
imp 9087 89
+ 8917 1
= 9089 5
imp 9090 89
all 9091
imp 9092 89
imp 9093 8972
imp 9088 9094
+ 8934 707
+ 9096 1
= 9097 17
imp 9098 89
all 9099
imp 9100 89
= 9097 5
imp 9102 89
all 9103
imp 9104 89
imp 108 9105
imp 9101 9106
all 9107
spec 125 8975 2926
spec 9108 1738 9109
spec 9095 1739 9110
* 252 168
+ 9112 1
= 9113 4990
imp 9114 89
all 9115
imp 9116 89
= 8954 9112
imp 9118 89
all 9119
imp 9120 89
* 437 232
= 8968 9122
imp 9123 89
all 9124
imp 9125 89
+ 9122 1
= 9127 5
imp 9128 89
all 9129
imp 9130 89
imp 9131 8972
imp 9126 9132
* 234 6
spec 9108 9134 9109
spec 9133 1738 9135
= 8975 9134
= 8953 1
imp 9138 8972
spec 110 8975 2926
spec 9139 9134 9140
= 1 9112
mulS 234 5
law 9143
refl 9134
law 9145
subst 9142 9134 8975 9144 9146
mp 9137 9141 9147
mp 9121 9136 9148
= 363 252
imp 9150 89
all 9151
imp 9152 89
= 2972 437
imp 9154 89
all 9155
imp 9156 89
= 9127 438
imp 9158 89
all 9159
imp 9160 89
imp 6494 9161
imp 9157 9162
= 708 707
imp 9164 89
all 9165
imp 9166 89
* 707 17
+ 9168 1
= 9169 2098
imp 9170 89
all 9171
imp 9172 89
imp 108 9173
imp 9167 9174
all 9175
= 3047 112
imp 9177 89
all 9178
imp 9179 89
* 2011 17
+ 9181 1
= 9182 148
imp 9183 89
all 9184
imp 9185 89
imp 108 9186
imp 9180 9187
all 9188
all 9189
spec 157 234 2926
spec 9190 234 9191
spec 9176 6 9192
spec 9163 1 9193
spec 92 234 2926
mp 9153 9194 9195
mp 186 9196 2926
mp 9117 9149 9197
mp 9084 9111 9198
= 1739 1739
spec 9078 17 2926
mp 9200 9201 8836
intro 9202
mp 9080 9199 9203
mp 8958 9075 9204
mp 8912 8952 9205
= 1739 1736
= 8722 1
imp 9208 8927
spec 110 1739 2926
spec 9209 1736 9210
= 1 8703
refl 1736
law 9213
subst 9212 1736 251 2926 9214
subst 9208 251 1736 9215 2926
mp 9207 9211 9216
mp 8908 9206 9217
mp 8902 8903 9218
intro 9219
imp 204 89
spec 1729 1 2926
spec 1728 5 9222
mp 9221 9223 2926
mp 186 9220 9224
intro 9225
dne 9226
intro 9227
intro 9228
intro 9229
gen 9230
gen 9231
gen 9232
gen 9233
gen 9234
gen 9235
mp 1749 8896 9236
intro 9237
imp 3227 89
spec 210 1 2926
spec 209 5 9240
imp 1476 1468
spec 206 5 2926
spec 9242 1 9243
mp 200 9244 2926
mp 204 9241 9245
imp 6727 121
spec 110 5 2926
spec 9247 1 9248
subst 3227 1 5 2926 4850
mp 104 9249 9250
mp 108 2926 9251
intro 9252
mp 9239 9246 9253
intro 9254
gen 9255
gen 9256
mp 1730 9238 9257
intro 9258
+ 5 331
= 9260 127
spec 8077 331 2926
* 5 258
+ 17 9263
= 9264 1
= 25 42
spec 15 5 2926
spec 9266 331 9267
subst 9265 332 127 8659 9268
mp 9261 9262 9269
intro 9270
mp 8079 2926 9271
intro 9272
gen 9273
mp 335 8651 9274
intro 9275
dne 9276
intro 9277
gen 9278
gen 9279
gen 9280
gen 9281
mp 1727 9259 9282
intro 9283
= 7 127
imp 9285 89
all 9286
imp 9287 89
* 6 251
s 9289
* 9290 1
* 7915 17
s 9292
= 9291 9293
imp 9294 89
all 9295
imp 9296 89
imp 9288 9297
all 9298
imp 9299 89
all 9300
imp 204 1555
imp 1433 9302
all 9303
* 6 436
s 9305
* 9306 1
* 6509 17
s 9308
= 9307 9309
imp 9310 89
all 9311
imp 9312 89
imp 1610 9313
all 9314
imp 9315 89
all 9316
imp 9317 89
imp 9304 9318
imp 1547 9319
spec 1627 17 2926
spec 9320 5 9321
mp 1665 9322 2926
mp 1672 9323 2926
+ 7920 112
= 5 9325
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
imp 8514 9330
imp 9331 89
imp 1864 7554
imp 1849 9333
all 9334
all 9335
imp 9336 89
imp 9332 9337
imp 9338 89
imp 9339 89
all 9340
imp 9341 89
s 8653
* 257 251
+ 9344 17
* 9343 9345
+ 251 9346
= 9347 264
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
imp 262 9352
imp 9353 89
* 7950 112
s 9355
* 7949 564
+ 9357 127
* 9356 9358
+ 564 9359
= 9360 1691
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
imp 1689 9365
imp 9366 89
imp 1698 9367
imp 1683 9368
all 9369
all 9370
imp 9371 89
imp 9354 9372
imp 9373 89
s 1505
* 325 127
+ 9376 5
* 9375 9377
+ 127 9378
spec 9340 9379 2926
= 25 257
imp 9381 89
all 9382
imp 9383 89
imp 121 6736
spec 175 5 2926
spec 9385 325 9386
= 128 257
imp 9388 89
all 9389
imp 9390 89
= 25 127
imp 9392 89
all 9393
imp 9394 89
= 113 251
imp 9396 89
all 9397
imp 9398 89
imp 7344 121
imp 9399 9400
= 128 17
imp 9402 89
all 9403
imp 9404 89
imp 108 1802
imp 9405 9406
all 9407
spec 125 5 2926
spec 9408 112 9409
spec 9401 325 9410
mp 9395 9411 2926
+ 969 1
= 9413 257
imp 9414 89
all 9415
imp 9416 89
= 128 969
imp 9418 89
all 9419
imp 9420 89
= 297 2941
imp 9422 89
all 9423
imp 9424 89
+ 2941 1
= 9426 5
imp 9427 89
all 9428
imp 9429 89
imp 9430 7344
imp 9425 9431
= 714 17
imp 9433 89
all 9434
imp 9435 89
imp 108 7355
imp 9436 9437
all 9438
spec 125 112 2926
spec 9439 6373 9440
spec 9432 325 9441
= 112 6373
imp 8307 7344
spec 110 112 2926
spec 9444 6373 9445
= 1 969
spec 56 112 2926
refl 6373
law 9449
subst 9447 6373 112 9448 9450
mp 9443 9446 9451
mp 9421 9442 9452
= 216 232
imp 9454 89
all 9455
imp 9456 89
= 216 234
imp 9458 89
all 9459
imp 9460 89
= 9426 1735
imp 9462 89
all 9463
imp 9464 89
imp 7344 9465
imp 9461 9466
= 216 252
imp 9468 89
all 9469
imp 9470 89
+ 999 1
= 9472 4990
imp 9473 89
all 9474
imp 9475 89
imp 108 9476
imp 9471 9477
all 9478
= 9472 148
imp 9480 89
all 9481
imp 9482 89
imp 108 9483
imp 1665 9484
all 9485
all 9486
spec 157 51 2926
spec 9487 168 9488
spec 9479 112 9489
spec 9467 112 9490
spec 1424 17 2926
mp 9457 9491 9492
spec 92 112 2926
mp 5127 9493 9494
mp 9417 9453 9495
mp 9391 9412 9496
mp 9384 9387 9497
mp 262 2926 9498
* 1 9377
+ 9500 127
* 9501 326
+ 9502 5
= 9379 9503
spec 9349 9501 2926
s 1642
* 9506 9345
+ 251 9507
* 1 9345
+ 9509 251
* 9510 258
+ 9511 17
= 9508 9512
s 8515
* 7914 436
+ 9515 5
* 9514 9516
+ 436 9517
* 1 9516
+ 9519 436
* 9520 7915
+ 9521 5
= 9518 9522
all 9523
s 8538
* 7949 17
+ 9526 5
* 9525 9527
+ 17 9528
* 1 9527
+ 9530 17
* 9531 7950
+ 9532 5
= 9529 9533
all 9534
all 9535
spec 1640 325 2926
spec 9536 127 9537
spec 9524 5 9538
spec 9513 1 9539
mp 9504 9505 9540
intro 9541
mp 9351 9499 9542
intro 9543
mp 9354 2926 9544
= 8593 9359
imp 9546 89
all 9547
imp 9548 89
* 7072 1
= 9550 5
imp 9551 89
all 9552
imp 9553 89
+ 302 5
= 9555 7109
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
imp 7108 9560
imp 9561 89
imp 9554 9562
imp 7116 9563
+ 9515 112
* 9293 9565
= 169 7118
imp 9567 89
all 9568
imp 9569 89
+ 7123 17
= 697 9571
imp 9572 89
all 9573
imp 9574 89
imp 9575 89
imp 9570 9576
imp 9577 89
* 7118 1
= 9579 5
imp 9580 89
all 9581
imp 9582 89
+ 697 5
= 9584 9571
imp 9585 89
all 9586
imp 9587 89
imp 9588 89
imp 9570 9589
imp 9590 89
imp 9583 9591
imp 9578 9592
all 9593
= 169 7686
imp 9595 89
all 9596
imp 9597 89
+ 7691 17
= 289 9599
imp 9600 89
all 9601
imp 9602 89
imp 9603 89
imp 9598 9604
imp 9605 89
* 7686 1
= 9607 5
imp 9608 89
all 9609
imp 9610 89
+ 289 5
= 9612 9599
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
imp 9598 9617
imp 9618 89
imp 9611 9619
imp 9606 9620
all 9621
all 9622
= 272 264
imp 9624 89
all 9625
imp 9626 89
imp 9627 89
imp 262 9628
imp 9629 89
+ 272 5
= 9631 264
imp 9632 89
all 9633
imp 9634 89
imp 9635 89
imp 262 9636
imp 9637 89
imp 1646 9638
imp 9630 9639
all 9640
all 9641
all 9642
spec 1660 436 2926
spec 9643 251 9644
spec 9623 5 9645
spec 9594 1 9646
spec 9564 9566 9647
mp 1698 9648 2926
= 8593 9356
imp 9650 89
all 9651
imp 9652 89
* 437 564
s 9654
* 9655 127
s 9656
= 9550 9657
imp 9658 89
all 9659
imp 9660 89
* 9657 5
= 9550 9662
imp 9663 89
all 9664
imp 9665 89
imp 9661 9666
= 9579 17
imp 9668 89
all 9669
imp 9670 89
= 9579 69
imp 9672 89
all 9673
imp 9674 89
imp 9671 9675
all 9676
spec 1453 9290 2926
spec 9677 9293 9678
spec 9667 9565 9679
= 7 436
imp 9681 89
all 9682
imp 9683 89
* 6 564
s 9685
* 9686 1
= 9687 9657
imp 9688 89
all 9689
imp 9690 89
imp 9684 9691
spec 9692 5 2926
mp 1683 9693 2926
mp 9653 9680 9694
mp 9549 9649 9695
intro 9696
intro 9697
gen 9698
gen 9699
mp 9371 9545 9700
intro 9701
mp 9374 9380 9702
intro 9703
mp 9342 2926 9704
intro 9705
gen 9706
mp 9301 9324 9707
intro 9708
dne 9709
intro 9710
intro 9711
intro 9712
gen 9713
gen 9714
gen 9715
gen 9716
mp 1722 9284 9717
intro 9718
mp 262 2926 2926
intro 9720
intro 9721
mp 270 2926 9722
intro 9723
dne 9724
mp 262 2926 9725
mp 268 2926 2926
intro 9727
intro 9728
mp 270 2926 9729
intro 9730
dne 9731
+ 436 17
= 9733 9325
imp 9734 89
all 9735
imp 9736 89
= 8515 17
imp 9738 89
all 9739
+ 7955 127
= 1050 9741
imp 9742 89
all 9743
imp 9744 89
* 8 7915
+ 9746 112
= 9733 9747
spec 9743 8 2926
* 18 7950
+ 9750 127
= 7608 9751
* 5 7915
+ 9753 112
= 1 564
refl 436
law 9756
subst 9755 436 9754 2926 9757
* 17 7950
+ 9759 127
+ 9760 1
= 9761 9751
= 1 112
* 7950 5
= 1 9764
refl 8515
law 9766
subst 9765 8515 17 2926 9767
refl 17
law 9769
subst 9763 17 8515 9768 9770
+ 9760 9764
= 9772 1
* 127 251
* 1 9774
* 1 251
* 5 9774
* 5 251
+ 9778 112
+ 9777 9779
+ 5 9780
+ 9776 9781
+ 9775 9782
+ 1 9783
= 1 9751
= 9751 1
+ 9777 9778
+ 5 9787
+ 9776 9788
+ 9775 9789
+ 1 9790
+ 9791 112
* 251 436
* 5 9793
* 5 436
* 17 9793
* 17 436
+ 9796 9797
+ 17 9798
+ 9795 9799
+ 9794 9800
+ 5 9801
+ 9802 127
= 9803 1
+ 9790 112
+ 1 9805
+ 9801 127
+ 5 9807
= 9808 8
= 9807 1
+ 9789 112
+ 9775 9811
+ 9800 127
+ 9794 9813
+ 9794 1
= 9814 9815
= 9813 1
+ 9788 112
+ 9776 9818
+ 9799 127
+ 9795 9820
+ 9795 1
= 9821 9822
= 9820 1
+ 9787 112
+ 5 9825
+ 9798 127
+ 17 9827
= 9828 25
+ 9798 1
+ 9797 1
+ 9796 9831
= 9830 9832
* 436 564
* 112 9834
+ 9835 5
+ 9836 1
+ 9835 8
= 9837 9838
all 9839
spec 23 9777 2926
spec 9840 9778 9841
spec 9833 112 9842
refl 9826
law 9844
subst 9829 9825 9780 9843 9845
+ 9799 1
+ 17 9830
= 9847 9848
+ 112 8
= 159 9850
all 9851
spec 23 5 2926
spec 9852 9787 9853
spec 9849 112 9854
subst 9824 9826 9781 9846 9855
refl 9819
law 9857
subst 9823 9818 9781 9856 9858
+ 9800 1
+ 9795 9847
= 9860 9861
* 17 564
+ 9863 5
+ 9864 1
+ 9863 8
= 9865 9866
all 9867
spec 23 9776 2926
spec 9868 9788 9869
spec 9862 112 9870
subst 9817 9819 9782 9859 9871
refl 9812
law 9873
subst 9816 9811 9782 9872 9874
+ 9801 1
+ 9794 9860
= 9876 9877
* 17 9834
+ 9879 5
+ 9880 1
+ 9879 8
= 9881 9882
all 9883
spec 23 9775 2926
spec 9884 9789 9885
spec 9878 112 9886
subst 9810 9812 9783 9875 9887
refl 9806
law 9889
subst 9809 9805 9783 9888 9890
+ 9802 1
+ 5 9876
= 9892 9893
spec 23 1 2926
spec 22 9790 9895
spec 9894 112 9896
subst 9804 9806 9784 9891 9897
= 9751 8690
= 9750 1
+ 9774 251
+ 51 9901
* 13 9902
+ 5 17
+ 9793 436
+ 51 9905
* 9904 9906
= 9907 1
+ 9775 9776
+ 1 9909
+ 9910 9788
+ 9794 9795
+ 5 9912
+ 9913 9799
= 9914 1
+ 9909 9788
+ 1 9916
+ 9912 9799
+ 5 9918
= 9919 8
+ 9912 1
+ 9794 9822
= 9921 9922
spec 9884 9776 9885
spec 9923 9788 9924
refl 9917
law 9926
subst 9920 9916 9790 9925 9927
+ 9913 1
+ 5 9921
= 9929 9930
spec 22 9909 9895
spec 9931 9788 9932
subst 9915 9917 9791 9928 9933
* 1 9902
* 5 9902
+ 9935 9936
* 5 9906
* 17 9906
+ 9938 9939
= 9940 1
+ 9910 9936
+ 9913 9939
= 9943 9929
= 9939 1
* 5 9901
+ 5427 9946
* 17 51
* 17 9905
+ 9948 9949
= 9950 1
+ 5 9946
+ 17 9949
= 9953 25
+ 9793 1
* 17 9955
+ 9796 70
= 9956 9957
* 112 8
+ 148 1442
= 9959 9960
all 9961
spec 74 5 2926
spec 9962 9774 9963
spec 9958 251 9964
refl 9952
law 9966
subst 9954 9946 9787 9965 9967
+ 1 9949
= 9950 9969
spec 53 5 2926
refl 9947
law 9972
subst 9970 5427 5 9971 9973
subst 9951 9952 9788 9968 9974
* 17 216
+ 9948 70
= 9976 9977
spec 9962 51 9963
spec 9978 9901 9979
subst 9945 9947 9788 9975 9980
refl 9942
law 9982
subst 9944 9936 9788 9981 9983
+ 1 9939
= 9940 9985
= 9938 1
* 1 9901
+ 52 9988
* 5 9905
+ 5427 9990
= 9991 1
+ 1 9988
+ 5 9990
= 9994 8
* 5 9955
+ 9794 59
= 9996 9997
spec 74 1 2926
spec 73 9774 9999
spec 9998 251 10000
refl 9993
law 10002
subst 9995 9988 9909 10001 10003
+ 1 9990
= 9991 10005
refl 9989
law 10007
subst 10006 52 1 5430 10008
subst 9992 9993 9910 10004 10009
* 5 216
+ 5427 59
= 10011 10012
spec 73 51 9999
spec 10013 9901 10014
subst 9987 9989 9910 10010 10015
refl 9937
law 10017
subst 9986 9935 9910 10016 10018
subst 9941 9942 9911 9984 10019
* 9904 1
+ 59 70
= 10021 10022
spec 80 1 2926
spec 79 5 10024
spec 10023 9902 10025
subst 9908 9937 9911 10020 10026
subst 9908 9911 9791 9934 10027
* 13 7915
* 9904 7950
= 10030 10021
= 7950 1
+ 9901 51
+ 9905 51
= 10034 1
+ 51 251
+ 9774 10036
+ 9793 216
+ 51 9955
= 10038 10039
+ 9834 8
+ 9834 1
+ 5 10042
= 10041 10043
all 10044
spec 34 9774 2926
spec 10045 51 10046
spec 10040 251 10047
+ 251 51
+ 9774 10049
+ 436 51
+ 9793 10051
= 10052 9955
+ 1 436
= 714 10054
spec 15 251 2926
spec 10055 51 10056
refl 10050
law 10058
subst 10053 10049 10036 10057 10059
+ 9905 1
+ 9793 714
= 10061 10062
+ 9834 5
+ 10064 1
= 10065 10041
all 10066
spec 23 9774 2926
spec 10067 251 10068
spec 10063 51 10069
subst 10035 10050 10037 10060 10070
subst 10035 10037 9902 10048 10071
s 9901
= 1 10034
+ 9901 0
s 10075
+ 9905 0
s 10077
= 10078 193
add0 9901
law 10080
refl 10076
law 10082
subst 10079 10075 9901 10081 10083
addS 9901 0
law 10085
subst 10035 10076 10073 10084 10086
refl 10033
law 10088
subst 10074 10033 10073 10087 10089
= 7950 193
= 7949 1
* 4227 251
* 10036 436
= 10094 1
+ 251 9774
spec 10055 9774 10056
+ 2941 9774
+ 2949 9793
+ 1 9793
= 10099 10100
spec 56 251 2926
refl 10098
law 10103
subst 10101 2941 251 10102 10104
* 10036 1
* 251 1
+ 55 10107
= 10106 10108
* 3551 1
+ 55 59
= 10110 10111
all 10112
spec 80 51 2926
spec 10113 127 10114
spec 10109 251 10115
subst 10095 10098 10096 10105 10116
subst 10095 10096 9901 10097 10117
* 1 436
= 7949 10119
= 252 1
+ 127 51
= 297 8694
spec 15 127 2926
spec 10123 51 10124
= 1 10049
= 10049 1
s 5159
+ 251 0
s 10129
= 10130 193
add0 127
law 10132
refl 10128
law 10134
subst 10131 5159 127 10133 10135
addS 127 0
law 10137
subst 10127 10128 234 10136 10138
refl 10122
law 10140
subst 10126 10122 234 10139 10141
subst 10121 10122 4227 10125 10142
refl 7914
law 10144
subst 10120 234 4227 10143 10145
subst 10092 10093 9901 10118 10146
refl 7915
law 10148
subst 10091 7914 9901 10147 10149
subst 10032 10073 10033 10090 10150
subst 10032 10033 9902 10072 10151
refl 10029
law 10153
subst 10031 7915 9902 10152 10154
= 9750 7955
spec 9266 1 9267
refl 9746
law 10158
subst 10156 8 13 10157 10159
subst 9900 10029 9903 10155 10160
subst 9900 9903 9791 10028 10161
refl 9747
law 10163
subst 9899 9746 9791 10162 10164
subst 9786 9792 9784 9898 10165
subst 9785 9747 9784 10166 10164
+ 9781 9910
+ 9797 127
+ 9796 10169
+ 17 10170
+ 10171 9913
= 10172 1
+ 9776 9780
+ 9775 10174
+ 1 10175
+ 5 10176
+ 9795 10170
+ 9794 10178
+ 5 10179
+ 17 10180
= 10181 1
+ 5 10175
+ 1 10183
+ 17 10179
+ 5 10185
= 10186 8
= 10185 1
+ 5 10174
+ 9775 10189
+ 17 10178
+ 9794 10191
= 10192 9815
+ 17 9822
+ 9795 25
= 10194 10195
+ 5 113
= 9850 10197
all 10198
spec 34 5 2926
spec 10199 9776 10200
spec 10196 9780 10201
refl 10190
law 10203
subst 10193 10189 9782 10202 10204
+ 17 9815
+ 9794 25
= 10206 10207
spec 10199 9775 10200
spec 10208 10174 10209
subst 10188 10190 9783 10205 10210
refl 10184
law 10212
subst 10187 10183 9783 10211 10213
spec 10199 1 10200
spec 32 10175 10215
subst 10182 10184 9784 10214 10216
+ 9780 9910
+ 5 10218
+ 10170 9913
+ 17 10220
= 10221 25
= 10220 1
+ 9776 9779
+ 9775 10224
+ 1 10225
+ 9777 10226
+ 9795 10169
+ 9794 10228
+ 5 10229
+ 9796 10230
= 10231 1
+ 9777 10225
+ 1 10233
+ 9796 10229
+ 5 10235
= 10236 8
= 10235 1
+ 9777 10224
+ 9775 10239
+ 9796 10228
+ 9794 10241
= 10242 9815
+ 9796 9822
+ 9796 1
+ 9795 10245
= 10244 10246
+ 9835 1
+ 5 10248
= 9838 10249
all 10250
spec 34 9777 2926
spec 10251 9776 10252
spec 10247 9779 10253
refl 10240
law 10255
subst 10243 10239 10174 10254 10256
+ 9796 9815
+ 9794 10245
= 10258 10259
spec 10251 9775 10252
spec 10260 10224 10261
subst 10238 10240 10175 10257 10262
refl 10234
law 10264
subst 10237 10233 10175 10263 10265
+ 9796 8
+ 5 10245
= 10267 10268
spec 10251 1 10252
spec 10269 10225 10270
subst 10232 10234 10176 10266 10271
+ 9779 9910
+ 9777 10273
+ 10169 9913
+ 9796 10275
= 10276 10245
= 10275 1
+ 9776 112
+ 9775 10279
+ 1 10280
+ 9778 10281
+ 9795 127
+ 9794 10283
+ 5 10284
+ 9797 10285
= 10286 1
+ 9778 10280
+ 1 10288
+ 9797 10284
+ 5 10290
= 10291 8
= 10290 1
+ 9778 10279
+ 9775 10294
+ 9797 10283
+ 9794 10296
= 10297 9815
+ 9797 9822
+ 9795 9831
= 10299 10300
* 112 564
+ 10302 8
+ 10302 1
+ 5 10304
= 10303 10305
all 10306
spec 34 9778 2926
spec 10307 9776 10308
spec 10301 112 10309
refl 10295
law 10311
subst 10298 10294 10224 10310 10312
+ 9797 9815
+ 9794 9831
= 10314 10315
spec 10307 9775 10308
spec 10316 10279 10317
subst 10293 10295 10225 10313 10318
refl 10289
law 10320
subst 10292 10288 10225 10319 10321
+ 9797 8
+ 5 9831
= 10323 10324
spec 10307 1 10308
spec 10325 10280 10326
subst 10287 10289 10226 10322 10327
+ 112 9910
+ 9778 10329
+ 127 9913
+ 9797 10331
= 10332 9831
= 10331 1
+ 112 9909
+ 1 10335
+ 127 9912
+ 5 10337
= 10338 8
= 10337 1
+ 112 9776
+ 9775 10341
+ 127 9795
+ 9794 10343
= 10344 9815
= 128 8690
spec 15 112 2926
spec 10346 9776 10347
refl 10342
law 10349
subst 10345 10341 10279 10348 10350
+ 127 9815
+ 9794 128
= 10352 10353
+ 251 8
+ 5 297
= 10355 10356
all 10357
spec 34 112 2926
spec 10358 9775 10359
spec 10354 9776 10360
subst 10340 10342 10280 10351 10361
refl 10336
law 10363
subst 10339 10335 10280 10362 10364
+ 127 8
+ 5 128
= 10366 10367
spec 10358 1 10359
spec 10368 9909 10369
subst 10334 10336 10281 10365 10370
refl 10330
law 10372
subst 10333 10329 10281 10371 10373
+ 10169 1
+ 9797 128
= 10375 10376
+ 10302 5
+ 10378 1
= 10379 10303
all 10380
spec 23 9778 2926
spec 10381 112 10382
spec 10377 9910 10383
subst 10278 10330 10282 10374 10384
subst 10278 10282 10226 10328 10385
refl 10274
law 10387
subst 10277 10273 10226 10386 10388
+ 10170 1
+ 9796 10375
= 10390 10391
spec 9840 9779 9841
spec 10392 9910 10393
subst 10223 10274 10227 10389 10394
subst 10223 10227 10176 10272 10395
refl 10219
law 10397
subst 10222 10218 10176 10396 10398
+ 10171 1
+ 17 10390
= 10400 10401
spec 9852 9780 9853
spec 10402 9910 10403
subst 10173 10219 10177 10399 10404
subst 10173 10177 9784 10217 10405
+ 9781 8515
+ 10171 9764
= 10408 10400
= 9764 1
* 9902 1
* 9906 5
= 10412 1
* 9901 1
+ 55 10414
* 9905 5
+ 217 10416
= 10417 1
+ 1 10414
+ 5 10416
= 10420 8
= 10416 1
* 9774 1
+ 10423 10107
* 9793 5
* 436 5
+ 10425 10426
= 10427 1
+ 9775 10107
+ 9794 10426
= 10430 9815
* 436 1
= 10432 10119
spec 66 251 2926
spec 10433 1 10434
refl 10429
law 10436
subst 10431 10107 9776 10435 10437
+ 1 10426
= 10427 10439
= 10425 1
* 127 9776
* 251 9795
= 10443 1
* 3303 251
* 9778 1
* 5 10107
= 10446 10447
spec 86 1 2926
spec 85 127 10449
spec 10448 251 10450
* 127 1
* 10452 251
* 251 5
* 10454 436
= 10455 10119
= 10107 9776
spec 66 127 2926
spec 10457 1 10458
refl 10453
law 10460
subst 10456 10452 3303 10459 10461
= 1 10455
* 10454 1
* 251 59
= 10464 10465
* 10426 1
* 436 59
= 10467 10468
all 10469
spec 86 127 2926
spec 10470 1 10471
spec 10466 251 10472
subst 10463 10453 10442 10473 10461
subst 10444 10453 10445 10462 10474
subst 10444 10445 9775 10451 10475
* 127 10107
* 251 10426
= 10478 10107
refl 10477
law 10480
subst 10479 10107 9776 10435 10481
* 9793 1
* 251 10432
= 10483 10484
spec 10470 251 10471
spec 10485 1 10486
subst 10441 10477 10442 10482 10487
subst 10441 10442 9775 10476 10488
refl 10424
law 10490
subst 10440 10423 9775 10489 10491
subst 10428 10429 9909 10438 10492
* 9905 1
+ 10483 10432
= 10494 10495
* 10064 1
* 9834 1
+ 10498 59
= 10497 10499
all 10500
spec 80 9774 2926
spec 10501 251 10502
spec 10496 1 10503
subst 10422 10424 9909 10493 10504
refl 10419
law 10506
subst 10421 10414 9909 10505 10507
+ 1 10416
= 10417 10509
refl 10415
law 10511
subst 10510 55 1 5738 10512
subst 10418 10419 9910 10508 10513
* 9906 1
+ 55 10494
= 10515 10516
spec 10113 9901 10114
spec 10517 1 10518
subst 10413 10415 9910 10514 10519
= 9764 64
subst 10521 7915 9902 10152 9767
subst 10410 10411 9910 10520 10522
refl 10407
law 10524
subst 10409 8515 9910 10523 10525
+ 1 9764
= 9772 10527
= 9760 1
= 9760 8690
= 9759 1
= 9759 70
refl 9753
law 10533
subst 10532 7915 9902 10152 10534
subst 10531 9936 9788 9981 10535
refl 9754
law 10537
subst 10530 9753 9788 10536 10538
subst 10529 9818 9781 9856 10539
+ 9754 8515
refl 10541
law 10542
subst 10528 9754 9781 10540 10543
subst 9773 10407 10168 10526 10544
subst 9773 10168 9784 10406 10545
subst 9773 9784 9747 10167 10546
subst 9762 8515 17 9771 10547
subst 9752 9754 436 9758 10548
mp 9748 9749 10549
intro 10550
mp 9745 2926 10551
intro 10552
gen 10553
mp 9740 2926 10554
intro 10555
dne 10556
mp 9737 2926 10557
intro 10558
gen 10559
mp 267 9732 10560
intro 10561
dne 10562
mp 1651 9726 10563
intro 10564
intro 10565
intro 10566
gen 10567
gen 10568
gen 10569
gen 10570
gen 10571
mp 1661 9719 10572
intro 10573
* 127 112
+ 10575 17
* 1832 10576
+ 112 10577
= 10578 1
* 5 112
* 1 10580
* 17 112
* 1 10582
* 112 112
* 17 10584
* 1 10585
+ 17 10582
+ 5 10587
+ 10586 10588
+ 10583 10589
+ 10581 10590
+ 64 10591
* 5 10576
+ 10593 112
* 10594 234
+ 10595 17
= 1 10596
= 10596 1
+ 10586 10587
+ 10583 10599
+ 10581 10600
+ 64 10601
+ 10602 5
* 5 17
* 17 127
* 5 10605
* 112 127
* 5 10607
* 127 127
* 112 10609
* 5 10610
+ 112 10607
+ 10611 10612
+ 10608 10613
+ 10606 10614
+ 10604 10615
+ 10616 17
= 10617 1
+ 10601 5
+ 64 10619
+ 10615 17
+ 10604 10621
+ 10604 1
= 10622 10623
= 10621 1
+ 10600 5
+ 10581 10626
+ 10614 17
+ 10606 10628
+ 10606 1
= 10629 10630
= 10628 1
+ 10599 5
+ 10583 10633
+ 10613 17
+ 10608 10635
+ 10608 1
= 10636 10637
= 10635 1
+ 10587 5
+ 10586 10640
+ 10612 17
+ 10611 10642
+ 10611 1
= 10643 10644
= 10642 1
+ 5 10582
+ 17 10647
+ 112 25
+ 17 113
= 10649 10650
all 10368
spec 34 17 2926
spec 10652 5 10653
spec 10651 10582 10654
+ 10582 5
+ 17 10656
+ 10607 17
+ 112 10658
= 10659 113
+ 10607 1
+ 1 10607
= 10661 10662
spec 15 10582 2926
spec 10663 5 10664
refl 10657
law 10666
subst 10660 10656 10647 10665 10667
+ 10612 1
+ 112 10661
= 10669 10670
+ 7424 1
= 10672 10366
all 10673
spec 23 17 2926
spec 10674 10582 10675
spec 10671 5 10676
subst 10646 10657 10648 10668 10677
subst 10646 10648 10588 10655 10678
refl 10641
law 10680
subst 10645 10640 10588 10679 10681
+ 10613 1
+ 10611 10669
= 10683 10684
* 251 251
* 127 10686
* 17 10687
+ 10688 5
+ 10689 1
+ 10688 8
= 10690 10691
all 10692
spec 23 10586 2926
spec 10693 10587 10694
spec 10685 5 10695
subst 10639 10641 10589 10682 10696
refl 10634
law 10698
subst 10638 10633 10589 10697 10699
+ 10614 1
+ 10608 10683
= 10701 10702
* 17 9774
+ 10704 5
+ 10705 1
+ 10704 8
= 10706 10707
all 10708
spec 23 10583 2926
spec 10709 10599 10710
spec 10703 5 10711
subst 10632 10634 10590 10700 10712
refl 10627
law 10714
subst 10631 10626 10590 10713 10715
+ 10615 1
+ 10606 10701
= 10717 10718
* 112 251
* 17 10720
+ 10721 5
+ 10722 1
+ 10721 8
= 10723 10724
all 10725
spec 23 10581 2926
spec 10726 10600 10727
spec 10719 5 10728
subst 10625 10627 10591 10716 10729
refl 10620
law 10731
subst 10624 10619 10591 10730 10732
+ 10616 1
+ 10604 10717
= 10734 10735
+ 10656 1
+ 10582 8
= 10737 10738
all 10739
spec 23 64 2926
spec 10740 10601 10741
spec 10736 5 10742
subst 10618 10620 10592 10733 10743
= 10596 42
= 10595 1
+ 10583 17
+ 64 10747
* 10748 3801
+ 10608 112
+ 10604 10750
* 10751 4227
= 10752 1
+ 64 10581
+ 10754 10600
+ 10604 10606
+ 10756 1
+ 10604 10630
= 10757 10758
spec 10740 10581 10741
spec 10759 10600 10760
* 64 3801
* 10747 3801
+ 10762 10763
* 10604 4227
* 10750 4227
+ 10765 10766
= 10767 1
+ 10754 10763
+ 10756 10766
= 10770 10757
= 10766 1
+ 10583 10586
+ 10773 10587
+ 10608 10611
+ 10775 1
+ 10608 10644
= 10776 10777
spec 10709 10586 10710
spec 10778 10587 10779
* 10583 3801
* 17 3801
+ 10781 10782
* 10608 4227
* 112 4227
+ 10784 10785
= 10786 1
+ 10773 10782
+ 10775 10785
= 10789 10776
= 10785 1
+ 9948 10582
* 112 51
+ 10793 10607
= 10794 10662
spec 53 17 2926
refl 10792
law 10797
subst 10795 9948 17 10796 10798
* 112 216
+ 10793 1442
= 10800 10801
* 127 8
* 127 5
+ 10804 10452
= 10803 10805
all 10806
spec 74 17 2926
spec 10807 51 10808
spec 10802 112 10809
subst 10791 10792 10587 10799 10810
refl 10788
law 10812
subst 10790 10782 10587 10811 10813
+ 1 10785
= 10786 10815
= 10784 1
* 10583 51
* 10583 112
+ 10818 10819
* 10608 51
* 10608 127
+ 10821 10822
= 10823 1
+ 10583 10819
+ 10608 10822
= 10826 10637
= 10822 1
* 10582 112
* 1 10829
* 10607 127
* 5 10831
= 10832 59
* 10607 1
* 112 10452
= 10834 10835
* 10804 1
* 127 59
= 10837 10838
all 10839
spec 86 17 2926
spec 10840 112 10841
spec 10836 112 10842
refl 10830
law 10844
subst 10833 10829 10585 10843 10845
* 10608 1
* 5 10834
= 10847 10848
spec 85 10582 10449
spec 10849 112 10850
subst 10828 10830 10586 10846 10851
refl 10825
law 10853
subst 10827 10819 10586 10852 10854
+ 1 10822
= 10823 10856
spec 53 10583 2926
refl 10820
law 10859
subst 10857 10818 10583 10858 10860
subst 10824 10825 10773 10855 10861
* 10608 216
+ 10821 10847
= 10863 10864
* 10704 8
* 10704 5
* 10704 1
+ 10867 10868
= 10866 10869
all 10870
spec 74 10583 2926
spec 10871 51 10872
spec 10865 112 10873
subst 10817 10820 10773 10862 10874
refl 10783
law 10876
subst 10816 10781 10773 10875 10877
subst 10787 10788 10774 10814 10878
* 10750 1
+ 10847 1442
= 10880 10881
* 10705 1
+ 10868 59
= 10883 10884
all 10885
spec 80 10583 2926
spec 10886 17 10887
spec 10882 3801 10888
subst 10772 10783 10774 10879 10889
subst 10772 10774 10600 10780 10890
refl 10769
law 10892
subst 10771 10763 10600 10891 10893
+ 1 10766
= 10767 10895
= 10765 1
* 64 51
* 64 112
+ 10898 10899
* 10604 51
* 10604 127
+ 10901 10902
= 10903 1
+ 64 10899
+ 10604 10902
= 10906 10623
* 10604 1
* 5 70
= 10908 10909
spec 85 5 10449
spec 10910 112 10911
refl 10905
law 10913
subst 10907 10899 10581 10912 10914
+ 1 10902
= 10903 10916
spec 53 64 2926
refl 10900
law 10919
subst 10917 10898 64 10918 10920
subst 10904 10905 10754 10915 10921
* 10604 216
+ 10901 10908
= 10923 10924
* 10582 8
* 10582 5
* 10582 1
+ 10927 10928
= 10926 10929
all 10930
spec 74 64 2926
spec 10931 51 10932
spec 10925 112 10933
subst 10897 10900 10754 10922 10934
refl 10764
law 10936
subst 10896 10762 10754 10935 10937
subst 10768 10769 10755 10894 10938
* 10751 1
+ 10908 10880
= 10940 10941
* 10656 1
+ 10928 59
= 10943 10944
all 10945
spec 80 64 2926
spec 10946 10747 10947
spec 10942 3801 10948
subst 10753 10764 10755 10939 10949
subst 10753 10755 10602 10761 10950
* 10748 232
* 10751 234
= 10953 10940
= 234 1
+ 112 51
spec 10346 51 10347
= 1 10122
= 10122 1
s 5081
= 10128 193
add0 112
law 10962
refl 10960
law 10964
subst 10961 5081 112 10963 10965
addS 112 0
law 10967
subst 10959 10960 232 10966 10968
refl 10956
law 10970
subst 10958 10956 232 10969 10971
subst 10955 10956 3801 10957 10972
refl 10952
law 10974
subst 10954 232 3801 10973 10975
* 1 234
= 10595 10977
= 10594 1
+ 64 10583
+ 10980 17
+ 10604 10608
+ 10982 1
+ 10604 10637
= 10983 10984
spec 10740 10583 10741
spec 10985 17 10986
= 10594 7608
= 10593 1
* 1 10647
* 5 25
+ 10604 59
= 10991 10992
spec 73 5 9999
spec 10993 10582 10994
= 10593 59
= 10576 1
= 10576 42
= 10452 3303
spec 66 112 2926
spec 10999 17 11000
refl 1630
law 11002
subst 10998 1536 10582 11001 11003
subst 10997 10656 10647 10665 11004
refl 1633
law 11006
subst 10996 1630 10647 11005 11007
subst 10989 10990 10980 10995 11008
refl 1634
law 11010
subst 10988 1633 10980 11009 11011
subst 10979 10981 10748 10987 11012
refl 1635
law 11014
subst 10978 1634 10748 11013 11015
subst 10746 10952 10749 10976 11016
subst 10746 10749 10602 10951 11017
refl 1636
law 11019
subst 10745 1635 10602 11018 11020
subst 10598 10603 10592 10744 11021
subst 10597 1636 10592 11022 11020
+ 10586 10647
+ 10583 11024
+ 10581 11025
+ 64 11026
+ 17 11027
+ 17 10607
+ 10611 11029
+ 10608 11030
+ 10606 11031
+ 10604 11032
+ 112 11033
= 11034 1
+ 17 11026
+ 64 11036
+ 112 11032
+ 10604 11038
= 11039 10623
= 11038 1
+ 17 11025
+ 10581 11042
+ 112 11031
+ 10606 11044
= 11045 10630
= 11044 1
+ 17 11024
+ 10583 11048
+ 112 11030
+ 10608 11050
= 11051 10637
= 11050 1
+ 10586 10648
+ 112 11029
+ 10611 11055
= 11056 10644
refl 11054
law 11058
subst 11057 10648 10588 10655 11059
+ 112 10644
+ 10611 113
= 11061 11062
spec 10652 10586 10653
spec 11063 10647 11064
subst 11053 11054 10589 11060 11065
refl 11049
law 11067
subst 11052 11048 10589 11066 11068
+ 112 10637
+ 10608 113
= 11070 11071
spec 10652 10583 10653
spec 11072 11024 11073
subst 11047 11049 10590 11069 11074
refl 11043
law 11076
subst 11046 11042 10590 11075 11077
+ 112 10630
+ 10606 113
= 11079 11080
spec 10652 10581 10653
spec 11081 11025 11082
subst 11041 11043 10591 11078 11083
refl 11037
law 11085
subst 11040 11036 10591 11084 11086
+ 112 10623
+ 10604 113
= 11088 11089
spec 10652 64 10653
spec 11090 11026 11091
subst 11035 11037 10592 11087 11092
= 10578 113
= 10577 1
* 1 112
+ 1 11096
+ 51 11097
* 11098 10647
* 5 127
+ 5 11100
+ 51 11101
* 11102 11029
= 11103 1
+ 10581 10773
+ 64 11105
+ 10647 11106
+ 10606 10775
+ 10604 11108
+ 11029 11109
= 11110 1
+ 10586 10582
+ 10583 11112
+ 10581 11113
+ 64 11114
+ 5 11115
+ 10611 10607
+ 10608 11117
+ 10606 11118
+ 10604 11119
+ 17 11120
= 11121 1
+ 5 11114
+ 64 11123
+ 17 11119
+ 10604 11125
= 11126 10623
= 11125 1
+ 5 11113
+ 10581 11129
+ 17 11118
+ 10606 11131
= 11132 10630
= 11131 1
+ 5 11112
+ 10583 11135
+ 17 11117
+ 10608 11137
= 11138 10637
+ 17 10644
+ 10611 25
= 11140 11141
spec 10199 10586 10200
spec 11142 10582 11143
refl 11136
law 11145
subst 11139 11135 11024 11144 11146
+ 17 10637
+ 10608 25
= 11148 11149
spec 10199 10583 10200
spec 11150 11112 11151
subst 11134 11136 11025 11147 11152
refl 11130
law 11154
subst 11133 11129 11025 11153 11155
+ 17 10630
+ 10606 25
= 11157 11158
spec 10199 10581 10200
spec 11159 11113 11160
subst 11128 11130 11026 11156 11161
refl 11124
law 11163
subst 11127 11123 11026 11162 11164
+ 17 10623
+ 10604 25
= 11166 11167
spec 10199 64 10200
spec 11168 11114 11169
subst 11122 11124 11027 11165 11170
+ 10582 11106
+ 5 11172
+ 10607 11109
+ 17 11174
= 11175 25
= 11174 1
+ 10582 11105
+ 64 11178
+ 10607 11108
+ 10604 11180
= 11181 10623
= 11180 1
+ 10582 10773
+ 10581 11184
+ 10607 10775
+ 10606 11186
= 11187 10630
= 11186 1
+ 10582 10586
+ 10583 11190
+ 10607 10611
+ 10608 11192
= 11193 10637
spec 10663 10586 10664
refl 11191
law 11196
subst 11194 11190 11112 11195 11197
+ 10607 10637
+ 10608 10661
= 11199 11200
+ 9774 8
+ 9774 1
+ 5 11203
= 11202 11204
all 11205
spec 34 10582 2926
spec 11206 10583 11207
spec 11201 10586 11208
subst 11189 11191 11113 11198 11209
refl 11185
law 11211
subst 11188 11184 11113 11210 11212
+ 10607 10630
+ 10606 10661
= 11214 11215
spec 11206 10581 11207
spec 11216 10773 11217
subst 11183 11185 11114 11213 11218
refl 11179
law 11220
subst 11182 11178 11114 11219 11221
+ 10607 10623
+ 10604 10661
= 11223 11224
spec 11206 64 11207
spec 11225 11105 11226
subst 11177 11179 11115 11222 11227
refl 11173
law 11229
subst 11176 11172 11115 11228 11230
+ 11029 1
+ 17 10661
= 11232 11233
spec 9852 10582 9853
spec 11234 11106 11235
subst 11111 11173 11116 11231 11236
subst 11111 11116 11027 11171 11237
* 51 10647
* 11097 10647
+ 11239 11240
* 51 11029
* 11101 11029
+ 11242 11243
= 11244 1
+ 10647 11240
+ 11029 11243
= 11247 11232
= 11243 1
+ 10581 10586
+ 10980 11250
+ 10606 10611
+ 10982 11252
= 11253 1
+ 10583 11250
+ 64 11255
+ 10608 11252
+ 10604 11257
= 11258 10623
+ 10608 10630
+ 10606 10637
= 11260 11261
+ 10704 1
+ 5 11263
= 10707 11264
all 11265
spec 34 10583 2926
spec 11266 10581 11267
spec 11262 10586 11268
refl 11256
law 11270
subst 11259 11255 11105 11269 11271
spec 10985 11250 10986
subst 11254 11256 11106 11272 11273
* 11096 10647
+ 10990 11275
* 5 11029
* 11100 11029
+ 11277 11278
= 11279 1
+ 10980 11275
+ 10982 11278
= 11282 10983
= 11278 1
* 11096 5
* 11096 10582
+ 11285 11286
* 11100 17
* 11100 10607
+ 11288 11289
= 11290 1
+ 10581 11286
+ 10606 11289
= 11293 10630
= 11289 1
* 112 10582
* 1 11296
* 127 10607
* 5 11298
= 11299 59
= 11298 1
* 1536 112
* 10575 127
= 11303 3303
refl 11302
law 11305
subst 11304 1536 10582 11001 11306
= 1 11303
* 10575 1
* 127 1442
= 11309 11310
all 10466
spec 86 112 2926
spec 11312 17 11313
spec 11311 112 11314
subst 11308 11302 11296 11315 11306
subst 11301 11302 10829 11307 11316
subst 11301 10829 10585 10843 11317
refl 11297
law 11319
subst 11300 11296 10585 11318 11320
* 11100 1
* 5 10452
= 11322 11323
spec 85 112 10449
spec 11324 10582 11325
subst 11295 11297 10586 11321 11326
refl 11292
law 11328
subst 11294 11286 10586 11327 11329
+ 1 11289
= 11290 11331
= 11288 1
* 1 148
* 5 146
= 11335 59
spec 10999 5 11000
refl 11334
law 11338
subst 11336 148 10580 11337 11339
spec 11324 5 11325
subst 11333 11334 10581 11340 11341
refl 11287
law 11343
subst 11332 11285 10581 11342 11344
subst 11291 11292 11250 11330 11345
* 11100 25
+ 11288 11322
= 11347 11348
* 17 251
* 11350 8
* 11350 5
* 11350 1
+ 11352 11353
= 11351 11354
all 11355
spec 74 11096 2926
spec 11356 5 11357
spec 11349 10582 11358
subst 11284 11287 11250 11346 11359
refl 11281
law 11361
subst 11283 11275 11250 11360 11362
+ 1 11278
= 11279 11364
refl 11276
law 11366
subst 11365 10990 10980 10995 11367
subst 11280 11281 11251 11363 11368
* 11101 1
+ 59 11322
= 11370 11371
spec 79 11096 10024
spec 11372 10647 11373
subst 11249 11276 11251 11369 11374
subst 11249 11251 11106 11274 11375
refl 11246
law 11377
subst 11248 11240 11106 11376 11378
+ 1 11243
= 11244 11380
= 11242 1
* 51 10582
+ 217 11383
* 51 10607
+ 999 11385
= 11386 1
+ 5 11383
+ 17 11385
= 11389 25
spec 56 10582 2926
refl 11388
law 11392
subst 11390 11383 10582 11391 11393
+ 1 11385
= 11386 11395
spec 56 5 2926
refl 11384
law 11398
subst 11396 217 5 11397 11399
subst 11387 11388 10647 11394 11400
* 51 25
+ 999 55
= 11402 11403
* 51 8
+ 217 55
= 11405 11406
all 11407
spec 74 51 2926
spec 11408 5 11409
spec 11404 10582 11410
subst 11382 11384 10647 11401 11411
refl 11241
law 11413
subst 11381 11239 10647 11412 11414
subst 11245 11246 11107 11379 11415
* 11102 1
+ 55 11370
= 11417 11418
spec 10113 11097 10114
spec 11419 10647 11420
subst 11104 11241 11107 11416 11421
subst 11104 11107 11027 11238 11422
* 11098 1630
* 11102 10576
= 11425 11417
refl 11424
law 11427
subst 11426 1630 10647 11005 11428
* 1 10576
= 10577 11430
= 1832 1
+ 11097 51
+ 11101 51
= 11434 1
+ 51 11096
+ 1 11436
+ 5 216
= 11438 3553
spec 34 1 2926
spec 33 51 11440
spec 11439 11096 11441
+ 11096 51
+ 1 11443
+ 11100 51
+ 5 11445
= 11446 8
+ 11100 1
+ 1 11100
= 11448 11449
spec 15 11096 2926
spec 11450 51 11451
refl 11444
law 11453
subst 11447 11443 11436 11452 11454
+ 11101 1
+ 5 11448
= 11456 11457
spec 22 11096 9895
spec 11458 51 11459
subst 11435 11444 11437 11455 11460
subst 11435 11437 11098 11442 11461
s 11097
= 1 11434
+ 11097 0
s 11465
+ 11101 0
s 11467
= 11468 193
add0 11097
law 11470
refl 11466
law 11472
subst 11469 11465 11097 11471 11473
addS 11097 0
law 11475
subst 11435 11466 11463 11474 11476
refl 11433
law 11478
subst 11464 11433 11463 11477 11479
= 1832 193
= 1735 1
* 3801 1
* 4227 5
= 11484 1
+ 55 1442
+ 217 10804
= 11487 1
+ 1 1442
+ 5 10804
= 11490 8
spec 10999 1 11000
refl 11489
law 11493
subst 11491 1442 11096 11492 11494
+ 1 10804
= 11487 11496
refl 11486
law 11498
subst 11497 55 1 5738 11499
subst 11488 11489 11097 11495 11500
* 4227 1
+ 55 10452
= 11502 11503
spec 10113 112 10114
spec 11504 1 11505
subst 11485 11486 11097 11501 11506
= 1735 64
refl 1491
law 11509
subst 11508 232 3801 10973 11510
subst 11482 11483 11097 11507 11511
refl 1629
law 11513
subst 11481 1491 11097 11512 11514
subst 11432 11463 11433 11480 11515
subst 11432 11433 11098 11462 11516
refl 1631
law 11518
subst 11431 1629 11098 11517 11519
subst 11095 11424 11099 11429 11520
subst 11095 11099 11027 11423 11521
refl 1632
law 11523
subst 11094 1631 11027 11522 11524
subst 10579 11028 10592 11093 11525
subst 10579 10592 1636 11023 11526
gen 11527
gen 11528
gen 11529
gen 11530
mp 1641 10574 11531
intro 11532
imp 1610 9297
all 11534
imp 11535 89
all 11536
imp 11537 89
imp 204 11538
all 11539
spec 11539 1 2926
spec 92 1 2926
mp 92 11541 11542
intro 11543
imp 1490 9297
all 11545
imp 11546 89
all 11547
imp 11548 89
imp 1566 11549
imp 11539 11550
all 11551
imp 2086 1619
all 11553
imp 11554 89
all 11555
imp 11556 89
imp 97 11557
ind 11539
* 6 112
s 11560
* 11561 1
* 326 0
s 11563
= 11562 11564
imp 11565 89
all 11566
imp 11567 89
imp 2086 11568
all 11569
spec 11555 0 2926
spec 181 1 2926
imp 97 186
imp 1405 11573
= 233 17
imp 11575 89
all 11576
imp 11577 89
imp 108 6494
imp 11578 11579
all 11580
spec 125 193 2926
spec 11581 0 11582
spec 11574 1 11583
mp 2086 11584 2926
spec 97 1 2926
mp 97 11585 11586
mp 180 11572 11587
intro 11588
dne 11589
intro 11590
gen 11591
mp 11570 11571 11592
intro 11593
intro 11594
mp 11558 11559 11595
spec 8474 5 8475
mp 102 11597 8477
mp 1566 11598 2926
mp 204 2926 11599
= 7 234
imp 11601 89
all 11602
imp 11603 89
* 7950 17
s 11605
= 9307 11606
imp 11607 89
all 11608
imp 11609 89
imp 11604 11610
all 11611
imp 11612 89
all 11613
imp 11614 89
* 1571 5
= 11616 9514
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
all 11621
* 1685 5
= 11623 9525
imp 11624 89
all 11625
imp 11626 89
imp 11627 89
all 11628
imp 11629 89
imp 9288 11630
imp 5127 11631
imp 7948 11632
imp 7941 11633
imp 7492 7998
imp 1433 11635
all 11636
* 1851 5
s 9550
= 11638 11639
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
imp 1566 11646
imp 8079 11647
imp 11637 11648
imp 7994 11649
all 11650
= 216 564
imp 11652 89
all 11653
imp 11654 89
= 59 302
imp 11656 89
all 11657
imp 11658 89
imp 1551 11659
imp 1433 11660
all 11661
* 1883 5
* 7202 1
s 11664
= 11663 11665
imp 11666 89
all 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
imp 1566 11672
imp 1562 11673
imp 11662 11674
imp 11655 11675
all 11676
all 11677
spec 1587 112 2926
spec 11678 17 11679
spec 11651 17 11680
spec 11634 5 11681
mp 1547 11682 2926
mp 1558 11683 2926
spec 92 17 2926
mp 5050 11684 11685
mp 1904 11686 2926
* 9655 17
s 11688
= 9687 11689
imp 11690 89
all 11691
imp 11692 89
imp 256 11693
all 11694
imp 11695 89
all 11696
imp 11697 89
= 7 437
imp 11699 89
all 11700
imp 11701 89
* 8223 1
* 8254 17
s 11704
= 11703 11705
imp 11706 89
all 11707
imp 11708 89
imp 11702 11709
all 11710
imp 11711 89
all 11712
imp 11713 89
* 127 11689
+ 11715 17
* 9655 11716
s 11717
= 9687 11718
imp 11719 89
all 11720
imp 11721 89
imp 256 11722
all 11723
* 17 9514
+ 11725 1
spec 11712 11726 2926
* 1883 1
= 11728 5
imp 11729 89
all 11730
imp 11731 89
s 9764
* 9356 11733
* 112 11733
+ 11735 5
* 7950 11736
s 11737
= 1 11718
* 9655 1
s 11740
* 127 11741
+ 11742 1
* 9655 11743
s 11744
* 9657 11741
= 11745 11746
* 8254 1
s 11748
* 5 11749
+ 11750 1
* 8254 11751
s 11752
* 8254 5
s 11754
* 11755 11749
= 11753 11756
all 11757
spec 1598 7950 2926
spec 11758 112 11759
spec 11747 5 11760
refl 11738
law 11762
subst 11739 11738 11734 11761 11763
= 1 127
imp 11765 89
* 9657 11689
= 9687 11767
imp 11768 89
all 11769
imp 11770 89
* 8254 251
s 11772
= 11728 11773
imp 11774 89
all 11775
imp 11776 89
* 11773 5
= 11728 11778
imp 11779 89
all 11780
imp 11781 89
imp 11777 11782
= 9607 17
imp 11784 89
all 11785
imp 11786 89
= 9607 69
imp 11788 89
all 11789
imp 11790 89
imp 11787 11791
all 11792
* 193 436
s 11794
spec 1453 11795 2926
spec 11793 9356 11796
spec 11783 11733 11797
= 7 251
imp 11799 89
all 11800
imp 11801 89
= 11703 11773
imp 11803 89
all 11804
imp 11805 89
imp 9684 11806
spec 11807 1 2926
spec 209 127 9240
spec 1456 1 2926
spec 1455 127 11810
mp 256 11811 2926
mp 7348 11809 11812
mp 11766 11813 2926
mp 11802 11808 11814
mp 9691 11798 11815
mp 11771 2926 11816
intro 11817
* 8254 112
s 11819
* 11773 11820
= 11703 11821
imp 11822 89
all 11823
imp 11824 89
subst 3227 1 127 2926 4850
* 692 1
= 11827 5
imp 11828 89
all 11829
imp 11830 89
* 11733 9356
= 1 11767
* 9657 1
* 1 9657
= 11834 11835
spec 66 9356 2926
spec 11836 11733 11837
refl 11734
law 11839
subst 11833 11734 11832 11838 11840
* 7172 1
= 11842 11689
imp 11843 89
all 11844
imp 11845 89
= 11827 11820
imp 11847 89
all 11848
imp 11849 89
* 11820 5
= 11827 11851
imp 11852 89
all 11853
imp 11854 89
imp 11850 11855
* 707 697
s 11857
* 11858 1
= 11859 17
imp 11860 89
all 11861
imp 11862 89
= 11859 69
imp 11864 89
all 11865
imp 11866 89
imp 11863 11867
all 11868
spec 1453 1027 2926
spec 11869 11733 11870
spec 11856 9356 11871
* 1027 17
= 11873 11733
spec 11844 17 2926
mp 11874 11875 2926
intro 11876
mp 11846 11872 11877
subst 11831 11832 11734 11841 11878
subst 11825 127 1 11826 11879
mp 11771 2926 11880
intro 11881
mp 11766 11818 11882
intro 11883
dne 11884
subst 11732 11734 11738 11764 11885
intro 11886
gen 11887
mp 11724 11727 11888
intro 11889
mp 11714 2926 11890
intro 11891
gen 11892
mp 11619 2926 11893
intro 11894
dne 11895
mp 11698 2926 11896
intro 11897
gen 11898
mp 11622 11687 11899
intro 11900
dne 11901
mp 11615 2926 11902
intro 11903
gen 11904
mp 11537 11600 11905
intro 11906
dne 11907
intro 11908
intro 11909
gen 11910
mp 11552 11596 11911
mp 11540 11544 11912
intro 11913
intro 11914
gen 11915
gen 11916
mp 1628 11533 11917
intro 11918
s 148
* 17 11920
+ 11921 5
* 112 11922
s 11923
= 11924 1
* 17 17
* 5 11926
* 1 11927
* 1 17
+ 11929 10604
+ 11928 11930
+ 51 11931
s 1536
* 11933 11920
= 1 11934
= 11934 1
+ 51 10604
+ 51 11929
* 11937 11938
+ 51 10582
+ 51 10580
* 11940 11941
= 11942 1
+ 11928 10604
+ 11938 11944
* 5 10585
+ 11946 10582
+ 11941 11947
= 11948 1
+ 11929 11944
+ 51 11950
+ 10580 11947
+ 51 11952
= 11953 216
+ 11946 1
+ 10580 11955
+ 10580 1
+ 11946 11957
= 11956 11958
+ 10605 8
+ 10605 1
+ 5 11961
= 11960 11962
all 11963
spec 34 11929 2926
spec 11964 11928 11965
spec 11959 10604 11966
refl 11951
law 11968
subst 11954 11950 11931 11967 11969
+ 11941 1
+ 51 11957
= 11971 11972
spec 3555 11929 3556
spec 11973 11944 11974
subst 11949 11951 11932 11970 11975
* 51 11938
* 10604 11938
+ 11977 11978
* 51 11941
* 10582 11941
+ 11980 11981
= 11982 1
+ 11938 11978
+ 11941 11981
= 11985 11971
= 11981 1
+ 10604 11928
+ 10582 1
+ 1 10582
= 11989 11990
spec 15 10604 2926
spec 11991 11928 11992
* 10604 11929
+ 10901 11994
* 10582 51
* 10582 10580
+ 11996 11997
= 11998 1
+ 10604 11994
+ 10582 11997
= 12001 11989
= 11997 1
* 1 11926
* 5 12004
* 5 10584
* 17 12006
= 12007 1
* 64 11926
spec 10910 11926 10911
* 59 11926
* 69 10584
* 1 10584
= 12012 12013
= 70 11929
spec 66 5 2926
spec 12015 1 12016
refl 12011
law 12018
subst 12014 59 64 12017 12019
= 1 12012
* 148 1
* 112 59
= 12022 12023
all 12024
spec 86 5 2926
spec 12025 1 12026
spec 84 11926 12027
subst 12021 12011 12005 12028 12019
subst 12008 12011 12009 12020 12029
subst 12008 12009 11928 12010 12030
* 17 11929
* 5 12032
* 112 10580
* 17 12034
= 12035 70
= 12034 1
* 11929 17
* 10580 1
* 5 1442
= 12039 12040
spec 85 17 10449
spec 12041 17 12042
* 70 17
* 148 112
= 12045 11096
= 1442 11096
spec 66 17 2926
spec 12047 1 12048
refl 12044
law 12050
subst 12046 70 11929 12049 12051
= 1 12045
spec 10840 1 10841
spec 12024 17 12054
subst 12053 12044 12032 12055 12051
subst 12037 12044 12038 12052 12056
subst 12037 12038 12004 12043 12057
refl 12033
law 12059
subst 12036 12032 12004 12058 12060
* 17 1442
= 10928 12062
spec 12025 17 12026
spec 12063 11929 12064
subst 12003 12033 12005 12061 12065
subst 12003 12005 11928 12031 12066
refl 12000
law 12068
subst 12002 11994 11928 12067 12069
+ 1 11997
= 11998 12071
spec 53 10604 2926
refl 11995
law 12074
subst 12072 10901 10604 12073 12075
subst 11999 12000 11988 12070 12076
* 10582 216
+ 11996 10928
= 12078 12079
* 10607 8
* 10607 5
+ 12082 10834
= 12081 12083
all 12084
spec 74 10604 2926
spec 12085 51 12086
spec 12080 11929 12087
subst 11987 11995 11988 12077 12088
subst 11987 11988 11944 11993 12089
refl 11984
law 12091
subst 11986 11978 11944 12090 12092
+ 1 11981
= 11982 12094
= 11980 1
* 51 51
* 51 11929
+ 12097 12098
* 51 10580
+ 12097 12100
= 12101 1
+ 51 12098
+ 51 12100
= 12104 216
spec 56 11929 2926
refl 12103
law 12107
subst 12105 12098 11929 12106 12108
+ 1 12100
= 12101 12110
spec 56 51 2926
refl 12099
law 12113
subst 12111 12097 51 12112 12114
subst 12102 12103 11938 12109 12115
* 51 216
+ 12097 55
= 12117 12118
spec 11408 51 11409
spec 12119 11929 12120
subst 12096 12099 11938 12116 12121
refl 11979
law 12123
subst 12095 11977 11938 12122 12124
subst 11983 11984 11945 12093 12125
* 11940 1
+ 55 10928
= 12127 12128
spec 10113 10604 10114
spec 12129 11938 12130
subst 11943 11979 11945 12126 12131
subst 11943 11945 11932 11976 12132
* 11937 1589
* 11940 11920
= 12135 12127
= 11920 1
+ 11929 51
+ 1 10580
= 11957 12139
spec 15 11929 2926
spec 12140 51 12141
s 11929
+ 10580 51
= 1 12144
= 12144 1
+ 11929 0
s 12147
+ 10580 0
s 12149
= 12150 193
add0 11929
law 12152
refl 12148
law 12154
subst 12151 12147 11929 12153 12155
addS 11929 0
law 12157
subst 12146 12148 12143 12156 12158
refl 12138
law 12160
subst 12145 12138 12143 12159 12161
= 11920 193
refl 1589
law 12164
subst 12163 70 11929 12049 12165
subst 12137 12143 12138 12162 12166
subst 12137 12138 11938 12142 12167
refl 12134
law 12169
subst 12136 1589 11938 12168 12170
* 1 11920
= 11934 12172
= 11933 1
+ 10604 51
spec 11991 51 11992
s 10604
+ 10582 51
= 1 12178
= 12178 1
+ 10604 0
s 12181
+ 10582 0
s 12183
= 12184 193
add0 10604
law 12186
refl 12182
law 12188
subst 12185 12181 10604 12187 12189
addS 10604 0
law 12191
subst 12180 12182 12177 12190 12192
refl 12175
law 12194
subst 12179 12175 12177 12193 12195
= 11933 193
spec 12047 5 12048
refl 1594
law 12199
subst 12197 69 10604 12198 12200
subst 12174 12177 12175 12196 12201
subst 12174 12175 11937 12176 12202
refl 1595
law 12204
subst 12173 1594 11937 12203 12205
subst 11936 12134 11939 12171 12206
subst 11936 11939 11932 12133 12207
subst 11935 1595 11932 12208 12205
+ 11931 51
+ 10580 10582
+ 11946 12211
+ 12212 51
= 12213 1
+ 51 11930
+ 11928 12215
+ 11946 216
+ 51 11955
= 12217 12218
* 17 10610
+ 12220 8
+ 12220 1
+ 5 12222
= 12221 12223
all 12224
spec 34 11928 2926
spec 12225 51 12226
spec 12219 11930 12227
+ 11930 51
+ 11928 12229
+ 12211 51
+ 11946 12231
= 12232 11955
= 12231 1
+ 11929 11937
+ 10580 216
= 12236 11972
spec 11964 51 11965
spec 12237 10604 12238
+ 11929 12175
+ 10580 12178
= 12241 11957
refl 12240
law 12243
subst 12242 12175 11937 12176 12244
+ 12211 1
+ 10580 11989
= 12246 12247
+ 10605 5
+ 12249 1
= 12250 11960
all 12251
spec 23 11929 2926
spec 12252 10604 12253
spec 12248 51 12254
subst 12234 12240 12235 12245 12255
subst 12234 12235 12215 12239 12256
refl 12230
law 12258
subst 12233 12229 12215 12257 12259
+ 12212 1
+ 11946 12246
= 12261 12262
+ 12220 5
+ 12264 1
= 12265 12221
all 12266
spec 23 11928 2926
spec 12267 11930 12268
spec 12263 51 12269
subst 12214 12230 12216 12260 12270
subst 12214 12216 11932 12228 12271
s 11931
= 1 12213
+ 11931 0
s 12275
+ 12212 0
s 12277
= 12278 193
add0 11931
law 12280
refl 12276
law 12282
subst 12279 12275 11931 12281 12283
addS 11931 0
law 12285
subst 12214 12276 12273 12284 12286
refl 12210
law 12288
subst 12274 12210 12273 12287 12289
= 11924 193
= 11923 1
* 1 10604
+ 12293 5
+ 1 12294
* 17 12295
* 5 10582
+ 12297 17
+ 5 12298
* 112 12299
= 12300 1
* 17 12294
+ 70 12302
* 112 12298
+ 148 12304
= 12305 1
+ 11929 12302
+ 10580 12304
= 12308 11957
= 12304 1
* 17 12293
+ 12311 69
* 112 12297
+ 12313 1536
= 12314 1
+ 11928 69
+ 11946 1536
= 12317 11955
refl 12316
law 12319
subst 12318 69 10604 12198 12320
+ 1 1536
= 12314 12322
= 12313 1
* 17 10604
* 1 12325
* 5 11296
= 12327 59
= 11296 1
* 10604 17
spec 12063 17 12064
* 69 17
= 11302 11096
refl 12332
law 12334
subst 12333 69 10604 12198 12335
= 1 11302
* 1536 1
* 112 70
= 12338 12339
spec 10840 5 10841
spec 12340 17 12341
subst 12337 12332 12325 12342 12335
subst 12329 12332 12330 12336 12343
subst 12329 12330 11927 12331 12344
refl 12326
law 12346
subst 12328 12325 11927 12345 12347
* 11929 10604
spec 12041 10604 12042
* 70 10604
* 148 10582
= 12352 10583
refl 12351
law 12354
subst 12353 70 11929 12049 12355
= 1 12352
spec 12024 10604 12054
subst 12357 12351 12311 12358 12355
subst 12324 12351 12349 12356 12359
subst 12324 12349 12326 12350 12360
subst 12324 12326 11928 12348 12361
refl 12312
law 12363
subst 12323 12311 11928 12362 12364
subst 12315 12316 11944 12321 12365
+ 12297 1
* 112 12367
+ 12313 1442
= 12368 12369
spec 10807 12293 10808
spec 12370 5 12371
subst 12310 12312 11944 12366 12372
refl 12307
law 12374
subst 12309 12302 11944 12373 12375
+ 1 12304
= 12305 12377
refl 12303
law 12379
subst 12378 70 11929 12049 12380
subst 12306 12307 11950 12376 12381
spec 10807 1 10808
spec 9961 12294 12383
subst 12301 12303 11950 12382 12384
subst 12301 11950 11931 11967 12385
= 11923 1442
= 11922 1
+ 12294 1
+ 12298 5
= 12390 1
+ 12293 13
+ 12297 8
+ 5 12367
= 12393 12394
* 17 10607
+ 12396 8
+ 12396 1
+ 5 12398
= 12397 12399
all 12400
spec 34 12293 2926
spec 12401 1 12402
spec 12395 5 12403
+ 12293 8
+ 12297 18
= 12406 12367
refl 12405
law 12408
subst 12407 8 13 10157 12409
+ 12298 1
+ 12297 25
= 12411 12412
+ 12396 5
+ 12414 1
= 12415 12397
all 12416
spec 23 12293 2926
spec 12417 5 12418
spec 12413 1 12419
subst 12391 12405 12392 12410 12420
subst 12391 12392 12295 12404 12421
= 11922 13
= 11921 1
* 5 11938
* 17 11941
= 12426 1
+ 5 12293
spec 9266 12293 9267
* 5 11929
+ 5427 12430
* 17 10580
+ 9948 12432
= 12433 1
+ 5 12430
+ 17 12432
= 12436 25
= 12432 1
* 64 17
spec 10910 17 10911
* 59 17
* 69 112
= 12442 11096
refl 12441
law 12444
subst 12443 59 64 12017 12445
= 1 12442
spec 84 17 12027
subst 12447 12441 12430 12448 12445
subst 12438 12441 12439 12446 12449
subst 12438 12439 12293 12440 12450
refl 12435
law 12452
subst 12437 12430 12293 12451 12453
+ 1 12432
= 12433 12455
refl 12431
law 12457
subst 12456 5427 5 9971 12458
subst 12434 12435 12428 12454 12459
spec 9978 11929 9979
subst 12427 12431 12428 12460 12461
subst 12427 12428 12294 12429 12462
= 11921 70
refl 1590
law 12465
subst 12464 1589 11938 12168 12466
subst 12424 12425 12294 12463 12467
refl 1591
law 12469
subst 12423 1590 12294 12468 12470
subst 12388 12389 12295 12422 12471
refl 1592
law 12473
subst 12387 1591 12295 12472 12474
subst 12292 12296 11931 12386 12475
refl 1593
law 12477
subst 12291 1592 11931 12476 12478
subst 11925 12273 12210 12290 12479
subst 11925 12210 11932 12272 12480
subst 11925 11932 1595 12209 12481
gen 12482
gen 12483
gen 12484
mp 1599 11919 12485
intro 12486
* 6509 5
* 1027 1
s 12489
= 12488 12490
imp 12491 89
all 12492
imp 12493 89
imp 12494 89
all 12495
imp 12496 89
= 58 251
imp 12498 89
all 12499
spec 7947 193 2926
spec 1424 1 2926
mp 1424 12501 12502
imp 1802 186
imp 7798 12504
spec 11581 17 11582
spec 12505 112 12506
+ 193 5
= 12508 17
spec 1608 5 2926
+ 6 17
= 12511 1
+ 51 13
+ 168 5
= 1 12514
= 12514 1
+ 51 17
+ 12517 5
= 12518 1
+ 51 18
= 12520 216
refl 3553
law 12522
subst 12521 8 13 10157 12523
+ 12517 1
+ 51 25
= 12525 12526
spec 3555 5 3556
spec 12527 1 12528
subst 12519 3553 12513 12524 12529
= 12514 13
= 168 1
+ 5 51
spec 9266 51 9267
+ 17 51
= 1 12535
= 12535 1
s 4979
s 4981
= 12539 193
refl 12538
law 12541
subst 12540 4979 5 5422 12542
addS 5 0
law 12544
subst 12537 12538 6 12543 12545
refl 12533
law 12547
subst 12536 12533 6 12546 12548
subst 12532 12533 3551 12534 12549
refl 7
law 12551
subst 12531 6 3551 12550 12552
subst 12516 3552 12513 12530 12553
subst 12515 7 12513 12554 12552
+ 216 5
spec 3555 1 3556
spec 3554 5 12557
= 12511 42
= 6 1
spec 15 1 2926
spec 14 51 12561
= 1 12533
= 12533 1
+ 1 0
s 12565
= 12538 193
add0 1
law 12568
refl 12566
law 12570
subst 12567 12565 1 12569 12571
addS 1 0
law 12573
subst 12564 12566 193 12572 12574
refl 4695
law 12576
subst 12563 4695 193 12575 12577
subst 12560 4695 216 12562 12578
refl 12508
law 12580
subst 12559 193 216 12579 12581
subst 12512 12556 12513 12558 12582
subst 12512 12513 7 12555 12583
subst 12512 7 17 2926 12584
mp 12509 12510 12585
intro 12586
mp 1610 12507 12587
mp 1155 12588 2926
mp 9288 12503 12589
* 8101 5
s 11842
= 12591 12592
imp 12593 89
all 12594
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
* 6509 1
* 6508 6508
* 6508 12601
s 12602
= 12600 12603
imp 12604 89
all 12605
= 216 6508
imp 12607 89
all 12608
imp 12609 89
spec 1534 1567 2926
= 216 1735
imp 12612 89
all 12613
imp 12614 89
imp 1433 12615
imp 9461 12616
spec 1440 168 2926
spec 12617 251 12618
mp 9457 12619 9492
mp 7994 12620 2926
mp 12610 12611 12621
* 252 302
s 12623
* 12624 5
s 11827
= 12625 12626
imp 12627 89
all 12628
imp 12629 89
imp 12630 89
all 12631
imp 12632 89
* 234 17
* 234 8100
* 12634 12635
+ 12636 5
* 8101 12637
= 12638 12592
imp 12639 89
all 12640
imp 12641 89
* 232 6508
* 6523 12643
+ 12644 1
spec 12631 12645 2926
* 6509 12645
* 1027 12644
s 12648
= 12647 12649
spec 12640 12644 2926
= 12638 1
* 6509 12644
+ 12653 12600
* 8101 12636
+ 12655 12591
= 12656 1
+ 12653 12603
* 8100 8100
* 8100 12659
s 12660
+ 12655 12661
= 12662 1
* 1684 12644
s 12664
+ 12653 12665
* 7071 12636
s 12667
+ 12655 12668
= 12669 1
+ 6509 1684
* 12671 12644
s 12672
+ 8101 7071
* 12674 12636
s 12675
* 1 12636
s 12677
= 12676 12678
= 1 7172
= 7172 1
+ 232 168
* 12682 436
s 12683
+ 234 232
* 12685 564
s 12686
= 12687 1
+ 6508 1684
s 12689
= 1 12674
+ 8101 1
+ 8100 1
s 12693
= 12692 12694
spec 11 6508 2926
spec 12695 1684 12696
refl 12671
law 12698
subst 12691 12671 12690 12697 12699
= 12687 193
* 12685 1
+ 1738 1491
= 12702 12703
+ 252 5
* 12705 1
+ 8706 59
= 12706 12707
all 12708
spec 80 232 2926
spec 12709 168 12710
spec 12704 436 12711
refl 12684
law 12713
subst 12701 12683 12689 12712 12714
subst 12688 12690 12671 12700 12715
* 1 564
s 12717
= 7172 12718
+ 232 17
s 12720
= 1 12685
addS 232 17
law 12723
refl 12682
law 12725
subst 12722 12682 12721 12724 12726
= 252 193
+ 234 112
= 1 12729
refl 12720
law 12731
subst 12730 12720 127 2926 12732
refl 234
law 12734
subst 12728 127 12720 12733 12735
subst 10121 12721 12682 12727 12736
refl 1027
law 12738
subst 12719 234 12682 12737 12739
subst 12681 12684 12671 12716 12740
subst 12680 1027 12671 12741 12739
refl 12673
law 12743
subst 12679 12671 1027 12742 12744
+ 12653 12664
s 12746
+ 12655 12667
s 12748
= 12749 193
= 1 12675
* 12674 1
* 8101 1
* 7071 1
+ 12753 12754
= 12752 12755
+ 12624 5
* 12757 1
* 12624 1
+ 12759 59
= 12758 12760
all 12761
spec 80 6509 2926
spec 12762 1684 12763
spec 12756 12644 12764
refl 12672
law 12766
subst 12751 12672 12746 12765 12767
refl 12747
law 12769
subst 12750 12746 12672 12768 12770
addS 12653 12664
law 12772
subst 12670 12747 12673 12771 12773
subst 12670 12673 12649 12745 12774
+ 12655 193
= 12662 12776
= 1 12667
= 12667 1
* 168 6523
* 436 12643
* 12780 12781
* 564 12635
* 1 12783
= 12784 12660
* 232 12634
= 1 12786
= 12786 1
* 232 340
* 234 6235
= 12790 1738
refl 12789
law 12792
subst 12791 340 436 2926 12793
+ 12297 10580
+ 10604 12795
+ 5 12796
= 1 12790
= 12790 1
+ 5 10604
* 3801 12800
* 4227 10587
= 12802 1
+ 12800 12795
+ 10587 1
+ 17 11989
= 12805 12806
spec 9852 10604 9853
spec 12807 12795 12808
* 51 12800
* 112 12800
+ 12810 12811
* 51 10587
* 127 10587
+ 12813 12814
= 12815 1
+ 12800 12811
+ 10587 12814
= 12818 12805
= 12814 1
+ 10580 12297
+ 1 10605
= 11961 12822
spec 15 10580 2926
spec 12823 12297 12824
* 112 10604
+ 148 12826
* 127 10582
+ 146 12828
= 12829 1
+ 10580 12826
+ 10605 12828
= 12832 11961
= 12828 1
* 5 1536
* 17 10575
= 12836 70
refl 12835
law 12838
subst 12837 1536 10582 11001 12839
* 10580 17
* 10605 1
* 17 10452
= 12842 12843
spec 12025 112 12026
spec 12844 17 12845
* 148 17
* 146 112
= 12848 11096
refl 12847
law 12850
subst 12849 148 10580 11337 12851
= 1 12848
* 146 1
* 127 70
= 12854 12855
spec 11312 5 11313
spec 12856 17 12857
subst 12853 12847 12826 12858 12851
subst 12834 12847 12841 12852 12859
subst 12834 12841 12835 12846 12860
subst 12834 12835 12297 12840 12861
refl 12831
law 12863
subst 12833 12826 12297 12862 12864
+ 1 12828
= 12829 12866
refl 12827
law 12868
subst 12867 148 10580 11337 12869
subst 12830 12831 12821 12865 12870
* 127 25
+ 146 10452
= 12872 12873
* 251 8
+ 10454 10107
= 12875 12876
all 12877
spec 74 112 2926
spec 12878 5 12879
spec 12874 10604 12880
subst 12820 12827 12821 12871 12881
subst 12820 12821 12795 12825 12882
refl 12817
law 12884
subst 12819 12811 12795 12883 12885
+ 1 12814
= 12815 12887
= 12813 1
* 51 10604
+ 217 12890
+ 999 11383
= 12892 1
+ 5 12890
+ 17 11383
= 12895 25
spec 56 10604 2926
refl 12894
law 12898
subst 12896 12890 10604 12897 12899
+ 1 11383
= 12892 12901
refl 12891
law 12903
subst 12902 217 5 11397 12904
subst 12893 12894 12800 12900 12905
spec 11404 10604 11410
subst 12889 12891 12800 12906 12907
refl 12812
law 12909
subst 12888 12810 12800 12908 12910
subst 12816 12817 12804 12886 12911
spec 11504 12800 11505
subst 12803 12812 12804 12912 12913
subst 12803 12804 12797 12809 12914
* 3801 340
* 4227 6235
= 12917 11502
= 6235 1
* 12517 5
* 3801 17
= 12921 1
+ 217 69
+ 999 1536
= 12924 1
+ 5 69
+ 17 1536
= 12927 25
refl 12926
law 12929
subst 12928 69 10604 12198 12930
= 12924 12322
refl 12923
law 12933
subst 12932 217 5 11397 12934
subst 12925 12926 12800 12931 12935
= 11483 11486
spec 10113 17 10114
spec 12937 5 12938
subst 12922 12923 12800 12936 12939
= 6235 11929
= 232 1
spec 7609 51 7610
= 1 10956
= 10956 1
= 10960 193
add0 17
law 12947
refl 12539
law 12949
subst 12946 4981 17 12948 12950
addS 17 0
law 12952
subst 12945 12539 168 12951 12953
refl 12535
law 12955
subst 12944 12535 168 12954 12956
subst 12942 12535 12517 12943 12957
refl 340
law 12959
subst 12941 168 12517 12958 12960
subst 12919 12920 12800 12940 12961
refl 12916
law 12963
subst 12918 340 12800 12962 12964
* 1 6235
= 12790 12966
subst 12967 232 3801 10973 12793
subst 12799 12916 12801 12965 12968
subst 12799 12801 12797 12915 12969
subst 12798 12789 12797 12970 12793
+ 5 10580
* 12517 12972
+ 17 10605
* 3801 12974
= 12975 1
+ 10604 12297
+ 12972 12977
+ 10582 12396
+ 12974 12979
= 12980 1
+ 10580 12977
+ 5 12982
+ 10605 12979
+ 17 12984
= 12985 25
= 12984 1
+ 10604 12821
+ 10605 12396
+ 10582 12989
= 12990 11989
refl 12988
law 12992
subst 12991 12821 12795 12825 12993
+ 10605 11989
+ 10582 11961
= 12995 12996
+ 10720 8
+ 10720 1
+ 5 12999
= 12998 13000
all 13001
spec 34 10580 2926
spec 13002 10604 13003
spec 12997 12297 13004
subst 12987 12988 12796 12994 13005
refl 12983
law 13007
subst 12986 12982 12796 13006 13008
+ 12974 1
+ 17 11961
= 13010 13011
spec 9852 10580 9853
spec 13012 12977 13013
subst 12981 12983 12797 13009 13014
* 51 12972
* 17 12972
+ 13016 13017
* 51 12974
* 112 12974
+ 13019 13020
= 13021 1
+ 12972 13017
+ 12974 13020
= 13024 13010
= 13020 1
+ 69 12432
* 112 10605
+ 1536 13028
= 13029 1
+ 10604 12432
+ 10582 13028
= 13032 11989
= 13028 1
* 10604 112
spec 12063 112 12064
* 1536 127
= 13037 3303
refl 12442
law 13039
subst 13038 69 10604 12198 13040
= 1 13037
spec 12340 112 12341
subst 13042 12442 12432 13043 13040
subst 13034 12442 13035 13041 13044
subst 13034 13035 12297 13036 13045
refl 13031
law 13047
subst 13033 12432 12297 13046 13048
+ 1 13028
= 13029 13050
refl 13027
law 13052
subst 13051 69 10604 12198 13053
subst 13030 13031 12977 13049 13054
* 112 25
+ 1536 1442
= 13056 13057
spec 10807 5 10808
spec 13058 10580 13059
subst 13026 13027 12977 13055 13060
refl 13023
law 13062
subst 13025 13017 12977 13061 13063
+ 1 13020
= 13021 13065
= 13019 1
+ 217 12100
* 51 10605
+ 999 13069
= 13070 1
+ 5 12100
+ 17 13069
= 13073 25
spec 56 10580 2926
refl 13072
law 13076
subst 13074 12100 10580 13075 13077
+ 1 13069
= 13070 13079
refl 13068
law 13081
subst 13080 217 5 11397 13082
subst 13071 13072 12972 13078 13083
spec 11404 10580 11410
subst 13067 13068 12972 13084 13085
refl 13018
law 13087
subst 13066 13016 12972 13086 13088
subst 13022 13023 12978 13064 13089
spec 12937 12972 12938
subst 12976 13018 12978 13090 13091
subst 12976 12978 12797 13015 13092
* 12517 6523
* 3801 12634
= 13095 11483
= 12634 1
* 3801 5
* 4227 17
= 13099 1
+ 217 148
+ 999 146
= 13102 1
+ 5 148
+ 17 146
= 13105 25
refl 13104
law 13107
subst 13106 148 10580 11337 13108
+ 1 146
= 13102 13110
refl 13101
law 13112
subst 13111 217 5 11397 13113
subst 13103 13104 12972 13109 13114
spec 11504 5 11505
subst 13100 13101 12972 13115 13116
= 12634 11929
refl 6523
law 13119
subst 13118 232 3801 10973 13120
subst 13097 13098 12972 13117 13121
refl 13094
law 13123
subst 13096 6523 12972 13122 13124
* 1 12634
= 12786 13126
refl 12780
law 13128
subst 13127 168 12517 12958 13129
subst 12788 13094 12973 13125 13130
subst 12788 12973 12797 13093 13131
subst 12788 12797 12789 12971 13132
subst 12788 12789 6508 12794 13133
subst 12787 12780 6508 13134 13129
* 8100 1
= 13136 12660
= 1 12783
= 12783 1
* 436 232
* 13140 6508
* 564 234
* 13142 8100
* 1 8100
= 13143 13144
* 564 1
= 13146 12717
spec 66 436 2926
spec 13147 232 13148
refl 13141
law 13150
subst 13145 13140 6508 13149 13151
= 1 13143
* 13142 1
* 564 1738
= 13154 13155
* 302 5
* 13157 1
* 302 59
= 13158 13159
all 13160
spec 86 436 2926
spec 13161 232 13162
spec 13156 6508 13163
subst 13153 13141 12781 13164 13151
subst 13139 13141 12601 13152 13165
refl 12781
law 13167
subst 13138 12781 12601 13166 13168
refl 12602
law 13170
subst 13137 12601 12781 13169 13171
subst 12785 6508 12780 13135 13172
* 12634 1
* 7071 13174
* 12786 13146
= 13175 13176
* 7117 59
* 302 1
* 1735 13179
= 13178 13180
all 13181
* 8702 59
* 4990 70
= 13183 13184
all 13185
all 13186
spec 1542 168 2926
spec 13187 436 13188
spec 13182 6523 13189
spec 13177 12643 13190
subst 12779 12782 12602 13173 13191
refl 12664
law 13193
subst 12778 12664 12602 13192 13194
refl 12658
law 13196
subst 12777 12602 12664 13195 13197
subst 12663 12666 12649 12775 13198
+ 12655 1
= 12656 13200
refl 12654
law 13202
subst 13201 12600 12603 2926 13203
subst 12657 12658 12649 13199 13204
+ 12636 1
* 8101 13206
+ 12655 12753
= 13207 13208
* 12624 8
+ 12625 12759
= 13210 13211
all 13212
spec 74 6509 2926
spec 13213 12644 13214
spec 13209 1 13215
subst 12652 12654 12649 13205 13216
mp 12650 12651 13217
intro 13218
mp 12642 12646 13219
intro 13220
mp 12633 2926 13221
intro 13222
gen 13223
mp 12606 12622 13224
intro 13225
dne 13226
mp 12599 2926 13227
intro 13228
gen 13229
mp 12500 12590 13230
intro 13231
dne 13232
mp 12497 2926 13233
intro 13234
gen 13235
mp 1565 2926 13236
intro 13237
dne 13238
intro 13239
intro 13240
intro 13241
intro 13242
gen 13243
gen 13244
gen 13245
gen 13246
mp 1588 12487 13247
intro 13248
* 10575 69
= 13250 1
* 112 83
* 112 69
* 127 13253
= 13254 1
* 112 10909
* 146 148
= 1 13257
spec 12856 70 12857
refl 1538
law 13260
subst 13258 1538 13256 13259 13261
= 13254 10452
= 13253 1
* 17 148
= 1 13265
= 13265 1
= 13265 70
refl 10909
law 13269
subst 13268 70 11929 12049 13270
subst 13267 12430 12293 12451 13271
subst 13266 10909 12293 13272 13270
* 17 64
= 12826 1
* 1 69
= 12835 59
refl 13276
law 13278
subst 13277 69 10604 12198 13279
* 11929 5
spec 12041 5 12042
* 70 5
= 12847 11929
refl 13283
law 13285
subst 13284 70 11929 12049 13286
= 1 12847
spec 12024 5 12054
subst 13288 13283 13274 13289 13286
subst 13275 13283 13281 13287 13290
subst 13275 13281 13276 13282 13291
subst 13275 13276 12293 13280 13292
= 13253 1442
refl 83
law 13295
subst 13294 59 64 12017 13296
subst 13264 13274 12293 13293 13297
subst 13264 12293 10909 13273 13298
refl 13252
law 13300
subst 13263 83 10909 13299 13301
subst 13255 13256 1538 13262 13302
spec 11311 59 11314
subst 13251 13252 1538 13303 13304
gen 13305
gen 13306
gen 13307
gen 13308
mp 1543 13249 13309
intro 13310
spec 1525 1 2926
mp 1433 13312 2926
* 168 1
* 17 11926
s 13315
= 13314 13316
imp 13317 89
all 13318
imp 13319 89
s 59
* 6 13321
= 13322 1529
spec 13318 13321 2926
s 64
* 193 13325
* 1 1
* 1 13327
s 13328
= 13326 13329
subst 2956 5 193 2926 3223
* 6 5
s 13332
* 6749 13333
= 13334 1
+ 13327 13328
+ 13327 13336
+ 13327 13337
+ 1 13338
+ 1 13339
+ 1 13340
+ 51 13341
+ 51 13342
* 193 193
* 193 13344
s 13345
* 6 6
* 6 13347
s 13348
= 1 13349
= 13349 1
+ 13342 51
+ 1527 1528
+ 1527 13353
+ 1527 13354
+ 5 13355
+ 5 13356
+ 5 13357
+ 51 13358
+ 13359 51
= 13360 1
+ 13341 51
+ 51 13362
+ 13358 51
+ 51 13364
= 13365 216
= 13364 1
+ 51 13340
+ 1 13368
spec 11439 13340 11441
+ 13340 51
+ 1 13371
+ 13357 51
+ 5 13373
= 13374 8
= 13373 1
+ 51 13339
+ 1 13377
spec 11439 13339 11441
+ 13339 51
+ 1 13380
+ 13356 51
+ 5 13382
= 13383 8
= 13382 1
+ 51 13338
+ 1 13386
spec 11439 13338 11441
+ 13338 51
+ 1 13389
+ 13355 51
+ 5 13391
= 13392 8
= 13391 1
+ 51 13337
+ 13327 13395
+ 1527 216
+ 1527 1
+ 51 13398
= 13397 13399
+ 11926 8
+ 11926 1
+ 5 13402
= 13401 13403
all 13404
spec 34 13327 2926
spec 13405 51 13406
spec 13400 13337 13407
+ 13337 51
+ 13327 13409
+ 13354 51
+ 1527 13411
= 13412 13398
= 13411 1
+ 51 13336
+ 13327 13415
spec 13400 13336 13407
+ 13336 51
+ 13327 13418
+ 13353 51
+ 1527 13420
= 13421 13398
= 13420 1
+ 51 13328
+ 13327 13424
spec 13400 13328 13407
+ 13328 51
+ 13327 13427
+ 1528 51
+ 1527 13429
= 13430 13398
+ 1528 1
+ 1 1528
= 13432 13433
spec 15 13328 2926
spec 13434 51 13435
refl 13428
law 13437
subst 13431 13427 13424 13436 13438
+ 13353 1
+ 1527 13432
= 13440 13441
+ 11926 5
+ 13443 1
= 13444 13401
all 13445
spec 23 13327 2926
spec 13446 13328 13447
spec 13442 51 13448
subst 13423 13428 13425 13439 13449
subst 13423 13425 13415 13426 13450
refl 13419
law 13452
subst 13422 13418 13415 13451 13453
+ 13354 1
+ 1527 13440
= 13455 13456
spec 13446 13336 13447
spec 13457 51 13458
subst 13414 13419 13416 13454 13459
subst 13414 13416 13395 13417 13460
refl 13410
law 13462
subst 13413 13409 13395 13461 13463
+ 13355 1
+ 1527 13455
= 13465 13466
spec 13446 13337 13447
spec 13467 51 13468
subst 13394 13410 13396 13464 13469
subst 13394 13396 13386 13408 13470
refl 13390
law 13472
subst 13393 13389 13386 13471 13473
+ 13356 1
+ 5 13465
= 13475 13476
spec 22 13338 9895
spec 13477 51 13478
subst 13385 13390 13387 13474 13479
subst 13385 13387 13377 13388 13480
refl 13381
law 13482
subst 13384 13380 13377 13481 13483
+ 13357 1
+ 5 13475
= 13485 13486
spec 22 13339 9895
spec 13487 51 13488
subst 13376 13381 13378 13484 13489
subst 13376 13378 13368 13379 13490
refl 13372
law 13492
subst 13375 13371 13368 13491 13493
+ 13358 1
+ 5 13485
= 13495 13496
spec 22 13340 9895
spec 13497 51 13498
subst 13367 13372 13369 13494 13499
subst 13367 13369 13342 13370 13500
refl 13363
law 13502
subst 13366 13362 13342 13501 13503
+ 13359 1
+ 51 13495
= 13505 13506
spec 3555 13341 3556
spec 13507 51 13508
subst 13361 13363 13343 13504 13509
s 13342
= 1 13360
+ 13342 0
s 13513
+ 13359 0
s 13515
= 13516 193
add0 13342
law 13518
refl 13514
law 13520
subst 13517 13513 13342 13519 13521
addS 13342 0
law 13523
subst 13361 13514 13511 13522 13524
refl 13352
law 13526
subst 13512 13352 13511 13525 13527
= 13349 193
= 13348 1
+ 1 13327
+ 1 13531
+ 51 13532
* 216 13533
+ 5 1527
+ 5 13535
+ 51 13536
* 3551 13537
= 13538 1
+ 1 13337
+ 13533 13540
+ 5 13354
+ 13537 13542
= 13543 1
+ 13532 13540
+ 51 13545
+ 13536 13542
+ 51 13547
= 13548 216
= 13547 1
+ 13531 13540
+ 1 13551
+ 13535 13542
+ 5 13553
= 13554 8
= 13553 1
+ 13327 13540
+ 1 13557
+ 1527 13542
+ 5 13559
= 13560 8
+ 1527 8
+ 5 13398
= 13562 13563
spec 13405 1 13406
spec 13564 13337 13565
refl 13558
law 13567
subst 13561 13557 13339 13566 13568
+ 13535 1
= 13570 13563
spec 22 13327 9895
spec 13571 13540 13572
subst 13556 13558 13340 13569 13573
refl 13552
law 13575
subst 13555 13551 13340 13574 13576
+ 13536 1
+ 5 13570
= 13578 13579
spec 22 13531 9895
spec 13580 13540 13581
subst 13550 13552 13341 13577 13582
refl 13546
law 13584
subst 13549 13545 13341 13583 13585
+ 13537 1
+ 51 13578
= 13587 13588
spec 3555 13532 3556
spec 13589 13540 13590
subst 13544 13546 13342 13586 13591
* 51 13533
* 1 13533
+ 13593 13594
* 51 13537
* 5 13537
+ 13596 13597
= 13598 1
+ 13533 13594
+ 13537 13597
= 13601 13587
= 13597 1
* 1 13532
+ 52 13604
* 5 13536
+ 5427 13606
= 13607 1
+ 1 13604
+ 5 13606
= 13610 8
= 13606 1
* 1 13531
+ 13327 13613
* 5 13535
+ 1527 13615
= 13616 13398
* 5 8
+ 1527 59
= 13618 13619
spec 73 1 9999
spec 13620 13327 13621
refl 13614
law 13623
subst 13617 13613 13336 13622 13624
spec 13620 13531 13621
subst 13612 13614 13337 13625 13626
refl 13609
law 13628
subst 13611 13604 13337 13627 13629
+ 1 13606
= 13607 13631
refl 13605
law 13633
subst 13632 52 1 5430 13634
subst 13608 13609 13540 13630 13635
spec 10013 13532 10014
subst 13603 13605 13540 13636 13637
refl 13600
law 13639
subst 13602 13594 13540 13638 13640
+ 1 13597
= 13598 13642
= 13596 1
* 51 13532
+ 12097 13645
* 51 13536
+ 12097 13647
= 13648 1
+ 51 13645
+ 51 13647
= 13651 216
= 13647 1
* 51 13531
+ 55 13654
* 51 13535
+ 217 13656
= 13657 1
+ 1 13654
+ 5 13656
= 13660 8
= 13656 1
* 51 13327
+ 55 13663
* 51 1527
+ 217 13665
= 13666 1
+ 1 13663
+ 5 13665
= 13669 8
spec 56 13327 2926
refl 13668
law 13672
subst 13670 13663 13327 13671 13673
+ 1 13665
= 13666 13675
refl 13664
law 13677
subst 13676 55 1 5738 13678
subst 13667 13668 13531 13674 13679
spec 11408 1 11409
spec 11407 13327 13681
subst 13662 13664 13531 13680 13682
refl 13659
law 13684
subst 13661 13654 13531 13683 13685
+ 1 13656
= 13657 13687
refl 13655
law 13689
subst 13688 55 1 5738 13690
subst 13658 13659 13532 13686 13691
spec 11407 13531 13681
subst 13653 13655 13532 13692 13693
refl 13650
law 13695
subst 13652 13645 13532 13694 13696
+ 1 13647
= 13648 13698
refl 13646
law 13700
subst 13699 12097 51 12112 13701
subst 13649 13650 13533 13697 13702
spec 12119 13532 12120
subst 13644 13646 13533 13703 13704
refl 13595
law 13706
subst 13643 13593 13533 13705 13707
subst 13599 13600 13541 13641 13708
spec 10113 1 10114
spec 10112 13533 13710
subst 13539 13595 13541 13709 13711
subst 13539 13541 13342 13592 13712
* 216 13344
* 3551 13347
= 13715 10110
= 13347 1
* 216 216
* 3551 3551
= 13719 1
+ 216 13531
spec 3554 13531 12557
* 1 216
+ 12117 13723
* 51 3551
* 5 3551
+ 13725 13726
= 13727 1
+ 216 13723
+ 3551 13726
= 13730 3552
= 13726 1
+ 52 13327
+ 5427 1527
+ 1 1527
= 13734 13735
refl 13733
law 13737
subst 13736 52 1 5430 13738
spec 10013 1 10014
subst 13732 13733 13531 13739 13740
refl 13729
law 13742
subst 13731 13723 13531 13741 13743
+ 1 13726
= 13727 13745
= 13725 1
+ 12097 217
= 13748 1
+ 51 55
+ 51 217
= 13751 216
refl 13750
law 13753
subst 13752 55 1 5738 13754
+ 1 217
= 13748 13756
refl 12118
law 13758
subst 13757 12097 51 12112 13759
subst 13749 13750 216 13755 13760
spec 12119 1 12120
subst 13747 12118 216 13761 13762
refl 13724
law 13764
subst 13746 12117 216 13763 13765
subst 13728 13729 13721 13744 13766
spec 10112 216 13710
subst 13720 13724 13721 13767 13768
subst 13720 13721 13533 13722 13769
* 216 193
* 3551 6
= 13772 10110
refl 13771
law 13774
subst 13773 193 216 12579 13775
* 1 6
= 13347 13777
refl 13344
law 13779
subst 13778 193 216 12579 13780
subst 13717 13771 13718 13776 13781
subst 13717 13718 13533 13770 13782
refl 13714
law 13784
subst 13716 13344 13533 13783 13785
* 1 13347
= 13348 13787
refl 13345
law 13789
subst 13788 193 216 12579 13790
subst 13530 13714 13534 13786 13791
subst 13530 13534 13342 13713 13792
refl 13346
law 13794
subst 13529 13345 13342 13793 13795
subst 13351 13511 13352 13528 13796
subst 13351 13352 13343 13510 13797
subst 13350 13346 13343 13798 13795
+ 51 13531
* 3549 13800
+ 51 3551
+ 51 13535
* 13802 13803
= 13804 1
+ 1 13540
+ 51 13806
+ 13800 13807
+ 5 13542
+ 51 13809
+ 13803 13810
= 13811 1
+ 13531 13807
+ 51 13813
+ 13535 13810
+ 51 13815
= 13816 216
= 13815 1
+ 13327 13807
+ 1 13819
+ 1527 13810
+ 5 13821
= 13822 8
= 13821 1
+ 13327 13806
+ 51 13825
+ 1527 13809
+ 51 13827
= 13828 216
= 13827 1
spec 13564 13540 13565
subst 13830 13558 13340 13569 13831
refl 13826
law 13833
subst 13829 13825 13340 13832 13834
spec 13400 13806 13407
subst 13824 13826 13368 13835 13836
refl 13820
law 13838
subst 13823 13819 13368 13837 13839
spec 13571 13807 13572
subst 13818 13820 13369 13840 13841
subst 13818 13369 13342 13370 13842
refl 13814
law 13844
subst 13817 13813 13342 13843 13845
+ 13803 1
+ 51 13570
= 13847 13848
spec 3555 13531 3556
spec 13849 13807 13850
subst 13812 13814 13343 13846 13851
* 51 13800
* 216 13800
+ 13853 13854
* 51 13803
* 3551 13803
+ 13856 13857
= 13858 1
+ 13800 13854
+ 13803 13857
= 13861 13847
= 13857 1
+ 1 13336
+ 13800 13864
+ 5 13353
+ 13803 13866
= 13867 1
+ 13531 13864
+ 51 13869
+ 13535 13866
+ 51 13871
= 13872 216
= 13871 1
+ 13327 13864
+ 1 13875
+ 1527 13866
+ 5 13877
= 13878 8
spec 13564 13336 13565
refl 13876
law 13881
subst 13879 13875 13540 13880 13882
spec 13571 13864 13572
subst 13874 13876 13806 13883 13884
refl 13870
law 13886
subst 13873 13869 13806 13885 13887
spec 13849 13864 13850
subst 13868 13870 13807 13888 13889
* 1 13800
+ 13853 13891
* 5 13803
+ 13856 13893
= 13894 1
+ 13800 13891
+ 13803 13893
= 13897 13847
= 13893 1
+ 52 13613
+ 5427 13615
= 13901 1
+ 1 13613
+ 5 13615
= 13904 8
refl 13903
law 13906
subst 13905 13613 13336 13622 13907
+ 1 13615
= 13901 13909
refl 13900
law 13911
subst 13910 52 1 5430 13912
subst 13902 13903 13864 13908 13913
spec 10013 13531 10014
subst 13899 13900 13864 13914 13915
refl 13896
law 13917
subst 13898 13891 13864 13916 13918
+ 1 13893
= 13894 13920
= 13856 1
+ 12097 13654
+ 12097 13656
= 13924 1
+ 51 13654
+ 51 13656
= 13927 216
refl 13926
law 13929
subst 13928 13654 13531 13683 13930
= 13924 13687
refl 13923
law 13933
subst 13932 12097 51 12112 13934
subst 13925 13926 13800 13931 13935
spec 12119 13531 12120
subst 13922 13923 13800 13936 13937
refl 13892
law 13939
subst 13921 13853 13800 13938 13940
subst 13895 13896 13865 13919 13941
spec 10112 13800 13710
subst 13863 13892 13865 13942 13943
subst 13863 13865 13807 13890 13944
refl 13860
law 13946
subst 13862 13854 13807 13945 13947
+ 1 13857
= 13858 13949
refl 13855
law 13951
subst 13950 13853 13800 13938 13952
subst 13859 13860 13808 13948 13953
* 13802 1
+ 55 10110
= 13955 13956
spec 10113 216 10114
spec 13957 13800 13958
subst 13805 13855 13808 13954 13959
subst 13805 13808 13343 13852 13960
* 193 1
s 13962
* 3549 13963
* 13802 13333
= 13965 13955
= 13333 1
+ 13531 51
+ 13535 51
= 13969 1
+ 51 13327
+ 1 13971
spec 11439 13327 11441
+ 13327 51
+ 1 13974
+ 1527 51
+ 5 13976
= 13977 8
= 13398 13735
spec 15 13327 2926
spec 13979 51 13980
refl 13975
law 13982
subst 13978 13974 13971 13981 13983
spec 13571 51 13572
subst 13970 13975 13972 13984 13985
subst 13970 13972 13800 13973 13986
s 13531
= 1 13969
+ 13531 0
s 13990
+ 13535 0
s 13992
= 13993 193
add0 13531
law 13995
refl 13991
law 13997
subst 13994 13990 13531 13996 13998
addS 13531 0
law 14000
subst 13970 13991 13988 13999 14001
refl 13968
law 14003
subst 13989 13968 13988 14002 14004
= 13333 193
= 13332 1
* 216 1
* 3551 5
= 14009 1
+ 55 13327
+ 217 1527
= 14012 13735
refl 14011
law 14014
subst 14013 55 1 5738 14015
spec 10112 1 13710
subst 14010 14011 13531 14016 14017
= 13332 64
refl 13962
law 14020
subst 14019 193 216 12579 14021
subst 14007 14008 13531 14018 14022
refl 13963
law 14024
subst 14006 13962 13531 14023 14025
subst 13967 13988 13968 14005 14026
subst 13967 13968 13800 13987 14027
refl 13964
law 14029
subst 13966 13963 13800 14028 14030
* 1 13333
= 13334 14032
s 193
= 6749 1
+ 216 51
+ 3551 51
= 14037 1
+ 51 4695
+ 51 12533
= 14040 216
refl 14039
law 14042
subst 14041 4695 216 12562 14043
spec 3554 51 12557
subst 14038 14039 3549 14044 14045
s 216
= 1 14037
+ 216 0
s 14049
+ 3551 0
s 14051
= 14052 193
add0 216
law 14054
refl 14050
law 14056
subst 14053 14049 216 14055 14057
addS 216 0
law 14059
subst 14038 14050 14047 14058 14060
refl 14036
law 14062
subst 14048 14036 14047 14061 14063
= 6749 193
refl 14034
law 14066
subst 14065 193 216 12579 14067
subst 14035 14047 14036 14064 14068
subst 14035 14036 3549 14046 14069
* 14034 13963
refl 14071
law 14072
subst 14033 14034 3549 14070 14073
subst 13335 13964 13801 14031 14074
subst 13335 13801 13343 13961 14075
subst 13335 13343 13346 13799 14076
subst 13330 193 5 13331 14077
mp 13323 13324 14078
intro 14079
mp 13320 2926 14080
intro 14081
gen 14082
mp 196 13313 14083
intro 14084
dne 14085
intro 14086
gen 14087
mp 1535 13311 14088
intro 14089
spec 198 1 2926
= 0 1
imp 14092 89
imp 1433 14093
spec 189 0 2926
spec 14094 1 14095
mp 1433 14096 2926
subst 3227 1 0 2926 4850
mp 14092 14097 14098
intro 14099
mp 192 14091 14100
intro 14101
gen 14102
mp 1526 14090 14103
intro 14104
imp 1513 89
all 14106
= 8495 17
imp 14108 89
all 14109
imp 14110 89
imp 14111 89
imp 1783 14112
imp 14113 89
imp 14114 89
all 14115
imp 14116 89
* 193 5
spec 1503 14118 2926
spec 14117 17 14119
imp 1791 89
all 14121
imp 14122 89
spec 14121 1 2926
imp 8502 1791
* 1568 1
+ 14126 5
= 14127 436
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
imp 6180 14132
imp 14133 89
imp 14134 6189
all 14135
= 1506 564
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
imp 330 14141
imp 14142 89
= 564 332
imp 14144 89
all 14145
imp 14146 89
imp 14147 89
imp 330 14148
imp 14149 89
imp 14143 14150
all 14151
all 14152
spec 1517 112 2926
spec 14153 17 14154
spec 14136 5 14155
spec 14125 1 14156
mp 1513 14157 2926
mp 339 14124 14158
intro 14159
mp 14123 2926 14160
intro 14161
gen 14162
mp 14107 14120 14163
intro 14164
dne 14165
gen 14166
gen 14167
gen 14168
mp 1524 14105 14169
intro 14170
mp 1512 2926 8641
intro 14172
dne 14173
mp 330 2926 14174
mp 1510 2926 2926
intro 14176
intro 14177
mp 1512 2926 14178
intro 14179
dne 14180
spec 266 1 2926
= 251 1
= 1 8654
subst 14184 1506 127 2926 8665
subst 14183 1506 332 8666 14185
mp 333 14182 14186
intro 14187
mp 268 2926 14188
intro 14189
gen 14190
mp 1509 14181 14191
intro 14192
dne 14193
mp 336 14175 14194
intro 14195
intro 14196
gen 14197
gen 14198
gen 14199
gen 14200
mp 1518 14171 14201
intro 14202
= 1492 168
imp 14204 89
all 14205
imp 14206 89
imp 14207 89
imp 1490 14208
imp 14209 89
imp 14210 89
all 14211
imp 14212 89
imp 1502 14213
all 14214
= 7 168
imp 14216 89
all 14217
imp 14218 89
+ 13314 5
= 14220 0
imp 14221 89
all 14222
imp 14223 89
imp 14224 89
imp 14219 14225
imp 14226 89
imp 14227 89
all 14228
imp 14229 89
ind 1502
+ 58 0
= 14232 0
imp 14233 89
all 14234
imp 14235 89
imp 14236 89
imp 1424 14237
imp 14238 89
spec 14228 0 2926
mp 1424 2926 12502
* 193 0
+ 14242 0
= 14243 0
spec 14234 0 2926
* 6 0
+ 14246 0
= 14247 1
mul0 193
law 14249
add0 14242
law 14251
subst 14248 14242 0 14250 14252
mp 14244 14245 14253
intro 14254
mp 14236 14241 14255
intro 14256
mp 14239 14240 14257
intro 14258
mp 14230 14231 14259
+ 1738 5
= 14261 232
imp 14262 89
all 14263
imp 14264 89
imp 14265 89
imp 11604 14266
imp 14267 89
imp 14268 89
all 14269
imp 14270 89
mp 1496 2926 2926
intro 14272
intro 14273
mp 1498 2926 14274
intro 14275
dne 14276
+ 8706 5
= 14278 234
imp 14279 89
all 14280
imp 14281 89
imp 14282 89
imp 256 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
= 6 232
imp 14289 89
= 6447 234
imp 14291 89
all 14292
imp 14293 89
+ 1738 168
= 14295 232
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
imp 14294 14300
imp 14301 89
spec 14286 6 2926
imp 12532 89
= 6452 5
imp 14305 89
all 14306
imp 14307 89
imp 14304 14308
imp 6494 14309
spec 210 6 2926
spec 14310 232 14311
mp 7815 14312 2926
mp 14290 14313 2926
mp 14294 2926 14314
+ 1491 6
= 14316 168
spec 14297 1 2926
+ 1735 168
= 14319 1
s 1492
s 8688
= 14322 193
refl 14321
law 14324
subst 14323 1492 17 2926 14325
addS 1491 5
law 14327
subst 14320 14321 168 14326 14328
mp 14317 14318 14329
intro 14330
mp 14299 14315 14331
intro 14332
mp 14302 14303 14333
intro 14334
mp 14288 2926 14335
intro 14336
+ 1738 0
= 14338 232
imp 14339 89
all 14340
imp 14341 89
imp 14342 89
imp 9461 14343
imp 14344 89
spec 14286 0 2926
spec 1424 112 2926
mp 9461 2926 14347
* 232 193
+ 14349 0
= 14350 168
spec 14340 193 2926
+ 9134 0
= 14353 1
+ 1491 232
= 8975 1
+ 64 1
+ 64 168
= 14357 14358
= 1 234
= 1 168
refl 6
law 14362
subst 14361 6 232 2926 14363
refl 232
law 14365
subst 14360 232 6 14364 14366
+ 58 6
refl 14368
law 14369
subst 14359 6 232 14367 14370
subst 14356 14316 168 14329 14371
mulS 232 1
law 14373
add0 14349
law 14375
subst 14354 14349 14355 14374 14376
subst 14354 14355 168 14372 14377
mp 14351 14352 14378
intro 14379
mp 14342 14348 14380
intro 14381
mp 14345 14346 14382
intro 14383
mp 14288 2926 14384
intro 14385
mp 14290 14337 14386
intro 14387
dne 14388
mp 14288 2926 14389
intro 14390
gen 14391
mp 1495 14277 14392
intro 14393
dne 14394
intro 14395
mp 1498 2926 8864
intro 14397
dne 14398
mp 1490 14396 14399
mp 14271 2926 14400
intro 14401
gen 14402
mp 1501 2926 14403
intro 14404
dne 14405
intro 14406
gen 14407
mp 14215 14260 14408
gen 14409
mp 1504 14203 14410
intro 14411
= 8 232
imp 14413 89
all 14414
imp 14415 89
imp 14416 1472
imp 1433 14417
all 14418
imp 14419 1476
imp 14420 89
imp 14421 89
imp 1433 14422
imp 14423 89
imp 14424 89
all 14425
imp 14426 89
imp 1484 14427
all 14428
imp 1322 89
all 14430
imp 14431 89
imp 14432 1472
imp 1433 14433
all 14434
imp 14435 200
imp 14436 89
imp 14437 89
imp 1433 14438
imp 14439 89
imp 14440 89
all 14441
imp 14442 89
ind 1484
= 59 168
imp 14445 89
all 14446
imp 14447 89
imp 14432 14448
imp 1433 14449
all 14450
imp 102 89
imp 14451 14452
imp 14453 89
imp 14454 89
imp 1424 14455
imp 14456 89
spec 14441 193 2926
imp 4225 89
all 14459
imp 14460 89
spec 181 0 2926
imp 108 1433
imp 1429 14463
all 14464
spec 125 51 2926
spec 14465 1 14466
spec 14464 0 14467
mp 1433 14468 2926
mp 14432 14469 2926
mp 14461 14462 14470
intro 14471
dne 14472
intro 14473
intro 14474
gen 14475
mp 14451 2926 14476
mp 102 14477 8477
intro 14478
mp 14454 14241 14479
intro 14480
mp 14457 14458 14481
intro 14482
mp 14443 14444 14483
= 8 234
imp 14485 89
all 14486
imp 14487 89
imp 14488 1472
imp 1433 14489
all 14490
imp 1802 89
imp 14491 14492
imp 14493 89
imp 14494 89
imp 1433 14495
imp 14496 89
imp 14497 89
all 14498
imp 14499 89
* 5 168
= 216 14501
imp 14502 89
all 14503
imp 14504 89
* 17 232
= 59 14506
imp 14507 89
all 14508
imp 14509 89
imp 14416 14510
imp 1433 14511
all 14512
= 113 14501
imp 14514 89
all 14515
imp 14516 89
imp 14517 89
imp 14513 14518
imp 14519 89
imp 14520 89
imp 14505 14521
imp 14522 89
spec 14498 13777 2926
= 216 168
imp 14525 89
all 14526
imp 14527 89
spec 1440 1 2926
spec 1439 6 14529
mp 1433 14530 2926
spec 1424 5 2926
mp 14528 14531 14532
mp 14505 2926 14533
imp 14361 89
= 70 112
imp 14536 89
all 14537
imp 14538 89
= 70 148
imp 14540 89
all 14541
imp 14542 89
imp 14539 14543
spec 1453 1 2926
spec 1452 5 14545
spec 14544 168 14546
imp 1551 1603
imp 1433 14548
spec 14549 1 2926
mp 1433 14550 2926
spec 1455 17 11810
spec 209 168 9240
mp 14416 14553 2926
mp 14535 14554 2926
mp 1490 14552 14555
mp 1468 14551 14556
mp 1472 14547 14557
mp 14510 2926 14558
intro 14559
= 64 14501
spec 14508 5 2926
= 11929 14506
subst 3227 1 168 2926 4850
* 1 232
= 1491 14565
spec 66 168 2926
spec 14566 5 14567
subst 14563 168 1 14564 14568
mp 14561 14562 14569
intro 14570
mp 14510 2926 14571
intro 14572
mp 14535 14560 14573
intro 14574
dne 14575
intro 14576
intro 14577
gen 14578
mp 14513 2926 14579
= 8 14501
imp 14581 89
all 14582
imp 14583 89
spec 7601 1 7602
spec 9407 13777 14585
mp 121 14586 2926
spec 1463 1 2926
spec 1462 6 14588
mp 14528 14589 14532
mp 14584 14587 14590
mp 14517 14580 14591
intro 14592
mp 14520 14534 14593
intro 14594
mp 14523 14524 14595
intro 14596
intro 14597
mp 121 2926 2926
intro 14599
intro 14600
mp 1477 2926 14601
intro 14602
dne 14603
mp 121 14598 14604
intro 14605
mp 1475 2926 2926
intro 14607
intro 14608
mp 1477 2926 14609
intro 14610
dne 14611
mp 1475 14606 14612
intro 14613
mp 1478 2926 2926
intro 14615
intro 14616
mp 1480 2926 14617
intro 14618
dne 14619
mp 1478 14614 14620
intro 14621
mp 1480 2926 7776
intro 14623
dne 14624
mp 1433 14622 14625
intro 14626
mp 1481 14627 2926
mp 14500 2926 14628
intro 14629
gen 14630
mp 1483 2926 14631
intro 14632
dne 14633
intro 14634
gen 14635
mp 14429 14484 14636
gen 14637
mp 1486 14412 14638
intro 14639
+ 9948 1
= 14641 69
imp 14642 89
all 14643
imp 14644 89
= 25 9948
imp 14646 89
all 14647
imp 14648 89
= 113 10793
imp 14650 89
all 14651
imp 14652 89
+ 10793 1
= 14654 5
imp 14655 89
all 14656
imp 14657 89
imp 14658 121
imp 14653 14659
spec 9408 5427 9409
spec 14660 59 14661
= 5 5427
spec 9247 5427 9248
= 1 9948
refl 5427
law 14666
subst 14665 5427 5 9971 14667
mp 14663 14664 14668
mp 14649 14662 14669
= 14654 148
imp 14671 89
all 14672
imp 14673 89
imp 1433 14674
imp 5050 14675
= 147 10804
imp 14677 89
all 14678
imp 14679 89
imp 108 14680
imp 5127 14681
all 14682
= 297 112
imp 14684 89
all 14685
imp 14686 89
* 251 17
+ 14688 1
= 14689 148
imp 14690 89
all 14691
imp 14692 89
imp 108 14693
imp 14687 14694
all 14695
all 14696
spec 157 5 2926
spec 14697 5 14698
spec 14683 51 14699
spec 14676 1 14700
mp 4927 14701 7809
mp 1433 14702 2926
mp 14645 14670 14703
intro 14704
gen 14705
gen 14706
mp 1464 14640 14707
intro 14708
+ 12535 1
= 14710 12533
imp 14711 89
all 14712
imp 14713 89
= 10672 18
imp 14715 89
all 14716
imp 14717 89
imp 14718 9405
all 14719
spec 166 5 2926
spec 14720 1 14721
spec 164 51 14722
= 169 12533
imp 14724 89
all 14725
imp 14726 89
= 14710 168
imp 14728 89
all 14729
imp 14730 89
+ 10956 1
= 14732 232
imp 14733 89
all 14734
imp 14735 89
= 14732 5
imp 14737 89
all 14738
imp 14739 89
imp 6494 14740
imp 14736 14741
+ 10122 1
= 14743 17
imp 14744 89
all 14745
imp 14746 89
= 14743 5
imp 14748 89
all 14749
imp 14750 89
imp 108 14751
imp 14747 14752
all 14753
spec 125 12533 2926
spec 14754 6 14755
spec 14742 4695 14756
= 12533 6
imp 12537 14740
spec 110 12533 2926
spec 14759 6 14760
subst 14361 6 3551 12550 14363
subst 12537 3551 6 14762 12534
mp 14758 14761 14763
mp 14731 14757 14764
= 7 12533
imp 14766 89
all 14767
imp 14768 89
= 233 168
imp 14770 89
all 14771
imp 14772 89
imp 186 6494
imp 14773 14774
spec 7858 193 7859
spec 14775 4695 14776
mp 173 14777 2926
= 193 4695
imp 12560 186
spec 110 193 2926
spec 14780 4695 14781
subst 12563 4695 216 12562 12577
subst 12560 216 4695 14783 12579
mp 14779 14782 14784
mp 14769 14778 14785
mp 14727 14765 14786
mp 14714 14723 14787
intro 14788
gen 14789
gen 14790
mp 1457 14709 14791
intro 14792
= 10452 1536
imp 14794 89
all 14795
imp 14796 89
* 112 64
= 14798 69
spec 14795 64 2926
* 127 10604
= 14801 1
* 1442 5
* 10804 17
= 14804 11929
refl 14803
law 14806
subst 14805 1442 17 2926 14807
= 1 14804
spec 11312 1 11313
spec 10839 5 14810
subst 14809 14803 14798 14811 14807
subst 14802 14803 69 14808 14812
mp 14799 14800 14813
intro 14814
mp 14797 2926 14815
intro 14816
gen 14817
mp 1445 2926 14818
intro 14819
dne 14820
intro 14821
gen 14822
gen 14823
gen 14824
mp 1454 14793 14825
intro 14826
+ 12097 1
= 14828 69
imp 14829 89
all 14830
imp 14831 89
= 216 12097
imp 14833 89
all 14834
imp 14835 89
= 14828 5
imp 14837 89
all 14838
imp 14839 89
imp 14840 1433
imp 14836 14841
spec 14465 12097 14466
spec 14842 59 14843
= 51 12097
= 51 1
imp 14846 1433
spec 110 51 2926
spec 14847 12097 14848
= 1 12097
refl 12097
law 14851
subst 14850 12097 51 12112 14852
mp 14845 14849 14853
mp 14836 14844 14854
= 14828 148
imp 14856 89
all 14857
imp 14858 89
imp 1433 14859
imp 1665 14860
= 9472 10804
imp 14862 89
all 14863
imp 14864 89
imp 108 14865
imp 1547 14866
all 14867
spec 9487 5 9488
spec 14868 51 14869
spec 14861 1 14870
mp 1429 14871 2926
mp 1433 14872 2926
mp 14832 14855 14873
intro 14874
intro 14875
gen 14876
gen 14877
mp 1441 14827 14878
intro 14879
imp 97 1424
spec 175 0 2926
spec 14881 1 14882
mp 97 14883 11586
gen 14884
mp 1425 14880 14885
intro 14886
= 51 312
imp 14888 89
all 14889
imp 14890 89
imp 14891 89
imp 311 14892
imp 14893 89
= 51 332
imp 14895 89
all 14896
imp 14897 89
imp 14898 89
imp 330 14899
imp 14900 89
= 51 351
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
imp 349 14906
imp 14907 89
imp 14901 14908
imp 1405 14909
all 14910
all 14911
imp 14894 89
imp 14912 14913
imp 14914 89
imp 14915 89
imp 14894 14916
imp 14917 89
imp 14918 89
all 14919
imp 14920 89
spec 1418 51 2926
s 12097
= 307 14923
imp 14924 89
all 14925
imp 14926 89
* 1 14923
+ 14928 51
= 51 14929
imp 14930 89
all 14931
imp 14932 89
imp 14933 89
imp 14927 14934
imp 14935 89
* 168 51
s 14937
= 7 14938
imp 14939 89
all 14940
imp 14941 89
* 1 14938
+ 14943 5
= 51 14944
imp 14945 89
all 14946
imp 14947 89
imp 14948 89
imp 14942 14949
imp 14950 89
* 343 51
s 14952
= 342 14953
imp 14954 89
all 14955
imp 14956 89
* 1 14953
+ 14958 340
= 51 14959
imp 14960 89
all 14961
imp 14962 89
imp 14963 89
imp 14957 14964
imp 14965 89
imp 14951 14966
imp 1405 14967
all 14968
all 14969
imp 14936 89
imp 14970 14971
imp 14972 89
imp 14973 89
imp 14936 14974
imp 14975 89
spec 14919 51 2926
+ 306 0
= 14978 14923
spec 14925 0 2926
= 14978 1
= 1 14923
= 14923 1
= 14923 193
refl 14923
law 14985
subst 14984 12097 51 12112 14986
subst 14983 306 3528 3673 14987
subst 14982 14923 3528 14988 14986
= 14978 12565
refl 14978
law 14991
subst 14990 306 3528 3673 14992
subst 14981 3643 3528 3647 14993
subst 14981 3528 14923 14989 14994
mp 14979 14980 14995
intro 14996
mp 14927 2926 14997
* 0 14923
+ 14999 51
= 51 15000
spec 14931 0 2926
= 1 15000
= 15000 1
+ 0 51
spec 3 51 2926
= 15000 4695
= 14999 1
* 0 3528
spec 49 3528 2926
= 14999 48
refl 14999
law 15012
subst 15011 14923 3528 14988 15013
subst 15008 15009 0 15010 15014
refl 15000
law 15016
subst 15007 14999 0 15015 15017
subst 15004 15005 51 15006 15018
subst 15003 15000 51 15019 15017
mp 15001 15002 15020
intro 15021
mp 14933 14998 15022
intro 15023
mp 14936 2926 15024
mp 14970 2926 7871
mp 14936 15026 15024
intro 15027
mp 14973 15025 15028
intro 15029
mp 14976 14977 15030
intro 15031
mp 14921 14922 15032
intro 15033
mp 1420 14887 15034
intro 15035
intro 2926
mp 1401 15036 15037
intro 15038
mp 1145 15039 15037
intro 15040
mp 1012 15041 15037
intro 15042
mp 844 15043 15037
intro 15044
spec 7858 1 7859
spec 11580 5 15046
spec 6730 1 6731
mp 108 15048 2926
mp 187 15049 2926
mp 186 15047 15050
mp 204 15051 2926
mp 4922 7845 15052
intro 15053
dne 15054
intro 15055
intro 15056
gen 15057
gen 15058
mp 215 15045 15059
intro 15060
mp 192 14091 2926
spec 1147 1 2926
+ 234 5
= 15064 1
= 1 133
refl 135
law 15067
subst 15066 135 17 2926 15068
subst 9763 17 135 15069 9770
= 15064 128
+ 51 7608
+ 112 193
+ 127 6
= 1 15074
= 15074 1
+ 112 216
+ 127 3551
= 15078 1
+ 51 113
+ 51 7424
= 15081 216
spec 10346 1 10347
refl 15080
law 15084
subst 15082 113 7608 15083 15085
+ 127 216
+ 51 128
= 15087 15088
spec 10358 51 10359
spec 15089 1 15090
subst 15079 15080 15072 15086 15091
= 15074 128
refl 15073
law 15094
subst 15093 193 216 12579 15095
subst 15076 15077 15072 15092 15096
subst 15075 15073 15072 15097 15095
+ 3801 1
+ 4227 5
= 15100 1
+ 4227 1
= 15102 15088
spec 3555 112 3556
spec 15103 1 15104
subst 15101 15080 15072 15086 15105
= 15064 13
refl 233
law 15108
subst 15107 232 3801 10973 15109
subst 15065 15099 15072 15106 15110
subst 15065 15072 15073 15098 15111
subst 15071 193 5 13331 15112
subst 15065 135 17 15070 15113
mp 11575 15063 15114
intro 15115
mp 1149 2926 15116
intro 15117
gen 15118
mp 196 15062 15119
intro 15120
dne 15121
mp 11578 2926 15122
intro 15123
= 112 113
= 1 5081
refl 4981
law 15127
subst 15126 4981 17 12948 15128
subst 15125 0 1 14098 15129
subst 2948 25 5 2926 15130
mp 37 2926 15131
intro 15132
dne 15133
mp 11578 2926 15134
intro 15135
mp 192 15124 15136
intro 15137
dne 15138
mp 11578 2926 15139
intro 15140
gen 15141
mp 107 2926 15142
intro 15143
dne 15144
intro 15145
intro 15146
gen 15147
gen 15148
mp 211 15061 15149
intro 15150
imp 186 89
= 8 168
imp 15153 89
all 15154
imp 15155 89
imp 15152 15156
all 15157
imp 206 15158
all 15159
imp 97 89
imp 15161 14432
all 15162
ind 206
mp 97 2926 11586
intro 15165
dne 15166
intro 15167
gen 15168
mp 15163 15164 15169
= 25 232
imp 15171 89
all 15172
imp 15173 89
spec 175 1 2926
spec 174 17 15175
imp 14492 1551
spec 15177 1 2926
= 400 6
imp 15179 89
all 15180
imp 15181 89
imp 1802 15182
spec 175 17 2926
spec 15183 1 15184
mp 121 15185 2926
subst 7855 193 5 13331 15186
mp 11578 2926 15187
intro 15188
mp 1476 15178 15189
mp 1468 15176 15190
subst 14488 193 5 13331 15191
mp 15174 2926 15192
intro 15193
gen 15194
mp 196 15062 15195
intro 15196
dne 15197
mp 15156 2926 15198
intro 15199
spec 97 6 2926
subst 14416 0 1 14098 15201
mp 15156 2926 15202
intro 15203
mp 192 15200 15204
intro 15205
dne 15206
intro 15207
gen 15208
intro 15209
gen 15210
mp 15160 15170 15211
mp 207 15151 15212
intro 15213
= 193 0
imp 15215 89
= 6 193
imp 15217 89
all 15218
imp 15219 89
imp 15216 15220
imp 198 15221
all 15222
= 0 0
imp 15224 89
= 0 193
imp 15226 89
all 15227
imp 15228 89
imp 15225 15229
ind 198
refl 0
law 15232
mp 15224 2926 15233
intro 15234
dne 15235
intro 15236
mp 15230 15231 15237
= 193 193
spec 15218 1 2926
refl 193
law 15241
mp 15239 15240 15242
intro 15243
intro 15244
intro 15245
gen 15246
mp 15223 15238 15247
mp 199 15214 15248
intro 15249
mp 186 15047 2926
spec 110 1 2926
spec 109 5 15252
subst 2956 5 1 2926 3223
mp 3227 15253 15254
mp 204 15251 15255
mp 4922 7845 15256
intro 15257
intro 15258
gen 15259
gen 15260
mp 190 15250 15261
intro 15262
nz 1
law 15264
+ 5 193
= 15266 4979
+ 1 6
= 15268 12565
= 6 0
imp 15269 15270
+ 1 168
= 15272 13
= 168 5
imp 15273 15274
all 15275
spec 46 193 2926
spec 15276 0 15277
spec 15271 5 15278
+ 17 6
= 15280 1
= 1 4981
refl 4979
law 15283
subst 15282 4979 5 5422 15284
subst 12516 5 4979 15285 2926
+ 17 3551
= 15287 1
+ 17 216
= 15289 12526
spec 10199 51 10200
spec 15290 1 15291
subst 15288 3553 12513 12524 15292
= 15280 25
refl 15266
law 15295
subst 15294 193 216 12579 15296
subst 15281 11438 12513 15293 15297
subst 15281 12513 7 12555 15298
subst 15281 7 4979 15286 15299
mp 15267 15279 15300
mp 15215 15265 15301
mp 89 2926 15302
intro 15303
gen 15304
mp 179 2926 15305
intro 15306
dne 15307
intro 15308
gen 15309
mp 182 15263 15310
intro 15311
spec 14771 1 2926
+ 232 5
= 15314 193
= 1 135
refl 25
law 15317
subst 15316 25 5 2926 15318
subst 2956 5 25 15319 3223
= 15314 1
+ 51 42
s 25
s 135
= 1 15324
= 15324 1
+ 42 51
+ 5 112
+ 15328 51
= 15329 1
+ 1 12517
spec 11439 17 11441
+ 1 12535
+ 5 10956
= 15334 8
refl 15333
law 15336
subst 15335 12535 12517 12943 15337
+ 15328 1
= 15339 10197
spec 22 17 9895
spec 15340 51 15341
subst 15330 15333 15331 15338 15342
subst 15330 15331 15322 15332 15343
s 42
= 1 15329
+ 42 0
s 15347
+ 15328 0
s 15349
= 15350 193
add0 42
law 15352
refl 15348
law 15354
subst 15351 15347 42 15353 15355
addS 42 0
law 15357
subst 15330 15348 15345 15356 15358
refl 15327
law 15360
subst 15346 15327 15345 15359 15361
= 15324 193
spec 7609 1 7610
refl 15323
law 15365
subst 15363 25 42 15364 15366
subst 15326 15345 15327 15362 15367
subst 15326 15327 15322 15344 15368
subst 15325 15323 15322 15369 15366
+ 3801 5
= 15371 1
+ 51 135
= 15373 216
refl 12526
law 15375
subst 15374 25 42 15364 15376
= 15099 15080
spec 3555 17 3556
spec 15378 1 15379
subst 15372 12526 15322 15377 15380
= 15314 13
refl 169
law 15383
subst 15382 168 12517 12958 15384
subst 15321 12525 15322 15381 15385
subst 15321 15322 15323 15370 15386
subst 15315 25 5 15320 15387
mp 170 15313 15388
intro 15389
mp 14773 2926 15390
intro 15391
gen 15392
mp 107 2926 15393
intro 15394
dne 15395
intro 15396
gen 15397
gen 15398
mp 176 15312 15399
intro 15400
spec 130 1 2926
+ 113 5
= 15403 18
= 10672 113
= 7424 112
imp 15405 15406
= 7293 8
= 7292 5
imp 15408 15409
all 15410
spec 40 113 2926
spec 15411 17 15412
spec 15407 5 15413
+ 7424 17
= 15415 1
+ 1 15328
+ 133 5
= 1 15418
= 15418 1
+ 17 127
+ 15421 5
= 15422 1
+ 5 7608
spec 32 112 10215
+ 17 7424
= 15426 25
refl 10197
law 15428
subst 15427 113 7608 15083 15429
+ 15421 1
+ 17 128
= 15431 15432
spec 9852 112 9853
spec 15433 1 15434
subst 15423 10197 15424 15430 15435
subst 15423 15424 15417 15425 15436
= 15418 13
spec 10346 5 10347
refl 159
law 15440
subst 15438 135 15328 15439 15441
subst 15420 15339 15417 15437 15442
subst 15419 159 15417 15443 15441
+ 7608 5
+ 5 127
+ 15446 17
= 15447 1
+ 1 135
+ 5 133
= 15450 8
refl 15449
law 15452
subst 15451 135 15328 15439 15453
+ 15446 1
= 15455 10367
spec 22 112 9895
spec 15456 5 15457
subst 15448 15449 15417 15454 15458
= 15415 42
refl 15403
law 15461
subst 15460 113 7608 15083 15462
subst 15416 15445 15417 15459 15463
subst 15416 15417 159 15444 15464
subst 15416 159 18 2926 15465
mp 15404 15414 15466
mp 114 15402 15467
intro 15468
mp 132 2926 15469
intro 15470
gen 15471
mp 162 2926 15472
intro 15473
dne 15474
intro 15475
gen 15476
gen 15477
gen 15478
mp 167 15401 15479
intro 15480
* 251 112
+ 15482 1
= 15483 146
imp 15484 89
all 15485
imp 15486 89
* 436 127
+ 15488 1
= 15489 15482
imp 15490 89
all 15491
imp 15492 89
+ 10580 10452
+ 15482 15494
= 15495 146
spec 15491 15494 2926
+ 10605 64
+ 15488 15498
= 15499 11096
= 1 9733
refl 1647
law 15502
subst 15501 1647 127 2926 15503
subst 8656 127 1647 15504 8658
* 9733 5
+ 10605 15506
+ 15488 15507
* 9733 1
= 15508 15509
= 1 7424
refl 113
law 15512
subst 15511 113 17 2926 15513
subst 9763 17 113 15514 9770
= 15508 1
+ 10580 10720
+ 9776 15517
+ 64 15518
* 1647 113
* 9733 7424
= 1 15521
= 15521 1
+ 5 251
* 15524 7608
+ 17 436
* 15526 15446
= 15527 1
+ 64 10580
+ 9776 10720
+ 15529 15530
+ 10604 10605
* 127 436
+ 9795 15533
+ 15532 15534
= 15535 1
+ 10580 15530
+ 64 15537
+ 10605 15534
+ 10604 15539
= 15540 10623
+ 10605 9822
+ 9795 11961
= 15542 15543
spec 13002 9776 13003
spec 15544 10720 15545
refl 15538
law 15547
subst 15541 15537 15518 15546 15548
+ 15532 1
+ 10604 11961
= 15550 15551
spec 10740 10580 10741
spec 15552 15530 15553
subst 15536 15538 15519 15549 15554
* 5 7608
* 251 7608
+ 15556 15557
* 17 15446
* 436 15446
+ 15559 15560
= 15561 1
+ 15529 15557
+ 15532 15560
= 15564 15550
= 15560 1
+ 10107 15482
+ 10426 15488
= 15568 1
+ 9776 15482
+ 9795 15488
= 15571 9822
spec 10433 112 10434
refl 15570
law 15574
subst 15572 15482 10720 15573 15575
+ 1 15488
= 15568 15577
refl 15567
law 15579
subst 15578 10107 9776 10435 15580
subst 15569 15570 15530 15576 15581
* 436 8
+ 10426 10432
= 15583 15584
* 564 8
* 564 5
+ 15587 13146
= 15586 15588
all 15589
spec 74 251 2926
spec 15590 1 15591
spec 15585 112 15592
subst 15566 15567 15530 15582 15593
refl 15563
law 15595
subst 15565 15557 15530 15594 15596
+ 1 15560
= 15561 15598
= 15559 1
+ 59 10580
+ 69 10605
= 15602 12822
refl 15601
law 15604
subst 15603 59 64 12017 15605
spec 9962 1 9963
spec 72 112 15607
subst 15600 15601 15529 15606 15608
refl 15558
law 15610
subst 15599 15556 15529 15609 15611
subst 15562 15563 15531 15597 15612
* 15526 1
+ 70 10432
= 15614 15615
* 135 1
+ 1442 59
= 15617 15618
all 15619
spec 80 5 2926
spec 15620 251 15621
spec 15616 7608 15622
subst 15528 15558 15531 15613 15623
subst 15528 15531 15519 15555 15624
* 15524 113
* 15526 7424
= 15627 15614
refl 15626
law 15629
subst 15628 113 7608 15083 15630
* 1 7424
= 15521 15632
spec 10055 5 10056
refl 15520
law 15635
subst 15633 1647 15524 15634 15636
subst 15523 15626 15525 15631 15637
subst 15523 15525 15519 15625 15638
subst 15522 15520 15519 15639 15636
+ 9776 10580
+ 64 15641
+ 10720 15642
+ 9795 10605
+ 10604 15644
+ 15533 15645
= 15646 1
+ 10720 15641
+ 64 15648
+ 15533 15644
+ 10604 15650
= 15651 10623
= 15650 1
+ 10720 10580
+ 9776 15654
+ 15533 10605
+ 9795 15656
= 15657 9822
+ 15533 1
+ 1 15533
= 15659 15660
spec 15 10720 2926
spec 15661 10580 15662
refl 15655
law 15664
subst 15658 15654 15517 15663 15665
+ 15533 9822
+ 9795 15659
= 15667 15668
* 251 564
+ 15670 8
+ 15670 1
+ 5 15672
= 15671 15673
all 15674
spec 34 10720 2926
spec 15675 9776 15676
spec 15669 10580 15677
subst 15653 15655 15518 15666 15678
refl 15649
law 15680
subst 15652 15648 15518 15679 15681
+ 15533 10623
+ 10604 15659
= 15683 15684
spec 15675 64 15676
spec 15685 15641 15686
subst 15647 15649 15519 15682 15687
* 1647 1
+ 10580 15689
+ 10720 15690
+ 15533 15507
= 15692 15659
= 15507 1
+ 64 9776
+ 10580 15695
+ 10604 9795
+ 10605 15697
= 15698 1
+ 10580 9776
+ 64 15700
+ 10605 9795
+ 10604 15702
= 15703 10623
spec 12823 9776 12824
refl 15701
law 15706
subst 15704 15700 15641 15705 15707
+ 10605 10623
= 15709 15551
spec 13002 64 13003
spec 15710 9776 15711
subst 15699 15701 15642 15708 15712
= 15507 11961
= 15506 1
* 15524 1
* 15526 5
= 15717 1
+ 59 10107
+ 69 10426
= 15720 1
+ 64 10107
+ 10604 10426
= 15723 10623
refl 15722
law 15725
subst 15724 10107 9776 10435 15726
= 15720 10439
refl 15719
law 15729
subst 15728 59 64 12017 15730
subst 15721 15722 15695 15727 15731
spec 15616 1 15622
subst 15718 15719 15695 15732 15733
= 15506 64
refl 15689
law 15736
subst 15735 1647 15524 15634 15737
subst 15715 15716 15695 15734 15738
refl 15690
law 15740
subst 15714 15689 15695 15739 15741
subst 15694 15696 15642 15713 15742
refl 15691
law 15744
subst 15693 15690 15642 15743 15745
+ 1 15507
= 15508 15747
+ 15482 15690
refl 15749
law 15750
subst 15748 15482 10720 15573 15751
subst 15516 15691 15643 15746 15752
subst 15516 15643 15519 15688 15753
subst 15516 15519 15520 15640 15754
subst 15510 113 17 15515 15755
subst 15500 1647 127 15505 15756
mp 15496 15497 15757
intro 15758
mp 15493 2926 15759
intro 15760
gen 15761
mp 116 2926 15762
intro 15763
dne 15764
mp 15487 2926 15765
intro 15766
gen 15767
mp 131 2926 15768
intro 15769
dne 15770
intro 15771
intro 15772
gen 15773
gen 15774
gen 15775
gen 15776
mp 158 15481 15777
intro 15778
+ 1978 1
= 15780 133
imp 15781 89
all 15782
imp 15783 89
+ 5914 1
= 15785 1978
imp 15786 89
all 15787
imp 15788 89
+ 1978 8
= 15790 133
spec 15787 8 2926
+ 5914 18
= 15793 7608
+ 9733 1
= 15793 15795
= 15793 1
+ 112 251
+ 5 15798
+ 1 15799
+ 1647 113
+ 9733 7424
= 1 15802
= 15802 1
+ 15524 7608
+ 15526 15446
= 15806 1
+ 1 15798
+ 5 15808
spec 32 15798 10215
+ 251 7608
+ 5 15811
+ 436 15446
+ 17 15813
= 15814 25
= 15813 1
+ 1 1978
+ 5 5914
= 15818 8
spec 10055 112 10056
refl 15817
law 15821
subst 15819 1978 15798 15820 15822
+ 436 8
+ 5 714
= 15824 15825
+ 564 8
+ 5 5273
= 15827 15828
all 15829
spec 34 251 2926
spec 15830 1 15831
spec 15826 112 15832
subst 15816 15817 15808 15823 15833
refl 15812
law 15835
subst 15815 15811 15808 15834 15836
+ 15526 1
+ 17 714
= 15838 15839
spec 9852 251 9853
spec 15840 7608 15841
subst 15807 15812 15809 15837 15842
subst 15807 15809 15800 15810 15843
+ 15524 113
+ 15526 7424
= 15846 15838
refl 15845
law 15848
subst 15847 113 7608 15083 15849
+ 1 7424
= 15802 15851
refl 15801
law 15853
subst 15852 1647 15524 15634 15854
subst 15804 15845 15805 15850 15855
subst 15804 15805 15800 15844 15856
subst 15803 15801 15800 15857 15854
+ 15798 13
+ 127 436
+ 15860 9904
= 15861 1
+ 1 15524
+ 112 15863
+ 5 15526
+ 127 15865
= 15866 1
+ 112 15524
+ 1 15868
+ 127 15526
+ 5 15870
= 15871 8
+ 127 25
= 15873 15432
spec 10358 5 10359
spec 15874 251 15875
refl 15869
law 15877
subst 15872 15868 15799 15876 15878
spec 10368 15524 10369
subst 15867 15869 15800 15879 15880
+ 251 13
+ 112 15882
+ 436 9904
+ 127 15884
= 15885 128
= 15884 1
+ 1 1647
+ 5 9733
= 15889 8
refl 15888
law 15891
subst 15890 1647 15524 15634 15892
spec 15826 5 15832
subst 15887 15888 15863 15893 15894
refl 15883
law 15896
subst 15886 15882 15863 15895 15897
+ 15860 1
+ 127 714
= 15899 15900
+ 1647 1
= 15902 10355
all 15903
spec 23 112 2926
spec 15904 251 15905
spec 15901 13 15906
subst 15862 15883 15864 15898 15907
subst 15862 15864 15800 15881 15908
+ 15798 8
+ 15860 18
= 15911 15899
refl 15910
law 15913
subst 15912 8 13 10157 15914
+ 1 18
= 15793 15916
refl 15790
law 15918
subst 15917 1978 15798 15820 15919
subst 15797 15910 15859 15915 15920
subst 15797 15859 15800 15909 15921
subst 15797 15800 15801 15858 15922
subst 15796 113 17 15515 15923
subst 15794 1647 127 15505 15924
mp 15791 15792 15925
intro 15926
mp 15789 2926 15927
intro 15928
gen 15929
mp 116 2926 15930
intro 15931
dne 15932
mp 15784 2926 15933
intro 15934
gen 15935
mp 131 2926 15936
intro 15937
dne 15938
intro 15939
intro 15940
gen 15941
gen 15942
gen 15943
gen 15944
mp 145 15779 15945
intro 15946
= 10366 17
spec 14685 8 2926
+ 251 18
= 15950 1
= 15950 13
= 1 7292
subst 15953 7424 112 2926 7431
refl 112
law 15955
subst 11765 112 7424 15954 15956
+ 1 15446
+ 7292 5
= 1 15959
= 15959 1
+ 7605 5
= 15962 1
+ 5 8690
spec 32 127 10215
+ 17 1647
= 15966 25
spec 10123 1 10124
refl 10367
law 15969
subst 15967 128 8690 15968 15970
+ 7605 1
+ 17 297
= 15972 15973
spec 9852 127 9853
spec 15974 1 15975
subst 15963 10367 15964 15971 15976
subst 15963 15964 15958 15965 15977
= 15959 13
spec 10123 5 10124
refl 10672
law 15981
subst 15979 7424 15446 15980 15982
subst 15961 15455 15958 15978 15983
subst 15960 10672 15958 15984 15982
+ 127 13
+ 251 9904
= 15987 1
+ 5 7292
= 15989 8
refl 15851
law 15991
subst 15990 7424 15446 15980 15992
all 15826
spec 34 127 2926
spec 15994 1 15995
spec 10357 5 15996
subst 15988 15851 15958 15993 15997
= 15950 297
refl 10366
law 16000
subst 15999 8 13 10157 16001
subst 15951 15986 15958 15998 16002
subst 15951 15958 10672 15985 16003
subst 15952 7424 112 15957 16004
subst 15951 113 17 15515 16005
mp 15948 15949 16006
intro 16007
mp 14687 2926 16008
intro 16009
gen 16010
mp 116 2926 16011
intro 16012
dne 16013
mp 9405 2926 16014
intro 16015
gen 16016
mp 116 2926 16017
intro 16018
dne 16019
intro 16020
intro 16021
gen 16022
gen 16023
gen 16024
mp 126 15947 16025
intro 16026
= 4979 1
spec 106 0 2926
= 4981 1
subst 16030 5 1 2926 5422
mp 16028 16029 16031
intro 16032
intro 16033
gen 16034
gen 16035
mp 111 16027 16036
intro 16037
= 4695 193
spec 100 51 2926
= 1 6
subst 16041 193 216 12579 15242
subst 12564 216 193 16042 12562
mp 16039 16040 16043
intro 16044
gen 16045
mp 103 16038 16046
intro 16047
spec 95 1 2926
spec 3 1 2926
mp 3 16049 16050
intro 16051
gen 16052
mp 98 16048 16053
intro 16054
= 12565 1
spec 90 0 2926
mp 16056 16057 12569
intro 16058
gen 16059
mp 93 16055 16060
intro 16061
* 69 193
* 5 193
* 17 16064
= 16063 16065
imp 84 16066
all 16067
* 59 0
* 1 0
* 5 16070
= 16069 16071
ind 84
* 69 0
= 16074 1
* 5 0
* 17 0
= 16077 70
= 1 16076
mul0 1
law 16080
refl 16070
law 16082
subst 16079 16070 0 16081 16083
refl 16076
law 16085
subst 16078 0 16070 16084 16086
= 1 16077
mul0 5
law 16089
subst 16088 16076 0 16090 16086
subst 14092 16076 16071 16087 16091
mul0 59
law 16093
subst 16075 0 16071 16092 16094
mp 16072 16073 16095
* 1536 6
= 16097 1
+ 82 69
* 1536 5
+ 16100 1536
= 16101 1
+ 83 69
+ 13253 1536
= 16104 1
+ 59 5
* 17 16106
+ 69 17
* 112 16108
= 16109 1442
* 17 6
= 1 16111
mulS 5 1
law 16113
refl 16064
law 16115
subst 16112 16064 16106 16114 16116
refl 16107
law 16118
subst 16110 16106 16064 16117 16119
= 1 16109
+ 69 1
* 112 16122
+ 13253 1442
= 16123 16124
spec 10807 59 10808
spec 16125 5 16126
subst 16121 16107 16103 16127 16119
subst 16105 16107 16065 16120 16128
= 16101 12322
refl 16099
law 16131
subst 16130 82 83 2926 16132
subst 16102 16103 16065 16129 16133
mulS 69 1
law 16135
subst 16098 16099 16065 16134 16136
intro 16137
gen 16138
mp 16068 16096 16139
gen 16140
gen 16141
mp 87 16062 16142
intro 16143
+ 112 17
* 16145 5
= 16146 1
* 1 18
* 5 16145
= 16149 1
+ 11929 64
+ 10580 10604
= 16152 1
+ 70 64
+ 148 10604
+ 148 1
= 16155 16156
spec 66 1 2926
spec 65 5 16158
refl 16154
law 16160
subst 16157 64 59 16159 16161
+ 1 10604
= 16152 16163
spec 65 17 16158
refl 16151
law 16166
subst 16164 11929 70 16165 16167
subst 16153 16154 77 16162 16168
* 5 113
+ 10580 59
= 16170 16171
spec 73 17 9999
spec 16172 5 16173
subst 16150 16151 77 16169 16174
* 16145 1
* 1 16145
= 16176 16177
spec 66 18 2926
spec 16178 1 16179
subst 16147 16148 77 16175 16180
gen 16181
gen 16182
gen 16183
mp 81 16144 16184
intro 16185
* 17 15266
* 17 193
+ 69 16188
= 16187 16189
imp 72 16190
all 16191
* 5 12565
+ 59 16076
= 16193 16194
ind 72
* 17 4979
= 16197 1
= 69 1
+ 59 0
+ 69 0
= 16201 16122
refl 16200
law 16203
subst 16202 0 16076 16091 16204
= 1 16201
add0 59
law 16207
subst 16206 16200 59 16208 16204
subst 16199 16200 16194 16205 16209
= 16197 70
refl 16193
law 16212
subst 16211 12565 1 12569 16213
subst 16198 59 16194 16210 16214
mp 16195 16196 16215
* 112 15280
= 16217 1
* 17 9
* 112 508
= 16220 1
+ 68 17
* 112 18
+ 16223 112
= 16224 1
+ 71 17
+ 1536 148
+ 16227 112
= 16228 1
+ 70 17
+ 69 16230
+ 148 112
+ 1536 16232
+ 1536 1
= 16233 16234
* 112 6
= 1 16236
mulS 17 1
law 16238
refl 16188
law 16240
subst 16237 16188 16230 16239 16241
refl 16231
law 16243
subst 16235 16230 16188 16242 16244
+ 16227 1
+ 1536 16156
= 16246 16247
+ 10575 5
+ 16249 1
+ 10575 8
= 16250 16251
all 16252
spec 23 69 2926
spec 16253 70 16254
spec 16248 17 16255
subst 16229 16231 16189 16245 16256
= 16224 7608
refl 16222
law 16259
subst 16258 68 71 2926 16260
subst 16225 16226 16189 16257 16261
mulS 17 8
law 16263
subst 16221 16222 16189 16262 16264
= 16217 1442
addS 5 1
law 16267
refl 16187
law 16269
subst 16266 15266 9 16268 16270
subst 16218 16219 16189 16265 16271
intro 16272
gen 16273
mp 16192 16216 16274
gen 16275
gen 16276
mp 75 16186 16277
intro 16278
= 16064 14118
imp 65 16280
all 16281
= 16070 48
ind 65
= 16076 1
* 0 5
= 1 16286
spec 49 1 2926
refl 48
law 16289
subst 16287 48 0 16288 16290
subst 16285 0 48 16291 16081
mp 16283 16284 16292
= 16111 1
= 16108 1
+ 64 5
= 1 6746
spec 62 1 2926
spec 61 5 16298
refl 14118
law 16300
subst 16297 14118 16296 16299 16301
= 16108 42
refl 16106
law 16304
subst 16303 59 64 2926 16305
subst 16295 16296 14118 16302 16306
subst 16294 16106 14118 16307 16114
intro 16308
gen 16309
mp 16282 16293 16310
gen 16311
mp 67 16279 16312
intro 16313
* 6 193
+ 16064 193
= 16315 16316
imp 61 16317
all 16318
+ 16070 0
= 14242 16320
ind 61
= 14246 1
+ 16076 0
= 1 16324
add0 16070
law 16326
refl 16320
law 16328
subst 16325 16320 16070 16327 16329
subst 14092 16070 16320 16330 16084
subst 16323 0 16320 16331 14250
mp 16321 16322 16332
* 168 6
= 16334 1
+ 340 168
= 16336 1
+ 60 6
+ 69 5
+ 16339 168
= 16340 1
+ 60 5
s 16342
+ 16339 17
s 16344
= 16345 1
+ 16106 1
s 16347
+ 16108 5
s 16349
= 16350 1
+ 16106 193
+ 16108 6
= 16353 15268
refl 16352
law 16355
subst 16354 16106 16064 16117 16356
= 1 16353
addS 16106 1
law 16359
subst 16358 16352 16348 16360 16356
subst 16351 16352 16316 16357 16361
= 16345 193
+ 16339 1
+ 16122 5
= 16364 16365
+ 1630 1
+ 16234 5
= 16367 16368
all 16369
spec 29 59 2926
spec 16370 1 16371
spec 16366 5 16372
refl 16343
law 16374
subst 16363 16342 16347 16373 16375
subst 16346 16348 16316 16362 16376
addS 60 5
law 16378
subst 16341 16343 16316 16377 16379
= 16336 15272
subst 16381 58 60 2926 14370
subst 16337 16338 16316 16380 16382
mulS 6 1
law 16384
subst 16335 14368 16316 16383 16385
intro 16386
gen 16387
mp 16319 16333 16388
gen 16389
mp 63 16314 16390
intro 16391
* 51 193
= 16393 193
imp 56 16394
all 16395
* 51 0
= 16397 0
ind 56
mul0 51
law 16400
mp 16398 16399 16401
* 51 6
= 16403 1
+ 55 51
+ 217 51
= 16406 1
+ 55 0
s 16408
+ 217 0
s 16410
= 16411 1
s 55
= 218 193
refl 16413
law 16415
subst 16414 55 1 2926 16416
= 16411 193
add0 55
law 16419
refl 16409
law 16421
subst 16418 16408 55 16420 16422
subst 16412 16413 193 16417 16423
addS 55 0
law 16425
subst 16407 16409 193 16424 16426
mulS 51 1
law 16428
subst 16404 16405 193 16427 16429
intro 16430
gen 16431
mp 16396 16402 16432
mp 57 16392 16433
intro 16434
= 5427 1
+ 16070 1
+ 16076 5
= 16438 1
= 16438 13
refl 16437
law 16441
subst 16440 16070 0 16081 16442
subst 16439 2 1 16050 16443
mulS 1 0
law 16445
subst 16436 16437 1 16444 16446
gen 16447
mp 54 16435 16448
intro 16449
* 0 193
= 16451 0
imp 49 16452
all 16453
* 0 0
= 16455 0
ind 49
mul0 0
law 16458
mp 16456 16457 16459
* 0 6
= 16461 1
+ 48 0
+ 16286 0
= 16464 1
add0 48
law 16466
subst 16465 48 0 2926 16467
mulS 0 1
law 16469
subst 16462 16463 0 16468 16470
intro 16471
gen 16472
mp 16454 16460 16473
mp 50 16450 16474
intro 16475
= 113 25
imp 16477 8687
= 128 8
= 127 5
imp 16479 16480
all 16481
spec 40 17 2926
spec 16482 5 16483
spec 16478 1 16484
= 135 1
= 15328 1
spec 14 5 12561
subst 16487 13 8 16488 2926
subst 16486 42 8 16489 15364
mp 36 16485 16490
intro 16491
gen 16492
gen 16493
gen 16494
mp 47 16476 16495
intro 16496
+ 17 193
= 16498 15266
imp 16499 37
imp 38 16500
all 16501
= 4979 12565
imp 16503 104
ind 38
subst 16030 12565 1 12569 2926
subst 6727 4979 1 16506 15285
intro 16507
mp 16504 16505 16508
= 15323 9
inj 25 8
law 16511
+ 112 6
= 16513 1
subst 16514 15266 9 16268 2926
= 1 16513
addS 17 1
law 16517
refl 16498
law 16519
subst 16516 16498 15323 16518 16520
subst 15326 16498 9 16515 16521
mp 16510 16512 16522
mp 36 2926 16523
intro 16524
intro 16525
gen 16526
mp 16502 16509 16527
gen 16528
gen 16529
mp 41 16497 16530
intro 16531
+ 112 18
= 16533 1
+ 16145 5
= 16535 1
+ 9904 1
+ 17 112
+ 16538 1
= 16539 10650
spec 9852 17 9853
spec 16540 1 16541
= 16535 13
spec 7609 5 7610
refl 19
law 16545
subst 16543 18 9904 16544 16546
subst 16536 16537 31 16542 16547
= 1 16535
+ 16145 1
= 16550 10649
spec 10674 5 10675
spec 16551 1 16552
subst 16549 19 20 16553 16546
subst 16534 19 31 16548 16554
gen 16555
gen 16556
gen 16557
mp 35 16532 16558
intro 16559
+ 17 13
+ 135 17
= 1 16562
spec 10674 1 10675
spec 9851 5 16564
refl 26
law 16566
subst 16563 26 16561 16565 16567
= 16533 113
refl 20
law 16570
subst 16569 8 13 10157 16571
subst 16534 16561 26 16568 16572
subst 16536 20 26 16573 16553
gen 16574
gen 16575
gen 16576
mp 30 16560 16577
intro 16578
+ 18 193
+ 17 15266
= 16580 16581
imp 21 16582
all 16583
+ 8 0
+ 5 12565
= 16585 16586
ind 21
+ 18 0
= 16589 1
= 18 25
= 1 4979
refl 12565
law 16593
subst 16592 12565 1 12569 16594
refl 8
law 16596
subst 16591 1 12565 16595 16597
add0 8
law 16599
subst 16590 8 16586 16598 16600
mp 16587 16588 16601
+ 16145 6
= 16603 1
s 19
s 16535
= 16606 1
s 20
s 16533
= 16609 1
+ 17 9
+ 112 508
= 16612 113
= 1 15280
subst 16614 15266 9 16268 15296
refl 16611
law 16616
subst 16613 9 15266 16615 16617
= 1 16612
addS 17 8
law 16620
subst 16619 16611 16608 16621 16617
subst 16610 16611 16581 16618 16622
= 16606 193
refl 16605
law 16625
subst 16624 19 20 2926 16626
subst 16607 16608 16581 16623 16627
addS 18 1
law 16629
subst 16604 16605 16581 16628 16630
intro 16631
gen 16632
mp 16584 16602 16633
gen 16634
gen 16635
mp 24 16579 16636
intro 16637
= 15266 12508
imp 14 16639
all 16640
= 12565 2
ind 14
= 1 5475
refl 2
law 16645
subst 16644 2 1 16050 16646
subst 16028 1 2 16647 12569
mp 16642 16643 16648
= 508 1
s 13
= 1 12511
spec 11 1 2926
spec 10 5 16653
subst 16652 12508 16651 16654 12581
= 508 193
refl 9
law 16657
subst 16656 8 13 2926 16658
subst 16650 16651 12508 16655 16659
subst 15281 9 12508 16660 16268
intro 16661
gen 16662
mp 16641 16649 16663
gen 16664
mp 16 16638 16665
intro 16666
+ 6 193
s 15266
= 16668 16669
imp 10 16670
all 16671
+ 193 0
= 16673 12566
ind 10
+ 6 0
= 16676 1
subst 15217 1 12565 16595 15242
add0 193
law 16679
subst 16677 193 12566 16678 16680
mp 16674 16675 16681
+ 168 6
= 16683 1
s 7
s 12514
= 16686 1
s 9
s 508
= 16689 193
refl 16688
law 16691
subst 16690 9 15266 16615 16692
= 16686 193
refl 16685
law 16695
subst 16694 7 9 2926 16696
subst 16687 16688 16669 16693 16697
addS 6 1
law 16699
subst 16684 16685 16669 16698 16700
intro 16701
gen 16702
mp 16672 16682 16703
gen 16704
mp 12 16667 16705
intro 16706
+ 0 193
= 16708 193
imp 3 16709
all 16710
+ 0 0
= 16712 0
ind 3
add0 0
law 16715
mp 16713 16714 16716
+ 0 6
= 16718 1
s 2
s 5475
= 16721 193
refl 16720
law 16723
subst 16722 2 1 2926 16724
addS 0 1
law 16726
subst 16719 16720 193 16725 16727
intro 16728
gen 16729
mp 16711 16717 16730
mp 4 16707 16731"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n3)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ n2) + n12) = n7) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = n2) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n2) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ n2) + n14) = n9) → False)) → False) → (n13 = 0)) → ((((∀ n14 : Nat, (((n9 + n14) = n2) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n9 + n14) = n2) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n2) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n9) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n13) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n11 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n3) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n3 + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n3 + n9) = n2) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n6 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n5 + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n12) = n7) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)) → False)) → False) → False)) → False) → (n4 = ((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n3) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n3 + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n3 + n9) = n2) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n4 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = n3) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n3 + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n3 + n7) = n2) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n3) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n4 = (n6 * n5)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (Nat.succ n1)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ n1) + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1)) → False)) → False) → ((n2 + n3) = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ n1) + n4) = (Nat.succ n0)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * (n2 + n3)) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)) → False)) → False) → False)) → False) → ((((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n13) = n8) → False)) → False) → (n12 = 0)) → ((((∀ n13 : Nat, (((n8 + n13) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n8 + n13) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n8) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n12) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n10 = (n11 * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n4)) → False)) → False) → False)) → False) → (n5 = (((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n4))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n3))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ n2) + n12) = n7)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = n2)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = n2) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n2)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)))) ∧ ((((∃ n14 : Nat, (((Nat.succ n2) + n14) = n9)) → (n13 = 0)) ∧ ((∃ n14 : Nat, ((n9 + n14) = n2)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n9 + n14) = n2) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n2)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n9)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n13) = n15))))))))))) ∧ (n11 = (n12 * n13)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)))) ∧ ((((∃ n9 : Nat, (((Nat.succ n2) + n9) = n3)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n3 + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n3 + n9) = n2) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ (n6 = (n7 * n8)))))) ∧ (n4 = (n5 + n6)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ (Nat.succ 0)))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n12) = n7)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)))) → (n4 = ((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)))) ∧ ((((∃ n9 : Nat, (((Nat.succ n2) + n9) = n3)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n3 + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n3 + n9) = n2) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ (n4 = (n7 * n8)))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → ((((∃ n7 : Nat, (((Nat.succ n2) + n7) = n3)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n3 + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n3 + n7) = n2) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n3)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) → (n4 = (n6 * n5)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = (Nat.succ n1))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ n1) + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1))) → ((n2 + n3) = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ n0))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n0))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * (n2 + n3)) = n5))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7))) + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)))) ∧ ((((∃ n13 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n13) = n8)) → (n12 = 0)) ∧ ((∃ n13 : Nat, ((n8 + n13) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n8 + n13) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n8)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n12) = n14))))))))))) ∧ (n10 = (n11 * n12)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → (((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)))) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n4)))) → (n5 = (((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n4))))))))))))))))) :=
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
