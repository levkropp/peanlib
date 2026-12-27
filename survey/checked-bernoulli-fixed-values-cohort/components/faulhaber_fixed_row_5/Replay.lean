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
s 645
* 646 4
s 647
= 24 648
imp 649 8
all 650
imp 651 8
* 2 648
+ 653 22
= 12 654
imp 655 8
all 656
imp 657 8
imp 658 8
imp 652 659
imp 660 8
= 44 645
imp 662 8
all 663
imp 664 8
s 646
+ 666 2
= 667 45
imp 668 8
all 669
imp 670 8
imp 671 92
= 94 646
imp 673 8
all 674
imp 675 8
= 100 646
= 52 646
imp 678 8
all 679
imp 680 8
imp 681 156
all 682
all 683
* 666 4
s 685
= 160 686
imp 687 8
all 688
imp 689 8
* 2 686
+ 691 45
= 12 692
imp 693 8
all 694
imp 695 8
imp 696 8
imp 690 697
imp 698 8
imp 699 8
imp 684 700
imp 701 8
imp 702 8
imp 116 703
imp 704 8
imp 705 8
all 706
imp 707 8
imp 708 8
all 709
imp 710 8
imp 711 271
imp 712 8
imp 713 8
imp 677 714
imp 715 8
imp 716 8
all 717
imp 718 8
imp 719 8
all 720
imp 721 8
imp 722 8
all 723
imp 724 8
imp 725 8
all 726
imp 727 8
imp 676 728
imp 729 8
imp 672 730
imp 731 8
imp 732 294
imp 733 8
imp 734 8
imp 383 735
imp 736 8
imp 737 8
all 738
imp 739 8
imp 740 8
all 741
imp 742 8
imp 743 325
imp 744 8
imp 745 8
imp 67 746
imp 747 8
imp 748 8
all 749
imp 750 8
imp 751 8
all 752
imp 753 8
imp 665 754
all 755
imp 756 8
imp 661 757
imp 758 8
imp 759 8
imp 21 760
imp 761 8
imp 762 8
all 763
imp 764 8
imp 765 8
all 766
imp 767 8
* 1 233
s 769
= 160 770
imp 771 8
all 772
imp 773 8
* 2 770
+ 775 45
= 363 776
imp 777 8
all 778
imp 779 8
imp 780 8
imp 774 781
imp 782 8
* 103 233
s 784
= 197 785
imp 786 8
all 787
imp 788 8
* 2 785
+ 790 25
= 363 791
imp 792 8
all 793
imp 794 8
imp 795 8
imp 789 796
imp 797 8
* 644 233
s 799
= 24 800
imp 801 8
all 802
imp 803 8
* 2 800
+ 805 22
= 363 806
imp 807 8
all 808
imp 809 8
imp 810 8
imp 804 811
imp 812 8
* 645 233
s 814
= 52 815
imp 816 8
all 817
imp 818 8
* 2 815
+ 820 12
= 363 821
imp 822 8
all 823
imp 824 8
imp 825 8
imp 819 826
imp 827 8
* 1 25
+ 0 829
* 646 22
+ 830 831
s 666
s 833
s 834
s 835
* 836 12
+ 832 837
* 836 4
+ 838 839
= 2 840
imp 828 841
imp 813 842
imp 798 843
imp 783 844
imp 768 845
all 846
all 847
all 848
all 849
all 850
all 851
all 852
= 25 262
imp 854 8
imp 612 855
imp 856 8
imp 857 8
imp 505 858
imp 859 8
imp 860 8
all 861
imp 862 8
imp 863 8
all 864
imp 865 8
* 26 233
s 867
= 52 868
imp 869 8
all 870
imp 871 8
* 2 868
+ 873 12
= 363 874
imp 875 8
all 876
imp 877 8
imp 878 8
imp 872 879
imp 880 8
= 160 25
imp 882 8
all 883
imp 884 8
imp 885 92
+ 25 2
= 887 45
imp 888 8
all 889
imp 890 8
+ 363 22
= 892 99
= 160 200
imp 894 8
all 895
imp 896 8
+ 205 45
= 12 898
imp 899 8
all 900
imp 901 8
imp 902 8
imp 897 903
imp 904 8
imp 905 8
imp 196 906
imp 907 8
imp 908 8
imp 116 909
imp 910 8
imp 911 8
all 912
imp 913 8
imp 914 8
all 915
imp 916 8
= 52 75
imp 918 8
all 919
imp 920 8
imp 921 156
all 922
all 923
* 86 4
s 925
= 197 926
imp 927 8
all 928
imp 929 8
* 2 926
+ 931 25
= 12 932
imp 933 8
all 934
imp 935 8
imp 936 8
imp 930 937
imp 938 8
imp 939 8
imp 924 940
imp 941 8
imp 942 8
imp 116 943
imp 944 8
imp 945 8
all 946
imp 947 8
imp 948 8
all 949
imp 950 8
imp 951 268
imp 952 8
imp 953 8
imp 917 954
imp 955 8
imp 956 8
imp 893 957
imp 958 8
imp 959 8
all 960
imp 961 8
imp 962 8
all 963
imp 964 8
imp 965 8
all 966
imp 967 8
imp 968 8
all 969
imp 970 8
imp 891 971
imp 972 8
imp 886 973
imp 974 8
* 2 4
= 12 976
imp 975 977
imp 881 978
imp 866 979
all 980
all 981
all 982
all 983
all 984
all 985
all 986
= 197 22
imp 988 8
all 989
imp 990 8
= 4 0
imp 991 992
+ 22 2
= 994 25
imp 995 8
all 996
imp 997 8
+ 233 22
= 999 363
= 160 926
imp 1001 8
all 1002
imp 1003 8
+ 931 45
= 12 1005
imp 1006 8
all 1007
imp 1008 8
imp 1009 8
imp 1004 1010
imp 1011 8
imp 1012 8
imp 924 1013
imp 1014 8
imp 1015 8
imp 116 1016
imp 1017 8
imp 1018 8
all 1019
imp 1020 8
imp 1021 8
all 1022
imp 1023 8
= 52 68
imp 1025 8
all 1026
imp 1027 8
imp 1028 156
all 1029
all 1030
s 496
* 1032 4
s 1033
= 197 1034
imp 1035 8
all 1036
imp 1037 8
* 2 1034
+ 1039 25
= 12 1040
imp 1041 8
all 1042
imp 1043 8
imp 1044 8
imp 1038 1045
imp 1046 8
imp 1047 8
imp 1031 1048
imp 1049 8
imp 1050 8
imp 116 1051
imp 1052 8
imp 1053 8
all 1054
imp 1055 8
imp 1056 8
all 1057
imp 1058 8
* 262 45
= 1060 12
imp 1061 8
imp 261 1062
imp 1063 8
imp 1064 8
imp 1059 1065
imp 1066 8
imp 1067 8
imp 1024 1068
imp 1069 8
imp 1070 8
imp 1000 1071
imp 1072 8
imp 1073 8
all 1074
imp 1075 8
imp 1076 8
all 1077
imp 1078 8
imp 1079 8
all 1080
imp 1081 8
imp 1082 8
all 1083
imp 1084 8
imp 998 1085
imp 1086 8
imp 993 1087
imp 1088 8
= 197 23
imp 1090 8
all 1091
imp 1092 8
imp 1093 92
= 24 25
imp 1095 8
all 1096
imp 1097 8
+ 234 22
= 1099 363
= 52 198
imp 1101 8
all 1102
imp 1103 8
imp 1104 156
all 1105
all 1106
s 1032
* 1108 4
s 1109
= 197 1110
imp 1111 8
all 1112
imp 1113 8
* 2 1110
+ 1115 25
= 12 1116
imp 1117 8
all 1118
imp 1119 8
imp 1120 8
imp 1114 1121
imp 1122 8
imp 1123 8
imp 1107 1124
imp 1125 8
imp 1126 8
imp 116 1127
imp 1128 8
imp 1129 8
all 1130
imp 1131 8
imp 1132 8
all 1133
imp 1134 8
imp 1135 268
imp 1136 8
imp 1137 8
imp 1024 1138
imp 1139 8
imp 1140 8
imp 1100 1141
imp 1142 8
imp 1143 8
all 1144
imp 1145 8
imp 1146 8
all 1147
imp 1148 8
imp 1149 8
all 1150
imp 1151 8
imp 1152 8
all 1153
imp 1154 8
imp 1098 1155
imp 1156 8
imp 1094 1157
imp 1158 8
+ 27 2
= 1160 23
imp 1161 8
all 1162
imp 1163 8
= 624 0
imp 1164 1165
= 24 26
imp 1167 8
all 1168
imp 1169 8
= 1099 506
= 52 384
imp 1172 8
all 1173
imp 1174 8
imp 1175 156
all 1176
all 1177
s 86
* 1179 4
s 1180
= 160 1181
imp 1182 8
all 1183
imp 1184 8
* 2 1181
+ 1186 45
= 12 1187
imp 1188 8
all 1189
imp 1190 8
imp 1191 8
imp 1185 1192
imp 1193 8
imp 1194 8
imp 1178 1195
imp 1196 8
imp 1197 8
imp 116 1198
imp 1199 8
imp 1200 8
all 1201
imp 1202 8
imp 1203 8
all 1204
imp 1205 8
+ 45 25
* 262 1207
= 1208 12
imp 1209 8
imp 261 1210
imp 1211 8
imp 1212 8
imp 1135 1213
imp 1214 8
imp 1215 8
imp 1206 1216
imp 1217 8
imp 1218 8
imp 1171 1219
imp 1220 8
imp 1221 8
all 1222
imp 1223 8
imp 1224 8
all 1225
imp 1226 8
imp 1227 8
all 1228
imp 1229 8
imp 1230 8
all 1231
imp 1232 8
imp 1170 1233
imp 1234 8
imp 1166 1235
imp 1236 8
imp 1159 1237
imp 1089 1238
all 1239
all 1240
all 1241
all 1242
= 24 686
imp 1244 8
all 1245
imp 1246 8
+ 691 22
= 12 1248
imp 1249 8
all 1250
imp 1251 8
imp 1252 8
imp 1247 1253
imp 1254 8
= 44 646
imp 1256 8
all 1257
imp 1258 8
* 46 374
s 1260
= 52 1261
imp 1262 8
all 1263
imp 1264 8
* 2 1261
+ 1266 12
= 395 1267
imp 1268 8
all 1269
imp 1270 8
imp 1271 8
imp 1265 1272
imp 1273 8
imp 1274 735
imp 1275 8
imp 1276 8
all 1277
imp 1278 8
imp 1279 8
all 1280
imp 1281 8
imp 1282 325
imp 1283 8
imp 1284 8
imp 67 1285
imp 1286 8
imp 1287 8
all 1288
imp 1289 8
imp 1290 8
all 1291
imp 1292 8
imp 1259 1293
all 1294
imp 1295 8
imp 1255 1296
imp 1297 8
imp 1298 8
imp 21 1299
imp 1300 8
imp 1301 8
all 1302
imp 1303 8
imp 1304 8
all 1305
imp 1306 8
+ 234 2
* 1 363
s 1309
= 1308 1310
imp 1311 8
all 1312
imp 1313 8
* 2 1310
+ 1315 233
= 99 1316
imp 1317 8
all 1318
imp 1319 8
imp 1320 8
imp 1314 1321
imp 1322 8
* 103 363
s 1324
= 160 1325
imp 1326 8
all 1327
imp 1328 8
* 2 1325
+ 1330 45
= 99 1331
imp 1332 8
all 1333
imp 1334 8
imp 1335 8
imp 1329 1336
imp 1337 8
* 644 363
s 1339
= 197 1340
imp 1341 8
all 1342
imp 1343 8
* 2 1340
+ 1345 25
= 99 1346
imp 1347 8
all 1348
imp 1349 8
imp 1350 8
imp 1344 1351
imp 1352 8
* 645 363
s 1354
= 24 1355
imp 1356 8
all 1357
imp 1358 8
* 2 1355
+ 1360 22
= 99 1361
imp 1362 8
all 1363
imp 1364 8
imp 1365 8
imp 1359 1366
imp 1367 8
* 646 363
s 1369
= 52 1370
imp 1371 8
all 1372
imp 1373 8
* 2 1370
+ 1375 12
= 99 1376
imp 1377 8
all 1378
imp 1379 8
imp 1380 8
imp 1374 1381
imp 1382 8
* 1 45
+ 0 1384
* 646 25
+ 1385 1386
* 836 22
+ 1387 1388
+ 1389 837
+ 1390 647
= 2 1391
imp 1383 1392
imp 1368 1393
imp 1353 1394
imp 1338 1395
imp 1323 1396
imp 1307 1397
all 1398
all 1399
all 1400
all 1401
all 1402
all 1403
all 1404
all 1405
imp 1243 1406
imp 987 1407
imp 853 1408
imp 643 1409"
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
s 846
* 847 5
s 848
= 233 849
imp 850 89
all 851
imp 852 89
* 1 849
+ 854 112
= 17 855
imp 856 89
all 857
imp 858 89
imp 859 89
imp 853 860
imp 861 89
= 7 846
imp 863 89
all 864
imp 865 89
s 847
+ 867 1
= 868 251
imp 869 89
all 870
imp 871 89
imp 872 191
= 297 847
imp 874 89
all 875
imp 876 89
= 303 847
= 169 847
imp 879 89
all 880
imp 881 89
imp 882 359
all 883
all 884
* 867 5
s 886
= 363 887
imp 888 89
all 889
imp 890 89
* 1 887
+ 892 251
= 17 893
imp 894 89
all 895
imp 896 89
imp 897 89
imp 891 898
imp 899 89
imp 900 89
imp 885 901
imp 902 89
imp 903 89
imp 319 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 909 89
all 910
imp 911 89
imp 912 473
imp 913 89
imp 914 89
imp 878 915
imp 916 89
imp 917 89
all 918
imp 919 89
imp 920 89
all 921
imp 922 89
imp 923 89
all 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 877 929
imp 930 89
imp 873 931
imp 932 89
imp 933 496
imp 934 89
imp 935 89
imp 584 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
imp 944 526
imp 945 89
imp 946 89
imp 271 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 866 955
all 956
imp 957 89
imp 862 958
imp 959 89
imp 960 89
imp 231 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
* 51 436
s 970
= 363 971
imp 972 89
all 973
imp 974 89
* 1 971
+ 976 251
= 564 977
imp 978 89
all 979
imp 980 89
imp 981 89
imp 975 982
imp 983 89
* 306 436
s 985
= 400 986
imp 987 89
all 988
imp 989 89
* 1 986
+ 991 127
= 564 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 990 997
imp 998 89
* 845 436
s 1000
= 233 1001
imp 1002 89
all 1003
imp 1004 89
* 1 1001
+ 1006 112
= 564 1007
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
imp 1005 1012
imp 1013 89
* 846 436
s 1015
= 169 1016
imp 1017 89
all 1018
imp 1019 89
* 1 1016
+ 1021 17
= 564 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1020 1027
imp 1028 89
* 51 127
+ 0 1030
* 847 112
+ 1031 1032
s 867
s 1034
s 1035
s 1036
* 1037 17
+ 1033 1038
* 1037 5
+ 1039 1040
= 1 1041
imp 1029 1042
imp 1014 1043
imp 999 1044
imp 984 1045
imp 969 1046
all 1047
all 1048
all 1049
all 1050
all 1051
all 1052
all 1053
imp 1054 1054
= 127 59
imp 1056 89
imp 813 1057
imp 1058 89
imp 1059 89
imp 706 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
* 234 436
s 1069
= 169 1070
imp 1071 89
all 1072
imp 1073 89
* 1 1070
+ 1075 17
= 564 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
imp 1074 1081
imp 1082 89
= 363 127
imp 1084 89
all 1085
imp 1086 89
imp 1087 191
= 128 251
imp 1089 89
all 1090
imp 1091 89
+ 564 112
= 1093 302
= 363 403
imp 1095 89
all 1096
imp 1097 89
+ 408 251
= 17 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1098 1104
imp 1105 89
imp 1106 89
imp 399 1107
imp 1108 89
imp 1109 89
imp 319 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
= 169 279
imp 1119 89
all 1120
imp 1121 89
imp 1122 359
all 1123
all 1124
* 290 5
s 1126
= 400 1127
imp 1128 89
all 1129
imp 1130 89
* 1 1127
+ 1132 127
= 17 1133
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
imp 1131 1138
imp 1139 89
imp 1140 89
imp 1125 1141
imp 1142 89
imp 1143 89
imp 319 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
imp 1152 470
imp 1153 89
imp 1154 89
imp 1118 1155
imp 1156 89
imp 1157 89
imp 1094 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1092 1172
imp 1173 89
imp 1088 1174
imp 1175 89
= 17 64
imp 1176 1177
imp 1083 1178
imp 1068 1179
all 1180
all 1181
all 1182
all 1183
all 1184
all 1185
all 1186
imp 1187 1187
= 400 112
imp 1189 89
all 1190
imp 1191 89
= 5 0
imp 1192 1193
= 113 127
imp 1195 89
all 1196
imp 1197 89
+ 436 112
= 1199 564
= 363 1127
imp 1201 89
all 1202
imp 1203 89
+ 1132 251
= 17 1205
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
imp 1204 1210
imp 1211 89
imp 1212 89
imp 1125 1213
imp 1214 89
imp 1215 89
imp 319 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
= 169 272
imp 1225 89
all 1226
imp 1227 89
imp 1228 359
all 1229
all 1230
s 697
* 1232 5
s 1233
= 400 1234
imp 1235 89
all 1236
imp 1237 89
* 1 1234
+ 1239 127
= 17 1240
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
imp 1238 1245
imp 1246 89
imp 1247 89
imp 1231 1248
imp 1249 89
imp 1250 89
imp 319 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
* 59 251
= 1260 17
imp 1261 89
imp 464 1262
imp 1263 89
imp 1264 89
imp 1259 1265
imp 1266 89
imp 1267 89
imp 1224 1268
imp 1269 89
imp 1270 89
imp 1200 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 1198 1285
imp 1286 89
imp 1194 1287
imp 1288 89
= 400 232
imp 1290 89
all 1291
imp 1292 89
imp 1293 191
= 233 127
imp 1295 89
all 1296
imp 1297 89
+ 437 112
= 1299 564
= 169 401
imp 1301 89
all 1302
imp 1303 89
imp 1304 359
all 1305
all 1306
s 1232
* 1308 5
s 1309
= 400 1310
imp 1311 89
all 1312
imp 1313 89
* 1 1310
+ 1315 127
= 17 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
imp 1314 1321
imp 1322 89
imp 1323 89
imp 1307 1324
imp 1325 89
imp 1326 89
imp 319 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
imp 1335 470
imp 1336 89
imp 1337 89
imp 1224 1338
imp 1339 89
imp 1340 89
imp 1300 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
all 1353
imp 1354 89
imp 1298 1355
imp 1356 89
imp 1294 1357
imp 1358 89
+ 235 1
= 1360 232
imp 1361 89
all 1362
imp 1363 89
= 8 0
imp 1364 1365
= 233 234
imp 1367 89
all 1368
imp 1369 89
= 1299 707
= 169 585
imp 1372 89
all 1373
imp 1374 89
imp 1375 359
all 1376
all 1377
s 290
* 1379 5
s 1380
= 363 1381
imp 1382 89
all 1383
imp 1384 89
* 1 1381
+ 1386 251
= 17 1387
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
imp 1385 1392
imp 1393 89
imp 1394 89
imp 1378 1395
imp 1396 89
imp 1397 89
imp 319 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
all 1404
imp 1405 89
+ 251 127
* 59 1407
= 1408 17
imp 1409 89
imp 464 1410
imp 1411 89
imp 1412 89
imp 1335 1413
imp 1414 89
imp 1415 89
imp 1406 1416
imp 1417 89
imp 1418 89
imp 1371 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
all 1431
imp 1432 89
imp 1370 1433
imp 1434 89
imp 1366 1435
imp 1436 89
imp 1359 1437
imp 1289 1438
all 1439
all 1440
all 1441
all 1442
imp 1443 1443
= 169 0
imp 1445 89
all 1446
imp 1447 89
imp 1448 359
all 1449
all 1450
imp 319 89
imp 1451 1452
imp 1453 89
imp 1454 89
imp 319 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
= 216 6
imp 1464 89
all 1465
imp 1466 89
all 1467
= 216 17
imp 1469 89
all 1470
imp 1471 89
= 216 5
imp 1473 89
all 1474
imp 1475 89
= 216 69
imp 1477 89
all 1478
imp 1479 89
imp 1476 1480
imp 1472 1481
all 1482
all 1483
* 112 1
= 1485 17
imp 1486 89
all 1487
imp 1488 89
= 1485 69
imp 1490 89
all 1491
imp 1492 89
imp 1489 1493
all 1494
all 1495
all 1496
imp 173 108
all 1498
all 1499
= 25 69
imp 1501 89
all 1502
imp 1503 89
imp 1476 1504
all 1505
all 1506
= 8 112
imp 1508 89
all 1509
imp 1510 89
= 59 17
imp 1512 89
all 1513
imp 1514 89
imp 1511 1515
imp 1476 1516
all 1517
imp 121 89
imp 1518 1519
imp 1520 89
imp 1521 89
imp 1476 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
all 1527
all 1528
= 7 232
imp 1530 89
all 1531
imp 1532 89
* 232 1
+ 1534 5
= 1535 17
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
imp 1533 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
all 1545
all 1546
* 326 1
+ 1548 5
= 1549 127
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
imp 330 1554
imp 1555 89
imp 1556 339
all 1557
all 1558
all 1559
all 1560
imp 339 89
all 1562
imp 1563 89
all 1564
all 1565
all 1566
imp 1476 197
all 1568
* 5 5
* 5 1570
s 1571
= 58 1572
imp 1573 89
all 1574
imp 1575 89
imp 1476 1576
all 1577
* 112 17
* 1579 59
* 148 70
= 1580 1581
all 1582
all 1583
all 1584
all 1585
= 216 127
imp 1587 89
all 1588
imp 1589 89
= 8 127
imp 1591 89
all 1592
imp 1593 89
= 59 251
imp 1595 89
all 1596
imp 1597 89
imp 1594 1598
imp 1476 1599
all 1600
= 25 112
imp 1602 89
all 1603
imp 1604 89
= 7 17
imp 1606 89
all 1607
imp 1608 89
* 168 251
s 1610
* 1611 5
* 232 251
s 1613
* 1614 1
s 1615
= 1612 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1609 1623
imp 1605 1624
imp 1601 1625
imp 1590 1626
all 1627
all 1628
all 1629
all 1630
s 70
* 5 1632
+ 1633 1
* 17 1634
s 1635
s 69
* 1637 1632
= 1636 1638
all 1639
all 1640
all 1641
= 59 112
imp 1643 89
all 1644
imp 1645 89
imp 204 1646
imp 1476 1647
all 1648
= 7 112
imp 1650 89
all 1651
imp 1652 89
* 6 127
s 1654
* 1655 1
* 258 17
s 1657
= 1656 1658
imp 1659 89
all 1660
imp 1661 89
imp 1653 1662
all 1663
imp 1664 89
all 1665
imp 1666 89
imp 1649 1667
imp 1472 1668
all 1669
all 1670
s 1534
+ 1579 5
* 1672 1673
+ 17 1674
* 1 1673
+ 1676 17
* 1677 232
+ 1678 5
= 1675 1679
all 1680
all 1681
all 1682
all 1683
* 258 1
= 1685 5
imp 1686 89
all 1687
imp 1688 89
+ 251 5
= 1690 264
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
imp 262 1695
imp 1696 89
imp 1689 1697
imp 271 1698
all 1699
all 1700
all 1701
all 1702
all 1703
= 216 112
imp 1705 89
all 1706
imp 1707 89
= 59 127
imp 1709 89
all 1710
imp 1711 89
imp 1511 1712
imp 1476 1713
all 1714
= 5 264
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 262 1720
imp 1721 89
= 169 251
imp 1723 89
all 1724
imp 1725 89
* 168 436
s 1727
= 7 1728
imp 1729 89
all 1730
imp 1731 89
* 1 1728
+ 1733 5
= 564 1734
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
imp 1732 1739
imp 1740 89
= 112 1734
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
imp 1732 1746
imp 1747 89
imp 1741 1748
imp 1726 1749
all 1750
all 1751
imp 1752 89
imp 1722 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1511 1758
imp 1715 1759
imp 1708 1760
all 1761
all 1762
all 1763
all 1764
imp 339 1594
all 1766
all 1767
all 1768
all 1769
imp 200 1609
all 1771
all 1772
= 400 252
imp 1774 89
all 1775
imp 1776 89
* 234 5
+ 1778 112
= 1779 251
* 234 1
+ 1781 17
= 1782 251
imp 1783 204
imp 1780 1784
imp 1777 1785
all 1786
all 1787
all 1788
all 1789
all 1790
all 1791
= 169 232
imp 1793 89
all 1794
imp 1795 89
+ 1534 17
= 1797 127
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1796 1802
imp 1803 89
= 1535 127
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
imp 1533 1809
imp 1810 89
imp 1811 104
imp 1804 1812
all 1813
all 1814
all 1815
all 1816
imp 339 1556
all 1818
all 1819
all 1820
all 1821
= 7 258
imp 1823 89
all 1824
imp 1825 89
+ 263 5
= 251 1827
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
imp 1826 1832
imp 1833 89
imp 1834 104
imp 271 1835
all 1836
all 1837
all 1838
all 1839
all 1840
= 128 5
imp 1842 89
all 1843
imp 1844 89
* 168 127
s 1846
= 7 1847
imp 1848 89
all 1849
imp 1850 89
* 1 1847
+ 1852 5
= 112 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1851 1858
imp 1859 89
imp 1741 1860
imp 1726 1861
all 1862
all 1863
imp 1864 89
all 1865
imp 1866 89
imp 1845 1867
imp 1518 1868
imp 1476 1869
all 1870
all 1871
all 1872
all 1873
s 1778
= 233 1875
imp 1876 89
all 1877
imp 1878 89
* 1 1875
+ 1880 112
= 17 1881
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1879 1886
imp 1887 89
= 169 436
imp 1889 89
all 1890
imp 1891 89
* 168 564
s 1893
= 7 1894
imp 1895 89
all 1896
imp 1897 89
* 1 1894
+ 1899 5
= 302 1900
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
imp 1898 1905
imp 1906 89
imp 1907 339
imp 1892 1908
all 1909
all 1910
imp 1911 89
imp 1888 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
all 1920
all 1921
all 1922
all 1923
* 168 302
s 1925
= 7 1926
imp 1927 89
all 1928
imp 1929 89
* 1 1926
+ 1931 5
= 697 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1930 1937
imp 1938 89
imp 1939 1741
imp 1726 1940
all 1941
all 1942
= 169 112
imp 1944 89
all 1945
imp 1946 89
= 251 1853
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1851 1952
imp 1953 89
imp 1954 1741
imp 1947 1955
imp 1943 1956
all 1957
all 1958
all 1959
all 1960
all 1961
all 1962
all 1963
imp 1892 359
all 1965
all 1966
imp 1888 89
imp 1967 1968
imp 1969 89
imp 1970 89
imp 319 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
= 169 437
imp 1980 89
all 1981
imp 1982 89
imp 1983 359
all 1984
all 1985
* 234 112
s 1987
+ 1988 1
= 1989 237
imp 1990 89
all 1991
imp 1992 89
+ 242 1987
= 17 1994
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
imp 1993 1999
imp 2000 89
imp 2001 89
imp 1986 2002
imp 2003 89
imp 2004 89
imp 319 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 1979 2013
all 2014
all 2015
imp 1979 89
all 2017
imp 2018 89
all 2019
+ 251 112
= 2021 436
= 363 1234
imp 2023 89
all 2024
imp 2025 89
+ 1239 251
= 17 2027
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
imp 2026 2032
imp 2033 89
imp 2034 89
imp 1231 2035
imp 2036 89
imp 2037 89
imp 319 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
= 169 289
imp 2047 89
all 2048
imp 2049 89
imp 2050 359
all 2051
all 2052
s 302
* 2054 5
s 2055
= 400 2056
imp 2057 89
all 2058
imp 2059 89
* 1 2056
+ 2061 127
= 17 2062
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
imp 2060 2067
imp 2068 89
imp 2069 89
imp 2053 2070
imp 2071 89
imp 2072 89
imp 319 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
= 127 0
imp 712 2082
* 59 302
= 2084 17
imp 2085 89
imp 464 2086
imp 2087 89
imp 2088 89
imp 789 2089
imp 2090 89
imp 2091 89
imp 755 2092
imp 2093 89
imp 2094 89
imp 720 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 718 2109
imp 2110 89
imp 2083 2111
imp 2112 89
imp 466 2113
imp 464 2114
imp 2081 2115
imp 2046 2116
imp 2022 2117
all 2118
all 2119
all 2120
all 2121
all 2122
all 2123
all 2124
= 7 0
imp 2126 89
all 2127
imp 2128 89
= 51 0
imp 2129 2130
+ 0 112
= 2132 127
= 169 697
imp 2134 89
all 2135
imp 2136 89
imp 2137 359
all 2138
all 2139
* 707 5
s 2141
= 363 2142
imp 2143 89
all 2144
imp 2145 89
* 1 2142
+ 2147 251
= 17 2148
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 2146 2153
imp 2154 89
imp 2155 89
imp 2140 2156
imp 2157 89
imp 2158 89
imp 319 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
= 400 218
imp 2168 89
all 2169
imp 2170 89
+ 223 127
= 17 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
imp 2171 2177
imp 2178 89
imp 2179 89
imp 1451 2180
imp 2181 89
imp 2182 89
imp 319 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
* 59 51
= 2192 17
imp 2193 89
imp 464 2194
imp 2195 89
imp 2196 89
imp 2191 2197
imp 2198 89
imp 2199 89
imp 2167 2200
imp 2201 89
imp 2202 89
imp 2133 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 97 2217
imp 2218 89
imp 2131 2219
imp 2220 89
all 2221
imp 180 2130
+ 127 112
= 2224 127
= 400 2142
imp 2226 89
all 2227
imp 2228 89
+ 2147 127
= 17 2230
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
imp 2229 2235
imp 2236 89
imp 2237 89
imp 2140 2238
imp 2239 89
imp 2240 89
imp 319 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 2197
imp 2250 89
imp 2251 89
imp 2167 2252
imp 2253 89
imp 2254 89
imp 2225 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 92 2269
imp 2270 89
imp 2223 2271
imp 2272 89
all 2273
= 400 849
imp 2275 89
all 2276
imp 2277 89
+ 854 127
= 17 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 2278 2284
imp 2285 89
* 252 364
s 2287
= 169 2288
imp 2289 89
all 2290
imp 2291 89
v n17
* 1 2288
+ 2294 17
= 2293 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2292 2300
imp 2301 89
imp 2302 936
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 526
imp 2311 89
imp 2312 89
imp 271 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 866 2321
all 2322
imp 2323 89
imp 2286 2324
imp 2325 89
imp 2326 89
imp 231 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
* 847 272
s 2336
= 169 2337
imp 2338 89
all 2339
imp 2340 89
* 1 2337
+ 2342 17
= 279 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2341 2348
imp 2349 89
= 868 846
imp 2351 89
all 2352
imp 2353 89
imp 2354 191
+ 846 1
= 2356 847
imp 2357 89
all 2358
imp 2359 89
+ 846 112
= 2361 847
= 169 846
imp 2363 89
all 2364
imp 2365 89
imp 2366 359
all 2367
all 2368
imp 2286 89
imp 2369 2370
imp 2371 89
imp 2372 89
imp 319 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 470
imp 2382 89
imp 2383 89
imp 912 2384
imp 2385 89
imp 2386 89
imp 2362 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2360 2401
imp 2402 89
imp 2355 2403
imp 2404 89
imp 2405 496
imp 2406 89
imp 2407 89
imp 2350 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 826
imp 2417 89
imp 2418 89
imp 2335 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
= 233 887
imp 2427 89
all 2428
imp 2429 89
+ 892 112
= 17 2431
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
imp 2430 2436
imp 2437 89
= 7 847
imp 2439 89
all 2440
imp 2441 89
* 252 575
s 2443
= 169 2444
imp 2445 89
all 2446
imp 2447 89
* 1 2444
+ 2449 17
= 596 2450
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
imp 2448 2455
imp 2456 89
imp 2457 936
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 526
imp 2466 89
imp 2467 89
imp 271 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2442 2476
all 2477
imp 2478 89
imp 2438 2479
imp 2480 89
imp 2481 89
imp 231 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
* 252 596
s 2491
= 169 2492
imp 2493 89
all 2494
imp 2495 89
* 1 2492
+ 2497 17
= 364 2498
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
imp 2496 2503
imp 2504 89
imp 2505 936
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 526
imp 2514 89
imp 2515 89
imp 271 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2442 2524
all 2525
imp 2526 89
imp 2438 2527
imp 2528 89
imp 2529 89
imp 231 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
* 252 2293
s 2539
= 169 2540
imp 2541 89
all 2542
imp 2543 89
* 1 2540
+ 2545 17
= 320 2546
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
imp 2544 2551
imp 2552 89
imp 2553 936
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 526
imp 2562 89
imp 2563 89
imp 271 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 866 2572
all 2573
imp 2574 89
imp 2286 2575
imp 2576 89
imp 2577 89
imp 231 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
* 847 279
s 2587
= 169 2588
imp 2589 89
all 2590
imp 2591 89
* 1 2588
+ 2593 17
= 304 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2592 2599
imp 2600 89
imp 2601 2408
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 826
imp 2610 89
imp 2611 89
imp 2586 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2538 2620
imp 256 2321
all 2622
imp 2623 89
imp 250 2624
imp 2625 89
imp 2626 89
imp 231 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
* 252 320
s 2636
= 169 2637
imp 2638 89
all 2639
imp 2640 89
v n19
* 1 2637
+ 2643 17
= 2642 2644
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
imp 2641 2649
imp 2650 89
imp 2651 936
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 526
imp 2660 89
imp 2661 89
imp 271 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 568 2670
all 2671
imp 2672 89
imp 563 2673
imp 2674 89
imp 2675 89
imp 231 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
* 437 304
s 2685
= 169 2686
imp 2687 89
all 2688
imp 2689 89
* 1 2686
+ 2691 17
= 575 2692
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
imp 2690 2697
imp 2698 89
= 868 436
imp 2700 89
all 2701
imp 2702 89
imp 2703 191
= 714 847
imp 2705 89
all 2706
imp 2707 89
= 719 847
imp 912 792
imp 2710 89
imp 2711 89
imp 2709 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2708 2726
imp 2727 89
imp 2704 2728
imp 2729 89
imp 2730 496
imp 2731 89
imp 2732 89
imp 2699 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 826
imp 2742 89
imp 2743 89
imp 2684 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2635 2752
all 2753
imp 2553 499
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 526
imp 2763 89
imp 2764 89
imp 271 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 256 2773
all 2774
imp 2775 89
imp 250 2776
imp 2777 89
imp 2778 89
imp 231 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
* 252 2642
s 2788
= 169 2789
imp 2790 89
all 2791
imp 2792 89
* 1 2789
+ 2794 17
= 598 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2793 2800
imp 2801 89
imp 2802 657
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 526
imp 2811 89
imp 2812 89
imp 271 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 568 2821
all 2822
imp 2823 89
imp 563 2824
imp 2825 89
imp 2826 89
imp 231 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
* 437 575
s 2836
= 169 2837
imp 2838 89
all 2839
imp 2840 89
* 1 2837
+ 2842 17
= 596 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 2841 2848
imp 2849 89
imp 2850 816
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 826
imp 2859 89
imp 2860 89
imp 2835 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2787 2869
all 2870
all 2871
= 2642 281
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
imp 278 2877
imp 2878 89
imp 2879 499
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 526
imp 2888 89
imp 2889 89
imp 271 2890
imp 2891 89
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 256 2898
all 2899
imp 2900 89
imp 250 2901
imp 2902 89
imp 2903 89
imp 231 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
v n21
= 2913 577
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 574 2918
imp 2919 89
imp 2920 657
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 526
imp 2929 89
imp 2930 89
imp 271 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 568 2939
all 2940
imp 2941 89
imp 563 2942
imp 2943 89
imp 2944 89
imp 231 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
= 364 699
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
imp 696 2958
imp 2959 89
imp 2960 816
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2968 826
imp 2969 89
imp 2970 89
imp 2953 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2912 2979
all 2980
all 2981
all 2982
hyp
mp 843 2984 2984
spec 842 564 2985
spec 2983 436 2986
spec 2872 847 2987
spec 2754 846 2988
spec 2621 1 2989
mp 2490 2990 2984
+ 0 970
* 847 251
+ 2992 2993
* 1037 127
+ 2994 2995
* 1037 112
+ 2996 2997
* 847 17
+ 2998 2999
= 5 3000
* 51 564
+ 0 3002
* 847 436
+ 3003 3004
* 1037 251
+ 3005 3006
+ 3007 2995
+ 3008 1032
= 17 3009
= 112 1
* 51 302
+ 0 3012
* 847 564
+ 3013 3014
* 1037 436
+ 3015 3016
+ 3017 3006
* 847 127
+ 3018 3019
= 13 3020
= 1 17
* 846 697
s 3023
= 363 3024
imp 3025 89
all 3026
imp 3027 89
* 1 3024
+ 3029 251
= 289 3030
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 3028 3035
imp 3036 89
+ 437 1
* 845 697
s 3039
= 3038 3040
imp 3041 89
all 3042
imp 3043 89
* 1 3040
+ 3045 436
= 289 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 3044 3051
imp 3052 89
* 306 697
s 3054
= 708 3055
imp 3056 89
all 3057
imp 3058 89
* 1 3055
+ 3060 564
= 289 3061
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
imp 3059 3066
imp 3067 89
+ 2054 1
* 51 697
s 3070
= 3069 3071
imp 3072 89
all 3073
imp 3074 89
* 1 3071
+ 3076 302
= 289 3077
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
imp 3075 3082
imp 3083 89
imp 862 2575
imp 3085 89
imp 3086 89
imp 231 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
+ 1232 1
* 51 289
s 3097
= 3096 3098
imp 3099 89
all 3100
imp 3101 89
* 1 3098
+ 3103 697
= 272 3104
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 3102 3109
imp 3110 89
* 306 289
s 3112
= 3069 3113
imp 3114 89
all 3115
imp 3116 89
* 1 3113
+ 3118 302
= 272 3119
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
imp 3117 3124
imp 3125 89
* 845 289
s 3127
= 708 3128
imp 3129 89
all 3130
imp 3131 89
* 1 3128
+ 3133 564
= 272 3134
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
imp 3132 3139
imp 3140 89
* 846 289
s 3142
= 3038 3143
imp 3144 89
all 3145
imp 3146 89
* 1 3143
+ 3148 436
= 272 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
imp 3147 3154
imp 3155 89
= 1 3018
imp 3156 3157
imp 3141 3158
imp 3126 3159
imp 3111 3160
imp 3095 3161
imp 866 2670
all 3163
imp 3164 89
imp 862 3165
imp 3166 89
imp 3167 89
imp 231 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
* 51 272
s 3177
= 291 3178
imp 3179 89
all 3180
imp 3181 89
* 1 3178
+ 3183 289
= 279 3184
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
imp 3182 3189
imp 3190 89
* 306 272
s 3192
= 3096 3193
imp 3194 89
all 3195
imp 3196 89
* 1 3193
+ 3198 697
= 279 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3197 3204
imp 3205 89
* 845 272
s 3207
= 3069 3208
imp 3209 89
all 3210
imp 3211 89
* 1 3208
+ 3213 302
= 279 3214
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
imp 3212 3219
imp 3220 89
* 846 272
s 3222
= 169 3223
imp 3224 89
all 3225
imp 3226 89
* 1 3223
+ 3228 17
= 279 3229
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 3227 3234
imp 3235 89
+ 0 3070
* 847 302
+ 3237 3238
* 1037 564
+ 3239 3240
+ 3241 1040
= 1 3242
imp 3236 3243
imp 3221 3244
imp 3206 3245
imp 3191 3246
imp 3176 3247
all 3248
imp 2802 936
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3257 526
imp 3258 89
imp 3259 89
imp 271 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 866 3268
all 3269
imp 3270 89
imp 862 3271
imp 3272 89
imp 3273 89
imp 231 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
+ 401 1
* 51 279
s 3284
= 3283 3285
imp 3286 89
all 3287
imp 3288 89
* 1 3285
+ 3290 272
= 304 3291
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
imp 3289 3296
imp 3297 89
* 306 279
s 3299
= 291 3300
imp 3301 89
all 3302
imp 3303 89
* 1 3300
+ 3305 289
= 304 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
imp 3304 3311
imp 3312 89
* 845 279
s 3314
= 233 3315
imp 3316 89
all 3317
imp 3318 89
* 1 3315
+ 3320 112
= 304 3321
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
imp 3319 3326
imp 3327 89
* 846 279
s 3329
= 169 3330
imp 3331 89
all 3332
imp 3333 89
* 1 3330
+ 3335 17
= 304 3336
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
imp 3334 3341
imp 3342 89
+ 0 3097
* 847 697
+ 3344 3345
+ 3346 1038
+ 3347 1040
= 1 3348
imp 3343 3349
imp 3328 3350
imp 3313 3351
imp 3298 3352
imp 3282 3353
all 3354
all 3355
* 252 598
s 3357
= 169 3358
imp 3359 89
all 3360
imp 3361 89
* 1 3358
+ 3363 17
= 2913 3364
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
imp 3362 3369
imp 3370 89
imp 3371 936
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3379 526
imp 3380 89
imp 3381 89
imp 271 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 866 3390
all 3391
imp 3392 89
imp 862 3393
imp 3394 89
imp 3395 89
imp 231 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
* 51 304
s 3405
= 586 3406
imp 3407 89
all 3408
imp 3409 89
* 1 3406
+ 3411 279
= 575 3412
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
imp 3410 3417
imp 3418 89
* 306 304
s 3420
= 400 3421
imp 3422 89
all 3423
imp 3424 89
* 1 3421
+ 3426 127
= 575 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3425 3432
imp 3433 89
* 845 304
s 3435
= 233 3436
imp 3437 89
all 3438
imp 3439 89
* 1 3436
+ 3441 112
= 575 3442
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 3440 3447
imp 3448 89
* 846 304
s 3450
= 169 3451
imp 3452 89
all 3453
imp 3454 89
* 1 3451
+ 3456 17
= 575 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3455 3462
imp 3463 89
+ 0 3177
+ 3465 1032
+ 3466 1038
+ 3467 1040
= 1 3468
imp 3464 3469
imp 3449 3470
imp 3434 3471
imp 3419 3472
imp 3404 3473
all 3474
all 3475
all 3476
* 252 2913
s 3478
= 169 3479
imp 3480 89
all 3481
imp 3482 89
v n22
* 1 3479
+ 3485 17
= 3484 3486
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
imp 3483 3491
imp 3492 89
imp 3493 936
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 526
imp 3502 89
imp 3503 89
imp 271 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 866 3512
all 3513
imp 3514 89
imp 862 3515
imp 3516 89
imp 3517 89
imp 231 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
* 51 575
s 3527
= 363 3528
imp 3529 89
all 3530
imp 3531 89
* 1 3528
+ 3533 251
= 596 3534
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 3532 3539
imp 3540 89
* 306 575
s 3542
= 400 3543
imp 3544 89
all 3545
imp 3546 89
* 1 3543
+ 3548 127
= 596 3549
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
imp 3547 3554
imp 3555 89
* 845 575
s 3557
= 233 3558
imp 3559 89
all 3560
imp 3561 89
* 1 3558
+ 3563 112
= 596 3564
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
imp 3562 3569
imp 3570 89
* 846 575
s 3572
= 169 3573
imp 3574 89
all 3575
imp 3576 89
* 1 3573
+ 3578 17
= 596 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3577 3584
imp 3585 89
imp 3586 1042
imp 3571 3587
imp 3556 3588
imp 3541 3589
imp 3526 3590
all 3591
all 3592
all 3593
all 3594
v n23
= 3596 577
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
imp 574 3601
imp 3602 89
imp 3603 936
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 526
imp 3612 89
imp 3613 89
imp 271 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 866 3622
all 3623
imp 3624 89
imp 862 3625
imp 3626 89
imp 3627 89
imp 231 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
= 364 977
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 975 3641
imp 3642 89
= 364 992
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
imp 990 3648
imp 3649 89
= 364 1007
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
imp 1005 3655
imp 3656 89
= 364 1022
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
imp 1020 3662
imp 3663 89
imp 3664 1042
imp 3657 3665
imp 3650 3666
imp 3643 3667
imp 3636 3668
all 3669
all 3670
all 3671
all 3672
all 3673
mp 1054 2984 2984
spec 1053 697 3675
spec 3674 302 3676
spec 3595 564 3677
spec 3477 436 3678
spec 3356 251 3679
spec 3249 127 3680
spec 3162 5 3681
mp 2335 3682 2984
mp 3084 3683 2984
mp 3068 3684 2984
mp 3053 3685 2984
mp 3037 3686 2984
refl 5
law 3688
subst 3022 5 3008 3687 3689
+ 3018 1
= 3691 3020
= 1 5
= 847 0
imp 2354 3694
* 59 847
= 3696 17
imp 3697 89
imp 464 3698
imp 3699 89
imp 3700 89
imp 2381 3701
imp 3702 89
imp 3703 89
imp 912 3704
imp 3705 89
imp 3706 89
imp 2362 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 2360 3721
imp 3722 89
imp 3695 3723
imp 3724 89
s 3345
= 400 3726
imp 3727 89
all 3728
imp 3729 89
* 1 3726
+ 3731 127
= 289 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3730 3737
imp 3738 89
= 112 59
imp 3740 89
imp 2405 3741
imp 3742 89
imp 3743 89
imp 2601 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
* 847 289
s 3753
= 363 3754
imp 3755 89
all 3756
imp 3757 89
* 1 3754
+ 3759 251
= 272 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 3758 3765
imp 3766 89
* 1 127
= 5 3768
imp 2405 3769
imp 3767 3770
imp 3752 3771
* 847 304
s 3773
= 169 3774
imp 3775 89
all 3776
imp 3777 89
* 1 3774
+ 3779 17
= 575 3780
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
imp 3778 3785
imp 3786 89
imp 2405 1057
imp 3788 89
imp 3789 89
imp 3787 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 2405 1177
imp 2350 3799
imp 3798 3800
all 3801
* 847 575
s 3803
= 169 3804
imp 3805 89
all 3806
imp 3807 89
* 1 3804
+ 3809 17
= 596 3810
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
imp 3808 3815
imp 3816 89
imp 3817 3790
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 2601 3799
imp 3825 3826
all 3827
all 3828
* 437 596
s 3830
= 169 3831
imp 3832 89
all 3833
imp 3834 89
* 1 3831
+ 3836 17
= 364 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 3835 3842
imp 3843 89
imp 2730 1057
imp 3845 89
imp 3846 89
imp 3844 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
* 234 304
s 3856
= 169 3857
imp 3858 89
all 3859
imp 3860 89
* 1 3857
+ 3862 17
= 575 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
imp 3861 3868
imp 3869 89
= 868 127
imp 3871 89
all 3872
imp 3873 89
imp 3874 191
= 128 847
imp 3876 89
all 3877
imp 3878 89
= 1093 847
imp 912 1155
imp 3881 89
imp 3882 89
imp 3880 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3879 3897
imp 3898 89
imp 3875 3899
imp 3900 89
imp 3901 1177
imp 3870 3902
imp 3855 3903
all 3904
all 3905
all 3906
* 437 364
s 3908
= 169 3909
imp 3910 89
all 3911
imp 3912 89
* 1 3909
+ 3914 17
= 2293 3915
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
imp 3913 3920
imp 3921 89
imp 3922 1060
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
* 234 575
s 3931
= 169 3932
imp 3933 89
all 3934
imp 3935 89
* 1 3932
+ 3937 17
= 596 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
imp 3936 3943
imp 3944 89
imp 3945 1178
imp 3930 3946
all 3947
all 3948
all 3949
all 3950
= 320 699
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 696 3956
imp 3957 89
imp 3958 1060
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
= 364 1076
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
imp 1074 3971
imp 3972 89
imp 3973 1178
imp 3966 3974
all 3975
all 3976
all 3977
all 3978
all 3979
mp 1187 2984 2984
spec 1186 697 3981
spec 3980 302 3982
spec 3951 847 3983
spec 3907 846 3984
spec 3829 1 3985
spec 3802 112 3986
spec 3772 847 3987
mp 2416 3988 2984
mp 3739 3989 2984
+ 846 51
= 3991 1
+ 51 51
+ 51 3993
+ 51 3994
+ 51 3995
= 1 847
= 847 1
+ 3995 51
= 3999 1
+ 3994 51
+ 51 4001
= 4002 216
= 4001 1
+ 3993 51
+ 51 4005
= 4006 216
+ 3993 1
+ 51 216
= 4008 4009
+ 51 5
+ 4011 1
+ 51 8
= 4012 4013
all 4014
spec 23 51 2984
spec 4015 51 4016
spec 4010 51 4017
refl 4006
law 4019
subst 4007 4005 3994 4018 4020
+ 3994 1
+ 51 4008
= 4022 4023
spec 4015 3993 4016
spec 4024 51 4025
subst 4004 4006 3995 4021 4026
refl 4002
law 4028
subst 4003 4001 3995 4027 4029
+ 3995 1
+ 51 4022
= 4031 4032
spec 4015 3994 4016
spec 4033 51 4034
subst 4000 4002 3996 4030 4035
s 3995
= 1 3999
+ 3995 0
s 4039
= 4040 193
add0 3995
law 4042
refl 4040
law 4044
subst 4041 4039 3995 4043 4045
addS 3995 0
law 4047
subst 4000 4040 4037 4046 4048
refl 3999
law 4050
subst 4038 3999 4037 4049 4051
= 847 193
= 846 1
s 3994
= 1 4001
+ 3994 0
s 4057
= 4058 193
add0 3994
law 4060
refl 4058
law 4062
subst 4059 4057 3994 4061 4063
addS 3994 0
law 4065
subst 4004 4058 4055 4064 4066
refl 4001
law 4068
subst 4056 4001 4055 4067 4069
= 846 193
= 845 1
s 3993
= 1 4005
= 4005 1
+ 3993 0
s 4076
= 4077 193
add0 3993
law 4079
refl 4077
law 4081
subst 4078 4076 3993 4080 4082
addS 3993 0
law 4084
subst 4075 4077 4073 4083 4085
refl 4005
law 4087
subst 4074 4005 4073 4086 4088
= 845 193
= 1 3993
= 3993 1
+ 51 0
s 4093
= 4094 193
add0 51
law 4096
refl 4094
law 4098
subst 4095 4093 51 4097 4099
addS 51 0
law 4101
subst 4092 4094 306 4100 4102
refl 3993
law 4104
subst 4091 3993 306 4103 4105
refl 845
law 4107
subst 4090 306 3993 4106 4108
subst 4072 4073 4005 4089 4109
subst 4072 4005 3994 4018 4110
refl 846
law 4112
subst 4071 845 3994 4111 4113
subst 4054 4055 4001 4070 4114
subst 4054 4001 3995 4027 4115
refl 847
law 4117
subst 4053 846 3995 4116 4118
subst 3998 4037 3999 4052 4119
subst 3998 3999 3996 4036 4120
subst 3997 847 3996 4121 4118
+ 1 51
= 3991 4123
refl 3991
law 4125
subst 4124 846 3995 4116 4126
subst 3992 3999 3996 4036 4127
subst 3992 3996 847 4122 4128
+ 847 1
= 4130 846
imp 4131 89
all 4132
imp 4133 89
imp 4134 2130
= 2356 846
imp 4136 89
all 4137
imp 4138 89
= 2361 846
= 363 849
imp 4141 89
all 4142
imp 4143 89
+ 854 251
= 17 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 4144 4150
imp 4151 89
imp 4152 89
imp 2369 4153
imp 4154 89
imp 4155 89
imp 319 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 2381 2197
imp 4165 89
imp 4166 89
imp 4164 4167
imp 4168 89
imp 4169 89
imp 4140 4170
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
imp 4139 4184
imp 4185 89
imp 4135 4186
imp 4187 89
= 4130 845
imp 4189 89
all 4190
imp 4191 89
= 846 0
imp 4192 4193
+ 845 1
= 4195 846
imp 4196 89
all 4197
imp 4198 89
+ 845 112
= 4200 846
= 169 845
imp 4202 89
all 4203
imp 4204 89
imp 4205 359
all 4206
all 4207
* 846 5
s 4209
= 400 4210
imp 4211 89
all 4212
imp 4213 89
* 1 4210
+ 4215 127
= 17 4216
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
imp 4214 4221
imp 4222 89
imp 4223 89
imp 4208 4224
imp 4225 89
imp 4226 89
imp 319 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
* 59 846
= 4236 17
imp 4237 89
imp 464 4238
imp 4239 89
imp 4240 89
imp 4235 4241
imp 4242 89
imp 4243 89
imp 4164 4244
imp 4245 89
imp 4246 89
imp 4201 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4199 4261
imp 4262 89
imp 4194 4263
imp 4264 89
imp 4134 191
imp 4164 2384
imp 4267 89
imp 4268 89
imp 4140 4269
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
imp 4280 89
all 4281
imp 4282 89
imp 4139 4283
imp 4284 89
imp 4266 4285
imp 4286 89
= 2356 0
imp 2354 4288
+ 846 127
* 59 4290
= 4291 17
imp 4292 89
imp 464 4293
imp 4294 89
imp 4295 89
imp 2381 4296
imp 4297 89
imp 4298 89
imp 912 4299
imp 4300 89
imp 4301 89
imp 2362 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 2360 4316
imp 4317 89
imp 4289 4318
imp 4319 89
imp 4287 4320
imp 4265 4321
imp 4192 1193
imp 4235 1265
imp 4324 89
imp 4325 89
imp 4164 4326
imp 4327 89
imp 4328 89
imp 4201 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4199 4343
imp 4344 89
imp 4323 4345
imp 4346 89
imp 2354 1365
imp 2381 1413
imp 4349 89
imp 4350 89
imp 912 4351
imp 4352 89
imp 4353 89
imp 2362 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 2360 4368
imp 4369 89
imp 4348 4370
imp 4371 89
imp 4287 4372
imp 4347 4373
all 4374
= 4130 112
imp 4376 89
all 4377
imp 4378 89
imp 4379 1193
= 113 846
imp 4381 89
all 4382
imp 4383 89
= 1199 846
imp 4164 1268
imp 4386 89
imp 4387 89
imp 4385 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4384 4402
imp 4403 89
imp 4380 4404
imp 4405 89
= 4130 232
imp 4407 89
all 4408
imp 4409 89
imp 4410 191
= 233 846
imp 4412 89
all 4413
imp 4414 89
= 1299 846
imp 4164 1338
imp 4417 89
imp 4418 89
imp 4416 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 4415 4433
imp 4434 89
imp 4411 4435
imp 4436 89
= 868 232
imp 4438 89
all 4439
imp 4440 89
imp 4441 1365
= 233 847
imp 4443 89
all 4444
imp 4445 89
= 1299 847
imp 912 1416
imp 4448 89
imp 4449 89
imp 4447 4450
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
imp 4446 4464
imp 4465 89
imp 4442 4466
imp 4467 89
imp 4437 4468
imp 4406 4469
all 4470
all 4471
mp 1443 2984 2984
spec 1442 846 4473
spec 4472 845 4474
spec 4375 846 4475
spec 4322 51 4476
imp 4192 191
imp 4235 470
imp 4479 89
imp 4480 89
imp 4164 4481
imp 4482 89
imp 4483 89
imp 4201 4484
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
imp 4495 89
all 4496
imp 4497 89
imp 4199 4498
imp 4499 89
imp 4478 4500
imp 4501 89
+ 845 51
= 4503 1
= 1 846
subst 4505 846 3995 4116 4113
= 4503 4123
refl 4503
law 4508
subst 4507 845 3994 4111 4509
subst 4504 4001 3995 4027 4510
subst 4504 3995 846 4506 4511
= 2356 845
imp 4513 89
all 4514
imp 4515 89
imp 4516 2130
= 4195 845
imp 4518 89
all 4519
imp 4520 89
= 4200 845
= 363 4210
imp 4523 89
all 4524
imp 4525 89
+ 4215 251
= 17 4527
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
imp 4526 4532
imp 4533 89
imp 4534 89
imp 4208 4535
imp 4536 89
imp 4537 89
imp 319 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4235 2197
imp 4547 89
imp 4548 89
imp 4546 4549
imp 4550 89
imp 4551 89
imp 4522 4552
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
imp 4563 89
all 4564
imp 4565 89
imp 4521 4566
imp 4567 89
imp 4517 4568
imp 4569 89
= 2356 306
imp 4571 89
all 4572
imp 4573 89
= 845 0
imp 4574 4575
= 307 845
imp 4577 89
all 4578
imp 4579 89
+ 306 112
= 4581 845
= 169 306
imp 4583 89
all 4584
imp 4585 89
imp 4586 359
all 4587
all 4588
* 845 5
s 4590
= 400 4591
imp 4592 89
all 4593
imp 4594 89
* 1 4591
+ 4596 127
= 17 4597
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
imp 4595 4602
imp 4603 89
imp 4604 89
imp 4589 4605
imp 4606 89
imp 4607 89
imp 319 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
* 59 845
= 4617 17
imp 4618 89
imp 464 4619
imp 4620 89
imp 4621 89
imp 4616 4622
imp 4623 89
imp 4624 89
imp 4546 4625
imp 4626 89
imp 4627 89
imp 4582 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
imp 4639 89
all 4640
imp 4641 89
imp 4580 4642
imp 4643 89
imp 4576 4644
imp 4645 89
imp 4516 191
imp 4546 4481
imp 4648 89
imp 4649 89
imp 4522 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4521 4664
imp 4665 89
imp 4647 4666
imp 4667 89
= 4195 0
imp 4192 4669
+ 845 127
* 59 4671
= 4672 17
imp 4673 89
imp 464 4674
imp 4675 89
imp 4676 89
imp 4235 4677
imp 4678 89
imp 4679 89
imp 4164 4680
imp 4681 89
imp 4682 89
imp 4201 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4199 4697
imp 4698 89
imp 4670 4699
imp 4700 89
imp 4668 4701
imp 4646 4702
imp 4574 1193
imp 4616 1265
imp 4705 89
imp 4706 89
imp 4546 4707
imp 4708 89
imp 4709 89
imp 4582 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4580 4724
imp 4725 89
imp 4704 4726
imp 4727 89
imp 4192 1365
imp 4235 1413
imp 4730 89
imp 4731 89
imp 4164 4732
imp 4733 89
imp 4734 89
imp 4201 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4199 4749
imp 4750 89
imp 4729 4751
imp 4752 89
imp 4668 4753
imp 4728 4754
all 4755
= 2356 112
imp 4757 89
all 4758
imp 4759 89
imp 4760 1193
= 113 845
imp 4762 89
all 4763
imp 4764 89
= 1199 845
imp 4546 1268
imp 4767 89
imp 4768 89
imp 4766 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4765 4783
imp 4784 89
imp 4761 4785
imp 4786 89
= 2356 232
imp 4788 89
all 4789
imp 4790 89
imp 4791 191
= 233 845
imp 4793 89
all 4794
imp 4795 89
= 1299 845
imp 4546 1338
imp 4798 89
imp 4799 89
imp 4797 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4796 4814
imp 4815 89
imp 4792 4816
imp 4817 89
imp 4410 1365
imp 4164 1416
imp 4820 89
imp 4821 89
imp 4416 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4415 4836
imp 4837 89
imp 4819 4838
imp 4839 89
imp 4818 4840
imp 4787 4841
all 4842
all 4843
spec 1442 845 4473
spec 4844 306 4845
spec 4756 845 4846
spec 4703 51 4847
imp 4574 191
imp 4616 470
imp 4850 89
imp 4851 89
imp 4546 4852
imp 4853 89
imp 4854 89
imp 4582 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4580 4869
imp 4870 89
imp 4849 4871
imp 4872 89
+ 306 51
= 4874 1
= 1 845
subst 4876 845 3994 4111 4108
= 4874 4123
refl 4874
law 4879
subst 4878 306 3993 4106 4880
subst 4875 4005 3994 4018 4881
subst 4875 3994 845 4877 4882
= 4195 306
imp 4884 89
all 4885
imp 4886 89
imp 4887 2130
= 307 306
imp 4889 89
all 4890
imp 4891 89
= 4581 306
= 363 4591
imp 4894 89
all 4895
imp 4896 89
+ 4596 251
= 17 4898
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 4897 4903
imp 4904 89
imp 4905 89
imp 4589 4906
imp 4907 89
imp 4908 89
imp 319 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
imp 4914 89
all 4915
imp 4916 89
imp 4616 2197
imp 4918 89
imp 4919 89
imp 4917 4920
imp 4921 89
imp 4922 89
imp 4893 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4892 4937
imp 4938 89
imp 4888 4939
imp 4940 89
= 4195 51
imp 4942 89
all 4943
imp 4944 89
= 306 0
imp 4945 4946
= 216 306
imp 4948 89
all 4949
imp 4950 89
+ 51 112
= 4952 306
= 169 51
imp 4954 89
all 4955
imp 4956 89
imp 4957 359
all 4958
all 4959
* 306 5
s 4961
= 400 4962
imp 4963 89
all 4964
imp 4965 89
* 1 4962
+ 4967 127
= 17 4968
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
imp 4966 4973
imp 4974 89
imp 4975 89
imp 4960 4976
imp 4977 89
imp 4978 89
imp 319 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
* 59 306
= 4988 17
imp 4989 89
imp 464 4990
imp 4991 89
imp 4992 89
imp 4987 4993
imp 4994 89
imp 4995 89
imp 4917 4996
imp 4997 89
imp 4998 89
imp 4953 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 4951 5013
imp 5014 89
imp 4947 5015
imp 5016 89
imp 4887 191
imp 4917 4852
imp 5019 89
imp 5020 89
imp 4893 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 4892 5035
imp 5036 89
imp 5018 5037
imp 5038 89
= 307 0
imp 4574 5040
+ 306 127
* 59 5042
= 5043 17
imp 5044 89
imp 464 5045
imp 5046 89
imp 5047 89
imp 4616 5048
imp 5049 89
imp 5050 89
imp 4546 5051
imp 5052 89
imp 5053 89
imp 4582 5054
imp 5055 89
imp 5056 89
all 5057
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
imp 4580 5068
imp 5069 89
imp 5041 5070
imp 5071 89
imp 5039 5072
imp 5017 5073
imp 4945 1193
imp 4987 1265
imp 5076 89
imp 5077 89
imp 4917 5078
imp 5079 89
imp 5080 89
imp 4953 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 4951 5095
imp 5096 89
imp 5075 5097
imp 5098 89
imp 4574 1365
imp 4616 1413
imp 5101 89
imp 5102 89
imp 4546 5103
imp 5104 89
imp 5105 89
imp 4582 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 4580 5120
imp 5121 89
imp 5100 5122
imp 5123 89
imp 5039 5124
imp 5099 5125
all 5126
= 4195 112
imp 5128 89
all 5129
imp 5130 89
imp 5131 1193
= 113 306
imp 5133 89
all 5134
imp 5135 89
= 1199 306
imp 4917 1268
imp 5138 89
imp 5139 89
imp 5137 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5136 5154
imp 5155 89
imp 5132 5156
imp 5157 89
= 4195 232
imp 5159 89
all 5160
imp 5161 89
imp 5162 191
= 233 306
imp 5164 89
all 5165
imp 5166 89
= 1299 306
imp 4917 1338
imp 5169 89
imp 5170 89
imp 5168 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5167 5185
imp 5186 89
imp 5163 5187
imp 5188 89
imp 4791 1365
imp 4546 1416
imp 5191 89
imp 5192 89
imp 4797 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
all 5205
imp 5206 89
imp 4796 5207
imp 5208 89
imp 5190 5209
imp 5210 89
imp 5189 5211
imp 5158 5212
all 5213
all 5214
spec 1442 306 4473
spec 5215 51 5216
spec 5127 306 5217
spec 5074 51 5218
imp 4945 191
imp 4987 470
imp 5221 89
imp 5222 89
imp 4917 5223
imp 5224 89
imp 5225 89
imp 4953 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 4951 5240
imp 5241 89
imp 5220 5242
imp 5243 89
= 1 306
refl 306
law 5246
subst 5245 306 3993 4106 5247
= 307 51
imp 5249 89
all 5250
imp 5251 89
imp 5252 2130
= 216 51
imp 5254 89
all 5255
imp 5256 89
= 4952 51
= 363 4962
imp 5259 89
all 5260
imp 5261 89
+ 4967 251
= 17 5263
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
imp 5262 5268
imp 5269 89
imp 5270 89
imp 4960 5271
imp 5272 89
imp 5273 89
imp 319 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 4987 2197
imp 5283 89
imp 5284 89
imp 5282 5285
imp 5286 89
imp 5287 89
imp 5258 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5257 5302
imp 5303 89
imp 5253 5304
imp 5305 89
imp 5040 89
all 5307
imp 5308 89
imp 5309 2130
= 2 51
imp 5311 89
all 5312
imp 5313 89
= 2132 51
imp 5282 2200
imp 5316 89
imp 5317 89
imp 5315 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5314 5332
imp 5333 89
imp 5310 5334
imp 5335 89
imp 5252 191
imp 5282 5223
imp 5338 89
imp 5339 89
imp 5258 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 5257 5354
imp 5355 89
imp 5337 5356
imp 5357 89
= 216 0
imp 4945 5359
+ 51 127
* 59 5361
= 5362 17
imp 5363 89
imp 464 5364
imp 5365 89
imp 5366 89
imp 4987 5367
imp 5368 89
imp 5369 89
imp 4917 5370
imp 5371 89
imp 5372 89
imp 4953 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
imp 4951 5387
imp 5388 89
imp 5360 5389
imp 5390 89
imp 5358 5391
imp 5336 5392
imp 5309 1193
imp 2191 1265
imp 5395 89
imp 5396 89
imp 5282 5397
imp 5398 89
imp 5399 89
imp 5315 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5314 5414
imp 5415 89
imp 5394 5416
imp 5417 89
imp 4945 1365
imp 4987 1413
imp 5420 89
imp 5421 89
imp 4917 5422
imp 5423 89
imp 5424 89
imp 4953 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 4951 5439
imp 5440 89
imp 5419 5441
imp 5442 89
imp 5358 5443
imp 5418 5444
all 5445
= 307 112
imp 5447 89
all 5448
imp 5449 89
imp 5450 1193
= 113 51
imp 5452 89
all 5453
imp 5454 89
= 1199 51
imp 5282 1268
imp 5457 89
imp 5458 89
imp 5456 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5455 5473
imp 5474 89
imp 5451 5475
imp 5476 89
= 307 232
imp 5478 89
all 5479
imp 5480 89
imp 5481 191
= 233 51
imp 5483 89
all 5484
imp 5485 89
= 1299 51
imp 5282 1338
imp 5488 89
imp 5489 89
imp 5487 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5486 5504
imp 5505 89
imp 5482 5506
imp 5507 89
imp 5162 1365
imp 4917 1416
imp 5510 89
imp 5511 89
imp 5168 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5167 5526
imp 5527 89
imp 5509 5528
imp 5529 89
imp 5508 5530
imp 5477 5531
all 5532
all 5533
spec 1442 51 4473
spec 5534 0 5535
spec 5446 51 5536
spec 5393 51 5537
spec 2221 51 2984
mp 5336 5538 5539
spec 2273 51 2984
mp 5306 5540 5541
subst 5244 3993 306 5248 5542
mp 5017 5219 5543
spec 2273 306 2984
mp 4941 5544 5545
subst 4873 4874 845 4883 5546
mp 4646 4848 5547
spec 2273 845 2984
mp 4570 5548 5549
subst 4502 4503 846 4512 5550
mp 4265 4477 5551
spec 2273 846 2984
mp 4188 5552 5553
subst 2405 3991 847 4129 5554
mp 3725 3990 5555
refl 1
law 5557
subst 3693 1 1032 5556 5558
refl 3009
law 5560
subst 3692 1032 1 5559 5561
subst 3021 3008 5 3690 5562
subst 3011 8 3009 5563 2984
intro 5564
mp 825 2984 2984
intro 5566
intro 5567
mp 2417 2984 5568
intro 5569
dne 5570
mp 825 5565 5571
intro 5572
mp 2416 2984 2984
intro 5574
intro 5575
mp 2417 2984 5576
intro 5577
dne 5578
mp 2416 5573 5579
intro 5580
mp 2418 2984 2984
intro 5582
intro 5583
mp 2420 2984 5584
intro 5585
dne 5586
mp 2418 5581 5587
intro 5588
mp 2335 2984 2984
intro 5590
intro 5591
mp 2420 2984 5592
intro 5593
dne 5594
mp 2335 5589 5595
intro 5596
mp 2421 5597 2984
mp 3010 2984 5598
intro 5599
gen 5600
mp 2423 2984 5601
intro 5602
dne 5603
mp 3001 2984 5604
intro 5605
gen 5606
mp 2426 2991 5607
intro 5608
dne 5609
intro 5610
intro 5611
intro 5612
intro 5613
intro 5614
intro 5615
gen 5616
gen 5617
gen 5618
gen 5619
gen 5620
gen 5621
gen 5622
gen 5623
intro 5624
intro 5625
intro 5626
intro 5627
intro 5628
spec 2019 1 2984
= 169 17
imp 5631 89
all 5632
imp 5633 89
imp 5634 2130
= 25 17
imp 5636 89
all 5637
imp 5638 89
= 2021 251
= 363 2056
imp 5641 89
all 5642
imp 5643 89
+ 2061 251
= 17 5645
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 5644 5650
imp 5651 89
imp 5652 89
imp 2053 5653
imp 5654 89
imp 5655 89
imp 319 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 2081 2197
imp 5665 89
imp 5666 89
imp 5664 5667
imp 5668 89
imp 5669 89
imp 5640 5670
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
imp 5681 89
all 5682
imp 5683 89
imp 5639 5684
imp 5685 89
imp 5635 5686
imp 5687 89
* 52 51
= 5689 1
+ 5 0
= 5691 5
+ 17 0
= 5693 17
= 169 564
imp 5695 89
all 5696
imp 5697 89
imp 5698 359
all 5699
all 5700
* 252 5
s 5702
= 400 5703
imp 5704 89
all 5705
imp 5706 89
* 1 5703
+ 5708 127
= 17 5709
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
imp 5707 5714
imp 5715 89
imp 5716 89
imp 5701 5717
imp 5718 89
imp 5719 89
imp 319 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
imp 5725 89
all 5726
imp 5727 89
= 233 218
imp 5729 89
all 5730
imp 5731 89
+ 223 112
= 17 5733
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 5732 5738
imp 5739 89
imp 5740 89
imp 1451 5741
imp 5742 89
imp 5743 89
imp 319 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
= 2192 5
= 233 112
imp 5754 89
all 5755
imp 5756 89
imp 5757 2130
= 113 112
imp 5759 89
all 5760
imp 5761 89
= 1199 436
imp 1259 2197
imp 5764 89
imp 5765 89
imp 2046 5766
imp 5767 89
imp 5768 89
imp 5763 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5762 5783
imp 5784 89
imp 5758 5785
imp 5786 89
imp 5753 5787
imp 5752 5788
imp 5728 5789
imp 5728 5790
imp 5694 5791
+ 112 0
= 5793 112
= 363 439
imp 5795 89
all 5796
imp 5797 89
+ 444 251
= 17 5799
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
imp 5798 5804
imp 5805 89
imp 5806 89
imp 435 5807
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
imp 563 89
imp 435 5819
imp 5820 89
imp 5821 89
imp 319 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
= 400 127
imp 5831 89
all 5832
imp 5833 89
imp 5834 2130
= 128 127
imp 5836 89
all 5837
imp 5838 89
= 1093 564
imp 1152 2197
imp 5841 89
imp 5842 89
imp 1224 5843
imp 5844 89
imp 5845 89
imp 5840 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
imp 5839 5860
imp 5861 89
imp 5835 5862
imp 5863 89
imp 2193 5864
imp 5752 5865
imp 5830 5866
imp 5818 5867
imp 5794 5868
all 5869
+ 127 0
= 5871 127
= 363 251
imp 5873 89
all 5874
imp 5875 89
imp 5876 2130
= 297 251
imp 5878 89
all 5879
imp 5880 89
= 303 302
imp 428 2197
imp 5883 89
imp 5884 89
imp 1118 5885
imp 5886 89
imp 5887 89
imp 5882 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
all 5900
imp 5901 89
imp 5881 5902
imp 5903 89
imp 5877 5904
imp 5905 89
imp 2193 5906
imp 5752 5907
imp 2249 5908
imp 2167 5909
imp 5872 5910
all 5911
all 5912
= 3038 436
imp 5914 89
all 5915
imp 5916 89
imp 5917 2130
= 714 436
imp 5919 89
all 5920
imp 5921 89
= 719 697
= 363 764
imp 5924 89
all 5925
imp 5926 89
+ 769 251
= 17 5928
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
imp 5927 5933
imp 5934 89
imp 5935 89
imp 762 5936
imp 5937 89
imp 5938 89
imp 319 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 789 2197
imp 5948 89
imp 5949 89
imp 5947 5950
imp 5951 89
imp 5952 89
imp 5923 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5922 5967
imp 5968 89
imp 5918 5969
imp 5970 89
imp 2193 5971
imp 464 5972
imp 2081 5973
imp 5664 5974
imp 5640 5975
all 5976
all 5977
all 5978
= 708 564
imp 5980 89
all 5981
imp 5982 89
imp 5983 2082
+ 564 1
= 5985 564
imp 5986 89
all 5987
imp 5988 89
+ 289 112
= 5990 289
= 400 730
imp 5992 89
all 5993
imp 5994 89
+ 735 127
= 17 5996
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
imp 5995 6001
imp 6002 89
imp 6003 89
imp 727 6004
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
imp 6015 2089
imp 6016 89
imp 6017 89
imp 755 6018
imp 6019 89
imp 6020 89
imp 5991 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 5989 6035
imp 6036 89
imp 5984 6037
imp 6038 89
imp 466 6039
imp 464 6040
imp 1259 6041
imp 2046 6042
imp 5763 6043
all 6044
all 6045
all 6046
all 6047
= 2021 564
= 3069 436
imp 6050 89
all 6051
imp 6052 89
imp 6053 2082
= 714 302
imp 6055 89
all 6056
imp 6057 89
= 719 272
= 169 364
imp 6060 89
all 6061
imp 6062 89
imp 6063 359
all 6064
all 6065
s 575
* 6067 5
s 6068
= 363 6069
imp 6070 89
all 6071
imp 6072 89
* 1 6069
+ 6074 251
= 17 6075
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 6073 6080
imp 6081 89
imp 6082 89
imp 6066 6083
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
imp 6094 2092
imp 6095 89
imp 6096 89
imp 6059 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
all 6103
imp 6104 89
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
all 6109
imp 6110 89
imp 6058 6111
imp 6112 89
imp 6054 6113
imp 6114 89
imp 466 6115
imp 464 6116
imp 2081 6117
imp 1224 6118
imp 6049 6119
all 6120
all 6121
all 6122
all 6123
all 6124
spec 2124 5 2984
spec 6125 5 6126
spec 6048 51 6127
spec 5979 0 6128
spec 5913 1 6129
spec 5870 1 6130
spec 5792 51 6131
add0 5
law 6133
mp 5692 6132 6134
mp 1979 6135 2984
mp 1979 6136 2984
mp 1463 6137 2984
* 5 51
* 6139 51
= 6140 1
spec 53 1 2984
= 6140 52
refl 5689
law 6144
subst 6143 52 1 6142 6145
subst 6141 52 1 6142 6146
mp 5690 6138 6147
mp 5688 2984 6148
intro 6149
gen 6150
mp 2018 5630 6151
intro 6152
dne 6153
gen 6154
mp 2274 5629 6155
intro 6156
imp 1448 2130
= 2 17
imp 6159 89
all 6160
imp 6161 89
= 2132 251
imp 5664 2200
imp 6164 89
imp 6165 89
imp 6163 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6162 6180
imp 6181 89
imp 6158 6182
imp 6183 89
* 55 51
= 6185 1
+ 0 5
= 6187 5
+ 0 17
= 6189 17
= 233 5703
imp 6191 89
all 6192
imp 6193 89
+ 5708 112
= 17 6195
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
imp 6194 6200
imp 6201 89
imp 6202 89
imp 5701 6203
imp 6204 89
imp 6205 89
imp 319 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
= 6185 5
= 233 0
imp 6216 89
all 6217
imp 6218 89
imp 6219 2130
= 2 112
imp 6221 89
all 6222
imp 6223 89
= 2132 436
imp 2046 2200
imp 6226 89
imp 6227 89
imp 6225 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 6224 6242
imp 6243 89
imp 6220 6244
imp 6245 89
imp 6215 6246
imp 6214 6247
imp 1463 6248
imp 5728 6249
imp 6190 6250
= 2132 112
= 400 0
imp 6253 89
all 6254
imp 6255 89
imp 6256 2130
= 2 127
imp 6258 89
all 6259
imp 6260 89
= 2132 564
imp 1224 2200
imp 6263 89
imp 6264 89
imp 6262 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6261 6279
imp 6280 89
imp 6257 6281
imp 6282 89
imp 2193 6283
imp 464 6284
imp 2191 6285
imp 5818 6286
imp 6252 6287
all 6288
+ 0 127
= 6290 127
= 233 2142
imp 6292 89
all 6293
imp 6294 89
+ 2147 112
= 17 6296
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 6295 6301
imp 6302 89
imp 6303 89
imp 2140 6304
imp 6305 89
imp 6306 89
imp 319 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
= 363 0
imp 6316 89
all 6317
imp 6318 89
imp 6319 2130
= 2 251
imp 6321 89
all 6322
imp 6323 89
= 2132 302
imp 1118 2200
imp 6326 89
imp 6327 89
imp 6325 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6324 6342
imp 6343 89
imp 6320 6344
imp 6345 89
imp 2193 6346
imp 6315 6347
imp 2191 6348
imp 2167 6349
imp 6291 6350
all 6351
all 6352
= 3038 0
imp 6354 89
all 6355
imp 6356 89
imp 6357 2130
= 2 436
imp 6359 89
all 6360
imp 6361 89
= 2132 697
imp 5947 2200
imp 6364 89
imp 6365 89
imp 6363 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
imp 6362 6380
imp 6381 89
imp 6358 6382
imp 6383 89
imp 2193 6384
imp 464 6385
imp 2191 6386
imp 5664 6387
imp 6163 6388
all 6389
all 6390
all 6391
= 708 0
imp 6393 89
all 6394
imp 6395 89
imp 6396 2082
= 2 564
imp 6398 89
all 6399
imp 6400 89
= 2132 289
imp 2191 2089
imp 6403 89
imp 6404 89
imp 755 6405
imp 6406 89
imp 6407 89
imp 6402 6408
imp 6409 89
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6401 6422
imp 6423 89
imp 6397 6424
imp 6425 89
imp 466 6426
imp 464 6427
imp 2191 6428
imp 2046 6429
imp 6225 6430
all 6431
all 6432
all 6433
all 6434
spec 6125 0 6126
spec 6435 51 6436
spec 6392 5 6437
spec 6353 1 6438
spec 6289 51 6439
spec 6251 1 6440
spec 3 5 2984
mp 6188 6441 6442
mp 1979 6443 2984
mp 1463 6444 2984
mp 1979 6445 2984
* 217 51
= 6447 1
= 6447 52
spec 56 1 2984
refl 6185
law 6451
subst 6449 55 1 6450 6452
subst 6448 52 1 6142 6453
mp 6186 6446 6454
mp 6184 2984 6455
intro 6456
gen 6457
mp 2018 5630 6458
intro 6459
dne 6460
gen 6461
mp 2222 6157 6462
intro 6463
spec 181 436 2984
= 3069 564
imp 6466 89
all 6467
imp 6468 89
= 5985 5
imp 6470 89
all 6471
imp 6472 89
= 3069 5
imp 6474 89
all 6475
imp 6476 89
imp 6473 6477
imp 6469 6478
= 3096 17
imp 6480 89
all 6481
imp 6482 89
= 3096 5
imp 6484 89
all 6485
imp 6486 89
imp 108 6487
imp 6483 6488
all 6489
spec 125 437 2984
spec 6490 251 6491
spec 6479 436 6492
mp 712 6493 2984
spec 716 112 2984
mp 2022 6495 2984
intro 6496
mp 718 6494 6497
mp 5983 6465 6498
intro 6499
dne 6500
intro 6501
mp 2083 2984 6502
+ 302 436
= 6504 697
= 233 1234
imp 6506 89
all 6507
imp 6508 89
+ 1239 112
= 17 6510
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
imp 6509 6515
imp 6516 89
imp 6517 89
imp 1231 6518
imp 6519 89
imp 6520 89
imp 319 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
all 6527
imp 6528 89
* 59 564
= 6530 17
imp 6531 89
imp 6529 6532
imp 6533 89
imp 6534 89
imp 428 6535
imp 6536 89
imp 6537 89
imp 5947 6538
imp 6539 89
imp 6540 89
imp 6505 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
spec 2107 112 2984
+ 564 251
= 6554 302
= 708 403
imp 6556 89
all 6557
imp 6558 89
+ 408 564
= 17 6560
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
imp 6559 6565
imp 6566 89
imp 6567 89
imp 399 6568
imp 6569 89
imp 6570 89
imp 319 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
= 233 2056
imp 6580 89
all 6581
imp 6582 89
+ 2061 112
= 17 6584
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
imp 6583 6589
imp 6590 89
imp 6591 89
imp 2053 6592
imp 6593 89
imp 6594 89
imp 319 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
* 59 436
= 6604 127
imp 6605 89
imp 6603 6606
imp 6607 89
imp 6608 89
imp 1152 6609
imp 6610 89
imp 6611 89
imp 6579 6612
imp 6613 89
imp 6614 89
imp 6555 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
spec 6550 17 2984
+ 436 127
= 6625 564
= 3038 1127
imp 6627 89
all 6628
imp 6629 89
+ 1132 436
= 17 6631
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
imp 6630 6636
imp 6637 89
imp 6638 89
imp 1125 6639
imp 6640 89
imp 6641 89
imp 319 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
* 70 251
= 6651 112
imp 6652 89
imp 6315 6653
imp 6654 89
imp 6655 89
imp 2046 6656
imp 6657 89
imp 6658 89
imp 6650 6659
imp 6660 89
imp 6661 89
imp 6626 6662
imp 6663 89
imp 6664 89
all 6665
imp 6666 89
spec 6621 5 2984
imp 2081 470
imp 6669 89
imp 6670 89
imp 2046 6671
imp 6672 89
imp 6673 89
imp 2022 6674
imp 6675 89
spec 6665 1 2984
mp 2022 2984 2984
mp 2046 2984 2984
mp 2081 2984 2984
mp 464 2984 2984
mp 466 6681 2984
intro 6682
mp 469 6680 6683
intro 6684
mp 6670 6679 6685
intro 6686
mp 6673 6678 6687
intro 6688
mp 6676 6677 6689
intro 6690
mp 6667 6668 6691
intro 6692
mp 6623 6624 6693
intro 6694
mp 6552 6553 6695
intro 6696
intro 6697
mp 2110 6503 6698
intro 6699
intro 6700
intro 6701
intro 6702
intro 6703
intro 6704
gen 6705
gen 6706
gen 6707
gen 6708
gen 6709
gen 6710
gen 6711
mp 2125 6464 6712
intro 6713
imp 250 89
imp 1986 6715
imp 6716 89
imp 6717 89
imp 319 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
imp 2019 6729
all 6730
imp 5752 89
all 6732
imp 6733 89
ind 2019
spec 6732 51 2984
mp 1463 6736 2984
intro 6737
mp 6734 6735 6738
= 169 707
imp 6740 89
all 6741
imp 6742 89
imp 6743 359
all 6744
all 6745
s 252
* 6747 5
s 6748
= 233 6749
imp 6750 89
all 6751
imp 6752 89
* 1 6749
+ 6754 112
= 17 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 6753 6760
imp 6761 89
imp 6762 89
imp 6746 6763
imp 6764 89
imp 6765 89
imp 319 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
spec 6775 58 2984
* 252 112
s 6779
+ 6780 1
= 6781 6749
imp 6782 89
all 6783
imp 6784 89
+ 6754 6779
= 17 6786
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
imp 6785 6791
imp 6792 89
imp 6793 89
imp 6746 6794
imp 6795 89
imp 6796 89
imp 319 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 6214 6805
spec 2015 5 2984
spec 6806 1 6807
mp 1979 6808 2984
mp 2013 6778 6809
intro 6810
mp 6777 2984 6811
intro 6812
gen 6813
mp 2018 2984 6814
intro 6815
dne 6816
intro 6817
gen 6818
mp 6731 6739 6819
mp 2020 6714 6820
intro 6821
* 252 127
s 6823
+ 6824 1
= 6825 6749
imp 6826 89
all 6827
imp 6828 89
+ 6754 6823
= 17 6830
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
imp 6829 6835
imp 6836 89
imp 6837 89
imp 6746 6838
imp 6839 89
imp 6840 89
imp 319 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
= 169 2054
imp 6850 89
all 6851
imp 6852 89
imp 6853 359
all 6854
all 6855
* 437 251
s 6857
+ 6858 1
s 437
* 6860 5
s 6861
= 6859 6862
imp 6863 89
all 6864
imp 6865 89
* 1 6862
+ 6867 6857
= 17 6868
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
imp 6866 6873
imp 6874 89
imp 6875 89
imp 6856 6876
imp 6877 89
imp 6878 89
imp 319 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
= 7 1611
imp 6888 89
all 6889
imp 6890 89
* 1 1611
+ 6892 5
= 436 6893
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
imp 6891 6898
imp 6899 89
imp 6900 339
imp 6853 6901
all 6902
all 6903
imp 6904 89
imp 6875 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
all 6911
s 707
* 6913 5
s 6914
= 233 6915
imp 6916 89
all 6917
imp 6918 89
* 1 6915
+ 6920 112
= 17 6921
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 6919 6926
imp 6927 89
= 169 1232
imp 6929 89
all 6930
imp 6931 89
imp 1741 339
imp 6932 6933
all 6934
all 6935
imp 6936 89
imp 6928 6937
imp 6938 89
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
* 232 17
= 697 1900
imp 6947 89
all 6948
imp 6949 89
imp 6950 89
imp 1898 6951
imp 6952 89
imp 6953 339
imp 1892 6954
all 6955
all 6956
imp 6957 89
imp 1888 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
all 6966
all 6967
spec 1923 5 2984
spec 6968 1 6969
spec 1921 232 6970
spec 6945 6946 6971
imp 6932 359
all 6973
all 6974
* 707 436
s 6976
+ 6977 1
= 6978 6915
imp 6979 89
all 6980
imp 6981 89
+ 6920 6976
= 17 6983
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
imp 6982 6988
imp 6989 89
imp 6990 89
imp 6975 6991
imp 6992 89
imp 6993 89
imp 319 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
= 169 290
imp 7003 89
all 7004
imp 7005 89
imp 7006 359
all 7007
all 7008
* 2054 564
s 7010
+ 7011 1
s 2054
* 7013 5
s 7014
= 7012 7015
imp 7016 89
all 7017
imp 7018 89
* 1 7015
+ 7020 7010
= 17 7021
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
imp 7019 7026
imp 7027 89
imp 7028 89
imp 7009 7029
imp 7030 89
imp 7031 89
imp 319 7032
imp 7033 89
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
all 7038
imp 7039 89
= 112 312
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
imp 311 7045
imp 7046 89
= 251 332
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
imp 330 7052
imp 7053 89
= 251 351
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
imp 349 7059
imp 7060 89
imp 7054 7061
imp 6932 7062
all 7063
all 7064
= 112 6983
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
imp 6982 7070
imp 7071 89
imp 7072 89
imp 7065 7073
imp 7074 89
imp 7075 89
imp 7047 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
spec 7038 5 2984
spec 7079 1 2984
* 51 112
s 7084
= 307 7085
imp 7086 89
all 7087
imp 7088 89
* 1 7085
+ 7090 51
= 127 7091
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
imp 7089 7096
imp 7097 89
= 216 437
imp 7099 89
all 7100
imp 7101 89
= 216 707
imp 7103 89
all 7104
imp 7105 89
s 1030
= 7 7107
imp 7108 89
all 7109
imp 7110 89
* 1 7107
+ 7112 5
= 251 7113
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
imp 7111 7118
imp 7119 89
* 51 17
s 7121
= 7 7122
imp 7123 89
all 7124
imp 7125 89
* 1 7122
+ 7127 5
= 112 7128
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
imp 7126 7133
imp 7134 89
imp 7120 7135
imp 7106 7136
spec 6903 0 2984
spec 7137 51 7138
spec 1467 251 2984
mp 7102 7139 7140
mp 7098 7141 2984
mp 319 2984 7142
= 5 564
imp 7144 89
* 343 251
s 7146
= 342 7147
imp 7148 89
all 7149
imp 7150 89
* 1 7147
+ 7152 340
= 436 7153
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
imp 7151 7158
imp 7159 89
+ 343 1
= 7161 2054
imp 7162 89
all 7163
imp 7164 89
+ 510 1
= 7166 1232
imp 7167 89
all 7168
imp 7169 89
* 510 436
s 7171
= 7 7172
imp 7173 89
all 7174
imp 7175 89
* 1 7172
+ 7177 5
= 564 7178
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
imp 7176 7183
imp 7184 89
= 7 512
imp 7186 89
all 7187
imp 7188 89
+ 517 5
= 251 7190
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
imp 7189 7195
imp 7196 89
imp 7185 7197
imp 7170 7198
imp 1907 6900
imp 7006 7200
all 7201
spec 7202 6 2984
spec 7199 58 7203
= 233 5
imp 7205 89
all 7206
imp 7207 89
= 7166 6
imp 7209 89
all 7210
imp 7211 89
imp 7208 7212
spec 175 6 2984
spec 7213 564 7214
mp 432 7215 2984
mp 7165 7204 7216
= 233 697
imp 7218 89
all 7219
imp 7220 89
* 232 436
s 7222
= 7 7223
imp 7224 89
all 7225
imp 7226 89
* 1 7223
+ 7228 5
= 564 7229
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 7227 7234
imp 7235 89
* 232 5
s 7237
+ 7238 1
= 7239 7172
imp 7240 89
all 7241
imp 7242 89
+ 7177 7237
= 564 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
imp 7243 7249
imp 7250 89
imp 7236 7251
imp 7221 7252
* 343 564
s 7254
= 342 7255
imp 7256 89
all 7257
imp 7258 89
* 1 7255
+ 7260 340
= 302 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
imp 7259 7266
imp 7267 89
imp 1907 7268
imp 2050 7269
all 7270
spec 7271 5 2984
spec 7253 1 7272
mp 432 7273 2984
all 7202
imp 1304 1940
all 7276
all 7277
= 233 1232
imp 7279 89
all 7280
imp 7281 89
imp 1834 7236
imp 7282 7283
imp 7278 7284
* 168 697
s 7286
= 7 7287
imp 7288 89
all 7289
imp 7290 89
* 1 7287
+ 7292 5
= 289 7293
imp 7294 89
all 7295
imp 7296 89
imp 7297 89
imp 7291 7298
imp 7299 89
imp 7300 1907
imp 1375 7301
all 7302
all 7303
imp 6900 1907
imp 7006 7305
imp 7304 7306
all 7307
* 168 289
s 7309
= 7 7310
imp 7311 89
all 7312
imp 7313 89
* 1 7310
+ 7315 5
= 272 7316
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
imp 7314 7321
imp 7322 89
imp 7323 1939
imp 1726 7324
all 7325
all 7326
imp 1741 1939
imp 1947 7328
imp 7327 7329
all 7330
all 7331
* 168 272
s 7333
= 7 7334
imp 7335 89
all 7336
imp 7337 89
* 1 7334
+ 7339 5
= 279 7340
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
imp 7338 7345
imp 7346 89
= 289 1734
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
imp 1732 7352
imp 7353 89
imp 7347 7354
imp 1726 7355
all 7356
all 7357
= 302 1853
imp 7359 89
all 7360
imp 7361 89
imp 7362 89
imp 1851 7363
imp 7364 89
imp 7365 7300
imp 1947 7366
imp 7358 7367
all 7368
all 7369
all 7370
* 168 279
s 7372
= 7 7373
imp 7374 89
all 7375
imp 7376 89
* 1 7373
+ 7378 5
= 304 7379
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
imp 7377 7384
imp 7385 89
imp 7386 1741
imp 1726 7387
all 7388
all 7389
imp 1954 7323
imp 1947 7391
imp 7390 7392
all 7393
all 7394
all 7395
all 7396
= 575 1932
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
imp 1930 7402
imp 7403 89
imp 7404 1741
imp 1726 7405
all 7406
all 7407
= 279 1734
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
imp 1732 7413
imp 7414 89
imp 1954 7415
imp 1947 7416
imp 7408 7417
all 7418
all 7419
all 7420
all 7421
all 7422
spec 1963 251 2984
spec 7423 127 7424
spec 7397 112 7425
spec 7371 17 7426
spec 7332 707 7427
spec 7308 5 7428
spec 7285 1 7429
mp 7275 7430 2984
mp 6853 7431 2984
mp 339 7432 2984
mp 6900 7274 7433
mp 7160 7217 7434
intro 7435
= 25 302
imp 7437 89
all 7438
imp 7439 89
= 17 1
imp 7441 89
imp 7442 7208
imp 121 7443
spec 210 5 2984
spec 7444 564 7445
= 233 6
imp 7447 89
all 7448
imp 7449 89
imp 7450 121
spec 1499 5 2984
spec 7451 564 7452
mp 6853 7453 2984
mp 7440 7446 7454
mp 7145 7455 2984
mp 432 7436 7456
mp 358 2984 7457
intro 7458
* 6 17
s 7460
+ 7461 1
s 6
* 7463 127
s 7464
= 7462 7465
imp 7466 89
all 7467
imp 7468 89
* 1 7465
+ 7470 7460
= 251 7471
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 7469 7476
imp 7477 89
subst 3022 5 564 2984 3689
+ 1234 1
* 1308 127
s 7481
= 7480 7482
imp 7483 89
all 7484
imp 7485 89
* 1 7482
+ 7487 1233
= 251 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 7486 7493
imp 7494 89
* 2054 112
s 7496
= 7 7497
imp 7498 89
all 7499
imp 7500 89
* 1 7497
+ 7502 5
= 127 7503
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 7501 7508
imp 7509 89
= 708 7497
imp 7511 89
all 7512
imp 7513 89
+ 7502 564
= 127 7515
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
imp 7514 7520
imp 7521 89
* 1232 127
s 7523
= 3069 7524
imp 7525 89
all 7526
imp 7527 89
* 1 7524
+ 7529 302
= 251 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 7528 7535
imp 7536 89
= 7 7524
imp 7538 89
all 7539
imp 7540 89
+ 7529 5
= 251 7542
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7541 7547
imp 7548 89
= 564 1
imp 7549 7550
imp 7537 7551
* 290 251
s 7553
= 169 7554
imp 7555 89
all 7556
imp 7557 89
* 1 7554
+ 7559 17
= 436 7560
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
imp 7558 7565
imp 7566 89
= 7 7554
imp 7568 89
all 7569
imp 7570 89
+ 7559 5
= 436 7572
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
imp 7571 7577
imp 7578 89
imp 7579 104
imp 7567 7580
all 7581
= 169 7223
imp 7583 89
all 7584
imp 7585 89
+ 7228 17
= 564 7587
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
imp 7586 7592
imp 7593 89
imp 7236 104
imp 7594 7595
all 7596
all 7597
= 302 264
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
imp 262 7603
imp 7604 89
= 302 1827
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
imp 1826 7610
imp 7611 89
imp 7612 104
imp 7605 7613
all 7614
all 7615
all 7616
spec 1840 112 2984
spec 7617 17 7618
spec 7598 564 7619
spec 7582 436 7620
spec 7552 1 7621
* 2054 251
s 7623
= 708 7624
imp 7625 89
all 7626
imp 7627 89
* 1 7624
+ 7629 564
= 436 7630
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 7628 7635
imp 7636 89
= 3069 2054
imp 7638 89
all 7639
imp 7640 89
= 3096 1232
imp 7642 89
all 7643
imp 7644 89
* 1232 436
s 7646
= 7 7647
imp 7648 89
all 7649
imp 7650 89
* 1 7647
+ 7652 5
= 564 7653
imp 7654 89
all 7655
imp 7656 89
imp 7657 89
imp 7651 7658
imp 7659 89
imp 7660 7549
imp 7645 7661
spec 7202 564 2984
spec 7662 436 7663
spec 92 707 2984
mp 7641 7664 7665
mp 7637 7666 2984
mp 7522 7622 7667
= 169 1655
imp 7669 89
all 7670
imp 7671 89
* 1 1655
+ 7673 17
= 251 7674
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 7672 7679
imp 7680 89
subst 7681 5 564 2984 2984
mp 7510 7668 7682
subst 7495 436 1 7683 2984
subst 7478 564 5 7479 7684
mp 358 2984 7685
intro 7686
mp 7145 7459 7687
intro 7688
dne 7689
intro 7690
intro 7691
gen 7692
gen 7693
mp 6856 2984 7694
mp 6875 7695 2984
intro 7696
mp 6878 7143 7697
intro 7698
mp 6881 7083 7699
intro 7700
mp 7081 7082 7701
intro 7702
intro 7703
mp 6904 2984 2984
intro 7705
intro 7706
mp 6906 2984 7707
intro 7708
dne 7709
mp 6904 7704 7710
intro 7711
mp 6875 2984 2984
intro 7713
intro 7714
mp 6906 2984 7715
intro 7716
dne 7717
mp 6875 7712 7718
intro 7719
mp 6907 7720 2984
mp 7040 2984 7721
intro 7722
gen 7723
mp 6909 2984 7724
intro 7725
dne 7726
mp 7002 2984 7727
intro 7728
gen 7729
mp 6912 6972 7730
intro 7731
dne 7732
intro 7733
mp 1888 2984 2984
intro 7735
intro 7736
mp 1969 2984 7737
intro 7738
dne 7739
mp 1888 7734 7740
intro 7741
mp 1967 2984 2984
intro 7743
intro 7744
mp 1969 2984 7745
intro 7746
dne 7747
mp 1967 7742 7748
intro 7749
mp 1970 2984 2984
intro 7751
intro 7752
mp 1972 2984 7753
intro 7754
dne 7755
mp 1970 7750 7756
intro 7757
mp 319 2984 2984
intro 7759
intro 7760
mp 1972 2984 7761
intro 7762
dne 7763
mp 319 7758 7764
intro 7765
mp 1973 7766 2984
mp 6887 2984 7767
intro 7768
gen 7769
mp 1975 2984 7770
intro 7771
dne 7772
mp 6849 2984 7773
intro 7774
gen 7775
mp 1978 2984 7776
intro 7777
dne 7778
intro 7779
gen 7780
gen 7781
mp 2016 6822 7782
intro 7783
* 232 564
s 7785
= 7 7786
imp 7787 89
all 7788
imp 7789 89
* 1 7786
+ 7791 5
= 302 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
imp 7790 7797
imp 7798 89
imp 7799 89
all 7800
imp 1939 89
all 7802
imp 7803 89
= 289 332
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
imp 330 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
all 7814
spec 1566 436 2984
spec 7815 251 7816
spec 7804 5 7817
= 169 7786
imp 7819 89
all 7820
imp 7821 89
+ 7791 17
= 302 7823
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
imp 7822 7828
imp 7829 89
* 234 302
s 7831
= 7 7832
imp 7833 89
all 7834
imp 7835 89
* 1 7832
+ 7837 5
= 697 7838
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
imp 7836 7843
imp 7844 89
= 169 1614
imp 7846 89
all 7847
imp 7848 89
* 1 1614
+ 7850 17
= 436 7851
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
imp 7849 7856
imp 7857 89
= 7 1614
imp 7859 89
all 7860
imp 7861 89
+ 7850 5
= 436 7863
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
imp 7862 7868
imp 7869 89
= 7 1070
imp 7871 89
all 7872
imp 7873 89
+ 1075 5
= 564 7875
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
imp 7874 7880
imp 7881 89
imp 7882 104
imp 1083 7883
* 252 564
s 7885
= 169 7886
imp 7887 89
all 7888
imp 7889 89
* 1 7886
+ 7891 17
= 302 7892
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 7890 7897
imp 7898 89
= 7 7886
imp 7900 89
all 7901
imp 7902 89
+ 7891 5
= 302 7904
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
imp 7903 7909
imp 7910 89
imp 7911 104
imp 7899 7912
all 7913
* 232 302
s 7915
= 169 7916
imp 7917 89
all 7918
imp 7919 89
* 1 7916
+ 7921 17
= 697 7922
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
imp 7920 7927
imp 7928 89
= 7 7916
imp 7930 89
all 7931
imp 7932 89
+ 7921 5
= 697 7934
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
imp 7933 7939
imp 7940 89
imp 7941 104
imp 7929 7942
all 7943
all 7944
= 289 264
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 262 7950
imp 7951 89
= 289 1827
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
imp 1826 7957
imp 7958 89
imp 7959 104
imp 7952 7960
all 7961
all 7962
all 7963
spec 1840 251 2984
spec 7964 127 7965
spec 7945 17 7966
spec 7914 1 7967
spec 7884 5 7968
= 400 251
imp 7970 89
all 7971
imp 7972 89
imp 7845 7882
imp 7973 7974
imp 1892 7301
all 7976
spec 7977 17 2984
spec 7975 1 7978
mp 1298 7979 2984
mp 7799 7980 2984
mp 7870 7969 7981
mp 7858 7982 2984
subst 7845 1 5 7983 2984
mp 7830 2984 7984
intro 7985
gen 7986
mp 7801 7818 7987
intro 7988
dne 7989
intro 7990
intro 7991
intro 7992
gen 7993
gen 7994
gen 7995
gen 7996
gen 7997
gen 7998
gen 7999
mp 1964 7784 8000
intro 8001
imp 1594 1515
imp 1476 8003
all 8004
+ 251 17
+ 8006 1
= 8007 5
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
imp 8005 8012
imp 8013 89
imp 8014 89
imp 1476 8015
imp 8016 89
imp 8017 89
all 8018
+ 1199 1
= 8020 5
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 1518 8025
imp 8026 89
imp 8027 89
imp 1476 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
spec 1528 113 2984
spec 8033 5 8034
imp 1939 339
imp 5698 8036
all 8037
all 8038
imp 8039 89
imp 5716 8040
imp 8041 89
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 1907 1860
imp 1892 8049
all 8050
all 8051
imp 8052 89
all 8053
= 297 5
imp 8055 89
all 8056
imp 8057 89
= 8 251
imp 8059 89
all 8060
imp 8061 89
imp 8062 1515
imp 1476 8063
all 8064
= 714 5
imp 8066 89
all 8067
imp 8068 89
imp 1939 1860
imp 5698 8070
all 8071
all 8072
imp 8073 89
all 8074
imp 8075 89
imp 8069 8076
imp 8065 8077
imp 1476 8078
imp 7300 1860
imp 1726 8080
all 8081
all 8082
imp 8083 89
all 8084
imp 8085 89
imp 6473 8086
imp 1518 8087
imp 1476 8088
all 8089
+ 302 1
= 8091 5
imp 8092 89
all 8093
imp 8094 89
= 272 1734
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
imp 1732 8100
imp 8101 89
imp 8102 1860
imp 1726 8103
all 8104
all 8105
imp 8106 89
all 8107
imp 8108 89
imp 8095 8109
imp 1518 8110
imp 1476 8111
all 8112
all 8113
spec 1873 127 2984
spec 8114 112 8115
spec 8090 17 8116
spec 8079 1 8117
mp 1476 8118 2984
mp 8005 8119 2984
= 297 8006
imp 8121 89
all 8122
imp 8123 89
= 714 1199
imp 8125 89
all 8126
imp 8127 89
imp 8024 8069
imp 8128 8129
= 5985 17
imp 8131 89
all 8132
imp 8133 89
imp 108 6473
imp 8134 8135
all 8136
+ 127 5
spec 125 127 2984
spec 8137 8138 8139
spec 8130 1 8140
= 8138 8138
spec 8122 5 2984
refl 8138
law 8144
mp 8142 8143 8145
intro 8146
mp 8124 8141 8147
mp 8011 8148 2984
mp 8058 8120 8149
imp 7300 339
imp 432 8151
all 8152
all 8153
imp 8154 89
imp 5806 8155
imp 8156 89
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
all 8161
imp 8162 89
= 400 6780
imp 8164 89
all 8165
imp 8166 89
* 1 6780
+ 8168 127
= 5 8169
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
imp 8167 8174
imp 8175 89
= 127 6893
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
imp 6891 8181
imp 8182 89
= 112 6893
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
imp 6891 8188
imp 8189 89
imp 8183 8190
imp 5698 8191
all 8192
all 8193
imp 8194 89
imp 8176 8195
imp 8196 89
imp 8197 89
all 8198
imp 8062 1646
imp 1476 8200
all 8201
= 8 436
imp 8203 89
all 8204
imp 8205 89
imp 8206 1712
imp 1476 8207
all 8208
* 437 127
s 8210
= 169 8211
imp 8212 89
all 8213
imp 8214 89
* 1 8211
+ 8216 17
= 5 8217
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
imp 8215 8222
imp 8223 89
= 251 1734
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
imp 1732 8229
imp 8230 89
imp 8231 1748
imp 432 8232
all 8233
all 8234
imp 8235 89
imp 8224 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 1511 8241
imp 8209 8242
imp 1708 8243
imp 1511 1598
imp 1476 8245
all 8246
= 5 7851
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
imp 7849 8252
imp 8253 89
= 436 1900
imp 8255 89
all 8256
imp 8257 89
imp 8258 89
imp 1898 8259
imp 8260 89
= 112 1900
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
imp 1898 8266
imp 8267 89
imp 8261 8268
imp 1726 8269
all 8270
all 8271
imp 8272 89
imp 8254 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 1594 8278
imp 8247 8279
imp 1590 8280
all 8281
spec 1764 1 2984
spec 1763 5 8283
spec 8282 112 8284
spec 8244 17 8285
mp 1472 8286 2984
mp 8202 8287 2984
= 8020 17
imp 8289 89
all 8290
imp 8291 89
= 113 1199
imp 8293 89
all 8294
imp 8295 89
+ 564 127
= 128 8297
imp 8298 89
all 8299
imp 8300 89
+ 8297 1
= 8302 5
imp 8303 89
all 8304
imp 8305 89
imp 8306 1845
imp 8301 8307
= 297 17
imp 8309 89
all 8310
imp 8311 89
imp 108 8058
imp 8312 8313
all 8314
spec 125 17 2984
spec 8315 8006 8316
spec 8308 5 8317
+ 17 251
= 8319 8006
spec 8294 251 2984
+ 1 112
= 113 8322
spec 15 17 2984
spec 8323 251 8324
mp 8320 8321 8325
intro 8326
mp 8296 8318 8327
mp 8292 8328 2984
mp 117 8288 8329
= 3038 2142
imp 8331 89
all 8332
imp 8333 89
+ 2147 436
= 17 8335
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 8334 8340
imp 8341 89
imp 7323 339
imp 2137 8343
all 8344
all 8345
imp 8346 89
imp 8342 8347
imp 8348 89
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
all 8353
imp 8354 89
spec 8353 1 2984
imp 1939 8190
imp 5698 8357
all 8358
all 8359
imp 8360 89
imp 8176 8361
imp 8362 89
spec 8158 17 2984
mp 8176 2984 2984
= 233 302
imp 8366 89
all 8367
imp 8368 89
= 251 7229
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
imp 7227 8374
imp 8375 89
= 127 7229
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
imp 7227 8381
imp 8382 89
imp 8376 8383
imp 8369 8384
= 251 1900
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
imp 1898 8390
imp 8391 89
imp 8261 8392
imp 2137 8393
all 8394
spec 8395 5 2984
spec 8385 1 8396
mp 5698 8397 2984
* 232 697
s 8399
= 7 8400
imp 8401 89
all 8402
imp 8403 89
* 1 8400
+ 8405 5
= 289 8406
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 8404 8411
imp 8412 89
imp 8413 8376
imp 8369 8414
imp 7323 8261
imp 2137 8416
all 8417
spec 8418 5 2984
spec 8415 1 8419
mp 5698 8420 2984
mp 1939 8421 2984
mp 8183 8398 8422
intro 8423
intro 8424
gen 8425
gen 8426
mp 8360 8365 8427
intro 8428
mp 8363 8364 8429
intro 8430
mp 8160 8356 8431
intro 8432
intro 8433
mp 8194 2984 2984
intro 8435
intro 8436
mp 8196 2984 8437
intro 8438
dne 8439
mp 8194 8434 8440
intro 8441
intro 8365
intro 8443
mp 8196 2984 8444
intro 8445
dne 8446
mp 8176 8442 8447
intro 8448
mp 8197 8449 2984
mp 8355 2984 8450
intro 8451
gen 8452
mp 8199 8330 8453
intro 8454
dne 8455
mp 8163 2984 8456
intro 8457
gen 8458
mp 8054 8150 8459
intro 8460
dne 8461
intro 8462
mp 8011 2984 2984
intro 8464
intro 8465
mp 8013 2984 8466
intro 8467
dne 8468
mp 8011 8463 8469
intro 8470
mp 8005 2984 2984
intro 8472
intro 8473
mp 8013 2984 8474
intro 8475
dne 8476
mp 8005 8471 8477
intro 8478
mp 8014 2984 2984
intro 8480
intro 8481
mp 8016 2984 8482
intro 8483
dne 8484
mp 8014 8479 8485
intro 8486
mp 1476 2984 2984
intro 8488
intro 8489
mp 8016 2984 8490
intro 8491
dne 8492
mp 1476 8487 8493
intro 8494
mp 8017 8495 2984
mp 8048 2984 8496
intro 8497
gen 8498
mp 8019 8035 8499
intro 8500
dne 8501
gen 8502
gen 8503
gen 8504
gen 8505
mp 1924 8002 8506
intro 8507
= 169 127
imp 8509 89
all 8510
imp 8511 89
imp 1907 8190
imp 8512 8513
all 8514
all 8515
imp 8516 89
all 8517
imp 8518 89
imp 1511 8519
all 8520
spec 8520 5 2984
spec 92 5 2984
mp 5639 8522 8523
intro 8524
= 169 234
imp 8526 89
all 8527
imp 8528 89
imp 8529 8513
all 8530
all 8531
imp 8532 89
all 8533
imp 8534 89
imp 1653 8535
imp 8520 8536
all 8537
imp 1448 1861
all 8539
all 8540
imp 8541 89
all 8542
imp 8543 89
imp 6162 8544
ind 8520
= 0 332
imp 8547 89
all 8548
imp 8549 89
imp 8550 89
imp 330 8551
imp 8552 89
imp 6900 8553
imp 1448 8554
all 8555
all 8556
spec 8542 0 2984
spec 181 5 2984
imp 97 7208
imp 6219 8560
= 400 17
imp 8562 89
all 8563
imp 8564 89
= 400 5
imp 8566 89
all 8567
imp 8568 89
imp 108 8569
imp 8565 8570
all 8571
spec 125 6 2984
spec 8572 0 8573
spec 8561 5 8574
mp 1448 8575 2984
spec 97 5 2984
mp 6162 8576 8577
mp 5634 8559 8578
intro 8579
dne 8580
intro 8581
intro 8582
gen 8583
gen 8584
mp 8557 8558 8585
intro 8586
intro 8587
mp 8545 8546 8588
mp 1511 2984 2984
= 169 252
imp 8591 89
all 8592
imp 8593 89
imp 1939 1748
imp 8594 8595
all 8596
all 8597
imp 8598 89
all 8599
imp 8600 89
imp 7236 89
all 8602
imp 1907 89
all 8604
imp 8605 89
= 697 332
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
imp 330 8611
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
all 8616
spec 1566 251 2984
spec 8617 127 8618
spec 8606 5 8619
imp 7300 8268
imp 1983 8621
all 8622
all 8623
imp 8624 89
all 8625
imp 8626 89
* 234 251
s 8628
= 169 8629
imp 8630 89
all 8631
imp 8632 89
* 1 8629
+ 8634 17
= 5 8635
imp 8636 89
all 8637
imp 8638 89
imp 8639 89
imp 8633 8640
imp 8641 89
imp 8392 8268
imp 1892 8643
all 8644
all 8645
imp 8646 89
imp 8642 8647
imp 8648 89
imp 8649 89
all 8650
= 216 251
imp 8652 89
all 8653
imp 8654 89
= 59 436
imp 8656 89
all 8657
imp 8658 89
imp 8062 8659
imp 1476 8660
all 8661
* 252 436
s 8663
= 169 8664
imp 8665 89
all 8666
imp 8667 89
* 1 8664
+ 8669 17
= 5 8670
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
imp 8668 8675
imp 8676 89
= 436 1932
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
imp 1930 8682
imp 8683 89
= 112 1932
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
imp 1930 8689
imp 8690 89
imp 8684 8691
imp 5698 8692
all 8693
all 8694
imp 8695 89
imp 8677 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 8062 8701
imp 8662 8702
imp 8655 8703
= 216 436
imp 8705 89
all 8706
imp 8707 89
= 59 564
imp 8709 89
all 8710
imp 8711 89
imp 1511 8712
imp 1476 8713
all 8714
= 5 7823
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
imp 7822 8720
imp 8721 89
= 564 7293
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
imp 7291 8727
imp 8728 89
= 112 7293
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
imp 7291 8734
imp 8735 89
imp 8729 8736
imp 1726 8737
all 8738
all 8739
imp 8740 89
imp 8722 8741
imp 8742 89
imp 8743 89
all 8744
imp 8745 89
imp 8206 8746
imp 8715 8747
imp 8708 8748
all 8749
= 302 1734
imp 8751 89
all 8752
imp 8753 89
imp 8754 89
imp 1732 8755
imp 8756 89
imp 8757 1748
imp 1726 8758
all 8759
all 8760
imp 8761 89
imp 1722 8762
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 1511 8767
imp 1715 8768
imp 1708 8769
all 8770
all 8771
spec 1764 5 2984
spec 8772 112 8773
spec 8750 17 8774
spec 8704 1 8775
mp 1590 8776 2984
= 8 564
imp 8778 89
all 8779
imp 8780 89
imp 8781 8659
imp 1476 8782
spec 8783 1 2984
mp 1476 8784 2984
= 128 436
imp 8786 89
all 8787
imp 8788 89
= 25 251
imp 8790 89
all 8791
imp 8792 89
imp 8058 108
imp 8793 8794
spec 125 1 2984
spec 124 112 8796
spec 8795 251 8797
mp 1594 8798 2984
mp 8789 8799 2984
mp 8206 8785 8800
intro 8801
intro 8802
gen 8803
mp 1601 8777 8804
= 5985 127
imp 8806 89
all 8807
imp 8808 89
imp 8095 108
imp 7440 8810
spec 124 436 8796
spec 8811 112 8812
* 234 564
s 8814
= 7 8815
imp 8816 89
all 8817
imp 8818 89
* 1 8815
+ 8820 5
= 302 8821
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
imp 8819 8826
imp 8827 89
= 8 302
imp 8829 89
all 8830
imp 8831 89
imp 8828 8832
= 8 697
imp 8834 89
all 8835
imp 8836 89
imp 1939 8837
all 8838
= 8 289
imp 8840 89
all 8841
imp 8842 89
imp 7811 8843
all 8844
all 8845
spec 1769 436 2984
spec 8846 251 8847
spec 8839 17 8848
spec 8833 1 8849
mp 7236 8850 2984
mp 8781 8813 8851
mp 8809 8852 2984
mp 1594 8805 8853
imp 7323 8691
imp 6743 8855
all 8856
all 8857
imp 8858 89
all 8859
imp 8860 89
spec 8859 1 2984
= 5 251
imp 8863 89
= 233 564
imp 8865 89
all 8866
imp 8867 89
= 436 7934
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
imp 7933 8873
imp 8874 89
= 127 7934
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
imp 7933 8880
imp 8881 89
imp 8875 8882
imp 8868 8883
= 251 7293
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
imp 7291 8889
imp 8890 89
imp 8729 8891
imp 432 8892
all 8893
spec 8894 5 2984
spec 8884 1 8895
mp 1892 8896 2984
* 232 289
s 8898
= 7 8899
imp 8900 89
all 8901
imp 8902 89
* 1 8899
+ 8904 5
= 272 8905
imp 8906 89
all 8907
imp 8908 89
imp 8909 89
imp 8903 8910
imp 8911 89
imp 8912 8875
imp 8868 8913
imp 7347 8729
imp 432 8915
all 8916
spec 8917 5 2984
spec 8914 1 8918
mp 1892 8919 2984
mp 7300 8920 2984
mp 8392 8897 8921
intro 8922
= 25 436
imp 8924 89
all 8925
imp 8926 89
spec 7444 251 7445
spec 7451 251 7452
mp 1983 8929 2984
mp 8927 8928 8930
mp 8864 8931 2984
mp 1892 8923 8932
mp 8268 2984 8933
intro 8934
* 6 302
s 8936
= 169 8937
imp 8938 89
all 8939
imp 8940 89
* 1 8937
+ 8942 17
= 127 8943
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
imp 8941 8948
imp 8949 89
subst 3022 5 251 2984 3689
* 437 697
s 8952
= 7 8953
imp 8954 89
all 8955
imp 8956 89
* 1 8953
+ 8958 5
= 289 8959
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
imp 8957 8964
imp 8965 89
* 707 302
s 8967
= 7 8968
imp 8969 89
all 8970
imp 8971 89
* 1 8968
+ 8973 5
= 127 8974
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
imp 8972 8979
imp 8980 89
= 400 8953
imp 8982 89
all 8983
imp 8984 89
+ 8958 127
= 289 8986
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
imp 8985 8991
imp 8992 89
* 707 289
s 8994
= 363 8995
imp 8996 89
all 8997
imp 8998 89
* 1 8995
+ 9000 251
= 272 9001
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
imp 8999 9006
imp 9007 89
= 7 8995
imp 9009 89
all 9010
imp 9011 89
+ 9000 5
= 272 9013
imp 9014 89
all 9015
imp 9016 89
imp 9017 89
imp 9012 9018
imp 9019 89
= 127 1
imp 9020 9021
imp 9008 9022
* 2054 272
s 9024
= 169 9025
imp 9026 89
all 9027
imp 9028 89
* 1 9025
+ 9030 17
= 279 9031
imp 9032 89
all 9033
imp 9034 89
imp 9035 89
imp 9029 9036
imp 9037 89
= 7 9025
imp 9039 89
all 9040
imp 9041 89
+ 9030 5
= 279 9043
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
imp 9042 9048
imp 9049 89
imp 9050 104
imp 9038 9051
all 9052
* 232 279
s 9054
= 169 9055
imp 9056 89
all 9057
imp 9058 89
* 1 9055
+ 9060 17
= 304 9061
imp 9062 89
all 9063
imp 9064 89
imp 9065 89
imp 9059 9066
imp 9067 89
= 7 9055
imp 9069 89
all 9070
imp 9071 89
+ 9060 5
= 304 9073
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
imp 9072 9078
imp 9079 89
imp 9080 104
imp 9068 9081
all 9082
all 9083
= 575 264
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
imp 262 9089
imp 9090 89
= 575 1827
imp 9092 89
all 9093
imp 9094 89
imp 9095 89
imp 1826 9096
imp 9097 89
imp 9098 104
imp 9091 9099
all 9100
all 9101
all 9102
spec 1840 697 2984
spec 9103 302 9104
spec 9084 251 9105
spec 9053 112 9106
spec 9023 1 9107
mp 8993 9108 2984
mp 8966 9109 2984
subst 8981 112 1 9110 2984
intro 9111
* 6 289
s 9113
= 169 9114
imp 9115 89
all 9116
imp 9117 89
* 1 9114
+ 9119 17
= 272 9120
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
imp 9118 9125
imp 9126 89
= 1 436
refl 251
law 9129
subst 9128 251 5 8951 9130
subst 9127 5 251 9131 2984
mp 8966 9112 9132
subst 8950 251 5 8951 9133
mp 8268 2984 9134
intro 9135
mp 8864 8935 9136
intro 9137
dne 9138
intro 9139
intro 9140
gen 9141
gen 9142
mp 8624 8862 9143
intro 9144
intro 9145
mp 8646 2984 2984
intro 9147
intro 9148
mp 8648 2984 9149
intro 9150
dne 9151
mp 8646 9146 9152
intro 9153
mp 8642 2984 2984
intro 9155
intro 9156
mp 8648 2984 9157
intro 9158
dne 9159
mp 8642 9154 9160
intro 9161
mp 8649 9162 2984
mp 8861 2984 9163
intro 9164
gen 9165
mp 8651 8854 9166
intro 9167
dne 9168
mp 8627 2984 9169
intro 9170
gen 9171
mp 8603 8620 9172
intro 9173
dne 9174
mp 8601 2984 9175
intro 9176
gen 9177
mp 8518 8590 9178
intro 9179
dne 9180
intro 9181
= 25 168
imp 9183 89
all 9184
imp 9185 89
imp 186 108
imp 9186 9187
spec 124 193 8796
spec 9188 17 9189
spec 102 1 2984
mp 102 9190 9191
mp 1653 9192 2984
mp 1511 9182 9193
intro 9194
intro 9195
gen 9196
mp 8538 8589 9197
mp 8521 8525 9198
intro 9199
intro 9200
intro 9201
gen 9202
gen 9203
gen 9204
gen 9205
mp 1874 8508 9206
intro 9207
+ 1685 5
= 9209 251
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
imp 1826 9214
imp 9215 89
+ 1685 17
= 9217 251
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
imp 262 9222
imp 9223 89
= 233 8629
imp 9225 89
all 9226
imp 9227 89
* 8629 1
+ 9229 112
= 9230 436
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
imp 9228 9235
imp 9236 89
= 7 8629
imp 9238 89
all 9239
imp 9240 89
+ 9229 5
= 9242 436
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
imp 9241 9247
imp 9248 89
imp 9249 7441
imp 9237 9250
* 8664 1
+ 9252 17
= 9253 564
imp 9254 89
all 9255
imp 9256 89
imp 9257 89
imp 8668 9258
imp 9259 89
= 7 8664
imp 9261 89
all 9262
imp 9263 89
+ 9252 5
= 9265 564
imp 9266 89
all 9267
imp 9268 89
imp 9269 89
imp 9264 9270
imp 9271 89
imp 9272 104
imp 9260 9273
all 9274
= 1797 302
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
imp 1796 9280
imp 9281 89
= 1535 302
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
imp 1533 9287
imp 9288 89
imp 9289 104
imp 9282 9290
all 9291
all 9292
spec 1816 127 2984
spec 9293 325 9294
spec 9275 5 9295
spec 9251 1 9296
+ 8634 5
= 436 9298
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
imp 9241 9303
imp 9304 89
imp 9305 9249
* 1728 1
+ 9307 5
= 9308 564
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
imp 1732 9313
imp 9314 89
imp 1741 9315
all 9316
= 302 332
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
imp 330 9322
imp 9323 89
= 1549 302
imp 9325 89
all 9326
imp 9327 89
imp 9328 89
imp 330 9329
imp 9330 89
imp 9324 9331
all 9332
all 9333
spec 1821 127 2984
spec 9334 112 9335
spec 9317 17 9336
spec 9306 5 9337
mp 271 9338 2984
mp 9224 9297 9339
spec 9306 1 9337
mp 1834 9341 2984
mp 9216 9340 9342
intro 9343
intro 9344
gen 9345
gen 9346
gen 9347
gen 9348
gen 9349
mp 1841 9208 9350
intro 9351
mp 330 2984 2984
intro 9353
intro 9354
mp 338 2984 9355
intro 9356
dne 9357
mp 330 2984 9358
mp 336 2984 2984
intro 9360
intro 9361
mp 338 2984 9362
intro 9363
dne 9364
spec 9219 1 2984
* 258 5
+ 9367 17
= 9368 1
= 1 251
refl 127
law 9371
subst 9370 127 332 2984 9372
= 9368 42
= 1685 263
spec 66 326 2984
spec 9375 1 9376
refl 1549
law 9378
subst 9374 1548 331 9377 9379
subst 9369 332 127 9373 9380
mp 1550 9366 9381
intro 9382
mp 9221 2984 9383
intro 9384
gen 9385
mp 335 9365 9386
intro 9387
dne 9388
mp 1553 9359 9389
intro 9390
intro 9391
gen 9392
gen 9393
gen 9394
gen 9395
mp 1822 9352 9396
intro 9397
imp 1783 89
all 9399
= 112 17
+ 1778 17
= 1779 9402
+ 1 127
= 9404 8322
= 127 112
imp 9405 9406
+ 1 251
= 9408 13
= 251 5
imp 9409 9410
all 9411
spec 46 112 2984
spec 9412 17 9413
spec 9407 1778 9414
* 252 17
+ 9416 127
= 9417 1
= 436 1
* 252 1
+ 9420 112
+ 9416 112
= 9421 9422
imp 1511 7441
imp 121 9424
spec 214 5 2984
spec 9425 1 9426
= 233 252
imp 9428 89
all 9429
imp 9430 89
= 400 437
imp 9432 89
all 9433
imp 9434 89
+ 5702 112
= 9436 436
+ 9420 127
= 9438 436
imp 9439 204
imp 9437 9440
imp 9435 9441
= 363 707
imp 9443 89
all 9444
imp 9445 89
+ 438 127
= 9447 564
* 437 1
+ 9449 251
= 9450 564
imp 9451 204
imp 9448 9452
imp 9446 9453
all 9454
= 3038 2054
imp 9456 89
all 9457
imp 9458 89
+ 2141 251
= 9460 302
* 707 1
+ 9462 17
= 9463 302
imp 9464 204
imp 9461 9465
imp 9459 9466
all 9467
all 9468
= 400 1232
imp 9470 89
all 9471
imp 9472 89
+ 2055 112
= 9474 697
* 2054 1
+ 9476 17
= 9477 697
imp 9478 204
imp 9475 9479
imp 9473 9480
all 9481
all 9482
all 9483
= 1779 289
= 1782 289
imp 9486 204
imp 9485 9487
imp 1777 9488
all 9489
all 9490
all 9491
all 9492
spec 1791 251 2984
spec 9493 127 9494
spec 9484 17 9495
spec 9469 112 9496
spec 9455 1 9497
spec 9442 5 9498
mp 9431 9499 2984
mp 1783 9500 2984
mp 1780 9501 2984
mp 108 9427 9502
= 363 437
imp 9504 89
all 9505
imp 9506 89
= 9417 436
= 9421 436
imp 9509 1511
imp 9508 9510
imp 9507 9511
= 3038 707
imp 9513 89
all 9514
imp 9515 89
+ 438 251
= 9517 564
+ 9449 127
= 9519 564
imp 9520 204
imp 9518 9521
imp 9516 9522
all 9523
= 708 2054
imp 9525 89
all 9526
imp 9527 89
+ 2141 436
= 9529 302
imp 9530 9465
imp 9528 9531
all 9532
all 9533
spec 9484 112 9495
spec 9534 17 9535
spec 9524 5 9536
spec 9512 1 9537
mp 1777 9538 2984
mp 1780 9539 2984
mp 1783 9540 2984
mp 204 9503 9541
subst 3022 5 1 9542 3689
subst 3693 1 5 9543 5558
refl 9402
law 9545
subst 9423 5 1 9544 9546
= 1 9436
refl 1782
law 9549
subst 9548 1782 251 2984 9550
subst 9419 1782 9402 9547 9551
subst 9418 251 9402 9552 2984
mp 9403 9415 9553
mp 9401 2984 9554
intro 9555
gen 9556
mp 9400 2984 9557
intro 9558
dne 9559
mp 37 2984 9560
intro 9561
gen 9562
mp 1800 2984 9563
intro 9564
dne 9565
intro 9566
mp 1808 2984 2984
intro 9568
intro 9569
mp 1810 2984 9570
intro 9571
dne 9572
mp 1808 9567 9573
intro 9574
mp 1533 2984 2984
intro 9576
intro 9577
mp 1810 2984 9578
intro 9579
dne 9580
mp 1533 9575 9581
intro 9582
mp 1811 9583 2984
intro 9584
mp 1801 2984 2984
intro 9586
intro 9587
mp 1803 2984 9588
intro 9589
dne 9590
mp 1801 9585 9591
intro 9592
mp 1796 2984 2984
intro 9594
intro 9595
mp 1803 2984 9596
intro 9597
dne 9598
mp 1796 9593 9599
intro 9600
mp 1804 9601 2984
intro 9602
intro 9603
gen 9604
gen 9605
gen 9606
gen 9607
mp 1817 9398 9608
intro 9609
s 9417
+ 9611 1
= 9612 9417
imp 9613 89
all 9614
imp 9615 89
spec 181 1779 2984
+ 9436 1
= 9618 9417
imp 9619 89
all 9620
imp 9621 89
= 9612 9436
imp 9623 89
all 9624
imp 9625 89
* 437 112
+ 9627 251
s 9628
+ 9629 1
* 437 17
+ 9631 127
= 9630 9632
imp 9633 89
all 9634
imp 9635 89
+ 9632 1
= 9637 5
imp 9638 89
all 9639
imp 9640 89
= 9630 5
imp 9642 89
all 9643
imp 9644 89
imp 9641 9645
imp 9636 9646
* 707 127
+ 9648 436
s 9649
+ 9650 1
= 9651 17
imp 9652 89
all 9653
imp 9654 89
= 9651 5
imp 9656 89
all 9657
imp 9658 89
imp 108 9659
imp 9655 9660
all 9661
s 1779
spec 125 9663 2984
spec 9662 1782 9664
spec 9647 1779 9665
+ 9416 252
+ 9667 1
= 9668 9436
imp 9669 89
all 9670
imp 9671 89
= 9612 9667
imp 9673 89
all 9674
imp 9675 89
+ 9627 437
= 9630 9677
imp 9678 89
all 9679
imp 9680 89
+ 9677 1
= 9682 5
imp 9683 89
all 9684
imp 9685 89
imp 9686 9645
imp 9681 9687
+ 1778 234
spec 9662 9689 9664
spec 9688 1782 9690
+ 9416 234
+ 9692 1
= 9693 9667
imp 9694 89
all 9695
imp 9696 89
= 9612 9692
imp 9698 89
all 9699
imp 9700 89
+ 9627 252
= 9630 9702
imp 9703 89
all 9704
imp 9705 89
+ 9702 1
= 9707 5
imp 9708 89
all 9709
imp 9710 89
imp 9711 9645
imp 9706 9712
+ 1778 232
spec 9662 9714 9664
spec 9713 9689 9715
= 9663 9714
= 9611 1
imp 9718 9645
spec 110 9663 2984
spec 9719 9714 9720
= 1 9692
addS 1778 112
law 9723
refl 9714
law 9725
subst 9722 9714 9663 9724 9726
mp 9717 9721 9727
mp 9701 9716 9728
+ 9416 1
= 9730 9416
imp 9731 89
all 9732
imp 9733 89
+ 9627 1
= 9735 9627
imp 9736 89
all 9737
imp 9738 89
= 363 5
imp 9740 89
all 9741
imp 9742 89
+ 9627 5
= 9707 9744
imp 9745 89
all 9746
imp 9747 89
imp 9743 9748
imp 9739 9749
+ 9648 1
= 9751 9648
imp 9752 89
all 9753
imp 9754 89
+ 9648 17
+ 9756 1
+ 9648 5
= 9757 9758
imp 9759 89
all 9760
imp 9761 89
imp 108 9762
imp 9755 9763
all 9764
+ 7623 1
= 9766 112
imp 9767 89
all 9768
imp 9769 89
+ 7623 17
+ 9771 1
= 9772 135
imp 9773 89
all 9774
imp 9775 89
imp 108 9776
imp 9770 9777
all 9778
all 9779
spec 144 1778 2984
spec 9780 1778 9781
spec 9765 232 9782
spec 9750 234 9783
spec 92 1778 2984
mp 9734 9784 9785
mp 1777 9786 2984
mp 9697 9729 9787
mp 9676 9691 9788
+ 5702 1
= 9790 9436
imp 9791 89
all 9792
imp 9793 89
= 9668 5702
imp 9795 89
all 9796
imp 9797 89
= 9682 9631
imp 9799 89
all 9800
imp 9801 89
+ 9631 1
= 9803 5
imp 9804 89
all 9805
imp 9806 89
imp 9807 9686
imp 9802 9808
+ 9648 707
+ 9810 1
= 9811 17
imp 9812 89
all 9813
imp 9814 89
= 9811 5
imp 9816 89
all 9817
imp 9818 89
imp 108 9819
imp 9815 9820
all 9821
spec 125 9689 2984
spec 9822 1781 9823
spec 9809 1782 9824
* 252 168
+ 9826 1
= 9827 5702
imp 9828 89
all 9829
imp 9830 89
= 9668 9826
imp 9832 89
all 9833
imp 9834 89
* 437 232
= 9682 9836
imp 9837 89
all 9838
imp 9839 89
+ 9836 1
= 9841 5
imp 9842 89
all 9843
imp 9844 89
imp 9845 9686
imp 9840 9846
* 234 6
spec 9822 9848 9823
spec 9847 1781 9849
= 9689 9848
= 9667 1
imp 9852 9686
spec 110 9689 2984
spec 9853 9848 9854
= 1 9826
mulS 234 5
law 9857
refl 9848
law 9859
subst 9856 9848 9689 9858 9860
mp 9851 9855 9861
mp 9835 9850 9862
= 363 252
imp 9864 89
all 9865
imp 9866 89
= 3038 437
imp 9868 89
all 9869
imp 9870 89
= 9841 438
imp 9872 89
all 9873
imp 9874 89
imp 7208 9875
imp 9871 9876
= 708 707
imp 9878 89
all 9879
imp 9880 89
* 707 17
+ 9882 1
= 9883 2141
imp 9884 89
all 9885
imp 9886 89
imp 108 9887
imp 9881 9888
all 9889
= 3069 112
imp 9891 89
all 9892
imp 9893 89
* 2054 17
+ 9895 1
= 9896 148
imp 9897 89
all 9898
imp 9899 89
imp 108 9900
imp 9894 9901
all 9902
all 9903
spec 157 234 2984
spec 9904 234 9905
spec 9890 6 9906
spec 9877 1 9907
spec 92 234 2984
mp 9867 9908 9909
mp 186 9910 2984
mp 9831 9863 9911
mp 9798 9825 9912
= 1782 1782
spec 9792 17 2984
mp 9914 9915 9550
intro 9916
mp 9794 9913 9917
mp 9672 9789 9918
mp 9626 9666 9919
= 1782 1779
= 9436 1
imp 9922 9641
spec 110 1782 2984
spec 9923 1779 9924
= 1 9417
refl 1779
law 9927
subst 9926 1779 251 2984 9928
subst 9922 251 1779 9929 2984
mp 9921 9925 9930
mp 9622 9920 9931
mp 9616 9617 9932
intro 9933
imp 204 89
spec 1772 1 2984
spec 1771 5 9936
mp 9935 9937 2984
mp 186 9934 9938
intro 9939
dne 9940
intro 9941
intro 9942
intro 9943
gen 9944
gen 9945
gen 9946
gen 9947
gen 9948
gen 9949
mp 1792 9610 9950
intro 9951
imp 3693 89
spec 210 1 2984
spec 209 5 9954
imp 1519 1511
spec 206 5 2984
spec 9956 1 9957
mp 200 9958 2984
mp 204 9955 9959
imp 7441 121
spec 110 5 2984
spec 9961 1 9962
subst 3693 1 5 2984 5558
mp 104 9963 9964
mp 108 2984 9965
intro 9966
mp 9953 9960 9967
intro 9968
gen 9969
gen 9970
mp 1773 9952 9971
intro 9972
+ 5 331
= 9974 127
spec 8791 331 2984
* 5 258
+ 17 9977
= 9978 1
= 25 42
spec 15 5 2984
spec 9980 331 9981
subst 9979 332 127 9373 9982
mp 9975 9976 9983
intro 9984
mp 8793 2984 9985
intro 9986
gen 9987
mp 335 9365 9988
intro 9989
dne 9990
intro 9991
gen 9992
gen 9993
gen 9994
gen 9995
mp 1770 9973 9996
intro 9997
= 7 127
imp 9999 89
all 10000
imp 10001 89
* 6 251
s 10003
* 10004 1
* 8629 17
s 10006
= 10005 10007
imp 10008 89
all 10009
imp 10010 89
imp 10002 10011
all 10012
imp 10013 89
all 10014
imp 204 1598
imp 1476 10016
all 10017
* 6 436
s 10019
* 10020 1
* 7223 17
s 10022
= 10021 10023
imp 10024 89
all 10025
imp 10026 89
imp 1653 10027
all 10028
imp 10029 89
all 10030
imp 10031 89
imp 10018 10032
imp 1590 10033
spec 1670 17 2984
spec 10034 5 10035
mp 1708 10036 2984
mp 1715 10037 2984
+ 8634 112
= 5 10039
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
imp 9228 10044
imp 10045 89
imp 1907 8268
imp 1892 10047
all 10048
all 10049
imp 10050 89
imp 10046 10051
imp 10052 89
imp 10053 89
all 10054
imp 10055 89
s 9367
* 257 251
+ 10058 17
* 10057 10059
+ 251 10060
= 10061 264
imp 10062 89
all 10063
imp 10064 89
imp 10065 89
imp 262 10066
imp 10067 89
* 8664 112
s 10069
* 8663 564
+ 10071 127
* 10070 10072
+ 564 10073
= 10074 1734
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
imp 1732 10079
imp 10080 89
imp 1741 10081
imp 1726 10082
all 10083
all 10084
imp 10085 89
imp 10068 10086
imp 10087 89
s 1548
* 325 127
+ 10090 5
* 10089 10091
+ 127 10092
spec 10054 10093 2984
= 25 257
imp 10095 89
all 10096
imp 10097 89
imp 121 7450
spec 175 5 2984
spec 10099 325 10100
= 128 257
imp 10102 89
all 10103
imp 10104 89
= 25 127
imp 10106 89
all 10107
imp 10108 89
= 113 251
imp 10110 89
all 10111
imp 10112 89
imp 8058 121
imp 10113 10114
= 128 17
imp 10116 89
all 10117
imp 10118 89
imp 108 1845
imp 10119 10120
all 10121
spec 125 5 2984
spec 10122 112 10123
spec 10115 325 10124
mp 10109 10125 2984
+ 1030 1
= 10127 257
imp 10128 89
all 10129
imp 10130 89
= 128 1030
imp 10132 89
all 10133
imp 10134 89
* 51 251
= 297 10136
imp 10137 89
all 10138
imp 10139 89
+ 10136 1
= 10141 5
imp 10142 89
all 10143
imp 10144 89
imp 10145 8058
imp 10140 10146
= 714 17
imp 10148 89
all 10149
imp 10150 89
imp 108 8069
imp 10151 10152
all 10153
spec 125 112 2984
spec 10154 7084 10155
spec 10147 325 10156
= 112 7084
imp 9021 8058
spec 110 112 2984
spec 10159 7084 10160
= 1 1030
spec 56 112 2984
refl 7084
law 10164
subst 10162 7084 112 10163 10165
mp 10158 10161 10166
mp 10135 10157 10167
= 216 232
imp 10169 89
all 10170
imp 10171 89
= 216 234
imp 10173 89
all 10174
imp 10175 89
= 10141 1778
imp 10177 89
all 10178
imp 10179 89
imp 8058 10180
imp 10176 10181
= 216 252
imp 10183 89
all 10184
imp 10185 89
+ 7121 1
= 10187 5702
imp 10188 89
all 10189
imp 10190 89
imp 108 10191
imp 10186 10192
all 10193
= 10187 148
imp 10195 89
all 10196
imp 10197 89
imp 108 10198
imp 1708 10199
all 10200
all 10201
spec 157 51 2984
spec 10202 168 10203
spec 10194 112 10204
spec 10182 112 10205
spec 1467 17 2984
mp 10172 10206 10207
spec 92 112 2984
mp 5839 10208 10209
mp 10131 10168 10210
mp 10105 10126 10211
mp 10098 10101 10212
mp 262 2984 10213
* 1 10091
+ 10215 127
* 10216 326
+ 10217 5
= 10093 10218
spec 10063 10216 2984
s 1685
* 10221 10059
+ 251 10222
* 1 10059
+ 10224 251
* 10225 258
+ 10226 17
= 10223 10227
s 9229
* 8628 436
+ 10230 5
* 10229 10231
+ 436 10232
* 1 10231
+ 10234 436
* 10235 8629
+ 10236 5
= 10233 10237
all 10238
s 9252
* 8663 17
+ 10241 5
* 10240 10242
+ 17 10243
* 1 10242
+ 10245 17
* 10246 8664
+ 10247 5
= 10244 10248
all 10249
all 10250
spec 1683 325 2984
spec 10251 127 10252
spec 10239 5 10253
spec 10228 1 10254
mp 10219 10220 10255
intro 10256
mp 10065 10214 10257
intro 10258
mp 10068 2984 10259
= 9307 10073
imp 10261 89
all 10262
imp 10263 89
* 7786 1
= 10265 5
imp 10266 89
all 10267
imp 10268 89
+ 302 5
= 10270 7823
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
imp 7822 10275
imp 10276 89
imp 10269 10277
imp 7830 10278
+ 10230 112
* 10007 10280
= 169 7832
imp 10282 89
all 10283
imp 10284 89
+ 7837 17
= 697 10286
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
imp 10285 10291
imp 10292 89
* 7832 1
= 10294 5
imp 10295 89
all 10296
imp 10297 89
+ 697 5
= 10299 10286
imp 10300 89
all 10301
imp 10302 89
imp 10303 89
imp 10285 10304
imp 10305 89
imp 10298 10306
imp 10293 10307
all 10308
= 169 8400
imp 10310 89
all 10311
imp 10312 89
+ 8405 17
= 289 10314
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
imp 10313 10319
imp 10320 89
* 8400 1
= 10322 5
imp 10323 89
all 10324
imp 10325 89
+ 289 5
= 10327 10314
imp 10328 89
all 10329
imp 10330 89
imp 10331 89
imp 10313 10332
imp 10333 89
imp 10326 10334
imp 10321 10335
all 10336
all 10337
= 272 264
imp 10339 89
all 10340
imp 10341 89
imp 10342 89
imp 262 10343
imp 10344 89
+ 272 5
= 10346 264
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
imp 262 10351
imp 10352 89
imp 1689 10353
imp 10345 10354
all 10355
all 10356
all 10357
spec 1703 436 2984
spec 10358 251 10359
spec 10338 5 10360
spec 10309 1 10361
spec 10279 10281 10362
mp 1741 10363 2984
= 9307 10070
imp 10365 89
all 10366
imp 10367 89
* 437 564
s 10369
* 10370 127
s 10371
= 10265 10372
imp 10373 89
all 10374
imp 10375 89
* 10372 5
= 10265 10377
imp 10378 89
all 10379
imp 10380 89
imp 10376 10381
= 10294 17
imp 10383 89
all 10384
imp 10385 89
= 10294 69
imp 10387 89
all 10388
imp 10389 89
imp 10386 10390
all 10391
spec 1496 10004 2984
spec 10392 10007 10393
spec 10382 10280 10394
= 7 436
imp 10396 89
all 10397
imp 10398 89
* 6 564
s 10400
* 10401 1
= 10402 10372
imp 10403 89
all 10404
imp 10405 89
imp 10399 10406
spec 10407 5 2984
mp 1726 10408 2984
mp 10368 10395 10409
mp 10264 10364 10410
intro 10411
intro 10412
gen 10413
gen 10414
mp 10085 10260 10415
intro 10416
mp 10088 10094 10417
intro 10418
mp 10056 2984 10419
intro 10420
gen 10421
mp 10015 10038 10422
intro 10423
dne 10424
intro 10425
intro 10426
intro 10427
gen 10428
gen 10429
gen 10430
gen 10431
mp 1765 9998 10432
intro 10433
mp 262 2984 2984
intro 10435
intro 10436
mp 270 2984 10437
intro 10438
dne 10439
mp 262 2984 10440
mp 268 2984 2984
intro 10442
intro 10443
mp 270 2984 10444
intro 10445
dne 10446
+ 436 17
= 10448 10039
imp 10449 89
all 10450
imp 10451 89
= 9229 17
imp 10453 89
all 10454
+ 8669 127
= 1093 10456
imp 10457 89
all 10458
imp 10459 89
* 8 8629
+ 10461 112
= 10448 10462
spec 10458 8 2984
* 18 8664
+ 10465 127
= 8322 10466
* 5 8629
+ 10468 112
= 1 564
refl 436
law 10471
subst 10470 436 10469 2984 10472
* 17 8664
+ 10474 127
+ 10475 1
= 10476 10466
= 1 112
* 8664 5
= 1 10479
refl 9229
law 10481
subst 10480 9229 17 2984 10482
refl 17
law 10484
subst 10478 17 9229 10483 10485
+ 10475 10479
= 10487 1
* 127 251
* 1 10489
* 1 251
* 5 10489
* 5 251
+ 10493 112
+ 10492 10494
+ 5 10495
+ 10491 10496
+ 10490 10497
+ 1 10498
= 1 10466
= 10466 1
+ 10492 10493
+ 5 10502
+ 10491 10503
+ 10490 10504
+ 1 10505
+ 10506 112
* 251 436
* 5 10508
* 5 436
* 17 10508
* 17 436
+ 10511 10512
+ 17 10513
+ 10510 10514
+ 10509 10515
+ 5 10516
+ 10517 127
= 10518 1
+ 10505 112
+ 1 10520
+ 10516 127
+ 5 10522
= 10523 8
= 10522 1
+ 10504 112
+ 10490 10526
+ 10515 127
+ 10509 10528
+ 10509 1
= 10529 10530
= 10528 1
+ 10503 112
+ 10491 10533
+ 10514 127
+ 10510 10535
+ 10510 1
= 10536 10537
= 10535 1
+ 10502 112
+ 5 10540
+ 10513 127
+ 17 10542
= 10543 25
+ 10513 1
+ 10512 1
+ 10511 10546
= 10545 10547
* 436 564
* 112 10549
+ 10550 5
+ 10551 1
+ 10550 8
= 10552 10553
all 10554
spec 23 10492 2984
spec 10555 10493 10556
spec 10548 112 10557
refl 10541
law 10559
subst 10544 10540 10495 10558 10560
+ 10514 1
+ 17 10545
= 10562 10563
+ 112 8
= 159 10565
all 10566
spec 23 5 2984
spec 10567 10502 10568
spec 10564 112 10569
subst 10539 10541 10496 10561 10570
refl 10534
law 10572
subst 10538 10533 10496 10571 10573
+ 10515 1
+ 10510 10562
= 10575 10576
* 17 564
+ 10578 5
+ 10579 1
+ 10578 8
= 10580 10581
all 10582
spec 23 10491 2984
spec 10583 10503 10584
spec 10577 112 10585
subst 10532 10534 10497 10574 10586
refl 10527
law 10588
subst 10531 10526 10497 10587 10589
+ 10516 1
+ 10509 10575
= 10591 10592
* 17 10549
+ 10594 5
+ 10595 1
+ 10594 8
= 10596 10597
all 10598
spec 23 10490 2984
spec 10599 10504 10600
spec 10593 112 10601
subst 10525 10527 10498 10590 10602
refl 10521
law 10604
subst 10524 10520 10498 10603 10605
+ 10517 1
+ 5 10591
= 10607 10608
spec 23 1 2984
spec 22 10505 10610
spec 10609 112 10611
subst 10519 10521 10499 10606 10612
= 10466 9404
= 10465 1
+ 10489 251
+ 51 10616
* 13 10617
+ 5 17
+ 10508 436
+ 51 10620
* 10619 10621
= 10622 1
+ 10490 10491
+ 1 10624
+ 10625 10503
+ 10509 10510
+ 5 10627
+ 10628 10514
= 10629 1
+ 10624 10503
+ 1 10631
+ 10627 10514
+ 5 10633
= 10634 8
+ 10627 1
+ 10509 10537
= 10636 10637
spec 10599 10491 10600
spec 10638 10503 10639
refl 10632
law 10641
subst 10635 10631 10505 10640 10642
+ 10628 1
+ 5 10636
= 10644 10645
spec 22 10624 10610
spec 10646 10503 10647
subst 10630 10632 10506 10643 10648
* 1 10617
* 5 10617
+ 10650 10651
* 5 10621
* 17 10621
+ 10653 10654
= 10655 1
+ 10625 10651
+ 10628 10654
= 10658 10644
= 10654 1
* 5 10616
+ 6139 10661
* 17 51
* 17 10620
+ 10663 10664
= 10665 1
+ 5 10661
+ 17 10664
= 10668 25
+ 10508 1
* 17 10670
+ 10511 70
= 10671 10672
* 112 8
+ 148 1485
= 10674 10675
all 10676
spec 74 5 2984
spec 10677 10489 10678
spec 10673 251 10679
refl 10667
law 10681
subst 10669 10661 10502 10680 10682
+ 1 10664
= 10665 10684
spec 53 5 2984
refl 10662
law 10687
subst 10685 6139 5 10686 10688
subst 10666 10667 10503 10683 10689
* 17 216
+ 10663 70
= 10691 10692
spec 10677 51 10678
spec 10693 10616 10694
subst 10660 10662 10503 10690 10695
refl 10657
law 10697
subst 10659 10651 10503 10696 10698
+ 1 10654
= 10655 10700
= 10653 1
* 1 10616
+ 52 10703
* 5 10620
+ 6139 10705
= 10706 1
+ 1 10703
+ 5 10705
= 10709 8
* 5 10670
+ 10509 59
= 10711 10712
spec 74 1 2984
spec 73 10489 10714
spec 10713 251 10715
refl 10708
law 10717
subst 10710 10703 10624 10716 10718
+ 1 10705
= 10706 10720
refl 10704
law 10722
subst 10721 52 1 6142 10723
subst 10707 10708 10625 10719 10724
* 5 216
+ 6139 59
= 10726 10727
spec 73 51 10714
spec 10728 10616 10729
subst 10702 10704 10625 10725 10730
refl 10652
law 10732
subst 10701 10650 10625 10731 10733
subst 10656 10657 10626 10699 10734
* 10619 1
+ 59 70
= 10736 10737
spec 80 1 2984
spec 79 5 10739
spec 10738 10617 10740
subst 10623 10652 10626 10735 10741
subst 10623 10626 10506 10649 10742
* 13 8629
* 10619 8664
= 10745 10736
= 8664 1
+ 10616 51
+ 10620 51
= 10749 1
+ 51 251
+ 10489 10751
+ 10508 216
+ 51 10670
= 10753 10754
+ 10549 8
+ 10549 1
+ 5 10757
= 10756 10758
all 10759
spec 34 10489 2984
spec 10760 51 10761
spec 10755 251 10762
+ 251 51
+ 10489 10764
+ 436 51
+ 10508 10766
= 10767 10670
+ 1 436
= 714 10769
spec 15 251 2984
spec 10770 51 10771
refl 10765
law 10773
subst 10768 10764 10751 10772 10774
+ 10620 1
+ 10508 714
= 10776 10777
+ 10549 5
+ 10779 1
= 10780 10756
all 10781
spec 23 10489 2984
spec 10782 251 10783
spec 10778 51 10784
subst 10750 10765 10752 10775 10785
subst 10750 10752 10617 10763 10786
s 10616
= 1 10749
+ 10616 0
s 10790
+ 10620 0
s 10792
= 10793 193
add0 10616
law 10795
refl 10791
law 10797
subst 10794 10790 10616 10796 10798
addS 10616 0
law 10800
subst 10750 10791 10788 10799 10801
refl 10748
law 10803
subst 10789 10748 10788 10802 10804
= 8664 193
= 8663 1
* 5361 251
* 10751 436
= 10809 1
+ 251 10489
spec 10770 10489 10771
+ 10136 10489
+ 970 10508
+ 1 10508
= 10814 10815
spec 56 251 2984
refl 10813
law 10818
subst 10816 10136 251 10817 10819
* 10751 1
* 251 1
+ 55 10822
= 10821 10823
* 4011 1
+ 55 59
= 10825 10826
all 10827
spec 80 51 2984
spec 10828 127 10829
spec 10824 251 10830
subst 10810 10813 10811 10820 10831
subst 10810 10811 10616 10812 10832
* 1 436
= 8663 10834
= 252 1
+ 127 51
= 297 9408
spec 15 127 2984
spec 10838 51 10839
= 1 10764
= 10764 1
s 5871
+ 251 0
s 10844
= 10845 193
add0 127
law 10847
refl 10843
law 10849
subst 10846 5871 127 10848 10850
addS 127 0
law 10852
subst 10842 10843 234 10851 10853
refl 10837
law 10855
subst 10841 10837 234 10854 10856
subst 10836 10837 5361 10840 10857
refl 8628
law 10859
subst 10835 234 5361 10858 10860
subst 10807 10808 10616 10833 10861
refl 8629
law 10863
subst 10806 8628 10616 10862 10864
subst 10747 10788 10748 10805 10865
subst 10747 10748 10617 10787 10866
refl 10744
law 10868
subst 10746 8629 10617 10867 10869
= 10465 8669
spec 9980 1 9981
refl 10461
law 10873
subst 10871 8 13 10872 10874
subst 10615 10744 10618 10870 10875
subst 10615 10618 10506 10743 10876
refl 10462
law 10878
subst 10614 10461 10506 10877 10879
subst 10501 10507 10499 10613 10880
subst 10500 10462 10499 10881 10879
+ 10496 10625
+ 10512 127
+ 10511 10884
+ 17 10885
+ 10886 10628
= 10887 1
+ 10491 10495
+ 10490 10889
+ 1 10890
+ 5 10891
+ 10510 10885
+ 10509 10893
+ 5 10894
+ 17 10895
= 10896 1
+ 5 10890
+ 1 10898
+ 17 10894
+ 5 10900
= 10901 8
= 10900 1
+ 5 10889
+ 10490 10904
+ 17 10893
+ 10509 10906
= 10907 10530
+ 17 10537
+ 10510 25
= 10909 10910
+ 5 113
= 10565 10912
all 10913
spec 34 5 2984
spec 10914 10491 10915
spec 10911 10495 10916
refl 10905
law 10918
subst 10908 10904 10497 10917 10919
+ 17 10530
+ 10509 25
= 10921 10922
spec 10914 10490 10915
spec 10923 10889 10924
subst 10903 10905 10498 10920 10925
refl 10899
law 10927
subst 10902 10898 10498 10926 10928
spec 10914 1 10915
spec 32 10890 10930
subst 10897 10899 10499 10929 10931
+ 10495 10625
+ 5 10933
+ 10885 10628
+ 17 10935
= 10936 25
= 10935 1
+ 10491 10494
+ 10490 10939
+ 1 10940
+ 10492 10941
+ 10510 10884
+ 10509 10943
+ 5 10944
+ 10511 10945
= 10946 1
+ 10492 10940
+ 1 10948
+ 10511 10944
+ 5 10950
= 10951 8
= 10950 1
+ 10492 10939
+ 10490 10954
+ 10511 10943
+ 10509 10956
= 10957 10530
+ 10511 10537
+ 10511 1
+ 10510 10960
= 10959 10961
+ 10550 1
+ 5 10963
= 10553 10964
all 10965
spec 34 10492 2984
spec 10966 10491 10967
spec 10962 10494 10968
refl 10955
law 10970
subst 10958 10954 10889 10969 10971
+ 10511 10530
+ 10509 10960
= 10973 10974
spec 10966 10490 10967
spec 10975 10939 10976
subst 10953 10955 10890 10972 10977
refl 10949
law 10979
subst 10952 10948 10890 10978 10980
+ 10511 8
+ 5 10960
= 10982 10983
spec 10966 1 10967
spec 10984 10940 10985
subst 10947 10949 10891 10981 10986
+ 10494 10625
+ 10492 10988
+ 10884 10628
+ 10511 10990
= 10991 10960
= 10990 1
+ 10491 112
+ 10490 10994
+ 1 10995
+ 10493 10996
+ 10510 127
+ 10509 10998
+ 5 10999
+ 10512 11000
= 11001 1
+ 10493 10995
+ 1 11003
+ 10512 10999
+ 5 11005
= 11006 8
= 11005 1
+ 10493 10994
+ 10490 11009
+ 10512 10998
+ 10509 11011
= 11012 10530
+ 10512 10537
+ 10510 10546
= 11014 11015
* 112 564
+ 11017 8
+ 11017 1
+ 5 11019
= 11018 11020
all 11021
spec 34 10493 2984
spec 11022 10491 11023
spec 11016 112 11024
refl 11010
law 11026
subst 11013 11009 10939 11025 11027
+ 10512 10530
+ 10509 10546
= 11029 11030
spec 11022 10490 11023
spec 11031 10994 11032
subst 11008 11010 10940 11028 11033
refl 11004
law 11035
subst 11007 11003 10940 11034 11036
+ 10512 8
+ 5 10546
= 11038 11039
spec 11022 1 11023
spec 11040 10995 11041
subst 11002 11004 10941 11037 11042
+ 112 10625
+ 10493 11044
+ 127 10628
+ 10512 11046
= 11047 10546
= 11046 1
+ 112 10624
+ 1 11050
+ 127 10627
+ 5 11052
= 11053 8
= 11052 1
+ 112 10491
+ 10490 11056
+ 127 10510
+ 10509 11058
= 11059 10530
= 128 9404
spec 15 112 2984
spec 11061 10491 11062
refl 11057
law 11064
subst 11060 11056 10994 11063 11065
+ 127 10530
+ 10509 128
= 11067 11068
+ 251 8
+ 5 297
= 11070 11071
all 11072
spec 34 112 2984
spec 11073 10490 11074
spec 11069 10491 11075
subst 11055 11057 10995 11066 11076
refl 11051
law 11078
subst 11054 11050 10995 11077 11079
+ 127 8
+ 5 128
= 11081 11082
spec 11073 1 11074
spec 11083 10624 11084
subst 11049 11051 10996 11080 11085
refl 11045
law 11087
subst 11048 11044 10996 11086 11088
+ 10884 1
+ 10512 128
= 11090 11091
+ 11017 5
+ 11093 1
= 11094 11018
all 11095
spec 23 10493 2984
spec 11096 112 11097
spec 11092 10625 11098
subst 10993 11045 10997 11089 11099
subst 10993 10997 10941 11043 11100
refl 10989
law 11102
subst 10992 10988 10941 11101 11103
+ 10885 1
+ 10511 11090
= 11105 11106
spec 10555 10494 10556
spec 11107 10625 11108
subst 10938 10989 10942 11104 11109
subst 10938 10942 10891 10987 11110
refl 10934
law 11112
subst 10937 10933 10891 11111 11113
+ 10886 1
+ 17 11105
= 11115 11116
spec 10567 10495 10568
spec 11117 10625 11118
subst 10888 10934 10892 11114 11119
subst 10888 10892 10499 10932 11120
+ 10496 9229
+ 10886 10479
= 11123 11115
= 10479 1
* 10617 1
* 10621 5
= 11127 1
* 10616 1
+ 55 11129
* 10620 5
+ 217 11131
= 11132 1
+ 1 11129
+ 5 11131
= 11135 8
= 11131 1
* 10489 1
+ 11138 10822
* 10508 5
* 436 5
+ 11140 11141
= 11142 1
+ 10490 10822
+ 10509 11141
= 11145 10530
* 436 1
= 11147 10834
spec 66 251 2984
spec 11148 1 11149
refl 11144
law 11151
subst 11146 10822 10491 11150 11152
+ 1 11141
= 11142 11154
= 11140 1
* 127 10491
* 251 10510
= 11158 1
* 3768 251
* 10493 1
* 5 10822
= 11161 11162
spec 86 1 2984
spec 85 127 11164
spec 11163 251 11165
* 127 1
* 11167 251
* 251 5
* 11169 436
= 11170 10834
= 10822 10491
spec 66 127 2984
spec 11172 1 11173
refl 11168
law 11175
subst 11171 11167 3768 11174 11176
= 1 11170
* 11169 1
* 251 59
= 11179 11180
* 11141 1
* 436 59
= 11182 11183
all 11184
spec 86 127 2984
spec 11185 1 11186
spec 11181 251 11187
subst 11178 11168 11157 11188 11176
subst 11159 11168 11160 11177 11189
subst 11159 11160 10490 11166 11190
* 127 10822
* 251 11141
= 11193 10822
refl 11192
law 11195
subst 11194 10822 10491 11150 11196
* 10508 1
* 251 11147
= 11198 11199
spec 11185 251 11186
spec 11200 1 11201
subst 11156 11192 11157 11197 11202
subst 11156 11157 10490 11191 11203
refl 11139
law 11205
subst 11155 11138 10490 11204 11206
subst 11143 11144 10624 11153 11207
* 10620 1
+ 11198 11147
= 11209 11210
* 10779 1
* 10549 1
+ 11213 59
= 11212 11214
all 11215
spec 80 10489 2984
spec 11216 251 11217
spec 11211 1 11218
subst 11137 11139 10624 11208 11219
refl 11134
law 11221
subst 11136 11129 10624 11220 11222
+ 1 11131
= 11132 11224
refl 11130
law 11226
subst 11225 55 1 6450 11227
subst 11133 11134 10625 11223 11228
* 10621 1
+ 55 11209
= 11230 11231
spec 10828 10616 10829
spec 11232 1 11233
subst 11128 11130 10625 11229 11234
= 10479 64
subst 11236 8629 10617 10867 10482
subst 11125 11126 10625 11235 11237
refl 11122
law 11239
subst 11124 9229 10625 11238 11240
+ 1 10479
= 10487 11242
= 10475 1
= 10475 9404
= 10474 1
= 10474 70
refl 10468
law 11248
subst 11247 8629 10617 10867 11249
subst 11246 10651 10503 10696 11250
refl 10469
law 11252
subst 11245 10468 10503 11251 11253
subst 11244 10533 10496 10571 11254
+ 10469 9229
refl 11256
law 11257
subst 11243 10469 10496 11255 11258
subst 10488 11122 10883 11241 11259
subst 10488 10883 10499 11121 11260
subst 10488 10499 10462 10882 11261
subst 10477 9229 17 10486 11262
subst 10467 10469 436 10473 11263
mp 10463 10464 11264
intro 11265
mp 10460 2984 11266
intro 11267
gen 11268
mp 10455 2984 11269
intro 11270
dne 11271
mp 10452 2984 11272
intro 11273
gen 11274
mp 267 10447 11275
intro 11276
dne 11277
mp 1694 10441 11278
intro 11279
intro 11280
intro 11281
gen 11282
gen 11283
gen 11284
gen 11285
gen 11286
mp 1704 10434 11287
intro 11288
* 127 112
+ 11290 17
* 1875 11291
+ 112 11292
= 11293 1
* 5 112
* 1 11295
* 17 112
* 1 11297
* 112 112
* 17 11299
* 1 11300
+ 17 11297
+ 5 11302
+ 11301 11303
+ 11298 11304
+ 11296 11305
+ 64 11306
* 5 11291
+ 11308 112
* 11309 234
+ 11310 17
= 1 11311
= 11311 1
+ 11301 11302
+ 11298 11314
+ 11296 11315
+ 64 11316
+ 11317 5
* 5 17
* 17 127
* 5 11320
* 112 127
* 5 11322
* 127 127
* 112 11324
* 5 11325
+ 112 11322
+ 11326 11327
+ 11323 11328
+ 11321 11329
+ 11319 11330
+ 11331 17
= 11332 1
+ 11316 5
+ 64 11334
+ 11330 17
+ 11319 11336
+ 11319 1
= 11337 11338
= 11336 1
+ 11315 5
+ 11296 11341
+ 11329 17
+ 11321 11343
+ 11321 1
= 11344 11345
= 11343 1
+ 11314 5
+ 11298 11348
+ 11328 17
+ 11323 11350
+ 11323 1
= 11351 11352
= 11350 1
+ 11302 5
+ 11301 11355
+ 11327 17
+ 11326 11357
+ 11326 1
= 11358 11359
= 11357 1
+ 5 11297
+ 17 11362
+ 112 25
+ 17 113
= 11364 11365
all 11083
spec 34 17 2984
spec 11367 5 11368
spec 11366 11297 11369
+ 11297 5
+ 17 11371
+ 11322 17
+ 112 11373
= 11374 113
+ 11322 1
+ 1 11322
= 11376 11377
spec 15 11297 2984
spec 11378 5 11379
refl 11372
law 11381
subst 11375 11371 11362 11380 11382
+ 11327 1
+ 112 11376
= 11384 11385
+ 8138 1
= 11387 11081
all 11388
spec 23 17 2984
spec 11389 11297 11390
spec 11386 5 11391
subst 11361 11372 11363 11383 11392
subst 11361 11363 11303 11370 11393
refl 11356
law 11395
subst 11360 11355 11303 11394 11396
+ 11328 1
+ 11326 11384
= 11398 11399
* 251 251
* 127 11401
* 17 11402
+ 11403 5
+ 11404 1
+ 11403 8
= 11405 11406
all 11407
spec 23 11301 2984
spec 11408 11302 11409
spec 11400 5 11410
subst 11354 11356 11304 11397 11411
refl 11349
law 11413
subst 11353 11348 11304 11412 11414
+ 11329 1
+ 11323 11398
= 11416 11417
* 17 10489
+ 11419 5
+ 11420 1
+ 11419 8
= 11421 11422
all 11423
spec 23 11298 2984
spec 11424 11314 11425
spec 11418 5 11426
subst 11347 11349 11305 11415 11427
refl 11342
law 11429
subst 11346 11341 11305 11428 11430
+ 11330 1
+ 11321 11416
= 11432 11433
* 112 251
* 17 11435
+ 11436 5
+ 11437 1
+ 11436 8
= 11438 11439
all 11440
spec 23 11296 2984
spec 11441 11315 11442
spec 11434 5 11443
subst 11340 11342 11306 11431 11444
refl 11335
law 11446
subst 11339 11334 11306 11445 11447
+ 11331 1
+ 11319 11432
= 11449 11450
+ 11371 1
+ 11297 8
= 11452 11453
all 11454
spec 23 64 2984
spec 11455 11316 11456
spec 11451 5 11457
subst 11333 11335 11307 11448 11458
= 11311 42
= 11310 1
+ 11298 17
+ 64 11462
* 11463 4952
+ 11323 112
+ 11319 11465
* 11466 5361
= 11467 1
+ 64 11296
+ 11469 11315
+ 11319 11321
+ 11471 1
+ 11319 11345
= 11472 11473
spec 11455 11296 11456
spec 11474 11315 11475
* 64 4952
* 11462 4952
+ 11477 11478
* 11319 5361
* 11465 5361
+ 11480 11481
= 11482 1
+ 11469 11478
+ 11471 11481
= 11485 11472
= 11481 1
+ 11298 11301
+ 11488 11302
+ 11323 11326
+ 11490 1
+ 11323 11359
= 11491 11492
spec 11424 11301 11425
spec 11493 11302 11494
* 11298 4952
* 17 4952
+ 11496 11497
* 11323 5361
* 112 5361
+ 11499 11500
= 11501 1
+ 11488 11497
+ 11490 11500
= 11504 11491
= 11500 1
+ 10663 11297
* 112 51
+ 11508 11322
= 11509 11377
spec 53 17 2984
refl 11507
law 11512
subst 11510 10663 17 11511 11513
* 112 216
+ 11508 1485
= 11515 11516
* 127 8
* 127 5
+ 11519 11167
= 11518 11520
all 11521
spec 74 17 2984
spec 11522 51 11523
spec 11517 112 11524
subst 11506 11507 11302 11514 11525
refl 11503
law 11527
subst 11505 11497 11302 11526 11528
+ 1 11500
= 11501 11530
= 11499 1
* 11298 51
* 11298 112
+ 11533 11534
* 11323 51
* 11323 127
+ 11536 11537
= 11538 1
+ 11298 11534
+ 11323 11537
= 11541 11352
= 11537 1
* 11297 112
* 1 11544
* 11322 127
* 5 11546
= 11547 59
* 11322 1
* 112 11167
= 11549 11550
* 11519 1
* 127 59
= 11552 11553
all 11554
spec 86 17 2984
spec 11555 112 11556
spec 11551 112 11557
refl 11545
law 11559
subst 11548 11544 11300 11558 11560
* 11323 1
* 5 11549
= 11562 11563
spec 85 11297 11164
spec 11564 112 11565
subst 11543 11545 11301 11561 11566
refl 11540
law 11568
subst 11542 11534 11301 11567 11569
+ 1 11537
= 11538 11571
spec 53 11298 2984
refl 11535
law 11574
subst 11572 11533 11298 11573 11575
subst 11539 11540 11488 11570 11576
* 11323 216
+ 11536 11562
= 11578 11579
* 11419 8
* 11419 5
* 11419 1
+ 11582 11583
= 11581 11584
all 11585
spec 74 11298 2984
spec 11586 51 11587
spec 11580 112 11588
subst 11532 11535 11488 11577 11589
refl 11498
law 11591
subst 11531 11496 11488 11590 11592
subst 11502 11503 11489 11529 11593
* 11465 1
+ 11562 1485
= 11595 11596
* 11420 1
+ 11583 59
= 11598 11599
all 11600
spec 80 11298 2984
spec 11601 17 11602
spec 11597 4952 11603
subst 11487 11498 11489 11594 11604
subst 11487 11489 11315 11495 11605
refl 11484
law 11607
subst 11486 11478 11315 11606 11608
+ 1 11481
= 11482 11610
= 11480 1
* 64 51
* 64 112
+ 11613 11614
* 11319 51
* 11319 127
+ 11616 11617
= 11618 1
+ 64 11614
+ 11319 11617
= 11621 11338
* 11319 1
* 5 70
= 11623 11624
spec 85 5 11164
spec 11625 112 11626
refl 11620
law 11628
subst 11622 11614 11296 11627 11629
+ 1 11617
= 11618 11631
spec 53 64 2984
refl 11615
law 11634
subst 11632 11613 64 11633 11635
subst 11619 11620 11469 11630 11636
* 11319 216
+ 11616 11623
= 11638 11639
* 11297 8
* 11297 5
* 11297 1
+ 11642 11643
= 11641 11644
all 11645
spec 74 64 2984
spec 11646 51 11647
spec 11640 112 11648
subst 11612 11615 11469 11637 11649
refl 11479
law 11651
subst 11611 11477 11469 11650 11652
subst 11483 11484 11470 11609 11653
* 11466 1
+ 11623 11595
= 11655 11656
* 11371 1
+ 11643 59
= 11658 11659
all 11660
spec 80 64 2984
spec 11661 11462 11662
spec 11657 4952 11663
subst 11468 11479 11470 11654 11664
subst 11468 11470 11317 11476 11665
* 11463 232
* 11466 234
= 11668 11655
= 234 1
+ 112 51
spec 11061 51 11062
= 1 10837
= 10837 1
s 5793
= 10843 193
add0 112
law 11677
refl 11675
law 11679
subst 11676 5793 112 11678 11680
addS 112 0
law 11682
subst 11674 11675 232 11681 11683
refl 11671
law 11685
subst 11673 11671 232 11684 11686
subst 11670 11671 4952 11672 11687
refl 11667
law 11689
subst 11669 232 4952 11688 11690
* 1 234
= 11310 11692
= 11309 1
+ 64 11298
+ 11695 17
+ 11319 11323
+ 11697 1
+ 11319 11352
= 11698 11699
spec 11455 11298 11456
spec 11700 17 11701
= 11309 8322
= 11308 1
* 1 11362
* 5 25
+ 11319 59
= 11706 11707
spec 73 5 10714
spec 11708 11297 11709
= 11308 59
= 11291 1
= 11291 42
= 11167 3768
spec 66 112 2984
spec 11714 17 11715
refl 1673
law 11717
subst 11713 1579 11297 11716 11718
subst 11712 11371 11362 11380 11719
refl 1676
law 11721
subst 11711 1673 11362 11720 11722
subst 11704 11705 11695 11710 11723
refl 1677
law 11725
subst 11703 1676 11695 11724 11726
subst 11694 11696 11463 11702 11727
refl 1678
law 11729
subst 11693 1677 11463 11728 11730
subst 11461 11667 11464 11691 11731
subst 11461 11464 11317 11666 11732
refl 1679
law 11734
subst 11460 1678 11317 11733 11735
subst 11313 11318 11307 11459 11736
subst 11312 1679 11307 11737 11735
+ 11301 11362
+ 11298 11739
+ 11296 11740
+ 64 11741
+ 17 11742
+ 17 11322
+ 11326 11744
+ 11323 11745
+ 11321 11746
+ 11319 11747
+ 112 11748
= 11749 1
+ 17 11741
+ 64 11751
+ 112 11747
+ 11319 11753
= 11754 11338
= 11753 1
+ 17 11740
+ 11296 11757
+ 112 11746
+ 11321 11759
= 11760 11345
= 11759 1
+ 17 11739
+ 11298 11763
+ 112 11745
+ 11323 11765
= 11766 11352
= 11765 1
+ 11301 11363
+ 112 11744
+ 11326 11770
= 11771 11359
refl 11769
law 11773
subst 11772 11363 11303 11370 11774
+ 112 11359
+ 11326 113
= 11776 11777
spec 11367 11301 11368
spec 11778 11362 11779
subst 11768 11769 11304 11775 11780
refl 11764
law 11782
subst 11767 11763 11304 11781 11783
+ 112 11352
+ 11323 113
= 11785 11786
spec 11367 11298 11368
spec 11787 11739 11788
subst 11762 11764 11305 11784 11789
refl 11758
law 11791
subst 11761 11757 11305 11790 11792
+ 112 11345
+ 11321 113
= 11794 11795
spec 11367 11296 11368
spec 11796 11740 11797
subst 11756 11758 11306 11793 11798
refl 11752
law 11800
subst 11755 11751 11306 11799 11801
+ 112 11338
+ 11319 113
= 11803 11804
spec 11367 64 11368
spec 11805 11741 11806
subst 11750 11752 11307 11802 11807
= 11293 113
= 11292 1
* 1 112
+ 1 11811
+ 51 11812
* 11813 11362
* 5 127
+ 5 11815
+ 51 11816
* 11817 11744
= 11818 1
+ 11296 11488
+ 64 11820
+ 11362 11821
+ 11321 11490
+ 11319 11823
+ 11744 11824
= 11825 1
+ 11301 11297
+ 11298 11827
+ 11296 11828
+ 64 11829
+ 5 11830
+ 11326 11322
+ 11323 11832
+ 11321 11833
+ 11319 11834
+ 17 11835
= 11836 1
+ 5 11829
+ 64 11838
+ 17 11834
+ 11319 11840
= 11841 11338
= 11840 1
+ 5 11828
+ 11296 11844
+ 17 11833
+ 11321 11846
= 11847 11345
= 11846 1
+ 5 11827
+ 11298 11850
+ 17 11832
+ 11323 11852
= 11853 11352
+ 17 11359
+ 11326 25
= 11855 11856
spec 10914 11301 10915
spec 11857 11297 11858
refl 11851
law 11860
subst 11854 11850 11739 11859 11861
+ 17 11352
+ 11323 25
= 11863 11864
spec 10914 11298 10915
spec 11865 11827 11866
subst 11849 11851 11740 11862 11867
refl 11845
law 11869
subst 11848 11844 11740 11868 11870
+ 17 11345
+ 11321 25
= 11872 11873
spec 10914 11296 10915
spec 11874 11828 11875
subst 11843 11845 11741 11871 11876
refl 11839
law 11878
subst 11842 11838 11741 11877 11879
+ 17 11338
+ 11319 25
= 11881 11882
spec 10914 64 10915
spec 11883 11829 11884
subst 11837 11839 11742 11880 11885
+ 11297 11821
+ 5 11887
+ 11322 11824
+ 17 11889
= 11890 25
= 11889 1
+ 11297 11820
+ 64 11893
+ 11322 11823
+ 11319 11895
= 11896 11338
= 11895 1
+ 11297 11488
+ 11296 11899
+ 11322 11490
+ 11321 11901
= 11902 11345
= 11901 1
+ 11297 11301
+ 11298 11905
+ 11322 11326
+ 11323 11907
= 11908 11352
spec 11378 11301 11379
refl 11906
law 11911
subst 11909 11905 11827 11910 11912
+ 11322 11352
+ 11323 11376
= 11914 11915
+ 10489 8
+ 10489 1
+ 5 11918
= 11917 11919
all 11920
spec 34 11297 2984
spec 11921 11298 11922
spec 11916 11301 11923
subst 11904 11906 11828 11913 11924
refl 11900
law 11926
subst 11903 11899 11828 11925 11927
+ 11322 11345
+ 11321 11376
= 11929 11930
spec 11921 11296 11922
spec 11931 11488 11932
subst 11898 11900 11829 11928 11933
refl 11894
law 11935
subst 11897 11893 11829 11934 11936
+ 11322 11338
+ 11319 11376
= 11938 11939
spec 11921 64 11922
spec 11940 11820 11941
subst 11892 11894 11830 11937 11942
refl 11888
law 11944
subst 11891 11887 11830 11943 11945
+ 11744 1
+ 17 11376
= 11947 11948
spec 10567 11297 10568
spec 11949 11821 11950
subst 11826 11888 11831 11946 11951
subst 11826 11831 11742 11886 11952
* 51 11362
* 11812 11362
+ 11954 11955
* 51 11744
* 11816 11744
+ 11957 11958
= 11959 1
+ 11362 11955
+ 11744 11958
= 11962 11947
= 11958 1
+ 11296 11301
+ 11695 11965
+ 11321 11326
+ 11697 11967
= 11968 1
+ 11298 11965
+ 64 11970
+ 11323 11967
+ 11319 11972
= 11973 11338
+ 11323 11345
+ 11321 11352
= 11975 11976
+ 11419 1
+ 5 11978
= 11422 11979
all 11980
spec 34 11298 2984
spec 11981 11296 11982
spec 11977 11301 11983
refl 11971
law 11985
subst 11974 11970 11820 11984 11986
spec 11700 11965 11701
subst 11969 11971 11821 11987 11988
* 11811 11362
+ 11705 11990
* 5 11744
* 11815 11744
+ 11992 11993
= 11994 1
+ 11695 11990
+ 11697 11993
= 11997 11698
= 11993 1
* 11811 5
* 11811 11297
+ 12000 12001
* 11815 17
* 11815 11322
+ 12003 12004
= 12005 1
+ 11296 12001
+ 11321 12004
= 12008 11345
= 12004 1
* 112 11297
* 1 12011
* 127 11322
* 5 12013
= 12014 59
= 12013 1
* 1579 112
* 11290 127
= 12018 3768
refl 12017
law 12020
subst 12019 1579 11297 11716 12021
= 1 12018
* 11290 1
* 127 1485
= 12024 12025
all 11181
spec 86 112 2984
spec 12027 17 12028
spec 12026 112 12029
subst 12023 12017 12011 12030 12021
subst 12016 12017 11544 12022 12031
subst 12016 11544 11300 11558 12032
refl 12012
law 12034
subst 12015 12011 11300 12033 12035
* 11815 1
* 5 11167
= 12037 12038
spec 85 112 11164
spec 12039 11297 12040
subst 12010 12012 11301 12036 12041
refl 12007
law 12043
subst 12009 12001 11301 12042 12044
+ 1 12004
= 12005 12046
= 12003 1
* 1 148
* 5 146
= 12050 59
spec 11714 5 11715
refl 12049
law 12053
subst 12051 148 11295 12052 12054
spec 12039 5 12040
subst 12048 12049 11296 12055 12056
refl 12002
law 12058
subst 12047 12000 11296 12057 12059
subst 12006 12007 11965 12045 12060
* 11815 25
+ 12003 12037
= 12062 12063
* 17 251
* 12065 8
* 12065 5
* 12065 1
+ 12067 12068
= 12066 12069
all 12070
spec 74 11811 2984
spec 12071 5 12072
spec 12064 11297 12073
subst 11999 12002 11965 12061 12074
refl 11996
law 12076
subst 11998 11990 11965 12075 12077
+ 1 11993
= 11994 12079
refl 11991
law 12081
subst 12080 11705 11695 11710 12082
subst 11995 11996 11966 12078 12083
* 11816 1
+ 59 12037
= 12085 12086
spec 79 11811 10739
spec 12087 11362 12088
subst 11964 11991 11966 12084 12089
subst 11964 11966 11821 11989 12090
refl 11961
law 12092
subst 11963 11955 11821 12091 12093
+ 1 11958
= 11959 12095
= 11957 1
* 51 11297
+ 217 12098
* 51 11322
+ 7121 12100
= 12101 1
+ 5 12098
+ 17 12100
= 12104 25
spec 56 11297 2984
refl 12103
law 12107
subst 12105 12098 11297 12106 12108
+ 1 12100
= 12101 12110
spec 56 5 2984
refl 12099
law 12113
subst 12111 217 5 12112 12114
subst 12102 12103 11362 12109 12115
* 51 25
+ 7121 55
= 12117 12118
* 51 8
+ 217 55
= 12120 12121
all 12122
spec 74 51 2984
spec 12123 5 12124
spec 12119 11297 12125
subst 12097 12099 11362 12116 12126
refl 11956
law 12128
subst 12096 11954 11362 12127 12129
subst 11960 11961 11822 12094 12130
* 11817 1
+ 55 12085
= 12132 12133
spec 10828 11812 10829
spec 12134 11362 12135
subst 11819 11956 11822 12131 12136
subst 11819 11822 11742 11953 12137
* 11813 1673
* 11817 11291
= 12140 12132
refl 12139
law 12142
subst 12141 1673 11362 11720 12143
* 1 11291
= 11292 12145
= 1875 1
+ 11812 51
+ 11816 51
= 12149 1
+ 51 11811
+ 1 12151
+ 5 216
= 12153 4013
spec 34 1 2984
spec 33 51 12155
spec 12154 11811 12156
+ 11811 51
+ 1 12158
+ 11815 51
+ 5 12160
= 12161 8
+ 11815 1
+ 1 11815
= 12163 12164
spec 15 11811 2984
spec 12165 51 12166
refl 12159
law 12168
subst 12162 12158 12151 12167 12169
+ 11816 1
+ 5 12163
= 12171 12172
spec 22 11811 10610
spec 12173 51 12174
subst 12150 12159 12152 12170 12175
subst 12150 12152 11813 12157 12176
s 11812
= 1 12149
+ 11812 0
s 12180
+ 11816 0
s 12182
= 12183 193
add0 11812
law 12185
refl 12181
law 12187
subst 12184 12180 11812 12186 12188
addS 11812 0
law 12190
subst 12150 12181 12178 12189 12191
refl 12148
law 12193
subst 12179 12148 12178 12192 12194
= 1875 193
= 1778 1
* 4952 1
* 5361 5
= 12199 1
+ 55 1485
+ 217 11519
= 12202 1
+ 1 1485
+ 5 11519
= 12205 8
spec 11714 1 11715
refl 12204
law 12208
subst 12206 1485 11811 12207 12209
+ 1 11519
= 12202 12211
refl 12201
law 12213
subst 12212 55 1 6450 12214
subst 12203 12204 11812 12210 12215
* 5361 1
+ 55 11167
= 12217 12218
spec 10828 112 10829
spec 12219 1 12220
subst 12200 12201 11812 12216 12221
= 1778 64
refl 1534
law 12224
subst 12223 232 4952 11688 12225
subst 12197 12198 11812 12222 12226
refl 1672
law 12228
subst 12196 1534 11812 12227 12229
subst 12147 12178 12148 12195 12230
subst 12147 12148 11813 12177 12231
refl 1674
law 12233
subst 12146 1672 11813 12232 12234
subst 11810 12139 11814 12144 12235
subst 11810 11814 11742 12138 12236
refl 1675
law 12238
subst 11809 1674 11742 12237 12239
subst 11294 11743 11307 11808 12240
subst 11294 11307 1679 11738 12241
gen 12242
gen 12243
gen 12244
gen 12245
mp 1684 11289 12246
intro 12247
imp 1653 10011
all 12249
imp 12250 89
all 12251
imp 12252 89
imp 204 12253
all 12254
spec 12254 1 2984
spec 92 1 2984
mp 92 12256 12257
intro 12258
imp 1533 10011
all 12260
imp 12261 89
all 12262
imp 12263 89
imp 1609 12264
imp 12254 12265
all 12266
imp 2129 1662
all 12268
imp 12269 89
all 12270
imp 12271 89
imp 97 12272
ind 12254
* 6 112
s 12275
* 12276 1
* 326 0
s 12278
= 12277 12279
imp 12280 89
all 12281
imp 12282 89
imp 2129 12283
all 12284
spec 12270 0 2984
spec 181 1 2984
imp 97 186
imp 1448 12288
= 233 17
imp 12290 89
all 12291
imp 12292 89
imp 108 7208
imp 12293 12294
all 12295
spec 125 193 2984
spec 12296 0 12297
spec 12289 1 12298
mp 2129 12299 2984
spec 97 1 2984
mp 97 12300 12301
mp 180 12287 12302
intro 12303
dne 12304
intro 12305
gen 12306
mp 12285 12286 12307
intro 12308
intro 12309
mp 12273 12274 12310
spec 9188 5 9189
mp 102 12312 9191
mp 1609 12313 2984
mp 204 2984 12314
= 7 234
imp 12316 89
all 12317
imp 12318 89
* 8664 17
s 12320
= 10021 12321
imp 12322 89
all 12323
imp 12324 89
imp 12319 12325
all 12326
imp 12327 89
all 12328
imp 12329 89
* 1614 5
= 12331 10229
imp 12332 89
all 12333
imp 12334 89
imp 12335 89
all 12336
* 1728 5
= 12338 10240
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
all 12343
imp 12344 89
imp 10002 12345
imp 5839 12346
imp 8662 12347
imp 8655 12348
imp 8206 8712
imp 1476 12350
all 12351
* 1894 5
s 10265
= 12353 12354
imp 12355 89
all 12356
imp 12357 89
imp 12358 89
all 12359
imp 12360 89
imp 1609 12361
imp 8793 12362
imp 12352 12363
imp 8708 12364
all 12365
= 216 564
imp 12367 89
all 12368
imp 12369 89
= 59 302
imp 12371 89
all 12372
imp 12373 89
imp 1594 12374
imp 1476 12375
all 12376
* 1926 5
* 7916 1
s 12379
= 12378 12380
imp 12381 89
all 12382
imp 12383 89
imp 12384 89
all 12385
imp 12386 89
imp 1609 12387
imp 1605 12388
imp 12377 12389
imp 12370 12390
all 12391
all 12392
spec 1630 112 2984
spec 12393 17 12394
spec 12366 17 12395
spec 12349 5 12396
mp 1590 12397 2984
mp 1601 12398 2984
spec 92 17 2984
mp 5762 12399 12400
mp 1947 12401 2984
* 10370 17
s 12403
= 10402 12404
imp 12405 89
all 12406
imp 12407 89
imp 256 12408
all 12409
imp 12410 89
all 12411
imp 12412 89
= 7 437
imp 12414 89
all 12415
imp 12416 89
* 8937 1
* 8968 17
s 12419
= 12418 12420
imp 12421 89
all 12422
imp 12423 89
imp 12417 12424
all 12425
imp 12426 89
all 12427
imp 12428 89
* 127 12404
+ 12430 17
* 10370 12431
s 12432
= 10402 12433
imp 12434 89
all 12435
imp 12436 89
imp 256 12437
all 12438
* 17 10229
+ 12440 1
spec 12427 12441 2984
* 1926 1
= 12443 5
imp 12444 89
all 12445
imp 12446 89
s 10479
* 10070 12448
* 112 12448
+ 12450 5
* 8664 12451
s 12452
= 1 12433
* 10370 1
s 12455
* 127 12456
+ 12457 1
* 10370 12458
s 12459
* 10372 12456
= 12460 12461
* 8968 1
s 12463
* 5 12464
+ 12465 1
* 8968 12466
s 12467
* 8968 5
s 12469
* 12470 12464
= 12468 12471
all 12472
spec 1641 8664 2984
spec 12473 112 12474
spec 12462 5 12475
refl 12453
law 12477
subst 12454 12453 12449 12476 12478
= 1 127
imp 12480 89
* 10372 12404
= 10402 12482
imp 12483 89
all 12484
imp 12485 89
* 8968 251
s 12487
= 12443 12488
imp 12489 89
all 12490
imp 12491 89
* 12488 5
= 12443 12493
imp 12494 89
all 12495
imp 12496 89
imp 12492 12497
= 10322 17
imp 12499 89
all 12500
imp 12501 89
= 10322 69
imp 12503 89
all 12504
imp 12505 89
imp 12502 12506
all 12507
* 193 436
s 12509
spec 1496 12510 2984
spec 12508 10070 12511
spec 12498 12448 12512
= 7 251
imp 12514 89
all 12515
imp 12516 89
= 12418 12488
imp 12518 89
all 12519
imp 12520 89
imp 10399 12521
spec 12522 1 2984
spec 209 127 9954
spec 1499 1 2984
spec 1498 127 12525
mp 256 12526 2984
mp 8062 12524 12527
mp 12481 12528 2984
mp 12517 12523 12529
mp 10406 12513 12530
mp 12486 2984 12531
intro 12532
* 8968 112
s 12534
* 12488 12535
= 12418 12536
imp 12537 89
all 12538
imp 12539 89
subst 3693 1 127 2984 5558
* 692 1
= 12542 5
imp 12543 89
all 12544
imp 12545 89
* 12448 10070
= 1 12482
* 10372 1
* 1 10372
= 12549 12550
spec 66 10070 2984
spec 12551 12448 12552
refl 12449
law 12554
subst 12548 12449 12547 12553 12555
* 7886 1
= 12557 12404
imp 12558 89
all 12559
imp 12560 89
= 12542 12535
imp 12562 89
all 12563
imp 12564 89
* 12535 5
= 12542 12566
imp 12567 89
all 12568
imp 12569 89
imp 12565 12570
* 707 697
s 12572
* 12573 1
= 12574 17
imp 12575 89
all 12576
imp 12577 89
= 12574 69
imp 12579 89
all 12580
imp 12581 89
imp 12578 12582
all 12583
spec 1496 1070 2984
spec 12584 12448 12585
spec 12571 10070 12586
* 1070 17
= 12588 12448
spec 12559 17 2984
mp 12589 12590 2984
intro 12591
mp 12561 12587 12592
subst 12546 12547 12449 12556 12593
subst 12540 127 1 12541 12594
mp 12486 2984 12595
intro 12596
mp 12481 12533 12597
intro 12598
dne 12599
subst 12447 12449 12453 12479 12600
intro 12601
gen 12602
mp 12439 12442 12603
intro 12604
mp 12429 2984 12605
intro 12606
gen 12607
mp 12334 2984 12608
intro 12609
dne 12610
mp 12413 2984 12611
intro 12612
gen 12613
mp 12337 12402 12614
intro 12615
dne 12616
mp 12330 2984 12617
intro 12618
gen 12619
mp 12252 12315 12620
intro 12621
dne 12622
intro 12623
intro 12624
gen 12625
mp 12267 12311 12626
mp 12255 12259 12627
intro 12628
intro 12629
gen 12630
gen 12631
mp 1671 12248 12632
intro 12633
s 148
* 17 12635
+ 12636 5
* 112 12637
s 12638
= 12639 1
* 17 17
* 5 12641
* 1 12642
* 1 17
+ 12644 11319
+ 12643 12645
+ 51 12646
s 1579
* 12648 12635
= 1 12649
= 12649 1
+ 51 11319
+ 51 12644
* 12652 12653
+ 51 11297
+ 51 11295
* 12655 12656
= 12657 1
+ 12643 11319
+ 12653 12659
* 5 11300
+ 12661 11297
+ 12656 12662
= 12663 1
+ 12644 12659
+ 51 12665
+ 11295 12662
+ 51 12667
= 12668 216
+ 12661 1
+ 11295 12670
+ 11295 1
+ 12661 12672
= 12671 12673
+ 11320 8
+ 11320 1
+ 5 12676
= 12675 12677
all 12678
spec 34 12644 2984
spec 12679 12643 12680
spec 12674 11319 12681
refl 12666
law 12683
subst 12669 12665 12646 12682 12684
+ 12656 1
+ 51 12672
= 12686 12687
spec 4015 12644 4016
spec 12688 12659 12689
subst 12664 12666 12647 12685 12690
* 51 12653
* 11319 12653
+ 12692 12693
* 51 12656
* 11297 12656
+ 12695 12696
= 12697 1
+ 12653 12693
+ 12656 12696
= 12700 12686
= 12696 1
+ 11319 12643
+ 11297 1
+ 1 11297
= 12704 12705
spec 15 11319 2984
spec 12706 12643 12707
* 11319 12644
+ 11616 12709
* 11297 51
* 11297 11295
+ 12711 12712
= 12713 1
+ 11319 12709
+ 11297 12712
= 12716 12704
= 12712 1
* 1 12641
* 5 12719
* 5 11299
* 17 12721
= 12722 1
* 64 12641
spec 11625 12641 11626
* 59 12641
* 69 11299
* 1 11299
= 12727 12728
= 70 12644
spec 66 5 2984
spec 12730 1 12731
refl 12726
law 12733
subst 12729 59 64 12732 12734
= 1 12727
* 148 1
* 112 59
= 12737 12738
all 12739
spec 86 5 2984
spec 12740 1 12741
spec 84 12641 12742
subst 12736 12726 12720 12743 12734
subst 12723 12726 12724 12735 12744
subst 12723 12724 12643 12725 12745
* 17 12644
* 5 12747
* 112 11295
* 17 12749
= 12750 70
= 12749 1
* 12644 17
* 11295 1
* 5 1485
= 12754 12755
spec 85 17 11164
spec 12756 17 12757
* 70 17
* 148 112
= 12760 11811
= 1485 11811
spec 66 17 2984
spec 12762 1 12763
refl 12759
law 12765
subst 12761 70 12644 12764 12766
= 1 12760
spec 11555 1 11556
spec 12739 17 12769
subst 12768 12759 12747 12770 12766
subst 12752 12759 12753 12767 12771
subst 12752 12753 12719 12758 12772
refl 12748
law 12774
subst 12751 12747 12719 12773 12775
* 17 1485
= 11643 12777
spec 12740 17 12741
spec 12778 12644 12779
subst 12718 12748 12720 12776 12780
subst 12718 12720 12643 12746 12781
refl 12715
law 12783
subst 12717 12709 12643 12782 12784
+ 1 12712
= 12713 12786
spec 53 11319 2984
refl 12710
law 12789
subst 12787 11616 11319 12788 12790
subst 12714 12715 12703 12785 12791
* 11297 216
+ 12711 11643
= 12793 12794
* 11322 8
* 11322 5
+ 12797 11549
= 12796 12798
all 12799
spec 74 11319 2984
spec 12800 51 12801
spec 12795 12644 12802
subst 12702 12710 12703 12792 12803
subst 12702 12703 12659 12708 12804
refl 12699
law 12806
subst 12701 12693 12659 12805 12807
+ 1 12696
= 12697 12809
= 12695 1
* 51 51
* 51 12644
+ 12812 12813
* 51 11295
+ 12812 12815
= 12816 1
+ 51 12813
+ 51 12815
= 12819 216
spec 56 12644 2984
refl 12818
law 12822
subst 12820 12813 12644 12821 12823
+ 1 12815
= 12816 12825
spec 56 51 2984
refl 12814
law 12828
subst 12826 12812 51 12827 12829
subst 12817 12818 12653 12824 12830
* 51 216
+ 12812 55
= 12832 12833
spec 12123 51 12124
spec 12834 12644 12835
subst 12811 12814 12653 12831 12836
refl 12694
law 12838
subst 12810 12692 12653 12837 12839
subst 12698 12699 12660 12808 12840
* 12655 1
+ 55 11643
= 12842 12843
spec 10828 11319 10829
spec 12844 12653 12845
subst 12658 12694 12660 12841 12846
subst 12658 12660 12647 12691 12847
* 12652 1632
* 12655 12635
= 12850 12842
= 12635 1
+ 12644 51
+ 1 11295
= 12672 12854
spec 15 12644 2984
spec 12855 51 12856
s 12644
+ 11295 51
= 1 12859
= 12859 1
+ 12644 0
s 12862
+ 11295 0
s 12864
= 12865 193
add0 12644
law 12867
refl 12863
law 12869
subst 12866 12862 12644 12868 12870
addS 12644 0
law 12872
subst 12861 12863 12858 12871 12873
refl 12853
law 12875
subst 12860 12853 12858 12874 12876
= 12635 193
refl 1632
law 12879
subst 12878 70 12644 12764 12880
subst 12852 12858 12853 12877 12881
subst 12852 12853 12653 12857 12882
refl 12849
law 12884
subst 12851 1632 12653 12883 12885
* 1 12635
= 12649 12887
= 12648 1
+ 11319 51
spec 12706 51 12707
s 11319
+ 11297 51
= 1 12893
= 12893 1
+ 11319 0
s 12896
+ 11297 0
s 12898
= 12899 193
add0 11319
law 12901
refl 12897
law 12903
subst 12900 12896 11319 12902 12904
addS 11319 0
law 12906
subst 12895 12897 12892 12905 12907
refl 12890
law 12909
subst 12894 12890 12892 12908 12910
= 12648 193
spec 12762 5 12763
refl 1637
law 12914
subst 12912 69 11319 12913 12915
subst 12889 12892 12890 12911 12916
subst 12889 12890 12652 12891 12917
refl 1638
law 12919
subst 12888 1637 12652 12918 12920
subst 12651 12849 12654 12886 12921
subst 12651 12654 12647 12848 12922
subst 12650 1638 12647 12923 12920
+ 12646 51
+ 11295 11297
+ 12661 12926
+ 12927 51
= 12928 1
+ 51 12645
+ 12643 12930
+ 12661 216
+ 51 12670
= 12932 12933
* 17 11325
+ 12935 8
+ 12935 1
+ 5 12937
= 12936 12938
all 12939
spec 34 12643 2984
spec 12940 51 12941
spec 12934 12645 12942
+ 12645 51
+ 12643 12944
+ 12926 51
+ 12661 12946
= 12947 12670
= 12946 1
+ 12644 12652
+ 11295 216
= 12951 12687
spec 12679 51 12680
spec 12952 11319 12953
+ 12644 12890
+ 11295 12893
= 12956 12672
refl 12955
law 12958
subst 12957 12890 12652 12891 12959
+ 12926 1
+ 11295 12704
= 12961 12962
+ 11320 5
+ 12964 1
= 12965 12675
all 12966
spec 23 12644 2984
spec 12967 11319 12968
spec 12963 51 12969
subst 12949 12955 12950 12960 12970
subst 12949 12950 12930 12954 12971
refl 12945
law 12973
subst 12948 12944 12930 12972 12974
+ 12927 1
+ 12661 12961
= 12976 12977
+ 12935 5
+ 12979 1
= 12980 12936
all 12981
spec 23 12643 2984
spec 12982 12645 12983
spec 12978 51 12984
subst 12929 12945 12931 12975 12985
subst 12929 12931 12647 12943 12986
s 12646
= 1 12928
+ 12646 0
s 12990
+ 12927 0
s 12992
= 12993 193
add0 12646
law 12995
refl 12991
law 12997
subst 12994 12990 12646 12996 12998
addS 12646 0
law 13000
subst 12929 12991 12988 12999 13001
refl 12925
law 13003
subst 12989 12925 12988 13002 13004
= 12639 193
= 12638 1
* 1 11319
+ 13008 5
+ 1 13009
* 17 13010
* 5 11297
+ 13012 17
+ 5 13013
* 112 13014
= 13015 1
* 17 13009
+ 70 13017
* 112 13013
+ 148 13019
= 13020 1
+ 12644 13017
+ 11295 13019
= 13023 12672
= 13019 1
* 17 13008
+ 13026 69
* 112 13012
+ 13028 1579
= 13029 1
+ 12643 69
+ 12661 1579
= 13032 12670
refl 13031
law 13034
subst 13033 69 11319 12913 13035
+ 1 1579
= 13029 13037
= 13028 1
* 17 11319
* 1 13040
* 5 12011
= 13042 59
= 12011 1
* 11319 17
spec 12778 17 12779
* 69 17
= 12017 11811
refl 13047
law 13049
subst 13048 69 11319 12913 13050
= 1 12017
* 1579 1
* 112 70
= 13053 13054
spec 11555 5 11556
spec 13055 17 13056
subst 13052 13047 13040 13057 13050
subst 13044 13047 13045 13051 13058
subst 13044 13045 12642 13046 13059
refl 13041
law 13061
subst 13043 13040 12642 13060 13062
* 12644 11319
spec 12756 11319 12757
* 70 11319
* 148 11297
= 13067 11298
refl 13066
law 13069
subst 13068 70 12644 12764 13070
= 1 13067
spec 12739 11319 12769
subst 13072 13066 13026 13073 13070
subst 13039 13066 13064 13071 13074
subst 13039 13064 13041 13065 13075
subst 13039 13041 12643 13063 13076
refl 13027
law 13078
subst 13038 13026 12643 13077 13079
subst 13030 13031 12659 13036 13080
+ 13012 1
* 112 13082
+ 13028 1485
= 13083 13084
spec 11522 13008 11523
spec 13085 5 13086
subst 13025 13027 12659 13081 13087
refl 13022
law 13089
subst 13024 13017 12659 13088 13090
+ 1 13019
= 13020 13092
refl 13018
law 13094
subst 13093 70 12644 12764 13095
subst 13021 13022 12665 13091 13096
spec 11522 1 11523
spec 10676 13009 13098
subst 13016 13018 12665 13097 13099
subst 13016 12665 12646 12682 13100
= 12638 1485
= 12637 1
+ 13009 1
+ 13013 5
= 13105 1
+ 13008 13
+ 13012 8
+ 5 13082
= 13108 13109
* 17 11322
+ 13111 8
+ 13111 1
+ 5 13113
= 13112 13114
all 13115
spec 34 13008 2984
spec 13116 1 13117
spec 13110 5 13118
+ 13008 8
+ 13012 18
= 13121 13082
refl 13120
law 13123
subst 13122 8 13 10872 13124
+ 13013 1
+ 13012 25
= 13126 13127
+ 13111 5
+ 13129 1
= 13130 13112
all 13131
spec 23 13008 2984
spec 13132 5 13133
spec 13128 1 13134
subst 13106 13120 13107 13125 13135
subst 13106 13107 13010 13119 13136
= 12637 13
= 12636 1
* 5 12653
* 17 12656
= 13141 1
+ 5 13008
spec 9980 13008 9981
* 5 12644
+ 6139 13145
* 17 11295
+ 10663 13147
= 13148 1
+ 5 13145
+ 17 13147
= 13151 25
= 13147 1
* 64 17
spec 11625 17 11626
* 59 17
* 69 112
= 13157 11811
refl 13156
law 13159
subst 13158 59 64 12732 13160
= 1 13157
spec 84 17 12742
subst 13162 13156 13145 13163 13160
subst 13153 13156 13154 13161 13164
subst 13153 13154 13008 13155 13165
refl 13150
law 13167
subst 13152 13145 13008 13166 13168
+ 1 13147
= 13148 13170
refl 13146
law 13172
subst 13171 6139 5 10686 13173
subst 13149 13150 13143 13169 13174
spec 10693 12644 10694
subst 13142 13146 13143 13175 13176
subst 13142 13143 13009 13144 13177
= 12636 70
refl 1633
law 13180
subst 13179 1632 12653 12883 13181
subst 13139 13140 13009 13178 13182
refl 1634
law 13184
subst 13138 1633 13009 13183 13185
subst 13103 13104 13010 13137 13186
refl 1635
law 13188
subst 13102 1634 13010 13187 13189
subst 13007 13011 12646 13101 13190
refl 1636
law 13192
subst 13006 1635 12646 13191 13193
subst 12640 12988 12925 13005 13194
subst 12640 12925 12647 12987 13195
subst 12640 12647 1638 12924 13196
gen 13197
gen 13198
gen 13199
mp 1642 12634 13200
intro 13201
* 7223 5
* 1070 1
s 13204
= 13203 13205
imp 13206 89
all 13207
imp 13208 89
imp 13209 89
all 13210
imp 13211 89
= 58 251
imp 13213 89
all 13214
spec 8661 193 2984
spec 1467 1 2984
mp 1467 13216 13217
imp 1845 186
imp 8512 13219
spec 12296 17 12297
spec 13220 112 13221
+ 193 5
= 13223 17
spec 1651 5 2984
+ 6 17
= 13226 1
+ 51 13
+ 168 5
= 1 13229
= 13229 1
+ 51 17
+ 13232 5
= 13233 1
+ 51 18
= 13235 216
refl 4013
law 13237
subst 13236 8 13 10872 13238
+ 13232 1
+ 51 25
= 13240 13241
spec 4015 5 4016
spec 13242 1 13243
subst 13234 4013 13228 13239 13244
= 13229 13
= 168 1
+ 5 51
spec 9980 51 9981
+ 17 51
= 1 13250
= 13250 1
s 5691
s 5693
= 13254 193
refl 13253
law 13256
subst 13255 5691 5 6134 13257
addS 5 0
law 13259
subst 13252 13253 6 13258 13260
refl 13248
law 13262
subst 13251 13248 6 13261 13263
subst 13247 13248 4011 13249 13264
refl 7
law 13266
subst 13246 6 4011 13265 13267
subst 13231 4012 13228 13245 13268
subst 13230 7 13228 13269 13267
+ 216 5
spec 4015 1 4016
spec 4014 5 13272
= 13226 42
= 6 1
spec 15 1 2984
spec 14 51 13276
= 1 13248
= 13248 1
+ 1 0
s 13280
= 13253 193
add0 1
law 13283
refl 13281
law 13285
subst 13282 13280 1 13284 13286
addS 1 0
law 13288
subst 13279 13281 193 13287 13289
refl 4123
law 13291
subst 13278 4123 193 13290 13292
subst 13275 4123 216 13277 13293
refl 13223
law 13295
subst 13274 193 216 13294 13296
subst 13227 13271 13228 13273 13297
subst 13227 13228 7 13270 13298
subst 13227 7 17 2984 13299
mp 13224 13225 13300
intro 13301
mp 1653 13222 13302
mp 1198 13303 2984
mp 10002 13218 13304
* 8815 5
s 12557
= 13306 13307
imp 13308 89
all 13309
imp 13310 89
imp 13311 89
all 13312
imp 13313 89
* 7223 1
* 7222 7222
* 7222 13316
s 13317
= 13315 13318
imp 13319 89
all 13320
= 216 7222
imp 13322 89
all 13323
imp 13324 89
spec 1577 1610 2984
= 216 1778
imp 13327 89
all 13328
imp 13329 89
imp 1476 13330
imp 10176 13331
spec 1483 168 2984
spec 13332 251 13333
mp 10172 13334 10207
mp 8708 13335 2984
mp 13325 13326 13336
* 252 302
s 13338
* 13339 5
s 12542
= 13340 13341
imp 13342 89
all 13343
imp 13344 89
imp 13345 89
all 13346
imp 13347 89
* 234 17
* 234 8814
* 13349 13350
+ 13351 5
* 8815 13352
= 13353 13307
imp 13354 89
all 13355
imp 13356 89
* 232 7222
* 7237 13358
+ 13359 1
spec 13346 13360 2984
* 7223 13360
* 1070 13359
s 13363
= 13362 13364
spec 13355 13359 2984
= 13353 1
* 7223 13359
+ 13368 13315
* 8815 13351
+ 13370 13306
= 13371 1
+ 13368 13318
* 8814 8814
* 8814 13374
s 13375
+ 13370 13376
= 13377 1
* 1727 13359
s 13379
+ 13368 13380
* 7785 13351
s 13382
+ 13370 13383
= 13384 1
+ 7223 1727
* 13386 13359
s 13387
+ 8815 7785
* 13389 13351
s 13390
* 1 13351
s 13392
= 13391 13393
= 1 7886
= 7886 1
+ 232 168
* 13397 436
s 13398
+ 234 232
* 13400 564
s 13401
= 13402 1
+ 7222 1727
s 13404
= 1 13389
+ 8815 1
+ 8814 1
s 13408
= 13407 13409
spec 11 7222 2984
spec 13410 1727 13411
refl 13386
law 13413
subst 13406 13386 13405 13412 13414
= 13402 193
* 13400 1
+ 1781 1534
= 13417 13418
+ 252 5
* 13420 1
+ 9420 59
= 13421 13422
all 13423
spec 80 232 2984
spec 13424 168 13425
spec 13419 436 13426
refl 13399
law 13428
subst 13416 13398 13404 13427 13429
subst 13403 13405 13386 13415 13430
* 1 564
s 13432
= 7886 13433
+ 232 17
s 13435
= 1 13400
addS 232 17
law 13438
refl 13397
law 13440
subst 13437 13397 13436 13439 13441
= 252 193
+ 234 112
= 1 13444
refl 13435
law 13446
subst 13445 13435 127 2984 13447
refl 234
law 13449
subst 13443 127 13435 13448 13450
subst 10836 13436 13397 13442 13451
refl 1070
law 13453
subst 13434 234 13397 13452 13454
subst 13396 13399 13386 13431 13455
subst 13395 1070 13386 13456 13454
refl 13388
law 13458
subst 13394 13386 1070 13457 13459
+ 13368 13379
s 13461
+ 13370 13382
s 13463
= 13464 193
= 1 13390
* 13389 1
* 8815 1
* 7785 1
+ 13468 13469
= 13467 13470
+ 13339 5
* 13472 1
* 13339 1
+ 13474 59
= 13473 13475
all 13476
spec 80 7223 2984
spec 13477 1727 13478
spec 13471 13359 13479
refl 13387
law 13481
subst 13466 13387 13461 13480 13482
refl 13462
law 13484
subst 13465 13461 13387 13483 13485
addS 13368 13379
law 13487
subst 13385 13462 13388 13486 13488
subst 13385 13388 13364 13460 13489
+ 13370 193
= 13377 13491
= 1 13382
= 13382 1
* 168 7237
* 436 13358
* 13495 13496
* 564 13350
* 1 13498
= 13499 13375
* 232 13349
= 1 13501
= 13501 1
* 232 340
* 234 6946
= 13505 1781
refl 13504
law 13507
subst 13506 340 436 2984 13508
+ 13012 11295
+ 11319 13510
+ 5 13511
= 1 13505
= 13505 1
+ 5 11319
* 4952 13515
* 5361 11302
= 13517 1
+ 13515 13510
+ 11302 1
+ 17 12704
= 13520 13521
spec 10567 11319 10568
spec 13522 13510 13523
* 51 13515
* 112 13515
+ 13525 13526
* 51 11302
* 127 11302
+ 13528 13529
= 13530 1
+ 13515 13526
+ 11302 13529
= 13533 13520
= 13529 1
+ 11295 13012
+ 1 11320
= 12676 13537
spec 15 11295 2984
spec 13538 13012 13539
* 112 11319
+ 148 13541
* 127 11297
+ 146 13543
= 13544 1
+ 11295 13541
+ 11320 13543
= 13547 12676
= 13543 1
* 5 1579
* 17 11290
= 13551 70
refl 13550
law 13553
subst 13552 1579 11297 11716 13554
* 11295 17
* 11320 1
* 17 11167
= 13557 13558
spec 12740 112 12741
spec 13559 17 13560
* 148 17
* 146 112
= 13563 11811
refl 13562
law 13565
subst 13564 148 11295 12052 13566
= 1 13563
* 146 1
* 127 70
= 13569 13570
spec 12027 5 12028
spec 13571 17 13572
subst 13568 13562 13541 13573 13566
subst 13549 13562 13556 13567 13574
subst 13549 13556 13550 13561 13575
subst 13549 13550 13012 13555 13576
refl 13546
law 13578
subst 13548 13541 13012 13577 13579
+ 1 13543
= 13544 13581
refl 13542
law 13583
subst 13582 148 11295 12052 13584
subst 13545 13546 13536 13580 13585
* 127 25
+ 146 11167
= 13587 13588
* 251 8
+ 11169 10822
= 13590 13591
all 13592
spec 74 112 2984
spec 13593 5 13594
spec 13589 11319 13595
subst 13535 13542 13536 13586 13596
subst 13535 13536 13510 13540 13597
refl 13532
law 13599
subst 13534 13526 13510 13598 13600
+ 1 13529
= 13530 13602
= 13528 1
* 51 11319
+ 217 13605
+ 7121 12098
= 13607 1
+ 5 13605
+ 17 12098
= 13610 25
spec 56 11319 2984
refl 13609
law 13613
subst 13611 13605 11319 13612 13614
+ 1 12098
= 13607 13616
refl 13606
law 13618
subst 13617 217 5 12112 13619
subst 13608 13609 13515 13615 13620
spec 12119 11319 12125
subst 13604 13606 13515 13621 13622
refl 13527
law 13624
subst 13603 13525 13515 13623 13625
subst 13531 13532 13519 13601 13626
spec 12219 13515 12220
subst 13518 13527 13519 13627 13628
subst 13518 13519 13512 13524 13629
* 4952 340
* 5361 6946
= 13632 12217
= 6946 1
* 13232 5
* 4952 17
= 13636 1
+ 217 69
+ 7121 1579
= 13639 1
+ 5 69
+ 17 1579
= 13642 25
refl 13641
law 13644
subst 13643 69 11319 12913 13645
= 13639 13037
refl 13638
law 13648
subst 13647 217 5 12112 13649
subst 13640 13641 13515 13646 13650
= 12198 12201
spec 10828 17 10829
spec 13652 5 13653
subst 13637 13638 13515 13651 13654
= 6946 12644
= 232 1
spec 8323 51 8324
= 1 11671
= 11671 1
= 11675 193
add0 17
law 13662
refl 13254
law 13664
subst 13661 5693 17 13663 13665
addS 17 0
law 13667
subst 13660 13254 168 13666 13668
refl 13250
law 13670
subst 13659 13250 168 13669 13671
subst 13657 13250 13232 13658 13672
refl 340
law 13674
subst 13656 168 13232 13673 13675
subst 13634 13635 13515 13655 13676
refl 13631
law 13678
subst 13633 340 13515 13677 13679
* 1 6946
= 13505 13681
subst 13682 232 4952 11688 13508
subst 13514 13631 13516 13680 13683
subst 13514 13516 13512 13630 13684
subst 13513 13504 13512 13685 13508
+ 5 11295
* 13232 13687
+ 17 11320
* 4952 13689
= 13690 1
+ 11319 13012
+ 13687 13692
+ 11297 13111
+ 13689 13694
= 13695 1
+ 11295 13692
+ 5 13697
+ 11320 13694
+ 17 13699
= 13700 25
= 13699 1
+ 11319 13536
+ 11320 13111
+ 11297 13704
= 13705 12704
refl 13703
law 13707
subst 13706 13536 13510 13540 13708
+ 11320 12704
+ 11297 12676
= 13710 13711
+ 11435 8
+ 11435 1
+ 5 13714
= 13713 13715
all 13716
spec 34 11295 2984
spec 13717 11319 13718
spec 13712 13012 13719
subst 13702 13703 13511 13709 13720
refl 13698
law 13722
subst 13701 13697 13511 13721 13723
+ 13689 1
+ 17 12676
= 13725 13726
spec 10567 11295 10568
spec 13727 13692 13728
subst 13696 13698 13512 13724 13729
* 51 13687
* 17 13687
+ 13731 13732
* 51 13689
* 112 13689
+ 13734 13735
= 13736 1
+ 13687 13732
+ 13689 13735
= 13739 13725
= 13735 1
+ 69 13147
* 112 11320
+ 1579 13743
= 13744 1
+ 11319 13147
+ 11297 13743
= 13747 12704
= 13743 1
* 11319 112
spec 12778 112 12779
* 1579 127
= 13752 3768
refl 13157
law 13754
subst 13753 69 11319 12913 13755
= 1 13752
spec 13055 112 13056
subst 13757 13157 13147 13758 13755
subst 13749 13157 13750 13756 13759
subst 13749 13750 13012 13751 13760
refl 13746
law 13762
subst 13748 13147 13012 13761 13763
+ 1 13743
= 13744 13765
refl 13742
law 13767
subst 13766 69 11319 12913 13768
subst 13745 13746 13692 13764 13769
* 112 25
+ 1579 1485
= 13771 13772
spec 11522 5 11523
spec 13773 11295 13774
subst 13741 13742 13692 13770 13775
refl 13738
law 13777
subst 13740 13732 13692 13776 13778
+ 1 13735
= 13736 13780
= 13734 1
+ 217 12815
* 51 11320
+ 7121 13784
= 13785 1
+ 5 12815
+ 17 13784
= 13788 25
spec 56 11295 2984
refl 13787
law 13791
subst 13789 12815 11295 13790 13792
+ 1 13784
= 13785 13794
refl 13783
law 13796
subst 13795 217 5 12112 13797
subst 13786 13787 13687 13793 13798
spec 12119 11295 12125
subst 13782 13783 13687 13799 13800
refl 13733
law 13802
subst 13781 13731 13687 13801 13803
subst 13737 13738 13693 13779 13804
spec 13652 13687 13653
subst 13691 13733 13693 13805 13806
subst 13691 13693 13512 13730 13807
* 13232 7237
* 4952 13349
= 13810 12198
= 13349 1
* 4952 5
* 5361 17
= 13814 1
+ 217 148
+ 7121 146
= 13817 1
+ 5 148
+ 17 146
= 13820 25
refl 13819
law 13822
subst 13821 148 11295 12052 13823
+ 1 146
= 13817 13825
refl 13816
law 13827
subst 13826 217 5 12112 13828
subst 13818 13819 13687 13824 13829
spec 12219 5 12220
subst 13815 13816 13687 13830 13831
= 13349 12644
refl 7237
law 13834
subst 13833 232 4952 11688 13835
subst 13812 13813 13687 13832 13836
refl 13809
law 13838
subst 13811 7237 13687 13837 13839
* 1 13349
= 13501 13841
refl 13495
law 13843
subst 13842 168 13232 13673 13844
subst 13503 13809 13688 13840 13845
subst 13503 13688 13512 13808 13846
subst 13503 13512 13504 13686 13847
subst 13503 13504 7222 13509 13848
subst 13502 13495 7222 13849 13844
* 8814 1
= 13851 13375
= 1 13498
= 13498 1
* 436 232
* 13855 7222
* 564 234
* 13857 8814
* 1 8814
= 13858 13859
* 564 1
= 13861 13432
spec 66 436 2984
spec 13862 232 13863
refl 13856
law 13865
subst 13860 13855 7222 13864 13866
= 1 13858
* 13857 1
* 564 1781
= 13869 13870
* 302 5
* 13872 1
* 302 59
= 13873 13874
all 13875
spec 86 436 2984
spec 13876 232 13877
spec 13871 7222 13878
subst 13868 13856 13496 13879 13866
subst 13854 13856 13316 13867 13880
refl 13496
law 13882
subst 13853 13496 13316 13881 13883
refl 13317
law 13885
subst 13852 13316 13496 13884 13886
subst 13500 7222 13495 13850 13887
* 13349 1
* 7785 13889
* 13501 13861
= 13890 13891
* 7831 59
* 302 1
* 1778 13894
= 13893 13895
all 13896
* 9416 59
* 5702 70
= 13898 13899
all 13900
all 13901
spec 1585 168 2984
spec 13902 436 13903
spec 13897 7237 13904
spec 13892 13358 13905
subst 13494 13497 13317 13888 13906
refl 13379
law 13908
subst 13493 13379 13317 13907 13909
refl 13373
law 13911
subst 13492 13317 13379 13910 13912
subst 13378 13381 13364 13490 13913
+ 13370 1
= 13371 13915
refl 13369
law 13917
subst 13916 13315 13318 2984 13918
subst 13372 13373 13364 13914 13919
+ 13351 1
* 8815 13921
+ 13370 13468
= 13922 13923
* 13339 8
+ 13340 13474
= 13925 13926
all 13927
spec 74 7223 2984
spec 13928 13359 13929
spec 13924 1 13930
subst 13367 13369 13364 13920 13931
mp 13365 13366 13932
intro 13933
mp 13357 13361 13934
intro 13935
mp 13348 2984 13936
intro 13937
gen 13938
mp 13321 13337 13939
intro 13940
dne 13941
mp 13314 2984 13942
intro 13943
gen 13944
mp 13215 13305 13945
intro 13946
dne 13947
mp 13212 2984 13948
intro 13949
gen 13950
mp 1608 2984 13951
intro 13952
dne 13953
intro 13954
intro 13955
intro 13956
intro 13957
gen 13958
gen 13959
gen 13960
gen 13961
mp 1631 13202 13962
intro 13963
* 11290 69
= 13965 1
* 112 83
* 112 69
* 127 13968
= 13969 1
* 112 11624
* 146 148
= 1 13972
spec 13571 70 13572
refl 1581
law 13975
subst 13973 1581 13971 13974 13976
= 13969 11167
= 13968 1
* 17 148
= 1 13980
= 13980 1
= 13980 70
refl 11624
law 13984
subst 13983 70 12644 12764 13985
subst 13982 13145 13008 13166 13986
subst 13981 11624 13008 13987 13985
* 17 64
= 13541 1
* 1 69
= 13550 59
refl 13991
law 13993
subst 13992 69 11319 12913 13994
* 12644 5
spec 12756 5 12757
* 70 5
= 13562 12644
refl 13998
law 14000
subst 13999 70 12644 12764 14001
= 1 13562
spec 12739 5 12769
subst 14003 13998 13989 14004 14001
subst 13990 13998 13996 14002 14005
subst 13990 13996 13991 13997 14006
subst 13990 13991 13008 13995 14007
= 13968 1485
refl 83
law 14010
subst 14009 59 64 12732 14011
subst 13979 13989 13008 14008 14012
subst 13979 13008 11624 13988 14013
refl 13967
law 14015
subst 13978 83 11624 14014 14016
subst 13970 13971 1581 13977 14017
spec 12026 59 12029
subst 13966 13967 1581 14018 14019
gen 14020
gen 14021
gen 14022
gen 14023
mp 1586 13964 14024
intro 14025
spec 1568 1 2984
mp 1476 14027 2984
* 168 1
* 17 12641
s 14030
= 14029 14031
imp 14032 89
all 14033
imp 14034 89
s 59
* 6 14036
= 14037 1572
spec 14033 14036 2984
s 64
* 193 14040
* 1 1
* 1 14042
s 14043
= 14041 14044
subst 3022 5 193 2984 3689
* 6 5
s 14047
* 7463 14048
= 14049 1
+ 14042 14043
+ 14042 14051
+ 14042 14052
+ 1 14053
+ 1 14054
+ 1 14055
+ 51 14056
+ 51 14057
* 193 193
* 193 14059
s 14060
* 6 6
* 6 14062
s 14063
= 1 14064
= 14064 1
+ 14057 51
+ 1570 1571
+ 1570 14068
+ 1570 14069
+ 5 14070
+ 5 14071
+ 5 14072
+ 51 14073
+ 14074 51
= 14075 1
+ 14056 51
+ 51 14077
+ 14073 51
+ 51 14079
= 14080 216
= 14079 1
+ 51 14055
+ 1 14083
spec 12154 14055 12156
+ 14055 51
+ 1 14086
+ 14072 51
+ 5 14088
= 14089 8
= 14088 1
+ 51 14054
+ 1 14092
spec 12154 14054 12156
+ 14054 51
+ 1 14095
+ 14071 51
+ 5 14097
= 14098 8
= 14097 1
+ 51 14053
+ 1 14101
spec 12154 14053 12156
+ 14053 51
+ 1 14104
+ 14070 51
+ 5 14106
= 14107 8
= 14106 1
+ 51 14052
+ 14042 14110
+ 1570 216
+ 1570 1
+ 51 14113
= 14112 14114
+ 12641 8
+ 12641 1
+ 5 14117
= 14116 14118
all 14119
spec 34 14042 2984
spec 14120 51 14121
spec 14115 14052 14122
+ 14052 51
+ 14042 14124
+ 14069 51
+ 1570 14126
= 14127 14113
= 14126 1
+ 51 14051
+ 14042 14130
spec 14115 14051 14122
+ 14051 51
+ 14042 14133
+ 14068 51
+ 1570 14135
= 14136 14113
= 14135 1
+ 51 14043
+ 14042 14139
spec 14115 14043 14122
+ 14043 51
+ 14042 14142
+ 1571 51
+ 1570 14144
= 14145 14113
+ 1571 1
+ 1 1571
= 14147 14148
spec 15 14043 2984
spec 14149 51 14150
refl 14143
law 14152
subst 14146 14142 14139 14151 14153
+ 14068 1
+ 1570 14147
= 14155 14156
+ 12641 5
+ 14158 1
= 14159 14116
all 14160
spec 23 14042 2984
spec 14161 14043 14162
spec 14157 51 14163
subst 14138 14143 14140 14154 14164
subst 14138 14140 14130 14141 14165
refl 14134
law 14167
subst 14137 14133 14130 14166 14168
+ 14069 1
+ 1570 14155
= 14170 14171
spec 14161 14051 14162
spec 14172 51 14173
subst 14129 14134 14131 14169 14174
subst 14129 14131 14110 14132 14175
refl 14125
law 14177
subst 14128 14124 14110 14176 14178
+ 14070 1
+ 1570 14170
= 14180 14181
spec 14161 14052 14162
spec 14182 51 14183
subst 14109 14125 14111 14179 14184
subst 14109 14111 14101 14123 14185
refl 14105
law 14187
subst 14108 14104 14101 14186 14188
+ 14071 1
+ 5 14180
= 14190 14191
spec 22 14053 10610
spec 14192 51 14193
subst 14100 14105 14102 14189 14194
subst 14100 14102 14092 14103 14195
refl 14096
law 14197
subst 14099 14095 14092 14196 14198
+ 14072 1
+ 5 14190
= 14200 14201
spec 22 14054 10610
spec 14202 51 14203
subst 14091 14096 14093 14199 14204
subst 14091 14093 14083 14094 14205
refl 14087
law 14207
subst 14090 14086 14083 14206 14208
+ 14073 1
+ 5 14200
= 14210 14211
spec 22 14055 10610
spec 14212 51 14213
subst 14082 14087 14084 14209 14214
subst 14082 14084 14057 14085 14215
refl 14078
law 14217
subst 14081 14077 14057 14216 14218
+ 14074 1
+ 51 14210
= 14220 14221
spec 4015 14056 4016
spec 14222 51 14223
subst 14076 14078 14058 14219 14224
s 14057
= 1 14075
+ 14057 0
s 14228
+ 14074 0
s 14230
= 14231 193
add0 14057
law 14233
refl 14229
law 14235
subst 14232 14228 14057 14234 14236
addS 14057 0
law 14238
subst 14076 14229 14226 14237 14239
refl 14067
law 14241
subst 14227 14067 14226 14240 14242
= 14064 193
= 14063 1
+ 1 14042
+ 1 14246
+ 51 14247
* 216 14248
+ 5 1570
+ 5 14250
+ 51 14251
* 4011 14252
= 14253 1
+ 1 14052
+ 14248 14255
+ 5 14069
+ 14252 14257
= 14258 1
+ 14247 14255
+ 51 14260
+ 14251 14257
+ 51 14262
= 14263 216
= 14262 1
+ 14246 14255
+ 1 14266
+ 14250 14257
+ 5 14268
= 14269 8
= 14268 1
+ 14042 14255
+ 1 14272
+ 1570 14257
+ 5 14274
= 14275 8
+ 1570 8
+ 5 14113
= 14277 14278
spec 14120 1 14121
spec 14279 14052 14280
refl 14273
law 14282
subst 14276 14272 14054 14281 14283
+ 14250 1
= 14285 14278
spec 22 14042 10610
spec 14286 14255 14287
subst 14271 14273 14055 14284 14288
refl 14267
law 14290
subst 14270 14266 14055 14289 14291
+ 14251 1
+ 5 14285
= 14293 14294
spec 22 14246 10610
spec 14295 14255 14296
subst 14265 14267 14056 14292 14297
refl 14261
law 14299
subst 14264 14260 14056 14298 14300
+ 14252 1
+ 51 14293
= 14302 14303
spec 4015 14247 4016
spec 14304 14255 14305
subst 14259 14261 14057 14301 14306
* 51 14248
* 1 14248
+ 14308 14309
* 51 14252
* 5 14252
+ 14311 14312
= 14313 1
+ 14248 14309
+ 14252 14312
= 14316 14302
= 14312 1
* 1 14247
+ 52 14319
* 5 14251
+ 6139 14321
= 14322 1
+ 1 14319
+ 5 14321
= 14325 8
= 14321 1
* 1 14246
+ 14042 14328
* 5 14250
+ 1570 14330
= 14331 14113
* 5 8
+ 1570 59
= 14333 14334
spec 73 1 10714
spec 14335 14042 14336
refl 14329
law 14338
subst 14332 14328 14051 14337 14339
spec 14335 14246 14336
subst 14327 14329 14052 14340 14341
refl 14324
law 14343
subst 14326 14319 14052 14342 14344
+ 1 14321
= 14322 14346
refl 14320
law 14348
subst 14347 52 1 6142 14349
subst 14323 14324 14255 14345 14350
spec 10728 14247 10729
subst 14318 14320 14255 14351 14352
refl 14315
law 14354
subst 14317 14309 14255 14353 14355
+ 1 14312
= 14313 14357
= 14311 1
* 51 14247
+ 12812 14360
* 51 14251
+ 12812 14362
= 14363 1
+ 51 14360
+ 51 14362
= 14366 216
= 14362 1
* 51 14246
+ 55 14369
* 51 14250
+ 217 14371
= 14372 1
+ 1 14369
+ 5 14371
= 14375 8
= 14371 1
* 51 14042
+ 55 14378
* 51 1570
+ 217 14380
= 14381 1
+ 1 14378
+ 5 14380
= 14384 8
spec 56 14042 2984
refl 14383
law 14387
subst 14385 14378 14042 14386 14388
+ 1 14380
= 14381 14390
refl 14379
law 14392
subst 14391 55 1 6450 14393
subst 14382 14383 14246 14389 14394
spec 12123 1 12124
spec 12122 14042 14396
subst 14377 14379 14246 14395 14397
refl 14374
law 14399
subst 14376 14369 14246 14398 14400
+ 1 14371
= 14372 14402
refl 14370
law 14404
subst 14403 55 1 6450 14405
subst 14373 14374 14247 14401 14406
spec 12122 14246 14396
subst 14368 14370 14247 14407 14408
refl 14365
law 14410
subst 14367 14360 14247 14409 14411
+ 1 14362
= 14363 14413
refl 14361
law 14415
subst 14414 12812 51 12827 14416
subst 14364 14365 14248 14412 14417
spec 12834 14247 12835
subst 14359 14361 14248 14418 14419
refl 14310
law 14421
subst 14358 14308 14248 14420 14422
subst 14314 14315 14256 14356 14423
spec 10828 1 10829
spec 10827 14248 14425
subst 14254 14310 14256 14424 14426
subst 14254 14256 14057 14307 14427
* 216 14059
* 4011 14062
= 14430 10825
= 14062 1
* 216 216
* 4011 4011
= 14434 1
+ 216 14246
spec 4014 14246 13272
* 1 216
+ 12832 14438
* 51 4011
* 5 4011
+ 14440 14441
= 14442 1
+ 216 14438
+ 4011 14441
= 14445 4012
= 14441 1
+ 52 14042
+ 6139 1570
+ 1 1570
= 14449 14450
refl 14448
law 14452
subst 14451 52 1 6142 14453
spec 10728 1 10729
subst 14447 14448 14246 14454 14455
refl 14444
law 14457
subst 14446 14438 14246 14456 14458
+ 1 14441
= 14442 14460
= 14440 1
+ 12812 217
= 14463 1
+ 51 55
+ 51 217
= 14466 216
refl 14465
law 14468
subst 14467 55 1 6450 14469
+ 1 217
= 14463 14471
refl 12833
law 14473
subst 14472 12812 51 12827 14474
subst 14464 14465 216 14470 14475
spec 12834 1 12835
subst 14462 12833 216 14476 14477
refl 14439
law 14479
subst 14461 12832 216 14478 14480
subst 14443 14444 14436 14459 14481
spec 10827 216 14425
subst 14435 14439 14436 14482 14483
subst 14435 14436 14248 14437 14484
* 216 193
* 4011 6
= 14487 10825
refl 14486
law 14489
subst 14488 193 216 13294 14490
* 1 6
= 14062 14492
refl 14059
law 14494
subst 14493 193 216 13294 14495
subst 14432 14486 14433 14491 14496
subst 14432 14433 14248 14485 14497
refl 14429
law 14499
subst 14431 14059 14248 14498 14500
* 1 14062
= 14063 14502
refl 14060
law 14504
subst 14503 193 216 13294 14505
subst 14245 14429 14249 14501 14506
subst 14245 14249 14057 14428 14507
refl 14061
law 14509
subst 14244 14060 14057 14508 14510
subst 14066 14226 14067 14243 14511
subst 14066 14067 14058 14225 14512
subst 14065 14061 14058 14513 14510
+ 51 14246
* 4009 14515
+ 51 4011
+ 51 14250
* 14517 14518
= 14519 1
+ 1 14255
+ 51 14521
+ 14515 14522
+ 5 14257
+ 51 14524
+ 14518 14525
= 14526 1
+ 14246 14522
+ 51 14528
+ 14250 14525
+ 51 14530
= 14531 216
= 14530 1
+ 14042 14522
+ 1 14534
+ 1570 14525
+ 5 14536
= 14537 8
= 14536 1
+ 14042 14521
+ 51 14540
+ 1570 14524
+ 51 14542
= 14543 216
= 14542 1
spec 14279 14255 14280
subst 14545 14273 14055 14284 14546
refl 14541
law 14548
subst 14544 14540 14055 14547 14549
spec 14115 14521 14122
subst 14539 14541 14083 14550 14551
refl 14535
law 14553
subst 14538 14534 14083 14552 14554
spec 14286 14522 14287
subst 14533 14535 14084 14555 14556
subst 14533 14084 14057 14085 14557
refl 14529
law 14559
subst 14532 14528 14057 14558 14560
+ 14518 1
+ 51 14285
= 14562 14563
spec 4015 14246 4016
spec 14564 14522 14565
subst 14527 14529 14058 14561 14566
* 51 14515
* 216 14515
+ 14568 14569
* 51 14518
* 4011 14518
+ 14571 14572
= 14573 1
+ 14515 14569
+ 14518 14572
= 14576 14562
= 14572 1
+ 1 14051
+ 14515 14579
+ 5 14068
+ 14518 14581
= 14582 1
+ 14246 14579
+ 51 14584
+ 14250 14581
+ 51 14586
= 14587 216
= 14586 1
+ 14042 14579
+ 1 14590
+ 1570 14581
+ 5 14592
= 14593 8
spec 14279 14051 14280
refl 14591
law 14596
subst 14594 14590 14255 14595 14597
spec 14286 14579 14287
subst 14589 14591 14521 14598 14599
refl 14585
law 14601
subst 14588 14584 14521 14600 14602
spec 14564 14579 14565
subst 14583 14585 14522 14603 14604
* 1 14515
+ 14568 14606
* 5 14518
+ 14571 14608
= 14609 1
+ 14515 14606
+ 14518 14608
= 14612 14562
= 14608 1
+ 52 14328
+ 6139 14330
= 14616 1
+ 1 14328
+ 5 14330
= 14619 8
refl 14618
law 14621
subst 14620 14328 14051 14337 14622
+ 1 14330
= 14616 14624
refl 14615
law 14626
subst 14625 52 1 6142 14627
subst 14617 14618 14579 14623 14628
spec 10728 14246 10729
subst 14614 14615 14579 14629 14630
refl 14611
law 14632
subst 14613 14606 14579 14631 14633
+ 1 14608
= 14609 14635
= 14571 1
+ 12812 14369
+ 12812 14371
= 14639 1
+ 51 14369
+ 51 14371
= 14642 216
refl 14641
law 14644
subst 14643 14369 14246 14398 14645
= 14639 14402
refl 14638
law 14648
subst 14647 12812 51 12827 14649
subst 14640 14641 14515 14646 14650
spec 12834 14246 12835
subst 14637 14638 14515 14651 14652
refl 14607
law 14654
subst 14636 14568 14515 14653 14655
subst 14610 14611 14580 14634 14656
spec 10827 14515 14425
subst 14578 14607 14580 14657 14658
subst 14578 14580 14522 14605 14659
refl 14575
law 14661
subst 14577 14569 14522 14660 14662
+ 1 14572
= 14573 14664
refl 14570
law 14666
subst 14665 14568 14515 14653 14667
subst 14574 14575 14523 14663 14668
* 14517 1
+ 55 10825
= 14670 14671
spec 10828 216 10829
spec 14672 14515 14673
subst 14520 14570 14523 14669 14674
subst 14520 14523 14058 14567 14675
* 193 1
s 14677
* 4009 14678
* 14517 14048
= 14680 14670
= 14048 1
+ 14246 51
+ 14250 51
= 14684 1
+ 51 14042
+ 1 14686
spec 12154 14042 12156
+ 14042 51
+ 1 14689
+ 1570 51
+ 5 14691
= 14692 8
= 14113 14450
spec 15 14042 2984
spec 14694 51 14695
refl 14690
law 14697
subst 14693 14689 14686 14696 14698
spec 14286 51 14287
subst 14685 14690 14687 14699 14700
subst 14685 14687 14515 14688 14701
s 14246
= 1 14684
+ 14246 0
s 14705
+ 14250 0
s 14707
= 14708 193
add0 14246
law 14710
refl 14706
law 14712
subst 14709 14705 14246 14711 14713
addS 14246 0
law 14715
subst 14685 14706 14703 14714 14716
refl 14683
law 14718
subst 14704 14683 14703 14717 14719
= 14048 193
= 14047 1
* 216 1
* 4011 5
= 14724 1
+ 55 14042
+ 217 1570
= 14727 14450
refl 14726
law 14729
subst 14728 55 1 6450 14730
spec 10827 1 14425
subst 14725 14726 14246 14731 14732
= 14047 64
refl 14677
law 14735
subst 14734 193 216 13294 14736
subst 14722 14723 14246 14733 14737
refl 14678
law 14739
subst 14721 14677 14246 14738 14740
subst 14682 14703 14683 14720 14741
subst 14682 14683 14515 14702 14742
refl 14679
law 14744
subst 14681 14678 14515 14743 14745
* 1 14048
= 14049 14747
s 193
= 7463 1
+ 216 51
+ 4011 51
= 14752 1
+ 51 4123
+ 51 13248
= 14755 216
refl 14754
law 14757
subst 14756 4123 216 13277 14758
spec 4014 51 13272
subst 14753 14754 4009 14759 14760
s 216
= 1 14752
+ 216 0
s 14764
+ 4011 0
s 14766
= 14767 193
add0 216
law 14769
refl 14765
law 14771
subst 14768 14764 216 14770 14772
addS 216 0
law 14774
subst 14753 14765 14762 14773 14775
refl 14751
law 14777
subst 14763 14751 14762 14776 14778
= 7463 193
refl 14749
law 14781
subst 14780 193 216 13294 14782
subst 14750 14762 14751 14779 14783
subst 14750 14751 4009 14761 14784
* 14749 14678
refl 14786
law 14787
subst 14748 14749 4009 14785 14788
subst 14050 14679 14516 14746 14789
subst 14050 14516 14058 14676 14790
subst 14050 14058 14061 14514 14791
subst 14045 193 5 14046 14792
mp 14038 14039 14793
intro 14794
mp 14035 2984 14795
intro 14796
gen 14797
mp 196 14028 14798
intro 14799
dne 14800
intro 14801
gen 14802
mp 1578 14026 14803
intro 14804
spec 198 1 2984
= 0 1
imp 14807 89
imp 1476 14808
spec 189 0 2984
spec 14809 1 14810
mp 1476 14811 2984
subst 3693 1 0 2984 5558
mp 14807 14812 14813
intro 14814
mp 192 14806 14815
intro 14816
gen 14817
mp 1569 14805 14818
intro 14819
imp 1556 89
all 14821
= 9209 17
imp 14823 89
all 14824
imp 14825 89
imp 14826 89
imp 1826 14827
imp 14828 89
imp 14829 89
all 14830
imp 14831 89
* 193 5
spec 1546 14833 2984
spec 14832 17 14834
imp 1834 89
all 14836
imp 14837 89
spec 14836 1 2984
imp 9216 1834
* 1611 1
+ 14841 5
= 14842 436
imp 14843 89
all 14844
imp 14845 89
imp 14846 89
imp 6891 14847
imp 14848 89
imp 14849 6900
all 14850
= 1549 564
imp 14852 89
all 14853
imp 14854 89
imp 14855 89
imp 330 14856
imp 14857 89
= 564 332
imp 14859 89
all 14860
imp 14861 89
imp 14862 89
imp 330 14863
imp 14864 89
imp 14858 14865
all 14866
all 14867
spec 1560 112 2984
spec 14868 17 14869
spec 14851 5 14870
spec 14840 1 14871
mp 1556 14872 2984
mp 339 14839 14873
intro 14874
mp 14838 2984 14875
intro 14876
gen 14877
mp 14822 14835 14878
intro 14879
dne 14880
gen 14881
gen 14882
gen 14883
mp 1567 14820 14884
intro 14885
mp 1555 2984 9355
intro 14887
dne 14888
mp 330 2984 14889
mp 1553 2984 2984
intro 14891
intro 14892
mp 1555 2984 14893
intro 14894
dne 14895
spec 266 1 2984
= 251 1
= 1 9368
subst 14899 1549 127 2984 9379
subst 14898 1549 332 9380 14900
mp 333 14897 14901
intro 14902
mp 268 2984 14903
intro 14904
gen 14905
mp 1552 14896 14906
intro 14907
dne 14908
mp 336 14890 14909
intro 14910
intro 14911
gen 14912
gen 14913
gen 14914
gen 14915
mp 1561 14886 14916
intro 14917
= 1535 168
imp 14919 89
all 14920
imp 14921 89
imp 14922 89
imp 1533 14923
imp 14924 89
imp 14925 89
all 14926
imp 14927 89
imp 1545 14928
all 14929
= 7 168
imp 14931 89
all 14932
imp 14933 89
+ 14029 5
= 14935 0
imp 14936 89
all 14937
imp 14938 89
imp 14939 89
imp 14934 14940
imp 14941 89
imp 14942 89
all 14943
imp 14944 89
ind 1545
+ 58 0
= 14947 0
imp 14948 89
all 14949
imp 14950 89
imp 14951 89
imp 1467 14952
imp 14953 89
spec 14943 0 2984
mp 1467 2984 13217
* 193 0
+ 14957 0
= 14958 0
spec 14949 0 2984
* 6 0
+ 14961 0
= 14962 1
mul0 193
law 14964
add0 14957
law 14966
subst 14963 14957 0 14965 14967
mp 14959 14960 14968
intro 14969
mp 14951 14956 14970
intro 14971
mp 14954 14955 14972
intro 14973
mp 14945 14946 14974
+ 1781 5
= 14976 232
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
imp 12319 14981
imp 14982 89
imp 14983 89
all 14984
imp 14985 89
mp 1539 2984 2984
intro 14987
intro 14988
mp 1541 2984 14989
intro 14990
dne 14991
+ 9420 5
= 14993 234
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
imp 256 14998
imp 14999 89
imp 15000 89
all 15001
imp 15002 89
= 6 232
imp 15004 89
= 7161 234
imp 15006 89
all 15007
imp 15008 89
+ 1781 168
= 15010 232
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 15009 15015
imp 15016 89
spec 15001 6 2984
imp 13247 89
= 7166 5
imp 15020 89
all 15021
imp 15022 89
imp 15019 15023
imp 7208 15024
spec 210 6 2984
spec 15025 232 15026
mp 8529 15027 2984
mp 15005 15028 2984
mp 15009 2984 15029
+ 1534 6
= 15031 168
spec 15012 1 2984
+ 1778 168
= 15034 1
s 1535
s 9402
= 15037 193
refl 15036
law 15039
subst 15038 1535 17 2984 15040
addS 1534 5
law 15042
subst 15035 15036 168 15041 15043
mp 15032 15033 15044
intro 15045
mp 15014 15030 15046
intro 15047
mp 15017 15018 15048
intro 15049
mp 15003 2984 15050
intro 15051
+ 1781 0
= 15053 232
imp 15054 89
all 15055
imp 15056 89
imp 15057 89
imp 10176 15058
imp 15059 89
spec 15001 0 2984
spec 1467 112 2984
mp 10176 2984 15062
* 232 193
+ 15064 0
= 15065 168
spec 15055 193 2984
+ 9848 0
= 15068 1
+ 1534 232
= 9689 1
+ 64 1
+ 64 168
= 15072 15073
= 1 234
= 1 168
refl 6
law 15077
subst 15076 6 232 2984 15078
refl 232
law 15080
subst 15075 232 6 15079 15081
+ 58 6
refl 15083
law 15084
subst 15074 6 232 15082 15085
subst 15071 15031 168 15044 15086
mulS 232 1
law 15088
add0 15064
law 15090
subst 15069 15064 15070 15089 15091
subst 15069 15070 168 15087 15092
mp 15066 15067 15093
intro 15094
mp 15057 15063 15095
intro 15096
mp 15060 15061 15097
intro 15098
mp 15003 2984 15099
intro 15100
mp 15005 15052 15101
intro 15102
dne 15103
mp 15003 2984 15104
intro 15105
gen 15106
mp 1538 14992 15107
intro 15108
dne 15109
intro 15110
mp 1541 2984 9578
intro 15112
dne 15113
mp 1533 15111 15114
mp 14986 2984 15115
intro 15116
gen 15117
mp 1544 2984 15118
intro 15119
dne 15120
intro 15121
gen 15122
mp 14930 14975 15123
gen 15124
mp 1547 14918 15125
intro 15126
= 8 232
imp 15128 89
all 15129
imp 15130 89
imp 15131 1515
imp 1476 15132
all 15133
imp 15134 1519
imp 15135 89
imp 15136 89
imp 1476 15137
imp 15138 89
imp 15139 89
all 15140
imp 15141 89
imp 1527 15142
all 15143
imp 1365 89
all 15145
imp 15146 89
imp 15147 1515
imp 1476 15148
all 15149
imp 15150 200
imp 15151 89
imp 15152 89
imp 1476 15153
imp 15154 89
imp 15155 89
all 15156
imp 15157 89
ind 1527
= 59 168
imp 15160 89
all 15161
imp 15162 89
imp 15147 15163
imp 1476 15164
all 15165
imp 102 89
imp 15166 15167
imp 15168 89
imp 15169 89
imp 1467 15170
imp 15171 89
spec 15156 193 2984
imp 5359 89
all 15174
imp 15175 89
spec 181 0 2984
imp 108 1476
imp 1472 15178
all 15179
spec 125 51 2984
spec 15180 1 15181
spec 15179 0 15182
mp 1476 15183 2984
mp 15147 15184 2984
mp 15176 15177 15185
intro 15186
dne 15187
intro 15188
intro 15189
gen 15190
mp 15166 2984 15191
mp 102 15192 9191
intro 15193
mp 15169 14956 15194
intro 15195
mp 15172 15173 15196
intro 15197
mp 15158 15159 15198
= 8 234
imp 15200 89
all 15201
imp 15202 89
imp 15203 1515
imp 1476 15204
all 15205
imp 1845 89
imp 15206 15207
imp 15208 89
imp 15209 89
imp 1476 15210
imp 15211 89
imp 15212 89
all 15213
imp 15214 89
* 5 168
= 216 15216
imp 15217 89
all 15218
imp 15219 89
* 17 232
= 59 15221
imp 15222 89
all 15223
imp 15224 89
imp 15131 15225
imp 1476 15226
all 15227
= 113 15216
imp 15229 89
all 15230
imp 15231 89
imp 15232 89
imp 15228 15233
imp 15234 89
imp 15235 89
imp 15220 15236
imp 15237 89
spec 15213 14492 2984
= 216 168
imp 15240 89
all 15241
imp 15242 89
spec 1483 1 2984
spec 1482 6 15244
mp 1476 15245 2984
spec 1467 5 2984
mp 15243 15246 15247
mp 15220 2984 15248
imp 15076 89
= 70 112
imp 15251 89
all 15252
imp 15253 89
= 70 148
imp 15255 89
all 15256
imp 15257 89
imp 15254 15258
spec 1496 1 2984
spec 1495 5 15260
spec 15259 168 15261
imp 1594 1646
imp 1476 15263
spec 15264 1 2984
mp 1476 15265 2984
spec 1498 17 12525
spec 209 168 9954
mp 15131 15268 2984
mp 15250 15269 2984
mp 1533 15267 15270
mp 1511 15266 15271
mp 1515 15262 15272
mp 15225 2984 15273
intro 15274
= 64 15216
spec 15223 5 2984
= 12644 15221
subst 3693 1 168 2984 5558
* 1 232
= 1534 15280
spec 66 168 2984
spec 15281 5 15282
subst 15278 168 1 15279 15283
mp 15276 15277 15284
intro 15285
mp 15225 2984 15286
intro 15287
mp 15250 15275 15288
intro 15289
dne 15290
intro 15291
intro 15292
gen 15293
mp 15228 2984 15294
= 8 15216
imp 15296 89
all 15297
imp 15298 89
spec 8315 1 8316
spec 10121 14492 15300
mp 121 15301 2984
spec 1506 1 2984
spec 1505 6 15303
mp 15243 15304 15247
mp 15299 15302 15305
mp 15232 15295 15306
intro 15307
mp 15235 15249 15308
intro 15309
mp 15238 15239 15310
intro 15311
intro 15312
mp 121 2984 2984
intro 15314
intro 15315
mp 1520 2984 15316
intro 15317
dne 15318
mp 121 15313 15319
intro 15320
mp 1518 2984 2984
intro 15322
intro 15323
mp 1520 2984 15324
intro 15325
dne 15326
mp 1518 15321 15327
intro 15328
mp 1521 2984 2984
intro 15330
intro 15331
mp 1523 2984 15332
intro 15333
dne 15334
mp 1521 15329 15335
intro 15336
mp 1523 2984 8490
intro 15338
dne 15339
mp 1476 15337 15340
intro 15341
mp 1524 15342 2984
mp 15215 2984 15343
intro 15344
gen 15345
mp 1526 2984 15346
intro 15347
dne 15348
intro 15349
gen 15350
mp 15144 15199 15351
gen 15352
mp 1529 15127 15353
intro 15354
+ 10663 1
= 15356 69
imp 15357 89
all 15358
imp 15359 89
= 25 10663
imp 15361 89
all 15362
imp 15363 89
= 113 11508
imp 15365 89
all 15366
imp 15367 89
+ 11508 1
= 15369 5
imp 15370 89
all 15371
imp 15372 89
imp 15373 121
imp 15368 15374
spec 10122 6139 10123
spec 15375 59 15376
= 5 6139
spec 9961 6139 9962
= 1 10663
refl 6139
law 15381
subst 15380 6139 5 10686 15382
mp 15378 15379 15383
mp 15364 15377 15384
= 15369 148
imp 15386 89
all 15387
imp 15388 89
imp 1476 15389
imp 5762 15390
= 147 11519
imp 15392 89
all 15393
imp 15394 89
imp 108 15395
imp 5839 15396
all 15397
= 297 112
imp 15399 89
all 15400
imp 15401 89
* 251 17
+ 15403 1
= 15404 148
imp 15405 89
all 15406
imp 15407 89
imp 108 15408
imp 15402 15409
all 15410
all 15411
spec 157 5 2984
spec 15412 5 15413
spec 15398 51 15414
spec 15391 1 15415
mp 5639 15416 8523
mp 1476 15417 2984
mp 15360 15385 15418
intro 15419
gen 15420
gen 15421
mp 1507 15355 15422
intro 15423
+ 13250 1
= 15425 13248
imp 15426 89
all 15427
imp 15428 89
= 11387 18
imp 15430 89
all 15431
imp 15432 89
imp 15433 10119
all 15434
spec 166 5 2984
spec 15435 1 15436
spec 164 51 15437
= 169 13248
imp 15439 89
all 15440
imp 15441 89
= 15425 168
imp 15443 89
all 15444
imp 15445 89
+ 11671 1
= 15447 232
imp 15448 89
all 15449
imp 15450 89
= 15447 5
imp 15452 89
all 15453
imp 15454 89
imp 7208 15455
imp 15451 15456
+ 10837 1
= 15458 17
imp 15459 89
all 15460
imp 15461 89
= 15458 5
imp 15463 89
all 15464
imp 15465 89
imp 108 15466
imp 15462 15467
all 15468
spec 125 13248 2984
spec 15469 6 15470
spec 15457 4123 15471
= 13248 6
imp 13252 15455
spec 110 13248 2984
spec 15474 6 15475
subst 15076 6 4011 13265 15078
subst 13252 4011 6 15477 13249
mp 15473 15476 15478
mp 15446 15472 15479
= 7 13248
imp 15481 89
all 15482
imp 15483 89
= 233 168
imp 15485 89
all 15486
imp 15487 89
imp 186 7208
imp 15488 15489
spec 8572 193 8573
spec 15490 4123 15491
mp 173 15492 2984
= 193 4123
imp 13275 186
spec 110 193 2984
spec 15495 4123 15496
subst 13278 4123 216 13277 13292
subst 13275 216 4123 15498 13294
mp 15494 15497 15499
mp 15484 15493 15500
mp 15442 15480 15501
mp 15429 15438 15502
intro 15503
gen 15504
gen 15505
mp 1500 15424 15506
intro 15507
= 11167 1579
imp 15509 89
all 15510
imp 15511 89
* 112 64
= 15513 69
spec 15510 64 2984
* 127 11319
= 15516 1
* 1485 5
* 11519 17
= 15519 12644
refl 15518
law 15521
subst 15520 1485 17 2984 15522
= 1 15519
spec 12027 1 12028
spec 11554 5 15525
subst 15524 15518 15513 15526 15522
subst 15517 15518 69 15523 15527
mp 15514 15515 15528
intro 15529
mp 15512 2984 15530
intro 15531
gen 15532
mp 1488 2984 15533
intro 15534
dne 15535
intro 15536
gen 15537
gen 15538
gen 15539
mp 1497 15508 15540
intro 15541
+ 12812 1
= 15543 69
imp 15544 89
all 15545
imp 15546 89
= 216 12812
imp 15548 89
all 15549
imp 15550 89
= 15543 5
imp 15552 89
all 15553
imp 15554 89
imp 15555 1476
imp 15551 15556
spec 15180 12812 15181
spec 15557 59 15558
= 51 12812
= 51 1
imp 15561 1476
spec 110 51 2984
spec 15562 12812 15563
= 1 12812
refl 12812
law 15566
subst 15565 12812 51 12827 15567
mp 15560 15564 15568
mp 15551 15559 15569
= 15543 148
imp 15571 89
all 15572
imp 15573 89
imp 1476 15574
imp 1708 15575
= 10187 11519
imp 15577 89
all 15578
imp 15579 89
imp 108 15580
imp 1590 15581
all 15582
spec 10202 5 10203
spec 15583 51 15584
spec 15576 1 15585
mp 1472 15586 2984
mp 1476 15587 2984
mp 15547 15570 15588
intro 15589
intro 15590
gen 15591
gen 15592
mp 1484 15542 15593
intro 15594
imp 97 1467
spec 175 0 2984
spec 15596 1 15597
mp 97 15598 12301
gen 15599
mp 1468 15595 15600
intro 15601
= 51 312
imp 15603 89
all 15604
imp 15605 89
imp 15606 89
imp 311 15607
imp 15608 89
= 51 332
imp 15610 89
all 15611
imp 15612 89
imp 15613 89
imp 330 15614
imp 15615 89
= 51 351
imp 15617 89
all 15618
imp 15619 89
imp 15620 89
imp 349 15621
imp 15622 89
imp 15616 15623
imp 1448 15624
all 15625
all 15626
imp 15609 89
imp 15627 15628
imp 15629 89
imp 15630 89
imp 15609 15631
imp 15632 89
imp 15633 89
all 15634
imp 15635 89
spec 1461 51 2984
s 12812
= 307 15638
imp 15639 89
all 15640
imp 15641 89
* 1 15638
+ 15643 51
= 51 15644
imp 15645 89
all 15646
imp 15647 89
imp 15648 89
imp 15642 15649
imp 15650 89
* 168 51
s 15652
= 7 15653
imp 15654 89
all 15655
imp 15656 89
* 1 15653
+ 15658 5
= 51 15659
imp 15660 89
all 15661
imp 15662 89
imp 15663 89
imp 15657 15664
imp 15665 89
* 343 51
s 15667
= 342 15668
imp 15669 89
all 15670
imp 15671 89
* 1 15668
+ 15673 340
= 51 15674
imp 15675 89
all 15676
imp 15677 89
imp 15678 89
imp 15672 15679
imp 15680 89
imp 15666 15681
imp 1448 15682
all 15683
all 15684
imp 15651 89
imp 15685 15686
imp 15687 89
imp 15688 89
imp 15651 15689
imp 15690 89
spec 15634 51 2984
+ 306 0
= 15693 15638
spec 15640 0 2984
= 15693 1
= 1 15638
= 15638 1
= 15638 193
refl 15638
law 15700
subst 15699 12812 51 12827 15701
subst 15698 306 3993 4106 15702
subst 15697 15638 3993 15703 15701
= 15693 13280
refl 15693
law 15706
subst 15705 306 3993 4106 15707
subst 15696 4076 3993 4080 15708
subst 15696 3993 15638 15704 15709
mp 15694 15695 15710
intro 15711
mp 15642 2984 15712
* 0 15638
+ 15714 51
= 51 15715
spec 15646 0 2984
= 1 15715
= 15715 1
+ 0 51
spec 3 51 2984
= 15715 4123
= 15714 1
* 0 3993
spec 49 3993 2984
= 15714 48
refl 15714
law 15727
subst 15726 15638 3993 15703 15728
subst 15723 15724 0 15725 15729
refl 15715
law 15731
subst 15722 15714 0 15730 15732
subst 15719 15720 51 15721 15733
subst 15718 15715 51 15734 15732
mp 15716 15717 15735
intro 15736
mp 15648 15713 15737
intro 15738
mp 15651 2984 15739
mp 15685 2984 8585
mp 15651 15741 15739
intro 15742
mp 15688 15740 15743
intro 15744
mp 15691 15692 15745
intro 15746
mp 15636 15637 15747
intro 15748
mp 1463 15602 15749
intro 15750
intro 2984
mp 1444 15751 15752
intro 15753
mp 1188 15754 15752
intro 15755
mp 1055 15756 15752
intro 15757
mp 844 15758 15752
intro 15759
spec 8572 1 8573
spec 12295 5 15761
spec 7444 1 7445
mp 108 15763 2984
mp 187 15764 2984
mp 186 15762 15765
mp 204 15766 2984
mp 5634 8559 15767
intro 15768
dne 15769
intro 15770
intro 15771
gen 15772
gen 15773
mp 215 15760 15774
intro 15775
mp 192 14806 2984
spec 1190 1 2984
+ 234 5
= 15779 1
= 1 133
refl 135
law 15782
subst 15781 135 17 2984 15783
subst 10478 17 135 15784 10485
= 15779 128
+ 51 8322
+ 112 193
+ 127 6
= 1 15789
= 15789 1
+ 112 216
+ 127 4011
= 15793 1
+ 51 113
+ 51 8138
= 15796 216
spec 11061 1 11062
refl 15795
law 15799
subst 15797 113 8322 15798 15800
+ 127 216
+ 51 128
= 15802 15803
spec 11073 51 11074
spec 15804 1 15805
subst 15794 15795 15787 15801 15806
= 15789 128
refl 15788
law 15809
subst 15808 193 216 13294 15810
subst 15791 15792 15787 15807 15811
subst 15790 15788 15787 15812 15810
+ 4952 1
+ 5361 5
= 15815 1
+ 5361 1
= 15817 15803
spec 4015 112 4016
spec 15818 1 15819
subst 15816 15795 15787 15801 15820
= 15779 13
refl 233
law 15823
subst 15822 232 4952 11688 15824
subst 15780 15814 15787 15821 15825
subst 15780 15787 15788 15813 15826
subst 15786 193 5 14046 15827
subst 15780 135 17 15785 15828
mp 12290 15778 15829
intro 15830
mp 1192 2984 15831
intro 15832
gen 15833
mp 196 15777 15834
intro 15835
dne 15836
mp 12293 2984 15837
intro 15838
= 112 113
= 1 5793
refl 5693
law 15842
subst 15841 5693 17 13663 15843
subst 15840 0 1 14813 15844
subst 3011 25 5 2984 15845
mp 37 2984 15846
intro 15847
dne 15848
mp 12293 2984 15849
intro 15850
mp 192 15839 15851
intro 15852
dne 15853
mp 12293 2984 15854
intro 15855
gen 15856
mp 107 2984 15857
intro 15858
dne 15859
intro 15860
intro 15861
gen 15862
gen 15863
mp 211 15776 15864
intro 15865
imp 186 89
= 8 168
imp 15868 89
all 15869
imp 15870 89
imp 15867 15871
all 15872
imp 206 15873
all 15874
imp 97 89
imp 15876 15147
all 15877
ind 206
mp 97 2984 12301
intro 15880
dne 15881
intro 15882
gen 15883
mp 15878 15879 15884
= 25 232
imp 15886 89
all 15887
imp 15888 89
spec 175 1 2984
spec 174 17 15890
imp 15207 1594
spec 15892 1 2984
= 400 6
imp 15894 89
all 15895
imp 15896 89
imp 1845 15897
spec 175 17 2984
spec 15898 1 15899
mp 121 15900 2984
subst 8569 193 5 14046 15901
mp 12293 2984 15902
intro 15903
mp 1519 15893 15904
mp 1511 15891 15905
subst 15203 193 5 14046 15906
mp 15889 2984 15907
intro 15908
gen 15909
mp 196 15777 15910
intro 15911
dne 15912
mp 15871 2984 15913
intro 15914
spec 97 6 2984
subst 15131 0 1 14813 15916
mp 15871 2984 15917
intro 15918
mp 192 15915 15919
intro 15920
dne 15921
intro 15922
gen 15923
intro 15924
gen 15925
mp 15875 15885 15926
mp 207 15866 15927
intro 15928
= 193 0
imp 15930 89
= 6 193
imp 15932 89
all 15933
imp 15934 89
imp 15931 15935
imp 198 15936
all 15937
= 0 0
imp 15939 89
= 0 193
imp 15941 89
all 15942
imp 15943 89
imp 15940 15944
ind 198
refl 0
law 15947
mp 15939 2984 15948
intro 15949
dne 15950
intro 15951
mp 15945 15946 15952
= 193 193
spec 15933 1 2984
refl 193
law 15956
mp 15954 15955 15957
intro 15958
intro 15959
intro 15960
gen 15961
mp 15938 15953 15962
mp 199 15929 15963
intro 15964
mp 186 15762 2984
spec 110 1 2984
spec 109 5 15967
subst 3022 5 1 2984 3689
mp 3693 15968 15969
mp 204 15966 15970
mp 5634 8559 15971
intro 15972
intro 15973
gen 15974
gen 15975
mp 190 15965 15976
intro 15977
nz 1
law 15979
+ 5 193
= 15981 5691
+ 1 6
= 15983 13280
= 6 0
imp 15984 15985
+ 1 168
= 15987 13
= 168 5
imp 15988 15989
all 15990
spec 46 193 2984
spec 15991 0 15992
spec 15986 5 15993
+ 17 6
= 15995 1
= 1 5693
refl 5691
law 15998
subst 15997 5691 5 6134 15999
subst 13231 5 5691 16000 2984
+ 17 4011
= 16002 1
+ 17 216
= 16004 13241
spec 10914 51 10915
spec 16005 1 16006
subst 16003 4013 13228 13239 16007
= 15995 25
refl 15981
law 16010
subst 16009 193 216 13294 16011
subst 15996 12153 13228 16008 16012
subst 15996 13228 7 13270 16013
subst 15996 7 5691 16001 16014
mp 15982 15994 16015
mp 15930 15980 16016
mp 89 2984 16017
intro 16018
gen 16019
mp 179 2984 16020
intro 16021
dne 16022
intro 16023
gen 16024
mp 182 15978 16025
intro 16026
spec 15486 1 2984
+ 232 5
= 16029 193
= 1 135
refl 25
law 16032
subst 16031 25 5 2984 16033
subst 3022 5 25 16034 3689
= 16029 1
+ 51 42
s 25
s 135
= 1 16039
= 16039 1
+ 42 51
+ 5 112
+ 16043 51
= 16044 1
+ 1 13232
spec 12154 17 12156
+ 1 13250
+ 5 11671
= 16049 8
refl 16048
law 16051
subst 16050 13250 13232 13658 16052
+ 16043 1
= 16054 10912
spec 22 17 10610
spec 16055 51 16056
subst 16045 16048 16046 16053 16057
subst 16045 16046 16037 16047 16058
s 42
= 1 16044
+ 42 0
s 16062
+ 16043 0
s 16064
= 16065 193
add0 42
law 16067
refl 16063
law 16069
subst 16066 16062 42 16068 16070
addS 42 0
law 16072
subst 16045 16063 16060 16071 16073
refl 16042
law 16075
subst 16061 16042 16060 16074 16076
= 16039 193
spec 8323 1 8324
refl 16038
law 16080
subst 16078 25 42 16079 16081
subst 16041 16060 16042 16077 16082
subst 16041 16042 16037 16059 16083
subst 16040 16038 16037 16084 16081
+ 4952 5
= 16086 1
+ 51 135
= 16088 216
refl 13241
law 16090
subst 16089 25 42 16079 16091
= 15814 15795
spec 4015 17 4016
spec 16093 1 16094
subst 16087 13241 16037 16092 16095
= 16029 13
refl 169
law 16098
subst 16097 168 13232 13673 16099
subst 16036 13240 16037 16096 16100
subst 16036 16037 16038 16085 16101
subst 16030 25 5 16035 16102
mp 170 16028 16103
intro 16104
mp 15488 2984 16105
intro 16106
gen 16107
mp 107 2984 16108
intro 16109
dne 16110
intro 16111
gen 16112
gen 16113
mp 176 16027 16114
intro 16115
spec 130 1 2984
+ 113 5
= 16118 18
= 11387 113
= 8138 112
imp 16120 16121
= 8007 8
= 8006 5
imp 16123 16124
all 16125
spec 40 113 2984
spec 16126 17 16127
spec 16122 5 16128
+ 8138 17
= 16130 1
+ 1 16043
+ 133 5
= 1 16133
= 16133 1
+ 17 127
+ 16136 5
= 16137 1
+ 5 8322
spec 32 112 10930
+ 17 8138
= 16141 25
refl 10912
law 16143
subst 16142 113 8322 15798 16144
+ 16136 1
+ 17 128
= 16146 16147
spec 10567 112 10568
spec 16148 1 16149
subst 16138 10912 16139 16145 16150
subst 16138 16139 16132 16140 16151
= 16133 13
spec 11061 5 11062
refl 159
law 16155
subst 16153 135 16043 16154 16156
subst 16135 16054 16132 16152 16157
subst 16134 159 16132 16158 16156
+ 8322 5
+ 5 127
+ 16161 17
= 16162 1
+ 1 135
+ 5 133
= 16165 8
refl 16164
law 16167
subst 16166 135 16043 16154 16168
+ 16161 1
= 16170 11082
spec 22 112 10610
spec 16171 5 16172
subst 16163 16164 16132 16169 16173
= 16130 42
refl 16118
law 16176
subst 16175 113 8322 15798 16177
subst 16131 16160 16132 16174 16178
subst 16131 16132 159 16159 16179
subst 16131 159 18 2984 16180
mp 16119 16129 16181
mp 114 16117 16182
intro 16183
mp 132 2984 16184
intro 16185
gen 16186
mp 162 2984 16187
intro 16188
dne 16189
intro 16190
gen 16191
gen 16192
gen 16193
mp 167 16116 16194
intro 16195
* 251 112
+ 16197 1
= 16198 146
imp 16199 89
all 16200
imp 16201 89
* 436 127
+ 16203 1
= 16204 16197
imp 16205 89
all 16206
imp 16207 89
+ 11295 11167
+ 16197 16209
= 16210 146
spec 16206 16209 2984
+ 11320 64
+ 16203 16213
= 16214 11811
= 1 10448
refl 1690
law 16217
subst 16216 1690 127 2984 16218
subst 9370 127 1690 16219 9372
* 10448 5
+ 11320 16221
+ 16203 16222
* 10448 1
= 16223 16224
= 1 8138
refl 113
law 16227
subst 16226 113 17 2984 16228
subst 10478 17 113 16229 10485
= 16223 1
+ 11295 11435
+ 10491 16232
+ 64 16233
* 1690 113
* 10448 8138
= 1 16236
= 16236 1
+ 5 251
* 16239 8322
+ 17 436
* 16241 16161
= 16242 1
+ 64 11295
+ 10491 11435
+ 16244 16245
+ 11319 11320
* 127 436
+ 10510 16248
+ 16247 16249
= 16250 1
+ 11295 16245
+ 64 16252
+ 11320 16249
+ 11319 16254
= 16255 11338
+ 11320 10537
+ 10510 12676
= 16257 16258
spec 13717 10491 13718
spec 16259 11435 16260
refl 16253
law 16262
subst 16256 16252 16233 16261 16263
+ 16247 1
+ 11319 12676
= 16265 16266
spec 11455 11295 11456
spec 16267 16245 16268
subst 16251 16253 16234 16264 16269
* 5 8322
* 251 8322
+ 16271 16272
* 17 16161
* 436 16161
+ 16274 16275
= 16276 1
+ 16244 16272
+ 16247 16275
= 16279 16265
= 16275 1
+ 10822 16197
+ 11141 16203
= 16283 1
+ 10491 16197
+ 10510 16203
= 16286 10537
spec 11148 112 11149
refl 16285
law 16289
subst 16287 16197 11435 16288 16290
+ 1 16203
= 16283 16292
refl 16282
law 16294
subst 16293 10822 10491 11150 16295
subst 16284 16285 16245 16291 16296
* 436 8
+ 11141 11147
= 16298 16299
* 564 8
* 564 5
+ 16302 13861
= 16301 16303
all 16304
spec 74 251 2984
spec 16305 1 16306
spec 16300 112 16307
subst 16281 16282 16245 16297 16308
refl 16278
law 16310
subst 16280 16272 16245 16309 16311
+ 1 16275
= 16276 16313
= 16274 1
+ 59 11295
+ 69 11320
= 16317 13537
refl 16316
law 16319
subst 16318 59 64 12732 16320
spec 10677 1 10678
spec 72 112 16322
subst 16315 16316 16244 16321 16323
refl 16273
law 16325
subst 16314 16271 16244 16324 16326
subst 16277 16278 16246 16312 16327
* 16241 1
+ 70 11147
= 16329 16330
* 135 1
+ 1485 59
= 16332 16333
all 16334
spec 80 5 2984
spec 16335 251 16336
spec 16331 8322 16337
subst 16243 16273 16246 16328 16338
subst 16243 16246 16234 16270 16339
* 16239 113
* 16241 8138
= 16342 16329
refl 16341
law 16344
subst 16343 113 8322 15798 16345
* 1 8138
= 16236 16347
spec 10770 5 10771
refl 16235
law 16350
subst 16348 1690 16239 16349 16351
subst 16238 16341 16240 16346 16352
subst 16238 16240 16234 16340 16353
subst 16237 16235 16234 16354 16351
+ 10491 11295
+ 64 16356
+ 11435 16357
+ 10510 11320
+ 11319 16359
+ 16248 16360
= 16361 1
+ 11435 16356
+ 64 16363
+ 16248 16359
+ 11319 16365
= 16366 11338
= 16365 1
+ 11435 11295
+ 10491 16369
+ 16248 11320
+ 10510 16371
= 16372 10537
+ 16248 1
+ 1 16248
= 16374 16375
spec 15 11435 2984
spec 16376 11295 16377
refl 16370
law 16379
subst 16373 16369 16232 16378 16380
+ 16248 10537
+ 10510 16374
= 16382 16383
* 251 564
+ 16385 8
+ 16385 1
+ 5 16387
= 16386 16388
all 16389
spec 34 11435 2984
spec 16390 10491 16391
spec 16384 11295 16392
subst 16368 16370 16233 16381 16393
refl 16364
law 16395
subst 16367 16363 16233 16394 16396
+ 16248 11338
+ 11319 16374
= 16398 16399
spec 16390 64 16391
spec 16400 16356 16401
subst 16362 16364 16234 16397 16402
* 1690 1
+ 11295 16404
+ 11435 16405
+ 16248 16222
= 16407 16374
= 16222 1
+ 64 10491
+ 11295 16410
+ 11319 10510
+ 11320 16412
= 16413 1
+ 11295 10491
+ 64 16415
+ 11320 10510
+ 11319 16417
= 16418 11338
spec 13538 10491 13539
refl 16416
law 16421
subst 16419 16415 16356 16420 16422
+ 11320 11338
= 16424 16266
spec 13717 64 13718
spec 16425 10491 16426
subst 16414 16416 16357 16423 16427
= 16222 12676
= 16221 1
* 16239 1
* 16241 5
= 16432 1
+ 59 10822
+ 69 11141
= 16435 1
+ 64 10822
+ 11319 11141
= 16438 11338
refl 16437
law 16440
subst 16439 10822 10491 11150 16441
= 16435 11154
refl 16434
law 16444
subst 16443 59 64 12732 16445
subst 16436 16437 16410 16442 16446
spec 16331 1 16337
subst 16433 16434 16410 16447 16448
= 16221 64
refl 16404
law 16451
subst 16450 1690 16239 16349 16452
subst 16430 16431 16410 16449 16453
refl 16405
law 16455
subst 16429 16404 16410 16454 16456
subst 16409 16411 16357 16428 16457
refl 16406
law 16459
subst 16408 16405 16357 16458 16460
+ 1 16222
= 16223 16462
+ 16197 16405
refl 16464
law 16465
subst 16463 16197 11435 16288 16466
subst 16231 16406 16358 16461 16467
subst 16231 16358 16234 16403 16468
subst 16231 16234 16235 16355 16469
subst 16225 113 17 16230 16470
subst 16215 1690 127 16220 16471
mp 16211 16212 16472
intro 16473
mp 16208 2984 16474
intro 16475
gen 16476
mp 116 2984 16477
intro 16478
dne 16479
mp 16202 2984 16480
intro 16481
gen 16482
mp 131 2984 16483
intro 16484
dne 16485
intro 16486
intro 16487
gen 16488
gen 16489
gen 16490
gen 16491
mp 158 16196 16492
intro 16493
+ 2021 1
= 16495 133
imp 16496 89
all 16497
imp 16498 89
+ 6625 1
= 16500 2021
imp 16501 89
all 16502
imp 16503 89
+ 2021 8
= 16505 133
spec 16502 8 2984
+ 6625 18
= 16508 8322
+ 10448 1
= 16508 16510
= 16508 1
+ 112 251
+ 5 16513
+ 1 16514
+ 1690 113
+ 10448 8138
= 1 16517
= 16517 1
+ 16239 8322
+ 16241 16161
= 16521 1
+ 1 16513
+ 5 16523
spec 32 16513 10930
+ 251 8322
+ 5 16526
+ 436 16161
+ 17 16528
= 16529 25
= 16528 1
+ 1 2021
+ 5 6625
= 16533 8
spec 10770 112 10771
refl 16532
law 16536
subst 16534 2021 16513 16535 16537
+ 436 8
+ 5 714
= 16539 16540
+ 564 8
+ 5 5985
= 16542 16543
all 16544
spec 34 251 2984
spec 16545 1 16546
spec 16541 112 16547
subst 16531 16532 16523 16538 16548
refl 16527
law 16550
subst 16530 16526 16523 16549 16551
+ 16241 1
+ 17 714
= 16553 16554
spec 10567 251 10568
spec 16555 8322 16556
subst 16522 16527 16524 16552 16557
subst 16522 16524 16515 16525 16558
+ 16239 113
+ 16241 8138
= 16561 16553
refl 16560
law 16563
subst 16562 113 8322 15798 16564
+ 1 8138
= 16517 16566
refl 16516
law 16568
subst 16567 1690 16239 16349 16569
subst 16519 16560 16520 16565 16570
subst 16519 16520 16515 16559 16571
subst 16518 16516 16515 16572 16569
+ 16513 13
+ 127 436
+ 16575 10619
= 16576 1
+ 1 16239
+ 112 16578
+ 5 16241
+ 127 16580
= 16581 1
+ 112 16239
+ 1 16583
+ 127 16241
+ 5 16585
= 16586 8
+ 127 25
= 16588 16147
spec 11073 5 11074
spec 16589 251 16590
refl 16584
law 16592
subst 16587 16583 16514 16591 16593
spec 11083 16239 11084
subst 16582 16584 16515 16594 16595
+ 251 13
+ 112 16597
+ 436 10619
+ 127 16599
= 16600 128
= 16599 1
+ 1 1690
+ 5 10448
= 16604 8
refl 16603
law 16606
subst 16605 1690 16239 16349 16607
spec 16541 5 16547
subst 16602 16603 16578 16608 16609
refl 16598
law 16611
subst 16601 16597 16578 16610 16612
+ 16575 1
+ 127 714
= 16614 16615
+ 1690 1
= 16617 11070
all 16618
spec 23 112 2984
spec 16619 251 16620
spec 16616 13 16621
subst 16577 16598 16579 16613 16622
subst 16577 16579 16515 16596 16623
+ 16513 8
+ 16575 18
= 16626 16614
refl 16625
law 16628
subst 16627 8 13 10872 16629
+ 1 18
= 16508 16631
refl 16505
law 16633
subst 16632 2021 16513 16535 16634
subst 16512 16625 16574 16630 16635
subst 16512 16574 16515 16624 16636
subst 16512 16515 16516 16573 16637
subst 16511 113 17 16230 16638
subst 16509 1690 127 16220 16639
mp 16506 16507 16640
intro 16641
mp 16504 2984 16642
intro 16643
gen 16644
mp 116 2984 16645
intro 16646
dne 16647
mp 16499 2984 16648
intro 16649
gen 16650
mp 131 2984 16651
intro 16652
dne 16653
intro 16654
intro 16655
gen 16656
gen 16657
gen 16658
gen 16659
mp 145 16494 16660
intro 16661
= 11081 17
spec 15400 8 2984
+ 251 18
= 16665 1
= 16665 13
= 1 8006
subst 16668 8138 112 2984 8145
refl 112
law 16670
subst 12480 112 8138 16669 16671
+ 1 16161
+ 8006 5
= 1 16674
= 16674 1
+ 8319 5
= 16677 1
+ 5 9404
spec 32 127 10930
+ 17 1690
= 16681 25
spec 10838 1 10839
refl 11082
law 16684
subst 16682 128 9404 16683 16685
+ 8319 1
+ 17 297
= 16687 16688
spec 10567 127 10568
spec 16689 1 16690
subst 16678 11082 16679 16686 16691
subst 16678 16679 16673 16680 16692
= 16674 13
spec 10838 5 10839
refl 11387
law 16696
subst 16694 8138 16161 16695 16697
subst 16676 16170 16673 16693 16698
subst 16675 11387 16673 16699 16697
+ 127 13
+ 251 10619
= 16702 1
+ 5 8006
= 16704 8
refl 16566
law 16706
subst 16705 8138 16161 16695 16707
all 16541
spec 34 127 2984
spec 16709 1 16710
spec 11072 5 16711
subst 16703 16566 16673 16708 16712
= 16665 297
refl 11081
law 16715
subst 16714 8 13 10872 16716
subst 16666 16701 16673 16713 16717
subst 16666 16673 11387 16700 16718
subst 16667 8138 112 16672 16719
subst 16666 113 17 16230 16720
mp 16663 16664 16721
intro 16722
mp 15402 2984 16723
intro 16724
gen 16725
mp 116 2984 16726
intro 16727
dne 16728
mp 10119 2984 16729
intro 16730
gen 16731
mp 116 2984 16732
intro 16733
dne 16734
intro 16735
intro 16736
gen 16737
gen 16738
gen 16739
mp 126 16662 16740
intro 16741
= 5691 1
spec 106 0 2984
= 5693 1
subst 16745 5 1 2984 6134
mp 16743 16744 16746
intro 16747
intro 16748
gen 16749
gen 16750
mp 111 16742 16751
intro 16752
= 4123 193
spec 100 51 2984
= 1 6
subst 16756 193 216 13294 15957
subst 13279 216 193 16757 13277
mp 16754 16755 16758
intro 16759
gen 16760
mp 103 16753 16761
intro 16762
spec 95 1 2984
spec 3 1 2984
mp 3 16764 16765
intro 16766
gen 16767
mp 98 16763 16768
intro 16769
= 13280 1
spec 90 0 2984
mp 16771 16772 13284
intro 16773
gen 16774
mp 93 16770 16775
intro 16776
* 69 193
* 5 193
* 17 16779
= 16778 16780
imp 84 16781
all 16782
* 59 0
* 1 0
* 5 16785
= 16784 16786
ind 84
* 69 0
= 16789 1
* 5 0
* 17 0
= 16792 70
= 1 16791
mul0 1
law 16795
refl 16785
law 16797
subst 16794 16785 0 16796 16798
refl 16791
law 16800
subst 16793 0 16785 16799 16801
= 1 16792
mul0 5
law 16804
subst 16803 16791 0 16805 16801
subst 14807 16791 16786 16802 16806
mul0 59
law 16808
subst 16790 0 16786 16807 16809
mp 16787 16788 16810
* 1579 6
= 16812 1
+ 82 69
* 1579 5
+ 16815 1579
= 16816 1
+ 83 69
+ 13968 1579
= 16819 1
+ 59 5
* 17 16821
+ 69 17
* 112 16823
= 16824 1485
* 17 6
= 1 16826
mulS 5 1
law 16828
refl 16779
law 16830
subst 16827 16779 16821 16829 16831
refl 16822
law 16833
subst 16825 16821 16779 16832 16834
= 1 16824
+ 69 1
* 112 16837
+ 13968 1485
= 16838 16839
spec 11522 59 11523
spec 16840 5 16841
subst 16836 16822 16818 16842 16834
subst 16820 16822 16780 16835 16843
= 16816 13037
refl 16814
law 16846
subst 16845 82 83 2984 16847
subst 16817 16818 16780 16844 16848
mulS 69 1
law 16850
subst 16813 16814 16780 16849 16851
intro 16852
gen 16853
mp 16783 16811 16854
gen 16855
gen 16856
mp 87 16777 16857
intro 16858
+ 112 17
* 16860 5
= 16861 1
* 1 18
* 5 16860
= 16864 1
+ 12644 64
+ 11295 11319
= 16867 1
+ 70 64
+ 148 11319
+ 148 1
= 16870 16871
spec 66 1 2984
spec 65 5 16873
refl 16869
law 16875
subst 16872 64 59 16874 16876
+ 1 11319
= 16867 16878
spec 65 17 16873
refl 16866
law 16881
subst 16879 12644 70 16880 16882
subst 16868 16869 77 16877 16883
* 5 113
+ 11295 59
= 16885 16886
spec 73 17 10714
spec 16887 5 16888
subst 16865 16866 77 16884 16889
* 16860 1
* 1 16860
= 16891 16892
spec 66 18 2984
spec 16893 1 16894
subst 16862 16863 77 16890 16895
gen 16896
gen 16897
gen 16898
mp 81 16859 16899
intro 16900
* 17 15981
* 17 193
+ 69 16903
= 16902 16904
imp 72 16905
all 16906
* 5 13280
+ 59 16791
= 16908 16909
ind 72
* 17 5691
= 16912 1
= 69 1
+ 59 0
+ 69 0
= 16916 16837
refl 16915
law 16918
subst 16917 0 16791 16806 16919
= 1 16916
add0 59
law 16922
subst 16921 16915 59 16923 16919
subst 16914 16915 16909 16920 16924
= 16912 70
refl 16908
law 16927
subst 16926 13280 1 13284 16928
subst 16913 59 16909 16925 16929
mp 16910 16911 16930
* 112 15995
= 16932 1
* 17 9
* 112 508
= 16935 1
+ 68 17
* 112 18
+ 16938 112
= 16939 1
+ 71 17
+ 1579 148
+ 16942 112
= 16943 1
+ 70 17
+ 69 16945
+ 148 112
+ 1579 16947
+ 1579 1
= 16948 16949
* 112 6
= 1 16951
mulS 17 1
law 16953
refl 16903
law 16955
subst 16952 16903 16945 16954 16956
refl 16946
law 16958
subst 16950 16945 16903 16957 16959
+ 16942 1
+ 1579 16871
= 16961 16962
+ 11290 5
+ 16964 1
+ 11290 8
= 16965 16966
all 16967
spec 23 69 2984
spec 16968 70 16969
spec 16963 17 16970
subst 16944 16946 16904 16960 16971
= 16939 8322
refl 16937
law 16974
subst 16973 68 71 2984 16975
subst 16940 16941 16904 16972 16976
mulS 17 8
law 16978
subst 16936 16937 16904 16977 16979
= 16932 1485
addS 5 1
law 16982
refl 16902
law 16984
subst 16981 15981 9 16983 16985
subst 16933 16934 16904 16980 16986
intro 16987
gen 16988
mp 16907 16931 16989
gen 16990
gen 16991
mp 75 16901 16992
intro 16993
= 16779 14833
imp 65 16995
all 16996
= 16785 48
ind 65
= 16791 1
* 0 5
= 1 17001
spec 49 1 2984
refl 48
law 17004
subst 17002 48 0 17003 17005
subst 17000 0 48 17006 16796
mp 16998 16999 17007
= 16826 1
= 16823 1
+ 64 5
= 1 7460
spec 62 1 2984
spec 61 5 17013
refl 14833
law 17015
subst 17012 14833 17011 17014 17016
= 16823 42
refl 16821
law 17019
subst 17018 59 64 2984 17020
subst 17010 17011 14833 17017 17021
subst 17009 16821 14833 17022 16829
intro 17023
gen 17024
mp 16997 17008 17025
gen 17026
mp 67 16994 17027
intro 17028
* 6 193
+ 16779 193
= 17030 17031
imp 61 17032
all 17033
+ 16785 0
= 14957 17035
ind 61
= 14961 1
+ 16791 0
= 1 17039
add0 16785
law 17041
refl 17035
law 17043
subst 17040 17035 16785 17042 17044
subst 14807 16785 17035 17045 16799
subst 17038 0 17035 17046 14965
mp 17036 17037 17047
* 168 6
= 17049 1
+ 340 168
= 17051 1
+ 60 6
+ 69 5
+ 17054 168
= 17055 1
+ 60 5
s 17057
+ 17054 17
s 17059
= 17060 1
+ 16821 1
s 17062
+ 16823 5
s 17064
= 17065 1
+ 16821 193
+ 16823 6
= 17068 15983
refl 17067
law 17070
subst 17069 16821 16779 16832 17071
= 1 17068
addS 16821 1
law 17074
subst 17073 17067 17063 17075 17071
subst 17066 17067 17031 17072 17076
= 17060 193
+ 17054 1
+ 16837 5
= 17079 17080
+ 1673 1
+ 16949 5
= 17082 17083
all 17084
spec 29 59 2984
spec 17085 1 17086
spec 17081 5 17087
refl 17058
law 17089
subst 17078 17057 17062 17088 17090
subst 17061 17063 17031 17077 17091
addS 60 5
law 17093
subst 17056 17058 17031 17092 17094
= 17051 15987
subst 17096 58 60 2984 15085
subst 17052 17053 17031 17095 17097
mulS 6 1
law 17099
subst 17050 15083 17031 17098 17100
intro 17101
gen 17102
mp 17034 17048 17103
gen 17104
mp 63 17029 17105
intro 17106
* 51 193
= 17108 193
imp 56 17109
all 17110
* 51 0
= 17112 0
ind 56
mul0 51
law 17115
mp 17113 17114 17116
* 51 6
= 17118 1
+ 55 51
+ 217 51
= 17121 1
+ 55 0
s 17123
+ 217 0
s 17125
= 17126 1
s 55
= 218 193
refl 17128
law 17130
subst 17129 55 1 2984 17131
= 17126 193
add0 55
law 17134
refl 17124
law 17136
subst 17133 17123 55 17135 17137
subst 17127 17128 193 17132 17138
addS 55 0
law 17140
subst 17122 17124 193 17139 17141
mulS 51 1
law 17143
subst 17119 17120 193 17142 17144
intro 17145
gen 17146
mp 17111 17117 17147
mp 57 17107 17148
intro 17149
= 6139 1
+ 16785 1
+ 16791 5
= 17153 1
= 17153 13
refl 17152
law 17156
subst 17155 16785 0 16796 17157
subst 17154 2 1 16765 17158
mulS 1 0
law 17160
subst 17151 17152 1 17159 17161
gen 17162
mp 54 17150 17163
intro 17164
* 0 193
= 17166 0
imp 49 17167
all 17168
* 0 0
= 17170 0
ind 49
mul0 0
law 17173
mp 17171 17172 17174
* 0 6
= 17176 1
+ 48 0
+ 17001 0
= 17179 1
add0 48
law 17181
subst 17180 48 0 2984 17182
mulS 0 1
law 17184
subst 17177 17178 0 17183 17185
intro 17186
gen 17187
mp 17169 17175 17188
mp 50 17165 17189
intro 17190
= 113 25
imp 17192 9401
= 128 8
= 127 5
imp 17194 17195
all 17196
spec 40 17 2984
spec 17197 5 17198
spec 17193 1 17199
= 135 1
= 16043 1
spec 14 5 13276
subst 17202 13 8 17203 2984
subst 17201 42 8 17204 16079
mp 36 17200 17205
intro 17206
gen 17207
gen 17208
gen 17209
mp 47 17191 17210
intro 17211
+ 17 193
= 17213 15981
imp 17214 37
imp 38 17215
all 17216
= 5691 13280
imp 17218 104
ind 38
subst 16745 13280 1 13284 2984
subst 7441 5691 1 17221 16000
intro 17222
mp 17219 17220 17223
= 16038 9
inj 25 8
law 17226
+ 112 6
= 17228 1
subst 17229 15981 9 16983 2984
= 1 17228
addS 17 1
law 17232
refl 17213
law 17234
subst 17231 17213 16038 17233 17235
subst 16041 17213 9 17230 17236
mp 17225 17227 17237
mp 36 2984 17238
intro 17239
intro 17240
gen 17241
mp 17217 17224 17242
gen 17243
gen 17244
mp 41 17212 17245
intro 17246
+ 112 18
= 17248 1
+ 16860 5
= 17250 1
+ 10619 1
+ 17 112
+ 17253 1
= 17254 11365
spec 10567 17 10568
spec 17255 1 17256
= 17250 13
spec 8323 5 8324
refl 19
law 17260
subst 17258 18 10619 17259 17261
subst 17251 17252 31 17257 17262
= 1 17250
+ 16860 1
= 17265 11364
spec 11389 5 11390
spec 17266 1 17267
subst 17264 19 20 17268 17261
subst 17249 19 31 17263 17269
gen 17270
gen 17271
gen 17272
mp 35 17247 17273
intro 17274
+ 17 13
+ 135 17
= 1 17277
spec 11389 1 11390
spec 10566 5 17279
refl 26
law 17281
subst 17278 26 17276 17280 17282
= 17248 113
refl 20
law 17285
subst 17284 8 13 10872 17286
subst 17249 17276 26 17283 17287
subst 17251 20 26 17288 17268
gen 17289
gen 17290
gen 17291
mp 30 17275 17292
intro 17293
+ 18 193
+ 17 15981
= 17295 17296
imp 21 17297
all 17298
+ 8 0
+ 5 13280
= 17300 17301
ind 21
+ 18 0
= 17304 1
= 18 25
= 1 5691
refl 13280
law 17308
subst 17307 13280 1 13284 17309
refl 8
law 17311
subst 17306 1 13280 17310 17312
add0 8
law 17314
subst 17305 8 17301 17313 17315
mp 17302 17303 17316
+ 16860 6
= 17318 1
s 19
s 17250
= 17321 1
s 20
s 17248
= 17324 1
+ 17 9
+ 112 508
= 17327 113
= 1 15995
subst 17329 15981 9 16983 16011
refl 17326
law 17331
subst 17328 9 15981 17330 17332
= 1 17327
addS 17 8
law 17335
subst 17334 17326 17323 17336 17332
subst 17325 17326 17296 17333 17337
= 17321 193
refl 17320
law 17340
subst 17339 19 20 2984 17341
subst 17322 17323 17296 17338 17342
addS 18 1
law 17344
subst 17319 17320 17296 17343 17345
intro 17346
gen 17347
mp 17299 17317 17348
gen 17349
gen 17350
mp 24 17294 17351
intro 17352
= 15981 13223
imp 14 17354
all 17355
= 13280 2
ind 14
= 1 6187
refl 2
law 17360
subst 17359 2 1 16765 17361
subst 16743 1 2 17362 13284
mp 17357 17358 17363
= 508 1
s 13
= 1 13226
spec 11 1 2984
spec 10 5 17368
subst 17367 13223 17366 17369 13296
= 508 193
refl 9
law 17372
subst 17371 8 13 2984 17373
subst 17365 17366 13223 17370 17374
subst 15996 9 13223 17375 16983
intro 17376
gen 17377
mp 17356 17364 17378
gen 17379
mp 16 17353 17380
intro 17381
+ 6 193
s 15981
= 17383 17384
imp 10 17385
all 17386
+ 193 0
= 17388 13281
ind 10
+ 6 0
= 17391 1
subst 15932 1 13280 17310 15957
add0 193
law 17394
subst 17392 193 13281 17393 17395
mp 17389 17390 17396
+ 168 6
= 17398 1
s 7
s 13229
= 17401 1
s 9
s 508
= 17404 193
refl 17403
law 17406
subst 17405 9 15981 17330 17407
= 17401 193
refl 17400
law 17410
subst 17409 7 9 2984 17411
subst 17402 17403 17384 17408 17412
addS 6 1
law 17414
subst 17399 17400 17384 17413 17415
intro 17416
gen 17417
mp 17387 17397 17418
gen 17419
mp 12 17382 17420
intro 17421
+ 0 193
= 17423 193
imp 3 17424
all 17425
+ 0 0
= 17427 0
ind 3
add0 0
law 17430
mp 17428 17429 17431
+ 0 6
= 17433 1
s 2
s 6187
= 17436 193
refl 17435
law 17438
subst 17437 2 1 2984 17439
addS 0 1
law 17441
subst 17434 17435 193 17440 17442
intro 17443
gen 17444
mp 17426 17432 17445
mp 4 17422 17446"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n3)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ n2) + n12) = n7) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = n2) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n2) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ n2) + n14) = n9) → False)) → False) → (n13 = 0)) → ((((∀ n14 : Nat, (((n9 + n14) = n2) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n9 + n14) = n2) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n2) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n9) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n13) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n11 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n3) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n3 + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n3 + n9) = n2) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n6 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n5 + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n8))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n14) = n9) → False)) → False) → (n13 = 0)) → ((((∀ n14 : Nat, (((n9 + n14) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n9 + n14) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n9) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n13) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n11 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n4)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) + n5)) → False)) → False) → False)) → False) → (n6 = ((((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n4)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n5))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n3) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n3 + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n3 + n9) = n2) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n4 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = n3) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n3 + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n3 + n7) = n2) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n3) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n4 = (n6 * n5)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (Nat.succ n1)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ n1) + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1)) → False)) → False) → ((n2 + n3) = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ n1) + n4) = (Nat.succ n0)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * (n2 + n3)) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n9))) + n7)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n10) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n10) * n1))) + n13)) → False)) → False) → False)) → False) → ((((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n15) = n10) → False)) → False) → (n14 = 0)) → ((((∀ n15 : Nat, (((n10 + n15) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n10 + n15) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n10) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n10) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n10) * n20))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n17 * n18) * n14) = n16) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n12 = (n13 * n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n4)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n1))) → False)) → False) → (((∀ n8 : Nat, ((n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n1))) + n6)) → False)) → False) → False)) → False) → (n7 = (((((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n4)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n5)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n6))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n3))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ n2) + n12) = n7)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = n2)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = n2) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n2)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)))) ∧ ((((∃ n14 : Nat, (((Nat.succ n2) + n14) = n9)) → (n13 = 0)) ∧ ((∃ n14 : Nat, ((n9 + n14) = n2)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n9 + n14) = n2) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n2)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n9)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n13) = n15))))))))))) ∧ (n11 = (n12 * n13)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)))) ∧ ((((∃ n9 : Nat, (((Nat.succ n2) + n9) = n3)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n3 + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n3 + n9) = n2) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ (n6 = (n7 * n8)))))) ∧ (n4 = (n5 + n6)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n8))) + n6)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)))) ∧ ((((∃ n14 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n14) = n9)) → (n13 = 0)) ∧ ((∃ n14 : Nat, ((n9 + n14) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n9 + n14) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n9)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n13) = n15))))))))))) ∧ (n11 = (n12 * n13)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) → (((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)))) → (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n4)))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) + n5)))) → (n6 = ((((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n4)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n5))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)))) ∧ ((((∃ n9 : Nat, (((Nat.succ n2) + n9) = n3)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n3 + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n3 + n9) = n2) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ (n4 = (n7 * n8)))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → ((((∃ n7 : Nat, (((Nat.succ n2) + n7) = n3)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n3 + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n3 + n7) = n2) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n3)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) → (n4 = (n6 * n5)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = (Nat.succ n1))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ n1) + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1))) → ((n2 + n3) = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ n0))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n0))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * (n2 + n3)) = n5))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n9))) + n7)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ n13) + n15) = (Nat.succ ((Nat.succ n10) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n10) * n1))) + n13)))) ∧ ((((∃ n15 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n15) = n10)) → (n14 = 0)) ∧ ((∃ n15 : Nat, ((n10 + n15) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n10 + n15) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n20))) + n16)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n10)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n10) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n10) * n20))) + n17)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (((n17 * n18) * n14) = n16))))))))))) ∧ (n12 = (n13 * n14)))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) → (((∃ n8 : Nat, (((Nat.succ n2) + n8) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)))) → (((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n4)))) → (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) + n5)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n1)))) ∧ (∃ n8 : Nat, (n0 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n1))) + n6)))) → (n7 = (((((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n4)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n5)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n6))))))))))))))))))))) :=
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
