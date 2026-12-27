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
s 665
+ 666 2
= 667 45
imp 668 8
all 669
imp 670 8
imp 671 92
= 94 665
imp 673 8
all 674
imp 675 8
= 100 665
= 52 665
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
imp 84 735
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
imp 663 754
all 755
imp 756 8
imp 659 757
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
* 1 25
s 769
= 24 770
imp 771 8
all 772
imp 773 8
* 2 770
+ 775 22
= 45 776
imp 777 8
all 778
imp 779 8
imp 780 8
imp 774 781
imp 782 8
* 103 25
s 784
= 52 785
imp 786 8
all 787
imp 788 8
* 2 785
+ 790 12
= 45 791
imp 792 8
all 793
imp 794 8
imp 795 8
imp 789 796
imp 797 8
* 1 12
+ 0 799
* 665 4
+ 800 801
= 2 802
imp 798 803
imp 783 804
imp 768 805
all 806
all 807
all 808
all 809
all 810
= 25 262
imp 812 8
imp 612 813
imp 814 8
imp 815 8
imp 505 816
imp 817 8
imp 818 8
all 819
imp 820 8
imp 821 8
all 822
imp 823 8
* 26 233
s 825
= 52 826
imp 827 8
all 828
imp 829 8
* 2 826
+ 831 12
= 363 832
imp 833 8
all 834
imp 835 8
imp 836 8
imp 830 837
imp 838 8
= 160 25
imp 840 8
all 841
imp 842 8
imp 843 92
+ 25 2
= 845 45
imp 846 8
all 847
imp 848 8
+ 363 22
= 850 99
= 160 200
imp 852 8
all 853
imp 854 8
+ 205 45
= 12 856
imp 857 8
all 858
imp 859 8
imp 860 8
imp 855 861
imp 862 8
imp 863 8
imp 196 864
imp 865 8
imp 866 8
imp 116 867
imp 868 8
imp 869 8
all 870
imp 871 8
imp 872 8
all 873
imp 874 8
= 52 75
imp 876 8
all 877
imp 878 8
imp 879 156
all 880
all 881
* 86 4
s 883
= 197 884
imp 885 8
all 886
imp 887 8
* 2 884
+ 889 25
= 12 890
imp 891 8
all 892
imp 893 8
imp 894 8
imp 888 895
imp 896 8
imp 897 8
imp 882 898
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
imp 909 268
imp 910 8
imp 911 8
imp 875 912
imp 913 8
imp 914 8
imp 851 915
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
imp 926 8
all 927
imp 928 8
imp 849 929
imp 930 8
imp 844 931
imp 932 8
* 2 4
= 12 934
imp 933 935
imp 839 936
imp 824 937
all 938
all 939
all 940
all 941
all 942
all 943
all 944
= 197 22
imp 946 8
all 947
imp 948 8
= 4 0
imp 949 950
+ 22 2
= 952 25
imp 953 8
all 954
imp 955 8
+ 233 22
= 957 363
= 160 884
imp 959 8
all 960
imp 961 8
+ 889 45
= 12 963
imp 964 8
all 965
imp 966 8
imp 967 8
imp 962 968
imp 969 8
imp 970 8
imp 882 971
imp 972 8
imp 973 8
imp 116 974
imp 975 8
imp 976 8
all 977
imp 978 8
imp 979 8
all 980
imp 981 8
= 52 68
imp 983 8
all 984
imp 985 8
imp 986 156
all 987
all 988
s 496
* 990 4
s 991
= 197 992
imp 993 8
all 994
imp 995 8
* 2 992
+ 997 25
= 12 998
imp 999 8
all 1000
imp 1001 8
imp 1002 8
imp 996 1003
imp 1004 8
imp 1005 8
imp 989 1006
imp 1007 8
imp 1008 8
imp 116 1009
imp 1010 8
imp 1011 8
all 1012
imp 1013 8
imp 1014 8
all 1015
imp 1016 8
* 262 45
= 1018 12
imp 1019 8
imp 261 1020
imp 1021 8
imp 1022 8
imp 1017 1023
imp 1024 8
imp 1025 8
imp 982 1026
imp 1027 8
imp 1028 8
imp 958 1029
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
imp 1040 8
all 1041
imp 1042 8
imp 956 1043
imp 1044 8
imp 951 1045
imp 1046 8
= 197 23
imp 1048 8
all 1049
imp 1050 8
imp 1051 92
= 24 25
imp 1053 8
all 1054
imp 1055 8
+ 234 22
= 1057 363
= 52 198
imp 1059 8
all 1060
imp 1061 8
imp 1062 156
all 1063
all 1064
s 990
* 1066 4
s 1067
= 197 1068
imp 1069 8
all 1070
imp 1071 8
* 2 1068
+ 1073 25
= 12 1074
imp 1075 8
all 1076
imp 1077 8
imp 1078 8
imp 1072 1079
imp 1080 8
imp 1081 8
imp 1065 1082
imp 1083 8
imp 1084 8
imp 116 1085
imp 1086 8
imp 1087 8
all 1088
imp 1089 8
imp 1090 8
all 1091
imp 1092 8
imp 1093 268
imp 1094 8
imp 1095 8
imp 982 1096
imp 1097 8
imp 1098 8
imp 1058 1099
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
imp 1110 8
all 1111
imp 1112 8
imp 1056 1113
imp 1114 8
imp 1052 1115
imp 1116 8
+ 27 2
= 1118 23
imp 1119 8
all 1120
imp 1121 8
= 624 0
imp 1122 1123
= 24 26
imp 1125 8
all 1126
imp 1127 8
= 1057 506
= 52 384
imp 1130 8
all 1131
imp 1132 8
imp 1133 156
all 1134
all 1135
s 86
* 1137 4
s 1138
= 160 1139
imp 1140 8
all 1141
imp 1142 8
* 2 1139
+ 1144 45
= 12 1145
imp 1146 8
all 1147
imp 1148 8
imp 1149 8
imp 1143 1150
imp 1151 8
imp 1152 8
imp 1136 1153
imp 1154 8
imp 1155 8
imp 116 1156
imp 1157 8
imp 1158 8
all 1159
imp 1160 8
imp 1161 8
all 1162
imp 1163 8
+ 45 25
* 262 1165
= 1166 12
imp 1167 8
imp 261 1168
imp 1169 8
imp 1170 8
imp 1093 1171
imp 1172 8
imp 1173 8
imp 1164 1174
imp 1175 8
imp 1176 8
imp 1129 1177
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
imp 1188 8
all 1189
imp 1190 8
imp 1128 1191
imp 1192 8
imp 1124 1193
imp 1194 8
imp 1117 1195
imp 1047 1196
all 1197
all 1198
all 1199
all 1200
* 664 4
s 1202
= 24 1203
imp 1204 8
all 1205
imp 1206 8
* 2 1203
+ 1208 22
= 12 1209
imp 1210 8
all 1211
imp 1212 8
imp 1213 8
imp 1207 1214
imp 1215 8
= 44 644
imp 1217 8
all 1218
imp 1219 8
* 46 75
s 1221
= 52 1222
imp 1223 8
all 1224
imp 1225 8
* 2 1222
+ 1227 12
= 101 1228
imp 1229 8
all 1230
imp 1231 8
imp 1232 8
imp 1226 1233
imp 1234 8
imp 1235 735
imp 1236 8
imp 1237 8
all 1238
imp 1239 8
imp 1240 8
all 1241
imp 1242 8
imp 1243 325
imp 1244 8
imp 1245 8
imp 67 1246
imp 1247 8
imp 1248 8
all 1249
imp 1250 8
imp 1251 8
all 1252
imp 1253 8
imp 1220 1254
all 1255
imp 1256 8
imp 1216 1257
imp 1258 8
imp 1259 8
imp 21 1260
imp 1261 8
imp 1262 8
all 1263
imp 1264 8
imp 1265 8
all 1266
imp 1267 8
* 1 45
s 1269
= 197 1270
imp 1271 8
all 1272
imp 1273 8
* 2 1270
+ 1275 25
= 233 1276
imp 1277 8
all 1278
imp 1279 8
imp 1280 8
imp 1274 1281
imp 1282 8
* 103 45
s 1284
= 24 1285
imp 1286 8
all 1287
imp 1288 8
* 2 1285
+ 1290 22
= 233 1291
imp 1292 8
all 1293
imp 1294 8
imp 1295 8
imp 1289 1296
imp 1297 8
* 644 45
s 1299
= 52 1300
imp 1301 8
all 1302
imp 1303 8
* 2 1300
+ 1305 12
= 233 1306
imp 1307 8
all 1308
imp 1309 8
imp 1310 8
imp 1304 1311
imp 1312 8
* 1 22
+ 0 1314
* 665 12
+ 1315 1316
s 666
s 1318
s 1319
s 1320
* 1321 4
+ 1317 1322
= 2 1323
imp 1313 1324
imp 1298 1325
imp 1283 1326
imp 1268 1327
all 1328
all 1329
all 1330
all 1331
all 1332
all 1333
imp 1201 1334
imp 945 1335
imp 811 1336
imp 643 1337"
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
s 866
+ 867 1
= 868 251
imp 869 89
all 870
imp 871 89
imp 872 191
= 297 866
imp 874 89
all 875
imp 876 89
= 303 866
= 169 866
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
imp 288 936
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
imp 864 955
all 956
imp 957 89
imp 860 958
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
* 51 127
s 970
= 233 971
imp 972 89
all 973
imp 974 89
* 1 971
+ 976 112
= 251 977
imp 978 89
all 979
imp 980 89
imp 981 89
imp 975 982
imp 983 89
* 306 127
s 985
= 169 986
imp 987 89
all 988
imp 989 89
* 1 986
+ 991 17
= 251 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 990 997
imp 998 89
* 51 17
+ 0 1000
* 866 5
+ 1001 1002
= 1 1003
imp 999 1004
imp 984 1005
imp 969 1006
all 1007
all 1008
all 1009
all 1010
all 1011
imp 1012 1012
= 127 59
imp 1014 89
imp 813 1015
imp 1016 89
imp 1017 89
imp 706 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
* 234 436
s 1027
= 169 1028
imp 1029 89
all 1030
imp 1031 89
* 1 1028
+ 1033 17
= 564 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1032 1039
imp 1040 89
= 363 127
imp 1042 89
all 1043
imp 1044 89
imp 1045 191
= 128 251
imp 1047 89
all 1048
imp 1049 89
+ 564 112
= 1051 302
= 363 403
imp 1053 89
all 1054
imp 1055 89
+ 408 251
= 17 1057
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
imp 1056 1062
imp 1063 89
imp 1064 89
imp 399 1065
imp 1066 89
imp 1067 89
imp 319 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
= 169 279
imp 1077 89
all 1078
imp 1079 89
imp 1080 359
all 1081
all 1082
* 290 5
s 1084
= 400 1085
imp 1086 89
all 1087
imp 1088 89
* 1 1085
+ 1090 127
= 17 1091
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
imp 1089 1096
imp 1097 89
imp 1098 89
imp 1083 1099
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
imp 1110 470
imp 1111 89
imp 1112 89
imp 1076 1113
imp 1114 89
imp 1115 89
imp 1052 1116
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
imp 1127 89
all 1128
imp 1129 89
imp 1050 1130
imp 1131 89
imp 1046 1132
imp 1133 89
= 17 64
imp 1134 1135
imp 1041 1136
imp 1026 1137
all 1138
all 1139
all 1140
all 1141
all 1142
all 1143
all 1144
imp 1145 1145
= 400 112
imp 1147 89
all 1148
imp 1149 89
= 5 0
imp 1150 1151
= 113 127
imp 1153 89
all 1154
imp 1155 89
+ 436 112
= 1157 564
= 363 1085
imp 1159 89
all 1160
imp 1161 89
+ 1090 251
= 17 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
imp 1162 1168
imp 1169 89
imp 1170 89
imp 1083 1171
imp 1172 89
imp 1173 89
imp 319 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
= 169 272
imp 1183 89
all 1184
imp 1185 89
imp 1186 359
all 1187
all 1188
s 697
* 1190 5
s 1191
= 400 1192
imp 1193 89
all 1194
imp 1195 89
* 1 1192
+ 1197 127
= 17 1198
imp 1199 89
all 1200
imp 1201 89
imp 1202 89
imp 1196 1203
imp 1204 89
imp 1205 89
imp 1189 1206
imp 1207 89
imp 1208 89
imp 319 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
* 59 251
= 1218 17
imp 1219 89
imp 464 1220
imp 1221 89
imp 1222 89
imp 1217 1223
imp 1224 89
imp 1225 89
imp 1182 1226
imp 1227 89
imp 1228 89
imp 1158 1229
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
imp 1240 89
all 1241
imp 1242 89
imp 1156 1243
imp 1244 89
imp 1152 1245
imp 1246 89
= 400 232
imp 1248 89
all 1249
imp 1250 89
imp 1251 191
= 233 127
imp 1253 89
all 1254
imp 1255 89
+ 437 112
= 1257 564
= 169 401
imp 1259 89
all 1260
imp 1261 89
imp 1262 359
all 1263
all 1264
s 1190
* 1266 5
s 1267
= 400 1268
imp 1269 89
all 1270
imp 1271 89
* 1 1268
+ 1273 127
= 17 1274
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
imp 1272 1279
imp 1280 89
imp 1281 89
imp 1265 1282
imp 1283 89
imp 1284 89
imp 319 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1293 470
imp 1294 89
imp 1295 89
imp 1182 1296
imp 1297 89
imp 1298 89
imp 1258 1299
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
imp 1310 89
all 1311
imp 1312 89
imp 1256 1313
imp 1314 89
imp 1252 1315
imp 1316 89
+ 235 1
= 1318 232
imp 1319 89
all 1320
imp 1321 89
= 8 0
imp 1322 1323
= 233 234
imp 1325 89
all 1326
imp 1327 89
= 1257 707
= 169 585
imp 1330 89
all 1331
imp 1332 89
imp 1333 359
all 1334
all 1335
s 290
* 1337 5
s 1338
= 363 1339
imp 1340 89
all 1341
imp 1342 89
* 1 1339
+ 1344 251
= 17 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
imp 1343 1350
imp 1351 89
imp 1352 89
imp 1336 1353
imp 1354 89
imp 1355 89
imp 319 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
+ 251 127
* 59 1365
= 1366 17
imp 1367 89
imp 464 1368
imp 1369 89
imp 1370 89
imp 1293 1371
imp 1372 89
imp 1373 89
imp 1364 1374
imp 1375 89
imp 1376 89
imp 1329 1377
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
imp 1388 89
all 1389
imp 1390 89
imp 1328 1391
imp 1392 89
imp 1324 1393
imp 1394 89
imp 1317 1395
imp 1247 1396
all 1397
all 1398
all 1399
all 1400
imp 1401 1401
= 169 0
imp 1403 89
all 1404
imp 1405 89
imp 1406 359
all 1407
all 1408
imp 319 89
imp 1409 1410
imp 1411 89
imp 1412 89
imp 319 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
= 216 6
imp 1422 89
all 1423
imp 1424 89
all 1425
= 216 17
imp 1427 89
all 1428
imp 1429 89
= 216 5
imp 1431 89
all 1432
imp 1433 89
= 216 69
imp 1435 89
all 1436
imp 1437 89
imp 1434 1438
imp 1430 1439
all 1440
all 1441
* 112 1
= 1443 17
imp 1444 89
all 1445
imp 1446 89
= 1443 69
imp 1448 89
all 1449
imp 1450 89
imp 1447 1451
all 1452
all 1453
all 1454
imp 173 108
all 1456
all 1457
= 25 69
imp 1459 89
all 1460
imp 1461 89
imp 1434 1462
all 1463
all 1464
= 8 112
imp 1466 89
all 1467
imp 1468 89
= 59 17
imp 1470 89
all 1471
imp 1472 89
imp 1469 1473
imp 1434 1474
all 1475
imp 121 89
imp 1476 1477
imp 1478 89
imp 1479 89
imp 1434 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
all 1485
all 1486
= 7 232
imp 1488 89
all 1489
imp 1490 89
* 232 1
+ 1492 5
= 1493 17
imp 1494 89
all 1495
imp 1496 89
imp 1497 89
imp 1491 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
all 1503
all 1504
* 326 1
+ 1506 5
= 1507 127
imp 1508 89
all 1509
imp 1510 89
imp 1511 89
imp 330 1512
imp 1513 89
imp 1514 339
all 1515
all 1516
all 1517
all 1518
imp 339 89
all 1520
imp 1521 89
all 1522
all 1523
all 1524
imp 1434 197
all 1526
* 5 5
* 5 1528
s 1529
= 58 1530
imp 1531 89
all 1532
imp 1533 89
imp 1434 1534
all 1535
* 112 17
* 1537 59
* 148 70
= 1538 1539
all 1540
all 1541
all 1542
all 1543
= 216 127
imp 1545 89
all 1546
imp 1547 89
= 8 127
imp 1549 89
all 1550
imp 1551 89
= 59 251
imp 1553 89
all 1554
imp 1555 89
imp 1552 1556
imp 1434 1557
all 1558
= 25 112
imp 1560 89
all 1561
imp 1562 89
= 7 17
imp 1564 89
all 1565
imp 1566 89
* 168 251
s 1568
* 1569 5
* 232 251
s 1571
* 1572 1
s 1573
= 1570 1574
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 1567 1581
imp 1563 1582
imp 1559 1583
imp 1548 1584
all 1585
all 1586
all 1587
all 1588
s 70
* 5 1590
+ 1591 1
* 17 1592
s 1593
s 69
* 1595 1590
= 1594 1596
all 1597
all 1598
all 1599
= 59 112
imp 1601 89
all 1602
imp 1603 89
imp 204 1604
imp 1434 1605
all 1606
= 7 112
imp 1608 89
all 1609
imp 1610 89
* 6 127
s 1612
* 1613 1
* 258 17
s 1615
= 1614 1616
imp 1617 89
all 1618
imp 1619 89
imp 1611 1620
all 1621
imp 1622 89
all 1623
imp 1624 89
imp 1607 1625
imp 1430 1626
all 1627
all 1628
s 1492
+ 1537 5
* 1630 1631
+ 17 1632
* 1 1631
+ 1634 17
* 1635 232
+ 1636 5
= 1633 1637
all 1638
all 1639
all 1640
all 1641
* 258 1
= 1643 5
imp 1644 89
all 1645
imp 1646 89
+ 251 5
= 1648 264
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
imp 262 1653
imp 1654 89
imp 1647 1655
imp 271 1656
all 1657
all 1658
all 1659
all 1660
all 1661
= 216 112
imp 1663 89
all 1664
imp 1665 89
= 59 127
imp 1667 89
all 1668
imp 1669 89
imp 1469 1670
imp 1434 1671
all 1672
= 5 264
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
imp 262 1678
imp 1679 89
= 169 251
imp 1681 89
all 1682
imp 1683 89
* 168 436
s 1685
= 7 1686
imp 1687 89
all 1688
imp 1689 89
* 1 1686
+ 1691 5
= 564 1692
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
imp 1690 1697
imp 1698 89
= 112 1692
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
imp 1690 1704
imp 1705 89
imp 1699 1706
imp 1684 1707
all 1708
all 1709
imp 1710 89
imp 1680 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1469 1716
imp 1673 1717
imp 1666 1718
all 1719
all 1720
all 1721
all 1722
imp 339 1552
all 1724
all 1725
all 1726
all 1727
imp 200 1567
all 1729
all 1730
= 400 252
imp 1732 89
all 1733
imp 1734 89
* 234 5
+ 1736 112
= 1737 251
* 234 1
+ 1739 17
= 1740 251
imp 1741 204
imp 1738 1742
imp 1735 1743
all 1744
all 1745
all 1746
all 1747
all 1748
all 1749
= 169 232
imp 1751 89
all 1752
imp 1753 89
+ 1492 17
= 1755 127
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
imp 1754 1760
imp 1761 89
= 1493 127
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
imp 1491 1767
imp 1768 89
imp 1769 104
imp 1762 1770
all 1771
all 1772
all 1773
all 1774
imp 339 1514
all 1776
all 1777
all 1778
all 1779
= 7 258
imp 1781 89
all 1782
imp 1783 89
+ 263 5
= 251 1785
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
imp 1784 1790
imp 1791 89
imp 1792 104
imp 271 1793
all 1794
all 1795
all 1796
all 1797
all 1798
= 128 5
imp 1800 89
all 1801
imp 1802 89
* 168 127
s 1804
= 7 1805
imp 1806 89
all 1807
imp 1808 89
* 1 1805
+ 1810 5
= 112 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
imp 1809 1816
imp 1817 89
imp 1699 1818
imp 1684 1819
all 1820
all 1821
imp 1822 89
all 1823
imp 1824 89
imp 1803 1825
imp 1476 1826
imp 1434 1827
all 1828
all 1829
all 1830
all 1831
s 1736
= 233 1833
imp 1834 89
all 1835
imp 1836 89
* 1 1833
+ 1838 112
= 17 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 1837 1844
imp 1845 89
= 169 436
imp 1847 89
all 1848
imp 1849 89
* 168 564
s 1851
= 7 1852
imp 1853 89
all 1854
imp 1855 89
* 1 1852
+ 1857 5
= 302 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
imp 1856 1863
imp 1864 89
imp 1865 339
imp 1850 1866
all 1867
all 1868
imp 1869 89
imp 1846 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
all 1878
all 1879
all 1880
all 1881
* 168 302
s 1883
= 7 1884
imp 1885 89
all 1886
imp 1887 89
* 1 1884
+ 1889 5
= 697 1890
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
imp 1888 1895
imp 1896 89
imp 1897 1699
imp 1684 1898
all 1899
all 1900
= 169 112
imp 1902 89
all 1903
imp 1904 89
= 251 1811
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1809 1910
imp 1911 89
imp 1912 1699
imp 1905 1913
imp 1901 1914
all 1915
all 1916
all 1917
all 1918
all 1919
all 1920
all 1921
imp 1850 359
all 1923
all 1924
imp 1846 89
imp 1925 1926
imp 1927 89
imp 1928 89
imp 319 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
= 169 437
imp 1938 89
all 1939
imp 1940 89
imp 1941 359
all 1942
all 1943
* 234 112
s 1945
+ 1946 1
= 1947 237
imp 1948 89
all 1949
imp 1950 89
+ 242 1945
= 17 1952
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
imp 1951 1957
imp 1958 89
imp 1959 89
imp 1944 1960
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
imp 1937 1971
all 1972
all 1973
imp 1937 89
all 1975
imp 1976 89
all 1977
+ 251 112
= 1979 436
= 363 1192
imp 1981 89
all 1982
imp 1983 89
+ 1197 251
= 17 1985
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
imp 1984 1990
imp 1991 89
imp 1992 89
imp 1189 1993
imp 1994 89
imp 1995 89
imp 319 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
= 169 289
imp 2005 89
all 2006
imp 2007 89
imp 2008 359
all 2009
all 2010
s 302
* 2012 5
s 2013
= 400 2014
imp 2015 89
all 2016
imp 2017 89
* 1 2014
+ 2019 127
= 17 2020
imp 2021 89
all 2022
imp 2023 89
imp 2024 89
imp 2018 2025
imp 2026 89
imp 2027 89
imp 2011 2028
imp 2029 89
imp 2030 89
imp 319 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
= 127 0
imp 712 2040
* 59 302
= 2042 17
imp 2043 89
imp 464 2044
imp 2045 89
imp 2046 89
imp 789 2047
imp 2048 89
imp 2049 89
imp 755 2050
imp 2051 89
imp 2052 89
imp 720 2053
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
imp 2064 89
all 2065
imp 2066 89
imp 718 2067
imp 2068 89
imp 2041 2069
imp 2070 89
imp 466 2071
imp 464 2072
imp 2039 2073
imp 2004 2074
imp 1980 2075
all 2076
all 2077
all 2078
all 2079
all 2080
all 2081
all 2082
= 7 0
imp 2084 89
all 2085
imp 2086 89
= 51 0
imp 2087 2088
+ 0 112
= 2090 127
= 169 697
imp 2092 89
all 2093
imp 2094 89
imp 2095 359
all 2096
all 2097
* 707 5
s 2099
= 363 2100
imp 2101 89
all 2102
imp 2103 89
* 1 2100
+ 2105 251
= 17 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 2104 2111
imp 2112 89
imp 2113 89
imp 2098 2114
imp 2115 89
imp 2116 89
imp 319 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
= 400 218
imp 2126 89
all 2127
imp 2128 89
+ 223 127
= 17 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2129 2135
imp 2136 89
imp 2137 89
imp 1409 2138
imp 2139 89
imp 2140 89
imp 319 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
* 59 51
= 2150 17
imp 2151 89
imp 464 2152
imp 2153 89
imp 2154 89
imp 2149 2155
imp 2156 89
imp 2157 89
imp 2125 2158
imp 2159 89
imp 2160 89
imp 2091 2161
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
imp 2172 89
all 2173
imp 2174 89
imp 97 2175
imp 2176 89
imp 2089 2177
imp 2178 89
all 2179
imp 180 2088
+ 127 112
= 2182 127
= 400 2100
imp 2184 89
all 2185
imp 2186 89
+ 2105 127
= 17 2188
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
imp 2187 2193
imp 2194 89
imp 2195 89
imp 2098 2196
imp 2197 89
imp 2198 89
imp 319 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 2155
imp 2208 89
imp 2209 89
imp 2125 2210
imp 2211 89
imp 2212 89
imp 2183 2213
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
imp 2224 89
all 2225
imp 2226 89
imp 92 2227
imp 2228 89
imp 2181 2229
imp 2230 89
all 2231
= 400 847
imp 2233 89
all 2234
imp 2235 89
+ 852 127
= 17 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2236 2242
imp 2243 89
* 252 575
s 2245
= 169 2246
imp 2247 89
all 2248
imp 2249 89
* 1 2246
+ 2251 17
= 596 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
imp 2250 2257
imp 2258 89
imp 2259 936
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 526
imp 2268 89
imp 2269 89
imp 271 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 864 2278
all 2279
imp 2280 89
imp 2244 2281
imp 2282 89
imp 2283 89
imp 231 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
* 845 697
s 2293
= 169 2294
imp 2295 89
all 2296
imp 2297 89
* 1 2294
+ 2299 17
= 289 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
imp 2298 2305
imp 2306 89
= 868 306
imp 2308 89
all 2309
imp 2310 89
imp 2311 191
= 307 866
imp 2313 89
all 2314
imp 2315 89
+ 306 112
= 2317 866
= 169 306
imp 2319 89
all 2320
imp 2321 89
imp 2322 359
all 2323
all 2324
imp 2244 89
imp 2325 2326
imp 2327 89
imp 2328 89
imp 319 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2337 470
imp 2338 89
imp 2339 89
imp 912 2340
imp 2341 89
imp 2342 89
imp 2318 2343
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
imp 2354 89
all 2355
imp 2356 89
imp 2316 2357
imp 2358 89
imp 2312 2359
imp 2360 89
imp 2361 496
imp 2362 89
imp 2363 89
imp 2307 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 826
imp 2373 89
imp 2374 89
imp 2292 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
all 2381
* 865 5
s 2383
= 233 2384
imp 2385 89
all 2386
imp 2387 89
* 1 2384
+ 2389 112
= 17 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2388 2395
imp 2396 89
= 7 845
imp 2398 89
all 2399
imp 2400 89
* 252 279
s 2402
= 169 2403
imp 2404 89
all 2405
imp 2406 89
* 1 2403
+ 2408 17
= 304 2409
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
imp 2407 2414
imp 2415 89
imp 2416 936
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 526
imp 2425 89
imp 2426 89
imp 271 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 2401 2435
all 2436
imp 2437 89
imp 2397 2438
imp 2439 89
imp 2440 89
imp 231 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 584 936
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 526
imp 2458 89
imp 2459 89
imp 271 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2401 2468
all 2469
imp 2470 89
imp 2397 2471
imp 2472 89
imp 2473 89
imp 231 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
* 252 596
s 2483
= 169 2484
imp 2485 89
all 2486
imp 2487 89
* 1 2484
+ 2489 17
= 364 2490
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
imp 2488 2495
imp 2496 89
imp 2497 936
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 526
imp 2506 89
imp 2507 89
imp 271 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 864 2516
all 2517
imp 2518 89
imp 2244 2519
imp 2520 89
imp 2521 89
imp 231 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
* 845 289
s 2531
= 169 2532
imp 2533 89
all 2534
imp 2535 89
* 1 2532
+ 2537 17
= 272 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 2536 2543
imp 2544 89
imp 2545 2364
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 826
imp 2554 89
imp 2555 89
imp 2530 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2482 2564
imp 256 2278
all 2566
imp 2567 89
imp 250 2568
imp 2569 89
imp 2570 89
imp 231 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
* 252 364
s 2580
= 169 2581
imp 2582 89
all 2583
imp 2584 89
v n17
* 1 2581
+ 2587 17
= 2586 2588
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
imp 2585 2593
imp 2594 89
imp 2595 936
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 2603 526
imp 2604 89
imp 2605 89
imp 271 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 568 2614
all 2615
imp 2616 89
imp 563 2617
imp 2618 89
imp 2619 89
imp 231 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
* 437 272
s 2629
= 169 2630
imp 2631 89
all 2632
imp 2633 89
* 1 2630
+ 2635 17
= 279 2636
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
imp 2634 2641
imp 2642 89
= 868 436
imp 2644 89
all 2645
imp 2646 89
imp 2647 191
= 714 866
imp 2649 89
all 2650
imp 2651 89
= 719 866
imp 912 792
imp 2654 89
imp 2655 89
imp 2653 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2652 2670
imp 2671 89
imp 2648 2672
imp 2673 89
imp 2674 496
imp 2675 89
imp 2676 89
imp 2643 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 826
imp 2686 89
imp 2687 89
imp 2628 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2579 2696
all 2697
imp 2497 499
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 526
imp 2707 89
imp 2708 89
imp 271 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 256 2717
all 2718
imp 2719 89
imp 250 2720
imp 2721 89
imp 2722 89
imp 231 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
* 252 2586
s 2732
= 169 2733
imp 2734 89
all 2735
imp 2736 89
* 1 2733
+ 2738 17
= 320 2739
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
imp 2737 2744
imp 2745 89
imp 2746 657
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2751 89
all 2752
imp 2753 89
imp 2754 526
imp 2755 89
imp 2756 89
imp 271 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 568 2765
all 2766
imp 2767 89
imp 563 2768
imp 2769 89
imp 2770 89
imp 231 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
* 437 279
s 2780
= 169 2781
imp 2782 89
all 2783
imp 2784 89
* 1 2781
+ 2786 17
= 304 2787
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
imp 2785 2792
imp 2793 89
imp 2794 816
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 826
imp 2803 89
imp 2804 89
imp 2779 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2731 2813
all 2814
all 2815
= 2586 281
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 278 2821
imp 2822 89
imp 2823 499
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2831 526
imp 2832 89
imp 2833 89
imp 271 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 256 2842
all 2843
imp 2844 89
imp 250 2845
imp 2846 89
imp 2847 89
imp 231 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
v n19
= 2857 577
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 574 2862
imp 2863 89
imp 2864 657
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 526
imp 2873 89
imp 2874 89
imp 271 2875
imp 2876 89
imp 2877 89
all 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 568 2883
all 2884
imp 2885 89
imp 563 2886
imp 2887 89
imp 2888 89
imp 231 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
= 575 699
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 696 2902
imp 2903 89
imp 2904 816
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 2912 826
imp 2913 89
imp 2914 89
imp 2897 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2856 2923
all 2924
all 2925
all 2926
hyp
mp 843 2928 2928
spec 842 251 2929
spec 2927 127 2930
spec 2816 866 2931
spec 2698 306 2932
spec 2565 1 2933
mp 2449 2934 2928
+ 0 970
* 866 112
+ 2936 2937
s 867
s 2939
s 2940
s 2941
* 2942 17
+ 2938 2943
= 5 2944
* 51 251
+ 0 2946
* 866 127
+ 2947 2948
* 2942 112
+ 2949 2950
= 17 2951
= 112 1
* 51 436
+ 0 2954
* 866 251
+ 2955 2956
* 2942 127
+ 2957 2958
= 13 2959
= 1 17
* 306 564
s 2962
= 363 2963
imp 2964 89
all 2965
imp 2966 89
* 1 2963
+ 2968 251
= 302 2969
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
imp 2967 2974
imp 2975 89
+ 437 1
* 51 564
s 2978
= 2977 2979
imp 2980 89
all 2981
imp 2982 89
* 1 2979
+ 2984 436
= 302 2985
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
imp 2983 2990
imp 2991 89
imp 860 2519
imp 2993 89
imp 2994 89
imp 231 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
* 51 302
s 3004
= 708 3005
imp 3006 89
all 3007
imp 3008 89
* 1 3005
+ 3010 564
= 697 3011
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
imp 3009 3016
imp 3017 89
* 306 302
s 3019
= 2977 3020
imp 3021 89
all 3022
imp 3023 89
* 1 3020
+ 3025 436
= 697 3026
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
imp 3024 3031
imp 3032 89
= 1 2957
imp 3033 3034
imp 3018 3035
imp 3003 3036
imp 864 2614
all 3038
imp 3039 89
imp 860 3040
imp 3041 89
imp 3042 89
imp 231 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
+ 2012 1
* 51 697
s 3053
= 3052 3054
imp 3055 89
all 3056
imp 3057 89
* 1 3054
+ 3059 302
= 289 3060
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 3058 3065
imp 3066 89
* 306 697
s 3068
= 169 3069
imp 3070 89
all 3071
imp 3072 89
* 1 3069
+ 3074 17
= 289 3075
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
imp 3073 3080
imp 3081 89
+ 0 2978
+ 3083 1002
= 1 3084
imp 3082 3085
imp 3067 3086
imp 3051 3087
all 3088
imp 2746 936
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 526
imp 3098 89
imp 3099 89
imp 271 3100
imp 3101 89
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
all 3106
imp 3107 89
imp 864 3108
all 3109
imp 3110 89
imp 860 3111
imp 3112 89
imp 3113 89
imp 231 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
* 51 289
s 3123
= 233 3124
imp 3125 89
all 3126
imp 3127 89
* 1 3124
+ 3129 112
= 272 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 3128 3135
imp 3136 89
* 306 289
s 3138
= 169 3139
imp 3140 89
all 3141
imp 3142 89
* 1 3139
+ 3144 17
= 272 3145
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
imp 3143 3150
imp 3151 89
imp 3152 1004
imp 3137 3153
imp 3122 3154
all 3155
all 3156
= 2857 281
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
imp 278 3162
imp 3163 89
imp 3164 936
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 526
imp 3173 89
imp 3174 89
imp 271 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 864 3183
all 3184
imp 3185 89
imp 860 3186
imp 3187 89
imp 3188 89
imp 231 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
= 279 977
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
imp 975 3202
imp 3203 89
= 279 992
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
imp 990 3209
imp 3210 89
imp 3211 1004
imp 3204 3212
imp 3197 3213
all 3214
all 3215
all 3216
mp 1012 2928 2928
spec 1011 564 3218
spec 3217 436 3219
spec 3157 251 3220
spec 3089 127 3221
spec 3037 5 3222
mp 2292 3223 2928
mp 2992 3224 2928
mp 2976 3225 2928
refl 5
law 3227
subst 2961 5 2949 3226 3228
+ 2957 1
= 3230 2959
= 1 5
= 2942 0
imp 2311 3233
* 59 2942
= 3235 17
imp 3236 89
imp 464 3237
imp 3238 89
imp 3239 89
imp 2337 3240
imp 3241 89
imp 3242 89
imp 912 3243
imp 3244 89
imp 3245 89
imp 2318 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 2316 3260
imp 3261 89
imp 3234 3262
imp 3263 89
* 845 564
s 3265
= 400 3266
imp 3267 89
all 3268
imp 3269 89
* 1 3266
+ 3271 127
= 302 3272
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
imp 3270 3277
imp 3278 89
= 112 59
imp 3280 89
imp 2361 3281
imp 3282 89
imp 3283 89
imp 2545 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
* 845 302
s 3293
= 363 3294
imp 3295 89
all 3296
imp 3297 89
* 1 3294
+ 3299 251
= 697 3300
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
imp 3298 3305
imp 3306 89
* 1 127
= 5 3308
imp 2361 3309
imp 3307 3310
imp 3292 3311
* 845 272
s 3313
= 169 3314
imp 3315 89
all 3316
imp 3317 89
* 1 3314
+ 3319 17
= 279 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 3318 3325
imp 3326 89
imp 2361 1015
imp 3328 89
imp 3329 89
imp 3327 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 2361 1135
imp 2307 3339
imp 3338 3340
all 3341
* 845 279
s 3343
= 169 3344
imp 3345 89
all 3346
imp 3347 89
* 1 3344
+ 3349 17
= 304 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
imp 3348 3355
imp 3356 89
imp 3357 3330
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 2545 3339
imp 3365 3366
all 3367
all 3368
* 437 304
s 3370
= 169 3371
imp 3372 89
all 3373
imp 3374 89
* 1 3371
+ 3376 17
= 575 3377
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
imp 3375 3382
imp 3383 89
imp 2674 1015
imp 3385 89
imp 3386 89
imp 3384 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
* 234 272
s 3396
= 169 3397
imp 3398 89
all 3399
imp 3400 89
* 1 3397
+ 3402 17
= 279 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 3401 3408
imp 3409 89
= 868 127
imp 3411 89
all 3412
imp 3413 89
imp 3414 191
= 128 866
imp 3416 89
all 3417
imp 3418 89
= 1051 866
imp 912 1113
imp 3421 89
imp 3422 89
imp 3420 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3419 3437
imp 3438 89
imp 3415 3439
imp 3440 89
imp 3441 1135
imp 3410 3442
imp 3395 3443
all 3444
all 3445
all 3446
* 437 575
s 3448
= 169 3449
imp 3450 89
all 3451
imp 3452 89
* 1 3449
+ 3454 17
= 596 3455
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 3453 3460
imp 3461 89
imp 3462 1018
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
* 234 279
s 3471
= 169 3472
imp 3473 89
all 3474
imp 3475 89
* 1 3472
+ 3477 17
= 304 3478
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
imp 3476 3483
imp 3484 89
imp 3485 1136
imp 3470 3486
all 3487
all 3488
all 3489
all 3490
= 364 699
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
imp 696 3496
imp 3497 89
imp 3498 1018
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
= 575 1034
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
imp 1032 3511
imp 3512 89
imp 3513 1136
imp 3506 3514
all 3515
all 3516
all 3517
all 3518
all 3519
mp 1145 2928 2928
spec 1144 564 3521
spec 3520 436 3522
spec 3491 866 3523
spec 3447 306 3524
spec 3369 1 3525
spec 3342 112 3526
spec 3312 2942 3527
mp 2372 3528 2928
mp 3279 3529 2928
+ 865 867
= 3531 1
+ 51 51
+ 51 3533
+ 51 3534
+ 51 3535
+ 51 3536
+ 51 3537
+ 51 3538
+ 51 3539
+ 51 3540
= 1 2942
= 2942 1
+ 3540 51
= 3544 1
+ 3539 51
+ 51 3546
= 3547 216
= 3546 1
+ 3538 51
+ 51 3550
= 3551 216
= 3550 1
+ 3537 51
+ 51 3554
= 3555 216
= 3554 1
+ 3536 51
+ 51 3558
= 3559 216
= 3558 1
+ 3535 51
+ 51 3562
= 3563 216
= 3562 1
+ 3534 51
+ 51 3566
= 3567 216
= 3566 1
+ 3533 51
+ 51 3570
= 3571 216
+ 3533 1
+ 51 216
= 3573 3574
+ 51 5
+ 3576 1
+ 51 8
= 3577 3578
all 3579
spec 23 51 2928
spec 3580 51 3581
spec 3575 51 3582
refl 3571
law 3584
subst 3572 3570 3534 3583 3585
+ 3534 1
+ 51 3573
= 3587 3588
spec 3580 3533 3581
spec 3589 51 3590
subst 3569 3571 3535 3586 3591
refl 3567
law 3593
subst 3568 3566 3535 3592 3594
+ 3535 1
+ 51 3587
= 3596 3597
spec 3580 3534 3581
spec 3598 51 3599
subst 3565 3567 3536 3595 3600
refl 3563
law 3602
subst 3564 3562 3536 3601 3603
+ 3536 1
+ 51 3596
= 3605 3606
spec 3580 3535 3581
spec 3607 51 3608
subst 3561 3563 3537 3604 3609
refl 3559
law 3611
subst 3560 3558 3537 3610 3612
+ 3537 1
+ 51 3605
= 3614 3615
spec 3580 3536 3581
spec 3616 51 3617
subst 3557 3559 3538 3613 3618
refl 3555
law 3620
subst 3556 3554 3538 3619 3621
+ 3538 1
+ 51 3614
= 3623 3624
spec 3580 3537 3581
spec 3625 51 3626
subst 3553 3555 3539 3622 3627
refl 3551
law 3629
subst 3552 3550 3539 3628 3630
+ 3539 1
+ 51 3623
= 3632 3633
spec 3580 3538 3581
spec 3634 51 3635
subst 3549 3551 3540 3631 3636
refl 3547
law 3638
subst 3548 3546 3540 3637 3639
+ 3540 1
+ 51 3632
= 3641 3642
spec 3580 3539 3581
spec 3643 51 3644
subst 3545 3547 3541 3640 3645
s 3540
= 1 3544
+ 3540 0
s 3649
= 3650 193
add0 3540
law 3652
refl 3650
law 3654
subst 3651 3649 3540 3653 3655
addS 3540 0
law 3657
subst 3545 3650 3647 3656 3658
refl 3544
law 3660
subst 3648 3544 3647 3659 3661
= 2942 193
= 2941 1
s 3539
= 1 3546
+ 3539 0
s 3667
= 3668 193
add0 3539
law 3670
refl 3668
law 3672
subst 3669 3667 3539 3671 3673
addS 3539 0
law 3675
subst 3549 3668 3665 3674 3676
refl 3546
law 3678
subst 3666 3546 3665 3677 3679
= 2941 193
= 2940 1
s 3538
= 1 3550
+ 3538 0
s 3685
= 3686 193
add0 3538
law 3688
refl 3686
law 3690
subst 3687 3685 3538 3689 3691
addS 3538 0
law 3693
subst 3553 3686 3683 3692 3694
refl 3550
law 3696
subst 3684 3550 3683 3695 3697
= 2940 193
= 2939 1
s 3537
= 1 3554
+ 3537 0
s 3703
= 3704 193
add0 3537
law 3706
refl 3704
law 3708
subst 3705 3703 3537 3707 3709
addS 3537 0
law 3711
subst 3557 3704 3701 3710 3712
refl 3554
law 3714
subst 3702 3554 3701 3713 3715
= 2939 193
= 867 1
s 3536
= 1 3558
+ 3536 0
s 3721
= 3722 193
add0 3536
law 3724
refl 3722
law 3726
subst 3723 3721 3536 3725 3727
addS 3536 0
law 3729
subst 3561 3722 3719 3728 3730
refl 3558
law 3732
subst 3720 3558 3719 3731 3733
= 867 193
= 866 1
s 3535
= 1 3562
+ 3535 0
s 3739
= 3740 193
add0 3535
law 3742
refl 3740
law 3744
subst 3741 3739 3535 3743 3745
addS 3535 0
law 3747
subst 3565 3740 3737 3746 3748
refl 3562
law 3750
subst 3738 3562 3737 3749 3751
= 866 193
= 865 1
s 3534
= 1 3566
+ 3534 0
s 3757
= 3758 193
add0 3534
law 3760
refl 3758
law 3762
subst 3759 3757 3534 3761 3763
addS 3534 0
law 3765
subst 3569 3758 3755 3764 3766
refl 3566
law 3768
subst 3756 3566 3755 3767 3769
= 865 193
= 845 1
s 3533
= 1 3570
= 3570 1
+ 3533 0
s 3776
= 3777 193
add0 3533
law 3779
refl 3777
law 3781
subst 3778 3776 3533 3780 3782
addS 3533 0
law 3784
subst 3775 3777 3773 3783 3785
refl 3570
law 3787
subst 3774 3570 3773 3786 3788
= 845 193
= 1 3533
= 3533 1
+ 51 0
s 3793
= 3794 193
add0 51
law 3796
refl 3794
law 3798
subst 3795 3793 51 3797 3799
addS 51 0
law 3801
subst 3792 3794 306 3800 3802
refl 3533
law 3804
subst 3791 3533 306 3803 3805
refl 845
law 3807
subst 3790 306 3533 3806 3808
subst 3772 3773 3570 3789 3809
subst 3772 3570 3534 3583 3810
refl 865
law 3812
subst 3771 845 3534 3811 3813
subst 3754 3755 3566 3770 3814
subst 3754 3566 3535 3592 3815
refl 866
law 3817
subst 3753 865 3535 3816 3818
subst 3736 3737 3562 3752 3819
subst 3736 3562 3536 3601 3820
refl 867
law 3822
subst 3735 866 3536 3821 3823
subst 3718 3719 3558 3734 3824
subst 3718 3558 3537 3610 3825
refl 2939
law 3827
subst 3717 867 3537 3826 3828
subst 3700 3701 3554 3716 3829
subst 3700 3554 3538 3619 3830
refl 2940
law 3832
subst 3699 2939 3538 3831 3833
subst 3682 3683 3550 3698 3834
subst 3682 3550 3539 3628 3835
refl 2941
law 3837
subst 3681 2940 3539 3836 3838
subst 3664 3665 3546 3680 3839
subst 3664 3546 3540 3637 3840
refl 2942
law 3842
subst 3663 2941 3540 3841 3843
subst 3543 3647 3544 3662 3844
subst 3543 3544 3541 3646 3845
subst 3542 2942 3541 3846 3843
+ 3535 3537
= 3848 1
+ 3534 3537
+ 51 3850
= 3851 216
= 3850 1
+ 3533 3537
+ 51 3854
= 3855 216
spec 3575 3537 3582
refl 3855
law 3858
subst 3856 3854 3539 3857 3859
spec 3589 3537 3590
subst 3853 3855 3540 3860 3861
refl 3851
law 3863
subst 3852 3850 3540 3862 3864
spec 3598 3537 3599
subst 3849 3851 3541 3865 3866
+ 3535 867
= 3868 3596
refl 3868
law 3870
subst 3869 867 3537 3826 3871
+ 1 867
= 3531 3873
refl 3531
law 3875
subst 3874 865 3535 3816 3876
subst 3532 3868 3848 3872 3877
subst 3532 3848 3541 3867 3878
subst 3532 3541 2942 3847 3879
+ 866 1
= 3881 306
imp 3882 89
all 3883
imp 3884 89
= 867 0
imp 3885 3886
= 307 865
imp 3888 89
all 3889
imp 3890 89
= 2317 865
= 169 865
imp 3893 89
all 3894
imp 3895 89
imp 3896 359
all 3897
all 3898
s 1002
= 363 3900
imp 3901 89
all 3902
imp 3903 89
* 1 3900
+ 3905 251
= 17 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3904 3911
imp 3912 89
imp 3913 89
imp 3899 3914
imp 3915 89
imp 3916 89
imp 319 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
* 59 867
= 3926 17
imp 3927 89
imp 464 3928
imp 3929 89
imp 3930 89
imp 2337 3931
imp 3932 89
imp 3933 89
imp 3925 3934
imp 3935 89
imp 3936 89
imp 3892 3937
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
imp 3891 3951
imp 3952 89
imp 3887 3953
imp 3954 89
= 3881 51
imp 3956 89
all 3957
imp 3958 89
= 865 0
imp 3959 3960
= 216 865
imp 3962 89
all 3963
imp 3964 89
+ 51 112
= 3966 865
= 169 51
imp 3968 89
all 3969
imp 3970 89
imp 3971 359
all 3972
all 3973
* 306 5
s 3975
= 400 3976
imp 3977 89
all 3978
imp 3979 89
* 1 3976
+ 3981 127
= 17 3982
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
imp 3980 3987
imp 3988 89
imp 3989 89
imp 3974 3990
imp 3991 89
imp 3992 89
imp 319 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
* 59 865
= 4002 17
imp 4003 89
imp 464 4004
imp 4005 89
imp 4006 89
imp 4001 4007
imp 4008 89
imp 4009 89
imp 3925 4010
imp 4011 89
imp 4012 89
imp 3967 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 3965 4027
imp 4028 89
imp 3961 4029
imp 4030 89
imp 3885 191
imp 3925 2340
imp 4033 89
imp 4034 89
imp 3892 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 3891 4049
imp 4050 89
imp 4032 4051
imp 4052 89
+ 865 1
= 4054 0
imp 2311 4055
+ 865 127
* 59 4057
= 4058 17
imp 4059 89
imp 464 4060
imp 4061 89
imp 4062 89
imp 2337 4063
imp 4064 89
imp 4065 89
imp 912 4066
imp 4067 89
imp 4068 89
imp 2318 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 2316 4083
imp 4084 89
imp 4056 4085
imp 4086 89
imp 4053 4087
imp 4031 4088
imp 3959 1151
imp 4001 1223
imp 4091 89
imp 4092 89
imp 3925 4093
imp 4094 89
imp 4095 89
imp 3967 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 3965 4110
imp 4111 89
imp 4090 4112
imp 4113 89
imp 2311 1323
imp 2337 1371
imp 4116 89
imp 4117 89
imp 912 4118
imp 4119 89
imp 4120 89
imp 2318 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 2316 4135
imp 4136 89
imp 4115 4137
imp 4138 89
imp 4053 4139
imp 4114 4140
all 4141
= 3881 112
imp 4143 89
all 4144
imp 4145 89
imp 4146 1151
= 113 865
imp 4148 89
all 4149
imp 4150 89
= 1157 865
imp 3925 1226
imp 4153 89
imp 4154 89
imp 4152 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
all 4167
imp 4168 89
imp 4151 4169
imp 4170 89
imp 4147 4171
imp 4172 89
= 3881 232
imp 4174 89
all 4175
imp 4176 89
imp 4177 191
= 233 865
imp 4179 89
all 4180
imp 4181 89
= 1257 865
imp 3925 1296
imp 4184 89
imp 4185 89
imp 4183 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4182 4200
imp 4201 89
imp 4178 4202
imp 4203 89
= 868 232
imp 4205 89
all 4206
imp 4207 89
imp 4208 1323
= 233 866
imp 4210 89
all 4211
imp 4212 89
= 1257 866
imp 912 1374
imp 4215 89
imp 4216 89
imp 4214 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4213 4231
imp 4232 89
imp 4209 4233
imp 4234 89
imp 4204 4235
imp 4173 4236
all 4237
all 4238
mp 1401 2928 2928
spec 1400 865 4240
spec 4239 51 4241
spec 4142 865 4242
spec 4089 867 4243
imp 3959 191
imp 4001 470
imp 4246 89
imp 4247 89
imp 3925 4248
imp 4249 89
imp 4250 89
imp 3967 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 3965 4265
imp 4266 89
imp 4245 4267
imp 4268 89
+ 51 845
= 4270 1
= 1 865
subst 4272 865 3535 3816 3813
= 4270 216
refl 4270
law 4275
subst 4274 845 3534 3811 4276
subst 4271 3535 865 4273 4277
= 4054 51
imp 4279 89
all 4280
imp 4281 89
= 845 0
imp 4282 4283
= 216 845
imp 4285 89
all 4286
imp 4287 89
= 3966 845
= 169 845
imp 4290 89
all 4291
imp 4292 89
imp 4293 359
all 4294
all 4295
= 363 2384
imp 4297 89
all 4298
imp 4299 89
+ 2389 251
= 17 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
imp 4300 4306
imp 4307 89
imp 4308 89
imp 4296 4309
imp 4310 89
imp 4311 89
imp 319 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
* 59 845
= 4321 17
imp 4322 89
imp 464 4323
imp 4324 89
imp 4325 89
imp 4001 4326
imp 4327 89
imp 4328 89
imp 4320 4329
imp 4330 89
imp 4331 89
imp 4289 4332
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
imp 4343 89
all 4344
imp 4345 89
imp 4288 4346
imp 4347 89
imp 4284 4348
imp 4349 89
imp 4055 89
all 4351
imp 4352 89
imp 4353 2088
= 2 845
imp 4355 89
all 4356
imp 4357 89
= 2090 845
imp 4320 2158
imp 4360 89
imp 4361 89
imp 4359 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
all 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 4358 4376
imp 4377 89
imp 4354 4378
imp 4379 89
imp 4282 191
imp 4320 4248
imp 4382 89
imp 4383 89
imp 4289 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4288 4398
imp 4399 89
imp 4381 4400
imp 4401 89
= 216 0
imp 3959 4403
+ 51 127
* 59 4405
= 4406 17
imp 4407 89
imp 464 4408
imp 4409 89
imp 4410 89
imp 4001 4411
imp 4412 89
imp 4413 89
imp 3925 4414
imp 4415 89
imp 4416 89
imp 3967 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 3965 4431
imp 4432 89
imp 4404 4433
imp 4434 89
imp 4402 4435
imp 4380 4436
imp 4353 1151
imp 2149 1223
imp 4439 89
imp 4440 89
imp 4320 4441
imp 4442 89
imp 4443 89
imp 4359 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4358 4458
imp 4459 89
imp 4438 4460
imp 4461 89
imp 3959 1323
imp 4001 1371
imp 4464 89
imp 4465 89
imp 3925 4466
imp 4467 89
imp 4468 89
imp 3967 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 3965 4483
imp 4484 89
imp 4463 4485
imp 4486 89
imp 4402 4487
imp 4462 4488
all 4489
= 4054 112
imp 4491 89
all 4492
imp 4493 89
imp 4494 1151
= 113 845
imp 4496 89
all 4497
imp 4498 89
= 1157 845
imp 4320 1226
imp 4501 89
imp 4502 89
imp 4500 4503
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
imp 4499 4517
imp 4518 89
imp 4495 4519
imp 4520 89
= 4054 232
imp 4522 89
all 4523
imp 4524 89
imp 4525 191
= 233 845
imp 4527 89
all 4528
imp 4529 89
= 1257 845
imp 4320 1296
imp 4532 89
imp 4533 89
imp 4531 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4530 4548
imp 4549 89
imp 4526 4550
imp 4551 89
imp 4177 1323
imp 3925 1374
imp 4554 89
imp 4555 89
imp 4183 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
all 4568
imp 4569 89
imp 4182 4570
imp 4571 89
imp 4553 4572
imp 4573 89
imp 4552 4574
imp 4521 4575
all 4576
all 4577
spec 1400 845 4240
spec 4578 0 4579
spec 4490 51 4580
spec 4437 845 4581
spec 2179 845 2928
mp 4380 4582 4583
+ 51 306
= 4585 1
= 1 845
subst 4587 845 3534 3811 3808
= 4585 216
refl 4585
law 4590
subst 4589 306 3533 3806 4591
subst 4586 3534 845 4588 4592
+ 845 1
= 4594 51
imp 4595 89
all 4596
imp 4597 89
= 306 0
imp 4598 4599
= 216 306
imp 4601 89
all 4602
imp 4603 89
= 3966 306
= 363 847
imp 4606 89
all 4607
imp 4608 89
+ 852 251
= 17 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 4609 4615
imp 4616 89
imp 4617 89
imp 2325 4618
imp 4619 89
imp 4620 89
imp 319 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
* 59 306
= 4630 17
imp 4631 89
imp 464 4632
imp 4633 89
imp 4634 89
imp 4001 4635
imp 4636 89
imp 4637 89
imp 4629 4638
imp 4639 89
imp 4640 89
imp 4605 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4604 4655
imp 4656 89
imp 4600 4657
imp 4658 89
= 4594 0
imp 4660 89
all 4661
imp 4662 89
imp 4663 2088
= 2 306
imp 4665 89
all 4666
imp 4667 89
= 2090 306
imp 4629 2158
imp 4670 89
imp 4671 89
imp 4669 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4668 4686
imp 4687 89
imp 4664 4688
imp 4689 89
imp 4598 191
imp 4629 4248
imp 4692 89
imp 4693 89
imp 4605 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4604 4708
imp 4709 89
imp 4691 4710
imp 4711 89
imp 4282 4403
imp 4320 4414
imp 4714 89
imp 4715 89
imp 4289 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4288 4730
imp 4731 89
imp 4713 4732
imp 4733 89
imp 4712 4734
imp 4690 4735
imp 4663 1151
imp 4629 4441
imp 4738 89
imp 4739 89
imp 4669 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4668 4754
imp 4755 89
imp 4737 4756
imp 4757 89
imp 4282 1323
imp 4320 4466
imp 4760 89
imp 4761 89
imp 4289 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4288 4776
imp 4777 89
imp 4759 4778
imp 4779 89
imp 4712 4780
imp 4758 4781
all 4782
= 4594 112
imp 4784 89
all 4785
imp 4786 89
imp 4787 1151
= 113 306
imp 4789 89
all 4790
imp 4791 89
= 1157 306
imp 4629 1226
imp 4794 89
imp 4795 89
imp 4793 4796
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
imp 4792 4810
imp 4811 89
imp 4788 4812
imp 4813 89
= 4594 232
imp 4815 89
all 4816
imp 4817 89
imp 4818 191
= 233 306
imp 4820 89
all 4821
imp 4822 89
= 1257 306
imp 4629 1296
imp 4825 89
imp 4826 89
imp 4824 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 4823 4841
imp 4842 89
imp 4819 4843
imp 4844 89
imp 4525 1323
imp 4320 1374
imp 4847 89
imp 4848 89
imp 4531 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4530 4863
imp 4864 89
imp 4846 4865
imp 4866 89
imp 4845 4867
imp 4814 4868
all 4869
all 4870
spec 1400 306 4240
spec 4871 0 4872
spec 4783 51 4873
spec 4736 306 4874
spec 2179 306 2928
mp 4690 4875 4876
= 1 306
refl 306
law 4879
subst 4878 306 3533 3806 4880
= 307 51
imp 4882 89
all 4883
imp 4884 89
imp 4885 2088
= 216 51
imp 4887 89
all 4888
imp 4889 89
= 3966 51
= 363 3976
imp 4892 89
all 4893
imp 4894 89
+ 3981 251
= 17 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 4895 4901
imp 4902 89
imp 4903 89
imp 3974 4904
imp 4905 89
imp 4906 89
imp 319 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4001 2155
imp 4916 89
imp 4917 89
imp 4915 4918
imp 4919 89
imp 4920 89
imp 4891 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 4890 4935
imp 4936 89
imp 4886 4937
imp 4938 89
= 307 0
imp 4940 89
all 4941
imp 4942 89
imp 4943 2088
= 2 51
imp 4945 89
all 4946
imp 4947 89
= 2090 51
imp 4915 2158
imp 4950 89
imp 4951 89
imp 4949 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4948 4966
imp 4967 89
imp 4944 4968
imp 4969 89
imp 4885 191
imp 4915 4248
imp 4972 89
imp 4973 89
imp 4891 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4890 4988
imp 4989 89
imp 4971 4990
imp 4991 89
imp 4598 4403
imp 4629 4414
imp 4994 89
imp 4995 89
imp 4605 4996
imp 4997 89
imp 4998 89
all 4999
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
imp 4604 5010
imp 5011 89
imp 4993 5012
imp 5013 89
imp 4992 5014
imp 4970 5015
imp 4943 1151
imp 4915 4441
imp 5018 89
imp 5019 89
imp 4949 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 4948 5034
imp 5035 89
imp 5017 5036
imp 5037 89
imp 4598 1323
imp 4629 4466
imp 5040 89
imp 5041 89
imp 4605 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 4604 5056
imp 5057 89
imp 5039 5058
imp 5059 89
imp 4992 5060
imp 5038 5061
all 5062
= 307 112
imp 5064 89
all 5065
imp 5066 89
imp 5067 1151
= 113 51
imp 5069 89
all 5070
imp 5071 89
= 1157 51
imp 4915 1226
imp 5074 89
imp 5075 89
imp 5073 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
all 5088
imp 5089 89
imp 5072 5090
imp 5091 89
imp 5068 5092
imp 5093 89
= 307 232
imp 5095 89
all 5096
imp 5097 89
imp 5098 191
= 233 51
imp 5100 89
all 5101
imp 5102 89
= 1257 51
imp 4915 1296
imp 5105 89
imp 5106 89
imp 5104 5107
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
imp 5103 5121
imp 5122 89
imp 5099 5123
imp 5124 89
imp 4818 1323
imp 4629 1374
imp 5127 89
imp 5128 89
imp 4824 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 4823 5143
imp 5144 89
imp 5126 5145
imp 5146 89
imp 5125 5147
imp 5094 5148
all 5149
all 5150
spec 1400 51 4240
spec 5151 0 5152
spec 5063 51 5153
spec 5016 51 5154
spec 2179 51 2928
mp 4970 5155 5156
spec 2231 51 2928
mp 4939 5157 5158
subst 4712 3533 306 4881 5159
mp 4659 4877 5160
subst 4402 4585 845 4593 5161
mp 4350 4584 5162
subst 4269 4270 865 4278 5163
mp 4031 4244 5164
+ 845 845
= 5166 1
= 1 867
subst 5168 867 3537 3826 3823
+ 3534 3534
= 5170 1
+ 3533 3534
+ 51 5172
= 5173 216
spec 3575 3534 3582
refl 5173
law 5176
subst 5174 5172 3536 5175 5177
spec 3589 3534 3590
subst 5171 5173 3537 5178 5179
+ 3534 845
= 5181 3587
refl 5181
law 5183
subst 5182 845 3534 3811 5184
+ 1 845
= 5166 5186
refl 5166
law 5188
subst 5187 845 3534 3811 5189
subst 5167 5181 5170 5185 5190
subst 5167 5170 3537 5180 5191
subst 5167 3537 867 5169 5192
= 4054 306
imp 5194 89
all 5195
imp 5196 89
imp 5197 4283
= 307 845
imp 5199 89
all 5200
imp 5201 89
= 2317 845
imp 2337 4326
imp 5204 89
imp 5205 89
imp 4320 5206
imp 5207 89
imp 5208 89
imp 5203 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5202 5223
imp 5224 89
imp 5198 5225
imp 5226 89
imp 5197 191
imp 4320 2340
imp 5229 89
imp 5230 89
imp 5203 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5202 5245
imp 5246 89
imp 5228 5247
imp 5248 89
imp 3885 4660
+ 845 127
* 59 5251
= 5252 17
imp 5253 89
imp 464 5254
imp 5255 89
imp 5256 89
imp 2337 5257
imp 5258 89
imp 5259 89
imp 3925 5260
imp 5261 89
imp 5262 89
imp 3892 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 3891 5277
imp 5278 89
imp 5250 5279
imp 5280 89
imp 5249 5281
imp 4350 5282
imp 4282 1151
imp 4320 4093
imp 5285 89
imp 5286 89
imp 4289 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 4288 5301
imp 5302 89
imp 5284 5303
imp 5304 89
imp 3885 1323
imp 3925 4118
imp 5307 89
imp 5308 89
imp 3892 5309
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
imp 3891 5323
imp 5324 89
imp 5306 5325
imp 5326 89
imp 5249 5327
imp 5305 5328
all 5329
spec 4578 51 4579
spec 5330 845 5331
spec 5283 845 5332
mp 4350 5333 5162
+ 306 51
= 5335 1
+ 1 51
= 5335 5337
refl 5335
law 5339
subst 5338 306 3533 3806 5340
subst 5336 3570 3534 3583 5341
subst 5336 3534 845 4588 5342
= 4594 306
imp 5344 89
all 5345
imp 5346 89
imp 5347 2088
= 307 306
imp 5349 89
all 5350
imp 5351 89
= 2317 306
imp 2337 2155
imp 5354 89
imp 5355 89
imp 4629 5356
imp 5357 89
imp 5358 89
imp 5353 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5352 5373
imp 5374 89
imp 5348 5375
imp 5376 89
imp 5347 191
imp 4629 2340
imp 5379 89
imp 5380 89
imp 5353 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 5352 5395
imp 5396 89
imp 5378 5397
imp 5398 89
imp 5197 4940
+ 306 127
* 59 5401
= 5402 17
imp 5403 89
imp 464 5404
imp 5405 89
imp 5406 89
imp 2337 5407
imp 5408 89
imp 5409 89
imp 4320 5410
imp 5411 89
imp 5412 89
imp 5203 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5202 5427
imp 5428 89
imp 5400 5429
imp 5430 89
imp 5399 5431
imp 4659 5432
imp 4598 1151
imp 4629 4093
imp 5435 89
imp 5436 89
imp 4605 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 4604 5451
imp 5452 89
imp 5434 5453
imp 5454 89
imp 5197 1323
imp 4320 4118
imp 5457 89
imp 5458 89
imp 5203 5459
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
imp 5202 5473
imp 5474 89
imp 5456 5475
imp 5476 89
imp 5399 5477
imp 5455 5478
all 5479
spec 4871 51 4872
spec 5480 306 5481
spec 5433 51 5482
mp 4659 5483 5160
spec 2231 306 2928
mp 5377 5484 5485
subst 5249 5335 845 5343 5486
mp 5227 5334 5487
subst 4053 5166 867 5193 5488
mp 3955 5165 5489
subst 2361 3531 2942 3880 5490
mp 3264 3530 5491
refl 1
law 5493
subst 3232 1 2950 5492 5494
refl 2951
law 5496
subst 3231 2950 1 5495 5497
subst 2960 2949 5 3229 5498
subst 2953 8 2951 5499 2928
intro 5500
mp 825 2928 2928
intro 5502
intro 5503
mp 2373 2928 5504
intro 5505
dne 5506
mp 825 5501 5507
intro 5508
mp 2372 2928 2928
intro 5510
intro 5511
mp 2373 2928 5512
intro 5513
dne 5514
mp 2372 5509 5515
intro 5516
mp 2374 2928 2928
intro 5518
intro 5519
mp 2376 2928 5520
intro 5521
dne 5522
mp 2374 5517 5523
intro 5524
mp 2292 2928 2928
intro 5526
intro 5527
mp 2376 2928 5528
intro 5529
dne 5530
mp 2292 5525 5531
intro 5532
mp 2377 5533 2928
mp 2952 2928 5534
intro 5535
gen 5536
mp 2379 2928 5537
intro 5538
dne 5539
mp 2945 2928 5540
intro 5541
gen 5542
mp 2382 2935 5543
intro 5544
dne 5545
intro 5546
intro 5547
intro 5548
intro 5549
gen 5550
gen 5551
gen 5552
gen 5553
gen 5554
gen 5555
intro 5556
intro 5557
intro 5558
intro 5559
intro 5560
spec 1977 1 2928
= 169 17
imp 5563 89
all 5564
imp 5565 89
imp 5566 2088
= 25 17
imp 5568 89
all 5569
imp 5570 89
= 1979 251
= 363 2014
imp 5573 89
all 5574
imp 5575 89
+ 2019 251
= 17 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 5576 5582
imp 5583 89
imp 5584 89
imp 2011 5585
imp 5586 89
imp 5587 89
imp 319 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 2039 2155
imp 5597 89
imp 5598 89
imp 5596 5599
imp 5600 89
imp 5601 89
imp 5572 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5571 5616
imp 5617 89
imp 5567 5618
imp 5619 89
* 52 51
= 5621 1
+ 5 0
= 5623 5
+ 17 0
= 5625 17
= 169 564
imp 5627 89
all 5628
imp 5629 89
imp 5630 359
all 5631
all 5632
* 252 5
s 5634
= 400 5635
imp 5636 89
all 5637
imp 5638 89
* 1 5635
+ 5640 127
= 17 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 5639 5646
imp 5647 89
imp 5648 89
imp 5633 5649
imp 5650 89
imp 5651 89
imp 319 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
= 233 218
imp 5661 89
all 5662
imp 5663 89
+ 223 112
= 17 5665
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
imp 5664 5670
imp 5671 89
imp 5672 89
imp 1409 5673
imp 5674 89
imp 5675 89
imp 319 5676
imp 5677 89
imp 5678 89
all 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
= 2150 5
= 233 112
imp 5686 89
all 5687
imp 5688 89
imp 5689 2088
= 113 112
imp 5691 89
all 5692
imp 5693 89
= 1157 436
imp 1217 2155
imp 5696 89
imp 5697 89
imp 2004 5698
imp 5699 89
imp 5700 89
imp 5695 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5694 5715
imp 5716 89
imp 5690 5717
imp 5718 89
imp 5685 5719
imp 5684 5720
imp 5660 5721
imp 5660 5722
imp 5626 5723
+ 112 0
= 5725 112
= 363 439
imp 5727 89
all 5728
imp 5729 89
+ 444 251
= 17 5731
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
imp 5730 5736
imp 5737 89
imp 5738 89
imp 435 5739
imp 5740 89
imp 5741 89
imp 319 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 563 89
imp 435 5751
imp 5752 89
imp 5753 89
imp 319 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
= 400 127
imp 5763 89
all 5764
imp 5765 89
imp 5766 2088
= 128 127
imp 5768 89
all 5769
imp 5770 89
= 1051 564
imp 1110 2155
imp 5773 89
imp 5774 89
imp 1182 5775
imp 5776 89
imp 5777 89
imp 5772 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5771 5792
imp 5793 89
imp 5767 5794
imp 5795 89
imp 2151 5796
imp 5684 5797
imp 5762 5798
imp 5750 5799
imp 5726 5800
all 5801
+ 127 0
= 5803 127
= 363 251
imp 5805 89
all 5806
imp 5807 89
imp 5808 2088
= 297 251
imp 5810 89
all 5811
imp 5812 89
= 303 302
imp 428 2155
imp 5815 89
imp 5816 89
imp 1076 5817
imp 5818 89
imp 5819 89
imp 5814 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5813 5834
imp 5835 89
imp 5809 5836
imp 5837 89
imp 2151 5838
imp 5684 5839
imp 2207 5840
imp 2125 5841
imp 5804 5842
all 5843
all 5844
= 2977 436
imp 5846 89
all 5847
imp 5848 89
imp 5849 2088
= 714 436
imp 5851 89
all 5852
imp 5853 89
= 719 697
= 363 764
imp 5856 89
all 5857
imp 5858 89
+ 769 251
= 17 5860
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
imp 5859 5865
imp 5866 89
imp 5867 89
imp 762 5868
imp 5869 89
imp 5870 89
imp 319 5871
imp 5872 89
imp 5873 89
all 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 789 2155
imp 5880 89
imp 5881 89
imp 5879 5882
imp 5883 89
imp 5884 89
imp 5855 5885
imp 5886 89
imp 5887 89
all 5888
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
imp 5854 5899
imp 5900 89
imp 5850 5901
imp 5902 89
imp 2151 5903
imp 464 5904
imp 2039 5905
imp 5596 5906
imp 5572 5907
all 5908
all 5909
all 5910
= 708 564
imp 5912 89
all 5913
imp 5914 89
imp 5915 2040
+ 564 1
= 5917 564
imp 5918 89
all 5919
imp 5920 89
+ 289 112
= 5922 289
= 400 730
imp 5924 89
all 5925
imp 5926 89
+ 735 127
= 17 5928
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
imp 5927 5933
imp 5934 89
imp 5935 89
imp 727 5936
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
imp 5947 2047
imp 5948 89
imp 5949 89
imp 755 5950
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
imp 5921 5967
imp 5968 89
imp 5916 5969
imp 5970 89
imp 466 5971
imp 464 5972
imp 1217 5973
imp 2004 5974
imp 5695 5975
all 5976
all 5977
all 5978
all 5979
= 1979 564
= 3052 436
imp 5982 89
all 5983
imp 5984 89
imp 5985 2040
= 714 302
imp 5987 89
all 5988
imp 5989 89
= 719 272
= 169 364
imp 5992 89
all 5993
imp 5994 89
imp 5995 359
all 5996
all 5997
s 575
* 5999 5
s 6000
= 363 6001
imp 6002 89
all 6003
imp 6004 89
* 1 6001
+ 6006 251
= 17 6007
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
imp 6005 6012
imp 6013 89
imp 6014 89
imp 5998 6015
imp 6016 89
imp 6017 89
imp 319 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
imp 6026 2050
imp 6027 89
imp 6028 89
imp 5991 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 5990 6043
imp 6044 89
imp 5986 6045
imp 6046 89
imp 466 6047
imp 464 6048
imp 2039 6049
imp 1182 6050
imp 5981 6051
all 6052
all 6053
all 6054
all 6055
all 6056
spec 2082 5 2928
spec 6057 5 6058
spec 5980 51 6059
spec 5911 0 6060
spec 5845 1 6061
spec 5802 1 6062
spec 5724 51 6063
add0 5
law 6065
mp 5624 6064 6066
mp 1937 6067 2928
mp 1937 6068 2928
mp 1421 6069 2928
* 5 51
* 6071 51
= 6072 1
spec 53 1 2928
= 6072 52
refl 5621
law 6076
subst 6075 52 1 6074 6077
subst 6073 52 1 6074 6078
mp 5622 6070 6079
mp 5620 2928 6080
intro 6081
gen 6082
mp 1976 5562 6083
intro 6084
dne 6085
gen 6086
mp 2232 5561 6087
intro 6088
imp 1406 2088
= 2 17
imp 6091 89
all 6092
imp 6093 89
= 2090 251
imp 5596 2158
imp 6096 89
imp 6097 89
imp 6095 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6094 6112
imp 6113 89
imp 6090 6114
imp 6115 89
* 55 51
= 6117 1
+ 0 5
= 6119 5
+ 0 17
= 6121 17
= 233 5635
imp 6123 89
all 6124
imp 6125 89
+ 5640 112
= 17 6127
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
imp 6126 6132
imp 6133 89
imp 6134 89
imp 5633 6135
imp 6136 89
imp 6137 89
imp 319 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
= 6117 5
= 233 0
imp 6148 89
all 6149
imp 6150 89
imp 6151 2088
= 2 112
imp 6153 89
all 6154
imp 6155 89
= 2090 436
imp 2004 2158
imp 6158 89
imp 6159 89
imp 6157 6160
imp 6161 89
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 6156 6174
imp 6175 89
imp 6152 6176
imp 6177 89
imp 6147 6178
imp 6146 6179
imp 1421 6180
imp 5660 6181
imp 6122 6182
= 2090 112
= 400 0
imp 6185 89
all 6186
imp 6187 89
imp 6188 2088
= 2 127
imp 6190 89
all 6191
imp 6192 89
= 2090 564
imp 1182 2158
imp 6195 89
imp 6196 89
imp 6194 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
imp 6193 6211
imp 6212 89
imp 6189 6213
imp 6214 89
imp 2151 6215
imp 464 6216
imp 2149 6217
imp 5750 6218
imp 6184 6219
all 6220
+ 0 127
= 6222 127
= 233 2100
imp 6224 89
all 6225
imp 6226 89
+ 2105 112
= 17 6228
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 6227 6233
imp 6234 89
imp 6235 89
imp 2098 6236
imp 6237 89
imp 6238 89
imp 319 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
= 363 0
imp 6248 89
all 6249
imp 6250 89
imp 6251 2088
= 2 251
imp 6253 89
all 6254
imp 6255 89
= 2090 302
imp 1076 2158
imp 6258 89
imp 6259 89
imp 6257 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 6256 6274
imp 6275 89
imp 6252 6276
imp 6277 89
imp 2151 6278
imp 6247 6279
imp 2149 6280
imp 2125 6281
imp 6223 6282
all 6283
all 6284
= 2977 0
imp 6286 89
all 6287
imp 6288 89
imp 6289 2088
= 2 436
imp 6291 89
all 6292
imp 6293 89
= 2090 697
imp 5879 2158
imp 6296 89
imp 6297 89
imp 6295 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6294 6312
imp 6313 89
imp 6290 6314
imp 6315 89
imp 2151 6316
imp 464 6317
imp 2149 6318
imp 5596 6319
imp 6095 6320
all 6321
all 6322
all 6323
= 708 0
imp 6325 89
all 6326
imp 6327 89
imp 6328 2040
= 2 564
imp 6330 89
all 6331
imp 6332 89
= 2090 289
imp 2149 2047
imp 6335 89
imp 6336 89
imp 755 6337
imp 6338 89
imp 6339 89
imp 6334 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 6333 6354
imp 6355 89
imp 6329 6356
imp 6357 89
imp 466 6358
imp 464 6359
imp 2149 6360
imp 2004 6361
imp 6157 6362
all 6363
all 6364
all 6365
all 6366
spec 6057 0 6058
spec 6367 51 6368
spec 6324 5 6369
spec 6285 1 6370
spec 6221 51 6371
spec 6183 1 6372
spec 3 5 2928
mp 6120 6373 6374
mp 1937 6375 2928
mp 1421 6376 2928
mp 1937 6377 2928
* 217 51
= 6379 1
= 6379 52
spec 56 1 2928
refl 6117
law 6383
subst 6381 55 1 6382 6384
subst 6380 52 1 6074 6385
mp 6118 6378 6386
mp 6116 2928 6387
intro 6388
gen 6389
mp 1976 5562 6390
intro 6391
dne 6392
gen 6393
mp 2180 6089 6394
intro 6395
spec 181 436 2928
= 3052 564
imp 6398 89
all 6399
imp 6400 89
= 5917 5
imp 6402 89
all 6403
imp 6404 89
= 3052 5
imp 6406 89
all 6407
imp 6408 89
imp 6405 6409
imp 6401 6410
+ 1190 1
= 6412 17
imp 6413 89
all 6414
imp 6415 89
= 6412 5
imp 6417 89
all 6418
imp 6419 89
imp 108 6420
imp 6416 6421
all 6422
spec 125 437 2928
spec 6423 251 6424
spec 6411 436 6425
mp 712 6426 2928
spec 716 112 2928
mp 1980 6428 2928
intro 6429
mp 718 6427 6430
mp 5915 6397 6431
intro 6432
dne 6433
intro 6434
mp 2041 2928 6435
+ 302 436
= 6437 697
= 233 1192
imp 6439 89
all 6440
imp 6441 89
+ 1197 112
= 17 6443
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
imp 6442 6448
imp 6449 89
imp 6450 89
imp 1189 6451
imp 6452 89
imp 6453 89
imp 319 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
* 59 564
= 6463 17
imp 6464 89
imp 6462 6465
imp 6466 89
imp 6467 89
imp 428 6468
imp 6469 89
imp 6470 89
imp 5879 6471
imp 6472 89
imp 6473 89
imp 6438 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
spec 2065 112 2928
+ 564 251
= 6487 302
= 708 403
imp 6489 89
all 6490
imp 6491 89
+ 408 564
= 17 6493
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 6492 6498
imp 6499 89
imp 6500 89
imp 399 6501
imp 6502 89
imp 6503 89
imp 319 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
= 233 2014
imp 6513 89
all 6514
imp 6515 89
+ 2019 112
= 17 6517
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
imp 6516 6522
imp 6523 89
imp 6524 89
imp 2011 6525
imp 6526 89
imp 6527 89
imp 319 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
* 59 436
= 6537 127
imp 6538 89
imp 6536 6539
imp 6540 89
imp 6541 89
imp 1110 6542
imp 6543 89
imp 6544 89
imp 6512 6545
imp 6546 89
imp 6547 89
imp 6488 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
spec 6483 17 2928
+ 436 127
= 6558 564
= 2977 1085
imp 6560 89
all 6561
imp 6562 89
+ 1090 436
= 17 6564
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
imp 6563 6569
imp 6570 89
imp 6571 89
imp 1083 6572
imp 6573 89
imp 6574 89
imp 319 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
* 70 251
= 6584 112
imp 6585 89
imp 6247 6586
imp 6587 89
imp 6588 89
imp 2004 6589
imp 6590 89
imp 6591 89
imp 6583 6592
imp 6593 89
imp 6594 89
imp 6559 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
spec 6554 5 2928
imp 2039 470
imp 6602 89
imp 6603 89
imp 2004 6604
imp 6605 89
imp 6606 89
imp 1980 6607
imp 6608 89
spec 6598 1 2928
mp 1980 2928 2928
mp 2004 2928 2928
mp 2039 2928 2928
mp 464 2928 2928
mp 466 6614 2928
intro 6615
mp 469 6613 6616
intro 6617
mp 6603 6612 6618
intro 6619
mp 6606 6611 6620
intro 6621
mp 6609 6610 6622
intro 6623
mp 6600 6601 6624
intro 6625
mp 6556 6557 6626
intro 6627
mp 6485 6486 6628
intro 6629
intro 6630
mp 2068 6436 6631
intro 6632
intro 6633
intro 6634
intro 6635
intro 6636
intro 6637
gen 6638
gen 6639
gen 6640
gen 6641
gen 6642
gen 6643
gen 6644
mp 2083 6396 6645
intro 6646
imp 250 89
imp 1944 6648
imp 6649 89
imp 6650 89
imp 319 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 1977 6662
all 6663
imp 5684 89
all 6665
imp 6666 89
ind 1977
spec 6665 51 2928
mp 1421 6669 2928
intro 6670
mp 6667 6668 6671
= 169 707
imp 6673 89
all 6674
imp 6675 89
imp 6676 359
all 6677
all 6678
s 252
* 6680 5
s 6681
= 233 6682
imp 6683 89
all 6684
imp 6685 89
* 1 6682
+ 6687 112
= 17 6688
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 6686 6693
imp 6694 89
imp 6695 89
imp 6679 6696
imp 6697 89
imp 6698 89
imp 319 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
spec 6708 58 2928
* 252 112
s 6712
+ 6713 1
= 6714 6682
imp 6715 89
all 6716
imp 6717 89
+ 6687 6712
= 17 6719
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 6718 6724
imp 6725 89
imp 6726 89
imp 6679 6727
imp 6728 89
imp 6729 89
imp 319 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
imp 6146 6738
spec 1973 5 2928
spec 6739 1 6740
mp 1937 6741 2928
mp 1971 6711 6742
intro 6743
mp 6710 2928 6744
intro 6745
gen 6746
mp 1976 2928 6747
intro 6748
dne 6749
intro 6750
gen 6751
mp 6664 6672 6752
mp 1978 6647 6753
intro 6754
* 252 127
s 6756
+ 6757 1
= 6758 6682
imp 6759 89
all 6760
imp 6761 89
+ 6687 6756
= 17 6763
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
imp 6762 6768
imp 6769 89
imp 6770 89
imp 6679 6771
imp 6772 89
imp 6773 89
imp 319 6774
imp 6775 89
imp 6776 89
all 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
= 169 2012
imp 6783 89
all 6784
imp 6785 89
imp 6786 359
all 6787
all 6788
* 437 251
s 6790
+ 6791 1
s 437
* 6793 5
s 6794
= 6792 6795
imp 6796 89
all 6797
imp 6798 89
* 1 6795
+ 6800 6790
= 17 6801
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
imp 6799 6806
imp 6807 89
imp 6808 89
imp 6789 6809
imp 6810 89
imp 6811 89
imp 319 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
= 7 1569
imp 6821 89
all 6822
imp 6823 89
* 1 1569
+ 6825 5
= 436 6826
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
imp 6824 6831
imp 6832 89
imp 6833 339
imp 6786 6834
all 6835
all 6836
imp 6837 89
imp 6808 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
all 6844
s 707
* 6846 5
s 6847
= 233 6848
imp 6849 89
all 6850
imp 6851 89
* 1 6848
+ 6853 112
= 17 6854
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
imp 6852 6859
imp 6860 89
= 169 1190
imp 6862 89
all 6863
imp 6864 89
imp 1699 339
imp 6865 6866
all 6867
all 6868
imp 6869 89
imp 6861 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
* 232 17
= 697 1858
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
imp 1856 6884
imp 6885 89
imp 6886 339
imp 1850 6887
all 6888
all 6889
imp 6890 89
imp 1846 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
all 6899
all 6900
spec 1881 5 2928
spec 6901 1 6902
spec 1879 232 6903
spec 6878 6879 6904
imp 6865 359
all 6906
all 6907
* 707 436
s 6909
+ 6910 1
= 6911 6848
imp 6912 89
all 6913
imp 6914 89
+ 6853 6909
= 17 6916
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 6915 6921
imp 6922 89
imp 6923 89
imp 6908 6924
imp 6925 89
imp 6926 89
imp 319 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
= 169 290
imp 6936 89
all 6937
imp 6938 89
imp 6939 359
all 6940
all 6941
* 2012 564
s 6943
+ 6944 1
s 2012
* 6946 5
s 6947
= 6945 6948
imp 6949 89
all 6950
imp 6951 89
* 1 6948
+ 6953 6943
= 17 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 6952 6959
imp 6960 89
imp 6961 89
imp 6942 6962
imp 6963 89
imp 6964 89
imp 319 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
= 112 312
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
imp 311 6978
imp 6979 89
= 251 332
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
imp 330 6985
imp 6986 89
= 251 351
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
imp 349 6992
imp 6993 89
imp 6987 6994
imp 6865 6995
all 6996
all 6997
= 112 6916
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
imp 6915 7003
imp 7004 89
imp 7005 89
imp 6998 7006
imp 7007 89
imp 7008 89
imp 6980 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
spec 6971 5 2928
spec 7012 1 2928
* 51 112
s 7017
= 307 7018
imp 7019 89
all 7020
imp 7021 89
* 1 7018
+ 7023 51
= 127 7024
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
imp 7022 7029
imp 7030 89
= 216 437
imp 7032 89
all 7033
imp 7034 89
= 216 707
imp 7036 89
all 7037
imp 7038 89
= 7 971
imp 7040 89
all 7041
imp 7042 89
+ 976 5
= 251 7044
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 7043 7049
imp 7050 89
s 1000
= 7 7052
imp 7053 89
all 7054
imp 7055 89
* 1 7052
+ 7057 5
= 112 7058
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
imp 7056 7063
imp 7064 89
imp 7051 7065
imp 7039 7066
spec 6836 0 2928
spec 7067 51 7068
spec 1425 251 2928
mp 7035 7069 7070
mp 7031 7071 2928
mp 319 2928 7072
= 5 564
imp 7074 89
* 343 251
s 7076
= 342 7077
imp 7078 89
all 7079
imp 7080 89
* 1 7077
+ 7082 340
= 436 7083
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
imp 7081 7088
imp 7089 89
+ 343 1
= 7091 2012
imp 7092 89
all 7093
imp 7094 89
+ 510 1
= 7096 1190
imp 7097 89
all 7098
imp 7099 89
* 510 436
s 7101
= 7 7102
imp 7103 89
all 7104
imp 7105 89
* 1 7102
+ 7107 5
= 564 7108
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 7106 7113
imp 7114 89
= 7 512
imp 7116 89
all 7117
imp 7118 89
+ 517 5
= 251 7120
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
imp 7119 7125
imp 7126 89
imp 7115 7127
imp 7100 7128
imp 1865 6833
imp 6939 7130
all 7131
spec 7132 6 2928
spec 7129 58 7133
= 233 5
imp 7135 89
all 7136
imp 7137 89
= 7096 6
imp 7139 89
all 7140
imp 7141 89
imp 7138 7142
spec 175 6 2928
spec 7143 564 7144
mp 432 7145 2928
mp 7095 7134 7146
= 233 697
imp 7148 89
all 7149
imp 7150 89
* 232 436
s 7152
= 7 7153
imp 7154 89
all 7155
imp 7156 89
* 1 7153
+ 7158 5
= 564 7159
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
imp 7157 7164
imp 7165 89
* 232 5
s 7167
+ 7168 1
= 7169 7102
imp 7170 89
all 7171
imp 7172 89
+ 7107 7167
= 564 7174
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
imp 7173 7179
imp 7180 89
imp 7166 7181
imp 7151 7182
* 343 564
s 7184
= 342 7185
imp 7186 89
all 7187
imp 7188 89
* 1 7185
+ 7190 340
= 302 7191
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
imp 7189 7196
imp 7197 89
imp 1865 7198
imp 2008 7199
all 7200
spec 7201 5 2928
spec 7183 1 7202
mp 432 7203 2928
all 7132
imp 1262 1898
all 7206
all 7207
= 233 1190
imp 7209 89
all 7210
imp 7211 89
imp 1792 7166
imp 7212 7213
imp 7208 7214
* 168 697
s 7216
= 7 7217
imp 7218 89
all 7219
imp 7220 89
* 1 7217
+ 7222 5
= 289 7223
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
imp 7221 7228
imp 7229 89
imp 7230 1865
imp 1333 7231
all 7232
all 7233
imp 6833 1865
imp 6939 7235
imp 7234 7236
all 7237
* 168 289
s 7239
= 7 7240
imp 7241 89
all 7242
imp 7243 89
* 1 7240
+ 7245 5
= 272 7246
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
imp 7244 7251
imp 7252 89
imp 7253 1897
imp 1684 7254
all 7255
all 7256
imp 1699 1897
imp 1905 7258
imp 7257 7259
all 7260
all 7261
* 168 272
s 7263
= 7 7264
imp 7265 89
all 7266
imp 7267 89
* 1 7264
+ 7269 5
= 279 7270
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
imp 7268 7275
imp 7276 89
= 289 1692
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
imp 1690 7282
imp 7283 89
imp 7277 7284
imp 1684 7285
all 7286
all 7287
= 302 1811
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 1809 7293
imp 7294 89
imp 7295 7230
imp 1905 7296
imp 7288 7297
all 7298
all 7299
all 7300
* 168 279
s 7302
= 7 7303
imp 7304 89
all 7305
imp 7306 89
* 1 7303
+ 7308 5
= 304 7309
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 7307 7314
imp 7315 89
imp 7316 1699
imp 1684 7317
all 7318
all 7319
imp 1912 7253
imp 1905 7321
imp 7320 7322
all 7323
all 7324
all 7325
all 7326
= 575 1890
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 1888 7332
imp 7333 89
imp 7334 1699
imp 1684 7335
all 7336
all 7337
= 279 1692
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
imp 1690 7343
imp 7344 89
imp 1912 7345
imp 1905 7346
imp 7338 7347
all 7348
all 7349
all 7350
all 7351
all 7352
spec 1921 251 2928
spec 7353 127 7354
spec 7327 112 7355
spec 7301 17 7356
spec 7262 707 7357
spec 7238 5 7358
spec 7215 1 7359
mp 7205 7360 2928
mp 6786 7361 2928
mp 339 7362 2928
mp 6833 7204 7363
mp 7090 7147 7364
intro 7365
= 25 302
imp 7367 89
all 7368
imp 7369 89
= 17 1
imp 7371 89
imp 7372 7138
imp 121 7373
spec 210 5 2928
spec 7374 564 7375
= 233 6
imp 7377 89
all 7378
imp 7379 89
imp 7380 121
spec 1457 5 2928
spec 7381 564 7382
mp 6786 7383 2928
mp 7370 7376 7384
mp 7075 7385 2928
mp 432 7366 7386
mp 358 2928 7387
intro 7388
* 6 17
s 7390
+ 7391 1
s 6
* 7393 127
s 7394
= 7392 7395
imp 7396 89
all 7397
imp 7398 89
* 1 7395
+ 7400 7390
= 251 7401
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
imp 7399 7406
imp 7407 89
subst 2961 5 564 2928 3228
+ 1192 1
* 1266 127
s 7411
= 7410 7412
imp 7413 89
all 7414
imp 7415 89
* 1 7412
+ 7417 1191
= 251 7418
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
imp 7416 7423
imp 7424 89
* 2012 112
s 7426
= 7 7427
imp 7428 89
all 7429
imp 7430 89
* 1 7427
+ 7432 5
= 127 7433
imp 7434 89
all 7435
imp 7436 89
imp 7437 89
imp 7431 7438
imp 7439 89
= 708 7427
imp 7441 89
all 7442
imp 7443 89
+ 7432 564
= 127 7445
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
imp 7444 7450
imp 7451 89
* 1190 127
s 7453
= 3052 7454
imp 7455 89
all 7456
imp 7457 89
* 1 7454
+ 7459 302
= 251 7460
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
imp 7458 7465
imp 7466 89
= 7 7454
imp 7468 89
all 7469
imp 7470 89
+ 7459 5
= 251 7472
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
imp 7471 7477
imp 7478 89
= 564 1
imp 7479 7480
imp 7467 7481
* 290 251
s 7483
= 169 7484
imp 7485 89
all 7486
imp 7487 89
* 1 7484
+ 7489 17
= 436 7490
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 7488 7495
imp 7496 89
= 7 7484
imp 7498 89
all 7499
imp 7500 89
+ 7489 5
= 436 7502
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
imp 7501 7507
imp 7508 89
imp 7509 104
imp 7497 7510
all 7511
= 169 7153
imp 7513 89
all 7514
imp 7515 89
+ 7158 17
= 564 7517
imp 7518 89
all 7519
imp 7520 89
imp 7521 89
imp 7516 7522
imp 7523 89
imp 7166 104
imp 7524 7525
all 7526
all 7527
= 302 264
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
imp 262 7533
imp 7534 89
= 302 1785
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
imp 1784 7540
imp 7541 89
imp 7542 104
imp 7535 7543
all 7544
all 7545
all 7546
spec 1798 112 2928
spec 7547 17 7548
spec 7528 564 7549
spec 7512 436 7550
spec 7482 1 7551
* 2012 251
s 7553
= 708 7554
imp 7555 89
all 7556
imp 7557 89
* 1 7554
+ 7559 564
= 436 7560
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
imp 7558 7565
imp 7566 89
= 3052 2012
imp 7568 89
all 7569
imp 7570 89
= 6412 1190
imp 7572 89
all 7573
imp 7574 89
* 1190 436
s 7576
= 7 7577
imp 7578 89
all 7579
imp 7580 89
* 1 7577
+ 7582 5
= 564 7583
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
imp 7581 7588
imp 7589 89
imp 7590 7479
imp 7575 7591
spec 7132 564 2928
spec 7592 436 7593
spec 92 707 2928
mp 7571 7594 7595
mp 7567 7596 2928
mp 7452 7552 7597
= 169 1613
imp 7599 89
all 7600
imp 7601 89
* 1 1613
+ 7603 17
= 251 7604
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
imp 7602 7609
imp 7610 89
subst 7611 5 564 2928 2928
mp 7440 7598 7612
subst 7425 436 1 7613 2928
subst 7408 564 5 7409 7614
mp 358 2928 7615
intro 7616
mp 7075 7389 7617
intro 7618
dne 7619
intro 7620
intro 7621
gen 7622
gen 7623
mp 6789 2928 7624
mp 6808 7625 2928
intro 7626
mp 6811 7073 7627
intro 7628
mp 6814 7016 7629
intro 7630
mp 7014 7015 7631
intro 7632
intro 7633
mp 6837 2928 2928
intro 7635
intro 7636
mp 6839 2928 7637
intro 7638
dne 7639
mp 6837 7634 7640
intro 7641
mp 6808 2928 2928
intro 7643
intro 7644
mp 6839 2928 7645
intro 7646
dne 7647
mp 6808 7642 7648
intro 7649
mp 6840 7650 2928
mp 6973 2928 7651
intro 7652
gen 7653
mp 6842 2928 7654
intro 7655
dne 7656
mp 6935 2928 7657
intro 7658
gen 7659
mp 6845 6905 7660
intro 7661
dne 7662
intro 7663
mp 1846 2928 2928
intro 7665
intro 7666
mp 1927 2928 7667
intro 7668
dne 7669
mp 1846 7664 7670
intro 7671
mp 1925 2928 2928
intro 7673
intro 7674
mp 1927 2928 7675
intro 7676
dne 7677
mp 1925 7672 7678
intro 7679
mp 1928 2928 2928
intro 7681
intro 7682
mp 1930 2928 7683
intro 7684
dne 7685
mp 1928 7680 7686
intro 7687
mp 319 2928 2928
intro 7689
intro 7690
mp 1930 2928 7691
intro 7692
dne 7693
mp 319 7688 7694
intro 7695
mp 1931 7696 2928
mp 6820 2928 7697
intro 7698
gen 7699
mp 1933 2928 7700
intro 7701
dne 7702
mp 6782 2928 7703
intro 7704
gen 7705
mp 1936 2928 7706
intro 7707
dne 7708
intro 7709
gen 7710
gen 7711
mp 1974 6755 7712
intro 7713
* 232 564
s 7715
= 7 7716
imp 7717 89
all 7718
imp 7719 89
* 1 7716
+ 7721 5
= 302 7722
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
imp 7720 7727
imp 7728 89
imp 7729 89
all 7730
imp 1897 89
all 7732
imp 7733 89
= 289 332
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
imp 330 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
all 7744
spec 1524 436 2928
spec 7745 251 7746
spec 7734 5 7747
= 169 7716
imp 7749 89
all 7750
imp 7751 89
+ 7721 17
= 302 7753
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
imp 7752 7758
imp 7759 89
* 234 302
s 7761
= 7 7762
imp 7763 89
all 7764
imp 7765 89
* 1 7762
+ 7767 5
= 697 7768
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 7766 7773
imp 7774 89
= 169 1572
imp 7776 89
all 7777
imp 7778 89
* 1 1572
+ 7780 17
= 436 7781
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 7779 7786
imp 7787 89
= 7 1572
imp 7789 89
all 7790
imp 7791 89
+ 7780 5
= 436 7793
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
imp 7792 7798
imp 7799 89
= 7 1028
imp 7801 89
all 7802
imp 7803 89
+ 1033 5
= 564 7805
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
imp 7804 7810
imp 7811 89
imp 7812 104
imp 1041 7813
* 252 564
s 7815
= 169 7816
imp 7817 89
all 7818
imp 7819 89
* 1 7816
+ 7821 17
= 302 7822
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
imp 7820 7827
imp 7828 89
= 7 7816
imp 7830 89
all 7831
imp 7832 89
+ 7821 5
= 302 7834
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 7833 7839
imp 7840 89
imp 7841 104
imp 7829 7842
all 7843
* 232 302
s 7845
= 169 7846
imp 7847 89
all 7848
imp 7849 89
* 1 7846
+ 7851 17
= 697 7852
imp 7853 89
all 7854
imp 7855 89
imp 7856 89
imp 7850 7857
imp 7858 89
= 7 7846
imp 7860 89
all 7861
imp 7862 89
+ 7851 5
= 697 7864
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
imp 7863 7869
imp 7870 89
imp 7871 104
imp 7859 7872
all 7873
all 7874
= 289 264
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
imp 262 7880
imp 7881 89
= 289 1785
imp 7883 89
all 7884
imp 7885 89
imp 7886 89
imp 1784 7887
imp 7888 89
imp 7889 104
imp 7882 7890
all 7891
all 7892
all 7893
spec 1798 251 2928
spec 7894 127 7895
spec 7875 17 7896
spec 7844 1 7897
spec 7814 5 7898
= 400 251
imp 7900 89
all 7901
imp 7902 89
imp 7775 7812
imp 7903 7904
imp 1850 7231
all 7906
spec 7907 17 2928
spec 7905 1 7908
mp 1256 7909 2928
mp 7729 7910 2928
mp 7800 7899 7911
mp 7788 7912 2928
subst 7775 1 5 7913 2928
mp 7760 2928 7914
intro 7915
gen 7916
mp 7731 7748 7917
intro 7918
dne 7919
intro 7920
intro 7921
intro 7922
gen 7923
gen 7924
gen 7925
gen 7926
gen 7927
gen 7928
gen 7929
mp 1922 7714 7930
intro 7931
imp 1552 1473
imp 1434 7933
all 7934
+ 251 17
+ 7936 1
= 7937 5
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
imp 7935 7942
imp 7943 89
imp 7944 89
imp 1434 7945
imp 7946 89
imp 7947 89
all 7948
+ 1157 1
= 7950 5
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
imp 1476 7955
imp 7956 89
imp 7957 89
imp 1434 7958
imp 7959 89
imp 7960 89
all 7961
imp 7962 89
spec 1486 113 2928
spec 7963 5 7964
imp 1897 339
imp 5630 7966
all 7967
all 7968
imp 7969 89
imp 5648 7970
imp 7971 89
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
all 7976
imp 7977 89
imp 1865 1818
imp 1850 7979
all 7980
all 7981
imp 7982 89
all 7983
= 297 5
imp 7985 89
all 7986
imp 7987 89
= 8 251
imp 7989 89
all 7990
imp 7991 89
imp 7992 1473
imp 1434 7993
all 7994
= 714 5
imp 7996 89
all 7997
imp 7998 89
imp 1897 1818
imp 5630 8000
all 8001
all 8002
imp 8003 89
all 8004
imp 8005 89
imp 7999 8006
imp 7995 8007
imp 1434 8008
imp 7230 1818
imp 1684 8010
all 8011
all 8012
imp 8013 89
all 8014
imp 8015 89
imp 6405 8016
imp 1476 8017
imp 1434 8018
all 8019
+ 302 1
= 8021 5
imp 8022 89
all 8023
imp 8024 89
= 272 1692
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
imp 1690 8030
imp 8031 89
imp 8032 1818
imp 1684 8033
all 8034
all 8035
imp 8036 89
all 8037
imp 8038 89
imp 8025 8039
imp 1476 8040
imp 1434 8041
all 8042
all 8043
spec 1831 127 2928
spec 8044 112 8045
spec 8020 17 8046
spec 8009 1 8047
mp 1434 8048 2928
mp 7935 8049 2928
= 297 7936
imp 8051 89
all 8052
imp 8053 89
= 714 1157
imp 8055 89
all 8056
imp 8057 89
imp 7954 7999
imp 8058 8059
= 5917 17
imp 8061 89
all 8062
imp 8063 89
imp 108 6405
imp 8064 8065
all 8066
+ 127 5
spec 125 127 2928
spec 8067 8068 8069
spec 8060 1 8070
= 8068 8068
spec 8052 5 2928
refl 8068
law 8074
mp 8072 8073 8075
intro 8076
mp 8054 8071 8077
mp 7941 8078 2928
mp 7988 8050 8079
imp 7230 339
imp 432 8081
all 8082
all 8083
imp 8084 89
imp 5738 8085
imp 8086 89
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
all 8091
imp 8092 89
= 400 6713
imp 8094 89
all 8095
imp 8096 89
* 1 6713
+ 8098 127
= 5 8099
imp 8100 89
all 8101
imp 8102 89
imp 8103 89
imp 8097 8104
imp 8105 89
= 127 6826
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
imp 6824 8111
imp 8112 89
= 112 6826
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
imp 6824 8118
imp 8119 89
imp 8113 8120
imp 5630 8121
all 8122
all 8123
imp 8124 89
imp 8106 8125
imp 8126 89
imp 8127 89
all 8128
imp 7992 1604
imp 1434 8130
all 8131
= 8 436
imp 8133 89
all 8134
imp 8135 89
imp 8136 1670
imp 1434 8137
all 8138
* 437 127
s 8140
= 169 8141
imp 8142 89
all 8143
imp 8144 89
* 1 8141
+ 8146 17
= 5 8147
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
imp 8145 8152
imp 8153 89
= 251 1692
imp 8155 89
all 8156
imp 8157 89
imp 8158 89
imp 1690 8159
imp 8160 89
imp 8161 1706
imp 432 8162
all 8163
all 8164
imp 8165 89
imp 8154 8166
imp 8167 89
imp 8168 89
all 8169
imp 8170 89
imp 1469 8171
imp 8139 8172
imp 1666 8173
imp 1469 1556
imp 1434 8175
all 8176
= 5 7781
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
imp 7779 8182
imp 8183 89
= 436 1858
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
imp 1856 8189
imp 8190 89
= 112 1858
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
imp 1856 8196
imp 8197 89
imp 8191 8198
imp 1684 8199
all 8200
all 8201
imp 8202 89
imp 8184 8203
imp 8204 89
imp 8205 89
all 8206
imp 8207 89
imp 1552 8208
imp 8177 8209
imp 1548 8210
all 8211
spec 1722 1 2928
spec 1721 5 8213
spec 8212 112 8214
spec 8174 17 8215
mp 1430 8216 2928
mp 8132 8217 2928
= 7950 17
imp 8219 89
all 8220
imp 8221 89
= 113 1157
imp 8223 89
all 8224
imp 8225 89
+ 564 127
= 128 8227
imp 8228 89
all 8229
imp 8230 89
+ 8227 1
= 8232 5
imp 8233 89
all 8234
imp 8235 89
imp 8236 1803
imp 8231 8237
= 297 17
imp 8239 89
all 8240
imp 8241 89
imp 108 7988
imp 8242 8243
all 8244
spec 125 17 2928
spec 8245 7936 8246
spec 8238 5 8247
+ 17 251
= 8249 7936
spec 8224 251 2928
+ 1 112
= 113 8252
spec 15 17 2928
spec 8253 251 8254
mp 8250 8251 8255
intro 8256
mp 8226 8248 8257
mp 8222 8258 2928
mp 117 8218 8259
= 2977 2100
imp 8261 89
all 8262
imp 8263 89
+ 2105 436
= 17 8265
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
imp 8264 8270
imp 8271 89
imp 7253 339
imp 2095 8273
all 8274
all 8275
imp 8276 89
imp 8272 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
spec 8283 1 2928
imp 1897 8120
imp 5630 8287
all 8288
all 8289
imp 8290 89
imp 8106 8291
imp 8292 89
spec 8088 17 2928
mp 8106 2928 2928
= 233 302
imp 8296 89
all 8297
imp 8298 89
= 251 7159
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
imp 7157 8304
imp 8305 89
= 127 7159
imp 8307 89
all 8308
imp 8309 89
imp 8310 89
imp 7157 8311
imp 8312 89
imp 8306 8313
imp 8299 8314
= 251 1858
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
imp 1856 8320
imp 8321 89
imp 8191 8322
imp 2095 8323
all 8324
spec 8325 5 2928
spec 8315 1 8326
mp 5630 8327 2928
* 232 697
s 8329
= 7 8330
imp 8331 89
all 8332
imp 8333 89
* 1 8330
+ 8335 5
= 289 8336
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
imp 8334 8341
imp 8342 89
imp 8343 8306
imp 8299 8344
imp 7253 8191
imp 2095 8346
all 8347
spec 8348 5 2928
spec 8345 1 8349
mp 5630 8350 2928
mp 1897 8351 2928
mp 8113 8328 8352
intro 8353
intro 8354
gen 8355
gen 8356
mp 8290 8295 8357
intro 8358
mp 8293 8294 8359
intro 8360
mp 8090 8286 8361
intro 8362
intro 8363
mp 8124 2928 2928
intro 8365
intro 8366
mp 8126 2928 8367
intro 8368
dne 8369
mp 8124 8364 8370
intro 8371
intro 8295
intro 8373
mp 8126 2928 8374
intro 8375
dne 8376
mp 8106 8372 8377
intro 8378
mp 8127 8379 2928
mp 8285 2928 8380
intro 8381
gen 8382
mp 8129 8260 8383
intro 8384
dne 8385
mp 8093 2928 8386
intro 8387
gen 8388
mp 7984 8080 8389
intro 8390
dne 8391
intro 8392
mp 7941 2928 2928
intro 8394
intro 8395
mp 7943 2928 8396
intro 8397
dne 8398
mp 7941 8393 8399
intro 8400
mp 7935 2928 2928
intro 8402
intro 8403
mp 7943 2928 8404
intro 8405
dne 8406
mp 7935 8401 8407
intro 8408
mp 7944 2928 2928
intro 8410
intro 8411
mp 7946 2928 8412
intro 8413
dne 8414
mp 7944 8409 8415
intro 8416
mp 1434 2928 2928
intro 8418
intro 8419
mp 7946 2928 8420
intro 8421
dne 8422
mp 1434 8417 8423
intro 8424
mp 7947 8425 2928
mp 7978 2928 8426
intro 8427
gen 8428
mp 7949 7965 8429
intro 8430
dne 8431
gen 8432
gen 8433
gen 8434
gen 8435
mp 1882 7932 8436
intro 8437
= 169 127
imp 8439 89
all 8440
imp 8441 89
imp 1865 8120
imp 8442 8443
all 8444
all 8445
imp 8446 89
all 8447
imp 8448 89
imp 1469 8449
all 8450
spec 8450 5 2928
spec 92 5 2928
mp 5571 8452 8453
intro 8454
= 169 234
imp 8456 89
all 8457
imp 8458 89
imp 8459 8443
all 8460
all 8461
imp 8462 89
all 8463
imp 8464 89
imp 1611 8465
imp 8450 8466
all 8467
imp 1406 1819
all 8469
all 8470
imp 8471 89
all 8472
imp 8473 89
imp 6094 8474
ind 8450
= 0 332
imp 8477 89
all 8478
imp 8479 89
imp 8480 89
imp 330 8481
imp 8482 89
imp 6833 8483
imp 1406 8484
all 8485
all 8486
spec 8472 0 2928
spec 181 5 2928
imp 97 7138
imp 6151 8490
= 400 17
imp 8492 89
all 8493
imp 8494 89
= 400 5
imp 8496 89
all 8497
imp 8498 89
imp 108 8499
imp 8495 8500
all 8501
spec 125 6 2928
spec 8502 0 8503
spec 8491 5 8504
mp 1406 8505 2928
spec 97 5 2928
mp 6094 8506 8507
mp 5566 8489 8508
intro 8509
dne 8510
intro 8511
intro 8512
gen 8513
gen 8514
mp 8487 8488 8515
intro 8516
intro 8517
mp 8475 8476 8518
mp 1469 2928 2928
= 169 252
imp 8521 89
all 8522
imp 8523 89
imp 1897 1706
imp 8524 8525
all 8526
all 8527
imp 8528 89
all 8529
imp 8530 89
imp 7166 89
all 8532
imp 1865 89
all 8534
imp 8535 89
= 697 332
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
imp 330 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
all 8546
spec 1524 251 2928
spec 8547 127 8548
spec 8536 5 8549
imp 7230 8198
imp 1941 8551
all 8552
all 8553
imp 8554 89
all 8555
imp 8556 89
* 234 251
s 8558
= 169 8559
imp 8560 89
all 8561
imp 8562 89
* 1 8559
+ 8564 17
= 5 8565
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
imp 8563 8570
imp 8571 89
imp 8322 8198
imp 1850 8573
all 8574
all 8575
imp 8576 89
imp 8572 8577
imp 8578 89
imp 8579 89
all 8580
= 216 251
imp 8582 89
all 8583
imp 8584 89
= 59 436
imp 8586 89
all 8587
imp 8588 89
imp 7992 8589
imp 1434 8590
all 8591
* 252 436
s 8593
= 169 8594
imp 8595 89
all 8596
imp 8597 89
* 1 8594
+ 8599 17
= 5 8600
imp 8601 89
all 8602
imp 8603 89
imp 8604 89
imp 8598 8605
imp 8606 89
= 436 1890
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
imp 1888 8612
imp 8613 89
= 112 1890
imp 8615 89
all 8616
imp 8617 89
imp 8618 89
imp 1888 8619
imp 8620 89
imp 8614 8621
imp 5630 8622
all 8623
all 8624
imp 8625 89
imp 8607 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 7992 8631
imp 8592 8632
imp 8585 8633
= 216 436
imp 8635 89
all 8636
imp 8637 89
= 59 564
imp 8639 89
all 8640
imp 8641 89
imp 1469 8642
imp 1434 8643
all 8644
= 5 7753
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
imp 7752 8650
imp 8651 89
= 564 7223
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 7221 8657
imp 8658 89
= 112 7223
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
imp 7221 8664
imp 8665 89
imp 8659 8666
imp 1684 8667
all 8668
all 8669
imp 8670 89
imp 8652 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 8136 8676
imp 8645 8677
imp 8638 8678
all 8679
= 302 1692
imp 8681 89
all 8682
imp 8683 89
imp 8684 89
imp 1690 8685
imp 8686 89
imp 8687 1706
imp 1684 8688
all 8689
all 8690
imp 8691 89
imp 1680 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 1469 8697
imp 1673 8698
imp 1666 8699
all 8700
all 8701
spec 1722 5 2928
spec 8702 112 8703
spec 8680 17 8704
spec 8634 1 8705
mp 1548 8706 2928
= 8 564
imp 8708 89
all 8709
imp 8710 89
imp 8711 8589
imp 1434 8712
spec 8713 1 2928
mp 1434 8714 2928
= 128 436
imp 8716 89
all 8717
imp 8718 89
= 25 251
imp 8720 89
all 8721
imp 8722 89
imp 7988 108
imp 8723 8724
spec 125 1 2928
spec 124 112 8726
spec 8725 251 8727
mp 1552 8728 2928
mp 8719 8729 2928
mp 8136 8715 8730
intro 8731
intro 8732
gen 8733
mp 1559 8707 8734
= 5917 127
imp 8736 89
all 8737
imp 8738 89
imp 8025 108
imp 7370 8740
spec 124 436 8726
spec 8741 112 8742
* 234 564
s 8744
= 7 8745
imp 8746 89
all 8747
imp 8748 89
* 1 8745
+ 8750 5
= 302 8751
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
imp 8749 8756
imp 8757 89
= 8 302
imp 8759 89
all 8760
imp 8761 89
imp 8758 8762
= 8 697
imp 8764 89
all 8765
imp 8766 89
imp 1897 8767
all 8768
= 8 289
imp 8770 89
all 8771
imp 8772 89
imp 7741 8773
all 8774
all 8775
spec 1727 436 2928
spec 8776 251 8777
spec 8769 17 8778
spec 8763 1 8779
mp 7166 8780 2928
mp 8711 8743 8781
mp 8739 8782 2928
mp 1552 8735 8783
imp 7253 8621
imp 6676 8785
all 8786
all 8787
imp 8788 89
all 8789
imp 8790 89
spec 8789 1 2928
= 5 251
imp 8793 89
= 233 564
imp 8795 89
all 8796
imp 8797 89
= 436 7864
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
imp 7863 8803
imp 8804 89
= 127 7864
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
imp 7863 8810
imp 8811 89
imp 8805 8812
imp 8798 8813
= 251 7223
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
imp 7221 8819
imp 8820 89
imp 8659 8821
imp 432 8822
all 8823
spec 8824 5 2928
spec 8814 1 8825
mp 1850 8826 2928
* 232 289
s 8828
= 7 8829
imp 8830 89
all 8831
imp 8832 89
* 1 8829
+ 8834 5
= 272 8835
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
imp 8833 8840
imp 8841 89
imp 8842 8805
imp 8798 8843
imp 7277 8659
imp 432 8845
all 8846
spec 8847 5 2928
spec 8844 1 8848
mp 1850 8849 2928
mp 7230 8850 2928
mp 8322 8827 8851
intro 8852
= 25 436
imp 8854 89
all 8855
imp 8856 89
spec 7374 251 7375
spec 7381 251 7382
mp 1941 8859 2928
mp 8857 8858 8860
mp 8794 8861 2928
mp 1850 8853 8862
mp 8198 2928 8863
intro 8864
* 6 302
s 8866
= 169 8867
imp 8868 89
all 8869
imp 8870 89
* 1 8867
+ 8872 17
= 127 8873
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
imp 8871 8878
imp 8879 89
subst 2961 5 251 2928 3228
* 437 697
s 8882
= 7 8883
imp 8884 89
all 8885
imp 8886 89
* 1 8883
+ 8888 5
= 289 8889
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
imp 8887 8894
imp 8895 89
* 707 302
s 8897
= 7 8898
imp 8899 89
all 8900
imp 8901 89
* 1 8898
+ 8903 5
= 127 8904
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
imp 8902 8909
imp 8910 89
= 400 8883
imp 8912 89
all 8913
imp 8914 89
+ 8888 127
= 289 8916
imp 8917 89
all 8918
imp 8919 89
imp 8920 89
imp 8915 8921
imp 8922 89
* 707 289
s 8924
= 363 8925
imp 8926 89
all 8927
imp 8928 89
* 1 8925
+ 8930 251
= 272 8931
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
imp 8929 8936
imp 8937 89
= 7 8925
imp 8939 89
all 8940
imp 8941 89
+ 8930 5
= 272 8943
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
imp 8942 8948
imp 8949 89
= 127 1
imp 8950 8951
imp 8938 8952
* 2012 272
s 8954
= 169 8955
imp 8956 89
all 8957
imp 8958 89
* 1 8955
+ 8960 17
= 279 8961
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
imp 8959 8966
imp 8967 89
= 7 8955
imp 8969 89
all 8970
imp 8971 89
+ 8960 5
= 279 8973
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
imp 8972 8978
imp 8979 89
imp 8980 104
imp 8968 8981
all 8982
* 232 279
s 8984
= 169 8985
imp 8986 89
all 8987
imp 8988 89
* 1 8985
+ 8990 17
= 304 8991
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
imp 8989 8996
imp 8997 89
= 7 8985
imp 8999 89
all 9000
imp 9001 89
+ 8990 5
= 304 9003
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
imp 9002 9008
imp 9009 89
imp 9010 104
imp 8998 9011
all 9012
all 9013
= 575 264
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
imp 262 9019
imp 9020 89
= 575 1785
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
imp 1784 9026
imp 9027 89
imp 9028 104
imp 9021 9029
all 9030
all 9031
all 9032
spec 1798 697 2928
spec 9033 302 9034
spec 9014 251 9035
spec 8983 112 9036
spec 8953 1 9037
mp 8923 9038 2928
mp 8896 9039 2928
subst 8911 112 1 9040 2928
intro 9041
* 6 289
s 9043
= 169 9044
imp 9045 89
all 9046
imp 9047 89
* 1 9044
+ 9049 17
= 272 9050
imp 9051 89
all 9052
imp 9053 89
imp 9054 89
imp 9048 9055
imp 9056 89
= 1 436
refl 251
law 9059
subst 9058 251 5 8881 9060
subst 9057 5 251 9061 2928
mp 8896 9042 9062
subst 8880 251 5 8881 9063
mp 8198 2928 9064
intro 9065
mp 8794 8865 9066
intro 9067
dne 9068
intro 9069
intro 9070
gen 9071
gen 9072
mp 8554 8792 9073
intro 9074
intro 9075
mp 8576 2928 2928
intro 9077
intro 9078
mp 8578 2928 9079
intro 9080
dne 9081
mp 8576 9076 9082
intro 9083
mp 8572 2928 2928
intro 9085
intro 9086
mp 8578 2928 9087
intro 9088
dne 9089
mp 8572 9084 9090
intro 9091
mp 8579 9092 2928
mp 8791 2928 9093
intro 9094
gen 9095
mp 8581 8784 9096
intro 9097
dne 9098
mp 8557 2928 9099
intro 9100
gen 9101
mp 8533 8550 9102
intro 9103
dne 9104
mp 8531 2928 9105
intro 9106
gen 9107
mp 8448 8520 9108
intro 9109
dne 9110
intro 9111
= 25 168
imp 9113 89
all 9114
imp 9115 89
imp 186 108
imp 9116 9117
spec 124 193 8726
spec 9118 17 9119
spec 102 1 2928
mp 102 9120 9121
mp 1611 9122 2928
mp 1469 9112 9123
intro 9124
intro 9125
gen 9126
mp 8468 8519 9127
mp 8451 8455 9128
intro 9129
intro 9130
intro 9131
gen 9132
gen 9133
gen 9134
gen 9135
mp 1832 8438 9136
intro 9137
+ 1643 5
= 9139 251
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
imp 1784 9144
imp 9145 89
+ 1643 17
= 9147 251
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
imp 262 9152
imp 9153 89
= 233 8559
imp 9155 89
all 9156
imp 9157 89
* 8559 1
+ 9159 112
= 9160 436
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
imp 9158 9165
imp 9166 89
= 7 8559
imp 9168 89
all 9169
imp 9170 89
+ 9159 5
= 9172 436
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
imp 9171 9177
imp 9178 89
imp 9179 7371
imp 9167 9180
* 8594 1
+ 9182 17
= 9183 564
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
imp 8598 9188
imp 9189 89
= 7 8594
imp 9191 89
all 9192
imp 9193 89
+ 9182 5
= 9195 564
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
imp 9194 9200
imp 9201 89
imp 9202 104
imp 9190 9203
all 9204
= 1755 302
imp 9206 89
all 9207
imp 9208 89
imp 9209 89
imp 1754 9210
imp 9211 89
= 1493 302
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
imp 1491 9217
imp 9218 89
imp 9219 104
imp 9212 9220
all 9221
all 9222
spec 1774 127 2928
spec 9223 325 9224
spec 9205 5 9225
spec 9181 1 9226
+ 8564 5
= 436 9228
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
imp 9171 9233
imp 9234 89
imp 9235 9179
* 1686 1
+ 9237 5
= 9238 564
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
imp 1690 9243
imp 9244 89
imp 1699 9245
all 9246
= 302 332
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
imp 330 9252
imp 9253 89
= 1507 302
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
imp 330 9259
imp 9260 89
imp 9254 9261
all 9262
all 9263
spec 1779 127 2928
spec 9264 112 9265
spec 9247 17 9266
spec 9236 5 9267
mp 271 9268 2928
mp 9154 9227 9269
spec 9236 1 9267
mp 1792 9271 2928
mp 9146 9270 9272
intro 9273
intro 9274
gen 9275
gen 9276
gen 9277
gen 9278
gen 9279
mp 1799 9138 9280
intro 9281
mp 330 2928 2928
intro 9283
intro 9284
mp 338 2928 9285
intro 9286
dne 9287
mp 330 2928 9288
mp 336 2928 2928
intro 9290
intro 9291
mp 338 2928 9292
intro 9293
dne 9294
spec 9149 1 2928
* 258 5
+ 9297 17
= 9298 1
= 1 251
refl 127
law 9301
subst 9300 127 332 2928 9302
= 9298 42
= 1643 263
spec 66 326 2928
spec 9305 1 9306
refl 1507
law 9308
subst 9304 1506 331 9307 9309
subst 9299 332 127 9303 9310
mp 1508 9296 9311
intro 9312
mp 9151 2928 9313
intro 9314
gen 9315
mp 335 9295 9316
intro 9317
dne 9318
mp 1511 9289 9319
intro 9320
intro 9321
gen 9322
gen 9323
gen 9324
gen 9325
mp 1780 9282 9326
intro 9327
imp 1741 89
all 9329
= 112 17
+ 1736 17
= 1737 9332
+ 1 127
= 9334 8252
= 127 112
imp 9335 9336
+ 1 251
= 9338 13
= 251 5
imp 9339 9340
all 9341
spec 46 112 2928
spec 9342 17 9343
spec 9337 1736 9344
* 252 17
+ 9346 127
= 9347 1
= 436 1
* 252 1
+ 9350 112
+ 9346 112
= 9351 9352
imp 1469 7371
imp 121 9354
spec 214 5 2928
spec 9355 1 9356
= 233 252
imp 9358 89
all 9359
imp 9360 89
= 400 437
imp 9362 89
all 9363
imp 9364 89
+ 5634 112
= 9366 436
+ 9350 127
= 9368 436
imp 9369 204
imp 9367 9370
imp 9365 9371
= 363 707
imp 9373 89
all 9374
imp 9375 89
+ 438 127
= 9377 564
* 437 1
+ 9379 251
= 9380 564
imp 9381 204
imp 9378 9382
imp 9376 9383
all 9384
= 2977 2012
imp 9386 89
all 9387
imp 9388 89
+ 2099 251
= 9390 302
* 707 1
+ 9392 17
= 9393 302
imp 9394 204
imp 9391 9395
imp 9389 9396
all 9397
all 9398
= 400 1190
imp 9400 89
all 9401
imp 9402 89
+ 2013 112
= 9404 697
* 2012 1
+ 9406 17
= 9407 697
imp 9408 204
imp 9405 9409
imp 9403 9410
all 9411
all 9412
all 9413
= 1737 289
= 1740 289
imp 9416 204
imp 9415 9417
imp 1735 9418
all 9419
all 9420
all 9421
all 9422
spec 1749 251 2928
spec 9423 127 9424
spec 9414 17 9425
spec 9399 112 9426
spec 9385 1 9427
spec 9372 5 9428
mp 9361 9429 2928
mp 1741 9430 2928
mp 1738 9431 2928
mp 108 9357 9432
= 363 437
imp 9434 89
all 9435
imp 9436 89
= 9347 436
= 9351 436
imp 9439 1469
imp 9438 9440
imp 9437 9441
= 2977 707
imp 9443 89
all 9444
imp 9445 89
+ 438 251
= 9447 564
+ 9379 127
= 9449 564
imp 9450 204
imp 9448 9451
imp 9446 9452
all 9453
= 708 2012
imp 9455 89
all 9456
imp 9457 89
+ 2099 436
= 9459 302
imp 9460 9395
imp 9458 9461
all 9462
all 9463
spec 9414 112 9425
spec 9464 17 9465
spec 9454 5 9466
spec 9442 1 9467
mp 1735 9468 2928
mp 1738 9469 2928
mp 1741 9470 2928
mp 204 9433 9471
subst 2961 5 1 9472 3228
subst 3232 1 5 9473 5494
refl 9332
law 9475
subst 9353 5 1 9474 9476
= 1 9366
refl 1740
law 9479
subst 9478 1740 251 2928 9480
subst 9349 1740 9332 9477 9481
subst 9348 251 9332 9482 2928
mp 9333 9345 9483
mp 9331 2928 9484
intro 9485
gen 9486
mp 9330 2928 9487
intro 9488
dne 9489
mp 37 2928 9490
intro 9491
gen 9492
mp 1758 2928 9493
intro 9494
dne 9495
intro 9496
mp 1766 2928 2928
intro 9498
intro 9499
mp 1768 2928 9500
intro 9501
dne 9502
mp 1766 9497 9503
intro 9504
mp 1491 2928 2928
intro 9506
intro 9507
mp 1768 2928 9508
intro 9509
dne 9510
mp 1491 9505 9511
intro 9512
mp 1769 9513 2928
intro 9514
mp 1759 2928 2928
intro 9516
intro 9517
mp 1761 2928 9518
intro 9519
dne 9520
mp 1759 9515 9521
intro 9522
mp 1754 2928 2928
intro 9524
intro 9525
mp 1761 2928 9526
intro 9527
dne 9528
mp 1754 9523 9529
intro 9530
mp 1762 9531 2928
intro 9532
intro 9533
gen 9534
gen 9535
gen 9536
gen 9537
mp 1775 9328 9538
intro 9539
s 9347
+ 9541 1
= 9542 9347
imp 9543 89
all 9544
imp 9545 89
spec 181 1737 2928
+ 9366 1
= 9548 9347
imp 9549 89
all 9550
imp 9551 89
= 9542 9366
imp 9553 89
all 9554
imp 9555 89
* 437 112
+ 9557 251
s 9558
+ 9559 1
* 437 17
+ 9561 127
= 9560 9562
imp 9563 89
all 9564
imp 9565 89
+ 9562 1
= 9567 5
imp 9568 89
all 9569
imp 9570 89
= 9560 5
imp 9572 89
all 9573
imp 9574 89
imp 9571 9575
imp 9566 9576
* 707 127
+ 9578 436
s 9579
+ 9580 1
= 9581 17
imp 9582 89
all 9583
imp 9584 89
= 9581 5
imp 9586 89
all 9587
imp 9588 89
imp 108 9589
imp 9585 9590
all 9591
s 1737
spec 125 9593 2928
spec 9592 1740 9594
spec 9577 1737 9595
+ 9346 252
+ 9597 1
= 9598 9366
imp 9599 89
all 9600
imp 9601 89
= 9542 9597
imp 9603 89
all 9604
imp 9605 89
+ 9557 437
= 9560 9607
imp 9608 89
all 9609
imp 9610 89
+ 9607 1
= 9612 5
imp 9613 89
all 9614
imp 9615 89
imp 9616 9575
imp 9611 9617
+ 1736 234
spec 9592 9619 9594
spec 9618 1740 9620
+ 9346 234
+ 9622 1
= 9623 9597
imp 9624 89
all 9625
imp 9626 89
= 9542 9622
imp 9628 89
all 9629
imp 9630 89
+ 9557 252
= 9560 9632
imp 9633 89
all 9634
imp 9635 89
+ 9632 1
= 9637 5
imp 9638 89
all 9639
imp 9640 89
imp 9641 9575
imp 9636 9642
+ 1736 232
spec 9592 9644 9594
spec 9643 9619 9645
= 9593 9644
= 9541 1
imp 9648 9575
spec 110 9593 2928
spec 9649 9644 9650
= 1 9622
addS 1736 112
law 9653
refl 9644
law 9655
subst 9652 9644 9593 9654 9656
mp 9647 9651 9657
mp 9631 9646 9658
+ 9346 1
= 9660 9346
imp 9661 89
all 9662
imp 9663 89
+ 9557 1
= 9665 9557
imp 9666 89
all 9667
imp 9668 89
= 363 5
imp 9670 89
all 9671
imp 9672 89
+ 9557 5
= 9637 9674
imp 9675 89
all 9676
imp 9677 89
imp 9673 9678
imp 9669 9679
+ 9578 1
= 9681 9578
imp 9682 89
all 9683
imp 9684 89
+ 9578 17
+ 9686 1
+ 9578 5
= 9687 9688
imp 9689 89
all 9690
imp 9691 89
imp 108 9692
imp 9685 9693
all 9694
+ 7553 1
= 9696 112
imp 9697 89
all 9698
imp 9699 89
+ 7553 17
+ 9701 1
= 9702 135
imp 9703 89
all 9704
imp 9705 89
imp 108 9706
imp 9700 9707
all 9708
all 9709
spec 144 1736 2928
spec 9710 1736 9711
spec 9695 232 9712
spec 9680 234 9713
spec 92 1736 2928
mp 9664 9714 9715
mp 1735 9716 2928
mp 9627 9659 9717
mp 9606 9621 9718
+ 5634 1
= 9720 9366
imp 9721 89
all 9722
imp 9723 89
= 9598 5634
imp 9725 89
all 9726
imp 9727 89
= 9612 9561
imp 9729 89
all 9730
imp 9731 89
+ 9561 1
= 9733 5
imp 9734 89
all 9735
imp 9736 89
imp 9737 9616
imp 9732 9738
+ 9578 707
+ 9740 1
= 9741 17
imp 9742 89
all 9743
imp 9744 89
= 9741 5
imp 9746 89
all 9747
imp 9748 89
imp 108 9749
imp 9745 9750
all 9751
spec 125 9619 2928
spec 9752 1739 9753
spec 9739 1740 9754
* 252 168
+ 9756 1
= 9757 5634
imp 9758 89
all 9759
imp 9760 89
= 9598 9756
imp 9762 89
all 9763
imp 9764 89
* 437 232
= 9612 9766
imp 9767 89
all 9768
imp 9769 89
+ 9766 1
= 9771 5
imp 9772 89
all 9773
imp 9774 89
imp 9775 9616
imp 9770 9776
* 234 6
spec 9752 9778 9753
spec 9777 1739 9779
= 9619 9778
= 9597 1
imp 9782 9616
spec 110 9619 2928
spec 9783 9778 9784
= 1 9756
mulS 234 5
law 9787
refl 9778
law 9789
subst 9786 9778 9619 9788 9790
mp 9781 9785 9791
mp 9765 9780 9792
= 363 252
imp 9794 89
all 9795
imp 9796 89
= 2977 437
imp 9798 89
all 9799
imp 9800 89
= 9771 438
imp 9802 89
all 9803
imp 9804 89
imp 7138 9805
imp 9801 9806
= 708 707
imp 9808 89
all 9809
imp 9810 89
* 707 17
+ 9812 1
= 9813 2099
imp 9814 89
all 9815
imp 9816 89
imp 108 9817
imp 9811 9818
all 9819
= 3052 112
imp 9821 89
all 9822
imp 9823 89
* 2012 17
+ 9825 1
= 9826 148
imp 9827 89
all 9828
imp 9829 89
imp 108 9830
imp 9824 9831
all 9832
all 9833
spec 157 234 2928
spec 9834 234 9835
spec 9820 6 9836
spec 9807 1 9837
spec 92 234 2928
mp 9797 9838 9839
mp 186 9840 2928
mp 9761 9793 9841
mp 9728 9755 9842
= 1740 1740
spec 9722 17 2928
mp 9844 9845 9480
intro 9846
mp 9724 9843 9847
mp 9602 9719 9848
mp 9556 9596 9849
= 1740 1737
= 9366 1
imp 9852 9571
spec 110 1740 2928
spec 9853 1737 9854
= 1 9347
refl 1737
law 9857
subst 9856 1737 251 2928 9858
subst 9852 251 1737 9859 2928
mp 9851 9855 9860
mp 9552 9850 9861
mp 9546 9547 9862
intro 9863
imp 204 89
spec 1730 1 2928
spec 1729 5 9866
mp 9865 9867 2928
mp 186 9864 9868
intro 9869
dne 9870
intro 9871
intro 9872
intro 9873
gen 9874
gen 9875
gen 9876
gen 9877
gen 9878
gen 9879
mp 1750 9540 9880
intro 9881
imp 3232 89
spec 210 1 2928
spec 209 5 9884
imp 1477 1469
spec 206 5 2928
spec 9886 1 9887
mp 200 9888 2928
mp 204 9885 9889
imp 7371 121
spec 110 5 2928
spec 9891 1 9892
subst 3232 1 5 2928 5494
mp 104 9893 9894
mp 108 2928 9895
intro 9896
mp 9883 9890 9897
intro 9898
gen 9899
gen 9900
mp 1731 9882 9901
intro 9902
+ 5 331
= 9904 127
spec 8721 331 2928
* 5 258
+ 17 9907
= 9908 1
= 25 42
spec 15 5 2928
spec 9910 331 9911
subst 9909 332 127 9303 9912
mp 9905 9906 9913
intro 9914
mp 8723 2928 9915
intro 9916
gen 9917
mp 335 9295 9918
intro 9919
dne 9920
intro 9921
gen 9922
gen 9923
gen 9924
gen 9925
mp 1728 9903 9926
intro 9927
= 7 127
imp 9929 89
all 9930
imp 9931 89
* 6 251
s 9933
* 9934 1
* 8559 17
s 9936
= 9935 9937
imp 9938 89
all 9939
imp 9940 89
imp 9932 9941
all 9942
imp 9943 89
all 9944
imp 204 1556
imp 1434 9946
all 9947
* 6 436
s 9949
* 9950 1
* 7153 17
s 9952
= 9951 9953
imp 9954 89
all 9955
imp 9956 89
imp 1611 9957
all 9958
imp 9959 89
all 9960
imp 9961 89
imp 9948 9962
imp 1548 9963
spec 1628 17 2928
spec 9964 5 9965
mp 1666 9966 2928
mp 1673 9967 2928
+ 8564 112
= 5 9969
imp 9970 89
all 9971
imp 9972 89
imp 9973 89
imp 9158 9974
imp 9975 89
imp 1865 8198
imp 1850 9977
all 9978
all 9979
imp 9980 89
imp 9976 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
s 9297
* 257 251
+ 9988 17
* 9987 9989
+ 251 9990
= 9991 264
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
imp 262 9996
imp 9997 89
* 8594 112
s 9999
* 8593 564
+ 10001 127
* 10000 10002
+ 564 10003
= 10004 1692
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
imp 1690 10009
imp 10010 89
imp 1699 10011
imp 1684 10012
all 10013
all 10014
imp 10015 89
imp 9998 10016
imp 10017 89
s 1506
* 325 127
+ 10020 5
* 10019 10021
+ 127 10022
spec 9984 10023 2928
= 25 257
imp 10025 89
all 10026
imp 10027 89
imp 121 7380
spec 175 5 2928
spec 10029 325 10030
= 128 257
imp 10032 89
all 10033
imp 10034 89
= 25 127
imp 10036 89
all 10037
imp 10038 89
= 113 251
imp 10040 89
all 10041
imp 10042 89
imp 7988 121
imp 10043 10044
= 128 17
imp 10046 89
all 10047
imp 10048 89
imp 108 1803
imp 10049 10050
all 10051
spec 125 5 2928
spec 10052 112 10053
spec 10045 325 10054
mp 10039 10055 2928
+ 970 1
= 10057 257
imp 10058 89
all 10059
imp 10060 89
= 128 970
imp 10062 89
all 10063
imp 10064 89
= 297 2946
imp 10066 89
all 10067
imp 10068 89
+ 2946 1
= 10070 5
imp 10071 89
all 10072
imp 10073 89
imp 10074 7988
imp 10069 10075
= 714 17
imp 10077 89
all 10078
imp 10079 89
imp 108 7999
imp 10080 10081
all 10082
spec 125 112 2928
spec 10083 7017 10084
spec 10076 325 10085
= 112 7017
imp 8951 7988
spec 110 112 2928
spec 10088 7017 10089
= 1 970
spec 56 112 2928
refl 7017
law 10093
subst 10091 7017 112 10092 10094
mp 10087 10090 10095
mp 10065 10086 10096
= 216 232
imp 10098 89
all 10099
imp 10100 89
= 216 234
imp 10102 89
all 10103
imp 10104 89
= 10070 1736
imp 10106 89
all 10107
imp 10108 89
imp 7988 10109
imp 10105 10110
= 216 252
imp 10112 89
all 10113
imp 10114 89
+ 1000 1
= 10116 5634
imp 10117 89
all 10118
imp 10119 89
imp 108 10120
imp 10115 10121
all 10122
= 10116 148
imp 10124 89
all 10125
imp 10126 89
imp 108 10127
imp 1666 10128
all 10129
all 10130
spec 157 51 2928
spec 10131 168 10132
spec 10123 112 10133
spec 10111 112 10134
spec 1425 17 2928
mp 10101 10135 10136
spec 92 112 2928
mp 5771 10137 10138
mp 10061 10097 10139
mp 10035 10056 10140
mp 10028 10031 10141
mp 262 2928 10142
* 1 10021
+ 10144 127
* 10145 326
+ 10146 5
= 10023 10147
spec 9993 10145 2928
s 1643
* 10150 9989
+ 251 10151
* 1 9989
+ 10153 251
* 10154 258
+ 10155 17
= 10152 10156
s 9159
* 8558 436
+ 10159 5
* 10158 10160
+ 436 10161
* 1 10160
+ 10163 436
* 10164 8559
+ 10165 5
= 10162 10166
all 10167
s 9182
* 8593 17
+ 10170 5
* 10169 10171
+ 17 10172
* 1 10171
+ 10174 17
* 10175 8594
+ 10176 5
= 10173 10177
all 10178
all 10179
spec 1641 325 2928
spec 10180 127 10181
spec 10168 5 10182
spec 10157 1 10183
mp 10148 10149 10184
intro 10185
mp 9995 10143 10186
intro 10187
mp 9998 2928 10188
= 9237 10003
imp 10190 89
all 10191
imp 10192 89
* 7716 1
= 10194 5
imp 10195 89
all 10196
imp 10197 89
+ 302 5
= 10199 7753
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
imp 7752 10204
imp 10205 89
imp 10198 10206
imp 7760 10207
+ 10159 112
* 9937 10209
= 169 7762
imp 10211 89
all 10212
imp 10213 89
+ 7767 17
= 697 10215
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
imp 10214 10220
imp 10221 89
* 7762 1
= 10223 5
imp 10224 89
all 10225
imp 10226 89
+ 697 5
= 10228 10215
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
imp 10214 10233
imp 10234 89
imp 10227 10235
imp 10222 10236
all 10237
= 169 8330
imp 10239 89
all 10240
imp 10241 89
+ 8335 17
= 289 10243
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
imp 10242 10248
imp 10249 89
* 8330 1
= 10251 5
imp 10252 89
all 10253
imp 10254 89
+ 289 5
= 10256 10243
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
imp 10242 10261
imp 10262 89
imp 10255 10263
imp 10250 10264
all 10265
all 10266
= 272 264
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
imp 262 10272
imp 10273 89
+ 272 5
= 10275 264
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
imp 262 10280
imp 10281 89
imp 1647 10282
imp 10274 10283
all 10284
all 10285
all 10286
spec 1661 436 2928
spec 10287 251 10288
spec 10267 5 10289
spec 10238 1 10290
spec 10208 10210 10291
mp 1699 10292 2928
= 9237 10000
imp 10294 89
all 10295
imp 10296 89
* 437 564
s 10298
* 10299 127
s 10300
= 10194 10301
imp 10302 89
all 10303
imp 10304 89
* 10301 5
= 10194 10306
imp 10307 89
all 10308
imp 10309 89
imp 10305 10310
= 10223 17
imp 10312 89
all 10313
imp 10314 89
= 10223 69
imp 10316 89
all 10317
imp 10318 89
imp 10315 10319
all 10320
spec 1454 9934 2928
spec 10321 9937 10322
spec 10311 10209 10323
= 7 436
imp 10325 89
all 10326
imp 10327 89
* 6 564
s 10329
* 10330 1
= 10331 10301
imp 10332 89
all 10333
imp 10334 89
imp 10328 10335
spec 10336 5 2928
mp 1684 10337 2928
mp 10297 10324 10338
mp 10193 10293 10339
intro 10340
intro 10341
gen 10342
gen 10343
mp 10015 10189 10344
intro 10345
mp 10018 10024 10346
intro 10347
mp 9986 2928 10348
intro 10349
gen 10350
mp 9945 9968 10351
intro 10352
dne 10353
intro 10354
intro 10355
intro 10356
gen 10357
gen 10358
gen 10359
gen 10360
mp 1723 9928 10361
intro 10362
mp 262 2928 2928
intro 10364
intro 10365
mp 270 2928 10366
intro 10367
dne 10368
mp 262 2928 10369
mp 268 2928 2928
intro 10371
intro 10372
mp 270 2928 10373
intro 10374
dne 10375
+ 436 17
= 10377 9969
imp 10378 89
all 10379
imp 10380 89
= 9159 17
imp 10382 89
all 10383
+ 8599 127
= 1051 10385
imp 10386 89
all 10387
imp 10388 89
* 8 8559
+ 10390 112
= 10377 10391
spec 10387 8 2928
* 18 8594
+ 10394 127
= 8252 10395
* 5 8559
+ 10397 112
= 1 564
refl 436
law 10400
subst 10399 436 10398 2928 10401
* 17 8594
+ 10403 127
+ 10404 1
= 10405 10395
= 1 112
* 8594 5
= 1 10408
refl 9159
law 10410
subst 10409 9159 17 2928 10411
refl 17
law 10413
subst 10407 17 9159 10412 10414
+ 10404 10408
= 10416 1
* 127 251
* 1 10418
* 1 251
* 5 10418
* 5 251
+ 10422 112
+ 10421 10423
+ 5 10424
+ 10420 10425
+ 10419 10426
+ 1 10427
= 1 10395
= 10395 1
+ 10421 10422
+ 5 10431
+ 10420 10432
+ 10419 10433
+ 1 10434
+ 10435 112
* 251 436
* 5 10437
* 5 436
* 17 10437
* 17 436
+ 10440 10441
+ 17 10442
+ 10439 10443
+ 10438 10444
+ 5 10445
+ 10446 127
= 10447 1
+ 10434 112
+ 1 10449
+ 10445 127
+ 5 10451
= 10452 8
= 10451 1
+ 10433 112
+ 10419 10455
+ 10444 127
+ 10438 10457
+ 10438 1
= 10458 10459
= 10457 1
+ 10432 112
+ 10420 10462
+ 10443 127
+ 10439 10464
+ 10439 1
= 10465 10466
= 10464 1
+ 10431 112
+ 5 10469
+ 10442 127
+ 17 10471
= 10472 25
+ 10442 1
+ 10441 1
+ 10440 10475
= 10474 10476
* 436 564
* 112 10478
+ 10479 5
+ 10480 1
+ 10479 8
= 10481 10482
all 10483
spec 23 10421 2928
spec 10484 10422 10485
spec 10477 112 10486
refl 10470
law 10488
subst 10473 10469 10424 10487 10489
+ 10443 1
+ 17 10474
= 10491 10492
+ 112 8
= 159 10494
all 10495
spec 23 5 2928
spec 10496 10431 10497
spec 10493 112 10498
subst 10468 10470 10425 10490 10499
refl 10463
law 10501
subst 10467 10462 10425 10500 10502
+ 10444 1
+ 10439 10491
= 10504 10505
* 17 564
+ 10507 5
+ 10508 1
+ 10507 8
= 10509 10510
all 10511
spec 23 10420 2928
spec 10512 10432 10513
spec 10506 112 10514
subst 10461 10463 10426 10503 10515
refl 10456
law 10517
subst 10460 10455 10426 10516 10518
+ 10445 1
+ 10438 10504
= 10520 10521
* 17 10478
+ 10523 5
+ 10524 1
+ 10523 8
= 10525 10526
all 10527
spec 23 10419 2928
spec 10528 10433 10529
spec 10522 112 10530
subst 10454 10456 10427 10519 10531
refl 10450
law 10533
subst 10453 10449 10427 10532 10534
+ 10446 1
+ 5 10520
= 10536 10537
spec 23 1 2928
spec 22 10434 10539
spec 10538 112 10540
subst 10448 10450 10428 10535 10541
= 10395 9334
= 10394 1
+ 10418 251
+ 51 10545
* 13 10546
+ 5 17
+ 10437 436
+ 51 10549
* 10548 10550
= 10551 1
+ 10419 10420
+ 1 10553
+ 10554 10432
+ 10438 10439
+ 5 10556
+ 10557 10443
= 10558 1
+ 10553 10432
+ 1 10560
+ 10556 10443
+ 5 10562
= 10563 8
+ 10556 1
+ 10438 10466
= 10565 10566
spec 10528 10420 10529
spec 10567 10432 10568
refl 10561
law 10570
subst 10564 10560 10434 10569 10571
+ 10557 1
+ 5 10565
= 10573 10574
spec 22 10553 10539
spec 10575 10432 10576
subst 10559 10561 10435 10572 10577
* 1 10546
* 5 10546
+ 10579 10580
* 5 10550
* 17 10550
+ 10582 10583
= 10584 1
+ 10554 10580
+ 10557 10583
= 10587 10573
= 10583 1
* 5 10545
+ 6071 10590
* 17 51
* 17 10549
+ 10592 10593
= 10594 1
+ 5 10590
+ 17 10593
= 10597 25
+ 10437 1
* 17 10599
+ 10440 70
= 10600 10601
* 112 8
+ 148 1443
= 10603 10604
all 10605
spec 74 5 2928
spec 10606 10418 10607
spec 10602 251 10608
refl 10596
law 10610
subst 10598 10590 10431 10609 10611
+ 1 10593
= 10594 10613
spec 53 5 2928
refl 10591
law 10616
subst 10614 6071 5 10615 10617
subst 10595 10596 10432 10612 10618
* 17 216
+ 10592 70
= 10620 10621
spec 10606 51 10607
spec 10622 10545 10623
subst 10589 10591 10432 10619 10624
refl 10586
law 10626
subst 10588 10580 10432 10625 10627
+ 1 10583
= 10584 10629
= 10582 1
* 1 10545
+ 52 10632
* 5 10549
+ 6071 10634
= 10635 1
+ 1 10632
+ 5 10634
= 10638 8
* 5 10599
+ 10438 59
= 10640 10641
spec 74 1 2928
spec 73 10418 10643
spec 10642 251 10644
refl 10637
law 10646
subst 10639 10632 10553 10645 10647
+ 1 10634
= 10635 10649
refl 10633
law 10651
subst 10650 52 1 6074 10652
subst 10636 10637 10554 10648 10653
* 5 216
+ 6071 59
= 10655 10656
spec 73 51 10643
spec 10657 10545 10658
subst 10631 10633 10554 10654 10659
refl 10581
law 10661
subst 10630 10579 10554 10660 10662
subst 10585 10586 10555 10628 10663
* 10548 1
+ 59 70
= 10665 10666
spec 80 1 2928
spec 79 5 10668
spec 10667 10546 10669
subst 10552 10581 10555 10664 10670
subst 10552 10555 10435 10578 10671
* 13 8559
* 10548 8594
= 10674 10665
= 8594 1
+ 10545 51
+ 10549 51
= 10678 1
+ 51 251
+ 10418 10680
+ 10437 216
+ 51 10599
= 10682 10683
+ 10478 8
+ 10478 1
+ 5 10686
= 10685 10687
all 10688
spec 34 10418 2928
spec 10689 51 10690
spec 10684 251 10691
+ 251 51
+ 10418 10693
+ 436 51
+ 10437 10695
= 10696 10599
+ 1 436
= 714 10698
spec 15 251 2928
spec 10699 51 10700
refl 10694
law 10702
subst 10697 10693 10680 10701 10703
+ 10549 1
+ 10437 714
= 10705 10706
+ 10478 5
+ 10708 1
= 10709 10685
all 10710
spec 23 10418 2928
spec 10711 251 10712
spec 10707 51 10713
subst 10679 10694 10681 10704 10714
subst 10679 10681 10546 10692 10715
s 10545
= 1 10678
+ 10545 0
s 10719
+ 10549 0
s 10721
= 10722 193
add0 10545
law 10724
refl 10720
law 10726
subst 10723 10719 10545 10725 10727
addS 10545 0
law 10729
subst 10679 10720 10717 10728 10730
refl 10677
law 10732
subst 10718 10677 10717 10731 10733
= 8594 193
= 8593 1
* 4405 251
* 10680 436
= 10738 1
+ 251 10418
spec 10699 10418 10700
+ 2946 10418
+ 2954 10437
+ 1 10437
= 10743 10744
spec 56 251 2928
refl 10742
law 10747
subst 10745 2946 251 10746 10748
* 10680 1
* 251 1
+ 55 10751
= 10750 10752
* 3576 1
+ 55 59
= 10754 10755
all 10756
spec 80 51 2928
spec 10757 127 10758
spec 10753 251 10759
subst 10739 10742 10740 10749 10760
subst 10739 10740 10545 10741 10761
* 1 436
= 8593 10763
= 252 1
+ 127 51
= 297 9338
spec 15 127 2928
spec 10767 51 10768
= 1 10693
= 10693 1
s 5803
+ 251 0
s 10773
= 10774 193
add0 127
law 10776
refl 10772
law 10778
subst 10775 5803 127 10777 10779
addS 127 0
law 10781
subst 10771 10772 234 10780 10782
refl 10766
law 10784
subst 10770 10766 234 10783 10785
subst 10765 10766 4405 10769 10786
refl 8558
law 10788
subst 10764 234 4405 10787 10789
subst 10736 10737 10545 10762 10790
refl 8559
law 10792
subst 10735 8558 10545 10791 10793
subst 10676 10717 10677 10734 10794
subst 10676 10677 10546 10716 10795
refl 10673
law 10797
subst 10675 8559 10546 10796 10798
= 10394 8599
spec 9910 1 9911
refl 10390
law 10802
subst 10800 8 13 10801 10803
subst 10544 10673 10547 10799 10804
subst 10544 10547 10435 10672 10805
refl 10391
law 10807
subst 10543 10390 10435 10806 10808
subst 10430 10436 10428 10542 10809
subst 10429 10391 10428 10810 10808
+ 10425 10554
+ 10441 127
+ 10440 10813
+ 17 10814
+ 10815 10557
= 10816 1
+ 10420 10424
+ 10419 10818
+ 1 10819
+ 5 10820
+ 10439 10814
+ 10438 10822
+ 5 10823
+ 17 10824
= 10825 1
+ 5 10819
+ 1 10827
+ 17 10823
+ 5 10829
= 10830 8
= 10829 1
+ 5 10818
+ 10419 10833
+ 17 10822
+ 10438 10835
= 10836 10459
+ 17 10466
+ 10439 25
= 10838 10839
+ 5 113
= 10494 10841
all 10842
spec 34 5 2928
spec 10843 10420 10844
spec 10840 10424 10845
refl 10834
law 10847
subst 10837 10833 10426 10846 10848
+ 17 10459
+ 10438 25
= 10850 10851
spec 10843 10419 10844
spec 10852 10818 10853
subst 10832 10834 10427 10849 10854
refl 10828
law 10856
subst 10831 10827 10427 10855 10857
spec 10843 1 10844
spec 32 10819 10859
subst 10826 10828 10428 10858 10860
+ 10424 10554
+ 5 10862
+ 10814 10557
+ 17 10864
= 10865 25
= 10864 1
+ 10420 10423
+ 10419 10868
+ 1 10869
+ 10421 10870
+ 10439 10813
+ 10438 10872
+ 5 10873
+ 10440 10874
= 10875 1
+ 10421 10869
+ 1 10877
+ 10440 10873
+ 5 10879
= 10880 8
= 10879 1
+ 10421 10868
+ 10419 10883
+ 10440 10872
+ 10438 10885
= 10886 10459
+ 10440 10466
+ 10440 1
+ 10439 10889
= 10888 10890
+ 10479 1
+ 5 10892
= 10482 10893
all 10894
spec 34 10421 2928
spec 10895 10420 10896
spec 10891 10423 10897
refl 10884
law 10899
subst 10887 10883 10818 10898 10900
+ 10440 10459
+ 10438 10889
= 10902 10903
spec 10895 10419 10896
spec 10904 10868 10905
subst 10882 10884 10819 10901 10906
refl 10878
law 10908
subst 10881 10877 10819 10907 10909
+ 10440 8
+ 5 10889
= 10911 10912
spec 10895 1 10896
spec 10913 10869 10914
subst 10876 10878 10820 10910 10915
+ 10423 10554
+ 10421 10917
+ 10813 10557
+ 10440 10919
= 10920 10889
= 10919 1
+ 10420 112
+ 10419 10923
+ 1 10924
+ 10422 10925
+ 10439 127
+ 10438 10927
+ 5 10928
+ 10441 10929
= 10930 1
+ 10422 10924
+ 1 10932
+ 10441 10928
+ 5 10934
= 10935 8
= 10934 1
+ 10422 10923
+ 10419 10938
+ 10441 10927
+ 10438 10940
= 10941 10459
+ 10441 10466
+ 10439 10475
= 10943 10944
* 112 564
+ 10946 8
+ 10946 1
+ 5 10948
= 10947 10949
all 10950
spec 34 10422 2928
spec 10951 10420 10952
spec 10945 112 10953
refl 10939
law 10955
subst 10942 10938 10868 10954 10956
+ 10441 10459
+ 10438 10475
= 10958 10959
spec 10951 10419 10952
spec 10960 10923 10961
subst 10937 10939 10869 10957 10962
refl 10933
law 10964
subst 10936 10932 10869 10963 10965
+ 10441 8
+ 5 10475
= 10967 10968
spec 10951 1 10952
spec 10969 10924 10970
subst 10931 10933 10870 10966 10971
+ 112 10554
+ 10422 10973
+ 127 10557
+ 10441 10975
= 10976 10475
= 10975 1
+ 112 10553
+ 1 10979
+ 127 10556
+ 5 10981
= 10982 8
= 10981 1
+ 112 10420
+ 10419 10985
+ 127 10439
+ 10438 10987
= 10988 10459
= 128 9334
spec 15 112 2928
spec 10990 10420 10991
refl 10986
law 10993
subst 10989 10985 10923 10992 10994
+ 127 10459
+ 10438 128
= 10996 10997
+ 251 8
+ 5 297
= 10999 11000
all 11001
spec 34 112 2928
spec 11002 10419 11003
spec 10998 10420 11004
subst 10984 10986 10924 10995 11005
refl 10980
law 11007
subst 10983 10979 10924 11006 11008
+ 127 8
+ 5 128
= 11010 11011
spec 11002 1 11003
spec 11012 10553 11013
subst 10978 10980 10925 11009 11014
refl 10974
law 11016
subst 10977 10973 10925 11015 11017
+ 10813 1
+ 10441 128
= 11019 11020
+ 10946 5
+ 11022 1
= 11023 10947
all 11024
spec 23 10422 2928
spec 11025 112 11026
spec 11021 10554 11027
subst 10922 10974 10926 11018 11028
subst 10922 10926 10870 10972 11029
refl 10918
law 11031
subst 10921 10917 10870 11030 11032
+ 10814 1
+ 10440 11019
= 11034 11035
spec 10484 10423 10485
spec 11036 10554 11037
subst 10867 10918 10871 11033 11038
subst 10867 10871 10820 10916 11039
refl 10863
law 11041
subst 10866 10862 10820 11040 11042
+ 10815 1
+ 17 11034
= 11044 11045
spec 10496 10424 10497
spec 11046 10554 11047
subst 10817 10863 10821 11043 11048
subst 10817 10821 10428 10861 11049
+ 10425 9159
+ 10815 10408
= 11052 11044
= 10408 1
* 10546 1
* 10550 5
= 11056 1
* 10545 1
+ 55 11058
* 10549 5
+ 217 11060
= 11061 1
+ 1 11058
+ 5 11060
= 11064 8
= 11060 1
* 10418 1
+ 11067 10751
* 10437 5
* 436 5
+ 11069 11070
= 11071 1
+ 10419 10751
+ 10438 11070
= 11074 10459
* 436 1
= 11076 10763
spec 66 251 2928
spec 11077 1 11078
refl 11073
law 11080
subst 11075 10751 10420 11079 11081
+ 1 11070
= 11071 11083
= 11069 1
* 127 10420
* 251 10439
= 11087 1
* 3308 251
* 10422 1
* 5 10751
= 11090 11091
spec 86 1 2928
spec 85 127 11093
spec 11092 251 11094
* 127 1
* 11096 251
* 251 5
* 11098 436
= 11099 10763
= 10751 10420
spec 66 127 2928
spec 11101 1 11102
refl 11097
law 11104
subst 11100 11096 3308 11103 11105
= 1 11099
* 11098 1
* 251 59
= 11108 11109
* 11070 1
* 436 59
= 11111 11112
all 11113
spec 86 127 2928
spec 11114 1 11115
spec 11110 251 11116
subst 11107 11097 11086 11117 11105
subst 11088 11097 11089 11106 11118
subst 11088 11089 10419 11095 11119
* 127 10751
* 251 11070
= 11122 10751
refl 11121
law 11124
subst 11123 10751 10420 11079 11125
* 10437 1
* 251 11076
= 11127 11128
spec 11114 251 11115
spec 11129 1 11130
subst 11085 11121 11086 11126 11131
subst 11085 11086 10419 11120 11132
refl 11068
law 11134
subst 11084 11067 10419 11133 11135
subst 11072 11073 10553 11082 11136
* 10549 1
+ 11127 11076
= 11138 11139
* 10708 1
* 10478 1
+ 11142 59
= 11141 11143
all 11144
spec 80 10418 2928
spec 11145 251 11146
spec 11140 1 11147
subst 11066 11068 10553 11137 11148
refl 11063
law 11150
subst 11065 11058 10553 11149 11151
+ 1 11060
= 11061 11153
refl 11059
law 11155
subst 11154 55 1 6382 11156
subst 11062 11063 10554 11152 11157
* 10550 1
+ 55 11138
= 11159 11160
spec 10757 10545 10758
spec 11161 1 11162
subst 11057 11059 10554 11158 11163
= 10408 64
subst 11165 8559 10546 10796 10411
subst 11054 11055 10554 11164 11166
refl 11051
law 11168
subst 11053 9159 10554 11167 11169
+ 1 10408
= 10416 11171
= 10404 1
= 10404 9334
= 10403 1
= 10403 70
refl 10397
law 11177
subst 11176 8559 10546 10796 11178
subst 11175 10580 10432 10625 11179
refl 10398
law 11181
subst 11174 10397 10432 11180 11182
subst 11173 10462 10425 10500 11183
+ 10398 9159
refl 11185
law 11186
subst 11172 10398 10425 11184 11187
subst 10417 11051 10812 11170 11188
subst 10417 10812 10428 11050 11189
subst 10417 10428 10391 10811 11190
subst 10406 9159 17 10415 11191
subst 10396 10398 436 10402 11192
mp 10392 10393 11193
intro 11194
mp 10389 2928 11195
intro 11196
gen 11197
mp 10384 2928 11198
intro 11199
dne 11200
mp 10381 2928 11201
intro 11202
gen 11203
mp 267 10376 11204
intro 11205
dne 11206
mp 1652 10370 11207
intro 11208
intro 11209
intro 11210
gen 11211
gen 11212
gen 11213
gen 11214
gen 11215
mp 1662 10363 11216
intro 11217
* 127 112
+ 11219 17
* 1833 11220
+ 112 11221
= 11222 1
* 5 112
* 1 11224
* 17 112
* 1 11226
* 112 112
* 17 11228
* 1 11229
+ 17 11226
+ 5 11231
+ 11230 11232
+ 11227 11233
+ 11225 11234
+ 64 11235
* 5 11220
+ 11237 112
* 11238 234
+ 11239 17
= 1 11240
= 11240 1
+ 11230 11231
+ 11227 11243
+ 11225 11244
+ 64 11245
+ 11246 5
* 5 17
* 17 127
* 5 11249
* 112 127
* 5 11251
* 127 127
* 112 11253
* 5 11254
+ 112 11251
+ 11255 11256
+ 11252 11257
+ 11250 11258
+ 11248 11259
+ 11260 17
= 11261 1
+ 11245 5
+ 64 11263
+ 11259 17
+ 11248 11265
+ 11248 1
= 11266 11267
= 11265 1
+ 11244 5
+ 11225 11270
+ 11258 17
+ 11250 11272
+ 11250 1
= 11273 11274
= 11272 1
+ 11243 5
+ 11227 11277
+ 11257 17
+ 11252 11279
+ 11252 1
= 11280 11281
= 11279 1
+ 11231 5
+ 11230 11284
+ 11256 17
+ 11255 11286
+ 11255 1
= 11287 11288
= 11286 1
+ 5 11226
+ 17 11291
+ 112 25
+ 17 113
= 11293 11294
all 11012
spec 34 17 2928
spec 11296 5 11297
spec 11295 11226 11298
+ 11226 5
+ 17 11300
+ 11251 17
+ 112 11302
= 11303 113
+ 11251 1
+ 1 11251
= 11305 11306
spec 15 11226 2928
spec 11307 5 11308
refl 11301
law 11310
subst 11304 11300 11291 11309 11311
+ 11256 1
+ 112 11305
= 11313 11314
+ 8068 1
= 11316 11010
all 11317
spec 23 17 2928
spec 11318 11226 11319
spec 11315 5 11320
subst 11290 11301 11292 11312 11321
subst 11290 11292 11232 11299 11322
refl 11285
law 11324
subst 11289 11284 11232 11323 11325
+ 11257 1
+ 11255 11313
= 11327 11328
* 251 251
* 127 11330
* 17 11331
+ 11332 5
+ 11333 1
+ 11332 8
= 11334 11335
all 11336
spec 23 11230 2928
spec 11337 11231 11338
spec 11329 5 11339
subst 11283 11285 11233 11326 11340
refl 11278
law 11342
subst 11282 11277 11233 11341 11343
+ 11258 1
+ 11252 11327
= 11345 11346
* 17 10418
+ 11348 5
+ 11349 1
+ 11348 8
= 11350 11351
all 11352
spec 23 11227 2928
spec 11353 11243 11354
spec 11347 5 11355
subst 11276 11278 11234 11344 11356
refl 11271
law 11358
subst 11275 11270 11234 11357 11359
+ 11259 1
+ 11250 11345
= 11361 11362
* 112 251
* 17 11364
+ 11365 5
+ 11366 1
+ 11365 8
= 11367 11368
all 11369
spec 23 11225 2928
spec 11370 11244 11371
spec 11363 5 11372
subst 11269 11271 11235 11360 11373
refl 11264
law 11375
subst 11268 11263 11235 11374 11376
+ 11260 1
+ 11248 11361
= 11378 11379
+ 11300 1
+ 11226 8
= 11381 11382
all 11383
spec 23 64 2928
spec 11384 11245 11385
spec 11380 5 11386
subst 11262 11264 11236 11377 11387
= 11240 42
= 11239 1
+ 11227 17
+ 64 11391
* 11392 3966
+ 11252 112
+ 11248 11394
* 11395 4405
= 11396 1
+ 64 11225
+ 11398 11244
+ 11248 11250
+ 11400 1
+ 11248 11274
= 11401 11402
spec 11384 11225 11385
spec 11403 11244 11404
* 64 3966
* 11391 3966
+ 11406 11407
* 11248 4405
* 11394 4405
+ 11409 11410
= 11411 1
+ 11398 11407
+ 11400 11410
= 11414 11401
= 11410 1
+ 11227 11230
+ 11417 11231
+ 11252 11255
+ 11419 1
+ 11252 11288
= 11420 11421
spec 11353 11230 11354
spec 11422 11231 11423
* 11227 3966
* 17 3966
+ 11425 11426
* 11252 4405
* 112 4405
+ 11428 11429
= 11430 1
+ 11417 11426
+ 11419 11429
= 11433 11420
= 11429 1
+ 10592 11226
* 112 51
+ 11437 11251
= 11438 11306
spec 53 17 2928
refl 11436
law 11441
subst 11439 10592 17 11440 11442
* 112 216
+ 11437 1443
= 11444 11445
* 127 8
* 127 5
+ 11448 11096
= 11447 11449
all 11450
spec 74 17 2928
spec 11451 51 11452
spec 11446 112 11453
subst 11435 11436 11231 11443 11454
refl 11432
law 11456
subst 11434 11426 11231 11455 11457
+ 1 11429
= 11430 11459
= 11428 1
* 11227 51
* 11227 112
+ 11462 11463
* 11252 51
* 11252 127
+ 11465 11466
= 11467 1
+ 11227 11463
+ 11252 11466
= 11470 11281
= 11466 1
* 11226 112
* 1 11473
* 11251 127
* 5 11475
= 11476 59
* 11251 1
* 112 11096
= 11478 11479
* 11448 1
* 127 59
= 11481 11482
all 11483
spec 86 17 2928
spec 11484 112 11485
spec 11480 112 11486
refl 11474
law 11488
subst 11477 11473 11229 11487 11489
* 11252 1
* 5 11478
= 11491 11492
spec 85 11226 11093
spec 11493 112 11494
subst 11472 11474 11230 11490 11495
refl 11469
law 11497
subst 11471 11463 11230 11496 11498
+ 1 11466
= 11467 11500
spec 53 11227 2928
refl 11464
law 11503
subst 11501 11462 11227 11502 11504
subst 11468 11469 11417 11499 11505
* 11252 216
+ 11465 11491
= 11507 11508
* 11348 8
* 11348 5
* 11348 1
+ 11511 11512
= 11510 11513
all 11514
spec 74 11227 2928
spec 11515 51 11516
spec 11509 112 11517
subst 11461 11464 11417 11506 11518
refl 11427
law 11520
subst 11460 11425 11417 11519 11521
subst 11431 11432 11418 11458 11522
* 11394 1
+ 11491 1443
= 11524 11525
* 11349 1
+ 11512 59
= 11527 11528
all 11529
spec 80 11227 2928
spec 11530 17 11531
spec 11526 3966 11532
subst 11416 11427 11418 11523 11533
subst 11416 11418 11244 11424 11534
refl 11413
law 11536
subst 11415 11407 11244 11535 11537
+ 1 11410
= 11411 11539
= 11409 1
* 64 51
* 64 112
+ 11542 11543
* 11248 51
* 11248 127
+ 11545 11546
= 11547 1
+ 64 11543
+ 11248 11546
= 11550 11267
* 11248 1
* 5 70
= 11552 11553
spec 85 5 11093
spec 11554 112 11555
refl 11549
law 11557
subst 11551 11543 11225 11556 11558
+ 1 11546
= 11547 11560
spec 53 64 2928
refl 11544
law 11563
subst 11561 11542 64 11562 11564
subst 11548 11549 11398 11559 11565
* 11248 216
+ 11545 11552
= 11567 11568
* 11226 8
* 11226 5
* 11226 1
+ 11571 11572
= 11570 11573
all 11574
spec 74 64 2928
spec 11575 51 11576
spec 11569 112 11577
subst 11541 11544 11398 11566 11578
refl 11408
law 11580
subst 11540 11406 11398 11579 11581
subst 11412 11413 11399 11538 11582
* 11395 1
+ 11552 11524
= 11584 11585
* 11300 1
+ 11572 59
= 11587 11588
all 11589
spec 80 64 2928
spec 11590 11391 11591
spec 11586 3966 11592
subst 11397 11408 11399 11583 11593
subst 11397 11399 11246 11405 11594
* 11392 232
* 11395 234
= 11597 11584
= 234 1
+ 112 51
spec 10990 51 10991
= 1 10766
= 10766 1
s 5725
= 10772 193
add0 112
law 11606
refl 11604
law 11608
subst 11605 5725 112 11607 11609
addS 112 0
law 11611
subst 11603 11604 232 11610 11612
refl 11600
law 11614
subst 11602 11600 232 11613 11615
subst 11599 11600 3966 11601 11616
refl 11596
law 11618
subst 11598 232 3966 11617 11619
* 1 234
= 11239 11621
= 11238 1
+ 64 11227
+ 11624 17
+ 11248 11252
+ 11626 1
+ 11248 11281
= 11627 11628
spec 11384 11227 11385
spec 11629 17 11630
= 11238 8252
= 11237 1
* 1 11291
* 5 25
+ 11248 59
= 11635 11636
spec 73 5 10643
spec 11637 11226 11638
= 11237 59
= 11220 1
= 11220 42
= 11096 3308
spec 66 112 2928
spec 11643 17 11644
refl 1631
law 11646
subst 11642 1537 11226 11645 11647
subst 11641 11300 11291 11309 11648
refl 1634
law 11650
subst 11640 1631 11291 11649 11651
subst 11633 11634 11624 11639 11652
refl 1635
law 11654
subst 11632 1634 11624 11653 11655
subst 11623 11625 11392 11631 11656
refl 1636
law 11658
subst 11622 1635 11392 11657 11659
subst 11390 11596 11393 11620 11660
subst 11390 11393 11246 11595 11661
refl 1637
law 11663
subst 11389 1636 11246 11662 11664
subst 11242 11247 11236 11388 11665
subst 11241 1637 11236 11666 11664
+ 11230 11291
+ 11227 11668
+ 11225 11669
+ 64 11670
+ 17 11671
+ 17 11251
+ 11255 11673
+ 11252 11674
+ 11250 11675
+ 11248 11676
+ 112 11677
= 11678 1
+ 17 11670
+ 64 11680
+ 112 11676
+ 11248 11682
= 11683 11267
= 11682 1
+ 17 11669
+ 11225 11686
+ 112 11675
+ 11250 11688
= 11689 11274
= 11688 1
+ 17 11668
+ 11227 11692
+ 112 11674
+ 11252 11694
= 11695 11281
= 11694 1
+ 11230 11292
+ 112 11673
+ 11255 11699
= 11700 11288
refl 11698
law 11702
subst 11701 11292 11232 11299 11703
+ 112 11288
+ 11255 113
= 11705 11706
spec 11296 11230 11297
spec 11707 11291 11708
subst 11697 11698 11233 11704 11709
refl 11693
law 11711
subst 11696 11692 11233 11710 11712
+ 112 11281
+ 11252 113
= 11714 11715
spec 11296 11227 11297
spec 11716 11668 11717
subst 11691 11693 11234 11713 11718
refl 11687
law 11720
subst 11690 11686 11234 11719 11721
+ 112 11274
+ 11250 113
= 11723 11724
spec 11296 11225 11297
spec 11725 11669 11726
subst 11685 11687 11235 11722 11727
refl 11681
law 11729
subst 11684 11680 11235 11728 11730
+ 112 11267
+ 11248 113
= 11732 11733
spec 11296 64 11297
spec 11734 11670 11735
subst 11679 11681 11236 11731 11736
= 11222 113
= 11221 1
* 1 112
+ 1 11740
+ 51 11741
* 11742 11291
* 5 127
+ 5 11744
+ 51 11745
* 11746 11673
= 11747 1
+ 11225 11417
+ 64 11749
+ 11291 11750
+ 11250 11419
+ 11248 11752
+ 11673 11753
= 11754 1
+ 11230 11226
+ 11227 11756
+ 11225 11757
+ 64 11758
+ 5 11759
+ 11255 11251
+ 11252 11761
+ 11250 11762
+ 11248 11763
+ 17 11764
= 11765 1
+ 5 11758
+ 64 11767
+ 17 11763
+ 11248 11769
= 11770 11267
= 11769 1
+ 5 11757
+ 11225 11773
+ 17 11762
+ 11250 11775
= 11776 11274
= 11775 1
+ 5 11756
+ 11227 11779
+ 17 11761
+ 11252 11781
= 11782 11281
+ 17 11288
+ 11255 25
= 11784 11785
spec 10843 11230 10844
spec 11786 11226 11787
refl 11780
law 11789
subst 11783 11779 11668 11788 11790
+ 17 11281
+ 11252 25
= 11792 11793
spec 10843 11227 10844
spec 11794 11756 11795
subst 11778 11780 11669 11791 11796
refl 11774
law 11798
subst 11777 11773 11669 11797 11799
+ 17 11274
+ 11250 25
= 11801 11802
spec 10843 11225 10844
spec 11803 11757 11804
subst 11772 11774 11670 11800 11805
refl 11768
law 11807
subst 11771 11767 11670 11806 11808
+ 17 11267
+ 11248 25
= 11810 11811
spec 10843 64 10844
spec 11812 11758 11813
subst 11766 11768 11671 11809 11814
+ 11226 11750
+ 5 11816
+ 11251 11753
+ 17 11818
= 11819 25
= 11818 1
+ 11226 11749
+ 64 11822
+ 11251 11752
+ 11248 11824
= 11825 11267
= 11824 1
+ 11226 11417
+ 11225 11828
+ 11251 11419
+ 11250 11830
= 11831 11274
= 11830 1
+ 11226 11230
+ 11227 11834
+ 11251 11255
+ 11252 11836
= 11837 11281
spec 11307 11230 11308
refl 11835
law 11840
subst 11838 11834 11756 11839 11841
+ 11251 11281
+ 11252 11305
= 11843 11844
+ 10418 8
+ 10418 1
+ 5 11847
= 11846 11848
all 11849
spec 34 11226 2928
spec 11850 11227 11851
spec 11845 11230 11852
subst 11833 11835 11757 11842 11853
refl 11829
law 11855
subst 11832 11828 11757 11854 11856
+ 11251 11274
+ 11250 11305
= 11858 11859
spec 11850 11225 11851
spec 11860 11417 11861
subst 11827 11829 11758 11857 11862
refl 11823
law 11864
subst 11826 11822 11758 11863 11865
+ 11251 11267
+ 11248 11305
= 11867 11868
spec 11850 64 11851
spec 11869 11749 11870
subst 11821 11823 11759 11866 11871
refl 11817
law 11873
subst 11820 11816 11759 11872 11874
+ 11673 1
+ 17 11305
= 11876 11877
spec 10496 11226 10497
spec 11878 11750 11879
subst 11755 11817 11760 11875 11880
subst 11755 11760 11671 11815 11881
* 51 11291
* 11741 11291
+ 11883 11884
* 51 11673
* 11745 11673
+ 11886 11887
= 11888 1
+ 11291 11884
+ 11673 11887
= 11891 11876
= 11887 1
+ 11225 11230
+ 11624 11894
+ 11250 11255
+ 11626 11896
= 11897 1
+ 11227 11894
+ 64 11899
+ 11252 11896
+ 11248 11901
= 11902 11267
+ 11252 11274
+ 11250 11281
= 11904 11905
+ 11348 1
+ 5 11907
= 11351 11908
all 11909
spec 34 11227 2928
spec 11910 11225 11911
spec 11906 11230 11912
refl 11900
law 11914
subst 11903 11899 11749 11913 11915
spec 11629 11894 11630
subst 11898 11900 11750 11916 11917
* 11740 11291
+ 11634 11919
* 5 11673
* 11744 11673
+ 11921 11922
= 11923 1
+ 11624 11919
+ 11626 11922
= 11926 11627
= 11922 1
* 11740 5
* 11740 11226
+ 11929 11930
* 11744 17
* 11744 11251
+ 11932 11933
= 11934 1
+ 11225 11930
+ 11250 11933
= 11937 11274
= 11933 1
* 112 11226
* 1 11940
* 127 11251
* 5 11942
= 11943 59
= 11942 1
* 1537 112
* 11219 127
= 11947 3308
refl 11946
law 11949
subst 11948 1537 11226 11645 11950
= 1 11947
* 11219 1
* 127 1443
= 11953 11954
all 11110
spec 86 112 2928
spec 11956 17 11957
spec 11955 112 11958
subst 11952 11946 11940 11959 11950
subst 11945 11946 11473 11951 11960
subst 11945 11473 11229 11487 11961
refl 11941
law 11963
subst 11944 11940 11229 11962 11964
* 11744 1
* 5 11096
= 11966 11967
spec 85 112 11093
spec 11968 11226 11969
subst 11939 11941 11230 11965 11970
refl 11936
law 11972
subst 11938 11930 11230 11971 11973
+ 1 11933
= 11934 11975
= 11932 1
* 1 148
* 5 146
= 11979 59
spec 11643 5 11644
refl 11978
law 11982
subst 11980 148 11224 11981 11983
spec 11968 5 11969
subst 11977 11978 11225 11984 11985
refl 11931
law 11987
subst 11976 11929 11225 11986 11988
subst 11935 11936 11894 11974 11989
* 11744 25
+ 11932 11966
= 11991 11992
* 17 251
* 11994 8
* 11994 5
* 11994 1
+ 11996 11997
= 11995 11998
all 11999
spec 74 11740 2928
spec 12000 5 12001
spec 11993 11226 12002
subst 11928 11931 11894 11990 12003
refl 11925
law 12005
subst 11927 11919 11894 12004 12006
+ 1 11922
= 11923 12008
refl 11920
law 12010
subst 12009 11634 11624 11639 12011
subst 11924 11925 11895 12007 12012
* 11745 1
+ 59 11966
= 12014 12015
spec 79 11740 10668
spec 12016 11291 12017
subst 11893 11920 11895 12013 12018
subst 11893 11895 11750 11918 12019
refl 11890
law 12021
subst 11892 11884 11750 12020 12022
+ 1 11887
= 11888 12024
= 11886 1
* 51 11226
+ 217 12027
* 51 11251
+ 1000 12029
= 12030 1
+ 5 12027
+ 17 12029
= 12033 25
spec 56 11226 2928
refl 12032
law 12036
subst 12034 12027 11226 12035 12037
+ 1 12029
= 12030 12039
spec 56 5 2928
refl 12028
law 12042
subst 12040 217 5 12041 12043
subst 12031 12032 11291 12038 12044
* 51 25
+ 1000 55
= 12046 12047
* 51 8
+ 217 55
= 12049 12050
all 12051
spec 74 51 2928
spec 12052 5 12053
spec 12048 11226 12054
subst 12026 12028 11291 12045 12055
refl 11885
law 12057
subst 12025 11883 11291 12056 12058
subst 11889 11890 11751 12023 12059
* 11746 1
+ 55 12014
= 12061 12062
spec 10757 11741 10758
spec 12063 11291 12064
subst 11748 11885 11751 12060 12065
subst 11748 11751 11671 11882 12066
* 11742 1631
* 11746 11220
= 12069 12061
refl 12068
law 12071
subst 12070 1631 11291 11649 12072
* 1 11220
= 11221 12074
= 1833 1
+ 11741 51
+ 11745 51
= 12078 1
+ 51 11740
+ 1 12080
+ 5 216
= 12082 3578
spec 34 1 2928
spec 33 51 12084
spec 12083 11740 12085
+ 11740 51
+ 1 12087
+ 11744 51
+ 5 12089
= 12090 8
+ 11744 1
+ 1 11744
= 12092 12093
spec 15 11740 2928
spec 12094 51 12095
refl 12088
law 12097
subst 12091 12087 12080 12096 12098
+ 11745 1
+ 5 12092
= 12100 12101
spec 22 11740 10539
spec 12102 51 12103
subst 12079 12088 12081 12099 12104
subst 12079 12081 11742 12086 12105
s 11741
= 1 12078
+ 11741 0
s 12109
+ 11745 0
s 12111
= 12112 193
add0 11741
law 12114
refl 12110
law 12116
subst 12113 12109 11741 12115 12117
addS 11741 0
law 12119
subst 12079 12110 12107 12118 12120
refl 12077
law 12122
subst 12108 12077 12107 12121 12123
= 1833 193
= 1736 1
* 3966 1
* 4405 5
= 12128 1
+ 55 1443
+ 217 11448
= 12131 1
+ 1 1443
+ 5 11448
= 12134 8
spec 11643 1 11644
refl 12133
law 12137
subst 12135 1443 11740 12136 12138
+ 1 11448
= 12131 12140
refl 12130
law 12142
subst 12141 55 1 6382 12143
subst 12132 12133 11741 12139 12144
* 4405 1
+ 55 11096
= 12146 12147
spec 10757 112 10758
spec 12148 1 12149
subst 12129 12130 11741 12145 12150
= 1736 64
refl 1492
law 12153
subst 12152 232 3966 11617 12154
subst 12126 12127 11741 12151 12155
refl 1630
law 12157
subst 12125 1492 11741 12156 12158
subst 12076 12107 12077 12124 12159
subst 12076 12077 11742 12106 12160
refl 1632
law 12162
subst 12075 1630 11742 12161 12163
subst 11739 12068 11743 12073 12164
subst 11739 11743 11671 12067 12165
refl 1633
law 12167
subst 11738 1632 11671 12166 12168
subst 11223 11672 11236 11737 12169
subst 11223 11236 1637 11667 12170
gen 12171
gen 12172
gen 12173
gen 12174
mp 1642 11218 12175
intro 12176
imp 1611 9941
all 12178
imp 12179 89
all 12180
imp 12181 89
imp 204 12182
all 12183
spec 12183 1 2928
spec 92 1 2928
mp 92 12185 12186
intro 12187
imp 1491 9941
all 12189
imp 12190 89
all 12191
imp 12192 89
imp 1567 12193
imp 12183 12194
all 12195
imp 2087 1620
all 12197
imp 12198 89
all 12199
imp 12200 89
imp 97 12201
ind 12183
* 6 112
s 12204
* 12205 1
* 326 0
s 12207
= 12206 12208
imp 12209 89
all 12210
imp 12211 89
imp 2087 12212
all 12213
spec 12199 0 2928
spec 181 1 2928
imp 97 186
imp 1406 12217
= 233 17
imp 12219 89
all 12220
imp 12221 89
imp 108 7138
imp 12222 12223
all 12224
spec 125 193 2928
spec 12225 0 12226
spec 12218 1 12227
mp 2087 12228 2928
spec 97 1 2928
mp 97 12229 12230
mp 180 12216 12231
intro 12232
dne 12233
intro 12234
gen 12235
mp 12214 12215 12236
intro 12237
intro 12238
mp 12202 12203 12239
spec 9118 5 9119
mp 102 12241 9121
mp 1567 12242 2928
mp 204 2928 12243
= 7 234
imp 12245 89
all 12246
imp 12247 89
* 8594 17
s 12249
= 9951 12250
imp 12251 89
all 12252
imp 12253 89
imp 12248 12254
all 12255
imp 12256 89
all 12257
imp 12258 89
* 1572 5
= 12260 10158
imp 12261 89
all 12262
imp 12263 89
imp 12264 89
all 12265
* 1686 5
= 12267 10169
imp 12268 89
all 12269
imp 12270 89
imp 12271 89
all 12272
imp 12273 89
imp 9932 12274
imp 5771 12275
imp 8592 12276
imp 8585 12277
imp 8136 8642
imp 1434 12279
all 12280
* 1852 5
s 10194
= 12282 12283
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
all 12288
imp 12289 89
imp 1567 12290
imp 8723 12291
imp 12281 12292
imp 8638 12293
all 12294
= 216 564
imp 12296 89
all 12297
imp 12298 89
= 59 302
imp 12300 89
all 12301
imp 12302 89
imp 1552 12303
imp 1434 12304
all 12305
* 1884 5
* 7846 1
s 12308
= 12307 12309
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
all 12314
imp 12315 89
imp 1567 12316
imp 1563 12317
imp 12306 12318
imp 12299 12319
all 12320
all 12321
spec 1588 112 2928
spec 12322 17 12323
spec 12295 17 12324
spec 12278 5 12325
mp 1548 12326 2928
mp 1559 12327 2928
spec 92 17 2928
mp 5694 12328 12329
mp 1905 12330 2928
* 10299 17
s 12332
= 10331 12333
imp 12334 89
all 12335
imp 12336 89
imp 256 12337
all 12338
imp 12339 89
all 12340
imp 12341 89
= 7 437
imp 12343 89
all 12344
imp 12345 89
* 8867 1
* 8898 17
s 12348
= 12347 12349
imp 12350 89
all 12351
imp 12352 89
imp 12346 12353
all 12354
imp 12355 89
all 12356
imp 12357 89
* 127 12333
+ 12359 17
* 10299 12360
s 12361
= 10331 12362
imp 12363 89
all 12364
imp 12365 89
imp 256 12366
all 12367
* 17 10158
+ 12369 1
spec 12356 12370 2928
* 1884 1
= 12372 5
imp 12373 89
all 12374
imp 12375 89
s 10408
* 10000 12377
* 112 12377
+ 12379 5
* 8594 12380
s 12381
= 1 12362
* 10299 1
s 12384
* 127 12385
+ 12386 1
* 10299 12387
s 12388
* 10301 12385
= 12389 12390
* 8898 1
s 12392
* 5 12393
+ 12394 1
* 8898 12395
s 12396
* 8898 5
s 12398
* 12399 12393
= 12397 12400
all 12401
spec 1599 8594 2928
spec 12402 112 12403
spec 12391 5 12404
refl 12382
law 12406
subst 12383 12382 12378 12405 12407
= 1 127
imp 12409 89
* 10301 12333
= 10331 12411
imp 12412 89
all 12413
imp 12414 89
* 8898 251
s 12416
= 12372 12417
imp 12418 89
all 12419
imp 12420 89
* 12417 5
= 12372 12422
imp 12423 89
all 12424
imp 12425 89
imp 12421 12426
= 10251 17
imp 12428 89
all 12429
imp 12430 89
= 10251 69
imp 12432 89
all 12433
imp 12434 89
imp 12431 12435
all 12436
* 193 436
s 12438
spec 1454 12439 2928
spec 12437 10000 12440
spec 12427 12377 12441
= 7 251
imp 12443 89
all 12444
imp 12445 89
= 12347 12417
imp 12447 89
all 12448
imp 12449 89
imp 10328 12450
spec 12451 1 2928
spec 209 127 9884
spec 1457 1 2928
spec 1456 127 12454
mp 256 12455 2928
mp 7992 12453 12456
mp 12410 12457 2928
mp 12446 12452 12458
mp 10335 12442 12459
mp 12415 2928 12460
intro 12461
* 8898 112
s 12463
* 12417 12464
= 12347 12465
imp 12466 89
all 12467
imp 12468 89
subst 3232 1 127 2928 5494
* 692 1
= 12471 5
imp 12472 89
all 12473
imp 12474 89
* 12377 10000
= 1 12411
* 10301 1
* 1 10301
= 12478 12479
spec 66 10000 2928
spec 12480 12377 12481
refl 12378
law 12483
subst 12477 12378 12476 12482 12484
* 7816 1
= 12486 12333
imp 12487 89
all 12488
imp 12489 89
= 12471 12464
imp 12491 89
all 12492
imp 12493 89
* 12464 5
= 12471 12495
imp 12496 89
all 12497
imp 12498 89
imp 12494 12499
* 707 697
s 12501
* 12502 1
= 12503 17
imp 12504 89
all 12505
imp 12506 89
= 12503 69
imp 12508 89
all 12509
imp 12510 89
imp 12507 12511
all 12512
spec 1454 1028 2928
spec 12513 12377 12514
spec 12500 10000 12515
* 1028 17
= 12517 12377
spec 12488 17 2928
mp 12518 12519 2928
intro 12520
mp 12490 12516 12521
subst 12475 12476 12378 12485 12522
subst 12469 127 1 12470 12523
mp 12415 2928 12524
intro 12525
mp 12410 12462 12526
intro 12527
dne 12528
subst 12376 12378 12382 12408 12529
intro 12530
gen 12531
mp 12368 12371 12532
intro 12533
mp 12358 2928 12534
intro 12535
gen 12536
mp 12263 2928 12537
intro 12538
dne 12539
mp 12342 2928 12540
intro 12541
gen 12542
mp 12266 12331 12543
intro 12544
dne 12545
mp 12259 2928 12546
intro 12547
gen 12548
mp 12181 12244 12549
intro 12550
dne 12551
intro 12552
intro 12553
gen 12554
mp 12196 12240 12555
mp 12184 12188 12556
intro 12557
intro 12558
gen 12559
gen 12560
mp 1629 12177 12561
intro 12562
s 148
* 17 12564
+ 12565 5
* 112 12566
s 12567
= 12568 1
* 17 17
* 5 12570
* 1 12571
* 1 17
+ 12573 11248
+ 12572 12574
+ 51 12575
s 1537
* 12577 12564
= 1 12578
= 12578 1
+ 51 11248
+ 51 12573
* 12581 12582
+ 51 11226
+ 51 11224
* 12584 12585
= 12586 1
+ 12572 11248
+ 12582 12588
* 5 11229
+ 12590 11226
+ 12585 12591
= 12592 1
+ 12573 12588
+ 51 12594
+ 11224 12591
+ 51 12596
= 12597 216
+ 12590 1
+ 11224 12599
+ 11224 1
+ 12590 12601
= 12600 12602
+ 11249 8
+ 11249 1
+ 5 12605
= 12604 12606
all 12607
spec 34 12573 2928
spec 12608 12572 12609
spec 12603 11248 12610
refl 12595
law 12612
subst 12598 12594 12575 12611 12613
+ 12585 1
+ 51 12601
= 12615 12616
spec 3580 12573 3581
spec 12617 12588 12618
subst 12593 12595 12576 12614 12619
* 51 12582
* 11248 12582
+ 12621 12622
* 51 12585
* 11226 12585
+ 12624 12625
= 12626 1
+ 12582 12622
+ 12585 12625
= 12629 12615
= 12625 1
+ 11248 12572
+ 11226 1
+ 1 11226
= 12633 12634
spec 15 11248 2928
spec 12635 12572 12636
* 11248 12573
+ 11545 12638
* 11226 51
* 11226 11224
+ 12640 12641
= 12642 1
+ 11248 12638
+ 11226 12641
= 12645 12633
= 12641 1
* 1 12570
* 5 12648
* 5 11228
* 17 12650
= 12651 1
* 64 12570
spec 11554 12570 11555
* 59 12570
* 69 11228
* 1 11228
= 12656 12657
= 70 12573
spec 66 5 2928
spec 12659 1 12660
refl 12655
law 12662
subst 12658 59 64 12661 12663
= 1 12656
* 148 1
* 112 59
= 12666 12667
all 12668
spec 86 5 2928
spec 12669 1 12670
spec 84 12570 12671
subst 12665 12655 12649 12672 12663
subst 12652 12655 12653 12664 12673
subst 12652 12653 12572 12654 12674
* 17 12573
* 5 12676
* 112 11224
* 17 12678
= 12679 70
= 12678 1
* 12573 17
* 11224 1
* 5 1443
= 12683 12684
spec 85 17 11093
spec 12685 17 12686
* 70 17
* 148 112
= 12689 11740
= 1443 11740
spec 66 17 2928
spec 12691 1 12692
refl 12688
law 12694
subst 12690 70 12573 12693 12695
= 1 12689
spec 11484 1 11485
spec 12668 17 12698
subst 12697 12688 12676 12699 12695
subst 12681 12688 12682 12696 12700
subst 12681 12682 12648 12687 12701
refl 12677
law 12703
subst 12680 12676 12648 12702 12704
* 17 1443
= 11572 12706
spec 12669 17 12670
spec 12707 12573 12708
subst 12647 12677 12649 12705 12709
subst 12647 12649 12572 12675 12710
refl 12644
law 12712
subst 12646 12638 12572 12711 12713
+ 1 12641
= 12642 12715
spec 53 11248 2928
refl 12639
law 12718
subst 12716 11545 11248 12717 12719
subst 12643 12644 12632 12714 12720
* 11226 216
+ 12640 11572
= 12722 12723
* 11251 8
* 11251 5
+ 12726 11478
= 12725 12727
all 12728
spec 74 11248 2928
spec 12729 51 12730
spec 12724 12573 12731
subst 12631 12639 12632 12721 12732
subst 12631 12632 12588 12637 12733
refl 12628
law 12735
subst 12630 12622 12588 12734 12736
+ 1 12625
= 12626 12738
= 12624 1
* 51 51
* 51 12573
+ 12741 12742
* 51 11224
+ 12741 12744
= 12745 1
+ 51 12742
+ 51 12744
= 12748 216
spec 56 12573 2928
refl 12747
law 12751
subst 12749 12742 12573 12750 12752
+ 1 12744
= 12745 12754
spec 56 51 2928
refl 12743
law 12757
subst 12755 12741 51 12756 12758
subst 12746 12747 12582 12753 12759
* 51 216
+ 12741 55
= 12761 12762
spec 12052 51 12053
spec 12763 12573 12764
subst 12740 12743 12582 12760 12765
refl 12623
law 12767
subst 12739 12621 12582 12766 12768
subst 12627 12628 12589 12737 12769
* 12584 1
+ 55 11572
= 12771 12772
spec 10757 11248 10758
spec 12773 12582 12774
subst 12587 12623 12589 12770 12775
subst 12587 12589 12576 12620 12776
* 12581 1590
* 12584 12564
= 12779 12771
= 12564 1
+ 12573 51
+ 1 11224
= 12601 12783
spec 15 12573 2928
spec 12784 51 12785
s 12573
+ 11224 51
= 1 12788
= 12788 1
+ 12573 0
s 12791
+ 11224 0
s 12793
= 12794 193
add0 12573
law 12796
refl 12792
law 12798
subst 12795 12791 12573 12797 12799
addS 12573 0
law 12801
subst 12790 12792 12787 12800 12802
refl 12782
law 12804
subst 12789 12782 12787 12803 12805
= 12564 193
refl 1590
law 12808
subst 12807 70 12573 12693 12809
subst 12781 12787 12782 12806 12810
subst 12781 12782 12582 12786 12811
refl 12778
law 12813
subst 12780 1590 12582 12812 12814
* 1 12564
= 12578 12816
= 12577 1
+ 11248 51
spec 12635 51 12636
s 11248
+ 11226 51
= 1 12822
= 12822 1
+ 11248 0
s 12825
+ 11226 0
s 12827
= 12828 193
add0 11248
law 12830
refl 12826
law 12832
subst 12829 12825 11248 12831 12833
addS 11248 0
law 12835
subst 12824 12826 12821 12834 12836
refl 12819
law 12838
subst 12823 12819 12821 12837 12839
= 12577 193
spec 12691 5 12692
refl 1595
law 12843
subst 12841 69 11248 12842 12844
subst 12818 12821 12819 12840 12845
subst 12818 12819 12581 12820 12846
refl 1596
law 12848
subst 12817 1595 12581 12847 12849
subst 12580 12778 12583 12815 12850
subst 12580 12583 12576 12777 12851
subst 12579 1596 12576 12852 12849
+ 12575 51
+ 11224 11226
+ 12590 12855
+ 12856 51
= 12857 1
+ 51 12574
+ 12572 12859
+ 12590 216
+ 51 12599
= 12861 12862
* 17 11254
+ 12864 8
+ 12864 1
+ 5 12866
= 12865 12867
all 12868
spec 34 12572 2928
spec 12869 51 12870
spec 12863 12574 12871
+ 12574 51
+ 12572 12873
+ 12855 51
+ 12590 12875
= 12876 12599
= 12875 1
+ 12573 12581
+ 11224 216
= 12880 12616
spec 12608 51 12609
spec 12881 11248 12882
+ 12573 12819
+ 11224 12822
= 12885 12601
refl 12884
law 12887
subst 12886 12819 12581 12820 12888
+ 12855 1
+ 11224 12633
= 12890 12891
+ 11249 5
+ 12893 1
= 12894 12604
all 12895
spec 23 12573 2928
spec 12896 11248 12897
spec 12892 51 12898
subst 12878 12884 12879 12889 12899
subst 12878 12879 12859 12883 12900
refl 12874
law 12902
subst 12877 12873 12859 12901 12903
+ 12856 1
+ 12590 12890
= 12905 12906
+ 12864 5
+ 12908 1
= 12909 12865
all 12910
spec 23 12572 2928
spec 12911 12574 12912
spec 12907 51 12913
subst 12858 12874 12860 12904 12914
subst 12858 12860 12576 12872 12915
s 12575
= 1 12857
+ 12575 0
s 12919
+ 12856 0
s 12921
= 12922 193
add0 12575
law 12924
refl 12920
law 12926
subst 12923 12919 12575 12925 12927
addS 12575 0
law 12929
subst 12858 12920 12917 12928 12930
refl 12854
law 12932
subst 12918 12854 12917 12931 12933
= 12568 193
= 12567 1
* 1 11248
+ 12937 5
+ 1 12938
* 17 12939
* 5 11226
+ 12941 17
+ 5 12942
* 112 12943
= 12944 1
* 17 12938
+ 70 12946
* 112 12942
+ 148 12948
= 12949 1
+ 12573 12946
+ 11224 12948
= 12952 12601
= 12948 1
* 17 12937
+ 12955 69
* 112 12941
+ 12957 1537
= 12958 1
+ 12572 69
+ 12590 1537
= 12961 12599
refl 12960
law 12963
subst 12962 69 11248 12842 12964
+ 1 1537
= 12958 12966
= 12957 1
* 17 11248
* 1 12969
* 5 11940
= 12971 59
= 11940 1
* 11248 17
spec 12707 17 12708
* 69 17
= 11946 11740
refl 12976
law 12978
subst 12977 69 11248 12842 12979
= 1 11946
* 1537 1
* 112 70
= 12982 12983
spec 11484 5 11485
spec 12984 17 12985
subst 12981 12976 12969 12986 12979
subst 12973 12976 12974 12980 12987
subst 12973 12974 12571 12975 12988
refl 12970
law 12990
subst 12972 12969 12571 12989 12991
* 12573 11248
spec 12685 11248 12686
* 70 11248
* 148 11226
= 12996 11227
refl 12995
law 12998
subst 12997 70 12573 12693 12999
= 1 12996
spec 12668 11248 12698
subst 13001 12995 12955 13002 12999
subst 12968 12995 12993 13000 13003
subst 12968 12993 12970 12994 13004
subst 12968 12970 12572 12992 13005
refl 12956
law 13007
subst 12967 12955 12572 13006 13008
subst 12959 12960 12588 12965 13009
+ 12941 1
* 112 13011
+ 12957 1443
= 13012 13013
spec 11451 12937 11452
spec 13014 5 13015
subst 12954 12956 12588 13010 13016
refl 12951
law 13018
subst 12953 12946 12588 13017 13019
+ 1 12948
= 12949 13021
refl 12947
law 13023
subst 13022 70 12573 12693 13024
subst 12950 12951 12594 13020 13025
spec 11451 1 11452
spec 10605 12938 13027
subst 12945 12947 12594 13026 13028
subst 12945 12594 12575 12611 13029
= 12567 1443
= 12566 1
+ 12938 1
+ 12942 5
= 13034 1
+ 12937 13
+ 12941 8
+ 5 13011
= 13037 13038
* 17 11251
+ 13040 8
+ 13040 1
+ 5 13042
= 13041 13043
all 13044
spec 34 12937 2928
spec 13045 1 13046
spec 13039 5 13047
+ 12937 8
+ 12941 18
= 13050 13011
refl 13049
law 13052
subst 13051 8 13 10801 13053
+ 12942 1
+ 12941 25
= 13055 13056
+ 13040 5
+ 13058 1
= 13059 13041
all 13060
spec 23 12937 2928
spec 13061 5 13062
spec 13057 1 13063
subst 13035 13049 13036 13054 13064
subst 13035 13036 12939 13048 13065
= 12566 13
= 12565 1
* 5 12582
* 17 12585
= 13070 1
+ 5 12937
spec 9910 12937 9911
* 5 12573
+ 6071 13074
* 17 11224
+ 10592 13076
= 13077 1
+ 5 13074
+ 17 13076
= 13080 25
= 13076 1
* 64 17
spec 11554 17 11555
* 59 17
* 69 112
= 13086 11740
refl 13085
law 13088
subst 13087 59 64 12661 13089
= 1 13086
spec 84 17 12671
subst 13091 13085 13074 13092 13089
subst 13082 13085 13083 13090 13093
subst 13082 13083 12937 13084 13094
refl 13079
law 13096
subst 13081 13074 12937 13095 13097
+ 1 13076
= 13077 13099
refl 13075
law 13101
subst 13100 6071 5 10615 13102
subst 13078 13079 13072 13098 13103
spec 10622 12573 10623
subst 13071 13075 13072 13104 13105
subst 13071 13072 12938 13073 13106
= 12565 70
refl 1591
law 13109
subst 13108 1590 12582 12812 13110
subst 13068 13069 12938 13107 13111
refl 1592
law 13113
subst 13067 1591 12938 13112 13114
subst 13032 13033 12939 13066 13115
refl 1593
law 13117
subst 13031 1592 12939 13116 13118
subst 12936 12940 12575 13030 13119
refl 1594
law 13121
subst 12935 1593 12575 13120 13122
subst 12569 12917 12854 12934 13123
subst 12569 12854 12576 12916 13124
subst 12569 12576 1596 12853 13125
gen 13126
gen 13127
gen 13128
mp 1600 12563 13129
intro 13130
* 7153 5
* 1028 1
s 13133
= 13132 13134
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
all 13139
imp 13140 89
= 58 251
imp 13142 89
all 13143
spec 8591 193 2928
spec 1425 1 2928
mp 1425 13145 13146
imp 1803 186
imp 8442 13148
spec 12225 17 12226
spec 13149 112 13150
+ 193 5
= 13152 17
spec 1609 5 2928
+ 6 17
= 13155 1
+ 51 13
+ 168 5
= 1 13158
= 13158 1
+ 51 17
+ 13161 5
= 13162 1
+ 51 18
= 13164 216
refl 3578
law 13166
subst 13165 8 13 10801 13167
+ 13161 1
+ 51 25
= 13169 13170
spec 3580 5 3581
spec 13171 1 13172
subst 13163 3578 13157 13168 13173
= 13158 13
= 168 1
+ 5 51
spec 9910 51 9911
+ 17 51
= 1 13179
= 13179 1
s 5623
s 5625
= 13183 193
refl 13182
law 13185
subst 13184 5623 5 6066 13186
addS 5 0
law 13188
subst 13181 13182 6 13187 13189
refl 13177
law 13191
subst 13180 13177 6 13190 13192
subst 13176 13177 3576 13178 13193
refl 7
law 13195
subst 13175 6 3576 13194 13196
subst 13160 3577 13157 13174 13197
subst 13159 7 13157 13198 13196
+ 216 5
spec 3580 1 3581
spec 3579 5 13201
= 13155 42
= 6 1
spec 15 1 2928
spec 14 51 13205
= 1 13177
= 13177 1
+ 1 0
s 13209
= 13182 193
add0 1
law 13212
refl 13210
law 13214
subst 13211 13209 1 13213 13215
addS 1 0
law 13217
subst 13208 13210 193 13216 13218
refl 5337
law 13220
subst 13207 5337 193 13219 13221
subst 13204 5337 216 13206 13222
refl 13152
law 13224
subst 13203 193 216 13223 13225
subst 13156 13200 13157 13202 13226
subst 13156 13157 7 13199 13227
subst 13156 7 17 2928 13228
mp 13153 13154 13229
intro 13230
mp 1611 13151 13231
mp 1156 13232 2928
mp 9932 13147 13233
* 8745 5
s 12486
= 13235 13236
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
all 13241
imp 13242 89
* 7153 1
* 7152 7152
* 7152 13245
s 13246
= 13244 13247
imp 13248 89
all 13249
= 216 7152
imp 13251 89
all 13252
imp 13253 89
spec 1535 1568 2928
= 216 1736
imp 13256 89
all 13257
imp 13258 89
imp 1434 13259
imp 10105 13260
spec 1441 168 2928
spec 13261 251 13262
mp 10101 13263 10136
mp 8638 13264 2928
mp 13254 13255 13265
* 252 302
s 13267
* 13268 5
s 12471
= 13269 13270
imp 13271 89
all 13272
imp 13273 89
imp 13274 89
all 13275
imp 13276 89
* 234 17
* 234 8744
* 13278 13279
+ 13280 5
* 8745 13281
= 13282 13236
imp 13283 89
all 13284
imp 13285 89
* 232 7152
* 7167 13287
+ 13288 1
spec 13275 13289 2928
* 7153 13289
* 1028 13288
s 13292
= 13291 13293
spec 13284 13288 2928
= 13282 1
* 7153 13288
+ 13297 13244
* 8745 13280
+ 13299 13235
= 13300 1
+ 13297 13247
* 8744 8744
* 8744 13303
s 13304
+ 13299 13305
= 13306 1
* 1685 13288
s 13308
+ 13297 13309
* 7715 13280
s 13311
+ 13299 13312
= 13313 1
+ 7153 1685
* 13315 13288
s 13316
+ 8745 7715
* 13318 13280
s 13319
* 1 13280
s 13321
= 13320 13322
= 1 7816
= 7816 1
+ 232 168
* 13326 436
s 13327
+ 234 232
* 13329 564
s 13330
= 13331 1
+ 7152 1685
s 13333
= 1 13318
+ 8745 1
+ 8744 1
s 13337
= 13336 13338
spec 11 7152 2928
spec 13339 1685 13340
refl 13315
law 13342
subst 13335 13315 13334 13341 13343
= 13331 193
* 13329 1
+ 1739 1492
= 13346 13347
+ 252 5
* 13349 1
+ 9350 59
= 13350 13351
all 13352
spec 80 232 2928
spec 13353 168 13354
spec 13348 436 13355
refl 13328
law 13357
subst 13345 13327 13333 13356 13358
subst 13332 13334 13315 13344 13359
* 1 564
s 13361
= 7816 13362
+ 232 17
s 13364
= 1 13329
addS 232 17
law 13367
refl 13326
law 13369
subst 13366 13326 13365 13368 13370
= 252 193
+ 234 112
= 1 13373
refl 13364
law 13375
subst 13374 13364 127 2928 13376
refl 234
law 13378
subst 13372 127 13364 13377 13379
subst 10765 13365 13326 13371 13380
refl 1028
law 13382
subst 13363 234 13326 13381 13383
subst 13325 13328 13315 13360 13384
subst 13324 1028 13315 13385 13383
refl 13317
law 13387
subst 13323 13315 1028 13386 13388
+ 13297 13308
s 13390
+ 13299 13311
s 13392
= 13393 193
= 1 13319
* 13318 1
* 8745 1
* 7715 1
+ 13397 13398
= 13396 13399
+ 13268 5
* 13401 1
* 13268 1
+ 13403 59
= 13402 13404
all 13405
spec 80 7153 2928
spec 13406 1685 13407
spec 13400 13288 13408
refl 13316
law 13410
subst 13395 13316 13390 13409 13411
refl 13391
law 13413
subst 13394 13390 13316 13412 13414
addS 13297 13308
law 13416
subst 13314 13391 13317 13415 13417
subst 13314 13317 13293 13389 13418
+ 13299 193
= 13306 13420
= 1 13311
= 13311 1
* 168 7167
* 436 13287
* 13424 13425
* 564 13279
* 1 13427
= 13428 13304
* 232 13278
= 1 13430
= 13430 1
* 232 340
* 234 6879
= 13434 1739
refl 13433
law 13436
subst 13435 340 436 2928 13437
+ 12941 11224
+ 11248 13439
+ 5 13440
= 1 13434
= 13434 1
+ 5 11248
* 3966 13444
* 4405 11231
= 13446 1
+ 13444 13439
+ 11231 1
+ 17 12633
= 13449 13450
spec 10496 11248 10497
spec 13451 13439 13452
* 51 13444
* 112 13444
+ 13454 13455
* 51 11231
* 127 11231
+ 13457 13458
= 13459 1
+ 13444 13455
+ 11231 13458
= 13462 13449
= 13458 1
+ 11224 12941
+ 1 11249
= 12605 13466
spec 15 11224 2928
spec 13467 12941 13468
* 112 11248
+ 148 13470
* 127 11226
+ 146 13472
= 13473 1
+ 11224 13470
+ 11249 13472
= 13476 12605
= 13472 1
* 5 1537
* 17 11219
= 13480 70
refl 13479
law 13482
subst 13481 1537 11226 11645 13483
* 11224 17
* 11249 1
* 17 11096
= 13486 13487
spec 12669 112 12670
spec 13488 17 13489
* 148 17
* 146 112
= 13492 11740
refl 13491
law 13494
subst 13493 148 11224 11981 13495
= 1 13492
* 146 1
* 127 70
= 13498 13499
spec 11956 5 11957
spec 13500 17 13501
subst 13497 13491 13470 13502 13495
subst 13478 13491 13485 13496 13503
subst 13478 13485 13479 13490 13504
subst 13478 13479 12941 13484 13505
refl 13475
law 13507
subst 13477 13470 12941 13506 13508
+ 1 13472
= 13473 13510
refl 13471
law 13512
subst 13511 148 11224 11981 13513
subst 13474 13475 13465 13509 13514
* 127 25
+ 146 11096
= 13516 13517
* 251 8
+ 11098 10751
= 13519 13520
all 13521
spec 74 112 2928
spec 13522 5 13523
spec 13518 11248 13524
subst 13464 13471 13465 13515 13525
subst 13464 13465 13439 13469 13526
refl 13461
law 13528
subst 13463 13455 13439 13527 13529
+ 1 13458
= 13459 13531
= 13457 1
* 51 11248
+ 217 13534
+ 1000 12027
= 13536 1
+ 5 13534
+ 17 12027
= 13539 25
spec 56 11248 2928
refl 13538
law 13542
subst 13540 13534 11248 13541 13543
+ 1 12027
= 13536 13545
refl 13535
law 13547
subst 13546 217 5 12041 13548
subst 13537 13538 13444 13544 13549
spec 12048 11248 12054
subst 13533 13535 13444 13550 13551
refl 13456
law 13553
subst 13532 13454 13444 13552 13554
subst 13460 13461 13448 13530 13555
spec 12148 13444 12149
subst 13447 13456 13448 13556 13557
subst 13447 13448 13441 13453 13558
* 3966 340
* 4405 6879
= 13561 12146
= 6879 1
* 13161 5
* 3966 17
= 13565 1
+ 217 69
+ 1000 1537
= 13568 1
+ 5 69
+ 17 1537
= 13571 25
refl 13570
law 13573
subst 13572 69 11248 12842 13574
= 13568 12966
refl 13567
law 13577
subst 13576 217 5 12041 13578
subst 13569 13570 13444 13575 13579
= 12127 12130
spec 10757 17 10758
spec 13581 5 13582
subst 13566 13567 13444 13580 13583
= 6879 12573
= 232 1
spec 8253 51 8254
= 1 11600
= 11600 1
= 11604 193
add0 17
law 13591
refl 13183
law 13593
subst 13590 5625 17 13592 13594
addS 17 0
law 13596
subst 13589 13183 168 13595 13597
refl 13179
law 13599
subst 13588 13179 168 13598 13600
subst 13586 13179 13161 13587 13601
refl 340
law 13603
subst 13585 168 13161 13602 13604
subst 13563 13564 13444 13584 13605
refl 13560
law 13607
subst 13562 340 13444 13606 13608
* 1 6879
= 13434 13610
subst 13611 232 3966 11617 13437
subst 13443 13560 13445 13609 13612
subst 13443 13445 13441 13559 13613
subst 13442 13433 13441 13614 13437
+ 5 11224
* 13161 13616
+ 17 11249
* 3966 13618
= 13619 1
+ 11248 12941
+ 13616 13621
+ 11226 13040
+ 13618 13623
= 13624 1
+ 11224 13621
+ 5 13626
+ 11249 13623
+ 17 13628
= 13629 25
= 13628 1
+ 11248 13465
+ 11249 13040
+ 11226 13633
= 13634 12633
refl 13632
law 13636
subst 13635 13465 13439 13469 13637
+ 11249 12633
+ 11226 12605
= 13639 13640
+ 11364 8
+ 11364 1
+ 5 13643
= 13642 13644
all 13645
spec 34 11224 2928
spec 13646 11248 13647
spec 13641 12941 13648
subst 13631 13632 13440 13638 13649
refl 13627
law 13651
subst 13630 13626 13440 13650 13652
+ 13618 1
+ 17 12605
= 13654 13655
spec 10496 11224 10497
spec 13656 13621 13657
subst 13625 13627 13441 13653 13658
* 51 13616
* 17 13616
+ 13660 13661
* 51 13618
* 112 13618
+ 13663 13664
= 13665 1
+ 13616 13661
+ 13618 13664
= 13668 13654
= 13664 1
+ 69 13076
* 112 11249
+ 1537 13672
= 13673 1
+ 11248 13076
+ 11226 13672
= 13676 12633
= 13672 1
* 11248 112
spec 12707 112 12708
* 1537 127
= 13681 3308
refl 13086
law 13683
subst 13682 69 11248 12842 13684
= 1 13681
spec 12984 112 12985
subst 13686 13086 13076 13687 13684
subst 13678 13086 13679 13685 13688
subst 13678 13679 12941 13680 13689
refl 13675
law 13691
subst 13677 13076 12941 13690 13692
+ 1 13672
= 13673 13694
refl 13671
law 13696
subst 13695 69 11248 12842 13697
subst 13674 13675 13621 13693 13698
* 112 25
+ 1537 1443
= 13700 13701
spec 11451 5 11452
spec 13702 11224 13703
subst 13670 13671 13621 13699 13704
refl 13667
law 13706
subst 13669 13661 13621 13705 13707
+ 1 13664
= 13665 13709
= 13663 1
+ 217 12744
* 51 11249
+ 1000 13713
= 13714 1
+ 5 12744
+ 17 13713
= 13717 25
spec 56 11224 2928
refl 13716
law 13720
subst 13718 12744 11224 13719 13721
+ 1 13713
= 13714 13723
refl 13712
law 13725
subst 13724 217 5 12041 13726
subst 13715 13716 13616 13722 13727
spec 12048 11224 12054
subst 13711 13712 13616 13728 13729
refl 13662
law 13731
subst 13710 13660 13616 13730 13732
subst 13666 13667 13622 13708 13733
spec 13581 13616 13582
subst 13620 13662 13622 13734 13735
subst 13620 13622 13441 13659 13736
* 13161 7167
* 3966 13278
= 13739 12127
= 13278 1
* 3966 5
* 4405 17
= 13743 1
+ 217 148
+ 1000 146
= 13746 1
+ 5 148
+ 17 146
= 13749 25
refl 13748
law 13751
subst 13750 148 11224 11981 13752
+ 1 146
= 13746 13754
refl 13745
law 13756
subst 13755 217 5 12041 13757
subst 13747 13748 13616 13753 13758
spec 12148 5 12149
subst 13744 13745 13616 13759 13760
= 13278 12573
refl 7167
law 13763
subst 13762 232 3966 11617 13764
subst 13741 13742 13616 13761 13765
refl 13738
law 13767
subst 13740 7167 13616 13766 13768
* 1 13278
= 13430 13770
refl 13424
law 13772
subst 13771 168 13161 13602 13773
subst 13432 13738 13617 13769 13774
subst 13432 13617 13441 13737 13775
subst 13432 13441 13433 13615 13776
subst 13432 13433 7152 13438 13777
subst 13431 13424 7152 13778 13773
* 8744 1
= 13780 13304
= 1 13427
= 13427 1
* 436 232
* 13784 7152
* 564 234
* 13786 8744
* 1 8744
= 13787 13788
* 564 1
= 13790 13361
spec 66 436 2928
spec 13791 232 13792
refl 13785
law 13794
subst 13789 13784 7152 13793 13795
= 1 13787
* 13786 1
* 564 1739
= 13798 13799
* 302 5
* 13801 1
* 302 59
= 13802 13803
all 13804
spec 86 436 2928
spec 13805 232 13806
spec 13800 7152 13807
subst 13797 13785 13425 13808 13795
subst 13783 13785 13245 13796 13809
refl 13425
law 13811
subst 13782 13425 13245 13810 13812
refl 13246
law 13814
subst 13781 13245 13425 13813 13815
subst 13429 7152 13424 13779 13816
* 13278 1
* 7715 13818
* 13430 13790
= 13819 13820
* 7761 59
* 302 1
* 1736 13823
= 13822 13824
all 13825
* 9346 59
* 5634 70
= 13827 13828
all 13829
all 13830
spec 1543 168 2928
spec 13831 436 13832
spec 13826 7167 13833
spec 13821 13287 13834
subst 13423 13426 13246 13817 13835
refl 13308
law 13837
subst 13422 13308 13246 13836 13838
refl 13302
law 13840
subst 13421 13246 13308 13839 13841
subst 13307 13310 13293 13419 13842
+ 13299 1
= 13300 13844
refl 13298
law 13846
subst 13845 13244 13247 2928 13847
subst 13301 13302 13293 13843 13848
+ 13280 1
* 8745 13850
+ 13299 13397
= 13851 13852
* 13268 8
+ 13269 13403
= 13854 13855
all 13856
spec 74 7153 2928
spec 13857 13288 13858
spec 13853 1 13859
subst 13296 13298 13293 13849 13860
mp 13294 13295 13861
intro 13862
mp 13286 13290 13863
intro 13864
mp 13277 2928 13865
intro 13866
gen 13867
mp 13250 13266 13868
intro 13869
dne 13870
mp 13243 2928 13871
intro 13872
gen 13873
mp 13144 13234 13874
intro 13875
dne 13876
mp 13141 2928 13877
intro 13878
gen 13879
mp 1566 2928 13880
intro 13881
dne 13882
intro 13883
intro 13884
intro 13885
intro 13886
gen 13887
gen 13888
gen 13889
gen 13890
mp 1589 13131 13891
intro 13892
* 11219 69
= 13894 1
* 112 83
* 112 69
* 127 13897
= 13898 1
* 112 11553
* 146 148
= 1 13901
spec 13500 70 13501
refl 1539
law 13904
subst 13902 1539 13900 13903 13905
= 13898 11096
= 13897 1
* 17 148
= 1 13909
= 13909 1
= 13909 70
refl 11553
law 13913
subst 13912 70 12573 12693 13914
subst 13911 13074 12937 13095 13915
subst 13910 11553 12937 13916 13914
* 17 64
= 13470 1
* 1 69
= 13479 59
refl 13920
law 13922
subst 13921 69 11248 12842 13923
* 12573 5
spec 12685 5 12686
* 70 5
= 13491 12573
refl 13927
law 13929
subst 13928 70 12573 12693 13930
= 1 13491
spec 12668 5 12698
subst 13932 13927 13918 13933 13930
subst 13919 13927 13925 13931 13934
subst 13919 13925 13920 13926 13935
subst 13919 13920 12937 13924 13936
= 13897 1443
refl 83
law 13939
subst 13938 59 64 12661 13940
subst 13908 13918 12937 13937 13941
subst 13908 12937 11553 13917 13942
refl 13896
law 13944
subst 13907 83 11553 13943 13945
subst 13899 13900 1539 13906 13946
spec 11955 59 11958
subst 13895 13896 1539 13947 13948
gen 13949
gen 13950
gen 13951
gen 13952
mp 1544 13893 13953
intro 13954
spec 1526 1 2928
mp 1434 13956 2928
* 168 1
* 17 12570
s 13959
= 13958 13960
imp 13961 89
all 13962
imp 13963 89
s 59
* 6 13965
= 13966 1530
spec 13962 13965 2928
s 64
* 193 13969
* 1 1
* 1 13971
s 13972
= 13970 13973
subst 2961 5 193 2928 3228
* 6 5
s 13976
* 7393 13977
= 13978 1
+ 13971 13972
+ 13971 13980
+ 13971 13981
+ 1 13982
+ 1 13983
+ 1 13984
+ 51 13985
+ 51 13986
* 193 193
* 193 13988
s 13989
* 6 6
* 6 13991
s 13992
= 1 13993
= 13993 1
+ 13986 51
+ 1528 1529
+ 1528 13997
+ 1528 13998
+ 5 13999
+ 5 14000
+ 5 14001
+ 51 14002
+ 14003 51
= 14004 1
+ 13985 51
+ 51 14006
+ 14002 51
+ 51 14008
= 14009 216
= 14008 1
+ 51 13984
+ 1 14012
spec 12083 13984 12085
+ 13984 51
+ 1 14015
+ 14001 51
+ 5 14017
= 14018 8
= 14017 1
+ 51 13983
+ 1 14021
spec 12083 13983 12085
+ 13983 51
+ 1 14024
+ 14000 51
+ 5 14026
= 14027 8
= 14026 1
+ 51 13982
+ 1 14030
spec 12083 13982 12085
+ 13982 51
+ 1 14033
+ 13999 51
+ 5 14035
= 14036 8
= 14035 1
+ 51 13981
+ 13971 14039
+ 1528 216
+ 1528 1
+ 51 14042
= 14041 14043
+ 12570 8
+ 12570 1
+ 5 14046
= 14045 14047
all 14048
spec 34 13971 2928
spec 14049 51 14050
spec 14044 13981 14051
+ 13981 51
+ 13971 14053
+ 13998 51
+ 1528 14055
= 14056 14042
= 14055 1
+ 51 13980
+ 13971 14059
spec 14044 13980 14051
+ 13980 51
+ 13971 14062
+ 13997 51
+ 1528 14064
= 14065 14042
= 14064 1
+ 51 13972
+ 13971 14068
spec 14044 13972 14051
+ 13972 51
+ 13971 14071
+ 1529 51
+ 1528 14073
= 14074 14042
+ 1529 1
+ 1 1529
= 14076 14077
spec 15 13972 2928
spec 14078 51 14079
refl 14072
law 14081
subst 14075 14071 14068 14080 14082
+ 13997 1
+ 1528 14076
= 14084 14085
+ 12570 5
+ 14087 1
= 14088 14045
all 14089
spec 23 13971 2928
spec 14090 13972 14091
spec 14086 51 14092
subst 14067 14072 14069 14083 14093
subst 14067 14069 14059 14070 14094
refl 14063
law 14096
subst 14066 14062 14059 14095 14097
+ 13998 1
+ 1528 14084
= 14099 14100
spec 14090 13980 14091
spec 14101 51 14102
subst 14058 14063 14060 14098 14103
subst 14058 14060 14039 14061 14104
refl 14054
law 14106
subst 14057 14053 14039 14105 14107
+ 13999 1
+ 1528 14099
= 14109 14110
spec 14090 13981 14091
spec 14111 51 14112
subst 14038 14054 14040 14108 14113
subst 14038 14040 14030 14052 14114
refl 14034
law 14116
subst 14037 14033 14030 14115 14117
+ 14000 1
+ 5 14109
= 14119 14120
spec 22 13982 10539
spec 14121 51 14122
subst 14029 14034 14031 14118 14123
subst 14029 14031 14021 14032 14124
refl 14025
law 14126
subst 14028 14024 14021 14125 14127
+ 14001 1
+ 5 14119
= 14129 14130
spec 22 13983 10539
spec 14131 51 14132
subst 14020 14025 14022 14128 14133
subst 14020 14022 14012 14023 14134
refl 14016
law 14136
subst 14019 14015 14012 14135 14137
+ 14002 1
+ 5 14129
= 14139 14140
spec 22 13984 10539
spec 14141 51 14142
subst 14011 14016 14013 14138 14143
subst 14011 14013 13986 14014 14144
refl 14007
law 14146
subst 14010 14006 13986 14145 14147
+ 14003 1
+ 51 14139
= 14149 14150
spec 3580 13985 3581
spec 14151 51 14152
subst 14005 14007 13987 14148 14153
s 13986
= 1 14004
+ 13986 0
s 14157
+ 14003 0
s 14159
= 14160 193
add0 13986
law 14162
refl 14158
law 14164
subst 14161 14157 13986 14163 14165
addS 13986 0
law 14167
subst 14005 14158 14155 14166 14168
refl 13996
law 14170
subst 14156 13996 14155 14169 14171
= 13993 193
= 13992 1
+ 1 13971
+ 1 14175
+ 51 14176
* 216 14177
+ 5 1528
+ 5 14179
+ 51 14180
* 3576 14181
= 14182 1
+ 1 13981
+ 14177 14184
+ 5 13998
+ 14181 14186
= 14187 1
+ 14176 14184
+ 51 14189
+ 14180 14186
+ 51 14191
= 14192 216
= 14191 1
+ 14175 14184
+ 1 14195
+ 14179 14186
+ 5 14197
= 14198 8
= 14197 1
+ 13971 14184
+ 1 14201
+ 1528 14186
+ 5 14203
= 14204 8
+ 1528 8
+ 5 14042
= 14206 14207
spec 14049 1 14050
spec 14208 13981 14209
refl 14202
law 14211
subst 14205 14201 13983 14210 14212
+ 14179 1
= 14214 14207
spec 22 13971 10539
spec 14215 14184 14216
subst 14200 14202 13984 14213 14217
refl 14196
law 14219
subst 14199 14195 13984 14218 14220
+ 14180 1
+ 5 14214
= 14222 14223
spec 22 14175 10539
spec 14224 14184 14225
subst 14194 14196 13985 14221 14226
refl 14190
law 14228
subst 14193 14189 13985 14227 14229
+ 14181 1
+ 51 14222
= 14231 14232
spec 3580 14176 3581
spec 14233 14184 14234
subst 14188 14190 13986 14230 14235
* 51 14177
* 1 14177
+ 14237 14238
* 51 14181
* 5 14181
+ 14240 14241
= 14242 1
+ 14177 14238
+ 14181 14241
= 14245 14231
= 14241 1
* 1 14176
+ 52 14248
* 5 14180
+ 6071 14250
= 14251 1
+ 1 14248
+ 5 14250
= 14254 8
= 14250 1
* 1 14175
+ 13971 14257
* 5 14179
+ 1528 14259
= 14260 14042
* 5 8
+ 1528 59
= 14262 14263
spec 73 1 10643
spec 14264 13971 14265
refl 14258
law 14267
subst 14261 14257 13980 14266 14268
spec 14264 14175 14265
subst 14256 14258 13981 14269 14270
refl 14253
law 14272
subst 14255 14248 13981 14271 14273
+ 1 14250
= 14251 14275
refl 14249
law 14277
subst 14276 52 1 6074 14278
subst 14252 14253 14184 14274 14279
spec 10657 14176 10658
subst 14247 14249 14184 14280 14281
refl 14244
law 14283
subst 14246 14238 14184 14282 14284
+ 1 14241
= 14242 14286
= 14240 1
* 51 14176
+ 12741 14289
* 51 14180
+ 12741 14291
= 14292 1
+ 51 14289
+ 51 14291
= 14295 216
= 14291 1
* 51 14175
+ 55 14298
* 51 14179
+ 217 14300
= 14301 1
+ 1 14298
+ 5 14300
= 14304 8
= 14300 1
* 51 13971
+ 55 14307
* 51 1528
+ 217 14309
= 14310 1
+ 1 14307
+ 5 14309
= 14313 8
spec 56 13971 2928
refl 14312
law 14316
subst 14314 14307 13971 14315 14317
+ 1 14309
= 14310 14319
refl 14308
law 14321
subst 14320 55 1 6382 14322
subst 14311 14312 14175 14318 14323
spec 12052 1 12053
spec 12051 13971 14325
subst 14306 14308 14175 14324 14326
refl 14303
law 14328
subst 14305 14298 14175 14327 14329
+ 1 14300
= 14301 14331
refl 14299
law 14333
subst 14332 55 1 6382 14334
subst 14302 14303 14176 14330 14335
spec 12051 14175 14325
subst 14297 14299 14176 14336 14337
refl 14294
law 14339
subst 14296 14289 14176 14338 14340
+ 1 14291
= 14292 14342
refl 14290
law 14344
subst 14343 12741 51 12756 14345
subst 14293 14294 14177 14341 14346
spec 12763 14176 12764
subst 14288 14290 14177 14347 14348
refl 14239
law 14350
subst 14287 14237 14177 14349 14351
subst 14243 14244 14185 14285 14352
spec 10757 1 10758
spec 10756 14177 14354
subst 14183 14239 14185 14353 14355
subst 14183 14185 13986 14236 14356
* 216 13988
* 3576 13991
= 14359 10754
= 13991 1
* 216 216
* 3576 3576
= 14363 1
+ 216 14175
spec 3579 14175 13201
* 1 216
+ 12761 14367
* 51 3576
* 5 3576
+ 14369 14370
= 14371 1
+ 216 14367
+ 3576 14370
= 14374 3577
= 14370 1
+ 52 13971
+ 6071 1528
+ 1 1528
= 14378 14379
refl 14377
law 14381
subst 14380 52 1 6074 14382
spec 10657 1 10658
subst 14376 14377 14175 14383 14384
refl 14373
law 14386
subst 14375 14367 14175 14385 14387
+ 1 14370
= 14371 14389
= 14369 1
+ 12741 217
= 14392 1
+ 51 55
+ 51 217
= 14395 216
refl 14394
law 14397
subst 14396 55 1 6382 14398
+ 1 217
= 14392 14400
refl 12762
law 14402
subst 14401 12741 51 12756 14403
subst 14393 14394 216 14399 14404
spec 12763 1 12764
subst 14391 12762 216 14405 14406
refl 14368
law 14408
subst 14390 12761 216 14407 14409
subst 14372 14373 14365 14388 14410
spec 10756 216 14354
subst 14364 14368 14365 14411 14412
subst 14364 14365 14177 14366 14413
* 216 193
* 3576 6
= 14416 10754
refl 14415
law 14418
subst 14417 193 216 13223 14419
* 1 6
= 13991 14421
refl 13988
law 14423
subst 14422 193 216 13223 14424
subst 14361 14415 14362 14420 14425
subst 14361 14362 14177 14414 14426
refl 14358
law 14428
subst 14360 13988 14177 14427 14429
* 1 13991
= 13992 14431
refl 13989
law 14433
subst 14432 193 216 13223 14434
subst 14174 14358 14178 14430 14435
subst 14174 14178 13986 14357 14436
refl 13990
law 14438
subst 14173 13989 13986 14437 14439
subst 13995 14155 13996 14172 14440
subst 13995 13996 13987 14154 14441
subst 13994 13990 13987 14442 14439
+ 51 14175
* 3574 14444
+ 51 3576
+ 51 14179
* 14446 14447
= 14448 1
+ 1 14184
+ 51 14450
+ 14444 14451
+ 5 14186
+ 51 14453
+ 14447 14454
= 14455 1
+ 14175 14451
+ 51 14457
+ 14179 14454
+ 51 14459
= 14460 216
= 14459 1
+ 13971 14451
+ 1 14463
+ 1528 14454
+ 5 14465
= 14466 8
= 14465 1
+ 13971 14450
+ 51 14469
+ 1528 14453
+ 51 14471
= 14472 216
= 14471 1
spec 14208 14184 14209
subst 14474 14202 13984 14213 14475
refl 14470
law 14477
subst 14473 14469 13984 14476 14478
spec 14044 14450 14051
subst 14468 14470 14012 14479 14480
refl 14464
law 14482
subst 14467 14463 14012 14481 14483
spec 14215 14451 14216
subst 14462 14464 14013 14484 14485
subst 14462 14013 13986 14014 14486
refl 14458
law 14488
subst 14461 14457 13986 14487 14489
+ 14447 1
+ 51 14214
= 14491 14492
spec 3580 14175 3581
spec 14493 14451 14494
subst 14456 14458 13987 14490 14495
* 51 14444
* 216 14444
+ 14497 14498
* 51 14447
* 3576 14447
+ 14500 14501
= 14502 1
+ 14444 14498
+ 14447 14501
= 14505 14491
= 14501 1
+ 1 13980
+ 14444 14508
+ 5 13997
+ 14447 14510
= 14511 1
+ 14175 14508
+ 51 14513
+ 14179 14510
+ 51 14515
= 14516 216
= 14515 1
+ 13971 14508
+ 1 14519
+ 1528 14510
+ 5 14521
= 14522 8
spec 14208 13980 14209
refl 14520
law 14525
subst 14523 14519 14184 14524 14526
spec 14215 14508 14216
subst 14518 14520 14450 14527 14528
refl 14514
law 14530
subst 14517 14513 14450 14529 14531
spec 14493 14508 14494
subst 14512 14514 14451 14532 14533
* 1 14444
+ 14497 14535
* 5 14447
+ 14500 14537
= 14538 1
+ 14444 14535
+ 14447 14537
= 14541 14491
= 14537 1
+ 52 14257
+ 6071 14259
= 14545 1
+ 1 14257
+ 5 14259
= 14548 8
refl 14547
law 14550
subst 14549 14257 13980 14266 14551
+ 1 14259
= 14545 14553
refl 14544
law 14555
subst 14554 52 1 6074 14556
subst 14546 14547 14508 14552 14557
spec 10657 14175 10658
subst 14543 14544 14508 14558 14559
refl 14540
law 14561
subst 14542 14535 14508 14560 14562
+ 1 14537
= 14538 14564
= 14500 1
+ 12741 14298
+ 12741 14300
= 14568 1
+ 51 14298
+ 51 14300
= 14571 216
refl 14570
law 14573
subst 14572 14298 14175 14327 14574
= 14568 14331
refl 14567
law 14577
subst 14576 12741 51 12756 14578
subst 14569 14570 14444 14575 14579
spec 12763 14175 12764
subst 14566 14567 14444 14580 14581
refl 14536
law 14583
subst 14565 14497 14444 14582 14584
subst 14539 14540 14509 14563 14585
spec 10756 14444 14354
subst 14507 14536 14509 14586 14587
subst 14507 14509 14451 14534 14588
refl 14504
law 14590
subst 14506 14498 14451 14589 14591
+ 1 14501
= 14502 14593
refl 14499
law 14595
subst 14594 14497 14444 14582 14596
subst 14503 14504 14452 14592 14597
* 14446 1
+ 55 10754
= 14599 14600
spec 10757 216 10758
spec 14601 14444 14602
subst 14449 14499 14452 14598 14603
subst 14449 14452 13987 14496 14604
* 193 1
s 14606
* 3574 14607
* 14446 13977
= 14609 14599
= 13977 1
+ 14175 51
+ 14179 51
= 14613 1
+ 51 13971
+ 1 14615
spec 12083 13971 12085
+ 13971 51
+ 1 14618
+ 1528 51
+ 5 14620
= 14621 8
= 14042 14379
spec 15 13971 2928
spec 14623 51 14624
refl 14619
law 14626
subst 14622 14618 14615 14625 14627
spec 14215 51 14216
subst 14614 14619 14616 14628 14629
subst 14614 14616 14444 14617 14630
s 14175
= 1 14613
+ 14175 0
s 14634
+ 14179 0
s 14636
= 14637 193
add0 14175
law 14639
refl 14635
law 14641
subst 14638 14634 14175 14640 14642
addS 14175 0
law 14644
subst 14614 14635 14632 14643 14645
refl 14612
law 14647
subst 14633 14612 14632 14646 14648
= 13977 193
= 13976 1
* 216 1
* 3576 5
= 14653 1
+ 55 13971
+ 217 1528
= 14656 14379
refl 14655
law 14658
subst 14657 55 1 6382 14659
spec 10756 1 14354
subst 14654 14655 14175 14660 14661
= 13976 64
refl 14606
law 14664
subst 14663 193 216 13223 14665
subst 14651 14652 14175 14662 14666
refl 14607
law 14668
subst 14650 14606 14175 14667 14669
subst 14611 14632 14612 14649 14670
subst 14611 14612 14444 14631 14671
refl 14608
law 14673
subst 14610 14607 14444 14672 14674
* 1 13977
= 13978 14676
s 193
= 7393 1
+ 216 51
+ 3576 51
= 14681 1
+ 51 5337
+ 51 13177
= 14684 216
refl 14683
law 14686
subst 14685 5337 216 13206 14687
spec 3579 51 13201
subst 14682 14683 3574 14688 14689
s 216
= 1 14681
+ 216 0
s 14693
+ 3576 0
s 14695
= 14696 193
add0 216
law 14698
refl 14694
law 14700
subst 14697 14693 216 14699 14701
addS 216 0
law 14703
subst 14682 14694 14691 14702 14704
refl 14680
law 14706
subst 14692 14680 14691 14705 14707
= 7393 193
refl 14678
law 14710
subst 14709 193 216 13223 14711
subst 14679 14691 14680 14708 14712
subst 14679 14680 3574 14690 14713
* 14678 14607
refl 14715
law 14716
subst 14677 14678 3574 14714 14717
subst 13979 14608 14445 14675 14718
subst 13979 14445 13987 14605 14719
subst 13979 13987 13990 14443 14720
subst 13974 193 5 13975 14721
mp 13967 13968 14722
intro 14723
mp 13964 2928 14724
intro 14725
gen 14726
mp 196 13957 14727
intro 14728
dne 14729
intro 14730
gen 14731
mp 1536 13955 14732
intro 14733
spec 198 1 2928
= 0 1
imp 14736 89
imp 1434 14737
spec 189 0 2928
spec 14738 1 14739
mp 1434 14740 2928
subst 3232 1 0 2928 5494
mp 14736 14741 14742
intro 14743
mp 192 14735 14744
intro 14745
gen 14746
mp 1527 14734 14747
intro 14748
imp 1514 89
all 14750
= 9139 17
imp 14752 89
all 14753
imp 14754 89
imp 14755 89
imp 1784 14756
imp 14757 89
imp 14758 89
all 14759
imp 14760 89
* 193 5
spec 1504 14762 2928
spec 14761 17 14763
imp 1792 89
all 14765
imp 14766 89
spec 14765 1 2928
imp 9146 1792
* 1569 1
+ 14770 5
= 14771 436
imp 14772 89
all 14773
imp 14774 89
imp 14775 89
imp 6824 14776
imp 14777 89
imp 14778 6833
all 14779
= 1507 564
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
imp 330 14785
imp 14786 89
= 564 332
imp 14788 89
all 14789
imp 14790 89
imp 14791 89
imp 330 14792
imp 14793 89
imp 14787 14794
all 14795
all 14796
spec 1518 112 2928
spec 14797 17 14798
spec 14780 5 14799
spec 14769 1 14800
mp 1514 14801 2928
mp 339 14768 14802
intro 14803
mp 14767 2928 14804
intro 14805
gen 14806
mp 14751 14764 14807
intro 14808
dne 14809
gen 14810
gen 14811
gen 14812
mp 1525 14749 14813
intro 14814
mp 1513 2928 9285
intro 14816
dne 14817
mp 330 2928 14818
mp 1511 2928 2928
intro 14820
intro 14821
mp 1513 2928 14822
intro 14823
dne 14824
spec 266 1 2928
= 251 1
= 1 9298
subst 14828 1507 127 2928 9309
subst 14827 1507 332 9310 14829
mp 333 14826 14830
intro 14831
mp 268 2928 14832
intro 14833
gen 14834
mp 1510 14825 14835
intro 14836
dne 14837
mp 336 14819 14838
intro 14839
intro 14840
gen 14841
gen 14842
gen 14843
gen 14844
mp 1519 14815 14845
intro 14846
= 1493 168
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
imp 1491 14852
imp 14853 89
imp 14854 89
all 14855
imp 14856 89
imp 1503 14857
all 14858
= 7 168
imp 14860 89
all 14861
imp 14862 89
+ 13958 5
= 14864 0
imp 14865 89
all 14866
imp 14867 89
imp 14868 89
imp 14863 14869
imp 14870 89
imp 14871 89
all 14872
imp 14873 89
ind 1503
+ 58 0
= 14876 0
imp 14877 89
all 14878
imp 14879 89
imp 14880 89
imp 1425 14881
imp 14882 89
spec 14872 0 2928
mp 1425 2928 13146
* 193 0
+ 14886 0
= 14887 0
spec 14878 0 2928
* 6 0
+ 14890 0
= 14891 1
mul0 193
law 14893
add0 14886
law 14895
subst 14892 14886 0 14894 14896
mp 14888 14889 14897
intro 14898
mp 14880 14885 14899
intro 14900
mp 14883 14884 14901
intro 14902
mp 14874 14875 14903
+ 1739 5
= 14905 232
imp 14906 89
all 14907
imp 14908 89
imp 14909 89
imp 12248 14910
imp 14911 89
imp 14912 89
all 14913
imp 14914 89
mp 1497 2928 2928
intro 14916
intro 14917
mp 1499 2928 14918
intro 14919
dne 14920
+ 9350 5
= 14922 234
imp 14923 89
all 14924
imp 14925 89
imp 14926 89
imp 256 14927
imp 14928 89
imp 14929 89
all 14930
imp 14931 89
= 6 232
imp 14933 89
= 7091 234
imp 14935 89
all 14936
imp 14937 89
+ 1739 168
= 14939 232
imp 14940 89
all 14941
imp 14942 89
imp 14943 89
imp 14938 14944
imp 14945 89
spec 14930 6 2928
imp 13176 89
= 7096 5
imp 14949 89
all 14950
imp 14951 89
imp 14948 14952
imp 7138 14953
spec 210 6 2928
spec 14954 232 14955
mp 8459 14956 2928
mp 14934 14957 2928
mp 14938 2928 14958
+ 1492 6
= 14960 168
spec 14941 1 2928
+ 1736 168
= 14963 1
s 1493
s 9332
= 14966 193
refl 14965
law 14968
subst 14967 1493 17 2928 14969
addS 1492 5
law 14971
subst 14964 14965 168 14970 14972
mp 14961 14962 14973
intro 14974
mp 14943 14959 14975
intro 14976
mp 14946 14947 14977
intro 14978
mp 14932 2928 14979
intro 14980
+ 1739 0
= 14982 232
imp 14983 89
all 14984
imp 14985 89
imp 14986 89
imp 10105 14987
imp 14988 89
spec 14930 0 2928
spec 1425 112 2928
mp 10105 2928 14991
* 232 193
+ 14993 0
= 14994 168
spec 14984 193 2928
+ 9778 0
= 14997 1
+ 1492 232
= 9619 1
+ 64 1
+ 64 168
= 15001 15002
= 1 234
= 1 168
refl 6
law 15006
subst 15005 6 232 2928 15007
refl 232
law 15009
subst 15004 232 6 15008 15010
+ 58 6
refl 15012
law 15013
subst 15003 6 232 15011 15014
subst 15000 14960 168 14973 15015
mulS 232 1
law 15017
add0 14993
law 15019
subst 14998 14993 14999 15018 15020
subst 14998 14999 168 15016 15021
mp 14995 14996 15022
intro 15023
mp 14986 14992 15024
intro 15025
mp 14989 14990 15026
intro 15027
mp 14932 2928 15028
intro 15029
mp 14934 14981 15030
intro 15031
dne 15032
mp 14932 2928 15033
intro 15034
gen 15035
mp 1496 14921 15036
intro 15037
dne 15038
intro 15039
mp 1499 2928 9508
intro 15041
dne 15042
mp 1491 15040 15043
mp 14915 2928 15044
intro 15045
gen 15046
mp 1502 2928 15047
intro 15048
dne 15049
intro 15050
gen 15051
mp 14859 14904 15052
gen 15053
mp 1505 14847 15054
intro 15055
= 8 232
imp 15057 89
all 15058
imp 15059 89
imp 15060 1473
imp 1434 15061
all 15062
imp 15063 1477
imp 15064 89
imp 15065 89
imp 1434 15066
imp 15067 89
imp 15068 89
all 15069
imp 15070 89
imp 1485 15071
all 15072
imp 1323 89
all 15074
imp 15075 89
imp 15076 1473
imp 1434 15077
all 15078
imp 15079 200
imp 15080 89
imp 15081 89
imp 1434 15082
imp 15083 89
imp 15084 89
all 15085
imp 15086 89
ind 1485
= 59 168
imp 15089 89
all 15090
imp 15091 89
imp 15076 15092
imp 1434 15093
all 15094
imp 102 89
imp 15095 15096
imp 15097 89
imp 15098 89
imp 1425 15099
imp 15100 89
spec 15085 193 2928
imp 4403 89
all 15103
imp 15104 89
spec 181 0 2928
imp 108 1434
imp 1430 15107
all 15108
spec 125 51 2928
spec 15109 1 15110
spec 15108 0 15111
mp 1434 15112 2928
mp 15076 15113 2928
mp 15105 15106 15114
intro 15115
dne 15116
intro 15117
intro 15118
gen 15119
mp 15095 2928 15120
mp 102 15121 9121
intro 15122
mp 15098 14885 15123
intro 15124
mp 15101 15102 15125
intro 15126
mp 15087 15088 15127
= 8 234
imp 15129 89
all 15130
imp 15131 89
imp 15132 1473
imp 1434 15133
all 15134
imp 1803 89
imp 15135 15136
imp 15137 89
imp 15138 89
imp 1434 15139
imp 15140 89
imp 15141 89
all 15142
imp 15143 89
* 5 168
= 216 15145
imp 15146 89
all 15147
imp 15148 89
* 17 232
= 59 15150
imp 15151 89
all 15152
imp 15153 89
imp 15060 15154
imp 1434 15155
all 15156
= 113 15145
imp 15158 89
all 15159
imp 15160 89
imp 15161 89
imp 15157 15162
imp 15163 89
imp 15164 89
imp 15149 15165
imp 15166 89
spec 15142 14421 2928
= 216 168
imp 15169 89
all 15170
imp 15171 89
spec 1441 1 2928
spec 1440 6 15173
mp 1434 15174 2928
spec 1425 5 2928
mp 15172 15175 15176
mp 15149 2928 15177
imp 15005 89
= 70 112
imp 15180 89
all 15181
imp 15182 89
= 70 148
imp 15184 89
all 15185
imp 15186 89
imp 15183 15187
spec 1454 1 2928
spec 1453 5 15189
spec 15188 168 15190
imp 1552 1604
imp 1434 15192
spec 15193 1 2928
mp 1434 15194 2928
spec 1456 17 12454
spec 209 168 9884
mp 15060 15197 2928
mp 15179 15198 2928
mp 1491 15196 15199
mp 1469 15195 15200
mp 1473 15191 15201
mp 15154 2928 15202
intro 15203
= 64 15145
spec 15152 5 2928
= 12573 15150
subst 3232 1 168 2928 5494
* 1 232
= 1492 15209
spec 66 168 2928
spec 15210 5 15211
subst 15207 168 1 15208 15212
mp 15205 15206 15213
intro 15214
mp 15154 2928 15215
intro 15216
mp 15179 15204 15217
intro 15218
dne 15219
intro 15220
intro 15221
gen 15222
mp 15157 2928 15223
= 8 15145
imp 15225 89
all 15226
imp 15227 89
spec 8245 1 8246
spec 10051 14421 15229
mp 121 15230 2928
spec 1464 1 2928
spec 1463 6 15232
mp 15172 15233 15176
mp 15228 15231 15234
mp 15161 15224 15235
intro 15236
mp 15164 15178 15237
intro 15238
mp 15167 15168 15239
intro 15240
intro 15241
mp 121 2928 2928
intro 15243
intro 15244
mp 1478 2928 15245
intro 15246
dne 15247
mp 121 15242 15248
intro 15249
mp 1476 2928 2928
intro 15251
intro 15252
mp 1478 2928 15253
intro 15254
dne 15255
mp 1476 15250 15256
intro 15257
mp 1479 2928 2928
intro 15259
intro 15260
mp 1481 2928 15261
intro 15262
dne 15263
mp 1479 15258 15264
intro 15265
mp 1481 2928 8420
intro 15267
dne 15268
mp 1434 15266 15269
intro 15270
mp 1482 15271 2928
mp 15144 2928 15272
intro 15273
gen 15274
mp 1484 2928 15275
intro 15276
dne 15277
intro 15278
gen 15279
mp 15073 15128 15280
gen 15281
mp 1487 15056 15282
intro 15283
+ 10592 1
= 15285 69
imp 15286 89
all 15287
imp 15288 89
= 25 10592
imp 15290 89
all 15291
imp 15292 89
= 113 11437
imp 15294 89
all 15295
imp 15296 89
+ 11437 1
= 15298 5
imp 15299 89
all 15300
imp 15301 89
imp 15302 121
imp 15297 15303
spec 10052 6071 10053
spec 15304 59 15305
= 5 6071
spec 9891 6071 9892
= 1 10592
refl 6071
law 15310
subst 15309 6071 5 10615 15311
mp 15307 15308 15312
mp 15293 15306 15313
= 15298 148
imp 15315 89
all 15316
imp 15317 89
imp 1434 15318
imp 5694 15319
= 147 11448
imp 15321 89
all 15322
imp 15323 89
imp 108 15324
imp 5771 15325
all 15326
= 297 112
imp 15328 89
all 15329
imp 15330 89
* 251 17
+ 15332 1
= 15333 148
imp 15334 89
all 15335
imp 15336 89
imp 108 15337
imp 15331 15338
all 15339
all 15340
spec 157 5 2928
spec 15341 5 15342
spec 15327 51 15343
spec 15320 1 15344
mp 5571 15345 8453
mp 1434 15346 2928
mp 15289 15314 15347
intro 15348
gen 15349
gen 15350
mp 1465 15284 15351
intro 15352
+ 13179 1
= 15354 13177
imp 15355 89
all 15356
imp 15357 89
= 11316 18
imp 15359 89
all 15360
imp 15361 89
imp 15362 10049
all 15363
spec 166 5 2928
spec 15364 1 15365
spec 164 51 15366
= 169 13177
imp 15368 89
all 15369
imp 15370 89
= 15354 168
imp 15372 89
all 15373
imp 15374 89
+ 11600 1
= 15376 232
imp 15377 89
all 15378
imp 15379 89
= 15376 5
imp 15381 89
all 15382
imp 15383 89
imp 7138 15384
imp 15380 15385
+ 10766 1
= 15387 17
imp 15388 89
all 15389
imp 15390 89
= 15387 5
imp 15392 89
all 15393
imp 15394 89
imp 108 15395
imp 15391 15396
all 15397
spec 125 13177 2928
spec 15398 6 15399
spec 15386 5337 15400
= 13177 6
imp 13181 15384
spec 110 13177 2928
spec 15403 6 15404
subst 15005 6 3576 13194 15007
subst 13181 3576 6 15406 13178
mp 15402 15405 15407
mp 15375 15401 15408
= 7 13177
imp 15410 89
all 15411
imp 15412 89
= 233 168
imp 15414 89
all 15415
imp 15416 89
imp 186 7138
imp 15417 15418
spec 8502 193 8503
spec 15419 5337 15420
mp 173 15421 2928
= 193 5337
imp 13204 186
spec 110 193 2928
spec 15424 5337 15425
subst 13207 5337 216 13206 13221
subst 13204 216 5337 15427 13223
mp 15423 15426 15428
mp 15413 15422 15429
mp 15371 15409 15430
mp 15358 15367 15431
intro 15432
gen 15433
gen 15434
mp 1458 15353 15435
intro 15436
= 11096 1537
imp 15438 89
all 15439
imp 15440 89
* 112 64
= 15442 69
spec 15439 64 2928
* 127 11248
= 15445 1
* 1443 5
* 11448 17
= 15448 12573
refl 15447
law 15450
subst 15449 1443 17 2928 15451
= 1 15448
spec 11956 1 11957
spec 11483 5 15454
subst 15453 15447 15442 15455 15451
subst 15446 15447 69 15452 15456
mp 15443 15444 15457
intro 15458
mp 15441 2928 15459
intro 15460
gen 15461
mp 1446 2928 15462
intro 15463
dne 15464
intro 15465
gen 15466
gen 15467
gen 15468
mp 1455 15437 15469
intro 15470
+ 12741 1
= 15472 69
imp 15473 89
all 15474
imp 15475 89
= 216 12741
imp 15477 89
all 15478
imp 15479 89
= 15472 5
imp 15481 89
all 15482
imp 15483 89
imp 15484 1434
imp 15480 15485
spec 15109 12741 15110
spec 15486 59 15487
= 51 12741
= 51 1
imp 15490 1434
spec 110 51 2928
spec 15491 12741 15492
= 1 12741
refl 12741
law 15495
subst 15494 12741 51 12756 15496
mp 15489 15493 15497
mp 15480 15488 15498
= 15472 148
imp 15500 89
all 15501
imp 15502 89
imp 1434 15503
imp 1666 15504
= 10116 11448
imp 15506 89
all 15507
imp 15508 89
imp 108 15509
imp 1548 15510
all 15511
spec 10131 5 10132
spec 15512 51 15513
spec 15505 1 15514
mp 1430 15515 2928
mp 1434 15516 2928
mp 15476 15499 15517
intro 15518
intro 15519
gen 15520
gen 15521
mp 1442 15471 15522
intro 15523
imp 97 1425
spec 175 0 2928
spec 15525 1 15526
mp 97 15527 12230
gen 15528
mp 1426 15524 15529
intro 15530
= 51 312
imp 15532 89
all 15533
imp 15534 89
imp 15535 89
imp 311 15536
imp 15537 89
= 51 332
imp 15539 89
all 15540
imp 15541 89
imp 15542 89
imp 330 15543
imp 15544 89
= 51 351
imp 15546 89
all 15547
imp 15548 89
imp 15549 89
imp 349 15550
imp 15551 89
imp 15545 15552
imp 1406 15553
all 15554
all 15555
imp 15538 89
imp 15556 15557
imp 15558 89
imp 15559 89
imp 15538 15560
imp 15561 89
imp 15562 89
all 15563
imp 15564 89
spec 1419 51 2928
s 12741
= 307 15567
imp 15568 89
all 15569
imp 15570 89
* 1 15567
+ 15572 51
= 51 15573
imp 15574 89
all 15575
imp 15576 89
imp 15577 89
imp 15571 15578
imp 15579 89
* 168 51
s 15581
= 7 15582
imp 15583 89
all 15584
imp 15585 89
* 1 15582
+ 15587 5
= 51 15588
imp 15589 89
all 15590
imp 15591 89
imp 15592 89
imp 15586 15593
imp 15594 89
* 343 51
s 15596
= 342 15597
imp 15598 89
all 15599
imp 15600 89
* 1 15597
+ 15602 340
= 51 15603
imp 15604 89
all 15605
imp 15606 89
imp 15607 89
imp 15601 15608
imp 15609 89
imp 15595 15610
imp 1406 15611
all 15612
all 15613
imp 15580 89
imp 15614 15615
imp 15616 89
imp 15617 89
imp 15580 15618
imp 15619 89
spec 15563 51 2928
+ 306 0
= 15622 15567
spec 15569 0 2928
= 15622 1
= 1 15567
= 15567 1
= 15567 193
refl 15567
law 15629
subst 15628 12741 51 12756 15630
subst 15627 306 3533 3806 15631
subst 15626 15567 3533 15632 15630
= 15622 13209
refl 15622
law 15635
subst 15634 306 3533 3806 15636
subst 15625 3776 3533 3780 15637
subst 15625 3533 15567 15633 15638
mp 15623 15624 15639
intro 15640
mp 15571 2928 15641
* 0 15567
+ 15643 51
= 51 15644
spec 15575 0 2928
= 1 15644
= 15644 1
+ 0 51
spec 3 51 2928
= 15644 5337
= 15643 1
* 0 3533
spec 49 3533 2928
= 15643 48
refl 15643
law 15656
subst 15655 15567 3533 15632 15657
subst 15652 15653 0 15654 15658
refl 15644
law 15660
subst 15651 15643 0 15659 15661
subst 15648 15649 51 15650 15662
subst 15647 15644 51 15663 15661
mp 15645 15646 15664
intro 15665
mp 15577 15642 15666
intro 15667
mp 15580 2928 15668
mp 15614 2928 8515
mp 15580 15670 15668
intro 15671
mp 15617 15669 15672
intro 15673
mp 15620 15621 15674
intro 15675
mp 15565 15566 15676
intro 15677
mp 1421 15531 15678
intro 15679
intro 2928
mp 1402 15680 15681
intro 15682
mp 1146 15683 15681
intro 15684
mp 1013 15685 15681
intro 15686
mp 844 15687 15681
intro 15688
spec 8502 1 8503
spec 12224 5 15690
spec 7374 1 7375
mp 108 15692 2928
mp 187 15693 2928
mp 186 15691 15694
mp 204 15695 2928
mp 5566 8489 15696
intro 15697
dne 15698
intro 15699
intro 15700
gen 15701
gen 15702
mp 215 15689 15703
intro 15704
mp 192 14735 2928
spec 1148 1 2928
+ 234 5
= 15708 1
= 1 133
refl 135
law 15711
subst 15710 135 17 2928 15712
subst 10407 17 135 15713 10414
= 15708 128
+ 51 8252
+ 112 193
+ 127 6
= 1 15718
= 15718 1
+ 112 216
+ 127 3576
= 15722 1
+ 51 113
+ 51 8068
= 15725 216
spec 10990 1 10991
refl 15724
law 15728
subst 15726 113 8252 15727 15729
+ 127 216
+ 51 128
= 15731 15732
spec 11002 51 11003
spec 15733 1 15734
subst 15723 15724 15716 15730 15735
= 15718 128
refl 15717
law 15738
subst 15737 193 216 13223 15739
subst 15720 15721 15716 15736 15740
subst 15719 15717 15716 15741 15739
+ 3966 1
+ 4405 5
= 15744 1
+ 4405 1
= 15746 15732
spec 3580 112 3581
spec 15747 1 15748
subst 15745 15724 15716 15730 15749
= 15708 13
refl 233
law 15752
subst 15751 232 3966 11617 15753
subst 15709 15743 15716 15750 15754
subst 15709 15716 15717 15742 15755
subst 15715 193 5 13975 15756
subst 15709 135 17 15714 15757
mp 12219 15707 15758
intro 15759
mp 1150 2928 15760
intro 15761
gen 15762
mp 196 15706 15763
intro 15764
dne 15765
mp 12222 2928 15766
intro 15767
= 112 113
= 1 5725
refl 5625
law 15771
subst 15770 5625 17 13592 15772
subst 15769 0 1 14742 15773
subst 2953 25 5 2928 15774
mp 37 2928 15775
intro 15776
dne 15777
mp 12222 2928 15778
intro 15779
mp 192 15768 15780
intro 15781
dne 15782
mp 12222 2928 15783
intro 15784
gen 15785
mp 107 2928 15786
intro 15787
dne 15788
intro 15789
intro 15790
gen 15791
gen 15792
mp 211 15705 15793
intro 15794
imp 186 89
= 8 168
imp 15797 89
all 15798
imp 15799 89
imp 15796 15800
all 15801
imp 206 15802
all 15803
imp 97 89
imp 15805 15076
all 15806
ind 206
mp 97 2928 12230
intro 15809
dne 15810
intro 15811
gen 15812
mp 15807 15808 15813
= 25 232
imp 15815 89
all 15816
imp 15817 89
spec 175 1 2928
spec 174 17 15819
imp 15136 1552
spec 15821 1 2928
= 400 6
imp 15823 89
all 15824
imp 15825 89
imp 1803 15826
spec 175 17 2928
spec 15827 1 15828
mp 121 15829 2928
subst 8499 193 5 13975 15830
mp 12222 2928 15831
intro 15832
mp 1477 15822 15833
mp 1469 15820 15834
subst 15132 193 5 13975 15835
mp 15818 2928 15836
intro 15837
gen 15838
mp 196 15706 15839
intro 15840
dne 15841
mp 15800 2928 15842
intro 15843
spec 97 6 2928
subst 15060 0 1 14742 15845
mp 15800 2928 15846
intro 15847
mp 192 15844 15848
intro 15849
dne 15850
intro 15851
gen 15852
intro 15853
gen 15854
mp 15804 15814 15855
mp 207 15795 15856
intro 15857
= 193 0
imp 15859 89
= 6 193
imp 15861 89
all 15862
imp 15863 89
imp 15860 15864
imp 198 15865
all 15866
= 0 0
imp 15868 89
= 0 193
imp 15870 89
all 15871
imp 15872 89
imp 15869 15873
ind 198
refl 0
law 15876
mp 15868 2928 15877
intro 15878
dne 15879
intro 15880
mp 15874 15875 15881
= 193 193
spec 15862 1 2928
refl 193
law 15885
mp 15883 15884 15886
intro 15887
intro 15888
intro 15889
gen 15890
mp 15867 15882 15891
mp 199 15858 15892
intro 15893
mp 186 15691 2928
spec 110 1 2928
spec 109 5 15896
subst 2961 5 1 2928 3228
mp 3232 15897 15898
mp 204 15895 15899
mp 5566 8489 15900
intro 15901
intro 15902
gen 15903
gen 15904
mp 190 15894 15905
intro 15906
nz 1
law 15908
+ 5 193
= 15910 5623
+ 1 6
= 15912 13209
= 6 0
imp 15913 15914
+ 1 168
= 15916 13
= 168 5
imp 15917 15918
all 15919
spec 46 193 2928
spec 15920 0 15921
spec 15915 5 15922
+ 17 6
= 15924 1
= 1 5625
refl 5623
law 15927
subst 15926 5623 5 6066 15928
subst 13160 5 5623 15929 2928
+ 17 3576
= 15931 1
+ 17 216
= 15933 13170
spec 10843 51 10844
spec 15934 1 15935
subst 15932 3578 13157 13168 15936
= 15924 25
refl 15910
law 15939
subst 15938 193 216 13223 15940
subst 15925 12082 13157 15937 15941
subst 15925 13157 7 13199 15942
subst 15925 7 5623 15930 15943
mp 15911 15923 15944
mp 15859 15909 15945
mp 89 2928 15946
intro 15947
gen 15948
mp 179 2928 15949
intro 15950
dne 15951
intro 15952
gen 15953
mp 182 15907 15954
intro 15955
spec 15415 1 2928
+ 232 5
= 15958 193
= 1 135
refl 25
law 15961
subst 15960 25 5 2928 15962
subst 2961 5 25 15963 3228
= 15958 1
+ 51 42
s 25
s 135
= 1 15968
= 15968 1
+ 42 51
+ 5 112
+ 15972 51
= 15973 1
+ 1 13161
spec 12083 17 12085
+ 1 13179
+ 5 11600
= 15978 8
refl 15977
law 15980
subst 15979 13179 13161 13587 15981
+ 15972 1
= 15983 10841
spec 22 17 10539
spec 15984 51 15985
subst 15974 15977 15975 15982 15986
subst 15974 15975 15966 15976 15987
s 42
= 1 15973
+ 42 0
s 15991
+ 15972 0
s 15993
= 15994 193
add0 42
law 15996
refl 15992
law 15998
subst 15995 15991 42 15997 15999
addS 42 0
law 16001
subst 15974 15992 15989 16000 16002
refl 15971
law 16004
subst 15990 15971 15989 16003 16005
= 15968 193
spec 8253 1 8254
refl 15967
law 16009
subst 16007 25 42 16008 16010
subst 15970 15989 15971 16006 16011
subst 15970 15971 15966 15988 16012
subst 15969 15967 15966 16013 16010
+ 3966 5
= 16015 1
+ 51 135
= 16017 216
refl 13170
law 16019
subst 16018 25 42 16008 16020
= 15743 15724
spec 3580 17 3581
spec 16022 1 16023
subst 16016 13170 15966 16021 16024
= 15958 13
refl 169
law 16027
subst 16026 168 13161 13602 16028
subst 15965 13169 15966 16025 16029
subst 15965 15966 15967 16014 16030
subst 15959 25 5 15964 16031
mp 170 15957 16032
intro 16033
mp 15417 2928 16034
intro 16035
gen 16036
mp 107 2928 16037
intro 16038
dne 16039
intro 16040
gen 16041
gen 16042
mp 176 15956 16043
intro 16044
spec 130 1 2928
+ 113 5
= 16047 18
= 11316 113
= 8068 112
imp 16049 16050
= 7937 8
= 7936 5
imp 16052 16053
all 16054
spec 40 113 2928
spec 16055 17 16056
spec 16051 5 16057
+ 8068 17
= 16059 1
+ 1 15972
+ 133 5
= 1 16062
= 16062 1
+ 17 127
+ 16065 5
= 16066 1
+ 5 8252
spec 32 112 10859
+ 17 8068
= 16070 25
refl 10841
law 16072
subst 16071 113 8252 15727 16073
+ 16065 1
+ 17 128
= 16075 16076
spec 10496 112 10497
spec 16077 1 16078
subst 16067 10841 16068 16074 16079
subst 16067 16068 16061 16069 16080
= 16062 13
spec 10990 5 10991
refl 159
law 16084
subst 16082 135 15972 16083 16085
subst 16064 15983 16061 16081 16086
subst 16063 159 16061 16087 16085
+ 8252 5
+ 5 127
+ 16090 17
= 16091 1
+ 1 135
+ 5 133
= 16094 8
refl 16093
law 16096
subst 16095 135 15972 16083 16097
+ 16090 1
= 16099 11011
spec 22 112 10539
spec 16100 5 16101
subst 16092 16093 16061 16098 16102
= 16059 42
refl 16047
law 16105
subst 16104 113 8252 15727 16106
subst 16060 16089 16061 16103 16107
subst 16060 16061 159 16088 16108
subst 16060 159 18 2928 16109
mp 16048 16058 16110
mp 114 16046 16111
intro 16112
mp 132 2928 16113
intro 16114
gen 16115
mp 162 2928 16116
intro 16117
dne 16118
intro 16119
gen 16120
gen 16121
gen 16122
mp 167 16045 16123
intro 16124
* 251 112
+ 16126 1
= 16127 146
imp 16128 89
all 16129
imp 16130 89
* 436 127
+ 16132 1
= 16133 16126
imp 16134 89
all 16135
imp 16136 89
+ 11224 11096
+ 16126 16138
= 16139 146
spec 16135 16138 2928
+ 11249 64
+ 16132 16142
= 16143 11740
= 1 10377
refl 1648
law 16146
subst 16145 1648 127 2928 16147
subst 9300 127 1648 16148 9302
* 10377 5
+ 11249 16150
+ 16132 16151
* 10377 1
= 16152 16153
= 1 8068
refl 113
law 16156
subst 16155 113 17 2928 16157
subst 10407 17 113 16158 10414
= 16152 1
+ 11224 11364
+ 10420 16161
+ 64 16162
* 1648 113
* 10377 8068
= 1 16165
= 16165 1
+ 5 251
* 16168 8252
+ 17 436
* 16170 16090
= 16171 1
+ 64 11224
+ 10420 11364
+ 16173 16174
+ 11248 11249
* 127 436
+ 10439 16177
+ 16176 16178
= 16179 1
+ 11224 16174
+ 64 16181
+ 11249 16178
+ 11248 16183
= 16184 11267
+ 11249 10466
+ 10439 12605
= 16186 16187
spec 13646 10420 13647
spec 16188 11364 16189
refl 16182
law 16191
subst 16185 16181 16162 16190 16192
+ 16176 1
+ 11248 12605
= 16194 16195
spec 11384 11224 11385
spec 16196 16174 16197
subst 16180 16182 16163 16193 16198
* 5 8252
* 251 8252
+ 16200 16201
* 17 16090
* 436 16090
+ 16203 16204
= 16205 1
+ 16173 16201
+ 16176 16204
= 16208 16194
= 16204 1
+ 10751 16126
+ 11070 16132
= 16212 1
+ 10420 16126
+ 10439 16132
= 16215 10466
spec 11077 112 11078
refl 16214
law 16218
subst 16216 16126 11364 16217 16219
+ 1 16132
= 16212 16221
refl 16211
law 16223
subst 16222 10751 10420 11079 16224
subst 16213 16214 16174 16220 16225
* 436 8
+ 11070 11076
= 16227 16228
* 564 8
* 564 5
+ 16231 13790
= 16230 16232
all 16233
spec 74 251 2928
spec 16234 1 16235
spec 16229 112 16236
subst 16210 16211 16174 16226 16237
refl 16207
law 16239
subst 16209 16201 16174 16238 16240
+ 1 16204
= 16205 16242
= 16203 1
+ 59 11224
+ 69 11249
= 16246 13466
refl 16245
law 16248
subst 16247 59 64 12661 16249
spec 10606 1 10607
spec 72 112 16251
subst 16244 16245 16173 16250 16252
refl 16202
law 16254
subst 16243 16200 16173 16253 16255
subst 16206 16207 16175 16241 16256
* 16170 1
+ 70 11076
= 16258 16259
* 135 1
+ 1443 59
= 16261 16262
all 16263
spec 80 5 2928
spec 16264 251 16265
spec 16260 8252 16266
subst 16172 16202 16175 16257 16267
subst 16172 16175 16163 16199 16268
* 16168 113
* 16170 8068
= 16271 16258
refl 16270
law 16273
subst 16272 113 8252 15727 16274
* 1 8068
= 16165 16276
spec 10699 5 10700
refl 16164
law 16279
subst 16277 1648 16168 16278 16280
subst 16167 16270 16169 16275 16281
subst 16167 16169 16163 16269 16282
subst 16166 16164 16163 16283 16280
+ 10420 11224
+ 64 16285
+ 11364 16286
+ 10439 11249
+ 11248 16288
+ 16177 16289
= 16290 1
+ 11364 16285
+ 64 16292
+ 16177 16288
+ 11248 16294
= 16295 11267
= 16294 1
+ 11364 11224
+ 10420 16298
+ 16177 11249
+ 10439 16300
= 16301 10466
+ 16177 1
+ 1 16177
= 16303 16304
spec 15 11364 2928
spec 16305 11224 16306
refl 16299
law 16308
subst 16302 16298 16161 16307 16309
+ 16177 10466
+ 10439 16303
= 16311 16312
* 251 564
+ 16314 8
+ 16314 1
+ 5 16316
= 16315 16317
all 16318
spec 34 11364 2928
spec 16319 10420 16320
spec 16313 11224 16321
subst 16297 16299 16162 16310 16322
refl 16293
law 16324
subst 16296 16292 16162 16323 16325
+ 16177 11267
+ 11248 16303
= 16327 16328
spec 16319 64 16320
spec 16329 16285 16330
subst 16291 16293 16163 16326 16331
* 1648 1
+ 11224 16333
+ 11364 16334
+ 16177 16151
= 16336 16303
= 16151 1
+ 64 10420
+ 11224 16339
+ 11248 10439
+ 11249 16341
= 16342 1
+ 11224 10420
+ 64 16344
+ 11249 10439
+ 11248 16346
= 16347 11267
spec 13467 10420 13468
refl 16345
law 16350
subst 16348 16344 16285 16349 16351
+ 11249 11267
= 16353 16195
spec 13646 64 13647
spec 16354 10420 16355
subst 16343 16345 16286 16352 16356
= 16151 12605
= 16150 1
* 16168 1
* 16170 5
= 16361 1
+ 59 10751
+ 69 11070
= 16364 1
+ 64 10751
+ 11248 11070
= 16367 11267
refl 16366
law 16369
subst 16368 10751 10420 11079 16370
= 16364 11083
refl 16363
law 16373
subst 16372 59 64 12661 16374
subst 16365 16366 16339 16371 16375
spec 16260 1 16266
subst 16362 16363 16339 16376 16377
= 16150 64
refl 16333
law 16380
subst 16379 1648 16168 16278 16381
subst 16359 16360 16339 16378 16382
refl 16334
law 16384
subst 16358 16333 16339 16383 16385
subst 16338 16340 16286 16357 16386
refl 16335
law 16388
subst 16337 16334 16286 16387 16389
+ 1 16151
= 16152 16391
+ 16126 16334
refl 16393
law 16394
subst 16392 16126 11364 16217 16395
subst 16160 16335 16287 16390 16396
subst 16160 16287 16163 16332 16397
subst 16160 16163 16164 16284 16398
subst 16154 113 17 16159 16399
subst 16144 1648 127 16149 16400
mp 16140 16141 16401
intro 16402
mp 16137 2928 16403
intro 16404
gen 16405
mp 116 2928 16406
intro 16407
dne 16408
mp 16131 2928 16409
intro 16410
gen 16411
mp 131 2928 16412
intro 16413
dne 16414
intro 16415
intro 16416
gen 16417
gen 16418
gen 16419
gen 16420
mp 158 16125 16421
intro 16422
+ 1979 1
= 16424 133
imp 16425 89
all 16426
imp 16427 89
+ 6558 1
= 16429 1979
imp 16430 89
all 16431
imp 16432 89
+ 1979 8
= 16434 133
spec 16431 8 2928
+ 6558 18
= 16437 8252
+ 10377 1
= 16437 16439
= 16437 1
+ 112 251
+ 5 16442
+ 1 16443
+ 1648 113
+ 10377 8068
= 1 16446
= 16446 1
+ 16168 8252
+ 16170 16090
= 16450 1
+ 1 16442
+ 5 16452
spec 32 16442 10859
+ 251 8252
+ 5 16455
+ 436 16090
+ 17 16457
= 16458 25
= 16457 1
+ 1 1979
+ 5 6558
= 16462 8
spec 10699 112 10700
refl 16461
law 16465
subst 16463 1979 16442 16464 16466
+ 436 8
+ 5 714
= 16468 16469
+ 564 8
+ 5 5917
= 16471 16472
all 16473
spec 34 251 2928
spec 16474 1 16475
spec 16470 112 16476
subst 16460 16461 16452 16467 16477
refl 16456
law 16479
subst 16459 16455 16452 16478 16480
+ 16170 1
+ 17 714
= 16482 16483
spec 10496 251 10497
spec 16484 8252 16485
subst 16451 16456 16453 16481 16486
subst 16451 16453 16444 16454 16487
+ 16168 113
+ 16170 8068
= 16490 16482
refl 16489
law 16492
subst 16491 113 8252 15727 16493
+ 1 8068
= 16446 16495
refl 16445
law 16497
subst 16496 1648 16168 16278 16498
subst 16448 16489 16449 16494 16499
subst 16448 16449 16444 16488 16500
subst 16447 16445 16444 16501 16498
+ 16442 13
+ 127 436
+ 16504 10548
= 16505 1
+ 1 16168
+ 112 16507
+ 5 16170
+ 127 16509
= 16510 1
+ 112 16168
+ 1 16512
+ 127 16170
+ 5 16514
= 16515 8
+ 127 25
= 16517 16076
spec 11002 5 11003
spec 16518 251 16519
refl 16513
law 16521
subst 16516 16512 16443 16520 16522
spec 11012 16168 11013
subst 16511 16513 16444 16523 16524
+ 251 13
+ 112 16526
+ 436 10548
+ 127 16528
= 16529 128
= 16528 1
+ 1 1648
+ 5 10377
= 16533 8
refl 16532
law 16535
subst 16534 1648 16168 16278 16536
spec 16470 5 16476
subst 16531 16532 16507 16537 16538
refl 16527
law 16540
subst 16530 16526 16507 16539 16541
+ 16504 1
+ 127 714
= 16543 16544
+ 1648 1
= 16546 10999
all 16547
spec 23 112 2928
spec 16548 251 16549
spec 16545 13 16550
subst 16506 16527 16508 16542 16551
subst 16506 16508 16444 16525 16552
+ 16442 8
+ 16504 18
= 16555 16543
refl 16554
law 16557
subst 16556 8 13 10801 16558
+ 1 18
= 16437 16560
refl 16434
law 16562
subst 16561 1979 16442 16464 16563
subst 16441 16554 16503 16559 16564
subst 16441 16503 16444 16553 16565
subst 16441 16444 16445 16502 16566
subst 16440 113 17 16159 16567
subst 16438 1648 127 16149 16568
mp 16435 16436 16569
intro 16570
mp 16433 2928 16571
intro 16572
gen 16573
mp 116 2928 16574
intro 16575
dne 16576
mp 16428 2928 16577
intro 16578
gen 16579
mp 131 2928 16580
intro 16581
dne 16582
intro 16583
intro 16584
gen 16585
gen 16586
gen 16587
gen 16588
mp 145 16423 16589
intro 16590
= 11010 17
spec 15329 8 2928
+ 251 18
= 16594 1
= 16594 13
= 1 7936
subst 16597 8068 112 2928 8075
refl 112
law 16599
subst 12409 112 8068 16598 16600
+ 1 16090
+ 7936 5
= 1 16603
= 16603 1
+ 8249 5
= 16606 1
+ 5 9334
spec 32 127 10859
+ 17 1648
= 16610 25
spec 10767 1 10768
refl 11011
law 16613
subst 16611 128 9334 16612 16614
+ 8249 1
+ 17 297
= 16616 16617
spec 10496 127 10497
spec 16618 1 16619
subst 16607 11011 16608 16615 16620
subst 16607 16608 16602 16609 16621
= 16603 13
spec 10767 5 10768
refl 11316
law 16625
subst 16623 8068 16090 16624 16626
subst 16605 16099 16602 16622 16627
subst 16604 11316 16602 16628 16626
+ 127 13
+ 251 10548
= 16631 1
+ 5 7936
= 16633 8
refl 16495
law 16635
subst 16634 8068 16090 16624 16636
all 16470
spec 34 127 2928
spec 16638 1 16639
spec 11001 5 16640
subst 16632 16495 16602 16637 16641
= 16594 297
refl 11010
law 16644
subst 16643 8 13 10801 16645
subst 16595 16630 16602 16642 16646
subst 16595 16602 11316 16629 16647
subst 16596 8068 112 16601 16648
subst 16595 113 17 16159 16649
mp 16592 16593 16650
intro 16651
mp 15331 2928 16652
intro 16653
gen 16654
mp 116 2928 16655
intro 16656
dne 16657
mp 10049 2928 16658
intro 16659
gen 16660
mp 116 2928 16661
intro 16662
dne 16663
intro 16664
intro 16665
gen 16666
gen 16667
gen 16668
mp 126 16591 16669
intro 16670
= 5623 1
spec 106 0 2928
= 5625 1
subst 16674 5 1 2928 6066
mp 16672 16673 16675
intro 16676
intro 16677
gen 16678
gen 16679
mp 111 16671 16680
intro 16681
= 5337 193
spec 100 51 2928
= 1 6
subst 16685 193 216 13223 15886
subst 13208 216 193 16686 13206
mp 16683 16684 16687
intro 16688
gen 16689
mp 103 16682 16690
intro 16691
spec 95 1 2928
spec 3 1 2928
mp 3 16693 16694
intro 16695
gen 16696
mp 98 16692 16697
intro 16698
= 13209 1
spec 90 0 2928
mp 16700 16701 13213
intro 16702
gen 16703
mp 93 16699 16704
intro 16705
* 69 193
* 5 193
* 17 16708
= 16707 16709
imp 84 16710
all 16711
* 59 0
* 1 0
* 5 16714
= 16713 16715
ind 84
* 69 0
= 16718 1
* 5 0
* 17 0
= 16721 70
= 1 16720
mul0 1
law 16724
refl 16714
law 16726
subst 16723 16714 0 16725 16727
refl 16720
law 16729
subst 16722 0 16714 16728 16730
= 1 16721
mul0 5
law 16733
subst 16732 16720 0 16734 16730
subst 14736 16720 16715 16731 16735
mul0 59
law 16737
subst 16719 0 16715 16736 16738
mp 16716 16717 16739
* 1537 6
= 16741 1
+ 82 69
* 1537 5
+ 16744 1537
= 16745 1
+ 83 69
+ 13897 1537
= 16748 1
+ 59 5
* 17 16750
+ 69 17
* 112 16752
= 16753 1443
* 17 6
= 1 16755
mulS 5 1
law 16757
refl 16708
law 16759
subst 16756 16708 16750 16758 16760
refl 16751
law 16762
subst 16754 16750 16708 16761 16763
= 1 16753
+ 69 1
* 112 16766
+ 13897 1443
= 16767 16768
spec 11451 59 11452
spec 16769 5 16770
subst 16765 16751 16747 16771 16763
subst 16749 16751 16709 16764 16772
= 16745 12966
refl 16743
law 16775
subst 16774 82 83 2928 16776
subst 16746 16747 16709 16773 16777
mulS 69 1
law 16779
subst 16742 16743 16709 16778 16780
intro 16781
gen 16782
mp 16712 16740 16783
gen 16784
gen 16785
mp 87 16706 16786
intro 16787
+ 112 17
* 16789 5
= 16790 1
* 1 18
* 5 16789
= 16793 1
+ 12573 64
+ 11224 11248
= 16796 1
+ 70 64
+ 148 11248
+ 148 1
= 16799 16800
spec 66 1 2928
spec 65 5 16802
refl 16798
law 16804
subst 16801 64 59 16803 16805
+ 1 11248
= 16796 16807
spec 65 17 16802
refl 16795
law 16810
subst 16808 12573 70 16809 16811
subst 16797 16798 77 16806 16812
* 5 113
+ 11224 59
= 16814 16815
spec 73 17 10643
spec 16816 5 16817
subst 16794 16795 77 16813 16818
* 16789 1
* 1 16789
= 16820 16821
spec 66 18 2928
spec 16822 1 16823
subst 16791 16792 77 16819 16824
gen 16825
gen 16826
gen 16827
mp 81 16788 16828
intro 16829
* 17 15910
* 17 193
+ 69 16832
= 16831 16833
imp 72 16834
all 16835
* 5 13209
+ 59 16720
= 16837 16838
ind 72
* 17 5623
= 16841 1
= 69 1
+ 59 0
+ 69 0
= 16845 16766
refl 16844
law 16847
subst 16846 0 16720 16735 16848
= 1 16845
add0 59
law 16851
subst 16850 16844 59 16852 16848
subst 16843 16844 16838 16849 16853
= 16841 70
refl 16837
law 16856
subst 16855 13209 1 13213 16857
subst 16842 59 16838 16854 16858
mp 16839 16840 16859
* 112 15924
= 16861 1
* 17 9
* 112 508
= 16864 1
+ 68 17
* 112 18
+ 16867 112
= 16868 1
+ 71 17
+ 1537 148
+ 16871 112
= 16872 1
+ 70 17
+ 69 16874
+ 148 112
+ 1537 16876
+ 1537 1
= 16877 16878
* 112 6
= 1 16880
mulS 17 1
law 16882
refl 16832
law 16884
subst 16881 16832 16874 16883 16885
refl 16875
law 16887
subst 16879 16874 16832 16886 16888
+ 16871 1
+ 1537 16800
= 16890 16891
+ 11219 5
+ 16893 1
+ 11219 8
= 16894 16895
all 16896
spec 23 69 2928
spec 16897 70 16898
spec 16892 17 16899
subst 16873 16875 16833 16889 16900
= 16868 8252
refl 16866
law 16903
subst 16902 68 71 2928 16904
subst 16869 16870 16833 16901 16905
mulS 17 8
law 16907
subst 16865 16866 16833 16906 16908
= 16861 1443
addS 5 1
law 16911
refl 16831
law 16913
subst 16910 15910 9 16912 16914
subst 16862 16863 16833 16909 16915
intro 16916
gen 16917
mp 16836 16860 16918
gen 16919
gen 16920
mp 75 16830 16921
intro 16922
= 16708 14762
imp 65 16924
all 16925
= 16714 48
ind 65
= 16720 1
* 0 5
= 1 16930
spec 49 1 2928
refl 48
law 16933
subst 16931 48 0 16932 16934
subst 16929 0 48 16935 16725
mp 16927 16928 16936
= 16755 1
= 16752 1
+ 64 5
= 1 7390
spec 62 1 2928
spec 61 5 16942
refl 14762
law 16944
subst 16941 14762 16940 16943 16945
= 16752 42
refl 16750
law 16948
subst 16947 59 64 2928 16949
subst 16939 16940 14762 16946 16950
subst 16938 16750 14762 16951 16758
intro 16952
gen 16953
mp 16926 16937 16954
gen 16955
mp 67 16923 16956
intro 16957
* 6 193
+ 16708 193
= 16959 16960
imp 61 16961
all 16962
+ 16714 0
= 14886 16964
ind 61
= 14890 1
+ 16720 0
= 1 16968
add0 16714
law 16970
refl 16964
law 16972
subst 16969 16964 16714 16971 16973
subst 14736 16714 16964 16974 16728
subst 16967 0 16964 16975 14894
mp 16965 16966 16976
* 168 6
= 16978 1
+ 340 168
= 16980 1
+ 60 6
+ 69 5
+ 16983 168
= 16984 1
+ 60 5
s 16986
+ 16983 17
s 16988
= 16989 1
+ 16750 1
s 16991
+ 16752 5
s 16993
= 16994 1
+ 16750 193
+ 16752 6
= 16997 15912
refl 16996
law 16999
subst 16998 16750 16708 16761 17000
= 1 16997
addS 16750 1
law 17003
subst 17002 16996 16992 17004 17000
subst 16995 16996 16960 17001 17005
= 16989 193
+ 16983 1
+ 16766 5
= 17008 17009
+ 1631 1
+ 16878 5
= 17011 17012
all 17013
spec 29 59 2928
spec 17014 1 17015
spec 17010 5 17016
refl 16987
law 17018
subst 17007 16986 16991 17017 17019
subst 16990 16992 16960 17006 17020
addS 60 5
law 17022
subst 16985 16987 16960 17021 17023
= 16980 15916
subst 17025 58 60 2928 15014
subst 16981 16982 16960 17024 17026
mulS 6 1
law 17028
subst 16979 15012 16960 17027 17029
intro 17030
gen 17031
mp 16963 16977 17032
gen 17033
mp 63 16958 17034
intro 17035
* 51 193
= 17037 193
imp 56 17038
all 17039
* 51 0
= 17041 0
ind 56
mul0 51
law 17044
mp 17042 17043 17045
* 51 6
= 17047 1
+ 55 51
+ 217 51
= 17050 1
+ 55 0
s 17052
+ 217 0
s 17054
= 17055 1
s 55
= 218 193
refl 17057
law 17059
subst 17058 55 1 2928 17060
= 17055 193
add0 55
law 17063
refl 17053
law 17065
subst 17062 17052 55 17064 17066
subst 17056 17057 193 17061 17067
addS 55 0
law 17069
subst 17051 17053 193 17068 17070
mulS 51 1
law 17072
subst 17048 17049 193 17071 17073
intro 17074
gen 17075
mp 17040 17046 17076
mp 57 17036 17077
intro 17078
= 6071 1
+ 16714 1
+ 16720 5
= 17082 1
= 17082 13
refl 17081
law 17085
subst 17084 16714 0 16725 17086
subst 17083 2 1 16694 17087
mulS 1 0
law 17089
subst 17080 17081 1 17088 17090
gen 17091
mp 54 17079 17092
intro 17093
* 0 193
= 17095 0
imp 49 17096
all 17097
* 0 0
= 17099 0
ind 49
mul0 0
law 17102
mp 17100 17101 17103
* 0 6
= 17105 1
+ 48 0
+ 16930 0
= 17108 1
add0 48
law 17110
subst 17109 48 0 2928 17111
mulS 0 1
law 17113
subst 17106 17107 0 17112 17114
intro 17115
gen 17116
mp 17098 17104 17117
mp 50 17094 17118
intro 17119
= 113 25
imp 17121 9331
= 128 8
= 127 5
imp 17123 17124
all 17125
spec 40 17 2928
spec 17126 5 17127
spec 17122 1 17128
= 135 1
= 15972 1
spec 14 5 13205
subst 17131 13 8 17132 2928
subst 17130 42 8 17133 16008
mp 36 17129 17134
intro 17135
gen 17136
gen 17137
gen 17138
mp 47 17120 17139
intro 17140
+ 17 193
= 17142 15910
imp 17143 37
imp 38 17144
all 17145
= 5623 13209
imp 17147 104
ind 38
subst 16674 13209 1 13213 2928
subst 7371 5623 1 17150 15929
intro 17151
mp 17148 17149 17152
= 15967 9
inj 25 8
law 17155
+ 112 6
= 17157 1
subst 17158 15910 9 16912 2928
= 1 17157
addS 17 1
law 17161
refl 17142
law 17163
subst 17160 17142 15967 17162 17164
subst 15970 17142 9 17159 17165
mp 17154 17156 17166
mp 36 2928 17167
intro 17168
intro 17169
gen 17170
mp 17146 17153 17171
gen 17172
gen 17173
mp 41 17141 17174
intro 17175
+ 112 18
= 17177 1
+ 16789 5
= 17179 1
+ 10548 1
+ 17 112
+ 17182 1
= 17183 11294
spec 10496 17 10497
spec 17184 1 17185
= 17179 13
spec 8253 5 8254
refl 19
law 17189
subst 17187 18 10548 17188 17190
subst 17180 17181 31 17186 17191
= 1 17179
+ 16789 1
= 17194 11293
spec 11318 5 11319
spec 17195 1 17196
subst 17193 19 20 17197 17190
subst 17178 19 31 17192 17198
gen 17199
gen 17200
gen 17201
mp 35 17176 17202
intro 17203
+ 17 13
+ 135 17
= 1 17206
spec 11318 1 11319
spec 10495 5 17208
refl 26
law 17210
subst 17207 26 17205 17209 17211
= 17177 113
refl 20
law 17214
subst 17213 8 13 10801 17215
subst 17178 17205 26 17212 17216
subst 17180 20 26 17217 17197
gen 17218
gen 17219
gen 17220
mp 30 17204 17221
intro 17222
+ 18 193
+ 17 15910
= 17224 17225
imp 21 17226
all 17227
+ 8 0
+ 5 13209
= 17229 17230
ind 21
+ 18 0
= 17233 1
= 18 25
= 1 5623
refl 13209
law 17237
subst 17236 13209 1 13213 17238
refl 8
law 17240
subst 17235 1 13209 17239 17241
add0 8
law 17243
subst 17234 8 17230 17242 17244
mp 17231 17232 17245
+ 16789 6
= 17247 1
s 19
s 17179
= 17250 1
s 20
s 17177
= 17253 1
+ 17 9
+ 112 508
= 17256 113
= 1 15924
subst 17258 15910 9 16912 15940
refl 17255
law 17260
subst 17257 9 15910 17259 17261
= 1 17256
addS 17 8
law 17264
subst 17263 17255 17252 17265 17261
subst 17254 17255 17225 17262 17266
= 17250 193
refl 17249
law 17269
subst 17268 19 20 2928 17270
subst 17251 17252 17225 17267 17271
addS 18 1
law 17273
subst 17248 17249 17225 17272 17274
intro 17275
gen 17276
mp 17228 17246 17277
gen 17278
gen 17279
mp 24 17223 17280
intro 17281
= 15910 13152
imp 14 17283
all 17284
= 13209 2
ind 14
= 1 6119
refl 2
law 17289
subst 17288 2 1 16694 17290
subst 16672 1 2 17291 13213
mp 17286 17287 17292
= 508 1
s 13
= 1 13155
spec 11 1 2928
spec 10 5 17297
subst 17296 13152 17295 17298 13225
= 508 193
refl 9
law 17301
subst 17300 8 13 2928 17302
subst 17294 17295 13152 17299 17303
subst 15925 9 13152 17304 16912
intro 17305
gen 17306
mp 17285 17293 17307
gen 17308
mp 16 17282 17309
intro 17310
+ 6 193
s 15910
= 17312 17313
imp 10 17314
all 17315
+ 193 0
= 17317 13210
ind 10
+ 6 0
= 17320 1
subst 15861 1 13209 17239 15886
add0 193
law 17323
subst 17321 193 13210 17322 17324
mp 17318 17319 17325
+ 168 6
= 17327 1
s 7
s 13158
= 17330 1
s 9
s 508
= 17333 193
refl 17332
law 17335
subst 17334 9 15910 17259 17336
= 17330 193
refl 17329
law 17339
subst 17338 7 9 2928 17340
subst 17331 17332 17313 17337 17341
addS 6 1
law 17343
subst 17328 17329 17313 17342 17344
intro 17345
gen 17346
mp 17316 17326 17347
gen 17348
mp 12 17311 17349
intro 17350
+ 0 193
= 17352 193
imp 3 17353
all 17354
+ 0 0
= 17356 0
ind 3
add0 0
law 17359
mp 17357 17358 17360
+ 0 6
= 17362 1
s 2
s 6119
= 17365 193
refl 17364
law 17367
subst 17366 2 1 2928 17368
addS 0 1
law 17370
subst 17363 17364 193 17369 17371
intro 17372
gen 17373
mp 17355 17361 17374
mp 4 17351 17375"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n3)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ n2) + n12) = n7) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = n2) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n2) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ n2) + n14) = n9) → False)) → False) → (n13 = 0)) → ((((∀ n14 : Nat, (((n9 + n14) = n2) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n9 + n14) = n2) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n2) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n9) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n13) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n11 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n3) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n3 + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n3 + n9) = n2) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n6 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n5 + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n12) = n7) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n5 : Nat, ((n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)) → False)) → False) → False)) → False) → (n4 = ((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n3) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n3 + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n3 + n9) = n2) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n4 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = n3) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n3 + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n3 + n7) = n2) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n3) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n4 = (n6 * n5)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (Nat.succ n1)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ n1) + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1)) → False)) → False) → ((n2 + n3) = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ n1) + n4) = (Nat.succ n0)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * (n2 + n3)) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)) → False)) → False) → False)) → False) → ((((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n13) = n8) → False)) → False) → (n12 = 0)) → ((((∀ n13 : Nat, (((n8 + n13) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n8 + n13) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n8) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n12) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n10 = (n11 * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n4)) → False)) → False) → False)) → False) → (n5 = (((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n4))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n3))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ n2) + n12) = n7)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = n2)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = n2) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n2)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)))) ∧ ((((∃ n14 : Nat, (((Nat.succ n2) + n14) = n9)) → (n13 = 0)) ∧ ((∃ n14 : Nat, ((n9 + n14) = n2)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n9 + n14) = n2) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n2)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n9)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n13) = n15))))))))))) ∧ (n11 = (n12 * n13)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)))) ∧ ((((∃ n9 : Nat, (((Nat.succ n2) + n9) = n3)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n3 + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n3 + n9) = n2) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ (n6 = (n7 * n8)))))) ∧ (n4 = (n5 + n6)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ (Nat.succ 0)))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n12) = n7)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n5 : Nat, (n0 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)))) → (n4 = ((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)))) ∧ ((((∃ n9 : Nat, (((Nat.succ n2) + n9) = n3)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n3 + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n3 + n9) = n2) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ (n4 = (n7 * n8)))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → ((((∃ n7 : Nat, (((Nat.succ n2) + n7) = n3)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n3 + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n3 + n7) = n2) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n3)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) → (n4 = (n6 * n5)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = (Nat.succ n1))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ n1) + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1))) → ((n2 + n3) = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ n0))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n0))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * (n2 + n3)) = n5))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7))) + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)))) ∧ ((((∃ n13 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n13) = n8)) → (n12 = 0)) ∧ ((∃ n13 : Nat, ((n8 + n13) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n8 + n13) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n8)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n12) = n14))))))))))) ∧ (n10 = (n11 * n12)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → (((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)))) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n4)))) → (n5 = (((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n4))))))))))))))))) :=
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
