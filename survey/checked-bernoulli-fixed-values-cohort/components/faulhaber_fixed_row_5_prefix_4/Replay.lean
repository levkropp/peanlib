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
s 680
+ 681 2
= 682 45
imp 683 8
all 684
imp 685 8
imp 686 92
= 94 680
imp 688 8
all 689
imp 690 8
= 100 680
= 52 680
imp 693 8
all 694
imp 695 8
imp 696 156
all 697
all 698
* 681 4
s 700
= 160 701
imp 702 8
all 703
imp 704 8
* 2 701
+ 706 45
= 12 707
imp 708 8
all 709
imp 710 8
imp 711 8
imp 705 712
imp 713 8
imp 714 8
imp 699 715
imp 716 8
imp 717 8
imp 116 718
imp 719 8
imp 720 8
all 721
imp 722 8
imp 723 8
all 724
imp 725 8
imp 726 271
imp 727 8
imp 728 8
imp 692 729
imp 730 8
imp 731 8
all 732
imp 733 8
imp 734 8
all 735
imp 736 8
imp 737 8
all 738
imp 739 8
imp 740 8
all 741
imp 742 8
imp 691 743
imp 744 8
imp 687 745
imp 746 8
imp 747 294
imp 748 8
imp 749 8
imp 679 750
imp 751 8
imp 752 8
all 753
imp 754 8
imp 755 8
all 756
imp 757 8
imp 758 325
imp 759 8
imp 760 8
imp 67 761
imp 762 8
imp 763 8
all 764
imp 765 8
imp 766 8
all 767
imp 768 8
imp 664 769
all 770
imp 771 8
imp 660 772
imp 773 8
imp 774 8
imp 21 775
imp 776 8
imp 777 8
all 778
imp 779 8
imp 780 8
all 781
imp 782 8
* 1 45
s 784
= 197 785
imp 786 8
all 787
imp 788 8
* 2 785
+ 790 25
= 233 791
imp 792 8
all 793
imp 794 8
imp 795 8
imp 789 796
imp 797 8
* 103 45
s 799
= 24 800
imp 801 8
all 802
imp 803 8
* 2 800
+ 805 22
= 233 806
imp 807 8
all 808
imp 809 8
imp 810 8
imp 804 811
imp 812 8
* 644 45
s 814
= 52 815
imp 816 8
all 817
imp 818 8
* 2 815
+ 820 12
= 233 821
imp 822 8
all 823
imp 824 8
imp 825 8
imp 819 826
imp 827 8
* 1 22
+ 0 829
* 680 12
+ 830 831
s 681
s 833
s 834
s 835
* 836 4
+ 832 837
= 2 838
imp 828 839
imp 813 840
imp 798 841
imp 783 842
all 843
all 844
all 845
all 846
all 847
all 848
= 25 262
imp 850 8
imp 612 851
imp 852 8
imp 853 8
imp 505 854
imp 855 8
imp 856 8
all 857
imp 858 8
imp 859 8
all 860
imp 861 8
* 26 233
s 863
= 52 864
imp 865 8
all 866
imp 867 8
* 2 864
+ 869 12
= 363 870
imp 871 8
all 872
imp 873 8
imp 874 8
imp 868 875
imp 876 8
= 160 25
imp 878 8
all 879
imp 880 8
imp 881 92
+ 25 2
= 883 45
imp 884 8
all 885
imp 886 8
+ 363 22
= 888 99
= 160 200
imp 890 8
all 891
imp 892 8
+ 205 45
= 12 894
imp 895 8
all 896
imp 897 8
imp 898 8
imp 893 899
imp 900 8
imp 901 8
imp 196 902
imp 903 8
imp 904 8
imp 116 905
imp 906 8
imp 907 8
all 908
imp 909 8
imp 910 8
all 911
imp 912 8
= 52 75
imp 914 8
all 915
imp 916 8
imp 917 156
all 918
all 919
* 86 4
s 921
= 197 922
imp 923 8
all 924
imp 925 8
* 2 922
+ 927 25
= 12 928
imp 929 8
all 930
imp 931 8
imp 932 8
imp 926 933
imp 934 8
imp 935 8
imp 920 936
imp 937 8
imp 938 8
imp 116 939
imp 940 8
imp 941 8
all 942
imp 943 8
imp 944 8
all 945
imp 946 8
imp 947 268
imp 948 8
imp 949 8
imp 913 950
imp 951 8
imp 952 8
imp 889 953
imp 954 8
imp 955 8
all 956
imp 957 8
imp 958 8
all 959
imp 960 8
imp 961 8
all 962
imp 963 8
imp 964 8
all 965
imp 966 8
imp 887 967
imp 968 8
imp 882 969
imp 970 8
* 2 4
= 12 972
imp 971 973
imp 877 974
imp 862 975
all 976
all 977
all 978
all 979
all 980
all 981
all 982
= 197 22
imp 984 8
all 985
imp 986 8
= 4 0
imp 987 988
+ 22 2
= 990 25
imp 991 8
all 992
imp 993 8
+ 233 22
= 995 363
= 160 922
imp 997 8
all 998
imp 999 8
+ 927 45
= 12 1001
imp 1002 8
all 1003
imp 1004 8
imp 1005 8
imp 1000 1006
imp 1007 8
imp 1008 8
imp 920 1009
imp 1010 8
imp 1011 8
imp 116 1012
imp 1013 8
imp 1014 8
all 1015
imp 1016 8
imp 1017 8
all 1018
imp 1019 8
= 52 68
imp 1021 8
all 1022
imp 1023 8
imp 1024 156
all 1025
all 1026
s 496
* 1028 4
s 1029
= 197 1030
imp 1031 8
all 1032
imp 1033 8
* 2 1030
+ 1035 25
= 12 1036
imp 1037 8
all 1038
imp 1039 8
imp 1040 8
imp 1034 1041
imp 1042 8
imp 1043 8
imp 1027 1044
imp 1045 8
imp 1046 8
imp 116 1047
imp 1048 8
imp 1049 8
all 1050
imp 1051 8
imp 1052 8
all 1053
imp 1054 8
* 262 45
= 1056 12
imp 1057 8
imp 261 1058
imp 1059 8
imp 1060 8
imp 1055 1061
imp 1062 8
imp 1063 8
imp 1020 1064
imp 1065 8
imp 1066 8
imp 996 1067
imp 1068 8
imp 1069 8
all 1070
imp 1071 8
imp 1072 8
all 1073
imp 1074 8
imp 1075 8
all 1076
imp 1077 8
imp 1078 8
all 1079
imp 1080 8
imp 994 1081
imp 1082 8
imp 989 1083
imp 1084 8
= 197 23
imp 1086 8
all 1087
imp 1088 8
imp 1089 92
= 24 25
imp 1091 8
all 1092
imp 1093 8
+ 234 22
= 1095 363
= 52 198
imp 1097 8
all 1098
imp 1099 8
imp 1100 156
all 1101
all 1102
s 1028
* 1104 4
s 1105
= 197 1106
imp 1107 8
all 1108
imp 1109 8
* 2 1106
+ 1111 25
= 12 1112
imp 1113 8
all 1114
imp 1115 8
imp 1116 8
imp 1110 1117
imp 1118 8
imp 1119 8
imp 1103 1120
imp 1121 8
imp 1122 8
imp 116 1123
imp 1124 8
imp 1125 8
all 1126
imp 1127 8
imp 1128 8
all 1129
imp 1130 8
imp 1131 268
imp 1132 8
imp 1133 8
imp 1020 1134
imp 1135 8
imp 1136 8
imp 1096 1137
imp 1138 8
imp 1139 8
all 1140
imp 1141 8
imp 1142 8
all 1143
imp 1144 8
imp 1145 8
all 1146
imp 1147 8
imp 1148 8
all 1149
imp 1150 8
imp 1094 1151
imp 1152 8
imp 1090 1153
imp 1154 8
+ 27 2
= 1156 23
imp 1157 8
all 1158
imp 1159 8
= 624 0
imp 1160 1161
= 24 26
imp 1163 8
all 1164
imp 1165 8
= 1095 506
= 52 384
imp 1168 8
all 1169
imp 1170 8
imp 1171 156
all 1172
all 1173
s 86
* 1175 4
s 1176
= 160 1177
imp 1178 8
all 1179
imp 1180 8
* 2 1177
+ 1182 45
= 12 1183
imp 1184 8
all 1185
imp 1186 8
imp 1187 8
imp 1181 1188
imp 1189 8
imp 1190 8
imp 1174 1191
imp 1192 8
imp 1193 8
imp 116 1194
imp 1195 8
imp 1196 8
all 1197
imp 1198 8
imp 1199 8
all 1200
imp 1201 8
+ 45 25
* 262 1203
= 1204 12
imp 1205 8
imp 261 1206
imp 1207 8
imp 1208 8
imp 1131 1209
imp 1210 8
imp 1211 8
imp 1202 1212
imp 1213 8
imp 1214 8
imp 1167 1215
imp 1216 8
imp 1217 8
all 1218
imp 1219 8
imp 1220 8
all 1221
imp 1222 8
imp 1223 8
all 1224
imp 1225 8
imp 1226 8
all 1227
imp 1228 8
imp 1166 1229
imp 1230 8
imp 1162 1231
imp 1232 8
imp 1155 1233
imp 1085 1234
all 1235
all 1236
all 1237
all 1238
* 680 4
s 1240
= 24 1241
imp 1242 8
all 1243
imp 1244 8
* 2 1241
+ 1246 22
= 12 1247
imp 1248 8
all 1249
imp 1250 8
imp 1251 8
imp 1245 1252
imp 1253 8
= 44 645
imp 1255 8
all 1256
imp 1257 8
imp 383 750
imp 1259 8
imp 1260 8
all 1261
imp 1262 8
imp 1263 8
all 1264
imp 1265 8
imp 1266 325
imp 1267 8
imp 1268 8
imp 67 1269
imp 1270 8
imp 1271 8
all 1272
imp 1273 8
imp 1274 8
all 1275
imp 1276 8
imp 1258 1277
all 1278
imp 1279 8
imp 1254 1280
imp 1281 8
imp 1282 8
imp 21 1283
imp 1284 8
imp 1285 8
all 1286
imp 1287 8
imp 1288 8
all 1289
imp 1290 8
* 1 233
s 1292
= 160 1293
imp 1294 8
all 1295
imp 1296 8
* 2 1293
+ 1298 45
= 363 1299
imp 1300 8
all 1301
imp 1302 8
imp 1303 8
imp 1297 1304
imp 1305 8
* 103 233
s 1307
= 197 1308
imp 1309 8
all 1310
imp 1311 8
* 2 1308
+ 1313 25
= 363 1314
imp 1315 8
all 1316
imp 1317 8
imp 1318 8
imp 1312 1319
imp 1320 8
* 644 233
s 1322
= 24 1323
imp 1324 8
all 1325
imp 1326 8
* 2 1323
+ 1328 22
= 363 1329
imp 1330 8
all 1331
imp 1332 8
imp 1333 8
imp 1327 1334
imp 1335 8
* 645 233
s 1337
= 52 1338
imp 1339 8
all 1340
imp 1341 8
* 2 1338
+ 1343 12
= 363 1344
imp 1345 8
all 1346
imp 1347 8
imp 1348 8
imp 1342 1349
imp 1350 8
* 1 25
+ 0 1352
* 680 22
+ 1353 1354
* 836 12
+ 1355 1356
+ 1357 837
= 2 1358
imp 1351 1359
imp 1336 1360
imp 1321 1361
imp 1306 1362
imp 1291 1363
all 1364
all 1365
all 1366
all 1367
all 1368
all 1369
all 1370
imp 1239 1371
imp 983 1372
imp 849 1373
imp 643 1374"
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
s 881
+ 882 1
= 883 251
imp 884 89
all 885
imp 886 89
imp 887 191
= 297 881
imp 889 89
all 890
imp 891 89
= 303 881
= 169 881
imp 894 89
all 895
imp 896 89
imp 897 359
all 898
all 899
* 882 5
s 901
= 363 902
imp 903 89
all 904
imp 905 89
* 1 902
+ 907 251
= 17 908
imp 909 89
all 910
imp 911 89
imp 912 89
imp 906 913
imp 914 89
imp 915 89
imp 900 916
imp 917 89
imp 918 89
imp 319 919
imp 920 89
imp 921 89
all 922
imp 923 89
imp 924 89
all 925
imp 926 89
imp 927 473
imp 928 89
imp 929 89
imp 893 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
imp 892 944
imp 945 89
imp 888 946
imp 947 89
imp 948 496
imp 949 89
imp 950 89
imp 880 951
imp 952 89
imp 953 89
all 954
imp 955 89
imp 956 89
all 957
imp 958 89
imp 959 526
imp 960 89
imp 961 89
imp 271 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 865 970
all 971
imp 972 89
imp 861 973
imp 974 89
imp 975 89
imp 231 976
imp 977 89
imp 978 89
all 979
imp 980 89
imp 981 89
all 982
imp 983 89
* 51 251
s 985
= 400 986
imp 987 89
all 988
imp 989 89
* 1 986
+ 991 127
= 436 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 990 997
imp 998 89
* 306 251
s 1000
= 233 1001
imp 1002 89
all 1003
imp 1004 89
* 1 1001
+ 1006 112
= 436 1007
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
imp 1005 1012
imp 1013 89
* 845 251
s 1015
= 169 1016
imp 1017 89
all 1018
imp 1019 89
* 1 1016
+ 1021 17
= 436 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1020 1027
imp 1028 89
* 51 112
+ 0 1030
* 881 17
+ 1031 1032
s 882
s 1034
s 1035
s 1036
* 1037 5
+ 1033 1038
= 1 1039
imp 1029 1040
imp 1014 1041
imp 999 1042
imp 984 1043
all 1044
all 1045
all 1046
all 1047
all 1048
all 1049
imp 1050 1050
= 127 59
imp 1052 89
imp 813 1053
imp 1054 89
imp 1055 89
imp 706 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
* 234 436
s 1065
= 169 1066
imp 1067 89
all 1068
imp 1069 89
* 1 1066
+ 1071 17
= 564 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1070 1077
imp 1078 89
= 363 127
imp 1080 89
all 1081
imp 1082 89
imp 1083 191
= 128 251
imp 1085 89
all 1086
imp 1087 89
+ 564 112
= 1089 302
= 363 403
imp 1091 89
all 1092
imp 1093 89
+ 408 251
= 17 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 89
imp 1094 1100
imp 1101 89
imp 1102 89
imp 399 1103
imp 1104 89
imp 1105 89
imp 319 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
all 1112
imp 1113 89
= 169 279
imp 1115 89
all 1116
imp 1117 89
imp 1118 359
all 1119
all 1120
* 290 5
s 1122
= 400 1123
imp 1124 89
all 1125
imp 1126 89
* 1 1123
+ 1128 127
= 17 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1127 1134
imp 1135 89
imp 1136 89
imp 1121 1137
imp 1138 89
imp 1139 89
imp 319 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1148 470
imp 1149 89
imp 1150 89
imp 1114 1151
imp 1152 89
imp 1153 89
imp 1090 1154
imp 1155 89
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
all 1166
imp 1167 89
imp 1088 1168
imp 1169 89
imp 1084 1170
imp 1171 89
= 17 64
imp 1172 1173
imp 1079 1174
imp 1064 1175
all 1176
all 1177
all 1178
all 1179
all 1180
all 1181
all 1182
imp 1183 1183
= 400 112
imp 1185 89
all 1186
imp 1187 89
= 5 0
imp 1188 1189
= 113 127
imp 1191 89
all 1192
imp 1193 89
+ 436 112
= 1195 564
= 363 1123
imp 1197 89
all 1198
imp 1199 89
+ 1128 251
= 17 1201
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1200 1206
imp 1207 89
imp 1208 89
imp 1121 1209
imp 1210 89
imp 1211 89
imp 319 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
= 169 272
imp 1221 89
all 1222
imp 1223 89
imp 1224 359
all 1225
all 1226
s 697
* 1228 5
s 1229
= 400 1230
imp 1231 89
all 1232
imp 1233 89
* 1 1230
+ 1235 127
= 17 1236
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
imp 1234 1241
imp 1242 89
imp 1243 89
imp 1227 1244
imp 1245 89
imp 1246 89
imp 319 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
* 59 251
= 1256 17
imp 1257 89
imp 464 1258
imp 1259 89
imp 1260 89
imp 1255 1261
imp 1262 89
imp 1263 89
imp 1220 1264
imp 1265 89
imp 1266 89
imp 1196 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
imp 1194 1281
imp 1282 89
imp 1190 1283
imp 1284 89
= 400 232
imp 1286 89
all 1287
imp 1288 89
imp 1289 191
= 233 127
imp 1291 89
all 1292
imp 1293 89
+ 437 112
= 1295 564
= 169 401
imp 1297 89
all 1298
imp 1299 89
imp 1300 359
all 1301
all 1302
s 1228
* 1304 5
s 1305
= 400 1306
imp 1307 89
all 1308
imp 1309 89
* 1 1306
+ 1311 127
= 17 1312
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
imp 1310 1317
imp 1318 89
imp 1319 89
imp 1303 1320
imp 1321 89
imp 1322 89
imp 319 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 1328 89
all 1329
imp 1330 89
imp 1331 470
imp 1332 89
imp 1333 89
imp 1220 1334
imp 1335 89
imp 1336 89
imp 1296 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 1294 1351
imp 1352 89
imp 1290 1353
imp 1354 89
+ 235 1
= 1356 232
imp 1357 89
all 1358
imp 1359 89
= 8 0
imp 1360 1361
= 233 234
imp 1363 89
all 1364
imp 1365 89
= 1295 707
= 169 585
imp 1368 89
all 1369
imp 1370 89
imp 1371 359
all 1372
all 1373
s 290
* 1375 5
s 1376
= 363 1377
imp 1378 89
all 1379
imp 1380 89
* 1 1377
+ 1382 251
= 17 1383
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
imp 1381 1388
imp 1389 89
imp 1390 89
imp 1374 1391
imp 1392 89
imp 1393 89
imp 319 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
+ 251 127
* 59 1403
= 1404 17
imp 1405 89
imp 464 1406
imp 1407 89
imp 1408 89
imp 1331 1409
imp 1410 89
imp 1411 89
imp 1402 1412
imp 1413 89
imp 1414 89
imp 1367 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
imp 1366 1429
imp 1430 89
imp 1362 1431
imp 1432 89
imp 1355 1433
imp 1285 1434
all 1435
all 1436
all 1437
all 1438
imp 1439 1439
= 169 0
imp 1441 89
all 1442
imp 1443 89
imp 1444 359
all 1445
all 1446
imp 319 89
imp 1447 1448
imp 1449 89
imp 1450 89
imp 319 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
= 216 6
imp 1460 89
all 1461
imp 1462 89
all 1463
= 216 17
imp 1465 89
all 1466
imp 1467 89
= 216 5
imp 1469 89
all 1470
imp 1471 89
= 216 69
imp 1473 89
all 1474
imp 1475 89
imp 1472 1476
imp 1468 1477
all 1478
all 1479
* 112 1
= 1481 17
imp 1482 89
all 1483
imp 1484 89
= 1481 69
imp 1486 89
all 1487
imp 1488 89
imp 1485 1489
all 1490
all 1491
all 1492
imp 173 108
all 1494
all 1495
= 25 69
imp 1497 89
all 1498
imp 1499 89
imp 1472 1500
all 1501
all 1502
= 8 112
imp 1504 89
all 1505
imp 1506 89
= 59 17
imp 1508 89
all 1509
imp 1510 89
imp 1507 1511
imp 1472 1512
all 1513
imp 121 89
imp 1514 1515
imp 1516 89
imp 1517 89
imp 1472 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
all 1523
all 1524
= 7 232
imp 1526 89
all 1527
imp 1528 89
* 232 1
+ 1530 5
= 1531 17
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 1529 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
all 1541
all 1542
* 326 1
+ 1544 5
= 1545 127
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 330 1550
imp 1551 89
imp 1552 339
all 1553
all 1554
all 1555
all 1556
imp 339 89
all 1558
imp 1559 89
all 1560
all 1561
all 1562
imp 1472 197
all 1564
* 5 5
* 5 1566
s 1567
= 58 1568
imp 1569 89
all 1570
imp 1571 89
imp 1472 1572
all 1573
* 112 17
* 1575 59
* 148 70
= 1576 1577
all 1578
all 1579
all 1580
all 1581
= 216 127
imp 1583 89
all 1584
imp 1585 89
= 8 127
imp 1587 89
all 1588
imp 1589 89
= 59 251
imp 1591 89
all 1592
imp 1593 89
imp 1590 1594
imp 1472 1595
all 1596
= 25 112
imp 1598 89
all 1599
imp 1600 89
= 7 17
imp 1602 89
all 1603
imp 1604 89
* 168 251
s 1606
* 1607 5
* 232 251
s 1609
* 1610 1
s 1611
= 1608 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1605 1619
imp 1601 1620
imp 1597 1621
imp 1586 1622
all 1623
all 1624
all 1625
all 1626
s 70
* 5 1628
+ 1629 1
* 17 1630
s 1631
s 69
* 1633 1628
= 1632 1634
all 1635
all 1636
all 1637
= 59 112
imp 1639 89
all 1640
imp 1641 89
imp 204 1642
imp 1472 1643
all 1644
= 7 112
imp 1646 89
all 1647
imp 1648 89
* 6 127
s 1650
* 1651 1
* 258 17
s 1653
= 1652 1654
imp 1655 89
all 1656
imp 1657 89
imp 1649 1658
all 1659
imp 1660 89
all 1661
imp 1662 89
imp 1645 1663
imp 1468 1664
all 1665
all 1666
s 1530
+ 1575 5
* 1668 1669
+ 17 1670
* 1 1669
+ 1672 17
* 1673 232
+ 1674 5
= 1671 1675
all 1676
all 1677
all 1678
all 1679
* 258 1
= 1681 5
imp 1682 89
all 1683
imp 1684 89
+ 251 5
= 1686 264
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
imp 262 1691
imp 1692 89
imp 1685 1693
imp 271 1694
all 1695
all 1696
all 1697
all 1698
all 1699
= 216 112
imp 1701 89
all 1702
imp 1703 89
= 59 127
imp 1705 89
all 1706
imp 1707 89
imp 1507 1708
imp 1472 1709
all 1710
= 5 264
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 262 1716
imp 1717 89
= 169 251
imp 1719 89
all 1720
imp 1721 89
* 168 436
s 1723
= 7 1724
imp 1725 89
all 1726
imp 1727 89
* 1 1724
+ 1729 5
= 564 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1728 1735
imp 1736 89
= 112 1730
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
imp 1728 1742
imp 1743 89
imp 1737 1744
imp 1722 1745
all 1746
all 1747
imp 1748 89
imp 1718 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1507 1754
imp 1711 1755
imp 1704 1756
all 1757
all 1758
all 1759
all 1760
imp 339 1590
all 1762
all 1763
all 1764
all 1765
imp 200 1605
all 1767
all 1768
= 400 252
imp 1770 89
all 1771
imp 1772 89
* 234 5
+ 1774 112
= 1775 251
* 234 1
+ 1777 17
= 1778 251
imp 1779 204
imp 1776 1780
imp 1773 1781
all 1782
all 1783
all 1784
all 1785
all 1786
all 1787
= 169 232
imp 1789 89
all 1790
imp 1791 89
+ 1530 17
= 1793 127
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 1792 1798
imp 1799 89
= 1531 127
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
imp 1529 1805
imp 1806 89
imp 1807 104
imp 1800 1808
all 1809
all 1810
all 1811
all 1812
imp 339 1552
all 1814
all 1815
all 1816
all 1817
= 7 258
imp 1819 89
all 1820
imp 1821 89
+ 263 5
= 251 1823
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
imp 1822 1828
imp 1829 89
imp 1830 104
imp 271 1831
all 1832
all 1833
all 1834
all 1835
all 1836
= 128 5
imp 1838 89
all 1839
imp 1840 89
* 168 127
s 1842
= 7 1843
imp 1844 89
all 1845
imp 1846 89
* 1 1843
+ 1848 5
= 112 1849
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 1847 1854
imp 1855 89
imp 1737 1856
imp 1722 1857
all 1858
all 1859
imp 1860 89
all 1861
imp 1862 89
imp 1841 1863
imp 1514 1864
imp 1472 1865
all 1866
all 1867
all 1868
all 1869
s 1774
= 233 1871
imp 1872 89
all 1873
imp 1874 89
* 1 1871
+ 1876 112
= 17 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1875 1882
imp 1883 89
= 169 436
imp 1885 89
all 1886
imp 1887 89
* 168 564
s 1889
= 7 1890
imp 1891 89
all 1892
imp 1893 89
* 1 1890
+ 1895 5
= 302 1896
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
imp 1894 1901
imp 1902 89
imp 1903 339
imp 1888 1904
all 1905
all 1906
imp 1907 89
imp 1884 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
all 1916
all 1917
all 1918
all 1919
* 168 302
s 1921
= 7 1922
imp 1923 89
all 1924
imp 1925 89
* 1 1922
+ 1927 5
= 697 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1926 1933
imp 1934 89
imp 1935 1737
imp 1722 1936
all 1937
all 1938
= 169 112
imp 1940 89
all 1941
imp 1942 89
= 251 1849
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
imp 1847 1948
imp 1949 89
imp 1950 1737
imp 1943 1951
imp 1939 1952
all 1953
all 1954
all 1955
all 1956
all 1957
all 1958
all 1959
imp 1888 359
all 1961
all 1962
imp 1884 89
imp 1963 1964
imp 1965 89
imp 1966 89
imp 319 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
= 169 437
imp 1976 89
all 1977
imp 1978 89
imp 1979 359
all 1980
all 1981
* 234 112
s 1983
+ 1984 1
= 1985 237
imp 1986 89
all 1987
imp 1988 89
+ 242 1983
= 17 1990
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
imp 1989 1995
imp 1996 89
imp 1997 89
imp 1982 1998
imp 1999 89
imp 2000 89
imp 319 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 1975 2009
all 2010
all 2011
imp 1975 89
all 2013
imp 2014 89
all 2015
+ 251 112
= 2017 436
= 363 1230
imp 2019 89
all 2020
imp 2021 89
+ 1235 251
= 17 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 2022 2028
imp 2029 89
imp 2030 89
imp 1227 2031
imp 2032 89
imp 2033 89
imp 319 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
= 169 289
imp 2043 89
all 2044
imp 2045 89
imp 2046 359
all 2047
all 2048
s 302
* 2050 5
s 2051
= 400 2052
imp 2053 89
all 2054
imp 2055 89
* 1 2052
+ 2057 127
= 17 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
imp 2056 2063
imp 2064 89
imp 2065 89
imp 2049 2066
imp 2067 89
imp 2068 89
imp 319 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
= 127 0
imp 712 2078
* 59 302
= 2080 17
imp 2081 89
imp 464 2082
imp 2083 89
imp 2084 89
imp 789 2085
imp 2086 89
imp 2087 89
imp 755 2088
imp 2089 89
imp 2090 89
imp 720 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 718 2105
imp 2106 89
imp 2079 2107
imp 2108 89
imp 466 2109
imp 464 2110
imp 2077 2111
imp 2042 2112
imp 2018 2113
all 2114
all 2115
all 2116
all 2117
all 2118
all 2119
all 2120
= 7 0
imp 2122 89
all 2123
imp 2124 89
= 51 0
imp 2125 2126
+ 0 112
= 2128 127
= 169 697
imp 2130 89
all 2131
imp 2132 89
imp 2133 359
all 2134
all 2135
* 707 5
s 2137
= 363 2138
imp 2139 89
all 2140
imp 2141 89
* 1 2138
+ 2143 251
= 17 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 2142 2149
imp 2150 89
imp 2151 89
imp 2136 2152
imp 2153 89
imp 2154 89
imp 319 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
= 400 218
imp 2164 89
all 2165
imp 2166 89
+ 223 127
= 17 2168
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 2167 2173
imp 2174 89
imp 2175 89
imp 1447 2176
imp 2177 89
imp 2178 89
imp 319 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
* 59 51
= 2188 17
imp 2189 89
imp 464 2190
imp 2191 89
imp 2192 89
imp 2187 2193
imp 2194 89
imp 2195 89
imp 2163 2196
imp 2197 89
imp 2198 89
imp 2129 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 97 2213
imp 2214 89
imp 2127 2215
imp 2216 89
all 2217
imp 180 2126
+ 127 112
= 2220 127
= 400 2138
imp 2222 89
all 2223
imp 2224 89
+ 2143 127
= 17 2226
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
imp 2225 2231
imp 2232 89
imp 2233 89
imp 2136 2234
imp 2235 89
imp 2236 89
imp 319 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 2193
imp 2246 89
imp 2247 89
imp 2163 2248
imp 2249 89
imp 2250 89
imp 2221 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 92 2265
imp 2266 89
imp 2219 2267
imp 2268 89
all 2269
= 400 848
imp 2271 89
all 2272
imp 2273 89
+ 853 127
= 17 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 2274 2280
imp 2281 89
* 252 596
s 2283
= 169 2284
imp 2285 89
all 2286
imp 2287 89
* 1 2284
+ 2289 17
= 364 2290
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
imp 2288 2295
imp 2296 89
imp 2297 951
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 526
imp 2306 89
imp 2307 89
imp 271 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
imp 865 2316
all 2317
imp 2318 89
imp 2282 2319
imp 2320 89
imp 2321 89
imp 231 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
* 846 289
s 2331
= 169 2332
imp 2333 89
all 2334
imp 2335 89
* 1 2332
+ 2337 17
= 272 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2336 2343
imp 2344 89
= 883 845
imp 2346 89
all 2347
imp 2348 89
imp 2349 191
+ 845 1
= 2351 881
imp 2352 89
all 2353
imp 2354 89
+ 845 112
= 2356 881
= 169 845
imp 2358 89
all 2359
imp 2360 89
imp 2361 359
all 2362
all 2363
imp 2282 89
imp 2364 2365
imp 2366 89
imp 2367 89
imp 319 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 470
imp 2377 89
imp 2378 89
imp 927 2379
imp 2380 89
imp 2381 89
imp 2357 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2355 2396
imp 2397 89
imp 2350 2398
imp 2399 89
imp 2400 496
imp 2401 89
imp 2402 89
imp 2345 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2411 826
imp 2412 89
imp 2413 89
imp 2330 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
* 881 5
s 2422
= 233 2423
imp 2424 89
all 2425
imp 2426 89
* 1 2423
+ 2428 112
= 17 2429
imp 2430 89
all 2431
imp 2432 89
imp 2433 89
imp 2427 2434
imp 2435 89
= 7 846
imp 2437 89
all 2438
imp 2439 89
imp 584 951
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 526
imp 2449 89
imp 2450 89
imp 271 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2440 2459
all 2460
imp 2461 89
imp 2436 2462
imp 2463 89
imp 2464 89
imp 231 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
* 252 575
s 2474
= 169 2475
imp 2476 89
all 2477
imp 2478 89
* 1 2475
+ 2480 17
= 596 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2479 2486
imp 2487 89
imp 2488 951
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 526
imp 2497 89
imp 2498 89
imp 271 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2440 2507
all 2508
imp 2509 89
imp 2436 2510
imp 2511 89
imp 2512 89
imp 231 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
* 252 364
s 2522
= 169 2523
imp 2524 89
all 2525
imp 2526 89
v n17
* 1 2523
+ 2529 17
= 2528 2530
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
imp 2527 2535
imp 2536 89
imp 2537 951
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 526
imp 2546 89
imp 2547 89
imp 271 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 865 2556
all 2557
imp 2558 89
imp 2282 2559
imp 2560 89
imp 2561 89
imp 231 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
* 846 272
s 2571
= 169 2572
imp 2573 89
all 2574
imp 2575 89
* 1 2572
+ 2577 17
= 279 2578
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
imp 2576 2583
imp 2584 89
imp 2585 2403
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 826
imp 2594 89
imp 2595 89
imp 2570 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 2521 2604
imp 256 2316
all 2606
imp 2607 89
imp 250 2608
imp 2609 89
imp 2610 89
imp 231 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
* 252 2528
s 2620
= 169 2621
imp 2622 89
all 2623
imp 2624 89
* 1 2621
+ 2626 17
= 320 2627
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
imp 2625 2632
imp 2633 89
imp 2634 951
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 526
imp 2643 89
imp 2644 89
imp 271 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 568 2653
all 2654
imp 2655 89
imp 563 2656
imp 2657 89
imp 2658 89
imp 231 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
* 437 279
s 2668
= 169 2669
imp 2670 89
all 2671
imp 2672 89
* 1 2669
+ 2674 17
= 304 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 2673 2680
imp 2681 89
= 883 436
imp 2683 89
all 2684
imp 2685 89
imp 2686 191
= 714 881
imp 2688 89
all 2689
imp 2690 89
= 719 881
imp 927 792
imp 2693 89
imp 2694 89
imp 2692 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2691 2709
imp 2710 89
imp 2687 2711
imp 2712 89
imp 2713 496
imp 2714 89
imp 2715 89
imp 2682 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 826
imp 2725 89
imp 2726 89
imp 2667 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2619 2735
all 2736
imp 2537 499
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 526
imp 2746 89
imp 2747 89
imp 271 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 256 2756
all 2757
imp 2758 89
imp 250 2759
imp 2760 89
imp 2761 89
imp 231 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
* 252 320
s 2771
= 169 2772
imp 2773 89
all 2774
imp 2775 89
v n19
* 1 2772
+ 2778 17
= 2777 2779
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
imp 2776 2784
imp 2785 89
imp 2786 657
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 526
imp 2795 89
imp 2796 89
imp 271 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 568 2805
all 2806
imp 2807 89
imp 563 2808
imp 2809 89
imp 2810 89
imp 231 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
* 437 304
s 2820
= 169 2821
imp 2822 89
all 2823
imp 2824 89
* 1 2821
+ 2826 17
= 575 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 2825 2832
imp 2833 89
imp 2834 816
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 826
imp 2843 89
imp 2844 89
imp 2819 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2770 2853
all 2854
all 2855
= 320 281
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
imp 278 2861
imp 2862 89
imp 2863 499
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2871 526
imp 2872 89
imp 2873 89
imp 271 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 256 2882
all 2883
imp 2884 89
imp 250 2885
imp 2886 89
imp 2887 89
imp 231 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
= 598 577
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 574 2901
imp 2902 89
imp 2903 657
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2911 526
imp 2912 89
imp 2913 89
imp 271 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 568 2922
all 2923
imp 2924 89
imp 563 2925
imp 2926 89
imp 2927 89
imp 231 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
= 596 699
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 696 2941
imp 2942 89
imp 2943 816
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 826
imp 2952 89
imp 2953 89
imp 2936 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2896 2962
all 2963
all 2964
all 2965
hyp
mp 843 2967 2967
spec 842 436 2968
spec 2966 251 2969
spec 2856 881 2970
spec 2737 845 2971
spec 2605 1 2972
mp 2473 2973 2967
+ 0 985
* 881 127
+ 2975 2976
* 1037 112
+ 2977 2978
* 1037 17
+ 2979 2980
= 5 2981
* 51 436
+ 0 2983
* 881 251
+ 2984 2985
* 1037 127
+ 2986 2987
+ 2988 2978
= 17 2989
= 112 1
* 51 564
+ 0 2992
* 881 436
+ 2993 2994
* 1037 251
+ 2995 2996
+ 2997 2987
= 13 2998
= 1 17
* 845 302
s 3001
= 363 3002
imp 3003 89
all 3004
imp 3005 89
* 1 3002
+ 3007 251
= 697 3008
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 3006 3013
imp 3014 89
+ 437 1
* 306 302
s 3017
= 3016 3018
imp 3019 89
all 3020
imp 3021 89
* 1 3018
+ 3023 436
= 697 3024
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
imp 3022 3029
imp 3030 89
* 51 302
s 3032
= 708 3033
imp 3034 89
all 3035
imp 3036 89
* 1 3033
+ 3038 564
= 697 3039
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
imp 3037 3044
imp 3045 89
imp 861 2559
imp 3047 89
imp 3048 89
imp 231 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
+ 2050 1
* 51 697
s 3059
= 3058 3060
imp 3061 89
all 3062
imp 3063 89
* 1 3060
+ 3065 302
= 289 3066
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
imp 3064 3071
imp 3072 89
* 306 697
s 3074
= 708 3075
imp 3076 89
all 3077
imp 3078 89
* 1 3075
+ 3080 564
= 289 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3079 3086
imp 3087 89
* 845 697
s 3089
= 3016 3090
imp 3091 89
all 3092
imp 3093 89
* 1 3090
+ 3095 436
= 289 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3094 3101
imp 3102 89
= 1 2997
imp 3103 3104
imp 3088 3105
imp 3073 3106
imp 3057 3107
imp 865 2653
all 3109
imp 3110 89
imp 861 3111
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
+ 1228 1
* 51 289
s 3124
= 3123 3125
imp 3126 89
all 3127
imp 3128 89
* 1 3125
+ 3130 697
= 272 3131
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
imp 3129 3136
imp 3137 89
* 306 289
s 3139
= 3058 3140
imp 3141 89
all 3142
imp 3143 89
* 1 3140
+ 3145 302
= 272 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 3144 3151
imp 3152 89
* 845 289
s 3154
= 169 3155
imp 3156 89
all 3157
imp 3158 89
* 1 3155
+ 3160 17
= 272 3161
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
imp 3159 3166
imp 3167 89
+ 0 3032
* 881 564
+ 3169 3170
+ 3171 1038
= 1 3172
imp 3168 3173
imp 3153 3174
imp 3138 3175
imp 3122 3176
all 3177
imp 2786 951
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3186 526
imp 3187 89
imp 3188 89
imp 271 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 865 3197
all 3198
imp 3199 89
imp 861 3200
imp 3201 89
imp 3202 89
imp 231 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
* 51 272
s 3212
= 291 3213
imp 3214 89
all 3215
imp 3216 89
* 1 3213
+ 3218 289
= 279 3219
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
imp 3217 3224
imp 3225 89
* 306 272
s 3227
= 233 3228
imp 3229 89
all 3230
imp 3231 89
* 1 3228
+ 3233 112
= 279 3234
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
imp 3232 3239
imp 3240 89
* 845 272
s 3242
= 169 3243
imp 3244 89
all 3245
imp 3246 89
* 1 3243
+ 3248 17
= 279 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 3247 3254
imp 3255 89
+ 0 3059
+ 3257 1032
+ 3258 1038
= 1 3259
imp 3256 3260
imp 3241 3261
imp 3226 3262
imp 3211 3263
all 3264
all 3265
* 252 2777
s 3267
= 169 3268
imp 3269 89
all 3270
imp 3271 89
* 1 3268
+ 3273 17
= 598 3274
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
imp 3272 3279
imp 3280 89
imp 3281 951
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 526
imp 3290 89
imp 3291 89
imp 271 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 865 3300
all 3301
imp 3302 89
imp 861 3303
imp 3304 89
imp 3305 89
imp 231 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
* 51 279
s 3315
= 400 3316
imp 3317 89
all 3318
imp 3319 89
* 1 3316
+ 3321 127
= 304 3322
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 3320 3327
imp 3328 89
* 306 279
s 3330
= 233 3331
imp 3332 89
all 3333
imp 3334 89
* 1 3331
+ 3336 112
= 304 3337
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
imp 3335 3342
imp 3343 89
* 845 279
s 3345
= 169 3346
imp 3347 89
all 3348
imp 3349 89
* 1 3346
+ 3351 17
= 304 3352
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
imp 3350 3357
imp 3358 89
imp 3359 1040
imp 3344 3360
imp 3329 3361
imp 3314 3362
all 3363
all 3364
all 3365
v n21
= 3367 873
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
imp 871 3372
imp 3373 89
imp 3374 951
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 526
imp 3383 89
imp 3384 89
imp 271 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 865 3393
all 3394
imp 3395 89
imp 861 3396
imp 3397 89
imp 3398 89
imp 231 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
= 575 992
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 990 3412
imp 3413 89
= 575 1007
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 1005 3419
imp 3420 89
= 575 1022
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 1020 3426
imp 3427 89
imp 3428 1040
imp 3421 3429
imp 3414 3430
imp 3407 3431
all 3432
all 3433
all 3434
all 3435
mp 1050 2967 2967
spec 1049 302 3437
spec 3436 564 3438
spec 3366 436 3439
spec 3266 251 3440
spec 3178 127 3441
spec 3108 5 3442
mp 2330 3443 2967
mp 3046 3444 2967
mp 3031 3445 2967
mp 3015 3446 2967
refl 5
law 3448
subst 3000 5 2988 3447 3449
+ 2997 1
= 3451 2998
= 1 5
= 1037 0
imp 2349 3454
* 59 1037
= 3456 17
imp 3457 89
imp 464 3458
imp 3459 89
imp 3460 89
imp 2376 3461
imp 3462 89
imp 3463 89
imp 927 3464
imp 3465 89
imp 3466 89
imp 2357 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 2355 3481
imp 3482 89
imp 3455 3483
imp 3484 89
* 846 302
s 3486
= 400 3487
imp 3488 89
all 3489
imp 3490 89
* 1 3487
+ 3492 127
= 697 3493
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
imp 3491 3498
imp 3499 89
= 112 59
imp 3501 89
imp 2400 3502
imp 3503 89
imp 3504 89
imp 2585 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
* 846 697
s 3514
= 363 3515
imp 3516 89
all 3517
imp 3518 89
* 1 3515
+ 3520 251
= 289 3521
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
imp 3519 3526
imp 3527 89
* 1 127
= 5 3529
imp 2400 3530
imp 3528 3531
imp 3513 3532
* 846 279
s 3534
= 169 3535
imp 3536 89
all 3537
imp 3538 89
* 1 3535
+ 3540 17
= 304 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 3539 3546
imp 3547 89
imp 2400 1053
imp 3549 89
imp 3550 89
imp 3548 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 2400 1173
imp 2345 3560
imp 3559 3561
all 3562
* 846 304
s 3564
= 169 3565
imp 3566 89
all 3567
imp 3568 89
* 1 3565
+ 3570 17
= 575 3571
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
imp 3569 3576
imp 3577 89
imp 3578 3551
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 2585 3560
imp 3586 3587
all 3588
all 3589
* 437 575
s 3591
= 169 3592
imp 3593 89
all 3594
imp 3595 89
* 1 3592
+ 3597 17
= 596 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3596 3603
imp 3604 89
imp 2713 1053
imp 3606 89
imp 3607 89
imp 3605 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
* 234 279
s 3617
= 169 3618
imp 3619 89
all 3620
imp 3621 89
* 1 3618
+ 3623 17
= 304 3624
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
imp 3622 3629
imp 3630 89
= 883 127
imp 3632 89
all 3633
imp 3634 89
imp 3635 191
= 128 881
imp 3637 89
all 3638
imp 3639 89
= 1089 881
imp 927 1151
imp 3642 89
imp 3643 89
imp 3641 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3640 3658
imp 3659 89
imp 3636 3660
imp 3661 89
imp 3662 1173
imp 3631 3663
imp 3616 3664
all 3665
all 3666
all 3667
* 437 596
s 3669
= 169 3670
imp 3671 89
all 3672
imp 3673 89
* 1 3670
+ 3675 17
= 364 3676
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 3674 3681
imp 3682 89
imp 3683 1056
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
* 234 304
s 3692
= 169 3693
imp 3694 89
all 3695
imp 3696 89
* 1 3693
+ 3698 17
= 575 3699
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
imp 3697 3704
imp 3705 89
imp 3706 1174
imp 3691 3707
all 3708
all 3709
all 3710
all 3711
= 2528 699
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
imp 696 3717
imp 3718 89
imp 3719 1056
imp 3720 89
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
= 596 1072
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
imp 1070 3732
imp 3733 89
imp 3734 1174
imp 3727 3735
all 3736
all 3737
all 3738
all 3739
all 3740
mp 1183 2967 2967
spec 1182 302 3742
spec 3741 564 3743
spec 3712 881 3744
spec 3668 845 3745
spec 3590 1 3746
spec 3563 112 3747
spec 3533 1037 3748
mp 2411 3749 2967
mp 3500 3750 2967
+ 882 846
= 3752 1
+ 51 51
+ 51 3754
+ 51 3755
+ 51 3756
+ 51 3757
+ 51 3758
+ 51 3759
+ 51 3760
+ 51 3761
= 1 1037
= 1037 1
+ 3761 51
= 3765 1
+ 3760 51
+ 51 3767
= 3768 216
= 3767 1
+ 3759 51
+ 51 3771
= 3772 216
= 3771 1
+ 3758 51
+ 51 3775
= 3776 216
= 3775 1
+ 3757 51
+ 51 3779
= 3780 216
= 3779 1
+ 3756 51
+ 51 3783
= 3784 216
= 3783 1
+ 3755 51
+ 51 3787
= 3788 216
= 3787 1
+ 3754 51
+ 51 3791
= 3792 216
+ 3754 1
+ 51 216
= 3794 3795
+ 51 5
+ 3797 1
+ 51 8
= 3798 3799
all 3800
spec 23 51 2967
spec 3801 51 3802
spec 3796 51 3803
refl 3792
law 3805
subst 3793 3791 3755 3804 3806
+ 3755 1
+ 51 3794
= 3808 3809
spec 3801 3754 3802
spec 3810 51 3811
subst 3790 3792 3756 3807 3812
refl 3788
law 3814
subst 3789 3787 3756 3813 3815
+ 3756 1
+ 51 3808
= 3817 3818
spec 3801 3755 3802
spec 3819 51 3820
subst 3786 3788 3757 3816 3821
refl 3784
law 3823
subst 3785 3783 3757 3822 3824
+ 3757 1
+ 51 3817
= 3826 3827
spec 3801 3756 3802
spec 3828 51 3829
subst 3782 3784 3758 3825 3830
refl 3780
law 3832
subst 3781 3779 3758 3831 3833
+ 3758 1
+ 51 3826
= 3835 3836
spec 3801 3757 3802
spec 3837 51 3838
subst 3778 3780 3759 3834 3839
refl 3776
law 3841
subst 3777 3775 3759 3840 3842
+ 3759 1
+ 51 3835
= 3844 3845
spec 3801 3758 3802
spec 3846 51 3847
subst 3774 3776 3760 3843 3848
refl 3772
law 3850
subst 3773 3771 3760 3849 3851
+ 3760 1
+ 51 3844
= 3853 3854
spec 3801 3759 3802
spec 3855 51 3856
subst 3770 3772 3761 3852 3857
refl 3768
law 3859
subst 3769 3767 3761 3858 3860
+ 3761 1
+ 51 3853
= 3862 3863
spec 3801 3760 3802
spec 3864 51 3865
subst 3766 3768 3762 3861 3866
s 3761
= 1 3765
+ 3761 0
s 3870
= 3871 193
add0 3761
law 3873
refl 3871
law 3875
subst 3872 3870 3761 3874 3876
addS 3761 0
law 3878
subst 3766 3871 3868 3877 3879
refl 3765
law 3881
subst 3869 3765 3868 3880 3882
= 1037 193
= 1036 1
s 3760
= 1 3767
+ 3760 0
s 3888
= 3889 193
add0 3760
law 3891
refl 3889
law 3893
subst 3890 3888 3760 3892 3894
addS 3760 0
law 3896
subst 3770 3889 3886 3895 3897
refl 3767
law 3899
subst 3887 3767 3886 3898 3900
= 1036 193
= 1035 1
s 3759
= 1 3771
+ 3759 0
s 3906
= 3907 193
add0 3759
law 3909
refl 3907
law 3911
subst 3908 3906 3759 3910 3912
addS 3759 0
law 3914
subst 3774 3907 3904 3913 3915
refl 3771
law 3917
subst 3905 3771 3904 3916 3918
= 1035 193
= 1034 1
s 3758
= 1 3775
+ 3758 0
s 3924
= 3925 193
add0 3758
law 3927
refl 3925
law 3929
subst 3926 3924 3758 3928 3930
addS 3758 0
law 3932
subst 3778 3925 3922 3931 3933
refl 3775
law 3935
subst 3923 3775 3922 3934 3936
= 1034 193
= 882 1
s 3757
= 1 3779
+ 3757 0
s 3942
= 3943 193
add0 3757
law 3945
refl 3943
law 3947
subst 3944 3942 3757 3946 3948
addS 3757 0
law 3950
subst 3782 3943 3940 3949 3951
refl 3779
law 3953
subst 3941 3779 3940 3952 3954
= 882 193
= 881 1
s 3756
= 1 3783
+ 3756 0
s 3960
= 3961 193
add0 3756
law 3963
refl 3961
law 3965
subst 3962 3960 3756 3964 3966
addS 3756 0
law 3968
subst 3786 3961 3958 3967 3969
refl 3783
law 3971
subst 3959 3783 3958 3970 3972
= 881 193
= 846 1
s 3755
= 1 3787
+ 3755 0
s 3978
= 3979 193
add0 3755
law 3981
refl 3979
law 3983
subst 3980 3978 3755 3982 3984
addS 3755 0
law 3986
subst 3790 3979 3976 3985 3987
refl 3787
law 3989
subst 3977 3787 3976 3988 3990
= 846 193
= 845 1
s 3754
= 1 3791
= 3791 1
+ 3754 0
s 3997
= 3998 193
add0 3754
law 4000
refl 3998
law 4002
subst 3999 3997 3754 4001 4003
addS 3754 0
law 4005
subst 3996 3998 3994 4004 4006
refl 3791
law 4008
subst 3995 3791 3994 4007 4009
= 845 193
= 1 3754
= 3754 1
+ 51 0
s 4014
= 4015 193
add0 51
law 4017
refl 4015
law 4019
subst 4016 4014 51 4018 4020
addS 51 0
law 4022
subst 4013 4015 306 4021 4023
refl 3754
law 4025
subst 4012 3754 306 4024 4026
refl 845
law 4028
subst 4011 306 3754 4027 4029
subst 3993 3994 3791 4010 4030
subst 3993 3791 3755 3804 4031
refl 846
law 4033
subst 3992 845 3755 4032 4034
subst 3975 3976 3787 3991 4035
subst 3975 3787 3756 3813 4036
refl 881
law 4038
subst 3974 846 3756 4037 4039
subst 3957 3958 3783 3973 4040
subst 3957 3783 3757 3822 4041
refl 882
law 4043
subst 3956 881 3757 4042 4044
subst 3939 3940 3779 3955 4045
subst 3939 3779 3758 3831 4046
refl 1034
law 4048
subst 3938 882 3758 4047 4049
subst 3921 3922 3775 3937 4050
subst 3921 3775 3759 3840 4051
refl 1035
law 4053
subst 3920 1034 3759 4052 4054
subst 3903 3904 3771 3919 4055
subst 3903 3771 3760 3849 4056
refl 1036
law 4058
subst 3902 1035 3760 4057 4059
subst 3885 3886 3767 3901 4060
subst 3885 3767 3761 3858 4061
refl 1037
law 4063
subst 3884 1036 3761 4062 4064
subst 3764 3868 3765 3883 4065
subst 3764 3765 3762 3867 4066
subst 3763 1037 3762 4067 4064
+ 3758 3756
= 4069 1
+ 3757 3756
+ 51 4071
= 4072 216
= 4071 1
+ 3756 3756
+ 51 4075
= 4076 216
= 4075 1
+ 3755 3756
+ 51 4079
= 4080 216
= 4079 1
+ 3754 3756
+ 51 4083
= 4084 216
spec 3796 3756 3803
refl 4084
law 4087
subst 4085 4083 3758 4086 4088
spec 3810 3756 3811
subst 4082 4084 3759 4089 4090
refl 4080
law 4092
subst 4081 4079 3759 4091 4093
spec 3819 3756 3820
subst 4078 4080 3760 4094 4095
refl 4076
law 4097
subst 4077 4075 3760 4096 4098
spec 3828 3756 3829
subst 4074 4076 3761 4099 4100
refl 4072
law 4102
subst 4073 4071 3761 4101 4103
spec 3837 3756 3838
subst 4070 4072 3762 4104 4105
+ 3758 846
= 4107 3835
refl 4107
law 4109
subst 4108 846 3756 4037 4110
+ 1 846
= 3752 4112
refl 3752
law 4114
subst 4113 882 3758 4047 4115
subst 3753 4107 4069 4111 4116
subst 3753 4069 3762 4106 4117
subst 3753 3762 1037 4068 4118
+ 881 1
= 4120 845
imp 4121 89
all 4122
imp 4123 89
= 846 0
imp 4124 4125
= 2351 846
imp 4127 89
all 4128
imp 4129 89
= 2356 846
= 169 846
imp 4132 89
all 4133
imp 4134 89
imp 4135 359
all 4136
all 4137
= 363 2423
imp 4139 89
all 4140
imp 4141 89
+ 2428 251
= 17 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4142 4148
imp 4149 89
imp 4150 89
imp 4138 4151
imp 4152 89
imp 4153 89
imp 319 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
* 59 846
= 4163 17
imp 4164 89
imp 464 4165
imp 4166 89
imp 4167 89
imp 2376 4168
imp 4169 89
imp 4170 89
imp 4162 4171
imp 4172 89
imp 4173 89
imp 4131 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4130 4188
imp 4189 89
imp 4126 4190
imp 4191 89
= 4120 306
imp 4193 89
all 4194
imp 4195 89
= 882 0
imp 4196 4197
= 307 846
imp 4199 89
all 4200
imp 4201 89
+ 306 112
= 4203 846
= 169 306
imp 4205 89
all 4206
imp 4207 89
imp 4208 359
all 4209
all 4210
* 845 5
s 4212
= 400 4213
imp 4214 89
all 4215
imp 4216 89
* 1 4213
+ 4218 127
= 17 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4217 4224
imp 4225 89
imp 4226 89
imp 4211 4227
imp 4228 89
imp 4229 89
imp 319 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
* 59 882
= 4239 17
imp 4240 89
imp 464 4241
imp 4242 89
imp 4243 89
imp 4238 4244
imp 4245 89
imp 4246 89
imp 4162 4247
imp 4248 89
imp 4249 89
imp 4204 4250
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
imp 4261 89
all 4262
imp 4263 89
imp 4202 4264
imp 4265 89
imp 4198 4266
imp 4267 89
imp 4124 191
imp 4162 2379
imp 4270 89
imp 4271 89
imp 4131 4272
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
imp 4283 89
all 4284
imp 4285 89
imp 4130 4286
imp 4287 89
imp 4269 4288
imp 4289 89
= 883 0
imp 2349 4291
+ 882 127
* 59 4293
= 4294 17
imp 4295 89
imp 464 4296
imp 4297 89
imp 4298 89
imp 2376 4299
imp 4300 89
imp 4301 89
imp 927 4302
imp 4303 89
imp 4304 89
imp 2357 4305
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
imp 4316 89
all 4317
imp 4318 89
imp 2355 4319
imp 4320 89
imp 4292 4321
imp 4322 89
imp 4290 4323
imp 4268 4324
imp 4196 1189
imp 4238 1261
imp 4327 89
imp 4328 89
imp 4162 4329
imp 4330 89
imp 4331 89
imp 4204 4332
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
imp 4202 4346
imp 4347 89
imp 4326 4348
imp 4349 89
imp 2349 1361
imp 2376 1409
imp 4352 89
imp 4353 89
imp 927 4354
imp 4355 89
imp 4356 89
imp 2357 4357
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
imp 4368 89
all 4369
imp 4370 89
imp 2355 4371
imp 4372 89
imp 4351 4373
imp 4374 89
imp 4290 4375
imp 4350 4376
all 4377
= 4120 112
imp 4379 89
all 4380
imp 4381 89
imp 4382 1189
= 113 846
imp 4384 89
all 4385
imp 4386 89
= 1195 846
imp 4162 1264
imp 4389 89
imp 4390 89
imp 4388 4391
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
imp 4402 89
all 4403
imp 4404 89
imp 4387 4405
imp 4406 89
imp 4383 4407
imp 4408 89
= 4120 232
imp 4410 89
all 4411
imp 4412 89
imp 4413 191
= 233 846
imp 4415 89
all 4416
imp 4417 89
= 1295 846
imp 4162 1334
imp 4420 89
imp 4421 89
imp 4419 4422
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
imp 4433 89
all 4434
imp 4435 89
imp 4418 4436
imp 4437 89
imp 4414 4438
imp 4439 89
= 883 232
imp 4441 89
all 4442
imp 4443 89
imp 4444 1361
= 233 881
imp 4446 89
all 4447
imp 4448 89
= 1295 881
imp 927 1412
imp 4451 89
imp 4452 89
imp 4450 4453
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
imp 4464 89
all 4465
imp 4466 89
imp 4449 4467
imp 4468 89
imp 4445 4469
imp 4470 89
imp 4440 4471
imp 4409 4472
all 4473
all 4474
mp 1439 2967 2967
spec 1438 846 4476
spec 4475 306 4477
spec 4378 882 4478
spec 4325 846 4479
imp 4196 191
imp 4238 470
imp 4482 89
imp 4483 89
imp 4162 4484
imp 4485 89
imp 4486 89
imp 4204 4487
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
imp 4498 89
all 4499
imp 4500 89
imp 4202 4501
imp 4502 89
imp 4481 4503
imp 4504 89
+ 845 845
= 4506 1
= 1 882
subst 4508 882 3758 4047 4044
+ 3755 3755
= 4510 1
+ 3754 3755
+ 51 4512
= 4513 216
spec 3796 3755 3803
refl 4513
law 4516
subst 4514 4512 3757 4515 4517
spec 3810 3755 3811
subst 4511 4513 3758 4518 4519
+ 3755 845
= 4521 3808
refl 4521
law 4523
subst 4522 845 3755 4032 4524
+ 1 845
= 4506 4526
refl 4506
law 4528
subst 4527 845 3755 4032 4529
subst 4507 4521 4510 4525 4530
subst 4507 4510 3758 4520 4531
subst 4507 3758 882 4509 4532
+ 846 1
= 4534 306
imp 4535 89
all 4536
imp 4537 89
= 845 0
imp 4538 4539
= 307 845
imp 4541 89
all 4542
imp 4543 89
= 4203 845
= 363 848
imp 4546 89
all 4547
imp 4548 89
+ 853 251
= 17 4550
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 4549 4555
imp 4556 89
imp 4557 89
imp 2364 4558
imp 4559 89
imp 4560 89
imp 319 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
* 59 845
= 4570 17
imp 4571 89
imp 464 4572
imp 4573 89
imp 4574 89
imp 4238 4575
imp 4576 89
imp 4577 89
imp 4569 4578
imp 4579 89
imp 4580 89
imp 4545 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4544 4595
imp 4596 89
imp 4540 4597
imp 4598 89
= 4534 51
imp 4600 89
all 4601
imp 4602 89
imp 4603 4539
= 216 845
imp 4605 89
all 4606
imp 4607 89
+ 51 112
= 4609 845
= 169 51
imp 4611 89
all 4612
imp 4613 89
imp 4614 359
all 4615
all 4616
* 306 5
s 4618
= 400 4619
imp 4620 89
all 4621
imp 4622 89
* 1 4619
+ 4624 127
= 17 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 4623 4630
imp 4631 89
imp 4632 89
imp 4617 4633
imp 4634 89
imp 4635 89
imp 319 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 4575
imp 4645 89
imp 4646 89
imp 4569 4647
imp 4648 89
imp 4649 89
imp 4610 4650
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
imp 4608 4664
imp 4665 89
imp 4604 4666
imp 4667 89
imp 4538 191
imp 4569 4484
imp 4670 89
imp 4671 89
imp 4545 4672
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
imp 4544 4686
imp 4687 89
imp 4669 4688
imp 4689 89
= 2351 0
imp 4196 4691
+ 845 127
* 59 4693
= 4694 17
imp 4695 89
imp 464 4696
imp 4697 89
imp 4698 89
imp 4238 4699
imp 4700 89
imp 4701 89
imp 4162 4702
imp 4703 89
imp 4704 89
imp 4204 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 4202 4719
imp 4720 89
imp 4692 4721
imp 4722 89
imp 4690 4723
imp 4668 4724
imp 4603 1189
imp 4644 1261
imp 4727 89
imp 4728 89
imp 4569 4729
imp 4730 89
imp 4731 89
imp 4610 4732
imp 4733 89
imp 4734 89
all 4735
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
imp 4608 4746
imp 4747 89
imp 4726 4748
imp 4749 89
imp 4196 1361
imp 4238 1409
imp 4752 89
imp 4753 89
imp 4162 4754
imp 4755 89
imp 4756 89
imp 4204 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4202 4771
imp 4772 89
imp 4751 4773
imp 4774 89
imp 4690 4775
imp 4750 4776
all 4777
= 4534 112
imp 4779 89
all 4780
imp 4781 89
imp 4782 1189
= 113 845
imp 4784 89
all 4785
imp 4786 89
= 1195 845
imp 4569 1264
imp 4789 89
imp 4790 89
imp 4788 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4787 4805
imp 4806 89
imp 4783 4807
imp 4808 89
= 4534 232
imp 4810 89
all 4811
imp 4812 89
imp 4813 191
= 233 845
imp 4815 89
all 4816
imp 4817 89
= 1295 845
imp 4569 1334
imp 4820 89
imp 4821 89
imp 4819 4822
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
imp 4818 4836
imp 4837 89
imp 4814 4838
imp 4839 89
imp 4413 1361
imp 4162 1412
imp 4842 89
imp 4843 89
imp 4419 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 4418 4858
imp 4859 89
imp 4841 4860
imp 4861 89
imp 4840 4862
imp 4809 4863
all 4864
all 4865
spec 1438 845 4476
spec 4866 51 4867
spec 4778 845 4868
spec 4725 845 4869
imp 4603 191
imp 4644 470
imp 4872 89
imp 4873 89
imp 4569 4874
imp 4875 89
imp 4876 89
imp 4610 4877
imp 4878 89
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4608 4891
imp 4892 89
imp 4871 4893
imp 4894 89
+ 51 306
= 4896 1
= 1 845
subst 4898 845 3755 4032 4029
= 4896 216
refl 4896
law 4901
subst 4900 306 3754 4027 4902
subst 4897 3755 845 4899 4903
= 2351 51
imp 4905 89
all 4906
imp 4907 89
= 306 0
imp 4908 4909
= 216 306
imp 4911 89
all 4912
imp 4913 89
= 4609 306
= 363 4213
imp 4916 89
all 4917
imp 4918 89
+ 4218 251
= 17 4920
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
imp 4919 4925
imp 4926 89
imp 4927 89
imp 4211 4928
imp 4929 89
imp 4930 89
imp 319 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
* 59 306
= 4940 17
imp 4941 89
imp 464 4942
imp 4943 89
imp 4944 89
imp 4644 4945
imp 4946 89
imp 4947 89
imp 4939 4948
imp 4949 89
imp 4950 89
imp 4915 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4914 4965
imp 4966 89
imp 4910 4967
imp 4968 89
imp 4691 89
all 4970
imp 4971 89
imp 4972 2126
= 2 306
imp 4974 89
all 4975
imp 4976 89
= 2128 306
imp 4939 2196
imp 4979 89
imp 4980 89
imp 4978 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4977 4995
imp 4996 89
imp 4973 4997
imp 4998 89
imp 4908 191
imp 4939 4874
imp 5001 89
imp 5002 89
imp 4915 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 4914 5017
imp 5018 89
imp 5000 5019
imp 5020 89
= 216 0
imp 4603 5022
+ 51 127
* 59 5024
= 5025 17
imp 5026 89
imp 464 5027
imp 5028 89
imp 5029 89
imp 4644 5030
imp 5031 89
imp 5032 89
imp 4569 5033
imp 5034 89
imp 5035 89
imp 4610 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 4608 5050
imp 5051 89
imp 5023 5052
imp 5053 89
imp 5021 5054
imp 4999 5055
imp 4972 1189
imp 2187 1261
imp 5058 89
imp 5059 89
imp 4939 5060
imp 5061 89
imp 5062 89
imp 4978 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 4977 5077
imp 5078 89
imp 5057 5079
imp 5080 89
imp 4603 1361
imp 4644 1409
imp 5083 89
imp 5084 89
imp 4569 5085
imp 5086 89
imp 5087 89
imp 4610 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 4608 5102
imp 5103 89
imp 5082 5104
imp 5105 89
imp 5021 5106
imp 5081 5107
all 5108
= 2351 112
imp 5110 89
all 5111
imp 5112 89
imp 5113 1189
= 113 306
imp 5115 89
all 5116
imp 5117 89
= 1195 306
imp 4939 1264
imp 5120 89
imp 5121 89
imp 5119 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
all 5134
imp 5135 89
imp 5118 5136
imp 5137 89
imp 5114 5138
imp 5139 89
= 2351 232
imp 5141 89
all 5142
imp 5143 89
imp 5144 191
= 233 306
imp 5146 89
all 5147
imp 5148 89
= 1295 306
imp 4939 1334
imp 5151 89
imp 5152 89
imp 5150 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 5149 5167
imp 5168 89
imp 5145 5169
imp 5170 89
imp 4813 1361
imp 4569 1412
imp 5173 89
imp 5174 89
imp 4819 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
imp 4818 5189
imp 5190 89
imp 5172 5191
imp 5192 89
imp 5171 5193
imp 5140 5194
all 5195
all 5196
spec 1438 306 4476
spec 5197 0 5198
spec 5109 51 5199
spec 5056 306 5200
spec 2217 306 2967
mp 4999 5201 5202
= 1 306
refl 306
law 5205
subst 5204 306 3754 4027 5206
= 307 51
imp 5208 89
all 5209
imp 5210 89
imp 5211 2126
= 216 51
imp 5213 89
all 5214
imp 5215 89
= 4609 51
= 363 4619
imp 5218 89
all 5219
imp 5220 89
+ 4624 251
= 17 5222
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
imp 5221 5227
imp 5228 89
imp 5229 89
imp 4617 5230
imp 5231 89
imp 5232 89
imp 319 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 4644 2193
imp 5242 89
imp 5243 89
imp 5241 5244
imp 5245 89
imp 5246 89
imp 5217 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5216 5261
imp 5262 89
imp 5212 5263
imp 5264 89
= 307 0
imp 5266 89
all 5267
imp 5268 89
imp 5269 2126
= 2 51
imp 5271 89
all 5272
imp 5273 89
= 2128 51
imp 5241 2196
imp 5276 89
imp 5277 89
imp 5275 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5274 5292
imp 5293 89
imp 5270 5294
imp 5295 89
imp 5211 191
imp 5241 4874
imp 5298 89
imp 5299 89
imp 5217 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5216 5314
imp 5315 89
imp 5297 5316
imp 5317 89
imp 4908 5022
imp 4939 5033
imp 5320 89
imp 5321 89
imp 4915 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 4914 5336
imp 5337 89
imp 5319 5338
imp 5339 89
imp 5318 5340
imp 5296 5341
imp 5269 1189
imp 5241 5060
imp 5344 89
imp 5345 89
imp 5275 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 5274 5360
imp 5361 89
imp 5343 5362
imp 5363 89
imp 4908 1361
imp 4939 5085
imp 5366 89
imp 5367 89
imp 4915 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 4914 5382
imp 5383 89
imp 5365 5384
imp 5385 89
imp 5318 5386
imp 5364 5387
all 5388
= 307 112
imp 5390 89
all 5391
imp 5392 89
imp 5393 1189
= 113 51
imp 5395 89
all 5396
imp 5397 89
= 1195 51
imp 5241 1264
imp 5400 89
imp 5401 89
imp 5399 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 5398 5416
imp 5417 89
imp 5394 5418
imp 5419 89
= 307 232
imp 5421 89
all 5422
imp 5423 89
imp 5424 191
= 233 51
imp 5426 89
all 5427
imp 5428 89
= 1295 51
imp 5241 1334
imp 5431 89
imp 5432 89
imp 5430 5433
imp 5434 89
imp 5435 89
all 5436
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
imp 5429 5447
imp 5448 89
imp 5425 5449
imp 5450 89
imp 5144 1361
imp 4939 1412
imp 5453 89
imp 5454 89
imp 5150 5455
imp 5456 89
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
all 5467
imp 5468 89
imp 5149 5469
imp 5470 89
imp 5452 5471
imp 5472 89
imp 5451 5473
imp 5420 5474
all 5475
all 5476
spec 1438 51 4476
spec 5477 0 5478
spec 5389 51 5479
spec 5342 51 5480
spec 2217 51 2967
mp 5296 5481 5482
spec 2269 51 2967
mp 5265 5483 5484
subst 5021 3754 306 5207 5485
mp 4969 5203 5486
subst 4895 4896 845 4904 5487
mp 4668 4870 5488
+ 306 51
= 5490 1
+ 1 51
= 5490 5492
refl 5490
law 5494
subst 5493 306 3754 4027 5495
subst 5491 3791 3755 3804 5496
subst 5491 3755 845 4899 5497
= 2351 306
imp 5499 89
all 5500
imp 5501 89
imp 5502 2126
= 307 306
imp 5504 89
all 5505
imp 5506 89
= 4203 306
imp 4238 2193
imp 5509 89
imp 5510 89
imp 4939 5511
imp 5512 89
imp 5513 89
imp 5508 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5507 5528
imp 5529 89
imp 5503 5530
imp 5531 89
imp 5502 191
imp 4939 4484
imp 5534 89
imp 5535 89
imp 5508 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 5507 5550
imp 5551 89
imp 5533 5552
imp 5553 89
imp 4538 5266
+ 306 127
* 59 5556
= 5557 17
imp 5558 89
imp 464 5559
imp 5560 89
imp 5561 89
imp 4238 5562
imp 5563 89
imp 5564 89
imp 4569 5565
imp 5566 89
imp 5567 89
imp 4545 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 4544 5582
imp 5583 89
imp 5555 5584
imp 5585 89
imp 5554 5586
imp 4969 5587
imp 4908 1189
imp 4939 4729
imp 5590 89
imp 5591 89
imp 4915 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
imp 4914 5606
imp 5607 89
imp 5589 5608
imp 5609 89
imp 4538 1361
imp 4569 4754
imp 5612 89
imp 5613 89
imp 4545 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 4544 5628
imp 5629 89
imp 5611 5630
imp 5631 89
imp 5554 5632
imp 5610 5633
all 5634
spec 5197 51 5198
spec 5635 306 5636
spec 5588 51 5637
mp 4969 5638 5486
spec 2269 306 2967
mp 5532 5639 5640
subst 4690 5490 845 5498 5641
mp 4599 5489 5642
subst 4505 4506 882 4533 5643
mp 4268 4480 5644
+ 845 51
= 5646 1
= 1 846
subst 5648 846 3756 4037 4034
= 5646 5492
refl 5646
law 5651
subst 5650 845 3755 4032 5652
subst 5647 3787 3756 3813 5653
subst 5647 3756 846 5649 5654
= 4534 845
imp 5656 89
all 5657
imp 5658 89
imp 5659 2126
= 2351 845
imp 5661 89
all 5662
imp 5663 89
= 2356 845
imp 2376 2193
imp 5666 89
imp 5667 89
imp 4569 5668
imp 5669 89
imp 5670 89
imp 5665 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
imp 5664 5685
imp 5686 89
imp 5660 5687
imp 5688 89
imp 5659 191
imp 4569 2379
imp 5691 89
imp 5692 89
imp 5665 5693
imp 5694 89
imp 5695 89
all 5696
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
imp 5664 5707
imp 5708 89
imp 5690 5709
imp 5710 89
imp 4124 4691
imp 2376 4699
imp 5713 89
imp 5714 89
imp 4162 5715
imp 5716 89
imp 5717 89
imp 4131 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 4130 5732
imp 5733 89
imp 5712 5734
imp 5735 89
imp 5711 5736
imp 4599 5737
imp 4538 1189
imp 4569 4329
imp 5740 89
imp 5741 89
imp 4545 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
imp 4544 5756
imp 5757 89
imp 5739 5758
imp 5759 89
imp 4124 1361
imp 4162 4354
imp 5762 89
imp 5763 89
imp 4131 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
all 5776
imp 5777 89
imp 4130 5778
imp 5779 89
imp 5761 5780
imp 5781 89
imp 5711 5782
imp 5760 5783
all 5784
spec 4866 306 4867
spec 5785 845 5786
spec 5738 51 5787
mp 4599 5788 5642
spec 2269 845 2967
mp 5689 5789 5790
subst 4290 5646 846 5655 5791
mp 4192 5645 5792
subst 2400 3752 1037 4119 5793
mp 3485 3751 5794
refl 1
law 5796
subst 3453 1 2978 5795 5797
refl 2989
law 5799
subst 3452 2978 1 5798 5800
subst 2999 2988 5 3450 5801
subst 2991 8 2989 5802 2967
intro 5803
mp 825 2967 2967
intro 5805
intro 5806
mp 2412 2967 5807
intro 5808
dne 5809
mp 825 5804 5810
intro 5811
mp 2411 2967 2967
intro 5813
intro 5814
mp 2412 2967 5815
intro 5816
dne 5817
mp 2411 5812 5818
intro 5819
mp 2413 2967 2967
intro 5821
intro 5822
mp 2415 2967 5823
intro 5824
dne 5825
mp 2413 5820 5826
intro 5827
mp 2330 2967 2967
intro 5829
intro 5830
mp 2415 2967 5831
intro 5832
dne 5833
mp 2330 5828 5834
intro 5835
mp 2416 5836 2967
mp 2990 2967 5837
intro 5838
gen 5839
mp 2418 2967 5840
intro 5841
dne 5842
mp 2982 2967 5843
intro 5844
gen 5845
mp 2421 2974 5846
intro 5847
dne 5848
intro 5849
intro 5850
intro 5851
intro 5852
intro 5853
gen 5854
gen 5855
gen 5856
gen 5857
gen 5858
gen 5859
gen 5860
intro 5861
intro 5862
intro 5863
intro 5864
intro 5865
spec 2015 1 2967
= 169 17
imp 5868 89
all 5869
imp 5870 89
imp 5871 2126
= 25 17
imp 5873 89
all 5874
imp 5875 89
= 2017 251
= 363 2052
imp 5878 89
all 5879
imp 5880 89
+ 2057 251
= 17 5882
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
imp 5881 5887
imp 5888 89
imp 5889 89
imp 2049 5890
imp 5891 89
imp 5892 89
imp 319 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 2077 2193
imp 5902 89
imp 5903 89
imp 5901 5904
imp 5905 89
imp 5906 89
imp 5877 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
imp 5876 5921
imp 5922 89
imp 5872 5923
imp 5924 89
* 52 51
= 5926 1
+ 5 0
= 5928 5
+ 17 0
= 5930 17
= 169 564
imp 5932 89
all 5933
imp 5934 89
imp 5935 359
all 5936
all 5937
* 252 5
s 5939
= 400 5940
imp 5941 89
all 5942
imp 5943 89
* 1 5940
+ 5945 127
= 17 5946
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
imp 5944 5951
imp 5952 89
imp 5953 89
imp 5938 5954
imp 5955 89
imp 5956 89
imp 319 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
= 233 218
imp 5966 89
all 5967
imp 5968 89
+ 223 112
= 17 5970
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
imp 5969 5975
imp 5976 89
imp 5977 89
imp 1447 5978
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
= 2188 5
= 233 112
imp 5991 89
all 5992
imp 5993 89
imp 5994 2126
= 113 112
imp 5996 89
all 5997
imp 5998 89
= 1195 436
imp 1255 2193
imp 6001 89
imp 6002 89
imp 2042 6003
imp 6004 89
imp 6005 89
imp 6000 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 5999 6020
imp 6021 89
imp 5995 6022
imp 6023 89
imp 5990 6024
imp 5989 6025
imp 5965 6026
imp 5965 6027
imp 5931 6028
+ 112 0
= 6030 112
= 363 439
imp 6032 89
all 6033
imp 6034 89
+ 444 251
= 17 6036
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
imp 6035 6041
imp 6042 89
imp 6043 89
imp 435 6044
imp 6045 89
imp 6046 89
imp 319 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 6052 89
all 6053
imp 6054 89
imp 563 89
imp 435 6056
imp 6057 89
imp 6058 89
imp 319 6059
imp 6060 89
imp 6061 89
all 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
= 400 127
imp 6068 89
all 6069
imp 6070 89
imp 6071 2126
= 128 127
imp 6073 89
all 6074
imp 6075 89
= 1089 564
imp 1148 2193
imp 6078 89
imp 6079 89
imp 1220 6080
imp 6081 89
imp 6082 89
imp 6077 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6076 6097
imp 6098 89
imp 6072 6099
imp 6100 89
imp 2189 6101
imp 5989 6102
imp 6067 6103
imp 6055 6104
imp 6031 6105
all 6106
+ 127 0
= 6108 127
= 363 251
imp 6110 89
all 6111
imp 6112 89
imp 6113 2126
= 297 251
imp 6115 89
all 6116
imp 6117 89
= 303 302
imp 428 2193
imp 6120 89
imp 6121 89
imp 1114 6122
imp 6123 89
imp 6124 89
imp 6119 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 6118 6139
imp 6140 89
imp 6114 6141
imp 6142 89
imp 2189 6143
imp 5989 6144
imp 2245 6145
imp 2163 6146
imp 6109 6147
all 6148
all 6149
= 3016 436
imp 6151 89
all 6152
imp 6153 89
imp 6154 2126
= 714 436
imp 6156 89
all 6157
imp 6158 89
= 719 697
= 363 764
imp 6161 89
all 6162
imp 6163 89
+ 769 251
= 17 6165
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
imp 6164 6170
imp 6171 89
imp 6172 89
imp 762 6173
imp 6174 89
imp 6175 89
imp 319 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 789 2193
imp 6185 89
imp 6186 89
imp 6184 6187
imp 6188 89
imp 6189 89
imp 6160 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6159 6204
imp 6205 89
imp 6155 6206
imp 6207 89
imp 2189 6208
imp 464 6209
imp 2077 6210
imp 5901 6211
imp 5877 6212
all 6213
all 6214
all 6215
= 708 564
imp 6217 89
all 6218
imp 6219 89
imp 6220 2078
+ 564 1
= 6222 564
imp 6223 89
all 6224
imp 6225 89
+ 289 112
= 6227 289
= 400 730
imp 6229 89
all 6230
imp 6231 89
+ 735 127
= 17 6233
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
imp 6232 6238
imp 6239 89
imp 6240 89
imp 727 6241
imp 6242 89
imp 6243 89
imp 319 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
imp 6252 2085
imp 6253 89
imp 6254 89
imp 755 6255
imp 6256 89
imp 6257 89
imp 6228 6258
imp 6259 89
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
all 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6226 6272
imp 6273 89
imp 6221 6274
imp 6275 89
imp 466 6276
imp 464 6277
imp 1255 6278
imp 2042 6279
imp 6000 6280
all 6281
all 6282
all 6283
all 6284
= 2017 564
= 3058 436
imp 6287 89
all 6288
imp 6289 89
imp 6290 2078
= 714 302
imp 6292 89
all 6293
imp 6294 89
= 719 272
= 169 364
imp 6297 89
all 6298
imp 6299 89
imp 6300 359
all 6301
all 6302
s 575
* 6304 5
s 6305
= 363 6306
imp 6307 89
all 6308
imp 6309 89
* 1 6306
+ 6311 251
= 17 6312
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
imp 6310 6317
imp 6318 89
imp 6319 89
imp 6303 6320
imp 6321 89
imp 6322 89
imp 319 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 2088
imp 6332 89
imp 6333 89
imp 6296 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6295 6348
imp 6349 89
imp 6291 6350
imp 6351 89
imp 466 6352
imp 464 6353
imp 2077 6354
imp 1220 6355
imp 6286 6356
all 6357
all 6358
all 6359
all 6360
all 6361
spec 2120 5 2967
spec 6362 5 6363
spec 6285 51 6364
spec 6216 0 6365
spec 6150 1 6366
spec 6107 1 6367
spec 6029 51 6368
add0 5
law 6370
mp 5929 6369 6371
mp 1975 6372 2967
mp 1975 6373 2967
mp 1459 6374 2967
* 5 51
* 6376 51
= 6377 1
spec 53 1 2967
= 6377 52
refl 5926
law 6381
subst 6380 52 1 6379 6382
subst 6378 52 1 6379 6383
mp 5927 6375 6384
mp 5925 2967 6385
intro 6386
gen 6387
mp 2014 5867 6388
intro 6389
dne 6390
gen 6391
mp 2270 5866 6392
intro 6393
imp 1444 2126
= 2 17
imp 6396 89
all 6397
imp 6398 89
= 2128 251
imp 5901 2196
imp 6401 89
imp 6402 89
imp 6400 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 6399 6417
imp 6418 89
imp 6395 6419
imp 6420 89
* 55 51
= 6422 1
+ 0 5
= 6424 5
+ 0 17
= 6426 17
= 233 5940
imp 6428 89
all 6429
imp 6430 89
+ 5945 112
= 17 6432
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
imp 6431 6437
imp 6438 89
imp 6439 89
imp 5938 6440
imp 6441 89
imp 6442 89
imp 319 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
= 6422 5
= 233 0
imp 6453 89
all 6454
imp 6455 89
imp 6456 2126
= 2 112
imp 6458 89
all 6459
imp 6460 89
= 2128 436
imp 2042 2196
imp 6463 89
imp 6464 89
imp 6462 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 6461 6479
imp 6480 89
imp 6457 6481
imp 6482 89
imp 6452 6483
imp 6451 6484
imp 1459 6485
imp 5965 6486
imp 6427 6487
= 2128 112
= 400 0
imp 6490 89
all 6491
imp 6492 89
imp 6493 2126
= 2 127
imp 6495 89
all 6496
imp 6497 89
= 2128 564
imp 1220 2196
imp 6500 89
imp 6501 89
imp 6499 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6498 6516
imp 6517 89
imp 6494 6518
imp 6519 89
imp 2189 6520
imp 464 6521
imp 2187 6522
imp 6055 6523
imp 6489 6524
all 6525
+ 0 127
= 6527 127
= 233 2138
imp 6529 89
all 6530
imp 6531 89
+ 2143 112
= 17 6533
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 6532 6538
imp 6539 89
imp 6540 89
imp 2136 6541
imp 6542 89
imp 6543 89
imp 319 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
= 363 0
imp 6553 89
all 6554
imp 6555 89
imp 6556 2126
= 2 251
imp 6558 89
all 6559
imp 6560 89
= 2128 302
imp 1114 2196
imp 6563 89
imp 6564 89
imp 6562 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
imp 6561 6579
imp 6580 89
imp 6557 6581
imp 6582 89
imp 2189 6583
imp 6552 6584
imp 2187 6585
imp 2163 6586
imp 6528 6587
all 6588
all 6589
= 3016 0
imp 6591 89
all 6592
imp 6593 89
imp 6594 2126
= 2 436
imp 6596 89
all 6597
imp 6598 89
= 2128 697
imp 6184 2196
imp 6601 89
imp 6602 89
imp 6600 6603
imp 6604 89
imp 6605 89
all 6606
imp 6607 89
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
imp 6599 6617
imp 6618 89
imp 6595 6619
imp 6620 89
imp 2189 6621
imp 464 6622
imp 2187 6623
imp 5901 6624
imp 6400 6625
all 6626
all 6627
all 6628
= 708 0
imp 6630 89
all 6631
imp 6632 89
imp 6633 2078
= 2 564
imp 6635 89
all 6636
imp 6637 89
= 2128 289
imp 2187 2085
imp 6640 89
imp 6641 89
imp 755 6642
imp 6643 89
imp 6644 89
imp 6639 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 6638 6659
imp 6660 89
imp 6634 6661
imp 6662 89
imp 466 6663
imp 464 6664
imp 2187 6665
imp 2042 6666
imp 6462 6667
all 6668
all 6669
all 6670
all 6671
spec 6362 0 6363
spec 6672 51 6673
spec 6629 5 6674
spec 6590 1 6675
spec 6526 51 6676
spec 6488 1 6677
spec 3 5 2967
mp 6425 6678 6679
mp 1975 6680 2967
mp 1459 6681 2967
mp 1975 6682 2967
* 217 51
= 6684 1
= 6684 52
spec 56 1 2967
refl 6422
law 6688
subst 6686 55 1 6687 6689
subst 6685 52 1 6379 6690
mp 6423 6683 6691
mp 6421 2967 6692
intro 6693
gen 6694
mp 2014 5867 6695
intro 6696
dne 6697
gen 6698
mp 2218 6394 6699
intro 6700
spec 181 436 2967
= 3058 564
imp 6703 89
all 6704
imp 6705 89
= 6222 5
imp 6707 89
all 6708
imp 6709 89
= 3058 5
imp 6711 89
all 6712
imp 6713 89
imp 6710 6714
imp 6706 6715
= 3123 17
imp 6717 89
all 6718
imp 6719 89
= 3123 5
imp 6721 89
all 6722
imp 6723 89
imp 108 6724
imp 6720 6725
all 6726
spec 125 437 2967
spec 6727 251 6728
spec 6716 436 6729
mp 712 6730 2967
spec 716 112 2967
mp 2018 6732 2967
intro 6733
mp 718 6731 6734
mp 6220 6702 6735
intro 6736
dne 6737
intro 6738
mp 2079 2967 6739
+ 302 436
= 6741 697
= 233 1230
imp 6743 89
all 6744
imp 6745 89
+ 1235 112
= 17 6747
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
imp 6746 6752
imp 6753 89
imp 6754 89
imp 1227 6755
imp 6756 89
imp 6757 89
imp 319 6758
imp 6759 89
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
* 59 564
= 6767 17
imp 6768 89
imp 6766 6769
imp 6770 89
imp 6771 89
imp 428 6772
imp 6773 89
imp 6774 89
imp 6184 6775
imp 6776 89
imp 6777 89
imp 6742 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
spec 2103 112 2967
+ 564 251
= 6791 302
= 708 403
imp 6793 89
all 6794
imp 6795 89
+ 408 564
= 17 6797
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
imp 6796 6802
imp 6803 89
imp 6804 89
imp 399 6805
imp 6806 89
imp 6807 89
imp 319 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
= 233 2052
imp 6817 89
all 6818
imp 6819 89
+ 2057 112
= 17 6821
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
imp 6820 6826
imp 6827 89
imp 6828 89
imp 2049 6829
imp 6830 89
imp 6831 89
imp 319 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
* 59 436
= 6841 127
imp 6842 89
imp 6840 6843
imp 6844 89
imp 6845 89
imp 1148 6846
imp 6847 89
imp 6848 89
imp 6816 6849
imp 6850 89
imp 6851 89
imp 6792 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
spec 6787 17 2967
+ 436 127
= 6862 564
= 3016 1123
imp 6864 89
all 6865
imp 6866 89
+ 1128 436
= 17 6868
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
imp 6867 6873
imp 6874 89
imp 6875 89
imp 1121 6876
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
* 70 251
= 6888 112
imp 6889 89
imp 6552 6890
imp 6891 89
imp 6892 89
imp 2042 6893
imp 6894 89
imp 6895 89
imp 6887 6896
imp 6897 89
imp 6898 89
imp 6863 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
spec 6858 5 2967
imp 2077 470
imp 6906 89
imp 6907 89
imp 2042 6908
imp 6909 89
imp 6910 89
imp 2018 6911
imp 6912 89
spec 6902 1 2967
mp 2018 2967 2967
mp 2042 2967 2967
mp 2077 2967 2967
mp 464 2967 2967
mp 466 6918 2967
intro 6919
mp 469 6917 6920
intro 6921
mp 6907 6916 6922
intro 6923
mp 6910 6915 6924
intro 6925
mp 6913 6914 6926
intro 6927
mp 6904 6905 6928
intro 6929
mp 6860 6861 6930
intro 6931
mp 6789 6790 6932
intro 6933
intro 6934
mp 2106 6740 6935
intro 6936
intro 6937
intro 6938
intro 6939
intro 6940
intro 6941
gen 6942
gen 6943
gen 6944
gen 6945
gen 6946
gen 6947
gen 6948
mp 2121 6701 6949
intro 6950
imp 250 89
imp 1982 6952
imp 6953 89
imp 6954 89
imp 319 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 2015 6966
all 6967
imp 5989 89
all 6969
imp 6970 89
ind 2015
spec 6969 51 2967
mp 1459 6973 2967
intro 6974
mp 6971 6972 6975
= 169 707
imp 6977 89
all 6978
imp 6979 89
imp 6980 359
all 6981
all 6982
s 252
* 6984 5
s 6985
= 233 6986
imp 6987 89
all 6988
imp 6989 89
* 1 6986
+ 6991 112
= 17 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 6990 6997
imp 6998 89
imp 6999 89
imp 6983 7000
imp 7001 89
imp 7002 89
imp 319 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
spec 7012 58 2967
* 252 112
s 7016
+ 7017 1
= 7018 6986
imp 7019 89
all 7020
imp 7021 89
+ 6991 7016
= 17 7023
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
imp 7022 7028
imp 7029 89
imp 7030 89
imp 6983 7031
imp 7032 89
imp 7033 89
imp 319 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 6451 7042
spec 2011 5 2967
spec 7043 1 7044
mp 1975 7045 2967
mp 2009 7015 7046
intro 7047
mp 7014 2967 7048
intro 7049
gen 7050
mp 2014 2967 7051
intro 7052
dne 7053
intro 7054
gen 7055
mp 6968 6976 7056
mp 2016 6951 7057
intro 7058
* 252 127
s 7060
+ 7061 1
= 7062 6986
imp 7063 89
all 7064
imp 7065 89
+ 6991 7060
= 17 7067
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
imp 7066 7072
imp 7073 89
imp 7074 89
imp 6983 7075
imp 7076 89
imp 7077 89
imp 319 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
= 169 2050
imp 7087 89
all 7088
imp 7089 89
imp 7090 359
all 7091
all 7092
* 437 251
s 7094
+ 7095 1
s 437
* 7097 5
s 7098
= 7096 7099
imp 7100 89
all 7101
imp 7102 89
* 1 7099
+ 7104 7094
= 17 7105
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 7103 7110
imp 7111 89
imp 7112 89
imp 7093 7113
imp 7114 89
imp 7115 89
imp 319 7116
imp 7117 89
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
= 7 1607
imp 7125 89
all 7126
imp 7127 89
* 1 1607
+ 7129 5
= 436 7130
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 7128 7135
imp 7136 89
imp 7137 339
imp 7090 7138
all 7139
all 7140
imp 7141 89
imp 7112 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
all 7148
s 707
* 7150 5
s 7151
= 233 7152
imp 7153 89
all 7154
imp 7155 89
* 1 7152
+ 7157 112
= 17 7158
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
imp 7156 7163
imp 7164 89
= 169 1228
imp 7166 89
all 7167
imp 7168 89
imp 1737 339
imp 7169 7170
all 7171
all 7172
imp 7173 89
imp 7165 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
* 232 17
= 697 1896
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
imp 1894 7188
imp 7189 89
imp 7190 339
imp 1888 7191
all 7192
all 7193
imp 7194 89
imp 1884 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
all 7201
imp 7202 89
all 7203
all 7204
spec 1919 5 2967
spec 7205 1 7206
spec 1917 232 7207
spec 7182 7183 7208
imp 7169 359
all 7210
all 7211
* 707 436
s 7213
+ 7214 1
= 7215 7152
imp 7216 89
all 7217
imp 7218 89
+ 7157 7213
= 17 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 7219 7225
imp 7226 89
imp 7227 89
imp 7212 7228
imp 7229 89
imp 7230 89
imp 319 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
all 7237
imp 7238 89
= 169 290
imp 7240 89
all 7241
imp 7242 89
imp 7243 359
all 7244
all 7245
* 2050 564
s 7247
+ 7248 1
s 2050
* 7250 5
s 7251
= 7249 7252
imp 7253 89
all 7254
imp 7255 89
* 1 7252
+ 7257 7247
= 17 7258
imp 7259 89
all 7260
imp 7261 89
imp 7262 89
imp 7256 7263
imp 7264 89
imp 7265 89
imp 7246 7266
imp 7267 89
imp 7268 89
imp 319 7269
imp 7270 89
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
all 7275
imp 7276 89
= 112 312
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
imp 311 7282
imp 7283 89
= 251 332
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
imp 330 7289
imp 7290 89
= 251 351
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
imp 349 7296
imp 7297 89
imp 7291 7298
imp 7169 7299
all 7300
all 7301
= 112 7220
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
imp 7219 7307
imp 7308 89
imp 7309 89
imp 7302 7310
imp 7311 89
imp 7312 89
imp 7284 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
spec 7275 5 2967
spec 7316 1 2967
s 1030
= 307 7321
imp 7322 89
all 7323
imp 7324 89
* 1 7321
+ 7326 51
= 127 7327
imp 7328 89
all 7329
imp 7330 89
imp 7331 89
imp 7325 7332
imp 7333 89
= 216 437
imp 7335 89
all 7336
imp 7337 89
= 216 707
imp 7339 89
all 7340
imp 7341 89
* 51 127
s 7343
= 7 7344
imp 7345 89
all 7346
imp 7347 89
* 1 7344
+ 7349 5
= 251 7350
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
imp 7348 7355
imp 7356 89
* 51 17
s 7358
= 7 7359
imp 7360 89
all 7361
imp 7362 89
* 1 7359
+ 7364 5
= 112 7365
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 7363 7370
imp 7371 89
imp 7357 7372
imp 7342 7373
spec 7140 0 2967
spec 7374 51 7375
spec 1463 251 2967
mp 7338 7376 7377
mp 7334 7378 2967
mp 319 2967 7379
= 5 564
imp 7381 89
* 343 251
s 7383
= 342 7384
imp 7385 89
all 7386
imp 7387 89
* 1 7384
+ 7389 340
= 436 7390
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
imp 7388 7395
imp 7396 89
+ 343 1
= 7398 2050
imp 7399 89
all 7400
imp 7401 89
+ 510 1
= 7403 1228
imp 7404 89
all 7405
imp 7406 89
* 510 436
s 7408
= 7 7409
imp 7410 89
all 7411
imp 7412 89
* 1 7409
+ 7414 5
= 564 7415
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 7413 7420
imp 7421 89
= 7 512
imp 7423 89
all 7424
imp 7425 89
+ 517 5
= 251 7427
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
imp 7426 7432
imp 7433 89
imp 7422 7434
imp 7407 7435
imp 1903 7137
imp 7243 7437
all 7438
spec 7439 6 2967
spec 7436 58 7440
= 233 5
imp 7442 89
all 7443
imp 7444 89
= 7403 6
imp 7446 89
all 7447
imp 7448 89
imp 7445 7449
spec 175 6 2967
spec 7450 564 7451
mp 432 7452 2967
mp 7402 7441 7453
= 233 697
imp 7455 89
all 7456
imp 7457 89
* 232 436
s 7459
= 7 7460
imp 7461 89
all 7462
imp 7463 89
* 1 7460
+ 7465 5
= 564 7466
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
imp 7464 7471
imp 7472 89
* 232 5
s 7474
+ 7475 1
= 7476 7409
imp 7477 89
all 7478
imp 7479 89
+ 7414 7474
= 564 7481
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
imp 7480 7486
imp 7487 89
imp 7473 7488
imp 7458 7489
* 343 564
s 7491
= 342 7492
imp 7493 89
all 7494
imp 7495 89
* 1 7492
+ 7497 340
= 302 7498
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
imp 7496 7503
imp 7504 89
imp 1903 7505
imp 2046 7506
all 7507
spec 7508 5 2967
spec 7490 1 7509
mp 432 7510 2967
all 7439
imp 1300 1936
all 7513
all 7514
= 233 1228
imp 7516 89
all 7517
imp 7518 89
imp 1830 7473
imp 7519 7520
imp 7515 7521
* 168 697
s 7523
= 7 7524
imp 7525 89
all 7526
imp 7527 89
* 1 7524
+ 7529 5
= 289 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 7528 7535
imp 7536 89
imp 7537 1903
imp 1371 7538
all 7539
all 7540
imp 7137 1903
imp 7243 7542
imp 7541 7543
all 7544
* 168 289
s 7546
= 7 7547
imp 7548 89
all 7549
imp 7550 89
* 1 7547
+ 7552 5
= 272 7553
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
imp 7551 7558
imp 7559 89
imp 7560 1935
imp 1722 7561
all 7562
all 7563
imp 1737 1935
imp 1943 7565
imp 7564 7566
all 7567
all 7568
* 168 272
s 7570
= 7 7571
imp 7572 89
all 7573
imp 7574 89
* 1 7571
+ 7576 5
= 279 7577
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
imp 7575 7582
imp 7583 89
= 289 1730
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 1728 7589
imp 7590 89
imp 7584 7591
imp 1722 7592
all 7593
all 7594
= 302 1849
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
imp 1847 7600
imp 7601 89
imp 7602 7537
imp 1943 7603
imp 7595 7604
all 7605
all 7606
all 7607
* 168 279
s 7609
= 7 7610
imp 7611 89
all 7612
imp 7613 89
* 1 7610
+ 7615 5
= 304 7616
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
imp 7614 7621
imp 7622 89
imp 7623 1737
imp 1722 7624
all 7625
all 7626
imp 1950 7560
imp 1943 7628
imp 7627 7629
all 7630
all 7631
all 7632
all 7633
= 575 1928
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
imp 1926 7639
imp 7640 89
imp 7641 1737
imp 1722 7642
all 7643
all 7644
= 279 1730
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
imp 1728 7650
imp 7651 89
imp 1950 7652
imp 1943 7653
imp 7645 7654
all 7655
all 7656
all 7657
all 7658
all 7659
spec 1959 251 2967
spec 7660 127 7661
spec 7634 112 7662
spec 7608 17 7663
spec 7569 707 7664
spec 7545 5 7665
spec 7522 1 7666
mp 7512 7667 2967
mp 7090 7668 2967
mp 339 7669 2967
mp 7137 7511 7670
mp 7397 7454 7671
intro 7672
= 25 302
imp 7674 89
all 7675
imp 7676 89
= 17 1
imp 7678 89
imp 7679 7445
imp 121 7680
spec 210 5 2967
spec 7681 564 7682
= 233 6
imp 7684 89
all 7685
imp 7686 89
imp 7687 121
spec 1495 5 2967
spec 7688 564 7689
mp 7090 7690 2967
mp 7677 7683 7691
mp 7382 7692 2967
mp 432 7673 7693
mp 358 2967 7694
intro 7695
* 6 17
s 7697
+ 7698 1
s 6
* 7700 127
s 7701
= 7699 7702
imp 7703 89
all 7704
imp 7705 89
* 1 7702
+ 7707 7697
= 251 7708
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
imp 7706 7713
imp 7714 89
subst 3000 5 564 2967 3449
+ 1230 1
* 1304 127
s 7718
= 7717 7719
imp 7720 89
all 7721
imp 7722 89
* 1 7719
+ 7724 1229
= 251 7725
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
imp 7723 7730
imp 7731 89
* 2050 112
s 7733
= 7 7734
imp 7735 89
all 7736
imp 7737 89
* 1 7734
+ 7739 5
= 127 7740
imp 7741 89
all 7742
imp 7743 89
imp 7744 89
imp 7738 7745
imp 7746 89
= 708 7734
imp 7748 89
all 7749
imp 7750 89
+ 7739 564
= 127 7752
imp 7753 89
all 7754
imp 7755 89
imp 7756 89
imp 7751 7757
imp 7758 89
* 1228 127
s 7760
= 3058 7761
imp 7762 89
all 7763
imp 7764 89
* 1 7761
+ 7766 302
= 251 7767
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
imp 7765 7772
imp 7773 89
= 7 7761
imp 7775 89
all 7776
imp 7777 89
+ 7766 5
= 251 7779
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
imp 7778 7784
imp 7785 89
= 564 1
imp 7786 7787
imp 7774 7788
* 290 251
s 7790
= 169 7791
imp 7792 89
all 7793
imp 7794 89
* 1 7791
+ 7796 17
= 436 7797
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
imp 7795 7802
imp 7803 89
= 7 7791
imp 7805 89
all 7806
imp 7807 89
+ 7796 5
= 436 7809
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
imp 7808 7814
imp 7815 89
imp 7816 104
imp 7804 7817
all 7818
= 169 7460
imp 7820 89
all 7821
imp 7822 89
+ 7465 17
= 564 7824
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
imp 7823 7829
imp 7830 89
imp 7473 104
imp 7831 7832
all 7833
all 7834
= 302 264
imp 7836 89
all 7837
imp 7838 89
imp 7839 89
imp 262 7840
imp 7841 89
= 302 1823
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
imp 1822 7847
imp 7848 89
imp 7849 104
imp 7842 7850
all 7851
all 7852
all 7853
spec 1836 112 2967
spec 7854 17 7855
spec 7835 564 7856
spec 7819 436 7857
spec 7789 1 7858
* 2050 251
s 7860
= 708 7861
imp 7862 89
all 7863
imp 7864 89
* 1 7861
+ 7866 564
= 436 7867
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
imp 7865 7872
imp 7873 89
= 3058 2050
imp 7875 89
all 7876
imp 7877 89
= 3123 1228
imp 7879 89
all 7880
imp 7881 89
* 1228 436
s 7883
= 7 7884
imp 7885 89
all 7886
imp 7887 89
* 1 7884
+ 7889 5
= 564 7890
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
imp 7888 7895
imp 7896 89
imp 7897 7786
imp 7882 7898
spec 7439 564 2967
spec 7899 436 7900
spec 92 707 2967
mp 7878 7901 7902
mp 7874 7903 2967
mp 7759 7859 7904
= 169 1651
imp 7906 89
all 7907
imp 7908 89
* 1 1651
+ 7910 17
= 251 7911
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
imp 7909 7916
imp 7917 89
subst 7918 5 564 2967 2967
mp 7747 7905 7919
subst 7732 436 1 7920 2967
subst 7715 564 5 7716 7921
mp 358 2967 7922
intro 7923
mp 7382 7696 7924
intro 7925
dne 7926
intro 7927
intro 7928
gen 7929
gen 7930
mp 7093 2967 7931
mp 7112 7932 2967
intro 7933
mp 7115 7380 7934
intro 7935
mp 7118 7320 7936
intro 7937
mp 7318 7319 7938
intro 7939
intro 7940
mp 7141 2967 2967
intro 7942
intro 7943
mp 7143 2967 7944
intro 7945
dne 7946
mp 7141 7941 7947
intro 7948
mp 7112 2967 2967
intro 7950
intro 7951
mp 7143 2967 7952
intro 7953
dne 7954
mp 7112 7949 7955
intro 7956
mp 7144 7957 2967
mp 7277 2967 7958
intro 7959
gen 7960
mp 7146 2967 7961
intro 7962
dne 7963
mp 7239 2967 7964
intro 7965
gen 7966
mp 7149 7209 7967
intro 7968
dne 7969
intro 7970
mp 1884 2967 2967
intro 7972
intro 7973
mp 1965 2967 7974
intro 7975
dne 7976
mp 1884 7971 7977
intro 7978
mp 1963 2967 2967
intro 7980
intro 7981
mp 1965 2967 7982
intro 7983
dne 7984
mp 1963 7979 7985
intro 7986
mp 1966 2967 2967
intro 7988
intro 7989
mp 1968 2967 7990
intro 7991
dne 7992
mp 1966 7987 7993
intro 7994
mp 319 2967 2967
intro 7996
intro 7997
mp 1968 2967 7998
intro 7999
dne 8000
mp 319 7995 8001
intro 8002
mp 1969 8003 2967
mp 7124 2967 8004
intro 8005
gen 8006
mp 1971 2967 8007
intro 8008
dne 8009
mp 7086 2967 8010
intro 8011
gen 8012
mp 1974 2967 8013
intro 8014
dne 8015
intro 8016
gen 8017
gen 8018
mp 2012 7059 8019
intro 8020
* 232 564
s 8022
= 7 8023
imp 8024 89
all 8025
imp 8026 89
* 1 8023
+ 8028 5
= 302 8029
imp 8030 89
all 8031
imp 8032 89
imp 8033 89
imp 8027 8034
imp 8035 89
imp 8036 89
all 8037
imp 1935 89
all 8039
imp 8040 89
= 289 332
imp 8042 89
all 8043
imp 8044 89
imp 8045 89
imp 330 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
all 8051
spec 1562 436 2967
spec 8052 251 8053
spec 8041 5 8054
= 169 8023
imp 8056 89
all 8057
imp 8058 89
+ 8028 17
= 302 8060
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
imp 8059 8065
imp 8066 89
* 234 302
s 8068
= 7 8069
imp 8070 89
all 8071
imp 8072 89
* 1 8069
+ 8074 5
= 697 8075
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
imp 8073 8080
imp 8081 89
= 169 1610
imp 8083 89
all 8084
imp 8085 89
* 1 1610
+ 8087 17
= 436 8088
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 8086 8093
imp 8094 89
= 7 1610
imp 8096 89
all 8097
imp 8098 89
+ 8087 5
= 436 8100
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
imp 8099 8105
imp 8106 89
= 7 1066
imp 8108 89
all 8109
imp 8110 89
+ 1071 5
= 564 8112
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
imp 8111 8117
imp 8118 89
imp 8119 104
imp 1079 8120
* 252 564
s 8122
= 169 8123
imp 8124 89
all 8125
imp 8126 89
* 1 8123
+ 8128 17
= 302 8129
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
imp 8127 8134
imp 8135 89
= 7 8123
imp 8137 89
all 8138
imp 8139 89
+ 8128 5
= 302 8141
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
imp 8140 8146
imp 8147 89
imp 8148 104
imp 8136 8149
all 8150
* 232 302
s 8152
= 169 8153
imp 8154 89
all 8155
imp 8156 89
* 1 8153
+ 8158 17
= 697 8159
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
imp 8157 8164
imp 8165 89
= 7 8153
imp 8167 89
all 8168
imp 8169 89
+ 8158 5
= 697 8171
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
imp 8170 8176
imp 8177 89
imp 8178 104
imp 8166 8179
all 8180
all 8181
= 289 264
imp 8183 89
all 8184
imp 8185 89
imp 8186 89
imp 262 8187
imp 8188 89
= 289 1823
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
imp 1822 8194
imp 8195 89
imp 8196 104
imp 8189 8197
all 8198
all 8199
all 8200
spec 1836 251 2967
spec 8201 127 8202
spec 8182 17 8203
spec 8151 1 8204
spec 8121 5 8205
= 400 251
imp 8207 89
all 8208
imp 8209 89
imp 8082 8119
imp 8210 8211
imp 1888 7538
all 8213
spec 8214 17 2967
spec 8212 1 8215
mp 1294 8216 2967
mp 8036 8217 2967
mp 8107 8206 8218
mp 8095 8219 2967
subst 8082 1 5 8220 2967
mp 8067 2967 8221
intro 8222
gen 8223
mp 8038 8055 8224
intro 8225
dne 8226
intro 8227
intro 8228
intro 8229
gen 8230
gen 8231
gen 8232
gen 8233
gen 8234
gen 8235
gen 8236
mp 1960 8021 8237
intro 8238
imp 1590 1511
imp 1472 8240
all 8241
+ 251 17
+ 8243 1
= 8244 5
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
imp 8242 8249
imp 8250 89
imp 8251 89
imp 1472 8252
imp 8253 89
imp 8254 89
all 8255
+ 1195 1
= 8257 5
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
imp 1514 8262
imp 8263 89
imp 8264 89
imp 1472 8265
imp 8266 89
imp 8267 89
all 8268
imp 8269 89
spec 1524 113 2967
spec 8270 5 8271
imp 1935 339
imp 5935 8273
all 8274
all 8275
imp 8276 89
imp 5953 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
imp 1903 1856
imp 1888 8286
all 8287
all 8288
imp 8289 89
all 8290
= 297 5
imp 8292 89
all 8293
imp 8294 89
= 8 251
imp 8296 89
all 8297
imp 8298 89
imp 8299 1511
imp 1472 8300
all 8301
= 714 5
imp 8303 89
all 8304
imp 8305 89
imp 1935 1856
imp 5935 8307
all 8308
all 8309
imp 8310 89
all 8311
imp 8312 89
imp 8306 8313
imp 8302 8314
imp 1472 8315
imp 7537 1856
imp 1722 8317
all 8318
all 8319
imp 8320 89
all 8321
imp 8322 89
imp 6710 8323
imp 1514 8324
imp 1472 8325
all 8326
+ 302 1
= 8328 5
imp 8329 89
all 8330
imp 8331 89
= 272 1730
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
imp 1728 8337
imp 8338 89
imp 8339 1856
imp 1722 8340
all 8341
all 8342
imp 8343 89
all 8344
imp 8345 89
imp 8332 8346
imp 1514 8347
imp 1472 8348
all 8349
all 8350
spec 1869 127 2967
spec 8351 112 8352
spec 8327 17 8353
spec 8316 1 8354
mp 1472 8355 2967
mp 8242 8356 2967
= 297 8243
imp 8358 89
all 8359
imp 8360 89
= 714 1195
imp 8362 89
all 8363
imp 8364 89
imp 8261 8306
imp 8365 8366
= 6222 17
imp 8368 89
all 8369
imp 8370 89
imp 108 6710
imp 8371 8372
all 8373
+ 127 5
spec 125 127 2967
spec 8374 8375 8376
spec 8367 1 8377
= 8375 8375
spec 8359 5 2967
refl 8375
law 8381
mp 8379 8380 8382
intro 8383
mp 8361 8378 8384
mp 8248 8385 2967
mp 8295 8357 8386
imp 7537 339
imp 432 8388
all 8389
all 8390
imp 8391 89
imp 6043 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
= 400 7017
imp 8401 89
all 8402
imp 8403 89
* 1 7017
+ 8405 127
= 5 8406
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 8404 8411
imp 8412 89
= 127 7130
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 7128 8418
imp 8419 89
= 112 7130
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
imp 7128 8425
imp 8426 89
imp 8420 8427
imp 5935 8428
all 8429
all 8430
imp 8431 89
imp 8413 8432
imp 8433 89
imp 8434 89
all 8435
imp 8299 1642
imp 1472 8437
all 8438
= 8 436
imp 8440 89
all 8441
imp 8442 89
imp 8443 1708
imp 1472 8444
all 8445
* 437 127
s 8447
= 169 8448
imp 8449 89
all 8450
imp 8451 89
* 1 8448
+ 8453 17
= 5 8454
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
imp 8452 8459
imp 8460 89
= 251 1730
imp 8462 89
all 8463
imp 8464 89
imp 8465 89
imp 1728 8466
imp 8467 89
imp 8468 1744
imp 432 8469
all 8470
all 8471
imp 8472 89
imp 8461 8473
imp 8474 89
imp 8475 89
all 8476
imp 8477 89
imp 1507 8478
imp 8446 8479
imp 1704 8480
imp 1507 1594
imp 1472 8482
all 8483
= 5 8088
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
imp 8086 8489
imp 8490 89
= 436 1896
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
imp 1894 8496
imp 8497 89
= 112 1896
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
imp 1894 8503
imp 8504 89
imp 8498 8505
imp 1722 8506
all 8507
all 8508
imp 8509 89
imp 8491 8510
imp 8511 89
imp 8512 89
all 8513
imp 8514 89
imp 1590 8515
imp 8484 8516
imp 1586 8517
all 8518
spec 1760 1 2967
spec 1759 5 8520
spec 8519 112 8521
spec 8481 17 8522
mp 1468 8523 2967
mp 8439 8524 2967
= 8257 17
imp 8526 89
all 8527
imp 8528 89
= 113 1195
imp 8530 89
all 8531
imp 8532 89
+ 564 127
= 128 8534
imp 8535 89
all 8536
imp 8537 89
+ 8534 1
= 8539 5
imp 8540 89
all 8541
imp 8542 89
imp 8543 1841
imp 8538 8544
= 297 17
imp 8546 89
all 8547
imp 8548 89
imp 108 8295
imp 8549 8550
all 8551
spec 125 17 2967
spec 8552 8243 8553
spec 8545 5 8554
+ 17 251
= 8556 8243
spec 8531 251 2967
+ 1 112
= 113 8559
spec 15 17 2967
spec 8560 251 8561
mp 8557 8558 8562
intro 8563
mp 8533 8555 8564
mp 8529 8565 2967
mp 117 8525 8566
= 3016 2138
imp 8568 89
all 8569
imp 8570 89
+ 2143 436
= 17 8572
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
imp 8571 8577
imp 8578 89
imp 7560 339
imp 2133 8580
all 8581
all 8582
imp 8583 89
imp 8579 8584
imp 8585 89
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
all 8590
imp 8591 89
spec 8590 1 2967
imp 1935 8427
imp 5935 8594
all 8595
all 8596
imp 8597 89
imp 8413 8598
imp 8599 89
spec 8395 17 2967
mp 8413 2967 2967
= 233 302
imp 8603 89
all 8604
imp 8605 89
= 251 7466
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
imp 7464 8611
imp 8612 89
= 127 7466
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
imp 7464 8618
imp 8619 89
imp 8613 8620
imp 8606 8621
= 251 1896
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
imp 1894 8627
imp 8628 89
imp 8498 8629
imp 2133 8630
all 8631
spec 8632 5 2967
spec 8622 1 8633
mp 5935 8634 2967
* 232 697
s 8636
= 7 8637
imp 8638 89
all 8639
imp 8640 89
* 1 8637
+ 8642 5
= 289 8643
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
imp 8641 8648
imp 8649 89
imp 8650 8613
imp 8606 8651
imp 7560 8498
imp 2133 8653
all 8654
spec 8655 5 2967
spec 8652 1 8656
mp 5935 8657 2967
mp 1935 8658 2967
mp 8420 8635 8659
intro 8660
intro 8661
gen 8662
gen 8663
mp 8597 8602 8664
intro 8665
mp 8600 8601 8666
intro 8667
mp 8397 8593 8668
intro 8669
intro 8670
mp 8431 2967 2967
intro 8672
intro 8673
mp 8433 2967 8674
intro 8675
dne 8676
mp 8431 8671 8677
intro 8678
intro 8602
intro 8680
mp 8433 2967 8681
intro 8682
dne 8683
mp 8413 8679 8684
intro 8685
mp 8434 8686 2967
mp 8592 2967 8687
intro 8688
gen 8689
mp 8436 8567 8690
intro 8691
dne 8692
mp 8400 2967 8693
intro 8694
gen 8695
mp 8291 8387 8696
intro 8697
dne 8698
intro 8699
mp 8248 2967 2967
intro 8701
intro 8702
mp 8250 2967 8703
intro 8704
dne 8705
mp 8248 8700 8706
intro 8707
mp 8242 2967 2967
intro 8709
intro 8710
mp 8250 2967 8711
intro 8712
dne 8713
mp 8242 8708 8714
intro 8715
mp 8251 2967 2967
intro 8717
intro 8718
mp 8253 2967 8719
intro 8720
dne 8721
mp 8251 8716 8722
intro 8723
mp 1472 2967 2967
intro 8725
intro 8726
mp 8253 2967 8727
intro 8728
dne 8729
mp 1472 8724 8730
intro 8731
mp 8254 8732 2967
mp 8285 2967 8733
intro 8734
gen 8735
mp 8256 8272 8736
intro 8737
dne 8738
gen 8739
gen 8740
gen 8741
gen 8742
mp 1920 8239 8743
intro 8744
= 169 127
imp 8746 89
all 8747
imp 8748 89
imp 1903 8427
imp 8749 8750
all 8751
all 8752
imp 8753 89
all 8754
imp 8755 89
imp 1507 8756
all 8757
spec 8757 5 2967
spec 92 5 2967
mp 5876 8759 8760
intro 8761
= 169 234
imp 8763 89
all 8764
imp 8765 89
imp 8766 8750
all 8767
all 8768
imp 8769 89
all 8770
imp 8771 89
imp 1649 8772
imp 8757 8773
all 8774
imp 1444 1857
all 8776
all 8777
imp 8778 89
all 8779
imp 8780 89
imp 6399 8781
ind 8757
= 0 332
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
imp 330 8788
imp 8789 89
imp 7137 8790
imp 1444 8791
all 8792
all 8793
spec 8779 0 2967
spec 181 5 2967
imp 97 7445
imp 6456 8797
= 400 17
imp 8799 89
all 8800
imp 8801 89
= 400 5
imp 8803 89
all 8804
imp 8805 89
imp 108 8806
imp 8802 8807
all 8808
spec 125 6 2967
spec 8809 0 8810
spec 8798 5 8811
mp 1444 8812 2967
spec 97 5 2967
mp 6399 8813 8814
mp 5871 8796 8815
intro 8816
dne 8817
intro 8818
intro 8819
gen 8820
gen 8821
mp 8794 8795 8822
intro 8823
intro 8824
mp 8782 8783 8825
mp 1507 2967 2967
= 169 252
imp 8828 89
all 8829
imp 8830 89
imp 1935 1744
imp 8831 8832
all 8833
all 8834
imp 8835 89
all 8836
imp 8837 89
imp 7473 89
all 8839
imp 1903 89
all 8841
imp 8842 89
= 697 332
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
imp 330 8848
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
all 8853
spec 1562 251 2967
spec 8854 127 8855
spec 8843 5 8856
imp 7537 8505
imp 1979 8858
all 8859
all 8860
imp 8861 89
all 8862
imp 8863 89
* 234 251
s 8865
= 169 8866
imp 8867 89
all 8868
imp 8869 89
* 1 8866
+ 8871 17
= 5 8872
imp 8873 89
all 8874
imp 8875 89
imp 8876 89
imp 8870 8877
imp 8878 89
imp 8629 8505
imp 1888 8880
all 8881
all 8882
imp 8883 89
imp 8879 8884
imp 8885 89
imp 8886 89
all 8887
= 216 251
imp 8889 89
all 8890
imp 8891 89
= 59 436
imp 8893 89
all 8894
imp 8895 89
imp 8299 8896
imp 1472 8897
all 8898
* 252 436
s 8900
= 169 8901
imp 8902 89
all 8903
imp 8904 89
* 1 8901
+ 8906 17
= 5 8907
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
imp 8905 8912
imp 8913 89
= 436 1928
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
imp 1926 8919
imp 8920 89
= 112 1928
imp 8922 89
all 8923
imp 8924 89
imp 8925 89
imp 1926 8926
imp 8927 89
imp 8921 8928
imp 5935 8929
all 8930
all 8931
imp 8932 89
imp 8914 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 8299 8938
imp 8899 8939
imp 8892 8940
= 216 436
imp 8942 89
all 8943
imp 8944 89
= 59 564
imp 8946 89
all 8947
imp 8948 89
imp 1507 8949
imp 1472 8950
all 8951
= 5 8060
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 8059 8957
imp 8958 89
= 564 7530
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
imp 7528 8964
imp 8965 89
= 112 7530
imp 8967 89
all 8968
imp 8969 89
imp 8970 89
imp 7528 8971
imp 8972 89
imp 8966 8973
imp 1722 8974
all 8975
all 8976
imp 8977 89
imp 8959 8978
imp 8979 89
imp 8980 89
all 8981
imp 8982 89
imp 8443 8983
imp 8952 8984
imp 8945 8985
all 8986
= 302 1730
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
imp 1728 8992
imp 8993 89
imp 8994 1744
imp 1722 8995
all 8996
all 8997
imp 8998 89
imp 1718 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 1507 9004
imp 1711 9005
imp 1704 9006
all 9007
all 9008
spec 1760 5 2967
spec 9009 112 9010
spec 8987 17 9011
spec 8941 1 9012
mp 1586 9013 2967
= 8 564
imp 9015 89
all 9016
imp 9017 89
imp 9018 8896
imp 1472 9019
spec 9020 1 2967
mp 1472 9021 2967
= 128 436
imp 9023 89
all 9024
imp 9025 89
= 25 251
imp 9027 89
all 9028
imp 9029 89
imp 8295 108
imp 9030 9031
spec 125 1 2967
spec 124 112 9033
spec 9032 251 9034
mp 1590 9035 2967
mp 9026 9036 2967
mp 8443 9022 9037
intro 9038
intro 9039
gen 9040
mp 1597 9014 9041
= 6222 127
imp 9043 89
all 9044
imp 9045 89
imp 8332 108
imp 7677 9047
spec 124 436 9033
spec 9048 112 9049
* 234 564
s 9051
= 7 9052
imp 9053 89
all 9054
imp 9055 89
* 1 9052
+ 9057 5
= 302 9058
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
imp 9056 9063
imp 9064 89
= 8 302
imp 9066 89
all 9067
imp 9068 89
imp 9065 9069
= 8 697
imp 9071 89
all 9072
imp 9073 89
imp 1935 9074
all 9075
= 8 289
imp 9077 89
all 9078
imp 9079 89
imp 8048 9080
all 9081
all 9082
spec 1765 436 2967
spec 9083 251 9084
spec 9076 17 9085
spec 9070 1 9086
mp 7473 9087 2967
mp 9018 9050 9088
mp 9046 9089 2967
mp 1590 9042 9090
imp 7560 8928
imp 6980 9092
all 9093
all 9094
imp 9095 89
all 9096
imp 9097 89
spec 9096 1 2967
= 5 251
imp 9100 89
= 233 564
imp 9102 89
all 9103
imp 9104 89
= 436 8171
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
imp 8170 9110
imp 9111 89
= 127 8171
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
imp 8170 9117
imp 9118 89
imp 9112 9119
imp 9105 9120
= 251 7530
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
imp 7528 9126
imp 9127 89
imp 8966 9128
imp 432 9129
all 9130
spec 9131 5 2967
spec 9121 1 9132
mp 1888 9133 2967
* 232 289
s 9135
= 7 9136
imp 9137 89
all 9138
imp 9139 89
* 1 9136
+ 9141 5
= 272 9142
imp 9143 89
all 9144
imp 9145 89
imp 9146 89
imp 9140 9147
imp 9148 89
imp 9149 9112
imp 9105 9150
imp 7584 8966
imp 432 9152
all 9153
spec 9154 5 2967
spec 9151 1 9155
mp 1888 9156 2967
mp 7537 9157 2967
mp 8629 9134 9158
intro 9159
= 25 436
imp 9161 89
all 9162
imp 9163 89
spec 7681 251 7682
spec 7688 251 7689
mp 1979 9166 2967
mp 9164 9165 9167
mp 9101 9168 2967
mp 1888 9160 9169
mp 8505 2967 9170
intro 9171
* 6 302
s 9173
= 169 9174
imp 9175 89
all 9176
imp 9177 89
* 1 9174
+ 9179 17
= 127 9180
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
imp 9178 9185
imp 9186 89
subst 3000 5 251 2967 3449
* 437 697
s 9189
= 7 9190
imp 9191 89
all 9192
imp 9193 89
* 1 9190
+ 9195 5
= 289 9196
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
imp 9194 9201
imp 9202 89
* 707 302
s 9204
= 7 9205
imp 9206 89
all 9207
imp 9208 89
* 1 9205
+ 9210 5
= 127 9211
imp 9212 89
all 9213
imp 9214 89
imp 9215 89
imp 9209 9216
imp 9217 89
= 400 9190
imp 9219 89
all 9220
imp 9221 89
+ 9195 127
= 289 9223
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
imp 9222 9228
imp 9229 89
* 707 289
s 9231
= 363 9232
imp 9233 89
all 9234
imp 9235 89
* 1 9232
+ 9237 251
= 272 9238
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
imp 9236 9243
imp 9244 89
= 7 9232
imp 9246 89
all 9247
imp 9248 89
+ 9237 5
= 272 9250
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
imp 9249 9255
imp 9256 89
= 127 1
imp 9257 9258
imp 9245 9259
* 2050 272
s 9261
= 169 9262
imp 9263 89
all 9264
imp 9265 89
* 1 9262
+ 9267 17
= 279 9268
imp 9269 89
all 9270
imp 9271 89
imp 9272 89
imp 9266 9273
imp 9274 89
= 7 9262
imp 9276 89
all 9277
imp 9278 89
+ 9267 5
= 279 9280
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
imp 9279 9285
imp 9286 89
imp 9287 104
imp 9275 9288
all 9289
* 232 279
s 9291
= 169 9292
imp 9293 89
all 9294
imp 9295 89
* 1 9292
+ 9297 17
= 304 9298
imp 9299 89
all 9300
imp 9301 89
imp 9302 89
imp 9296 9303
imp 9304 89
= 7 9292
imp 9306 89
all 9307
imp 9308 89
+ 9297 5
= 304 9310
imp 9311 89
all 9312
imp 9313 89
imp 9314 89
imp 9309 9315
imp 9316 89
imp 9317 104
imp 9305 9318
all 9319
all 9320
= 575 264
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
imp 262 9326
imp 9327 89
= 575 1823
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
imp 1822 9333
imp 9334 89
imp 9335 104
imp 9328 9336
all 9337
all 9338
all 9339
spec 1836 697 2967
spec 9340 302 9341
spec 9321 251 9342
spec 9290 112 9343
spec 9260 1 9344
mp 9230 9345 2967
mp 9203 9346 2967
subst 9218 112 1 9347 2967
intro 9348
* 6 289
s 9350
= 169 9351
imp 9352 89
all 9353
imp 9354 89
* 1 9351
+ 9356 17
= 272 9357
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
imp 9355 9362
imp 9363 89
= 1 436
refl 251
law 9366
subst 9365 251 5 9188 9367
subst 9364 5 251 9368 2967
mp 9203 9349 9369
subst 9187 251 5 9188 9370
mp 8505 2967 9371
intro 9372
mp 9101 9172 9373
intro 9374
dne 9375
intro 9376
intro 9377
gen 9378
gen 9379
mp 8861 9099 9380
intro 9381
intro 9382
mp 8883 2967 2967
intro 9384
intro 9385
mp 8885 2967 9386
intro 9387
dne 9388
mp 8883 9383 9389
intro 9390
mp 8879 2967 2967
intro 9392
intro 9393
mp 8885 2967 9394
intro 9395
dne 9396
mp 8879 9391 9397
intro 9398
mp 8886 9399 2967
mp 9098 2967 9400
intro 9401
gen 9402
mp 8888 9091 9403
intro 9404
dne 9405
mp 8864 2967 9406
intro 9407
gen 9408
mp 8840 8857 9409
intro 9410
dne 9411
mp 8838 2967 9412
intro 9413
gen 9414
mp 8755 8827 9415
intro 9416
dne 9417
intro 9418
= 25 168
imp 9420 89
all 9421
imp 9422 89
imp 186 108
imp 9423 9424
spec 124 193 9033
spec 9425 17 9426
spec 102 1 2967
mp 102 9427 9428
mp 1649 9429 2967
mp 1507 9419 9430
intro 9431
intro 9432
gen 9433
mp 8775 8826 9434
mp 8758 8762 9435
intro 9436
intro 9437
intro 9438
gen 9439
gen 9440
gen 9441
gen 9442
mp 1870 8745 9443
intro 9444
+ 1681 5
= 9446 251
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
imp 1822 9451
imp 9452 89
+ 1681 17
= 9454 251
imp 9455 89
all 9456
imp 9457 89
imp 9458 89
imp 262 9459
imp 9460 89
= 233 8866
imp 9462 89
all 9463
imp 9464 89
* 8866 1
+ 9466 112
= 9467 436
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
imp 9465 9472
imp 9473 89
= 7 8866
imp 9475 89
all 9476
imp 9477 89
+ 9466 5
= 9479 436
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
imp 9478 9484
imp 9485 89
imp 9486 7678
imp 9474 9487
* 8901 1
+ 9489 17
= 9490 564
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 8905 9495
imp 9496 89
= 7 8901
imp 9498 89
all 9499
imp 9500 89
+ 9489 5
= 9502 564
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
imp 9501 9507
imp 9508 89
imp 9509 104
imp 9497 9510
all 9511
= 1793 302
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
imp 1792 9517
imp 9518 89
= 1531 302
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
imp 1529 9524
imp 9525 89
imp 9526 104
imp 9519 9527
all 9528
all 9529
spec 1812 127 2967
spec 9530 325 9531
spec 9512 5 9532
spec 9488 1 9533
+ 8871 5
= 436 9535
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
imp 9478 9540
imp 9541 89
imp 9542 9486
* 1724 1
+ 9544 5
= 9545 564
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
imp 1728 9550
imp 9551 89
imp 1737 9552
all 9553
= 302 332
imp 9555 89
all 9556
imp 9557 89
imp 9558 89
imp 330 9559
imp 9560 89
= 1545 302
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
imp 330 9566
imp 9567 89
imp 9561 9568
all 9569
all 9570
spec 1817 127 2967
spec 9571 112 9572
spec 9554 17 9573
spec 9543 5 9574
mp 271 9575 2967
mp 9461 9534 9576
spec 9543 1 9574
mp 1830 9578 2967
mp 9453 9577 9579
intro 9580
intro 9581
gen 9582
gen 9583
gen 9584
gen 9585
gen 9586
mp 1837 9445 9587
intro 9588
mp 330 2967 2967
intro 9590
intro 9591
mp 338 2967 9592
intro 9593
dne 9594
mp 330 2967 9595
mp 336 2967 2967
intro 9597
intro 9598
mp 338 2967 9599
intro 9600
dne 9601
spec 9456 1 2967
* 258 5
+ 9604 17
= 9605 1
= 1 251
refl 127
law 9608
subst 9607 127 332 2967 9609
= 9605 42
= 1681 263
spec 66 326 2967
spec 9612 1 9613
refl 1545
law 9615
subst 9611 1544 331 9614 9616
subst 9606 332 127 9610 9617
mp 1546 9603 9618
intro 9619
mp 9458 2967 9620
intro 9621
gen 9622
mp 335 9602 9623
intro 9624
dne 9625
mp 1549 9596 9626
intro 9627
intro 9628
gen 9629
gen 9630
gen 9631
gen 9632
mp 1818 9589 9633
intro 9634
imp 1779 89
all 9636
= 112 17
+ 1774 17
= 1775 9639
+ 1 127
= 9641 8559
= 127 112
imp 9642 9643
+ 1 251
= 9645 13
= 251 5
imp 9646 9647
all 9648
spec 46 112 2967
spec 9649 17 9650
spec 9644 1774 9651
* 252 17
+ 9653 127
= 9654 1
= 436 1
* 252 1
+ 9657 112
+ 9653 112
= 9658 9659
imp 1507 7678
imp 121 9661
spec 214 5 2967
spec 9662 1 9663
= 233 252
imp 9665 89
all 9666
imp 9667 89
= 400 437
imp 9669 89
all 9670
imp 9671 89
+ 5939 112
= 9673 436
+ 9657 127
= 9675 436
imp 9676 204
imp 9674 9677
imp 9672 9678
= 363 707
imp 9680 89
all 9681
imp 9682 89
+ 438 127
= 9684 564
* 437 1
+ 9686 251
= 9687 564
imp 9688 204
imp 9685 9689
imp 9683 9690
all 9691
= 3016 2050
imp 9693 89
all 9694
imp 9695 89
+ 2137 251
= 9697 302
* 707 1
+ 9699 17
= 9700 302
imp 9701 204
imp 9698 9702
imp 9696 9703
all 9704
all 9705
= 400 1228
imp 9707 89
all 9708
imp 9709 89
+ 2051 112
= 9711 697
* 2050 1
+ 9713 17
= 9714 697
imp 9715 204
imp 9712 9716
imp 9710 9717
all 9718
all 9719
all 9720
= 1775 289
= 1778 289
imp 9723 204
imp 9722 9724
imp 1773 9725
all 9726
all 9727
all 9728
all 9729
spec 1787 251 2967
spec 9730 127 9731
spec 9721 17 9732
spec 9706 112 9733
spec 9692 1 9734
spec 9679 5 9735
mp 9668 9736 2967
mp 1779 9737 2967
mp 1776 9738 2967
mp 108 9664 9739
= 363 437
imp 9741 89
all 9742
imp 9743 89
= 9654 436
= 9658 436
imp 9746 1507
imp 9745 9747
imp 9744 9748
= 3016 707
imp 9750 89
all 9751
imp 9752 89
+ 438 251
= 9754 564
+ 9686 127
= 9756 564
imp 9757 204
imp 9755 9758
imp 9753 9759
all 9760
= 708 2050
imp 9762 89
all 9763
imp 9764 89
+ 2137 436
= 9766 302
imp 9767 9702
imp 9765 9768
all 9769
all 9770
spec 9721 112 9732
spec 9771 17 9772
spec 9761 5 9773
spec 9749 1 9774
mp 1773 9775 2967
mp 1776 9776 2967
mp 1779 9777 2967
mp 204 9740 9778
subst 3000 5 1 9779 3449
subst 3453 1 5 9780 5797
refl 9639
law 9782
subst 9660 5 1 9781 9783
= 1 9673
refl 1778
law 9786
subst 9785 1778 251 2967 9787
subst 9656 1778 9639 9784 9788
subst 9655 251 9639 9789 2967
mp 9640 9652 9790
mp 9638 2967 9791
intro 9792
gen 9793
mp 9637 2967 9794
intro 9795
dne 9796
mp 37 2967 9797
intro 9798
gen 9799
mp 1796 2967 9800
intro 9801
dne 9802
intro 9803
mp 1804 2967 2967
intro 9805
intro 9806
mp 1806 2967 9807
intro 9808
dne 9809
mp 1804 9804 9810
intro 9811
mp 1529 2967 2967
intro 9813
intro 9814
mp 1806 2967 9815
intro 9816
dne 9817
mp 1529 9812 9818
intro 9819
mp 1807 9820 2967
intro 9821
mp 1797 2967 2967
intro 9823
intro 9824
mp 1799 2967 9825
intro 9826
dne 9827
mp 1797 9822 9828
intro 9829
mp 1792 2967 2967
intro 9831
intro 9832
mp 1799 2967 9833
intro 9834
dne 9835
mp 1792 9830 9836
intro 9837
mp 1800 9838 2967
intro 9839
intro 9840
gen 9841
gen 9842
gen 9843
gen 9844
mp 1813 9635 9845
intro 9846
s 9654
+ 9848 1
= 9849 9654
imp 9850 89
all 9851
imp 9852 89
spec 181 1775 2967
+ 9673 1
= 9855 9654
imp 9856 89
all 9857
imp 9858 89
= 9849 9673
imp 9860 89
all 9861
imp 9862 89
* 437 112
+ 9864 251
s 9865
+ 9866 1
* 437 17
+ 9868 127
= 9867 9869
imp 9870 89
all 9871
imp 9872 89
+ 9869 1
= 9874 5
imp 9875 89
all 9876
imp 9877 89
= 9867 5
imp 9879 89
all 9880
imp 9881 89
imp 9878 9882
imp 9873 9883
* 707 127
+ 9885 436
s 9886
+ 9887 1
= 9888 17
imp 9889 89
all 9890
imp 9891 89
= 9888 5
imp 9893 89
all 9894
imp 9895 89
imp 108 9896
imp 9892 9897
all 9898
s 1775
spec 125 9900 2967
spec 9899 1778 9901
spec 9884 1775 9902
+ 9653 252
+ 9904 1
= 9905 9673
imp 9906 89
all 9907
imp 9908 89
= 9849 9904
imp 9910 89
all 9911
imp 9912 89
+ 9864 437
= 9867 9914
imp 9915 89
all 9916
imp 9917 89
+ 9914 1
= 9919 5
imp 9920 89
all 9921
imp 9922 89
imp 9923 9882
imp 9918 9924
+ 1774 234
spec 9899 9926 9901
spec 9925 1778 9927
+ 9653 234
+ 9929 1
= 9930 9904
imp 9931 89
all 9932
imp 9933 89
= 9849 9929
imp 9935 89
all 9936
imp 9937 89
+ 9864 252
= 9867 9939
imp 9940 89
all 9941
imp 9942 89
+ 9939 1
= 9944 5
imp 9945 89
all 9946
imp 9947 89
imp 9948 9882
imp 9943 9949
+ 1774 232
spec 9899 9951 9901
spec 9950 9926 9952
= 9900 9951
= 9848 1
imp 9955 9882
spec 110 9900 2967
spec 9956 9951 9957
= 1 9929
addS 1774 112
law 9960
refl 9951
law 9962
subst 9959 9951 9900 9961 9963
mp 9954 9958 9964
mp 9938 9953 9965
+ 9653 1
= 9967 9653
imp 9968 89
all 9969
imp 9970 89
+ 9864 1
= 9972 9864
imp 9973 89
all 9974
imp 9975 89
= 363 5
imp 9977 89
all 9978
imp 9979 89
+ 9864 5
= 9944 9981
imp 9982 89
all 9983
imp 9984 89
imp 9980 9985
imp 9976 9986
+ 9885 1
= 9988 9885
imp 9989 89
all 9990
imp 9991 89
+ 9885 17
+ 9993 1
+ 9885 5
= 9994 9995
imp 9996 89
all 9997
imp 9998 89
imp 108 9999
imp 9992 10000
all 10001
+ 7860 1
= 10003 112
imp 10004 89
all 10005
imp 10006 89
+ 7860 17
+ 10008 1
= 10009 135
imp 10010 89
all 10011
imp 10012 89
imp 108 10013
imp 10007 10014
all 10015
all 10016
spec 144 1774 2967
spec 10017 1774 10018
spec 10002 232 10019
spec 9987 234 10020
spec 92 1774 2967
mp 9971 10021 10022
mp 1773 10023 2967
mp 9934 9966 10024
mp 9913 9928 10025
+ 5939 1
= 10027 9673
imp 10028 89
all 10029
imp 10030 89
= 9905 5939
imp 10032 89
all 10033
imp 10034 89
= 9919 9868
imp 10036 89
all 10037
imp 10038 89
+ 9868 1
= 10040 5
imp 10041 89
all 10042
imp 10043 89
imp 10044 9923
imp 10039 10045
+ 9885 707
+ 10047 1
= 10048 17
imp 10049 89
all 10050
imp 10051 89
= 10048 5
imp 10053 89
all 10054
imp 10055 89
imp 108 10056
imp 10052 10057
all 10058
spec 125 9926 2967
spec 10059 1777 10060
spec 10046 1778 10061
* 252 168
+ 10063 1
= 10064 5939
imp 10065 89
all 10066
imp 10067 89
= 9905 10063
imp 10069 89
all 10070
imp 10071 89
* 437 232
= 9919 10073
imp 10074 89
all 10075
imp 10076 89
+ 10073 1
= 10078 5
imp 10079 89
all 10080
imp 10081 89
imp 10082 9923
imp 10077 10083
* 234 6
spec 10059 10085 10060
spec 10084 1777 10086
= 9926 10085
= 9904 1
imp 10089 9923
spec 110 9926 2967
spec 10090 10085 10091
= 1 10063
mulS 234 5
law 10094
refl 10085
law 10096
subst 10093 10085 9926 10095 10097
mp 10088 10092 10098
mp 10072 10087 10099
= 363 252
imp 10101 89
all 10102
imp 10103 89
= 3016 437
imp 10105 89
all 10106
imp 10107 89
= 10078 438
imp 10109 89
all 10110
imp 10111 89
imp 7445 10112
imp 10108 10113
= 708 707
imp 10115 89
all 10116
imp 10117 89
* 707 17
+ 10119 1
= 10120 2137
imp 10121 89
all 10122
imp 10123 89
imp 108 10124
imp 10118 10125
all 10126
= 3058 112
imp 10128 89
all 10129
imp 10130 89
* 2050 17
+ 10132 1
= 10133 148
imp 10134 89
all 10135
imp 10136 89
imp 108 10137
imp 10131 10138
all 10139
all 10140
spec 157 234 2967
spec 10141 234 10142
spec 10127 6 10143
spec 10114 1 10144
spec 92 234 2967
mp 10104 10145 10146
mp 186 10147 2967
mp 10068 10100 10148
mp 10035 10062 10149
= 1778 1778
spec 10029 17 2967
mp 10151 10152 9787
intro 10153
mp 10031 10150 10154
mp 9909 10026 10155
mp 9863 9903 10156
= 1778 1775
= 9673 1
imp 10159 9878
spec 110 1778 2967
spec 10160 1775 10161
= 1 9654
refl 1775
law 10164
subst 10163 1775 251 2967 10165
subst 10159 251 1775 10166 2967
mp 10158 10162 10167
mp 9859 10157 10168
mp 9853 9854 10169
intro 10170
imp 204 89
spec 1768 1 2967
spec 1767 5 10173
mp 10172 10174 2967
mp 186 10171 10175
intro 10176
dne 10177
intro 10178
intro 10179
intro 10180
gen 10181
gen 10182
gen 10183
gen 10184
gen 10185
gen 10186
mp 1788 9847 10187
intro 10188
imp 3453 89
spec 210 1 2967
spec 209 5 10191
imp 1515 1507
spec 206 5 2967
spec 10193 1 10194
mp 200 10195 2967
mp 204 10192 10196
imp 7678 121
spec 110 5 2967
spec 10198 1 10199
subst 3453 1 5 2967 5797
mp 104 10200 10201
mp 108 2967 10202
intro 10203
mp 10190 10197 10204
intro 10205
gen 10206
gen 10207
mp 1769 10189 10208
intro 10209
+ 5 331
= 10211 127
spec 9028 331 2967
* 5 258
+ 17 10214
= 10215 1
= 25 42
spec 15 5 2967
spec 10217 331 10218
subst 10216 332 127 9610 10219
mp 10212 10213 10220
intro 10221
mp 9030 2967 10222
intro 10223
gen 10224
mp 335 9602 10225
intro 10226
dne 10227
intro 10228
gen 10229
gen 10230
gen 10231
gen 10232
mp 1766 10210 10233
intro 10234
= 7 127
imp 10236 89
all 10237
imp 10238 89
* 6 251
s 10240
* 10241 1
* 8866 17
s 10243
= 10242 10244
imp 10245 89
all 10246
imp 10247 89
imp 10239 10248
all 10249
imp 10250 89
all 10251
imp 204 1594
imp 1472 10253
all 10254
* 6 436
s 10256
* 10257 1
* 7460 17
s 10259
= 10258 10260
imp 10261 89
all 10262
imp 10263 89
imp 1649 10264
all 10265
imp 10266 89
all 10267
imp 10268 89
imp 10255 10269
imp 1586 10270
spec 1666 17 2967
spec 10271 5 10272
mp 1704 10273 2967
mp 1711 10274 2967
+ 8871 112
= 5 10276
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
imp 9465 10281
imp 10282 89
imp 1903 8505
imp 1888 10284
all 10285
all 10286
imp 10287 89
imp 10283 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
s 9604
* 257 251
+ 10295 17
* 10294 10296
+ 251 10297
= 10298 264
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
imp 262 10303
imp 10304 89
* 8901 112
s 10306
* 8900 564
+ 10308 127
* 10307 10309
+ 564 10310
= 10311 1730
imp 10312 89
all 10313
imp 10314 89
imp 10315 89
imp 1728 10316
imp 10317 89
imp 1737 10318
imp 1722 10319
all 10320
all 10321
imp 10322 89
imp 10305 10323
imp 10324 89
s 1544
* 325 127
+ 10327 5
* 10326 10328
+ 127 10329
spec 10291 10330 2967
= 25 257
imp 10332 89
all 10333
imp 10334 89
imp 121 7687
spec 175 5 2967
spec 10336 325 10337
= 128 257
imp 10339 89
all 10340
imp 10341 89
= 25 127
imp 10343 89
all 10344
imp 10345 89
= 113 251
imp 10347 89
all 10348
imp 10349 89
imp 8295 121
imp 10350 10351
= 128 17
imp 10353 89
all 10354
imp 10355 89
imp 108 1841
imp 10356 10357
all 10358
spec 125 5 2967
spec 10359 112 10360
spec 10352 325 10361
mp 10346 10362 2967
+ 7343 1
= 10364 257
imp 10365 89
all 10366
imp 10367 89
= 128 7343
imp 10369 89
all 10370
imp 10371 89
= 297 985
imp 10373 89
all 10374
imp 10375 89
+ 985 1
= 10377 5
imp 10378 89
all 10379
imp 10380 89
imp 10381 8295
imp 10376 10382
= 714 17
imp 10384 89
all 10385
imp 10386 89
imp 108 8306
imp 10387 10388
all 10389
spec 125 112 2967
spec 10390 1030 10391
spec 10383 325 10392
= 112 1030
imp 9258 8295
spec 110 112 2967
spec 10395 1030 10396
= 1 7343
spec 56 112 2967
refl 1030
law 10400
subst 10398 1030 112 10399 10401
mp 10394 10397 10402
mp 10372 10393 10403
= 216 232
imp 10405 89
all 10406
imp 10407 89
= 216 234
imp 10409 89
all 10410
imp 10411 89
= 10377 1774
imp 10413 89
all 10414
imp 10415 89
imp 8295 10416
imp 10412 10417
= 216 252
imp 10419 89
all 10420
imp 10421 89
+ 7358 1
= 10423 5939
imp 10424 89
all 10425
imp 10426 89
imp 108 10427
imp 10422 10428
all 10429
= 10423 148
imp 10431 89
all 10432
imp 10433 89
imp 108 10434
imp 1704 10435
all 10436
all 10437
spec 157 51 2967
spec 10438 168 10439
spec 10430 112 10440
spec 10418 112 10441
spec 1463 17 2967
mp 10408 10442 10443
spec 92 112 2967
mp 6076 10444 10445
mp 10368 10404 10446
mp 10342 10363 10447
mp 10335 10338 10448
mp 262 2967 10449
* 1 10328
+ 10451 127
* 10452 326
+ 10453 5
= 10330 10454
spec 10300 10452 2967
s 1681
* 10457 10296
+ 251 10458
* 1 10296
+ 10460 251
* 10461 258
+ 10462 17
= 10459 10463
s 9466
* 8865 436
+ 10466 5
* 10465 10467
+ 436 10468
* 1 10467
+ 10470 436
* 10471 8866
+ 10472 5
= 10469 10473
all 10474
s 9489
* 8900 17
+ 10477 5
* 10476 10478
+ 17 10479
* 1 10478
+ 10481 17
* 10482 8901
+ 10483 5
= 10480 10484
all 10485
all 10486
spec 1679 325 2967
spec 10487 127 10488
spec 10475 5 10489
spec 10464 1 10490
mp 10455 10456 10491
intro 10492
mp 10302 10450 10493
intro 10494
mp 10305 2967 10495
= 9544 10310
imp 10497 89
all 10498
imp 10499 89
* 8023 1
= 10501 5
imp 10502 89
all 10503
imp 10504 89
+ 302 5
= 10506 8060
imp 10507 89
all 10508
imp 10509 89
imp 10510 89
imp 8059 10511
imp 10512 89
imp 10505 10513
imp 8067 10514
+ 10466 112
* 10244 10516
= 169 8069
imp 10518 89
all 10519
imp 10520 89
+ 8074 17
= 697 10522
imp 10523 89
all 10524
imp 10525 89
imp 10526 89
imp 10521 10527
imp 10528 89
* 8069 1
= 10530 5
imp 10531 89
all 10532
imp 10533 89
+ 697 5
= 10535 10522
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
imp 10521 10540
imp 10541 89
imp 10534 10542
imp 10529 10543
all 10544
= 169 8637
imp 10546 89
all 10547
imp 10548 89
+ 8642 17
= 289 10550
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
imp 10549 10555
imp 10556 89
* 8637 1
= 10558 5
imp 10559 89
all 10560
imp 10561 89
+ 289 5
= 10563 10550
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
imp 10549 10568
imp 10569 89
imp 10562 10570
imp 10557 10571
all 10572
all 10573
= 272 264
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
imp 262 10579
imp 10580 89
+ 272 5
= 10582 264
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
imp 262 10587
imp 10588 89
imp 1685 10589
imp 10581 10590
all 10591
all 10592
all 10593
spec 1699 436 2967
spec 10594 251 10595
spec 10574 5 10596
spec 10545 1 10597
spec 10515 10517 10598
mp 1737 10599 2967
= 9544 10307
imp 10601 89
all 10602
imp 10603 89
* 437 564
s 10605
* 10606 127
s 10607
= 10501 10608
imp 10609 89
all 10610
imp 10611 89
* 10608 5
= 10501 10613
imp 10614 89
all 10615
imp 10616 89
imp 10612 10617
= 10530 17
imp 10619 89
all 10620
imp 10621 89
= 10530 69
imp 10623 89
all 10624
imp 10625 89
imp 10622 10626
all 10627
spec 1492 10241 2967
spec 10628 10244 10629
spec 10618 10516 10630
= 7 436
imp 10632 89
all 10633
imp 10634 89
* 6 564
s 10636
* 10637 1
= 10638 10608
imp 10639 89
all 10640
imp 10641 89
imp 10635 10642
spec 10643 5 2967
mp 1722 10644 2967
mp 10604 10631 10645
mp 10500 10600 10646
intro 10647
intro 10648
gen 10649
gen 10650
mp 10322 10496 10651
intro 10652
mp 10325 10331 10653
intro 10654
mp 10293 2967 10655
intro 10656
gen 10657
mp 10252 10275 10658
intro 10659
dne 10660
intro 10661
intro 10662
intro 10663
gen 10664
gen 10665
gen 10666
gen 10667
mp 1761 10235 10668
intro 10669
mp 262 2967 2967
intro 10671
intro 10672
mp 270 2967 10673
intro 10674
dne 10675
mp 262 2967 10676
mp 268 2967 2967
intro 10678
intro 10679
mp 270 2967 10680
intro 10681
dne 10682
+ 436 17
= 10684 10276
imp 10685 89
all 10686
imp 10687 89
= 9466 17
imp 10689 89
all 10690
+ 8906 127
= 1089 10692
imp 10693 89
all 10694
imp 10695 89
* 8 8866
+ 10697 112
= 10684 10698
spec 10694 8 2967
* 18 8901
+ 10701 127
= 8559 10702
* 5 8866
+ 10704 112
= 1 564
refl 436
law 10707
subst 10706 436 10705 2967 10708
* 17 8901
+ 10710 127
+ 10711 1
= 10712 10702
= 1 112
* 8901 5
= 1 10715
refl 9466
law 10717
subst 10716 9466 17 2967 10718
refl 17
law 10720
subst 10714 17 9466 10719 10721
+ 10711 10715
= 10723 1
* 127 251
* 1 10725
* 1 251
* 5 10725
* 5 251
+ 10729 112
+ 10728 10730
+ 5 10731
+ 10727 10732
+ 10726 10733
+ 1 10734
= 1 10702
= 10702 1
+ 10728 10729
+ 5 10738
+ 10727 10739
+ 10726 10740
+ 1 10741
+ 10742 112
* 251 436
* 5 10744
* 5 436
* 17 10744
* 17 436
+ 10747 10748
+ 17 10749
+ 10746 10750
+ 10745 10751
+ 5 10752
+ 10753 127
= 10754 1
+ 10741 112
+ 1 10756
+ 10752 127
+ 5 10758
= 10759 8
= 10758 1
+ 10740 112
+ 10726 10762
+ 10751 127
+ 10745 10764
+ 10745 1
= 10765 10766
= 10764 1
+ 10739 112
+ 10727 10769
+ 10750 127
+ 10746 10771
+ 10746 1
= 10772 10773
= 10771 1
+ 10738 112
+ 5 10776
+ 10749 127
+ 17 10778
= 10779 25
+ 10749 1
+ 10748 1
+ 10747 10782
= 10781 10783
* 436 564
* 112 10785
+ 10786 5
+ 10787 1
+ 10786 8
= 10788 10789
all 10790
spec 23 10728 2967
spec 10791 10729 10792
spec 10784 112 10793
refl 10777
law 10795
subst 10780 10776 10731 10794 10796
+ 10750 1
+ 17 10781
= 10798 10799
+ 112 8
= 159 10801
all 10802
spec 23 5 2967
spec 10803 10738 10804
spec 10800 112 10805
subst 10775 10777 10732 10797 10806
refl 10770
law 10808
subst 10774 10769 10732 10807 10809
+ 10751 1
+ 10746 10798
= 10811 10812
* 17 564
+ 10814 5
+ 10815 1
+ 10814 8
= 10816 10817
all 10818
spec 23 10727 2967
spec 10819 10739 10820
spec 10813 112 10821
subst 10768 10770 10733 10810 10822
refl 10763
law 10824
subst 10767 10762 10733 10823 10825
+ 10752 1
+ 10745 10811
= 10827 10828
* 17 10785
+ 10830 5
+ 10831 1
+ 10830 8
= 10832 10833
all 10834
spec 23 10726 2967
spec 10835 10740 10836
spec 10829 112 10837
subst 10761 10763 10734 10826 10838
refl 10757
law 10840
subst 10760 10756 10734 10839 10841
+ 10753 1
+ 5 10827
= 10843 10844
spec 23 1 2967
spec 22 10741 10846
spec 10845 112 10847
subst 10755 10757 10735 10842 10848
= 10702 9641
= 10701 1
+ 10725 251
+ 51 10852
* 13 10853
+ 5 17
+ 10744 436
+ 51 10856
* 10855 10857
= 10858 1
+ 10726 10727
+ 1 10860
+ 10861 10739
+ 10745 10746
+ 5 10863
+ 10864 10750
= 10865 1
+ 10860 10739
+ 1 10867
+ 10863 10750
+ 5 10869
= 10870 8
+ 10863 1
+ 10745 10773
= 10872 10873
spec 10835 10727 10836
spec 10874 10739 10875
refl 10868
law 10877
subst 10871 10867 10741 10876 10878
+ 10864 1
+ 5 10872
= 10880 10881
spec 22 10860 10846
spec 10882 10739 10883
subst 10866 10868 10742 10879 10884
* 1 10853
* 5 10853
+ 10886 10887
* 5 10857
* 17 10857
+ 10889 10890
= 10891 1
+ 10861 10887
+ 10864 10890
= 10894 10880
= 10890 1
* 5 10852
+ 6376 10897
* 17 51
* 17 10856
+ 10899 10900
= 10901 1
+ 5 10897
+ 17 10900
= 10904 25
+ 10744 1
* 17 10906
+ 10747 70
= 10907 10908
* 112 8
+ 148 1481
= 10910 10911
all 10912
spec 74 5 2967
spec 10913 10725 10914
spec 10909 251 10915
refl 10903
law 10917
subst 10905 10897 10738 10916 10918
+ 1 10900
= 10901 10920
spec 53 5 2967
refl 10898
law 10923
subst 10921 6376 5 10922 10924
subst 10902 10903 10739 10919 10925
* 17 216
+ 10899 70
= 10927 10928
spec 10913 51 10914
spec 10929 10852 10930
subst 10896 10898 10739 10926 10931
refl 10893
law 10933
subst 10895 10887 10739 10932 10934
+ 1 10890
= 10891 10936
= 10889 1
* 1 10852
+ 52 10939
* 5 10856
+ 6376 10941
= 10942 1
+ 1 10939
+ 5 10941
= 10945 8
* 5 10906
+ 10745 59
= 10947 10948
spec 74 1 2967
spec 73 10725 10950
spec 10949 251 10951
refl 10944
law 10953
subst 10946 10939 10860 10952 10954
+ 1 10941
= 10942 10956
refl 10940
law 10958
subst 10957 52 1 6379 10959
subst 10943 10944 10861 10955 10960
* 5 216
+ 6376 59
= 10962 10963
spec 73 51 10950
spec 10964 10852 10965
subst 10938 10940 10861 10961 10966
refl 10888
law 10968
subst 10937 10886 10861 10967 10969
subst 10892 10893 10862 10935 10970
* 10855 1
+ 59 70
= 10972 10973
spec 80 1 2967
spec 79 5 10975
spec 10974 10853 10976
subst 10859 10888 10862 10971 10977
subst 10859 10862 10742 10885 10978
* 13 8866
* 10855 8901
= 10981 10972
= 8901 1
+ 10852 51
+ 10856 51
= 10985 1
+ 51 251
+ 10725 10987
+ 10744 216
+ 51 10906
= 10989 10990
+ 10785 8
+ 10785 1
+ 5 10993
= 10992 10994
all 10995
spec 34 10725 2967
spec 10996 51 10997
spec 10991 251 10998
+ 251 51
+ 10725 11000
+ 436 51
+ 10744 11002
= 11003 10906
+ 1 436
= 714 11005
spec 15 251 2967
spec 11006 51 11007
refl 11001
law 11009
subst 11004 11000 10987 11008 11010
+ 10856 1
+ 10744 714
= 11012 11013
+ 10785 5
+ 11015 1
= 11016 10992
all 11017
spec 23 10725 2967
spec 11018 251 11019
spec 11014 51 11020
subst 10986 11001 10988 11011 11021
subst 10986 10988 10853 10999 11022
s 10852
= 1 10985
+ 10852 0
s 11026
+ 10856 0
s 11028
= 11029 193
add0 10852
law 11031
refl 11027
law 11033
subst 11030 11026 10852 11032 11034
addS 10852 0
law 11036
subst 10986 11027 11024 11035 11037
refl 10984
law 11039
subst 11025 10984 11024 11038 11040
= 8901 193
= 8900 1
* 5024 251
* 10987 436
= 11045 1
+ 251 10725
spec 11006 10725 11007
+ 985 10725
+ 2983 10744
+ 1 10744
= 11050 11051
spec 56 251 2967
refl 11049
law 11054
subst 11052 985 251 11053 11055
* 10987 1
* 251 1
+ 55 11058
= 11057 11059
* 3797 1
+ 55 59
= 11061 11062
all 11063
spec 80 51 2967
spec 11064 127 11065
spec 11060 251 11066
subst 11046 11049 11047 11056 11067
subst 11046 11047 10852 11048 11068
* 1 436
= 8900 11070
= 252 1
+ 127 51
= 297 9645
spec 15 127 2967
spec 11074 51 11075
= 1 11000
= 11000 1
s 6108
+ 251 0
s 11080
= 11081 193
add0 127
law 11083
refl 11079
law 11085
subst 11082 6108 127 11084 11086
addS 127 0
law 11088
subst 11078 11079 234 11087 11089
refl 11073
law 11091
subst 11077 11073 234 11090 11092
subst 11072 11073 5024 11076 11093
refl 8865
law 11095
subst 11071 234 5024 11094 11096
subst 11043 11044 10852 11069 11097
refl 8866
law 11099
subst 11042 8865 10852 11098 11100
subst 10983 11024 10984 11041 11101
subst 10983 10984 10853 11023 11102
refl 10980
law 11104
subst 10982 8866 10853 11103 11105
= 10701 8906
spec 10217 1 10218
refl 10697
law 11109
subst 11107 8 13 11108 11110
subst 10851 10980 10854 11106 11111
subst 10851 10854 10742 10979 11112
refl 10698
law 11114
subst 10850 10697 10742 11113 11115
subst 10737 10743 10735 10849 11116
subst 10736 10698 10735 11117 11115
+ 10732 10861
+ 10748 127
+ 10747 11120
+ 17 11121
+ 11122 10864
= 11123 1
+ 10727 10731
+ 10726 11125
+ 1 11126
+ 5 11127
+ 10746 11121
+ 10745 11129
+ 5 11130
+ 17 11131
= 11132 1
+ 5 11126
+ 1 11134
+ 17 11130
+ 5 11136
= 11137 8
= 11136 1
+ 5 11125
+ 10726 11140
+ 17 11129
+ 10745 11142
= 11143 10766
+ 17 10773
+ 10746 25
= 11145 11146
+ 5 113
= 10801 11148
all 11149
spec 34 5 2967
spec 11150 10727 11151
spec 11147 10731 11152
refl 11141
law 11154
subst 11144 11140 10733 11153 11155
+ 17 10766
+ 10745 25
= 11157 11158
spec 11150 10726 11151
spec 11159 11125 11160
subst 11139 11141 10734 11156 11161
refl 11135
law 11163
subst 11138 11134 10734 11162 11164
spec 11150 1 11151
spec 32 11126 11166
subst 11133 11135 10735 11165 11167
+ 10731 10861
+ 5 11169
+ 11121 10864
+ 17 11171
= 11172 25
= 11171 1
+ 10727 10730
+ 10726 11175
+ 1 11176
+ 10728 11177
+ 10746 11120
+ 10745 11179
+ 5 11180
+ 10747 11181
= 11182 1
+ 10728 11176
+ 1 11184
+ 10747 11180
+ 5 11186
= 11187 8
= 11186 1
+ 10728 11175
+ 10726 11190
+ 10747 11179
+ 10745 11192
= 11193 10766
+ 10747 10773
+ 10747 1
+ 10746 11196
= 11195 11197
+ 10786 1
+ 5 11199
= 10789 11200
all 11201
spec 34 10728 2967
spec 11202 10727 11203
spec 11198 10730 11204
refl 11191
law 11206
subst 11194 11190 11125 11205 11207
+ 10747 10766
+ 10745 11196
= 11209 11210
spec 11202 10726 11203
spec 11211 11175 11212
subst 11189 11191 11126 11208 11213
refl 11185
law 11215
subst 11188 11184 11126 11214 11216
+ 10747 8
+ 5 11196
= 11218 11219
spec 11202 1 11203
spec 11220 11176 11221
subst 11183 11185 11127 11217 11222
+ 10730 10861
+ 10728 11224
+ 11120 10864
+ 10747 11226
= 11227 11196
= 11226 1
+ 10727 112
+ 10726 11230
+ 1 11231
+ 10729 11232
+ 10746 127
+ 10745 11234
+ 5 11235
+ 10748 11236
= 11237 1
+ 10729 11231
+ 1 11239
+ 10748 11235
+ 5 11241
= 11242 8
= 11241 1
+ 10729 11230
+ 10726 11245
+ 10748 11234
+ 10745 11247
= 11248 10766
+ 10748 10773
+ 10746 10782
= 11250 11251
* 112 564
+ 11253 8
+ 11253 1
+ 5 11255
= 11254 11256
all 11257
spec 34 10729 2967
spec 11258 10727 11259
spec 11252 112 11260
refl 11246
law 11262
subst 11249 11245 11175 11261 11263
+ 10748 10766
+ 10745 10782
= 11265 11266
spec 11258 10726 11259
spec 11267 11230 11268
subst 11244 11246 11176 11264 11269
refl 11240
law 11271
subst 11243 11239 11176 11270 11272
+ 10748 8
+ 5 10782
= 11274 11275
spec 11258 1 11259
spec 11276 11231 11277
subst 11238 11240 11177 11273 11278
+ 112 10861
+ 10729 11280
+ 127 10864
+ 10748 11282
= 11283 10782
= 11282 1
+ 112 10860
+ 1 11286
+ 127 10863
+ 5 11288
= 11289 8
= 11288 1
+ 112 10727
+ 10726 11292
+ 127 10746
+ 10745 11294
= 11295 10766
= 128 9641
spec 15 112 2967
spec 11297 10727 11298
refl 11293
law 11300
subst 11296 11292 11230 11299 11301
+ 127 10766
+ 10745 128
= 11303 11304
+ 251 8
+ 5 297
= 11306 11307
all 11308
spec 34 112 2967
spec 11309 10726 11310
spec 11305 10727 11311
subst 11291 11293 11231 11302 11312
refl 11287
law 11314
subst 11290 11286 11231 11313 11315
+ 127 8
+ 5 128
= 11317 11318
spec 11309 1 11310
spec 11319 10860 11320
subst 11285 11287 11232 11316 11321
refl 11281
law 11323
subst 11284 11280 11232 11322 11324
+ 11120 1
+ 10748 128
= 11326 11327
+ 11253 5
+ 11329 1
= 11330 11254
all 11331
spec 23 10729 2967
spec 11332 112 11333
spec 11328 10861 11334
subst 11229 11281 11233 11325 11335
subst 11229 11233 11177 11279 11336
refl 11225
law 11338
subst 11228 11224 11177 11337 11339
+ 11121 1
+ 10747 11326
= 11341 11342
spec 10791 10730 10792
spec 11343 10861 11344
subst 11174 11225 11178 11340 11345
subst 11174 11178 11127 11223 11346
refl 11170
law 11348
subst 11173 11169 11127 11347 11349
+ 11122 1
+ 17 11341
= 11351 11352
spec 10803 10731 10804
spec 11353 10861 11354
subst 11124 11170 11128 11350 11355
subst 11124 11128 10735 11168 11356
+ 10732 9466
+ 11122 10715
= 11359 11351
= 10715 1
* 10853 1
* 10857 5
= 11363 1
* 10852 1
+ 55 11365
* 10856 5
+ 217 11367
= 11368 1
+ 1 11365
+ 5 11367
= 11371 8
= 11367 1
* 10725 1
+ 11374 11058
* 10744 5
* 436 5
+ 11376 11377
= 11378 1
+ 10726 11058
+ 10745 11377
= 11381 10766
* 436 1
= 11383 11070
spec 66 251 2967
spec 11384 1 11385
refl 11380
law 11387
subst 11382 11058 10727 11386 11388
+ 1 11377
= 11378 11390
= 11376 1
* 127 10727
* 251 10746
= 11394 1
* 3529 251
* 10729 1
* 5 11058
= 11397 11398
spec 86 1 2967
spec 85 127 11400
spec 11399 251 11401
* 127 1
* 11403 251
* 251 5
* 11405 436
= 11406 11070
= 11058 10727
spec 66 127 2967
spec 11408 1 11409
refl 11404
law 11411
subst 11407 11403 3529 11410 11412
= 1 11406
* 11405 1
* 251 59
= 11415 11416
* 11377 1
* 436 59
= 11418 11419
all 11420
spec 86 127 2967
spec 11421 1 11422
spec 11417 251 11423
subst 11414 11404 11393 11424 11412
subst 11395 11404 11396 11413 11425
subst 11395 11396 10726 11402 11426
* 127 11058
* 251 11377
= 11429 11058
refl 11428
law 11431
subst 11430 11058 10727 11386 11432
* 10744 1
* 251 11383
= 11434 11435
spec 11421 251 11422
spec 11436 1 11437
subst 11392 11428 11393 11433 11438
subst 11392 11393 10726 11427 11439
refl 11375
law 11441
subst 11391 11374 10726 11440 11442
subst 11379 11380 10860 11389 11443
* 10856 1
+ 11434 11383
= 11445 11446
* 11015 1
* 10785 1
+ 11449 59
= 11448 11450
all 11451
spec 80 10725 2967
spec 11452 251 11453
spec 11447 1 11454
subst 11373 11375 10860 11444 11455
refl 11370
law 11457
subst 11372 11365 10860 11456 11458
+ 1 11367
= 11368 11460
refl 11366
law 11462
subst 11461 55 1 6687 11463
subst 11369 11370 10861 11459 11464
* 10857 1
+ 55 11445
= 11466 11467
spec 11064 10852 11065
spec 11468 1 11469
subst 11364 11366 10861 11465 11470
= 10715 64
subst 11472 8866 10853 11103 10718
subst 11361 11362 10861 11471 11473
refl 11358
law 11475
subst 11360 9466 10861 11474 11476
+ 1 10715
= 10723 11478
= 10711 1
= 10711 9641
= 10710 1
= 10710 70
refl 10704
law 11484
subst 11483 8866 10853 11103 11485
subst 11482 10887 10739 10932 11486
refl 10705
law 11488
subst 11481 10704 10739 11487 11489
subst 11480 10769 10732 10807 11490
+ 10705 9466
refl 11492
law 11493
subst 11479 10705 10732 11491 11494
subst 10724 11358 11119 11477 11495
subst 10724 11119 10735 11357 11496
subst 10724 10735 10698 11118 11497
subst 10713 9466 17 10722 11498
subst 10703 10705 436 10709 11499
mp 10699 10700 11500
intro 11501
mp 10696 2967 11502
intro 11503
gen 11504
mp 10691 2967 11505
intro 11506
dne 11507
mp 10688 2967 11508
intro 11509
gen 11510
mp 267 10683 11511
intro 11512
dne 11513
mp 1690 10677 11514
intro 11515
intro 11516
intro 11517
gen 11518
gen 11519
gen 11520
gen 11521
gen 11522
mp 1700 10670 11523
intro 11524
* 127 112
+ 11526 17
* 1871 11527
+ 112 11528
= 11529 1
* 5 112
* 1 11531
* 17 112
* 1 11533
* 112 112
* 17 11535
* 1 11536
+ 17 11533
+ 5 11538
+ 11537 11539
+ 11534 11540
+ 11532 11541
+ 64 11542
* 5 11527
+ 11544 112
* 11545 234
+ 11546 17
= 1 11547
= 11547 1
+ 11537 11538
+ 11534 11550
+ 11532 11551
+ 64 11552
+ 11553 5
* 5 17
* 17 127
* 5 11556
* 112 127
* 5 11558
* 127 127
* 112 11560
* 5 11561
+ 112 11558
+ 11562 11563
+ 11559 11564
+ 11557 11565
+ 11555 11566
+ 11567 17
= 11568 1
+ 11552 5
+ 64 11570
+ 11566 17
+ 11555 11572
+ 11555 1
= 11573 11574
= 11572 1
+ 11551 5
+ 11532 11577
+ 11565 17
+ 11557 11579
+ 11557 1
= 11580 11581
= 11579 1
+ 11550 5
+ 11534 11584
+ 11564 17
+ 11559 11586
+ 11559 1
= 11587 11588
= 11586 1
+ 11538 5
+ 11537 11591
+ 11563 17
+ 11562 11593
+ 11562 1
= 11594 11595
= 11593 1
+ 5 11533
+ 17 11598
+ 112 25
+ 17 113
= 11600 11601
all 11319
spec 34 17 2967
spec 11603 5 11604
spec 11602 11533 11605
+ 11533 5
+ 17 11607
+ 11558 17
+ 112 11609
= 11610 113
+ 11558 1
+ 1 11558
= 11612 11613
spec 15 11533 2967
spec 11614 5 11615
refl 11608
law 11617
subst 11611 11607 11598 11616 11618
+ 11563 1
+ 112 11612
= 11620 11621
+ 8375 1
= 11623 11317
all 11624
spec 23 17 2967
spec 11625 11533 11626
spec 11622 5 11627
subst 11597 11608 11599 11619 11628
subst 11597 11599 11539 11606 11629
refl 11592
law 11631
subst 11596 11591 11539 11630 11632
+ 11564 1
+ 11562 11620
= 11634 11635
* 251 251
* 127 11637
* 17 11638
+ 11639 5
+ 11640 1
+ 11639 8
= 11641 11642
all 11643
spec 23 11537 2967
spec 11644 11538 11645
spec 11636 5 11646
subst 11590 11592 11540 11633 11647
refl 11585
law 11649
subst 11589 11584 11540 11648 11650
+ 11565 1
+ 11559 11634
= 11652 11653
* 17 10725
+ 11655 5
+ 11656 1
+ 11655 8
= 11657 11658
all 11659
spec 23 11534 2967
spec 11660 11550 11661
spec 11654 5 11662
subst 11583 11585 11541 11651 11663
refl 11578
law 11665
subst 11582 11577 11541 11664 11666
+ 11566 1
+ 11557 11652
= 11668 11669
* 112 251
* 17 11671
+ 11672 5
+ 11673 1
+ 11672 8
= 11674 11675
all 11676
spec 23 11532 2967
spec 11677 11551 11678
spec 11670 5 11679
subst 11576 11578 11542 11667 11680
refl 11571
law 11682
subst 11575 11570 11542 11681 11683
+ 11567 1
+ 11555 11668
= 11685 11686
+ 11607 1
+ 11533 8
= 11688 11689
all 11690
spec 23 64 2967
spec 11691 11552 11692
spec 11687 5 11693
subst 11569 11571 11543 11684 11694
= 11547 42
= 11546 1
+ 11534 17
+ 64 11698
* 11699 4609
+ 11559 112
+ 11555 11701
* 11702 5024
= 11703 1
+ 64 11532
+ 11705 11551
+ 11555 11557
+ 11707 1
+ 11555 11581
= 11708 11709
spec 11691 11532 11692
spec 11710 11551 11711
* 64 4609
* 11698 4609
+ 11713 11714
* 11555 5024
* 11701 5024
+ 11716 11717
= 11718 1
+ 11705 11714
+ 11707 11717
= 11721 11708
= 11717 1
+ 11534 11537
+ 11724 11538
+ 11559 11562
+ 11726 1
+ 11559 11595
= 11727 11728
spec 11660 11537 11661
spec 11729 11538 11730
* 11534 4609
* 17 4609
+ 11732 11733
* 11559 5024
* 112 5024
+ 11735 11736
= 11737 1
+ 11724 11733
+ 11726 11736
= 11740 11727
= 11736 1
+ 10899 11533
* 112 51
+ 11744 11558
= 11745 11613
spec 53 17 2967
refl 11743
law 11748
subst 11746 10899 17 11747 11749
* 112 216
+ 11744 1481
= 11751 11752
* 127 8
* 127 5
+ 11755 11403
= 11754 11756
all 11757
spec 74 17 2967
spec 11758 51 11759
spec 11753 112 11760
subst 11742 11743 11538 11750 11761
refl 11739
law 11763
subst 11741 11733 11538 11762 11764
+ 1 11736
= 11737 11766
= 11735 1
* 11534 51
* 11534 112
+ 11769 11770
* 11559 51
* 11559 127
+ 11772 11773
= 11774 1
+ 11534 11770
+ 11559 11773
= 11777 11588
= 11773 1
* 11533 112
* 1 11780
* 11558 127
* 5 11782
= 11783 59
* 11558 1
* 112 11403
= 11785 11786
* 11755 1
* 127 59
= 11788 11789
all 11790
spec 86 17 2967
spec 11791 112 11792
spec 11787 112 11793
refl 11781
law 11795
subst 11784 11780 11536 11794 11796
* 11559 1
* 5 11785
= 11798 11799
spec 85 11533 11400
spec 11800 112 11801
subst 11779 11781 11537 11797 11802
refl 11776
law 11804
subst 11778 11770 11537 11803 11805
+ 1 11773
= 11774 11807
spec 53 11534 2967
refl 11771
law 11810
subst 11808 11769 11534 11809 11811
subst 11775 11776 11724 11806 11812
* 11559 216
+ 11772 11798
= 11814 11815
* 11655 8
* 11655 5
* 11655 1
+ 11818 11819
= 11817 11820
all 11821
spec 74 11534 2967
spec 11822 51 11823
spec 11816 112 11824
subst 11768 11771 11724 11813 11825
refl 11734
law 11827
subst 11767 11732 11724 11826 11828
subst 11738 11739 11725 11765 11829
* 11701 1
+ 11798 1481
= 11831 11832
* 11656 1
+ 11819 59
= 11834 11835
all 11836
spec 80 11534 2967
spec 11837 17 11838
spec 11833 4609 11839
subst 11723 11734 11725 11830 11840
subst 11723 11725 11551 11731 11841
refl 11720
law 11843
subst 11722 11714 11551 11842 11844
+ 1 11717
= 11718 11846
= 11716 1
* 64 51
* 64 112
+ 11849 11850
* 11555 51
* 11555 127
+ 11852 11853
= 11854 1
+ 64 11850
+ 11555 11853
= 11857 11574
* 11555 1
* 5 70
= 11859 11860
spec 85 5 11400
spec 11861 112 11862
refl 11856
law 11864
subst 11858 11850 11532 11863 11865
+ 1 11853
= 11854 11867
spec 53 64 2967
refl 11851
law 11870
subst 11868 11849 64 11869 11871
subst 11855 11856 11705 11866 11872
* 11555 216
+ 11852 11859
= 11874 11875
* 11533 8
* 11533 5
* 11533 1
+ 11878 11879
= 11877 11880
all 11881
spec 74 64 2967
spec 11882 51 11883
spec 11876 112 11884
subst 11848 11851 11705 11873 11885
refl 11715
law 11887
subst 11847 11713 11705 11886 11888
subst 11719 11720 11706 11845 11889
* 11702 1
+ 11859 11831
= 11891 11892
* 11607 1
+ 11879 59
= 11894 11895
all 11896
spec 80 64 2967
spec 11897 11698 11898
spec 11893 4609 11899
subst 11704 11715 11706 11890 11900
subst 11704 11706 11553 11712 11901
* 11699 232
* 11702 234
= 11904 11891
= 234 1
+ 112 51
spec 11297 51 11298
= 1 11073
= 11073 1
s 6030
= 11079 193
add0 112
law 11913
refl 11911
law 11915
subst 11912 6030 112 11914 11916
addS 112 0
law 11918
subst 11910 11911 232 11917 11919
refl 11907
law 11921
subst 11909 11907 232 11920 11922
subst 11906 11907 4609 11908 11923
refl 11903
law 11925
subst 11905 232 4609 11924 11926
* 1 234
= 11546 11928
= 11545 1
+ 64 11534
+ 11931 17
+ 11555 11559
+ 11933 1
+ 11555 11588
= 11934 11935
spec 11691 11534 11692
spec 11936 17 11937
= 11545 8559
= 11544 1
* 1 11598
* 5 25
+ 11555 59
= 11942 11943
spec 73 5 10950
spec 11944 11533 11945
= 11544 59
= 11527 1
= 11527 42
= 11403 3529
spec 66 112 2967
spec 11950 17 11951
refl 1669
law 11953
subst 11949 1575 11533 11952 11954
subst 11948 11607 11598 11616 11955
refl 1672
law 11957
subst 11947 1669 11598 11956 11958
subst 11940 11941 11931 11946 11959
refl 1673
law 11961
subst 11939 1672 11931 11960 11962
subst 11930 11932 11699 11938 11963
refl 1674
law 11965
subst 11929 1673 11699 11964 11966
subst 11697 11903 11700 11927 11967
subst 11697 11700 11553 11902 11968
refl 1675
law 11970
subst 11696 1674 11553 11969 11971
subst 11549 11554 11543 11695 11972
subst 11548 1675 11543 11973 11971
+ 11537 11598
+ 11534 11975
+ 11532 11976
+ 64 11977
+ 17 11978
+ 17 11558
+ 11562 11980
+ 11559 11981
+ 11557 11982
+ 11555 11983
+ 112 11984
= 11985 1
+ 17 11977
+ 64 11987
+ 112 11983
+ 11555 11989
= 11990 11574
= 11989 1
+ 17 11976
+ 11532 11993
+ 112 11982
+ 11557 11995
= 11996 11581
= 11995 1
+ 17 11975
+ 11534 11999
+ 112 11981
+ 11559 12001
= 12002 11588
= 12001 1
+ 11537 11599
+ 112 11980
+ 11562 12006
= 12007 11595
refl 12005
law 12009
subst 12008 11599 11539 11606 12010
+ 112 11595
+ 11562 113
= 12012 12013
spec 11603 11537 11604
spec 12014 11598 12015
subst 12004 12005 11540 12011 12016
refl 12000
law 12018
subst 12003 11999 11540 12017 12019
+ 112 11588
+ 11559 113
= 12021 12022
spec 11603 11534 11604
spec 12023 11975 12024
subst 11998 12000 11541 12020 12025
refl 11994
law 12027
subst 11997 11993 11541 12026 12028
+ 112 11581
+ 11557 113
= 12030 12031
spec 11603 11532 11604
spec 12032 11976 12033
subst 11992 11994 11542 12029 12034
refl 11988
law 12036
subst 11991 11987 11542 12035 12037
+ 112 11574
+ 11555 113
= 12039 12040
spec 11603 64 11604
spec 12041 11977 12042
subst 11986 11988 11543 12038 12043
= 11529 113
= 11528 1
* 1 112
+ 1 12047
+ 51 12048
* 12049 11598
* 5 127
+ 5 12051
+ 51 12052
* 12053 11980
= 12054 1
+ 11532 11724
+ 64 12056
+ 11598 12057
+ 11557 11726
+ 11555 12059
+ 11980 12060
= 12061 1
+ 11537 11533
+ 11534 12063
+ 11532 12064
+ 64 12065
+ 5 12066
+ 11562 11558
+ 11559 12068
+ 11557 12069
+ 11555 12070
+ 17 12071
= 12072 1
+ 5 12065
+ 64 12074
+ 17 12070
+ 11555 12076
= 12077 11574
= 12076 1
+ 5 12064
+ 11532 12080
+ 17 12069
+ 11557 12082
= 12083 11581
= 12082 1
+ 5 12063
+ 11534 12086
+ 17 12068
+ 11559 12088
= 12089 11588
+ 17 11595
+ 11562 25
= 12091 12092
spec 11150 11537 11151
spec 12093 11533 12094
refl 12087
law 12096
subst 12090 12086 11975 12095 12097
+ 17 11588
+ 11559 25
= 12099 12100
spec 11150 11534 11151
spec 12101 12063 12102
subst 12085 12087 11976 12098 12103
refl 12081
law 12105
subst 12084 12080 11976 12104 12106
+ 17 11581
+ 11557 25
= 12108 12109
spec 11150 11532 11151
spec 12110 12064 12111
subst 12079 12081 11977 12107 12112
refl 12075
law 12114
subst 12078 12074 11977 12113 12115
+ 17 11574
+ 11555 25
= 12117 12118
spec 11150 64 11151
spec 12119 12065 12120
subst 12073 12075 11978 12116 12121
+ 11533 12057
+ 5 12123
+ 11558 12060
+ 17 12125
= 12126 25
= 12125 1
+ 11533 12056
+ 64 12129
+ 11558 12059
+ 11555 12131
= 12132 11574
= 12131 1
+ 11533 11724
+ 11532 12135
+ 11558 11726
+ 11557 12137
= 12138 11581
= 12137 1
+ 11533 11537
+ 11534 12141
+ 11558 11562
+ 11559 12143
= 12144 11588
spec 11614 11537 11615
refl 12142
law 12147
subst 12145 12141 12063 12146 12148
+ 11558 11588
+ 11559 11612
= 12150 12151
+ 10725 8
+ 10725 1
+ 5 12154
= 12153 12155
all 12156
spec 34 11533 2967
spec 12157 11534 12158
spec 12152 11537 12159
subst 12140 12142 12064 12149 12160
refl 12136
law 12162
subst 12139 12135 12064 12161 12163
+ 11558 11581
+ 11557 11612
= 12165 12166
spec 12157 11532 12158
spec 12167 11724 12168
subst 12134 12136 12065 12164 12169
refl 12130
law 12171
subst 12133 12129 12065 12170 12172
+ 11558 11574
+ 11555 11612
= 12174 12175
spec 12157 64 12158
spec 12176 12056 12177
subst 12128 12130 12066 12173 12178
refl 12124
law 12180
subst 12127 12123 12066 12179 12181
+ 11980 1
+ 17 11612
= 12183 12184
spec 10803 11533 10804
spec 12185 12057 12186
subst 12062 12124 12067 12182 12187
subst 12062 12067 11978 12122 12188
* 51 11598
* 12048 11598
+ 12190 12191
* 51 11980
* 12052 11980
+ 12193 12194
= 12195 1
+ 11598 12191
+ 11980 12194
= 12198 12183
= 12194 1
+ 11532 11537
+ 11931 12201
+ 11557 11562
+ 11933 12203
= 12204 1
+ 11534 12201
+ 64 12206
+ 11559 12203
+ 11555 12208
= 12209 11574
+ 11559 11581
+ 11557 11588
= 12211 12212
+ 11655 1
+ 5 12214
= 11658 12215
all 12216
spec 34 11534 2967
spec 12217 11532 12218
spec 12213 11537 12219
refl 12207
law 12221
subst 12210 12206 12056 12220 12222
spec 11936 12201 11937
subst 12205 12207 12057 12223 12224
* 12047 11598
+ 11941 12226
* 5 11980
* 12051 11980
+ 12228 12229
= 12230 1
+ 11931 12226
+ 11933 12229
= 12233 11934
= 12229 1
* 12047 5
* 12047 11533
+ 12236 12237
* 12051 17
* 12051 11558
+ 12239 12240
= 12241 1
+ 11532 12237
+ 11557 12240
= 12244 11581
= 12240 1
* 112 11533
* 1 12247
* 127 11558
* 5 12249
= 12250 59
= 12249 1
* 1575 112
* 11526 127
= 12254 3529
refl 12253
law 12256
subst 12255 1575 11533 11952 12257
= 1 12254
* 11526 1
* 127 1481
= 12260 12261
all 11417
spec 86 112 2967
spec 12263 17 12264
spec 12262 112 12265
subst 12259 12253 12247 12266 12257
subst 12252 12253 11780 12258 12267
subst 12252 11780 11536 11794 12268
refl 12248
law 12270
subst 12251 12247 11536 12269 12271
* 12051 1
* 5 11403
= 12273 12274
spec 85 112 11400
spec 12275 11533 12276
subst 12246 12248 11537 12272 12277
refl 12243
law 12279
subst 12245 12237 11537 12278 12280
+ 1 12240
= 12241 12282
= 12239 1
* 1 148
* 5 146
= 12286 59
spec 11950 5 11951
refl 12285
law 12289
subst 12287 148 11531 12288 12290
spec 12275 5 12276
subst 12284 12285 11532 12291 12292
refl 12238
law 12294
subst 12283 12236 11532 12293 12295
subst 12242 12243 12201 12281 12296
* 12051 25
+ 12239 12273
= 12298 12299
* 17 251
* 12301 8
* 12301 5
* 12301 1
+ 12303 12304
= 12302 12305
all 12306
spec 74 12047 2967
spec 12307 5 12308
spec 12300 11533 12309
subst 12235 12238 12201 12297 12310
refl 12232
law 12312
subst 12234 12226 12201 12311 12313
+ 1 12229
= 12230 12315
refl 12227
law 12317
subst 12316 11941 11931 11946 12318
subst 12231 12232 12202 12314 12319
* 12052 1
+ 59 12273
= 12321 12322
spec 79 12047 10975
spec 12323 11598 12324
subst 12200 12227 12202 12320 12325
subst 12200 12202 12057 12225 12326
refl 12197
law 12328
subst 12199 12191 12057 12327 12329
+ 1 12194
= 12195 12331
= 12193 1
* 51 11533
+ 217 12334
* 51 11558
+ 7358 12336
= 12337 1
+ 5 12334
+ 17 12336
= 12340 25
spec 56 11533 2967
refl 12339
law 12343
subst 12341 12334 11533 12342 12344
+ 1 12336
= 12337 12346
spec 56 5 2967
refl 12335
law 12349
subst 12347 217 5 12348 12350
subst 12338 12339 11598 12345 12351
* 51 25
+ 7358 55
= 12353 12354
* 51 8
+ 217 55
= 12356 12357
all 12358
spec 74 51 2967
spec 12359 5 12360
spec 12355 11533 12361
subst 12333 12335 11598 12352 12362
refl 12192
law 12364
subst 12332 12190 11598 12363 12365
subst 12196 12197 12058 12330 12366
* 12053 1
+ 55 12321
= 12368 12369
spec 11064 12048 11065
spec 12370 11598 12371
subst 12055 12192 12058 12367 12372
subst 12055 12058 11978 12189 12373
* 12049 1669
* 12053 11527
= 12376 12368
refl 12375
law 12378
subst 12377 1669 11598 11956 12379
* 1 11527
= 11528 12381
= 1871 1
+ 12048 51
+ 12052 51
= 12385 1
+ 51 12047
+ 1 12387
+ 5 216
= 12389 3799
spec 34 1 2967
spec 33 51 12391
spec 12390 12047 12392
+ 12047 51
+ 1 12394
+ 12051 51
+ 5 12396
= 12397 8
+ 12051 1
+ 1 12051
= 12399 12400
spec 15 12047 2967
spec 12401 51 12402
refl 12395
law 12404
subst 12398 12394 12387 12403 12405
+ 12052 1
+ 5 12399
= 12407 12408
spec 22 12047 10846
spec 12409 51 12410
subst 12386 12395 12388 12406 12411
subst 12386 12388 12049 12393 12412
s 12048
= 1 12385
+ 12048 0
s 12416
+ 12052 0
s 12418
= 12419 193
add0 12048
law 12421
refl 12417
law 12423
subst 12420 12416 12048 12422 12424
addS 12048 0
law 12426
subst 12386 12417 12414 12425 12427
refl 12384
law 12429
subst 12415 12384 12414 12428 12430
= 1871 193
= 1774 1
* 4609 1
* 5024 5
= 12435 1
+ 55 1481
+ 217 11755
= 12438 1
+ 1 1481
+ 5 11755
= 12441 8
spec 11950 1 11951
refl 12440
law 12444
subst 12442 1481 12047 12443 12445
+ 1 11755
= 12438 12447
refl 12437
law 12449
subst 12448 55 1 6687 12450
subst 12439 12440 12048 12446 12451
* 5024 1
+ 55 11403
= 12453 12454
spec 11064 112 11065
spec 12455 1 12456
subst 12436 12437 12048 12452 12457
= 1774 64
refl 1530
law 12460
subst 12459 232 4609 11924 12461
subst 12433 12434 12048 12458 12462
refl 1668
law 12464
subst 12432 1530 12048 12463 12465
subst 12383 12414 12384 12431 12466
subst 12383 12384 12049 12413 12467
refl 1670
law 12469
subst 12382 1668 12049 12468 12470
subst 12046 12375 12050 12380 12471
subst 12046 12050 11978 12374 12472
refl 1671
law 12474
subst 12045 1670 11978 12473 12475
subst 11530 11979 11543 12044 12476
subst 11530 11543 1675 11974 12477
gen 12478
gen 12479
gen 12480
gen 12481
mp 1680 11525 12482
intro 12483
imp 1649 10248
all 12485
imp 12486 89
all 12487
imp 12488 89
imp 204 12489
all 12490
spec 12490 1 2967
spec 92 1 2967
mp 92 12492 12493
intro 12494
imp 1529 10248
all 12496
imp 12497 89
all 12498
imp 12499 89
imp 1605 12500
imp 12490 12501
all 12502
imp 2125 1658
all 12504
imp 12505 89
all 12506
imp 12507 89
imp 97 12508
ind 12490
* 6 112
s 12511
* 12512 1
* 326 0
s 12514
= 12513 12515
imp 12516 89
all 12517
imp 12518 89
imp 2125 12519
all 12520
spec 12506 0 2967
spec 181 1 2967
imp 97 186
imp 1444 12524
= 233 17
imp 12526 89
all 12527
imp 12528 89
imp 108 7445
imp 12529 12530
all 12531
spec 125 193 2967
spec 12532 0 12533
spec 12525 1 12534
mp 2125 12535 2967
spec 97 1 2967
mp 97 12536 12537
mp 180 12523 12538
intro 12539
dne 12540
intro 12541
gen 12542
mp 12521 12522 12543
intro 12544
intro 12545
mp 12509 12510 12546
spec 9425 5 9426
mp 102 12548 9428
mp 1605 12549 2967
mp 204 2967 12550
= 7 234
imp 12552 89
all 12553
imp 12554 89
* 8901 17
s 12556
= 10258 12557
imp 12558 89
all 12559
imp 12560 89
imp 12555 12561
all 12562
imp 12563 89
all 12564
imp 12565 89
* 1610 5
= 12567 10465
imp 12568 89
all 12569
imp 12570 89
imp 12571 89
all 12572
* 1724 5
= 12574 10476
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
all 12579
imp 12580 89
imp 10239 12581
imp 6076 12582
imp 8899 12583
imp 8892 12584
imp 8443 8949
imp 1472 12586
all 12587
* 1890 5
s 10501
= 12589 12590
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
all 12595
imp 12596 89
imp 1605 12597
imp 9030 12598
imp 12588 12599
imp 8945 12600
all 12601
= 216 564
imp 12603 89
all 12604
imp 12605 89
= 59 302
imp 12607 89
all 12608
imp 12609 89
imp 1590 12610
imp 1472 12611
all 12612
* 1922 5
* 8153 1
s 12615
= 12614 12616
imp 12617 89
all 12618
imp 12619 89
imp 12620 89
all 12621
imp 12622 89
imp 1605 12623
imp 1601 12624
imp 12613 12625
imp 12606 12626
all 12627
all 12628
spec 1626 112 2967
spec 12629 17 12630
spec 12602 17 12631
spec 12585 5 12632
mp 1586 12633 2967
mp 1597 12634 2967
spec 92 17 2967
mp 5999 12635 12636
mp 1943 12637 2967
* 10606 17
s 12639
= 10638 12640
imp 12641 89
all 12642
imp 12643 89
imp 256 12644
all 12645
imp 12646 89
all 12647
imp 12648 89
= 7 437
imp 12650 89
all 12651
imp 12652 89
* 9174 1
* 9205 17
s 12655
= 12654 12656
imp 12657 89
all 12658
imp 12659 89
imp 12653 12660
all 12661
imp 12662 89
all 12663
imp 12664 89
* 127 12640
+ 12666 17
* 10606 12667
s 12668
= 10638 12669
imp 12670 89
all 12671
imp 12672 89
imp 256 12673
all 12674
* 17 10465
+ 12676 1
spec 12663 12677 2967
* 1922 1
= 12679 5
imp 12680 89
all 12681
imp 12682 89
s 10715
* 10307 12684
* 112 12684
+ 12686 5
* 8901 12687
s 12688
= 1 12669
* 10606 1
s 12691
* 127 12692
+ 12693 1
* 10606 12694
s 12695
* 10608 12692
= 12696 12697
* 9205 1
s 12699
* 5 12700
+ 12701 1
* 9205 12702
s 12703
* 9205 5
s 12705
* 12706 12700
= 12704 12707
all 12708
spec 1637 8901 2967
spec 12709 112 12710
spec 12698 5 12711
refl 12689
law 12713
subst 12690 12689 12685 12712 12714
= 1 127
imp 12716 89
* 10608 12640
= 10638 12718
imp 12719 89
all 12720
imp 12721 89
* 9205 251
s 12723
= 12679 12724
imp 12725 89
all 12726
imp 12727 89
* 12724 5
= 12679 12729
imp 12730 89
all 12731
imp 12732 89
imp 12728 12733
= 10558 17
imp 12735 89
all 12736
imp 12737 89
= 10558 69
imp 12739 89
all 12740
imp 12741 89
imp 12738 12742
all 12743
* 193 436
s 12745
spec 1492 12746 2967
spec 12744 10307 12747
spec 12734 12684 12748
= 7 251
imp 12750 89
all 12751
imp 12752 89
= 12654 12724
imp 12754 89
all 12755
imp 12756 89
imp 10635 12757
spec 12758 1 2967
spec 209 127 10191
spec 1495 1 2967
spec 1494 127 12761
mp 256 12762 2967
mp 8299 12760 12763
mp 12717 12764 2967
mp 12753 12759 12765
mp 10642 12749 12766
mp 12722 2967 12767
intro 12768
* 9205 112
s 12770
* 12724 12771
= 12654 12772
imp 12773 89
all 12774
imp 12775 89
subst 3453 1 127 2967 5797
* 692 1
= 12778 5
imp 12779 89
all 12780
imp 12781 89
* 12684 10307
= 1 12718
* 10608 1
* 1 10608
= 12785 12786
spec 66 10307 2967
spec 12787 12684 12788
refl 12685
law 12790
subst 12784 12685 12783 12789 12791
* 8123 1
= 12793 12640
imp 12794 89
all 12795
imp 12796 89
= 12778 12771
imp 12798 89
all 12799
imp 12800 89
* 12771 5
= 12778 12802
imp 12803 89
all 12804
imp 12805 89
imp 12801 12806
* 707 697
s 12808
* 12809 1
= 12810 17
imp 12811 89
all 12812
imp 12813 89
= 12810 69
imp 12815 89
all 12816
imp 12817 89
imp 12814 12818
all 12819
spec 1492 1066 2967
spec 12820 12684 12821
spec 12807 10307 12822
* 1066 17
= 12824 12684
spec 12795 17 2967
mp 12825 12826 2967
intro 12827
mp 12797 12823 12828
subst 12782 12783 12685 12792 12829
subst 12776 127 1 12777 12830
mp 12722 2967 12831
intro 12832
mp 12717 12769 12833
intro 12834
dne 12835
subst 12683 12685 12689 12715 12836
intro 12837
gen 12838
mp 12675 12678 12839
intro 12840
mp 12665 2967 12841
intro 12842
gen 12843
mp 12570 2967 12844
intro 12845
dne 12846
mp 12649 2967 12847
intro 12848
gen 12849
mp 12573 12638 12850
intro 12851
dne 12852
mp 12566 2967 12853
intro 12854
gen 12855
mp 12488 12551 12856
intro 12857
dne 12858
intro 12859
intro 12860
gen 12861
mp 12503 12547 12862
mp 12491 12495 12863
intro 12864
intro 12865
gen 12866
gen 12867
mp 1667 12484 12868
intro 12869
s 148
* 17 12871
+ 12872 5
* 112 12873
s 12874
= 12875 1
* 17 17
* 5 12877
* 1 12878
* 1 17
+ 12880 11555
+ 12879 12881
+ 51 12882
s 1575
* 12884 12871
= 1 12885
= 12885 1
+ 51 11555
+ 51 12880
* 12888 12889
+ 51 11533
+ 51 11531
* 12891 12892
= 12893 1
+ 12879 11555
+ 12889 12895
* 5 11536
+ 12897 11533
+ 12892 12898
= 12899 1
+ 12880 12895
+ 51 12901
+ 11531 12898
+ 51 12903
= 12904 216
+ 12897 1
+ 11531 12906
+ 11531 1
+ 12897 12908
= 12907 12909
+ 11556 8
+ 11556 1
+ 5 12912
= 12911 12913
all 12914
spec 34 12880 2967
spec 12915 12879 12916
spec 12910 11555 12917
refl 12902
law 12919
subst 12905 12901 12882 12918 12920
+ 12892 1
+ 51 12908
= 12922 12923
spec 3801 12880 3802
spec 12924 12895 12925
subst 12900 12902 12883 12921 12926
* 51 12889
* 11555 12889
+ 12928 12929
* 51 12892
* 11533 12892
+ 12931 12932
= 12933 1
+ 12889 12929
+ 12892 12932
= 12936 12922
= 12932 1
+ 11555 12879
+ 11533 1
+ 1 11533
= 12940 12941
spec 15 11555 2967
spec 12942 12879 12943
* 11555 12880
+ 11852 12945
* 11533 51
* 11533 11531
+ 12947 12948
= 12949 1
+ 11555 12945
+ 11533 12948
= 12952 12940
= 12948 1
* 1 12877
* 5 12955
* 5 11535
* 17 12957
= 12958 1
* 64 12877
spec 11861 12877 11862
* 59 12877
* 69 11535
* 1 11535
= 12963 12964
= 70 12880
spec 66 5 2967
spec 12966 1 12967
refl 12962
law 12969
subst 12965 59 64 12968 12970
= 1 12963
* 148 1
* 112 59
= 12973 12974
all 12975
spec 86 5 2967
spec 12976 1 12977
spec 84 12877 12978
subst 12972 12962 12956 12979 12970
subst 12959 12962 12960 12971 12980
subst 12959 12960 12879 12961 12981
* 17 12880
* 5 12983
* 112 11531
* 17 12985
= 12986 70
= 12985 1
* 12880 17
* 11531 1
* 5 1481
= 12990 12991
spec 85 17 11400
spec 12992 17 12993
* 70 17
* 148 112
= 12996 12047
= 1481 12047
spec 66 17 2967
spec 12998 1 12999
refl 12995
law 13001
subst 12997 70 12880 13000 13002
= 1 12996
spec 11791 1 11792
spec 12975 17 13005
subst 13004 12995 12983 13006 13002
subst 12988 12995 12989 13003 13007
subst 12988 12989 12955 12994 13008
refl 12984
law 13010
subst 12987 12983 12955 13009 13011
* 17 1481
= 11879 13013
spec 12976 17 12977
spec 13014 12880 13015
subst 12954 12984 12956 13012 13016
subst 12954 12956 12879 12982 13017
refl 12951
law 13019
subst 12953 12945 12879 13018 13020
+ 1 12948
= 12949 13022
spec 53 11555 2967
refl 12946
law 13025
subst 13023 11852 11555 13024 13026
subst 12950 12951 12939 13021 13027
* 11533 216
+ 12947 11879
= 13029 13030
* 11558 8
* 11558 5
+ 13033 11785
= 13032 13034
all 13035
spec 74 11555 2967
spec 13036 51 13037
spec 13031 12880 13038
subst 12938 12946 12939 13028 13039
subst 12938 12939 12895 12944 13040
refl 12935
law 13042
subst 12937 12929 12895 13041 13043
+ 1 12932
= 12933 13045
= 12931 1
* 51 51
* 51 12880
+ 13048 13049
* 51 11531
+ 13048 13051
= 13052 1
+ 51 13049
+ 51 13051
= 13055 216
spec 56 12880 2967
refl 13054
law 13058
subst 13056 13049 12880 13057 13059
+ 1 13051
= 13052 13061
spec 56 51 2967
refl 13050
law 13064
subst 13062 13048 51 13063 13065
subst 13053 13054 12889 13060 13066
* 51 216
+ 13048 55
= 13068 13069
spec 12359 51 12360
spec 13070 12880 13071
subst 13047 13050 12889 13067 13072
refl 12930
law 13074
subst 13046 12928 12889 13073 13075
subst 12934 12935 12896 13044 13076
* 12891 1
+ 55 11879
= 13078 13079
spec 11064 11555 11065
spec 13080 12889 13081
subst 12894 12930 12896 13077 13082
subst 12894 12896 12883 12927 13083
* 12888 1628
* 12891 12871
= 13086 13078
= 12871 1
+ 12880 51
+ 1 11531
= 12908 13090
spec 15 12880 2967
spec 13091 51 13092
s 12880
+ 11531 51
= 1 13095
= 13095 1
+ 12880 0
s 13098
+ 11531 0
s 13100
= 13101 193
add0 12880
law 13103
refl 13099
law 13105
subst 13102 13098 12880 13104 13106
addS 12880 0
law 13108
subst 13097 13099 13094 13107 13109
refl 13089
law 13111
subst 13096 13089 13094 13110 13112
= 12871 193
refl 1628
law 13115
subst 13114 70 12880 13000 13116
subst 13088 13094 13089 13113 13117
subst 13088 13089 12889 13093 13118
refl 13085
law 13120
subst 13087 1628 12889 13119 13121
* 1 12871
= 12885 13123
= 12884 1
+ 11555 51
spec 12942 51 12943
s 11555
+ 11533 51
= 1 13129
= 13129 1
+ 11555 0
s 13132
+ 11533 0
s 13134
= 13135 193
add0 11555
law 13137
refl 13133
law 13139
subst 13136 13132 11555 13138 13140
addS 11555 0
law 13142
subst 13131 13133 13128 13141 13143
refl 13126
law 13145
subst 13130 13126 13128 13144 13146
= 12884 193
spec 12998 5 12999
refl 1633
law 13150
subst 13148 69 11555 13149 13151
subst 13125 13128 13126 13147 13152
subst 13125 13126 12888 13127 13153
refl 1634
law 13155
subst 13124 1633 12888 13154 13156
subst 12887 13085 12890 13122 13157
subst 12887 12890 12883 13084 13158
subst 12886 1634 12883 13159 13156
+ 12882 51
+ 11531 11533
+ 12897 13162
+ 13163 51
= 13164 1
+ 51 12881
+ 12879 13166
+ 12897 216
+ 51 12906
= 13168 13169
* 17 11561
+ 13171 8
+ 13171 1
+ 5 13173
= 13172 13174
all 13175
spec 34 12879 2967
spec 13176 51 13177
spec 13170 12881 13178
+ 12881 51
+ 12879 13180
+ 13162 51
+ 12897 13182
= 13183 12906
= 13182 1
+ 12880 12888
+ 11531 216
= 13187 12923
spec 12915 51 12916
spec 13188 11555 13189
+ 12880 13126
+ 11531 13129
= 13192 12908
refl 13191
law 13194
subst 13193 13126 12888 13127 13195
+ 13162 1
+ 11531 12940
= 13197 13198
+ 11556 5
+ 13200 1
= 13201 12911
all 13202
spec 23 12880 2967
spec 13203 11555 13204
spec 13199 51 13205
subst 13185 13191 13186 13196 13206
subst 13185 13186 13166 13190 13207
refl 13181
law 13209
subst 13184 13180 13166 13208 13210
+ 13163 1
+ 12897 13197
= 13212 13213
+ 13171 5
+ 13215 1
= 13216 13172
all 13217
spec 23 12879 2967
spec 13218 12881 13219
spec 13214 51 13220
subst 13165 13181 13167 13211 13221
subst 13165 13167 12883 13179 13222
s 12882
= 1 13164
+ 12882 0
s 13226
+ 13163 0
s 13228
= 13229 193
add0 12882
law 13231
refl 13227
law 13233
subst 13230 13226 12882 13232 13234
addS 12882 0
law 13236
subst 13165 13227 13224 13235 13237
refl 13161
law 13239
subst 13225 13161 13224 13238 13240
= 12875 193
= 12874 1
* 1 11555
+ 13244 5
+ 1 13245
* 17 13246
* 5 11533
+ 13248 17
+ 5 13249
* 112 13250
= 13251 1
* 17 13245
+ 70 13253
* 112 13249
+ 148 13255
= 13256 1
+ 12880 13253
+ 11531 13255
= 13259 12908
= 13255 1
* 17 13244
+ 13262 69
* 112 13248
+ 13264 1575
= 13265 1
+ 12879 69
+ 12897 1575
= 13268 12906
refl 13267
law 13270
subst 13269 69 11555 13149 13271
+ 1 1575
= 13265 13273
= 13264 1
* 17 11555
* 1 13276
* 5 12247
= 13278 59
= 12247 1
* 11555 17
spec 13014 17 13015
* 69 17
= 12253 12047
refl 13283
law 13285
subst 13284 69 11555 13149 13286
= 1 12253
* 1575 1
* 112 70
= 13289 13290
spec 11791 5 11792
spec 13291 17 13292
subst 13288 13283 13276 13293 13286
subst 13280 13283 13281 13287 13294
subst 13280 13281 12878 13282 13295
refl 13277
law 13297
subst 13279 13276 12878 13296 13298
* 12880 11555
spec 12992 11555 12993
* 70 11555
* 148 11533
= 13303 11534
refl 13302
law 13305
subst 13304 70 12880 13000 13306
= 1 13303
spec 12975 11555 13005
subst 13308 13302 13262 13309 13306
subst 13275 13302 13300 13307 13310
subst 13275 13300 13277 13301 13311
subst 13275 13277 12879 13299 13312
refl 13263
law 13314
subst 13274 13262 12879 13313 13315
subst 13266 13267 12895 13272 13316
+ 13248 1
* 112 13318
+ 13264 1481
= 13319 13320
spec 11758 13244 11759
spec 13321 5 13322
subst 13261 13263 12895 13317 13323
refl 13258
law 13325
subst 13260 13253 12895 13324 13326
+ 1 13255
= 13256 13328
refl 13254
law 13330
subst 13329 70 12880 13000 13331
subst 13257 13258 12901 13327 13332
spec 11758 1 11759
spec 10912 13245 13334
subst 13252 13254 12901 13333 13335
subst 13252 12901 12882 12918 13336
= 12874 1481
= 12873 1
+ 13245 1
+ 13249 5
= 13341 1
+ 13244 13
+ 13248 8
+ 5 13318
= 13344 13345
* 17 11558
+ 13347 8
+ 13347 1
+ 5 13349
= 13348 13350
all 13351
spec 34 13244 2967
spec 13352 1 13353
spec 13346 5 13354
+ 13244 8
+ 13248 18
= 13357 13318
refl 13356
law 13359
subst 13358 8 13 11108 13360
+ 13249 1
+ 13248 25
= 13362 13363
+ 13347 5
+ 13365 1
= 13366 13348
all 13367
spec 23 13244 2967
spec 13368 5 13369
spec 13364 1 13370
subst 13342 13356 13343 13361 13371
subst 13342 13343 13246 13355 13372
= 12873 13
= 12872 1
* 5 12889
* 17 12892
= 13377 1
+ 5 13244
spec 10217 13244 10218
* 5 12880
+ 6376 13381
* 17 11531
+ 10899 13383
= 13384 1
+ 5 13381
+ 17 13383
= 13387 25
= 13383 1
* 64 17
spec 11861 17 11862
* 59 17
* 69 112
= 13393 12047
refl 13392
law 13395
subst 13394 59 64 12968 13396
= 1 13393
spec 84 17 12978
subst 13398 13392 13381 13399 13396
subst 13389 13392 13390 13397 13400
subst 13389 13390 13244 13391 13401
refl 13386
law 13403
subst 13388 13381 13244 13402 13404
+ 1 13383
= 13384 13406
refl 13382
law 13408
subst 13407 6376 5 10922 13409
subst 13385 13386 13379 13405 13410
spec 10929 12880 10930
subst 13378 13382 13379 13411 13412
subst 13378 13379 13245 13380 13413
= 12872 70
refl 1629
law 13416
subst 13415 1628 12889 13119 13417
subst 13375 13376 13245 13414 13418
refl 1630
law 13420
subst 13374 1629 13245 13419 13421
subst 13339 13340 13246 13373 13422
refl 1631
law 13424
subst 13338 1630 13246 13423 13425
subst 13243 13247 12882 13337 13426
refl 1632
law 13428
subst 13242 1631 12882 13427 13429
subst 12876 13224 13161 13241 13430
subst 12876 13161 12883 13223 13431
subst 12876 12883 1634 13160 13432
gen 13433
gen 13434
gen 13435
mp 1638 12870 13436
intro 13437
* 7460 5
* 1066 1
s 13440
= 13439 13441
imp 13442 89
all 13443
imp 13444 89
imp 13445 89
all 13446
imp 13447 89
= 58 251
imp 13449 89
all 13450
spec 8898 193 2967
spec 1463 1 2967
mp 1463 13452 13453
imp 1841 186
imp 8749 13455
spec 12532 17 12533
spec 13456 112 13457
+ 193 5
= 13459 17
spec 1647 5 2967
+ 6 17
= 13462 1
+ 51 13
+ 168 5
= 1 13465
= 13465 1
+ 51 17
+ 13468 5
= 13469 1
+ 51 18
= 13471 216
refl 3799
law 13473
subst 13472 8 13 11108 13474
+ 13468 1
+ 51 25
= 13476 13477
spec 3801 5 3802
spec 13478 1 13479
subst 13470 3799 13464 13475 13480
= 13465 13
= 168 1
+ 5 51
spec 10217 51 10218
+ 17 51
= 1 13486
= 13486 1
s 5928
s 5930
= 13490 193
refl 13489
law 13492
subst 13491 5928 5 6371 13493
addS 5 0
law 13495
subst 13488 13489 6 13494 13496
refl 13484
law 13498
subst 13487 13484 6 13497 13499
subst 13483 13484 3797 13485 13500
refl 7
law 13502
subst 13482 6 3797 13501 13503
subst 13467 3798 13464 13481 13504
subst 13466 7 13464 13505 13503
+ 216 5
spec 3801 1 3802
spec 3800 5 13508
= 13462 42
= 6 1
spec 15 1 2967
spec 14 51 13512
= 1 13484
= 13484 1
+ 1 0
s 13516
= 13489 193
add0 1
law 13519
refl 13517
law 13521
subst 13518 13516 1 13520 13522
addS 1 0
law 13524
subst 13515 13517 193 13523 13525
refl 5492
law 13527
subst 13514 5492 193 13526 13528
subst 13511 5492 216 13513 13529
refl 13459
law 13531
subst 13510 193 216 13530 13532
subst 13463 13507 13464 13509 13533
subst 13463 13464 7 13506 13534
subst 13463 7 17 2967 13535
mp 13460 13461 13536
intro 13537
mp 1649 13458 13538
mp 1194 13539 2967
mp 10239 13454 13540
* 9052 5
s 12793
= 13542 13543
imp 13544 89
all 13545
imp 13546 89
imp 13547 89
all 13548
imp 13549 89
* 7460 1
* 7459 7459
* 7459 13552
s 13553
= 13551 13554
imp 13555 89
all 13556
= 216 7459
imp 13558 89
all 13559
imp 13560 89
spec 1573 1606 2967
= 216 1774
imp 13563 89
all 13564
imp 13565 89
imp 1472 13566
imp 10412 13567
spec 1479 168 2967
spec 13568 251 13569
mp 10408 13570 10443
mp 8945 13571 2967
mp 13561 13562 13572
* 252 302
s 13574
* 13575 5
s 12778
= 13576 13577
imp 13578 89
all 13579
imp 13580 89
imp 13581 89
all 13582
imp 13583 89
* 234 17
* 234 9051
* 13585 13586
+ 13587 5
* 9052 13588
= 13589 13543
imp 13590 89
all 13591
imp 13592 89
* 232 7459
* 7474 13594
+ 13595 1
spec 13582 13596 2967
* 7460 13596
* 1066 13595
s 13599
= 13598 13600
spec 13591 13595 2967
= 13589 1
* 7460 13595
+ 13604 13551
* 9052 13587
+ 13606 13542
= 13607 1
+ 13604 13554
* 9051 9051
* 9051 13610
s 13611
+ 13606 13612
= 13613 1
* 1723 13595
s 13615
+ 13604 13616
* 8022 13587
s 13618
+ 13606 13619
= 13620 1
+ 7460 1723
* 13622 13595
s 13623
+ 9052 8022
* 13625 13587
s 13626
* 1 13587
s 13628
= 13627 13629
= 1 8123
= 8123 1
+ 232 168
* 13633 436
s 13634
+ 234 232
* 13636 564
s 13637
= 13638 1
+ 7459 1723
s 13640
= 1 13625
+ 9052 1
+ 9051 1
s 13644
= 13643 13645
spec 11 7459 2967
spec 13646 1723 13647
refl 13622
law 13649
subst 13642 13622 13641 13648 13650
= 13638 193
* 13636 1
+ 1777 1530
= 13653 13654
+ 252 5
* 13656 1
+ 9657 59
= 13657 13658
all 13659
spec 80 232 2967
spec 13660 168 13661
spec 13655 436 13662
refl 13635
law 13664
subst 13652 13634 13640 13663 13665
subst 13639 13641 13622 13651 13666
* 1 564
s 13668
= 8123 13669
+ 232 17
s 13671
= 1 13636
addS 232 17
law 13674
refl 13633
law 13676
subst 13673 13633 13672 13675 13677
= 252 193
+ 234 112
= 1 13680
refl 13671
law 13682
subst 13681 13671 127 2967 13683
refl 234
law 13685
subst 13679 127 13671 13684 13686
subst 11072 13672 13633 13678 13687
refl 1066
law 13689
subst 13670 234 13633 13688 13690
subst 13632 13635 13622 13667 13691
subst 13631 1066 13622 13692 13690
refl 13624
law 13694
subst 13630 13622 1066 13693 13695
+ 13604 13615
s 13697
+ 13606 13618
s 13699
= 13700 193
= 1 13626
* 13625 1
* 9052 1
* 8022 1
+ 13704 13705
= 13703 13706
+ 13575 5
* 13708 1
* 13575 1
+ 13710 59
= 13709 13711
all 13712
spec 80 7460 2967
spec 13713 1723 13714
spec 13707 13595 13715
refl 13623
law 13717
subst 13702 13623 13697 13716 13718
refl 13698
law 13720
subst 13701 13697 13623 13719 13721
addS 13604 13615
law 13723
subst 13621 13698 13624 13722 13724
subst 13621 13624 13600 13696 13725
+ 13606 193
= 13613 13727
= 1 13618
= 13618 1
* 168 7474
* 436 13594
* 13731 13732
* 564 13586
* 1 13734
= 13735 13611
* 232 13585
= 1 13737
= 13737 1
* 232 340
* 234 7183
= 13741 1777
refl 13740
law 13743
subst 13742 340 436 2967 13744
+ 13248 11531
+ 11555 13746
+ 5 13747
= 1 13741
= 13741 1
+ 5 11555
* 4609 13751
* 5024 11538
= 13753 1
+ 13751 13746
+ 11538 1
+ 17 12940
= 13756 13757
spec 10803 11555 10804
spec 13758 13746 13759
* 51 13751
* 112 13751
+ 13761 13762
* 51 11538
* 127 11538
+ 13764 13765
= 13766 1
+ 13751 13762
+ 11538 13765
= 13769 13756
= 13765 1
+ 11531 13248
+ 1 11556
= 12912 13773
spec 15 11531 2967
spec 13774 13248 13775
* 112 11555
+ 148 13777
* 127 11533
+ 146 13779
= 13780 1
+ 11531 13777
+ 11556 13779
= 13783 12912
= 13779 1
* 5 1575
* 17 11526
= 13787 70
refl 13786
law 13789
subst 13788 1575 11533 11952 13790
* 11531 17
* 11556 1
* 17 11403
= 13793 13794
spec 12976 112 12977
spec 13795 17 13796
* 148 17
* 146 112
= 13799 12047
refl 13798
law 13801
subst 13800 148 11531 12288 13802
= 1 13799
* 146 1
* 127 70
= 13805 13806
spec 12263 5 12264
spec 13807 17 13808
subst 13804 13798 13777 13809 13802
subst 13785 13798 13792 13803 13810
subst 13785 13792 13786 13797 13811
subst 13785 13786 13248 13791 13812
refl 13782
law 13814
subst 13784 13777 13248 13813 13815
+ 1 13779
= 13780 13817
refl 13778
law 13819
subst 13818 148 11531 12288 13820
subst 13781 13782 13772 13816 13821
* 127 25
+ 146 11403
= 13823 13824
* 251 8
+ 11405 11058
= 13826 13827
all 13828
spec 74 112 2967
spec 13829 5 13830
spec 13825 11555 13831
subst 13771 13778 13772 13822 13832
subst 13771 13772 13746 13776 13833
refl 13768
law 13835
subst 13770 13762 13746 13834 13836
+ 1 13765
= 13766 13838
= 13764 1
* 51 11555
+ 217 13841
+ 7358 12334
= 13843 1
+ 5 13841
+ 17 12334
= 13846 25
spec 56 11555 2967
refl 13845
law 13849
subst 13847 13841 11555 13848 13850
+ 1 12334
= 13843 13852
refl 13842
law 13854
subst 13853 217 5 12348 13855
subst 13844 13845 13751 13851 13856
spec 12355 11555 12361
subst 13840 13842 13751 13857 13858
refl 13763
law 13860
subst 13839 13761 13751 13859 13861
subst 13767 13768 13755 13837 13862
spec 12455 13751 12456
subst 13754 13763 13755 13863 13864
subst 13754 13755 13748 13760 13865
* 4609 340
* 5024 7183
= 13868 12453
= 7183 1
* 13468 5
* 4609 17
= 13872 1
+ 217 69
+ 7358 1575
= 13875 1
+ 5 69
+ 17 1575
= 13878 25
refl 13877
law 13880
subst 13879 69 11555 13149 13881
= 13875 13273
refl 13874
law 13884
subst 13883 217 5 12348 13885
subst 13876 13877 13751 13882 13886
= 12434 12437
spec 11064 17 11065
spec 13888 5 13889
subst 13873 13874 13751 13887 13890
= 7183 12880
= 232 1
spec 8560 51 8561
= 1 11907
= 11907 1
= 11911 193
add0 17
law 13898
refl 13490
law 13900
subst 13897 5930 17 13899 13901
addS 17 0
law 13903
subst 13896 13490 168 13902 13904
refl 13486
law 13906
subst 13895 13486 168 13905 13907
subst 13893 13486 13468 13894 13908
refl 340
law 13910
subst 13892 168 13468 13909 13911
subst 13870 13871 13751 13891 13912
refl 13867
law 13914
subst 13869 340 13751 13913 13915
* 1 7183
= 13741 13917
subst 13918 232 4609 11924 13744
subst 13750 13867 13752 13916 13919
subst 13750 13752 13748 13866 13920
subst 13749 13740 13748 13921 13744
+ 5 11531
* 13468 13923
+ 17 11556
* 4609 13925
= 13926 1
+ 11555 13248
+ 13923 13928
+ 11533 13347
+ 13925 13930
= 13931 1
+ 11531 13928
+ 5 13933
+ 11556 13930
+ 17 13935
= 13936 25
= 13935 1
+ 11555 13772
+ 11556 13347
+ 11533 13940
= 13941 12940
refl 13939
law 13943
subst 13942 13772 13746 13776 13944
+ 11556 12940
+ 11533 12912
= 13946 13947
+ 11671 8
+ 11671 1
+ 5 13950
= 13949 13951
all 13952
spec 34 11531 2967
spec 13953 11555 13954
spec 13948 13248 13955
subst 13938 13939 13747 13945 13956
refl 13934
law 13958
subst 13937 13933 13747 13957 13959
+ 13925 1
+ 17 12912
= 13961 13962
spec 10803 11531 10804
spec 13963 13928 13964
subst 13932 13934 13748 13960 13965
* 51 13923
* 17 13923
+ 13967 13968
* 51 13925
* 112 13925
+ 13970 13971
= 13972 1
+ 13923 13968
+ 13925 13971
= 13975 13961
= 13971 1
+ 69 13383
* 112 11556
+ 1575 13979
= 13980 1
+ 11555 13383
+ 11533 13979
= 13983 12940
= 13979 1
* 11555 112
spec 13014 112 13015
* 1575 127
= 13988 3529
refl 13393
law 13990
subst 13989 69 11555 13149 13991
= 1 13988
spec 13291 112 13292
subst 13993 13393 13383 13994 13991
subst 13985 13393 13986 13992 13995
subst 13985 13986 13248 13987 13996
refl 13982
law 13998
subst 13984 13383 13248 13997 13999
+ 1 13979
= 13980 14001
refl 13978
law 14003
subst 14002 69 11555 13149 14004
subst 13981 13982 13928 14000 14005
* 112 25
+ 1575 1481
= 14007 14008
spec 11758 5 11759
spec 14009 11531 14010
subst 13977 13978 13928 14006 14011
refl 13974
law 14013
subst 13976 13968 13928 14012 14014
+ 1 13971
= 13972 14016
= 13970 1
+ 217 13051
* 51 11556
+ 7358 14020
= 14021 1
+ 5 13051
+ 17 14020
= 14024 25
spec 56 11531 2967
refl 14023
law 14027
subst 14025 13051 11531 14026 14028
+ 1 14020
= 14021 14030
refl 14019
law 14032
subst 14031 217 5 12348 14033
subst 14022 14023 13923 14029 14034
spec 12355 11531 12361
subst 14018 14019 13923 14035 14036
refl 13969
law 14038
subst 14017 13967 13923 14037 14039
subst 13973 13974 13929 14015 14040
spec 13888 13923 13889
subst 13927 13969 13929 14041 14042
subst 13927 13929 13748 13966 14043
* 13468 7474
* 4609 13585
= 14046 12434
= 13585 1
* 4609 5
* 5024 17
= 14050 1
+ 217 148
+ 7358 146
= 14053 1
+ 5 148
+ 17 146
= 14056 25
refl 14055
law 14058
subst 14057 148 11531 12288 14059
+ 1 146
= 14053 14061
refl 14052
law 14063
subst 14062 217 5 12348 14064
subst 14054 14055 13923 14060 14065
spec 12455 5 12456
subst 14051 14052 13923 14066 14067
= 13585 12880
refl 7474
law 14070
subst 14069 232 4609 11924 14071
subst 14048 14049 13923 14068 14072
refl 14045
law 14074
subst 14047 7474 13923 14073 14075
* 1 13585
= 13737 14077
refl 13731
law 14079
subst 14078 168 13468 13909 14080
subst 13739 14045 13924 14076 14081
subst 13739 13924 13748 14044 14082
subst 13739 13748 13740 13922 14083
subst 13739 13740 7459 13745 14084
subst 13738 13731 7459 14085 14080
* 9051 1
= 14087 13611
= 1 13734
= 13734 1
* 436 232
* 14091 7459
* 564 234
* 14093 9051
* 1 9051
= 14094 14095
* 564 1
= 14097 13668
spec 66 436 2967
spec 14098 232 14099
refl 14092
law 14101
subst 14096 14091 7459 14100 14102
= 1 14094
* 14093 1
* 564 1777
= 14105 14106
* 302 5
* 14108 1
* 302 59
= 14109 14110
all 14111
spec 86 436 2967
spec 14112 232 14113
spec 14107 7459 14114
subst 14104 14092 13732 14115 14102
subst 14090 14092 13552 14103 14116
refl 13732
law 14118
subst 14089 13732 13552 14117 14119
refl 13553
law 14121
subst 14088 13552 13732 14120 14122
subst 13736 7459 13731 14086 14123
* 13585 1
* 8022 14125
* 13737 14097
= 14126 14127
* 8068 59
* 302 1
* 1774 14130
= 14129 14131
all 14132
* 9653 59
* 5939 70
= 14134 14135
all 14136
all 14137
spec 1581 168 2967
spec 14138 436 14139
spec 14133 7474 14140
spec 14128 13594 14141
subst 13730 13733 13553 14124 14142
refl 13615
law 14144
subst 13729 13615 13553 14143 14145
refl 13609
law 14147
subst 13728 13553 13615 14146 14148
subst 13614 13617 13600 13726 14149
+ 13606 1
= 13607 14151
refl 13605
law 14153
subst 14152 13551 13554 2967 14154
subst 13608 13609 13600 14150 14155
+ 13587 1
* 9052 14157
+ 13606 13704
= 14158 14159
* 13575 8
+ 13576 13710
= 14161 14162
all 14163
spec 74 7460 2967
spec 14164 13595 14165
spec 14160 1 14166
subst 13603 13605 13600 14156 14167
mp 13601 13602 14168
intro 14169
mp 13593 13597 14170
intro 14171
mp 13584 2967 14172
intro 14173
gen 14174
mp 13557 13573 14175
intro 14176
dne 14177
mp 13550 2967 14178
intro 14179
gen 14180
mp 13451 13541 14181
intro 14182
dne 14183
mp 13448 2967 14184
intro 14185
gen 14186
mp 1604 2967 14187
intro 14188
dne 14189
intro 14190
intro 14191
intro 14192
intro 14193
gen 14194
gen 14195
gen 14196
gen 14197
mp 1627 13438 14198
intro 14199
* 11526 69
= 14201 1
* 112 83
* 112 69
* 127 14204
= 14205 1
* 112 11860
* 146 148
= 1 14208
spec 13807 70 13808
refl 1577
law 14211
subst 14209 1577 14207 14210 14212
= 14205 11403
= 14204 1
* 17 148
= 1 14216
= 14216 1
= 14216 70
refl 11860
law 14220
subst 14219 70 12880 13000 14221
subst 14218 13381 13244 13402 14222
subst 14217 11860 13244 14223 14221
* 17 64
= 13777 1
* 1 69
= 13786 59
refl 14227
law 14229
subst 14228 69 11555 13149 14230
* 12880 5
spec 12992 5 12993
* 70 5
= 13798 12880
refl 14234
law 14236
subst 14235 70 12880 13000 14237
= 1 13798
spec 12975 5 13005
subst 14239 14234 14225 14240 14237
subst 14226 14234 14232 14238 14241
subst 14226 14232 14227 14233 14242
subst 14226 14227 13244 14231 14243
= 14204 1481
refl 83
law 14246
subst 14245 59 64 12968 14247
subst 14215 14225 13244 14244 14248
subst 14215 13244 11860 14224 14249
refl 14203
law 14251
subst 14214 83 11860 14250 14252
subst 14206 14207 1577 14213 14253
spec 12262 59 12265
subst 14202 14203 1577 14254 14255
gen 14256
gen 14257
gen 14258
gen 14259
mp 1582 14200 14260
intro 14261
spec 1564 1 2967
mp 1472 14263 2967
* 168 1
* 17 12877
s 14266
= 14265 14267
imp 14268 89
all 14269
imp 14270 89
s 59
* 6 14272
= 14273 1568
spec 14269 14272 2967
s 64
* 193 14276
* 1 1
* 1 14278
s 14279
= 14277 14280
subst 3000 5 193 2967 3449
* 6 5
s 14283
* 7700 14284
= 14285 1
+ 14278 14279
+ 14278 14287
+ 14278 14288
+ 1 14289
+ 1 14290
+ 1 14291
+ 51 14292
+ 51 14293
* 193 193
* 193 14295
s 14296
* 6 6
* 6 14298
s 14299
= 1 14300
= 14300 1
+ 14293 51
+ 1566 1567
+ 1566 14304
+ 1566 14305
+ 5 14306
+ 5 14307
+ 5 14308
+ 51 14309
+ 14310 51
= 14311 1
+ 14292 51
+ 51 14313
+ 14309 51
+ 51 14315
= 14316 216
= 14315 1
+ 51 14291
+ 1 14319
spec 12390 14291 12392
+ 14291 51
+ 1 14322
+ 14308 51
+ 5 14324
= 14325 8
= 14324 1
+ 51 14290
+ 1 14328
spec 12390 14290 12392
+ 14290 51
+ 1 14331
+ 14307 51
+ 5 14333
= 14334 8
= 14333 1
+ 51 14289
+ 1 14337
spec 12390 14289 12392
+ 14289 51
+ 1 14340
+ 14306 51
+ 5 14342
= 14343 8
= 14342 1
+ 51 14288
+ 14278 14346
+ 1566 216
+ 1566 1
+ 51 14349
= 14348 14350
+ 12877 8
+ 12877 1
+ 5 14353
= 14352 14354
all 14355
spec 34 14278 2967
spec 14356 51 14357
spec 14351 14288 14358
+ 14288 51
+ 14278 14360
+ 14305 51
+ 1566 14362
= 14363 14349
= 14362 1
+ 51 14287
+ 14278 14366
spec 14351 14287 14358
+ 14287 51
+ 14278 14369
+ 14304 51
+ 1566 14371
= 14372 14349
= 14371 1
+ 51 14279
+ 14278 14375
spec 14351 14279 14358
+ 14279 51
+ 14278 14378
+ 1567 51
+ 1566 14380
= 14381 14349
+ 1567 1
+ 1 1567
= 14383 14384
spec 15 14279 2967
spec 14385 51 14386
refl 14379
law 14388
subst 14382 14378 14375 14387 14389
+ 14304 1
+ 1566 14383
= 14391 14392
+ 12877 5
+ 14394 1
= 14395 14352
all 14396
spec 23 14278 2967
spec 14397 14279 14398
spec 14393 51 14399
subst 14374 14379 14376 14390 14400
subst 14374 14376 14366 14377 14401
refl 14370
law 14403
subst 14373 14369 14366 14402 14404
+ 14305 1
+ 1566 14391
= 14406 14407
spec 14397 14287 14398
spec 14408 51 14409
subst 14365 14370 14367 14405 14410
subst 14365 14367 14346 14368 14411
refl 14361
law 14413
subst 14364 14360 14346 14412 14414
+ 14306 1
+ 1566 14406
= 14416 14417
spec 14397 14288 14398
spec 14418 51 14419
subst 14345 14361 14347 14415 14420
subst 14345 14347 14337 14359 14421
refl 14341
law 14423
subst 14344 14340 14337 14422 14424
+ 14307 1
+ 5 14416
= 14426 14427
spec 22 14289 10846
spec 14428 51 14429
subst 14336 14341 14338 14425 14430
subst 14336 14338 14328 14339 14431
refl 14332
law 14433
subst 14335 14331 14328 14432 14434
+ 14308 1
+ 5 14426
= 14436 14437
spec 22 14290 10846
spec 14438 51 14439
subst 14327 14332 14329 14435 14440
subst 14327 14329 14319 14330 14441
refl 14323
law 14443
subst 14326 14322 14319 14442 14444
+ 14309 1
+ 5 14436
= 14446 14447
spec 22 14291 10846
spec 14448 51 14449
subst 14318 14323 14320 14445 14450
subst 14318 14320 14293 14321 14451
refl 14314
law 14453
subst 14317 14313 14293 14452 14454
+ 14310 1
+ 51 14446
= 14456 14457
spec 3801 14292 3802
spec 14458 51 14459
subst 14312 14314 14294 14455 14460
s 14293
= 1 14311
+ 14293 0
s 14464
+ 14310 0
s 14466
= 14467 193
add0 14293
law 14469
refl 14465
law 14471
subst 14468 14464 14293 14470 14472
addS 14293 0
law 14474
subst 14312 14465 14462 14473 14475
refl 14303
law 14477
subst 14463 14303 14462 14476 14478
= 14300 193
= 14299 1
+ 1 14278
+ 1 14482
+ 51 14483
* 216 14484
+ 5 1566
+ 5 14486
+ 51 14487
* 3797 14488
= 14489 1
+ 1 14288
+ 14484 14491
+ 5 14305
+ 14488 14493
= 14494 1
+ 14483 14491
+ 51 14496
+ 14487 14493
+ 51 14498
= 14499 216
= 14498 1
+ 14482 14491
+ 1 14502
+ 14486 14493
+ 5 14504
= 14505 8
= 14504 1
+ 14278 14491
+ 1 14508
+ 1566 14493
+ 5 14510
= 14511 8
+ 1566 8
+ 5 14349
= 14513 14514
spec 14356 1 14357
spec 14515 14288 14516
refl 14509
law 14518
subst 14512 14508 14290 14517 14519
+ 14486 1
= 14521 14514
spec 22 14278 10846
spec 14522 14491 14523
subst 14507 14509 14291 14520 14524
refl 14503
law 14526
subst 14506 14502 14291 14525 14527
+ 14487 1
+ 5 14521
= 14529 14530
spec 22 14482 10846
spec 14531 14491 14532
subst 14501 14503 14292 14528 14533
refl 14497
law 14535
subst 14500 14496 14292 14534 14536
+ 14488 1
+ 51 14529
= 14538 14539
spec 3801 14483 3802
spec 14540 14491 14541
subst 14495 14497 14293 14537 14542
* 51 14484
* 1 14484
+ 14544 14545
* 51 14488
* 5 14488
+ 14547 14548
= 14549 1
+ 14484 14545
+ 14488 14548
= 14552 14538
= 14548 1
* 1 14483
+ 52 14555
* 5 14487
+ 6376 14557
= 14558 1
+ 1 14555
+ 5 14557
= 14561 8
= 14557 1
* 1 14482
+ 14278 14564
* 5 14486
+ 1566 14566
= 14567 14349
* 5 8
+ 1566 59
= 14569 14570
spec 73 1 10950
spec 14571 14278 14572
refl 14565
law 14574
subst 14568 14564 14287 14573 14575
spec 14571 14482 14572
subst 14563 14565 14288 14576 14577
refl 14560
law 14579
subst 14562 14555 14288 14578 14580
+ 1 14557
= 14558 14582
refl 14556
law 14584
subst 14583 52 1 6379 14585
subst 14559 14560 14491 14581 14586
spec 10964 14483 10965
subst 14554 14556 14491 14587 14588
refl 14551
law 14590
subst 14553 14545 14491 14589 14591
+ 1 14548
= 14549 14593
= 14547 1
* 51 14483
+ 13048 14596
* 51 14487
+ 13048 14598
= 14599 1
+ 51 14596
+ 51 14598
= 14602 216
= 14598 1
* 51 14482
+ 55 14605
* 51 14486
+ 217 14607
= 14608 1
+ 1 14605
+ 5 14607
= 14611 8
= 14607 1
* 51 14278
+ 55 14614
* 51 1566
+ 217 14616
= 14617 1
+ 1 14614
+ 5 14616
= 14620 8
spec 56 14278 2967
refl 14619
law 14623
subst 14621 14614 14278 14622 14624
+ 1 14616
= 14617 14626
refl 14615
law 14628
subst 14627 55 1 6687 14629
subst 14618 14619 14482 14625 14630
spec 12359 1 12360
spec 12358 14278 14632
subst 14613 14615 14482 14631 14633
refl 14610
law 14635
subst 14612 14605 14482 14634 14636
+ 1 14607
= 14608 14638
refl 14606
law 14640
subst 14639 55 1 6687 14641
subst 14609 14610 14483 14637 14642
spec 12358 14482 14632
subst 14604 14606 14483 14643 14644
refl 14601
law 14646
subst 14603 14596 14483 14645 14647
+ 1 14598
= 14599 14649
refl 14597
law 14651
subst 14650 13048 51 13063 14652
subst 14600 14601 14484 14648 14653
spec 13070 14483 13071
subst 14595 14597 14484 14654 14655
refl 14546
law 14657
subst 14594 14544 14484 14656 14658
subst 14550 14551 14492 14592 14659
spec 11064 1 11065
spec 11063 14484 14661
subst 14490 14546 14492 14660 14662
subst 14490 14492 14293 14543 14663
* 216 14295
* 3797 14298
= 14666 11061
= 14298 1
* 216 216
* 3797 3797
= 14670 1
+ 216 14482
spec 3800 14482 13508
* 1 216
+ 13068 14674
* 51 3797
* 5 3797
+ 14676 14677
= 14678 1
+ 216 14674
+ 3797 14677
= 14681 3798
= 14677 1
+ 52 14278
+ 6376 1566
+ 1 1566
= 14685 14686
refl 14684
law 14688
subst 14687 52 1 6379 14689
spec 10964 1 10965
subst 14683 14684 14482 14690 14691
refl 14680
law 14693
subst 14682 14674 14482 14692 14694
+ 1 14677
= 14678 14696
= 14676 1
+ 13048 217
= 14699 1
+ 51 55
+ 51 217
= 14702 216
refl 14701
law 14704
subst 14703 55 1 6687 14705
+ 1 217
= 14699 14707
refl 13069
law 14709
subst 14708 13048 51 13063 14710
subst 14700 14701 216 14706 14711
spec 13070 1 13071
subst 14698 13069 216 14712 14713
refl 14675
law 14715
subst 14697 13068 216 14714 14716
subst 14679 14680 14672 14695 14717
spec 11063 216 14661
subst 14671 14675 14672 14718 14719
subst 14671 14672 14484 14673 14720
* 216 193
* 3797 6
= 14723 11061
refl 14722
law 14725
subst 14724 193 216 13530 14726
* 1 6
= 14298 14728
refl 14295
law 14730
subst 14729 193 216 13530 14731
subst 14668 14722 14669 14727 14732
subst 14668 14669 14484 14721 14733
refl 14665
law 14735
subst 14667 14295 14484 14734 14736
* 1 14298
= 14299 14738
refl 14296
law 14740
subst 14739 193 216 13530 14741
subst 14481 14665 14485 14737 14742
subst 14481 14485 14293 14664 14743
refl 14297
law 14745
subst 14480 14296 14293 14744 14746
subst 14302 14462 14303 14479 14747
subst 14302 14303 14294 14461 14748
subst 14301 14297 14294 14749 14746
+ 51 14482
* 3795 14751
+ 51 3797
+ 51 14486
* 14753 14754
= 14755 1
+ 1 14491
+ 51 14757
+ 14751 14758
+ 5 14493
+ 51 14760
+ 14754 14761
= 14762 1
+ 14482 14758
+ 51 14764
+ 14486 14761
+ 51 14766
= 14767 216
= 14766 1
+ 14278 14758
+ 1 14770
+ 1566 14761
+ 5 14772
= 14773 8
= 14772 1
+ 14278 14757
+ 51 14776
+ 1566 14760
+ 51 14778
= 14779 216
= 14778 1
spec 14515 14491 14516
subst 14781 14509 14291 14520 14782
refl 14777
law 14784
subst 14780 14776 14291 14783 14785
spec 14351 14757 14358
subst 14775 14777 14319 14786 14787
refl 14771
law 14789
subst 14774 14770 14319 14788 14790
spec 14522 14758 14523
subst 14769 14771 14320 14791 14792
subst 14769 14320 14293 14321 14793
refl 14765
law 14795
subst 14768 14764 14293 14794 14796
+ 14754 1
+ 51 14521
= 14798 14799
spec 3801 14482 3802
spec 14800 14758 14801
subst 14763 14765 14294 14797 14802
* 51 14751
* 216 14751
+ 14804 14805
* 51 14754
* 3797 14754
+ 14807 14808
= 14809 1
+ 14751 14805
+ 14754 14808
= 14812 14798
= 14808 1
+ 1 14287
+ 14751 14815
+ 5 14304
+ 14754 14817
= 14818 1
+ 14482 14815
+ 51 14820
+ 14486 14817
+ 51 14822
= 14823 216
= 14822 1
+ 14278 14815
+ 1 14826
+ 1566 14817
+ 5 14828
= 14829 8
spec 14515 14287 14516
refl 14827
law 14832
subst 14830 14826 14491 14831 14833
spec 14522 14815 14523
subst 14825 14827 14757 14834 14835
refl 14821
law 14837
subst 14824 14820 14757 14836 14838
spec 14800 14815 14801
subst 14819 14821 14758 14839 14840
* 1 14751
+ 14804 14842
* 5 14754
+ 14807 14844
= 14845 1
+ 14751 14842
+ 14754 14844
= 14848 14798
= 14844 1
+ 52 14564
+ 6376 14566
= 14852 1
+ 1 14564
+ 5 14566
= 14855 8
refl 14854
law 14857
subst 14856 14564 14287 14573 14858
+ 1 14566
= 14852 14860
refl 14851
law 14862
subst 14861 52 1 6379 14863
subst 14853 14854 14815 14859 14864
spec 10964 14482 10965
subst 14850 14851 14815 14865 14866
refl 14847
law 14868
subst 14849 14842 14815 14867 14869
+ 1 14844
= 14845 14871
= 14807 1
+ 13048 14605
+ 13048 14607
= 14875 1
+ 51 14605
+ 51 14607
= 14878 216
refl 14877
law 14880
subst 14879 14605 14482 14634 14881
= 14875 14638
refl 14874
law 14884
subst 14883 13048 51 13063 14885
subst 14876 14877 14751 14882 14886
spec 13070 14482 13071
subst 14873 14874 14751 14887 14888
refl 14843
law 14890
subst 14872 14804 14751 14889 14891
subst 14846 14847 14816 14870 14892
spec 11063 14751 14661
subst 14814 14843 14816 14893 14894
subst 14814 14816 14758 14841 14895
refl 14811
law 14897
subst 14813 14805 14758 14896 14898
+ 1 14808
= 14809 14900
refl 14806
law 14902
subst 14901 14804 14751 14889 14903
subst 14810 14811 14759 14899 14904
* 14753 1
+ 55 11061
= 14906 14907
spec 11064 216 11065
spec 14908 14751 14909
subst 14756 14806 14759 14905 14910
subst 14756 14759 14294 14803 14911
* 193 1
s 14913
* 3795 14914
* 14753 14284
= 14916 14906
= 14284 1
+ 14482 51
+ 14486 51
= 14920 1
+ 51 14278
+ 1 14922
spec 12390 14278 12392
+ 14278 51
+ 1 14925
+ 1566 51
+ 5 14927
= 14928 8
= 14349 14686
spec 15 14278 2967
spec 14930 51 14931
refl 14926
law 14933
subst 14929 14925 14922 14932 14934
spec 14522 51 14523
subst 14921 14926 14923 14935 14936
subst 14921 14923 14751 14924 14937
s 14482
= 1 14920
+ 14482 0
s 14941
+ 14486 0
s 14943
= 14944 193
add0 14482
law 14946
refl 14942
law 14948
subst 14945 14941 14482 14947 14949
addS 14482 0
law 14951
subst 14921 14942 14939 14950 14952
refl 14919
law 14954
subst 14940 14919 14939 14953 14955
= 14284 193
= 14283 1
* 216 1
* 3797 5
= 14960 1
+ 55 14278
+ 217 1566
= 14963 14686
refl 14962
law 14965
subst 14964 55 1 6687 14966
spec 11063 1 14661
subst 14961 14962 14482 14967 14968
= 14283 64
refl 14913
law 14971
subst 14970 193 216 13530 14972
subst 14958 14959 14482 14969 14973
refl 14914
law 14975
subst 14957 14913 14482 14974 14976
subst 14918 14939 14919 14956 14977
subst 14918 14919 14751 14938 14978
refl 14915
law 14980
subst 14917 14914 14751 14979 14981
* 1 14284
= 14285 14983
s 193
= 7700 1
+ 216 51
+ 3797 51
= 14988 1
+ 51 5492
+ 51 13484
= 14991 216
refl 14990
law 14993
subst 14992 5492 216 13513 14994
spec 3800 51 13508
subst 14989 14990 3795 14995 14996
s 216
= 1 14988
+ 216 0
s 15000
+ 3797 0
s 15002
= 15003 193
add0 216
law 15005
refl 15001
law 15007
subst 15004 15000 216 15006 15008
addS 216 0
law 15010
subst 14989 15001 14998 15009 15011
refl 14987
law 15013
subst 14999 14987 14998 15012 15014
= 7700 193
refl 14985
law 15017
subst 15016 193 216 13530 15018
subst 14986 14998 14987 15015 15019
subst 14986 14987 3795 14997 15020
* 14985 14914
refl 15022
law 15023
subst 14984 14985 3795 15021 15024
subst 14286 14915 14752 14982 15025
subst 14286 14752 14294 14912 15026
subst 14286 14294 14297 14750 15027
subst 14281 193 5 14282 15028
mp 14274 14275 15029
intro 15030
mp 14271 2967 15031
intro 15032
gen 15033
mp 196 14264 15034
intro 15035
dne 15036
intro 15037
gen 15038
mp 1574 14262 15039
intro 15040
spec 198 1 2967
= 0 1
imp 15043 89
imp 1472 15044
spec 189 0 2967
spec 15045 1 15046
mp 1472 15047 2967
subst 3453 1 0 2967 5797
mp 15043 15048 15049
intro 15050
mp 192 15042 15051
intro 15052
gen 15053
mp 1565 15041 15054
intro 15055
imp 1552 89
all 15057
= 9446 17
imp 15059 89
all 15060
imp 15061 89
imp 15062 89
imp 1822 15063
imp 15064 89
imp 15065 89
all 15066
imp 15067 89
* 193 5
spec 1542 15069 2967
spec 15068 17 15070
imp 1830 89
all 15072
imp 15073 89
spec 15072 1 2967
imp 9453 1830
* 1607 1
+ 15077 5
= 15078 436
imp 15079 89
all 15080
imp 15081 89
imp 15082 89
imp 7128 15083
imp 15084 89
imp 15085 7137
all 15086
= 1545 564
imp 15088 89
all 15089
imp 15090 89
imp 15091 89
imp 330 15092
imp 15093 89
= 564 332
imp 15095 89
all 15096
imp 15097 89
imp 15098 89
imp 330 15099
imp 15100 89
imp 15094 15101
all 15102
all 15103
spec 1556 112 2967
spec 15104 17 15105
spec 15087 5 15106
spec 15076 1 15107
mp 1552 15108 2967
mp 339 15075 15109
intro 15110
mp 15074 2967 15111
intro 15112
gen 15113
mp 15058 15071 15114
intro 15115
dne 15116
gen 15117
gen 15118
gen 15119
mp 1563 15056 15120
intro 15121
mp 1551 2967 9592
intro 15123
dne 15124
mp 330 2967 15125
mp 1549 2967 2967
intro 15127
intro 15128
mp 1551 2967 15129
intro 15130
dne 15131
spec 266 1 2967
= 251 1
= 1 9605
subst 15135 1545 127 2967 9616
subst 15134 1545 332 9617 15136
mp 333 15133 15137
intro 15138
mp 268 2967 15139
intro 15140
gen 15141
mp 1548 15132 15142
intro 15143
dne 15144
mp 336 15126 15145
intro 15146
intro 15147
gen 15148
gen 15149
gen 15150
gen 15151
mp 1557 15122 15152
intro 15153
= 1531 168
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
imp 1529 15159
imp 15160 89
imp 15161 89
all 15162
imp 15163 89
imp 1541 15164
all 15165
= 7 168
imp 15167 89
all 15168
imp 15169 89
+ 14265 5
= 15171 0
imp 15172 89
all 15173
imp 15174 89
imp 15175 89
imp 15170 15176
imp 15177 89
imp 15178 89
all 15179
imp 15180 89
ind 1541
+ 58 0
= 15183 0
imp 15184 89
all 15185
imp 15186 89
imp 15187 89
imp 1463 15188
imp 15189 89
spec 15179 0 2967
mp 1463 2967 13453
* 193 0
+ 15193 0
= 15194 0
spec 15185 0 2967
* 6 0
+ 15197 0
= 15198 1
mul0 193
law 15200
add0 15193
law 15202
subst 15199 15193 0 15201 15203
mp 15195 15196 15204
intro 15205
mp 15187 15192 15206
intro 15207
mp 15190 15191 15208
intro 15209
mp 15181 15182 15210
+ 1777 5
= 15212 232
imp 15213 89
all 15214
imp 15215 89
imp 15216 89
imp 12555 15217
imp 15218 89
imp 15219 89
all 15220
imp 15221 89
mp 1535 2967 2967
intro 15223
intro 15224
mp 1537 2967 15225
intro 15226
dne 15227
+ 9657 5
= 15229 234
imp 15230 89
all 15231
imp 15232 89
imp 15233 89
imp 256 15234
imp 15235 89
imp 15236 89
all 15237
imp 15238 89
= 6 232
imp 15240 89
= 7398 234
imp 15242 89
all 15243
imp 15244 89
+ 1777 168
= 15246 232
imp 15247 89
all 15248
imp 15249 89
imp 15250 89
imp 15245 15251
imp 15252 89
spec 15237 6 2967
imp 13483 89
= 7403 5
imp 15256 89
all 15257
imp 15258 89
imp 15255 15259
imp 7445 15260
spec 210 6 2967
spec 15261 232 15262
mp 8766 15263 2967
mp 15241 15264 2967
mp 15245 2967 15265
+ 1530 6
= 15267 168
spec 15248 1 2967
+ 1774 168
= 15270 1
s 1531
s 9639
= 15273 193
refl 15272
law 15275
subst 15274 1531 17 2967 15276
addS 1530 5
law 15278
subst 15271 15272 168 15277 15279
mp 15268 15269 15280
intro 15281
mp 15250 15266 15282
intro 15283
mp 15253 15254 15284
intro 15285
mp 15239 2967 15286
intro 15287
+ 1777 0
= 15289 232
imp 15290 89
all 15291
imp 15292 89
imp 15293 89
imp 10412 15294
imp 15295 89
spec 15237 0 2967
spec 1463 112 2967
mp 10412 2967 15298
* 232 193
+ 15300 0
= 15301 168
spec 15291 193 2967
+ 10085 0
= 15304 1
+ 1530 232
= 9926 1
+ 64 1
+ 64 168
= 15308 15309
= 1 234
= 1 168
refl 6
law 15313
subst 15312 6 232 2967 15314
refl 232
law 15316
subst 15311 232 6 15315 15317
+ 58 6
refl 15319
law 15320
subst 15310 6 232 15318 15321
subst 15307 15267 168 15280 15322
mulS 232 1
law 15324
add0 15300
law 15326
subst 15305 15300 15306 15325 15327
subst 15305 15306 168 15323 15328
mp 15302 15303 15329
intro 15330
mp 15293 15299 15331
intro 15332
mp 15296 15297 15333
intro 15334
mp 15239 2967 15335
intro 15336
mp 15241 15288 15337
intro 15338
dne 15339
mp 15239 2967 15340
intro 15341
gen 15342
mp 1534 15228 15343
intro 15344
dne 15345
intro 15346
mp 1537 2967 9815
intro 15348
dne 15349
mp 1529 15347 15350
mp 15222 2967 15351
intro 15352
gen 15353
mp 1540 2967 15354
intro 15355
dne 15356
intro 15357
gen 15358
mp 15166 15211 15359
gen 15360
mp 1543 15154 15361
intro 15362
= 8 232
imp 15364 89
all 15365
imp 15366 89
imp 15367 1511
imp 1472 15368
all 15369
imp 15370 1515
imp 15371 89
imp 15372 89
imp 1472 15373
imp 15374 89
imp 15375 89
all 15376
imp 15377 89
imp 1523 15378
all 15379
imp 1361 89
all 15381
imp 15382 89
imp 15383 1511
imp 1472 15384
all 15385
imp 15386 200
imp 15387 89
imp 15388 89
imp 1472 15389
imp 15390 89
imp 15391 89
all 15392
imp 15393 89
ind 1523
= 59 168
imp 15396 89
all 15397
imp 15398 89
imp 15383 15399
imp 1472 15400
all 15401
imp 102 89
imp 15402 15403
imp 15404 89
imp 15405 89
imp 1463 15406
imp 15407 89
spec 15392 193 2967
imp 5022 89
all 15410
imp 15411 89
spec 181 0 2967
imp 108 1472
imp 1468 15414
all 15415
spec 125 51 2967
spec 15416 1 15417
spec 15415 0 15418
mp 1472 15419 2967
mp 15383 15420 2967
mp 15412 15413 15421
intro 15422
dne 15423
intro 15424
intro 15425
gen 15426
mp 15402 2967 15427
mp 102 15428 9428
intro 15429
mp 15405 15192 15430
intro 15431
mp 15408 15409 15432
intro 15433
mp 15394 15395 15434
= 8 234
imp 15436 89
all 15437
imp 15438 89
imp 15439 1511
imp 1472 15440
all 15441
imp 1841 89
imp 15442 15443
imp 15444 89
imp 15445 89
imp 1472 15446
imp 15447 89
imp 15448 89
all 15449
imp 15450 89
* 5 168
= 216 15452
imp 15453 89
all 15454
imp 15455 89
* 17 232
= 59 15457
imp 15458 89
all 15459
imp 15460 89
imp 15367 15461
imp 1472 15462
all 15463
= 113 15452
imp 15465 89
all 15466
imp 15467 89
imp 15468 89
imp 15464 15469
imp 15470 89
imp 15471 89
imp 15456 15472
imp 15473 89
spec 15449 14728 2967
= 216 168
imp 15476 89
all 15477
imp 15478 89
spec 1479 1 2967
spec 1478 6 15480
mp 1472 15481 2967
spec 1463 5 2967
mp 15479 15482 15483
mp 15456 2967 15484
imp 15312 89
= 70 112
imp 15487 89
all 15488
imp 15489 89
= 70 148
imp 15491 89
all 15492
imp 15493 89
imp 15490 15494
spec 1492 1 2967
spec 1491 5 15496
spec 15495 168 15497
imp 1590 1642
imp 1472 15499
spec 15500 1 2967
mp 1472 15501 2967
spec 1494 17 12761
spec 209 168 10191
mp 15367 15504 2967
mp 15486 15505 2967
mp 1529 15503 15506
mp 1507 15502 15507
mp 1511 15498 15508
mp 15461 2967 15509
intro 15510
= 64 15452
spec 15459 5 2967
= 12880 15457
subst 3453 1 168 2967 5797
* 1 232
= 1530 15516
spec 66 168 2967
spec 15517 5 15518
subst 15514 168 1 15515 15519
mp 15512 15513 15520
intro 15521
mp 15461 2967 15522
intro 15523
mp 15486 15511 15524
intro 15525
dne 15526
intro 15527
intro 15528
gen 15529
mp 15464 2967 15530
= 8 15452
imp 15532 89
all 15533
imp 15534 89
spec 8552 1 8553
spec 10358 14728 15536
mp 121 15537 2967
spec 1502 1 2967
spec 1501 6 15539
mp 15479 15540 15483
mp 15535 15538 15541
mp 15468 15531 15542
intro 15543
mp 15471 15485 15544
intro 15545
mp 15474 15475 15546
intro 15547
intro 15548
mp 121 2967 2967
intro 15550
intro 15551
mp 1516 2967 15552
intro 15553
dne 15554
mp 121 15549 15555
intro 15556
mp 1514 2967 2967
intro 15558
intro 15559
mp 1516 2967 15560
intro 15561
dne 15562
mp 1514 15557 15563
intro 15564
mp 1517 2967 2967
intro 15566
intro 15567
mp 1519 2967 15568
intro 15569
dne 15570
mp 1517 15565 15571
intro 15572
mp 1519 2967 8727
intro 15574
dne 15575
mp 1472 15573 15576
intro 15577
mp 1520 15578 2967
mp 15451 2967 15579
intro 15580
gen 15581
mp 1522 2967 15582
intro 15583
dne 15584
intro 15585
gen 15586
mp 15380 15435 15587
gen 15588
mp 1525 15363 15589
intro 15590
+ 10899 1
= 15592 69
imp 15593 89
all 15594
imp 15595 89
= 25 10899
imp 15597 89
all 15598
imp 15599 89
= 113 11744
imp 15601 89
all 15602
imp 15603 89
+ 11744 1
= 15605 5
imp 15606 89
all 15607
imp 15608 89
imp 15609 121
imp 15604 15610
spec 10359 6376 10360
spec 15611 59 15612
= 5 6376
spec 10198 6376 10199
= 1 10899
refl 6376
law 15617
subst 15616 6376 5 10922 15618
mp 15614 15615 15619
mp 15600 15613 15620
= 15605 148
imp 15622 89
all 15623
imp 15624 89
imp 1472 15625
imp 5999 15626
= 147 11755
imp 15628 89
all 15629
imp 15630 89
imp 108 15631
imp 6076 15632
all 15633
= 297 112
imp 15635 89
all 15636
imp 15637 89
* 251 17
+ 15639 1
= 15640 148
imp 15641 89
all 15642
imp 15643 89
imp 108 15644
imp 15638 15645
all 15646
all 15647
spec 157 5 2967
spec 15648 5 15649
spec 15634 51 15650
spec 15627 1 15651
mp 5876 15652 8760
mp 1472 15653 2967
mp 15596 15621 15654
intro 15655
gen 15656
gen 15657
mp 1503 15591 15658
intro 15659
+ 13486 1
= 15661 13484
imp 15662 89
all 15663
imp 15664 89
= 11623 18
imp 15666 89
all 15667
imp 15668 89
imp 15669 10356
all 15670
spec 166 5 2967
spec 15671 1 15672
spec 164 51 15673
= 169 13484
imp 15675 89
all 15676
imp 15677 89
= 15661 168
imp 15679 89
all 15680
imp 15681 89
+ 11907 1
= 15683 232
imp 15684 89
all 15685
imp 15686 89
= 15683 5
imp 15688 89
all 15689
imp 15690 89
imp 7445 15691
imp 15687 15692
+ 11073 1
= 15694 17
imp 15695 89
all 15696
imp 15697 89
= 15694 5
imp 15699 89
all 15700
imp 15701 89
imp 108 15702
imp 15698 15703
all 15704
spec 125 13484 2967
spec 15705 6 15706
spec 15693 5492 15707
= 13484 6
imp 13488 15691
spec 110 13484 2967
spec 15710 6 15711
subst 15312 6 3797 13501 15314
subst 13488 3797 6 15713 13485
mp 15709 15712 15714
mp 15682 15708 15715
= 7 13484
imp 15717 89
all 15718
imp 15719 89
= 233 168
imp 15721 89
all 15722
imp 15723 89
imp 186 7445
imp 15724 15725
spec 8809 193 8810
spec 15726 5492 15727
mp 173 15728 2967
= 193 5492
imp 13511 186
spec 110 193 2967
spec 15731 5492 15732
subst 13514 5492 216 13513 13528
subst 13511 216 5492 15734 13530
mp 15730 15733 15735
mp 15720 15729 15736
mp 15678 15716 15737
mp 15665 15674 15738
intro 15739
gen 15740
gen 15741
mp 1496 15660 15742
intro 15743
= 11403 1575
imp 15745 89
all 15746
imp 15747 89
* 112 64
= 15749 69
spec 15746 64 2967
* 127 11555
= 15752 1
* 1481 5
* 11755 17
= 15755 12880
refl 15754
law 15757
subst 15756 1481 17 2967 15758
= 1 15755
spec 12263 1 12264
spec 11790 5 15761
subst 15760 15754 15749 15762 15758
subst 15753 15754 69 15759 15763
mp 15750 15751 15764
intro 15765
mp 15748 2967 15766
intro 15767
gen 15768
mp 1484 2967 15769
intro 15770
dne 15771
intro 15772
gen 15773
gen 15774
gen 15775
mp 1493 15744 15776
intro 15777
+ 13048 1
= 15779 69
imp 15780 89
all 15781
imp 15782 89
= 216 13048
imp 15784 89
all 15785
imp 15786 89
= 15779 5
imp 15788 89
all 15789
imp 15790 89
imp 15791 1472
imp 15787 15792
spec 15416 13048 15417
spec 15793 59 15794
= 51 13048
= 51 1
imp 15797 1472
spec 110 51 2967
spec 15798 13048 15799
= 1 13048
refl 13048
law 15802
subst 15801 13048 51 13063 15803
mp 15796 15800 15804
mp 15787 15795 15805
= 15779 148
imp 15807 89
all 15808
imp 15809 89
imp 1472 15810
imp 1704 15811
= 10423 11755
imp 15813 89
all 15814
imp 15815 89
imp 108 15816
imp 1586 15817
all 15818
spec 10438 5 10439
spec 15819 51 15820
spec 15812 1 15821
mp 1468 15822 2967
mp 1472 15823 2967
mp 15783 15806 15824
intro 15825
intro 15826
gen 15827
gen 15828
mp 1480 15778 15829
intro 15830
imp 97 1463
spec 175 0 2967
spec 15832 1 15833
mp 97 15834 12537
gen 15835
mp 1464 15831 15836
intro 15837
= 51 312
imp 15839 89
all 15840
imp 15841 89
imp 15842 89
imp 311 15843
imp 15844 89
= 51 332
imp 15846 89
all 15847
imp 15848 89
imp 15849 89
imp 330 15850
imp 15851 89
= 51 351
imp 15853 89
all 15854
imp 15855 89
imp 15856 89
imp 349 15857
imp 15858 89
imp 15852 15859
imp 1444 15860
all 15861
all 15862
imp 15845 89
imp 15863 15864
imp 15865 89
imp 15866 89
imp 15845 15867
imp 15868 89
imp 15869 89
all 15870
imp 15871 89
spec 1457 51 2967
s 13048
= 307 15874
imp 15875 89
all 15876
imp 15877 89
* 1 15874
+ 15879 51
= 51 15880
imp 15881 89
all 15882
imp 15883 89
imp 15884 89
imp 15878 15885
imp 15886 89
* 168 51
s 15888
= 7 15889
imp 15890 89
all 15891
imp 15892 89
* 1 15889
+ 15894 5
= 51 15895
imp 15896 89
all 15897
imp 15898 89
imp 15899 89
imp 15893 15900
imp 15901 89
* 343 51
s 15903
= 342 15904
imp 15905 89
all 15906
imp 15907 89
* 1 15904
+ 15909 340
= 51 15910
imp 15911 89
all 15912
imp 15913 89
imp 15914 89
imp 15908 15915
imp 15916 89
imp 15902 15917
imp 1444 15918
all 15919
all 15920
imp 15887 89
imp 15921 15922
imp 15923 89
imp 15924 89
imp 15887 15925
imp 15926 89
spec 15870 51 2967
+ 306 0
= 15929 15874
spec 15876 0 2967
= 15929 1
= 1 15874
= 15874 1
= 15874 193
refl 15874
law 15936
subst 15935 13048 51 13063 15937
subst 15934 306 3754 4027 15938
subst 15933 15874 3754 15939 15937
= 15929 13516
refl 15929
law 15942
subst 15941 306 3754 4027 15943
subst 15932 3997 3754 4001 15944
subst 15932 3754 15874 15940 15945
mp 15930 15931 15946
intro 15947
mp 15878 2967 15948
* 0 15874
+ 15950 51
= 51 15951
spec 15882 0 2967
= 1 15951
= 15951 1
+ 0 51
spec 3 51 2967
= 15951 5492
= 15950 1
* 0 3754
spec 49 3754 2967
= 15950 48
refl 15950
law 15963
subst 15962 15874 3754 15939 15964
subst 15959 15960 0 15961 15965
refl 15951
law 15967
subst 15958 15950 0 15966 15968
subst 15955 15956 51 15957 15969
subst 15954 15951 51 15970 15968
mp 15952 15953 15971
intro 15972
mp 15884 15949 15973
intro 15974
mp 15887 2967 15975
mp 15921 2967 8822
mp 15887 15977 15975
intro 15978
mp 15924 15976 15979
intro 15980
mp 15927 15928 15981
intro 15982
mp 15872 15873 15983
intro 15984
mp 1459 15838 15985
intro 15986
intro 2967
mp 1440 15987 15988
intro 15989
mp 1184 15990 15988
intro 15991
mp 1051 15992 15988
intro 15993
mp 844 15994 15988
intro 15995
spec 8809 1 8810
spec 12531 5 15997
spec 7681 1 7682
mp 108 15999 2967
mp 187 16000 2967
mp 186 15998 16001
mp 204 16002 2967
mp 5871 8796 16003
intro 16004
dne 16005
intro 16006
intro 16007
gen 16008
gen 16009
mp 215 15996 16010
intro 16011
mp 192 15042 2967
spec 1186 1 2967
+ 234 5
= 16015 1
= 1 133
refl 135
law 16018
subst 16017 135 17 2967 16019
subst 10714 17 135 16020 10721
= 16015 128
+ 51 8559
+ 112 193
+ 127 6
= 1 16025
= 16025 1
+ 112 216
+ 127 3797
= 16029 1
+ 51 113
+ 51 8375
= 16032 216
spec 11297 1 11298
refl 16031
law 16035
subst 16033 113 8559 16034 16036
+ 127 216
+ 51 128
= 16038 16039
spec 11309 51 11310
spec 16040 1 16041
subst 16030 16031 16023 16037 16042
= 16025 128
refl 16024
law 16045
subst 16044 193 216 13530 16046
subst 16027 16028 16023 16043 16047
subst 16026 16024 16023 16048 16046
+ 4609 1
+ 5024 5
= 16051 1
+ 5024 1
= 16053 16039
spec 3801 112 3802
spec 16054 1 16055
subst 16052 16031 16023 16037 16056
= 16015 13
refl 233
law 16059
subst 16058 232 4609 11924 16060
subst 16016 16050 16023 16057 16061
subst 16016 16023 16024 16049 16062
subst 16022 193 5 14282 16063
subst 16016 135 17 16021 16064
mp 12526 16014 16065
intro 16066
mp 1188 2967 16067
intro 16068
gen 16069
mp 196 16013 16070
intro 16071
dne 16072
mp 12529 2967 16073
intro 16074
= 112 113
= 1 6030
refl 5930
law 16078
subst 16077 5930 17 13899 16079
subst 16076 0 1 15049 16080
subst 2991 25 5 2967 16081
mp 37 2967 16082
intro 16083
dne 16084
mp 12529 2967 16085
intro 16086
mp 192 16075 16087
intro 16088
dne 16089
mp 12529 2967 16090
intro 16091
gen 16092
mp 107 2967 16093
intro 16094
dne 16095
intro 16096
intro 16097
gen 16098
gen 16099
mp 211 16012 16100
intro 16101
imp 186 89
= 8 168
imp 16104 89
all 16105
imp 16106 89
imp 16103 16107
all 16108
imp 206 16109
all 16110
imp 97 89
imp 16112 15383
all 16113
ind 206
mp 97 2967 12537
intro 16116
dne 16117
intro 16118
gen 16119
mp 16114 16115 16120
= 25 232
imp 16122 89
all 16123
imp 16124 89
spec 175 1 2967
spec 174 17 16126
imp 15443 1590
spec 16128 1 2967
= 400 6
imp 16130 89
all 16131
imp 16132 89
imp 1841 16133
spec 175 17 2967
spec 16134 1 16135
mp 121 16136 2967
subst 8806 193 5 14282 16137
mp 12529 2967 16138
intro 16139
mp 1515 16129 16140
mp 1507 16127 16141
subst 15439 193 5 14282 16142
mp 16125 2967 16143
intro 16144
gen 16145
mp 196 16013 16146
intro 16147
dne 16148
mp 16107 2967 16149
intro 16150
spec 97 6 2967
subst 15367 0 1 15049 16152
mp 16107 2967 16153
intro 16154
mp 192 16151 16155
intro 16156
dne 16157
intro 16158
gen 16159
intro 16160
gen 16161
mp 16111 16121 16162
mp 207 16102 16163
intro 16164
= 193 0
imp 16166 89
= 6 193
imp 16168 89
all 16169
imp 16170 89
imp 16167 16171
imp 198 16172
all 16173
= 0 0
imp 16175 89
= 0 193
imp 16177 89
all 16178
imp 16179 89
imp 16176 16180
ind 198
refl 0
law 16183
mp 16175 2967 16184
intro 16185
dne 16186
intro 16187
mp 16181 16182 16188
= 193 193
spec 16169 1 2967
refl 193
law 16192
mp 16190 16191 16193
intro 16194
intro 16195
intro 16196
gen 16197
mp 16174 16189 16198
mp 199 16165 16199
intro 16200
mp 186 15998 2967
spec 110 1 2967
spec 109 5 16203
subst 3000 5 1 2967 3449
mp 3453 16204 16205
mp 204 16202 16206
mp 5871 8796 16207
intro 16208
intro 16209
gen 16210
gen 16211
mp 190 16201 16212
intro 16213
nz 1
law 16215
+ 5 193
= 16217 5928
+ 1 6
= 16219 13516
= 6 0
imp 16220 16221
+ 1 168
= 16223 13
= 168 5
imp 16224 16225
all 16226
spec 46 193 2967
spec 16227 0 16228
spec 16222 5 16229
+ 17 6
= 16231 1
= 1 5930
refl 5928
law 16234
subst 16233 5928 5 6371 16235
subst 13467 5 5928 16236 2967
+ 17 3797
= 16238 1
+ 17 216
= 16240 13477
spec 11150 51 11151
spec 16241 1 16242
subst 16239 3799 13464 13475 16243
= 16231 25
refl 16217
law 16246
subst 16245 193 216 13530 16247
subst 16232 12389 13464 16244 16248
subst 16232 13464 7 13506 16249
subst 16232 7 5928 16237 16250
mp 16218 16230 16251
mp 16166 16216 16252
mp 89 2967 16253
intro 16254
gen 16255
mp 179 2967 16256
intro 16257
dne 16258
intro 16259
gen 16260
mp 182 16214 16261
intro 16262
spec 15722 1 2967
+ 232 5
= 16265 193
= 1 135
refl 25
law 16268
subst 16267 25 5 2967 16269
subst 3000 5 25 16270 3449
= 16265 1
+ 51 42
s 25
s 135
= 1 16275
= 16275 1
+ 42 51
+ 5 112
+ 16279 51
= 16280 1
+ 1 13468
spec 12390 17 12392
+ 1 13486
+ 5 11907
= 16285 8
refl 16284
law 16287
subst 16286 13486 13468 13894 16288
+ 16279 1
= 16290 11148
spec 22 17 10846
spec 16291 51 16292
subst 16281 16284 16282 16289 16293
subst 16281 16282 16273 16283 16294
s 42
= 1 16280
+ 42 0
s 16298
+ 16279 0
s 16300
= 16301 193
add0 42
law 16303
refl 16299
law 16305
subst 16302 16298 42 16304 16306
addS 42 0
law 16308
subst 16281 16299 16296 16307 16309
refl 16278
law 16311
subst 16297 16278 16296 16310 16312
= 16275 193
spec 8560 1 8561
refl 16274
law 16316
subst 16314 25 42 16315 16317
subst 16277 16296 16278 16313 16318
subst 16277 16278 16273 16295 16319
subst 16276 16274 16273 16320 16317
+ 4609 5
= 16322 1
+ 51 135
= 16324 216
refl 13477
law 16326
subst 16325 25 42 16315 16327
= 16050 16031
spec 3801 17 3802
spec 16329 1 16330
subst 16323 13477 16273 16328 16331
= 16265 13
refl 169
law 16334
subst 16333 168 13468 13909 16335
subst 16272 13476 16273 16332 16336
subst 16272 16273 16274 16321 16337
subst 16266 25 5 16271 16338
mp 170 16264 16339
intro 16340
mp 15724 2967 16341
intro 16342
gen 16343
mp 107 2967 16344
intro 16345
dne 16346
intro 16347
gen 16348
gen 16349
mp 176 16263 16350
intro 16351
spec 130 1 2967
+ 113 5
= 16354 18
= 11623 113
= 8375 112
imp 16356 16357
= 8244 8
= 8243 5
imp 16359 16360
all 16361
spec 40 113 2967
spec 16362 17 16363
spec 16358 5 16364
+ 8375 17
= 16366 1
+ 1 16279
+ 133 5
= 1 16369
= 16369 1
+ 17 127
+ 16372 5
= 16373 1
+ 5 8559
spec 32 112 11166
+ 17 8375
= 16377 25
refl 11148
law 16379
subst 16378 113 8559 16034 16380
+ 16372 1
+ 17 128
= 16382 16383
spec 10803 112 10804
spec 16384 1 16385
subst 16374 11148 16375 16381 16386
subst 16374 16375 16368 16376 16387
= 16369 13
spec 11297 5 11298
refl 159
law 16391
subst 16389 135 16279 16390 16392
subst 16371 16290 16368 16388 16393
subst 16370 159 16368 16394 16392
+ 8559 5
+ 5 127
+ 16397 17
= 16398 1
+ 1 135
+ 5 133
= 16401 8
refl 16400
law 16403
subst 16402 135 16279 16390 16404
+ 16397 1
= 16406 11318
spec 22 112 10846
spec 16407 5 16408
subst 16399 16400 16368 16405 16409
= 16366 42
refl 16354
law 16412
subst 16411 113 8559 16034 16413
subst 16367 16396 16368 16410 16414
subst 16367 16368 159 16395 16415
subst 16367 159 18 2967 16416
mp 16355 16365 16417
mp 114 16353 16418
intro 16419
mp 132 2967 16420
intro 16421
gen 16422
mp 162 2967 16423
intro 16424
dne 16425
intro 16426
gen 16427
gen 16428
gen 16429
mp 167 16352 16430
intro 16431
* 251 112
+ 16433 1
= 16434 146
imp 16435 89
all 16436
imp 16437 89
* 436 127
+ 16439 1
= 16440 16433
imp 16441 89
all 16442
imp 16443 89
+ 11531 11403
+ 16433 16445
= 16446 146
spec 16442 16445 2967
+ 11556 64
+ 16439 16449
= 16450 12047
= 1 10684
refl 1686
law 16453
subst 16452 1686 127 2967 16454
subst 9607 127 1686 16455 9609
* 10684 5
+ 11556 16457
+ 16439 16458
* 10684 1
= 16459 16460
= 1 8375
refl 113
law 16463
subst 16462 113 17 2967 16464
subst 10714 17 113 16465 10721
= 16459 1
+ 11531 11671
+ 10727 16468
+ 64 16469
* 1686 113
* 10684 8375
= 1 16472
= 16472 1
+ 5 251
* 16475 8559
+ 17 436
* 16477 16397
= 16478 1
+ 64 11531
+ 10727 11671
+ 16480 16481
+ 11555 11556
* 127 436
+ 10746 16484
+ 16483 16485
= 16486 1
+ 11531 16481
+ 64 16488
+ 11556 16485
+ 11555 16490
= 16491 11574
+ 11556 10773
+ 10746 12912
= 16493 16494
spec 13953 10727 13954
spec 16495 11671 16496
refl 16489
law 16498
subst 16492 16488 16469 16497 16499
+ 16483 1
+ 11555 12912
= 16501 16502
spec 11691 11531 11692
spec 16503 16481 16504
subst 16487 16489 16470 16500 16505
* 5 8559
* 251 8559
+ 16507 16508
* 17 16397
* 436 16397
+ 16510 16511
= 16512 1
+ 16480 16508
+ 16483 16511
= 16515 16501
= 16511 1
+ 11058 16433
+ 11377 16439
= 16519 1
+ 10727 16433
+ 10746 16439
= 16522 10773
spec 11384 112 11385
refl 16521
law 16525
subst 16523 16433 11671 16524 16526
+ 1 16439
= 16519 16528
refl 16518
law 16530
subst 16529 11058 10727 11386 16531
subst 16520 16521 16481 16527 16532
* 436 8
+ 11377 11383
= 16534 16535
* 564 8
* 564 5
+ 16538 14097
= 16537 16539
all 16540
spec 74 251 2967
spec 16541 1 16542
spec 16536 112 16543
subst 16517 16518 16481 16533 16544
refl 16514
law 16546
subst 16516 16508 16481 16545 16547
+ 1 16511
= 16512 16549
= 16510 1
+ 59 11531
+ 69 11556
= 16553 13773
refl 16552
law 16555
subst 16554 59 64 12968 16556
spec 10913 1 10914
spec 72 112 16558
subst 16551 16552 16480 16557 16559
refl 16509
law 16561
subst 16550 16507 16480 16560 16562
subst 16513 16514 16482 16548 16563
* 16477 1
+ 70 11383
= 16565 16566
* 135 1
+ 1481 59
= 16568 16569
all 16570
spec 80 5 2967
spec 16571 251 16572
spec 16567 8559 16573
subst 16479 16509 16482 16564 16574
subst 16479 16482 16470 16506 16575
* 16475 113
* 16477 8375
= 16578 16565
refl 16577
law 16580
subst 16579 113 8559 16034 16581
* 1 8375
= 16472 16583
spec 11006 5 11007
refl 16471
law 16586
subst 16584 1686 16475 16585 16587
subst 16474 16577 16476 16582 16588
subst 16474 16476 16470 16576 16589
subst 16473 16471 16470 16590 16587
+ 10727 11531
+ 64 16592
+ 11671 16593
+ 10746 11556
+ 11555 16595
+ 16484 16596
= 16597 1
+ 11671 16592
+ 64 16599
+ 16484 16595
+ 11555 16601
= 16602 11574
= 16601 1
+ 11671 11531
+ 10727 16605
+ 16484 11556
+ 10746 16607
= 16608 10773
+ 16484 1
+ 1 16484
= 16610 16611
spec 15 11671 2967
spec 16612 11531 16613
refl 16606
law 16615
subst 16609 16605 16468 16614 16616
+ 16484 10773
+ 10746 16610
= 16618 16619
* 251 564
+ 16621 8
+ 16621 1
+ 5 16623
= 16622 16624
all 16625
spec 34 11671 2967
spec 16626 10727 16627
spec 16620 11531 16628
subst 16604 16606 16469 16617 16629
refl 16600
law 16631
subst 16603 16599 16469 16630 16632
+ 16484 11574
+ 11555 16610
= 16634 16635
spec 16626 64 16627
spec 16636 16592 16637
subst 16598 16600 16470 16633 16638
* 1686 1
+ 11531 16640
+ 11671 16641
+ 16484 16458
= 16643 16610
= 16458 1
+ 64 10727
+ 11531 16646
+ 11555 10746
+ 11556 16648
= 16649 1
+ 11531 10727
+ 64 16651
+ 11556 10746
+ 11555 16653
= 16654 11574
spec 13774 10727 13775
refl 16652
law 16657
subst 16655 16651 16592 16656 16658
+ 11556 11574
= 16660 16502
spec 13953 64 13954
spec 16661 10727 16662
subst 16650 16652 16593 16659 16663
= 16458 12912
= 16457 1
* 16475 1
* 16477 5
= 16668 1
+ 59 11058
+ 69 11377
= 16671 1
+ 64 11058
+ 11555 11377
= 16674 11574
refl 16673
law 16676
subst 16675 11058 10727 11386 16677
= 16671 11390
refl 16670
law 16680
subst 16679 59 64 12968 16681
subst 16672 16673 16646 16678 16682
spec 16567 1 16573
subst 16669 16670 16646 16683 16684
= 16457 64
refl 16640
law 16687
subst 16686 1686 16475 16585 16688
subst 16666 16667 16646 16685 16689
refl 16641
law 16691
subst 16665 16640 16646 16690 16692
subst 16645 16647 16593 16664 16693
refl 16642
law 16695
subst 16644 16641 16593 16694 16696
+ 1 16458
= 16459 16698
+ 16433 16641
refl 16700
law 16701
subst 16699 16433 11671 16524 16702
subst 16467 16642 16594 16697 16703
subst 16467 16594 16470 16639 16704
subst 16467 16470 16471 16591 16705
subst 16461 113 17 16466 16706
subst 16451 1686 127 16456 16707
mp 16447 16448 16708
intro 16709
mp 16444 2967 16710
intro 16711
gen 16712
mp 116 2967 16713
intro 16714
dne 16715
mp 16438 2967 16716
intro 16717
gen 16718
mp 131 2967 16719
intro 16720
dne 16721
intro 16722
intro 16723
gen 16724
gen 16725
gen 16726
gen 16727
mp 158 16432 16728
intro 16729
+ 2017 1
= 16731 133
imp 16732 89
all 16733
imp 16734 89
+ 6862 1
= 16736 2017
imp 16737 89
all 16738
imp 16739 89
+ 2017 8
= 16741 133
spec 16738 8 2967
+ 6862 18
= 16744 8559
+ 10684 1
= 16744 16746
= 16744 1
+ 112 251
+ 5 16749
+ 1 16750
+ 1686 113
+ 10684 8375
= 1 16753
= 16753 1
+ 16475 8559
+ 16477 16397
= 16757 1
+ 1 16749
+ 5 16759
spec 32 16749 11166
+ 251 8559
+ 5 16762
+ 436 16397
+ 17 16764
= 16765 25
= 16764 1
+ 1 2017
+ 5 6862
= 16769 8
spec 11006 112 11007
refl 16768
law 16772
subst 16770 2017 16749 16771 16773
+ 436 8
+ 5 714
= 16775 16776
+ 564 8
+ 5 6222
= 16778 16779
all 16780
spec 34 251 2967
spec 16781 1 16782
spec 16777 112 16783
subst 16767 16768 16759 16774 16784
refl 16763
law 16786
subst 16766 16762 16759 16785 16787
+ 16477 1
+ 17 714
= 16789 16790
spec 10803 251 10804
spec 16791 8559 16792
subst 16758 16763 16760 16788 16793
subst 16758 16760 16751 16761 16794
+ 16475 113
+ 16477 8375
= 16797 16789
refl 16796
law 16799
subst 16798 113 8559 16034 16800
+ 1 8375
= 16753 16802
refl 16752
law 16804
subst 16803 1686 16475 16585 16805
subst 16755 16796 16756 16801 16806
subst 16755 16756 16751 16795 16807
subst 16754 16752 16751 16808 16805
+ 16749 13
+ 127 436
+ 16811 10855
= 16812 1
+ 1 16475
+ 112 16814
+ 5 16477
+ 127 16816
= 16817 1
+ 112 16475
+ 1 16819
+ 127 16477
+ 5 16821
= 16822 8
+ 127 25
= 16824 16383
spec 11309 5 11310
spec 16825 251 16826
refl 16820
law 16828
subst 16823 16819 16750 16827 16829
spec 11319 16475 11320
subst 16818 16820 16751 16830 16831
+ 251 13
+ 112 16833
+ 436 10855
+ 127 16835
= 16836 128
= 16835 1
+ 1 1686
+ 5 10684
= 16840 8
refl 16839
law 16842
subst 16841 1686 16475 16585 16843
spec 16777 5 16783
subst 16838 16839 16814 16844 16845
refl 16834
law 16847
subst 16837 16833 16814 16846 16848
+ 16811 1
+ 127 714
= 16850 16851
+ 1686 1
= 16853 11306
all 16854
spec 23 112 2967
spec 16855 251 16856
spec 16852 13 16857
subst 16813 16834 16815 16849 16858
subst 16813 16815 16751 16832 16859
+ 16749 8
+ 16811 18
= 16862 16850
refl 16861
law 16864
subst 16863 8 13 11108 16865
+ 1 18
= 16744 16867
refl 16741
law 16869
subst 16868 2017 16749 16771 16870
subst 16748 16861 16810 16866 16871
subst 16748 16810 16751 16860 16872
subst 16748 16751 16752 16809 16873
subst 16747 113 17 16466 16874
subst 16745 1686 127 16456 16875
mp 16742 16743 16876
intro 16877
mp 16740 2967 16878
intro 16879
gen 16880
mp 116 2967 16881
intro 16882
dne 16883
mp 16735 2967 16884
intro 16885
gen 16886
mp 131 2967 16887
intro 16888
dne 16889
intro 16890
intro 16891
gen 16892
gen 16893
gen 16894
gen 16895
mp 145 16730 16896
intro 16897
= 11317 17
spec 15636 8 2967
+ 251 18
= 16901 1
= 16901 13
= 1 8243
subst 16904 8375 112 2967 8382
refl 112
law 16906
subst 12716 112 8375 16905 16907
+ 1 16397
+ 8243 5
= 1 16910
= 16910 1
+ 8556 5
= 16913 1
+ 5 9641
spec 32 127 11166
+ 17 1686
= 16917 25
spec 11074 1 11075
refl 11318
law 16920
subst 16918 128 9641 16919 16921
+ 8556 1
+ 17 297
= 16923 16924
spec 10803 127 10804
spec 16925 1 16926
subst 16914 11318 16915 16922 16927
subst 16914 16915 16909 16916 16928
= 16910 13
spec 11074 5 11075
refl 11623
law 16932
subst 16930 8375 16397 16931 16933
subst 16912 16406 16909 16929 16934
subst 16911 11623 16909 16935 16933
+ 127 13
+ 251 10855
= 16938 1
+ 5 8243
= 16940 8
refl 16802
law 16942
subst 16941 8375 16397 16931 16943
all 16777
spec 34 127 2967
spec 16945 1 16946
spec 11308 5 16947
subst 16939 16802 16909 16944 16948
= 16901 297
refl 11317
law 16951
subst 16950 8 13 11108 16952
subst 16902 16937 16909 16949 16953
subst 16902 16909 11623 16936 16954
subst 16903 8375 112 16908 16955
subst 16902 113 17 16466 16956
mp 16899 16900 16957
intro 16958
mp 15638 2967 16959
intro 16960
gen 16961
mp 116 2967 16962
intro 16963
dne 16964
mp 10356 2967 16965
intro 16966
gen 16967
mp 116 2967 16968
intro 16969
dne 16970
intro 16971
intro 16972
gen 16973
gen 16974
gen 16975
mp 126 16898 16976
intro 16977
= 5928 1
spec 106 0 2967
= 5930 1
subst 16981 5 1 2967 6371
mp 16979 16980 16982
intro 16983
intro 16984
gen 16985
gen 16986
mp 111 16978 16987
intro 16988
= 5492 193
spec 100 51 2967
= 1 6
subst 16992 193 216 13530 16193
subst 13515 216 193 16993 13513
mp 16990 16991 16994
intro 16995
gen 16996
mp 103 16989 16997
intro 16998
spec 95 1 2967
spec 3 1 2967
mp 3 17000 17001
intro 17002
gen 17003
mp 98 16999 17004
intro 17005
= 13516 1
spec 90 0 2967
mp 17007 17008 13520
intro 17009
gen 17010
mp 93 17006 17011
intro 17012
* 69 193
* 5 193
* 17 17015
= 17014 17016
imp 84 17017
all 17018
* 59 0
* 1 0
* 5 17021
= 17020 17022
ind 84
* 69 0
= 17025 1
* 5 0
* 17 0
= 17028 70
= 1 17027
mul0 1
law 17031
refl 17021
law 17033
subst 17030 17021 0 17032 17034
refl 17027
law 17036
subst 17029 0 17021 17035 17037
= 1 17028
mul0 5
law 17040
subst 17039 17027 0 17041 17037
subst 15043 17027 17022 17038 17042
mul0 59
law 17044
subst 17026 0 17022 17043 17045
mp 17023 17024 17046
* 1575 6
= 17048 1
+ 82 69
* 1575 5
+ 17051 1575
= 17052 1
+ 83 69
+ 14204 1575
= 17055 1
+ 59 5
* 17 17057
+ 69 17
* 112 17059
= 17060 1481
* 17 6
= 1 17062
mulS 5 1
law 17064
refl 17015
law 17066
subst 17063 17015 17057 17065 17067
refl 17058
law 17069
subst 17061 17057 17015 17068 17070
= 1 17060
+ 69 1
* 112 17073
+ 14204 1481
= 17074 17075
spec 11758 59 11759
spec 17076 5 17077
subst 17072 17058 17054 17078 17070
subst 17056 17058 17016 17071 17079
= 17052 13273
refl 17050
law 17082
subst 17081 82 83 2967 17083
subst 17053 17054 17016 17080 17084
mulS 69 1
law 17086
subst 17049 17050 17016 17085 17087
intro 17088
gen 17089
mp 17019 17047 17090
gen 17091
gen 17092
mp 87 17013 17093
intro 17094
+ 112 17
* 17096 5
= 17097 1
* 1 18
* 5 17096
= 17100 1
+ 12880 64
+ 11531 11555
= 17103 1
+ 70 64
+ 148 11555
+ 148 1
= 17106 17107
spec 66 1 2967
spec 65 5 17109
refl 17105
law 17111
subst 17108 64 59 17110 17112
+ 1 11555
= 17103 17114
spec 65 17 17109
refl 17102
law 17117
subst 17115 12880 70 17116 17118
subst 17104 17105 77 17113 17119
* 5 113
+ 11531 59
= 17121 17122
spec 73 17 10950
spec 17123 5 17124
subst 17101 17102 77 17120 17125
* 17096 1
* 1 17096
= 17127 17128
spec 66 18 2967
spec 17129 1 17130
subst 17098 17099 77 17126 17131
gen 17132
gen 17133
gen 17134
mp 81 17095 17135
intro 17136
* 17 16217
* 17 193
+ 69 17139
= 17138 17140
imp 72 17141
all 17142
* 5 13516
+ 59 17027
= 17144 17145
ind 72
* 17 5928
= 17148 1
= 69 1
+ 59 0
+ 69 0
= 17152 17073
refl 17151
law 17154
subst 17153 0 17027 17042 17155
= 1 17152
add0 59
law 17158
subst 17157 17151 59 17159 17155
subst 17150 17151 17145 17156 17160
= 17148 70
refl 17144
law 17163
subst 17162 13516 1 13520 17164
subst 17149 59 17145 17161 17165
mp 17146 17147 17166
* 112 16231
= 17168 1
* 17 9
* 112 508
= 17171 1
+ 68 17
* 112 18
+ 17174 112
= 17175 1
+ 71 17
+ 1575 148
+ 17178 112
= 17179 1
+ 70 17
+ 69 17181
+ 148 112
+ 1575 17183
+ 1575 1
= 17184 17185
* 112 6
= 1 17187
mulS 17 1
law 17189
refl 17139
law 17191
subst 17188 17139 17181 17190 17192
refl 17182
law 17194
subst 17186 17181 17139 17193 17195
+ 17178 1
+ 1575 17107
= 17197 17198
+ 11526 5
+ 17200 1
+ 11526 8
= 17201 17202
all 17203
spec 23 69 2967
spec 17204 70 17205
spec 17199 17 17206
subst 17180 17182 17140 17196 17207
= 17175 8559
refl 17173
law 17210
subst 17209 68 71 2967 17211
subst 17176 17177 17140 17208 17212
mulS 17 8
law 17214
subst 17172 17173 17140 17213 17215
= 17168 1481
addS 5 1
law 17218
refl 17138
law 17220
subst 17217 16217 9 17219 17221
subst 17169 17170 17140 17216 17222
intro 17223
gen 17224
mp 17143 17167 17225
gen 17226
gen 17227
mp 75 17137 17228
intro 17229
= 17015 15069
imp 65 17231
all 17232
= 17021 48
ind 65
= 17027 1
* 0 5
= 1 17237
spec 49 1 2967
refl 48
law 17240
subst 17238 48 0 17239 17241
subst 17236 0 48 17242 17032
mp 17234 17235 17243
= 17062 1
= 17059 1
+ 64 5
= 1 7697
spec 62 1 2967
spec 61 5 17249
refl 15069
law 17251
subst 17248 15069 17247 17250 17252
= 17059 42
refl 17057
law 17255
subst 17254 59 64 2967 17256
subst 17246 17247 15069 17253 17257
subst 17245 17057 15069 17258 17065
intro 17259
gen 17260
mp 17233 17244 17261
gen 17262
mp 67 17230 17263
intro 17264
* 6 193
+ 17015 193
= 17266 17267
imp 61 17268
all 17269
+ 17021 0
= 15193 17271
ind 61
= 15197 1
+ 17027 0
= 1 17275
add0 17021
law 17277
refl 17271
law 17279
subst 17276 17271 17021 17278 17280
subst 15043 17021 17271 17281 17035
subst 17274 0 17271 17282 15201
mp 17272 17273 17283
* 168 6
= 17285 1
+ 340 168
= 17287 1
+ 60 6
+ 69 5
+ 17290 168
= 17291 1
+ 60 5
s 17293
+ 17290 17
s 17295
= 17296 1
+ 17057 1
s 17298
+ 17059 5
s 17300
= 17301 1
+ 17057 193
+ 17059 6
= 17304 16219
refl 17303
law 17306
subst 17305 17057 17015 17068 17307
= 1 17304
addS 17057 1
law 17310
subst 17309 17303 17299 17311 17307
subst 17302 17303 17267 17308 17312
= 17296 193
+ 17290 1
+ 17073 5
= 17315 17316
+ 1669 1
+ 17185 5
= 17318 17319
all 17320
spec 29 59 2967
spec 17321 1 17322
spec 17317 5 17323
refl 17294
law 17325
subst 17314 17293 17298 17324 17326
subst 17297 17299 17267 17313 17327
addS 60 5
law 17329
subst 17292 17294 17267 17328 17330
= 17287 16223
subst 17332 58 60 2967 15321
subst 17288 17289 17267 17331 17333
mulS 6 1
law 17335
subst 17286 15319 17267 17334 17336
intro 17337
gen 17338
mp 17270 17284 17339
gen 17340
mp 63 17265 17341
intro 17342
* 51 193
= 17344 193
imp 56 17345
all 17346
* 51 0
= 17348 0
ind 56
mul0 51
law 17351
mp 17349 17350 17352
* 51 6
= 17354 1
+ 55 51
+ 217 51
= 17357 1
+ 55 0
s 17359
+ 217 0
s 17361
= 17362 1
s 55
= 218 193
refl 17364
law 17366
subst 17365 55 1 2967 17367
= 17362 193
add0 55
law 17370
refl 17360
law 17372
subst 17369 17359 55 17371 17373
subst 17363 17364 193 17368 17374
addS 55 0
law 17376
subst 17358 17360 193 17375 17377
mulS 51 1
law 17379
subst 17355 17356 193 17378 17380
intro 17381
gen 17382
mp 17347 17353 17383
mp 57 17343 17384
intro 17385
= 6376 1
+ 17021 1
+ 17027 5
= 17389 1
= 17389 13
refl 17388
law 17392
subst 17391 17021 0 17032 17393
subst 17390 2 1 17001 17394
mulS 1 0
law 17396
subst 17387 17388 1 17395 17397
gen 17398
mp 54 17386 17399
intro 17400
* 0 193
= 17402 0
imp 49 17403
all 17404
* 0 0
= 17406 0
ind 49
mul0 0
law 17409
mp 17407 17408 17410
* 0 6
= 17412 1
+ 48 0
+ 17237 0
= 17415 1
add0 48
law 17417
subst 17416 48 0 2967 17418
mulS 0 1
law 17420
subst 17413 17414 0 17419 17421
intro 17422
gen 17423
mp 17405 17411 17424
mp 50 17401 17425
intro 17426
= 113 25
imp 17428 9638
= 128 8
= 127 5
imp 17430 17431
all 17432
spec 40 17 2967
spec 17433 5 17434
spec 17429 1 17435
= 135 1
= 16279 1
spec 14 5 13512
subst 17438 13 8 17439 2967
subst 17437 42 8 17440 16315
mp 36 17436 17441
intro 17442
gen 17443
gen 17444
gen 17445
mp 47 17427 17446
intro 17447
+ 17 193
= 17449 16217
imp 17450 37
imp 38 17451
all 17452
= 5928 13516
imp 17454 104
ind 38
subst 16981 13516 1 13520 2967
subst 7678 5928 1 17457 16236
intro 17458
mp 17455 17456 17459
= 16274 9
inj 25 8
law 17462
+ 112 6
= 17464 1
subst 17465 16217 9 17219 2967
= 1 17464
addS 17 1
law 17468
refl 17449
law 17470
subst 17467 17449 16274 17469 17471
subst 16277 17449 9 17466 17472
mp 17461 17463 17473
mp 36 2967 17474
intro 17475
intro 17476
gen 17477
mp 17453 17460 17478
gen 17479
gen 17480
mp 41 17448 17481
intro 17482
+ 112 18
= 17484 1
+ 17096 5
= 17486 1
+ 10855 1
+ 17 112
+ 17489 1
= 17490 11601
spec 10803 17 10804
spec 17491 1 17492
= 17486 13
spec 8560 5 8561
refl 19
law 17496
subst 17494 18 10855 17495 17497
subst 17487 17488 31 17493 17498
= 1 17486
+ 17096 1
= 17501 11600
spec 11625 5 11626
spec 17502 1 17503
subst 17500 19 20 17504 17497
subst 17485 19 31 17499 17505
gen 17506
gen 17507
gen 17508
mp 35 17483 17509
intro 17510
+ 17 13
+ 135 17
= 1 17513
spec 11625 1 11626
spec 10802 5 17515
refl 26
law 17517
subst 17514 26 17512 17516 17518
= 17484 113
refl 20
law 17521
subst 17520 8 13 11108 17522
subst 17485 17512 26 17519 17523
subst 17487 20 26 17524 17504
gen 17525
gen 17526
gen 17527
mp 30 17511 17528
intro 17529
+ 18 193
+ 17 16217
= 17531 17532
imp 21 17533
all 17534
+ 8 0
+ 5 13516
= 17536 17537
ind 21
+ 18 0
= 17540 1
= 18 25
= 1 5928
refl 13516
law 17544
subst 17543 13516 1 13520 17545
refl 8
law 17547
subst 17542 1 13516 17546 17548
add0 8
law 17550
subst 17541 8 17537 17549 17551
mp 17538 17539 17552
+ 17096 6
= 17554 1
s 19
s 17486
= 17557 1
s 20
s 17484
= 17560 1
+ 17 9
+ 112 508
= 17563 113
= 1 16231
subst 17565 16217 9 17219 16247
refl 17562
law 17567
subst 17564 9 16217 17566 17568
= 1 17563
addS 17 8
law 17571
subst 17570 17562 17559 17572 17568
subst 17561 17562 17532 17569 17573
= 17557 193
refl 17556
law 17576
subst 17575 19 20 2967 17577
subst 17558 17559 17532 17574 17578
addS 18 1
law 17580
subst 17555 17556 17532 17579 17581
intro 17582
gen 17583
mp 17535 17553 17584
gen 17585
gen 17586
mp 24 17530 17587
intro 17588
= 16217 13459
imp 14 17590
all 17591
= 13516 2
ind 14
= 1 6424
refl 2
law 17596
subst 17595 2 1 17001 17597
subst 16979 1 2 17598 13520
mp 17593 17594 17599
= 508 1
s 13
= 1 13462
spec 11 1 2967
spec 10 5 17604
subst 17603 13459 17602 17605 13532
= 508 193
refl 9
law 17608
subst 17607 8 13 2967 17609
subst 17601 17602 13459 17606 17610
subst 16232 9 13459 17611 17219
intro 17612
gen 17613
mp 17592 17600 17614
gen 17615
mp 16 17589 17616
intro 17617
+ 6 193
s 16217
= 17619 17620
imp 10 17621
all 17622
+ 193 0
= 17624 13517
ind 10
+ 6 0
= 17627 1
subst 16168 1 13516 17546 16193
add0 193
law 17630
subst 17628 193 13517 17629 17631
mp 17625 17626 17632
+ 168 6
= 17634 1
s 7
s 13465
= 17637 1
s 9
s 508
= 17640 193
refl 17639
law 17642
subst 17641 9 16217 17566 17643
= 17637 193
refl 17636
law 17646
subst 17645 7 9 2967 17647
subst 17638 17639 17620 17644 17648
addS 6 1
law 17650
subst 17635 17636 17620 17649 17651
intro 17652
gen 17653
mp 17623 17633 17654
gen 17655
mp 12 17618 17656
intro 17657
+ 0 193
= 17659 193
imp 3 17660
all 17661
+ 0 0
= 17663 0
ind 3
add0 0
law 17666
mp 17664 17665 17667
+ 0 6
= 17669 1
s 2
s 6424
= 17672 193
refl 17671
law 17674
subst 17673 2 1 2967 17675
addS 0 1
law 17677
subst 17670 17671 193 17676 17678
intro 17679
gen 17680
mp 17662 17668 17681
mp 4 17658 17682"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n3)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ n2) + n12) = n7) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = n2) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n2) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ n2) + n14) = n9) → False)) → False) → (n13 = 0)) → ((((∀ n14 : Nat, (((n9 + n14) = n2) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n9 + n14) = n2) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n2) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n9) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n13) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n11 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n3) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n3 + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n3 + n9) = n2) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n6 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n5 + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)) → False)) → False) → False)) → False) → ((((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n13) = n8) → False)) → False) → (n12 = 0)) → ((((∀ n13 : Nat, (((n8 + n13) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n8 + n13) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n8) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n12) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n10 = (n11 * n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n6 : Nat, ((n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n4)) → False)) → False) → False)) → False) → (n5 = (((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n4))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n3) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n3 + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n3 + n9) = n2) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n4 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = n3) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n3 + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n3 + n7) = n2) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n3) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n4 = (n6 * n5)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (Nat.succ n1)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ n1) + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1)) → False)) → False) → ((n2 + n3) = 0)) → ((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ n1) + n4) = (Nat.succ n0)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n0)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * (n2 + n3)) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n8))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n14) = n9) → False)) → False) → (n13 = 0)) → ((((∀ n14 : Nat, (((n9 + n14) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n9 + n14) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n9) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n13) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n11 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n4)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) + n5)) → False)) → False) → False)) → False) → (n6 = ((((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n4)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n5))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n3))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ n2) + n12) = n7)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = n2)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = n2) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n2)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)))) ∧ ((((∃ n14 : Nat, (((Nat.succ n2) + n14) = n9)) → (n13 = 0)) ∧ ((∃ n14 : Nat, ((n9 + n14) = n2)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n9 + n14) = n2) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n2)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n9)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n13) = n15))))))))))) ∧ (n11 = (n12 * n13)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)))) ∧ ((((∃ n9 : Nat, (((Nat.succ n2) + n9) = n3)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n3 + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n3 + n9) = n2) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ (n6 = (n7 * n8)))))) ∧ (n4 = (n5 + n6)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n7))) + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ n8) * n1))) + n11)))) ∧ ((((∃ n13 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n13) = n8)) → (n12 = 0)) ∧ ((∃ n13 : Nat, ((n8 + n13) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n8 + n13) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n8)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n8) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n8) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n12) = n14))))))))))) ∧ (n10 = (n11 * n12)))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → (((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)))) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)))) ∧ (∃ n6 : Nat, (n0 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n4)))) → (n5 = (((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n4))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n7)))) ∧ ((((∃ n9 : Nat, (((Nat.succ n2) + n9) = n3)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n3 + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n3 + n9) = n2) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ (n4 = (n7 * n8)))))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ n3) * n1))) + n5)))) → ((((∃ n7 : Nat, (((Nat.succ n2) + n7) = n3)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n3 + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n3 + n7) = n2) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n3)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) → (n4 = (n6 * n5)))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = (Nat.succ n1))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ n1) + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ n0)) + n4) = (Nat.succ n1))) → ((n2 + n3) = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ n0))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ n0)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n0))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * (n2 + n3)) = n5))))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n8))) + n6)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)))) ∧ ((((∃ n14 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n14) = n9)) → (n13 = 0)) ∧ ((∃ n14 : Nat, ((n9 + n14) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n9 + n14) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n9)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n13) = n15))))))))))) ∧ (n11 = (n12 * n13)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) → (((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)))) → (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n4)))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) + n5)))) → (n6 = ((((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n4)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))) * n5))))))))))))))))))) :=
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
