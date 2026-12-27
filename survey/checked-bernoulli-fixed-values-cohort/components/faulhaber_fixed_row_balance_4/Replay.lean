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
* 26 4
s 27
= 24 28
imp 29 8
all 30
imp 31 8
* 2 28
+ 33 22
= 12 34
imp 35 8
all 36
imp 37 8
imp 38 8
imp 32 39
imp 40 8
s 4
+ 42 2
v n5
= 43 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
* 23 25
s 51
= 50 52
imp 53 8
all 54
imp 55 8
* 2 52
+ 57 12
= 44 58
imp 59 8
all 60
imp 61 8
imp 62 8
imp 56 63
imp 64 8
s 44
v n11
* 66 67
s 68
= 50 69
imp 70 8
all 71
imp 72 8
v n12
* 2 69
+ 75 12
= 74 76
imp 77 8
all 78
imp 79 8
imp 80 8
imp 73 81
imp 82 8
v n10
s 84
+ 85 2
= 86 44
imp 87 8
all 88
imp 89 8
= 2 0
imp 90 91
+ 44 2
= 93 84
imp 94 8
all 95
imp 96 8
v n8
+ 98 22
v n13
= 99 100
s 1
+ 102 2
= 103 6
imp 104 8
all 105
imp 106 8
+ 13 1
= 12 108
imp 109 8
all 110
imp 111 8
imp 112 8
imp 107 113
imp 114 8
v n18
= 50 116
imp 117 8
all 118
imp 119 8
* 49 22
s 121
= 43 122
imp 123 8
all 124
imp 125 8
* 2 122
+ 127 4
= 25 128
imp 129 8
all 130
imp 131 8
imp 132 8
imp 126 133
imp 134 8
* 49 4
s 136
+ 137 2
s 49
* 139 22
s 140
= 138 141
imp 142 8
all 143
imp 144 8
* 2 141
+ 146 136
= 25 147
imp 148 8
all 149
imp 150 8
imp 151 8
imp 145 152
imp 153 8
imp 135 154
imp 120 155
all 156
all 157
+ 66 2
v n16
s 160
* 161 4
s 162
= 159 163
imp 164 8
all 165
imp 166 8
* 2 163
+ 168 44
= 12 169
imp 170 8
all 171
imp 172 8
imp 173 8
imp 167 174
imp 175 8
imp 176 8
imp 158 177
imp 178 8
imp 179 8
imp 115 180
imp 181 8
imp 182 8
all 183
imp 184 8
imp 185 8
all 186
imp 187 8
= 50 100
imp 189 8
all 190
imp 191 8
imp 192 155
all 193
all 194
+ 26 2
s 67
* 197 4
s 198
= 196 199
imp 200 8
all 201
imp 202 8
* 2 199
+ 204 25
= 12 205
imp 206 8
all 207
imp 208 8
imp 209 8
imp 203 210
imp 211 8
imp 212 8
imp 195 213
imp 214 8
imp 215 8
imp 115 216
imp 217 8
imp 218 8
all 219
imp 220 8
imp 221 8
all 222
imp 223 8
= 50 98
imp 225 8
all 226
imp 227 8
imp 228 155
all 229
all 230
v n6
s 232
* 233 4
s 234
= 24 235
imp 236 8
all 237
imp 238 8
* 2 235
+ 240 22
= 12 241
imp 242 8
all 243
imp 244 8
imp 245 8
imp 239 246
imp 247 8
imp 248 8
imp 231 249
imp 250 8
imp 251 8
imp 115 252
imp 253 8
imp 254 8
all 255
imp 256 8
imp 257 8
all 258
imp 259 8
* 4 2
* 261 25
= 262 12
imp 263 8
imp 260 264
imp 265 8
imp 266 8
imp 224 267
imp 268 8
imp 269 8
imp 188 270
imp 271 8
imp 272 8
imp 101 273
imp 274 8
imp 275 8
all 276
imp 277 8
imp 278 8
all 279
imp 280 8
imp 281 8
all 282
imp 283 8
imp 284 8
all 285
imp 286 8
imp 97 287
imp 288 8
imp 92 289
imp 290 8
= 12 261
imp 292 8
imp 291 293
imp 294 8
imp 295 8
imp 83 296
imp 297 8
imp 298 8
all 299
imp 300 8
imp 301 8
all 302
imp 303 8
+ 12 4
s 305
+ 306 2
s 23
* 308 25
s 309
= 307 310
imp 311 8
all 312
imp 313 8
* 2 310
+ 315 305
= 44 316
imp 317 8
all 318
imp 319 8
imp 320 8
imp 314 321
imp 322 8
imp 323 8
imp 304 324
imp 325 8
imp 326 8
imp 65 327
imp 328 8
imp 329 8
all 330
imp 331 8
imp 332 8
all 333
imp 334 8
imp 48 335
all 336
imp 337 8
imp 41 338
imp 339 8
imp 340 8
imp 21 341
imp 342 8
imp 343 8
all 344
imp 345 8
imp 346 8
all 347
imp 348 8
imp 349 8
all 350
imp 351 8
all 352
all 353
all 354
all 355
s 102
s 357
s 358
* 359 4
s 360
= 24 361
imp 362 8
all 363
imp 364 8
* 2 361
+ 366 22
= 12 367
imp 368 8
all 369
imp 370 8
imp 371 8
imp 365 372
imp 373 8
= 43 358
imp 375 8
all 376
imp 377 8
* 66 100
s 379
= 50 380
imp 381 8
all 382
imp 383 8
v n14
* 2 380
+ 386 12
= 385 387
imp 388 8
all 389
imp 390 8
imp 391 8
imp 384 392
imp 393 8
+ 359 2
= 395 44
imp 396 8
all 397
imp 398 8
imp 399 91
= 93 358
imp 401 8
all 402
imp 403 8
= 99 358
= 50 358
imp 406 8
all 407
imp 408 8
imp 409 155
all 410
all 411
= 159 361
imp 413 8
all 414
imp 415 8
+ 366 44
= 12 417
imp 418 8
all 419
imp 420 8
imp 421 8
imp 416 422
imp 423 8
imp 424 8
imp 412 425
imp 426 8
imp 427 8
imp 115 428
imp 429 8
imp 430 8
all 431
imp 432 8
imp 433 8
all 434
imp 435 8
imp 436 270
imp 437 8
imp 438 8
imp 405 439
imp 440 8
imp 441 8
all 442
imp 443 8
imp 444 8
all 445
imp 446 8
imp 447 8
all 448
imp 449 8
imp 450 8
all 451
imp 452 8
imp 404 453
imp 454 8
imp 400 455
imp 456 8
imp 457 293
imp 458 8
imp 459 8
imp 394 460
imp 461 8
imp 462 8
all 463
imp 464 8
imp 465 8
all 466
imp 467 8
imp 468 324
imp 469 8
imp 470 8
imp 65 471
imp 472 8
imp 473 8
all 474
imp 475 8
imp 476 8
all 477
imp 478 8
imp 378 479
all 480
imp 481 8
imp 374 482
imp 483 8
imp 484 8
imp 21 485
imp 486 8
imp 487 8
all 488
imp 489 8
imp 490 8
all 491
imp 492 8
* 1 232
s 494
= 159 495
imp 496 8
all 497
imp 498 8
v n7
* 2 495
+ 501 44
= 500 502
imp 503 8
all 504
imp 505 8
imp 506 8
imp 499 507
imp 508 8
* 102 232
s 510
= 196 511
imp 512 8
all 513
imp 514 8
* 2 511
+ 516 25
= 500 517
imp 518 8
all 519
imp 520 8
imp 521 8
imp 515 522
imp 523 8
* 357 232
s 525
= 24 526
imp 527 8
all 528
imp 529 8
* 2 526
+ 531 22
= 500 532
imp 533 8
all 534
imp 535 8
imp 536 8
imp 530 537
imp 538 8
* 358 232
s 540
= 50 541
imp 542 8
all 543
imp 544 8
* 2 541
+ 546 12
= 500 547
imp 548 8
all 549
imp 550 8
imp 551 8
imp 545 552
imp 553 8
* 1 25
+ 0 555
* 358 22
+ 556 557
s 359
* 559 12
+ 558 560
* 358 4
+ 561 562
= 2 563
imp 554 564
imp 539 565
imp 524 566
imp 509 567
imp 493 568
all 569
all 570
all 571
all 572
all 573
all 574
all 575
+ 22 2
= 577 359
imp 578 8
all 579
imp 580 8
* 66 4
s 582
= 196 583
imp 584 8
all 585
imp 586 8
* 2 583
+ 588 25
= 12 589
imp 590 8
all 591
imp 592 8
imp 593 8
imp 587 594
imp 595 8
= 43 232
imp 597 8
all 598
imp 599 8
v n22
* 66 601
s 602
= 50 603
imp 604 8
all 605
imp 606 8
v n23
* 2 603
+ 609 12
= 608 610
imp 611 8
all 612
imp 613 8
imp 614 8
imp 607 615
imp 616 8
imp 617 296
imp 618 8
imp 619 8
all 620
imp 621 8
imp 622 8
all 623
imp 624 8
imp 625 324
imp 626 8
imp 627 8
imp 65 628
imp 629 8
imp 630 8
all 631
imp 632 8
imp 633 8
all 634
imp 635 8
imp 600 636
all 637
imp 638 8
imp 596 639
imp 640 8
imp 641 8
imp 21 642
imp 643 8
imp 644 8
all 645
imp 646 8
imp 647 8
all 648
imp 649 8
= 24 583
imp 651 8
all 652
imp 653 8
+ 588 22
= 12 655
imp 656 8
all 657
imp 658 8
imp 659 8
imp 654 660
imp 661 8
v n20
* 66 663
s 664
= 50 665
imp 666 8
all 667
imp 668 8
v n21
* 2 665
+ 671 12
= 670 672
imp 673 8
all 674
imp 675 8
imp 676 8
imp 669 677
imp 678 8
imp 679 296
imp 680 8
imp 681 8
all 682
imp 683 8
imp 684 8
all 685
imp 686 8
imp 687 324
imp 688 8
imp 689 8
imp 65 690
imp 691 8
imp 692 8
all 693
imp 694 8
imp 695 8
all 696
imp 697 8
imp 600 698
all 699
imp 700 8
imp 662 701
imp 702 8
imp 703 8
imp 21 704
imp 705 8
imp 706 8
all 707
imp 708 8
imp 709 8
all 710
imp 711 8
* 12 67
+ 2 713
= 4 714
imp 712 715
imp 650 716
imp 581 717
all 718
all 719
all 720
s 98
+ 722 2
* 1 74
s 724
= 723 725
imp 726 8
all 727
imp 728 8
* 2 725
+ 730 98
= 100 731
imp 732 8
all 733
imp 734 8
imp 735 8
imp 729 736
imp 737 8
s 500
+ 739 2
* 102 74
s 741
= 740 742
imp 743 8
all 744
imp 745 8
* 2 742
+ 747 500
= 100 748
imp 749 8
all 750
imp 751 8
imp 752 8
imp 746 753
imp 754 8
+ 233 2
* 357 74
s 757
= 756 758
imp 759 8
all 760
imp 761 8
* 2 758
+ 763 232
= 100 764
imp 765 8
all 766
imp 767 8
imp 768 8
imp 762 769
imp 770 8
* 358 74
s 772
= 159 773
imp 774 8
all 775
imp 776 8
* 2 773
+ 778 44
= 100 779
imp 780 8
all 781
imp 782 8
imp 783 8
imp 777 784
imp 785 8
* 1 84
s 787
= 196 788
imp 789 8
all 790
imp 791 8
* 2 788
+ 793 25
= 67 794
imp 795 8
all 796
imp 797 8
imp 798 8
imp 792 799
imp 800 8
* 102 84
s 802
= 24 803
imp 804 8
all 805
imp 806 8
* 2 803
+ 808 22
= 67 809
imp 810 8
all 811
imp 812 8
imp 813 8
imp 807 814
imp 815 8
* 357 84
s 817
= 50 818
imp 819 8
all 820
imp 821 8
* 2 818
+ 823 12
= 67 824
imp 825 8
all 826
imp 827 8
imp 828 8
imp 822 829
imp 830 8
* 358 84
s 832
= 43 833
imp 834 8
all 835
imp 836 8
* 2 833
+ 838 4
= 67 839
imp 840 8
all 841
imp 842 8
imp 843 8
imp 837 844
imp 845 8
* 1 500
+ 0 847
+ 848 540
* 559 44
+ 849 850
* 358 25
+ 851 852
* 1 22
+ 0 854
* 358 12
+ 855 856
* 559 4
+ 857 858
* 358 2
+ 859 860
* 358 98
+ 861 862
= 853 863
imp 846 864
imp 831 865
imp 816 866
imp 801 867
imp 786 868
imp 771 869
imp 755 870
imp 738 871
imp 721 872
all 873
all 874
all 875
all 876
all 877
all 878
all 879
all 880
all 881
all 882
all 883
all 884
all 885
imp 576 886
imp 356 887"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n2
v n1
+ 0 1
v n0
+ 2 3
+ 1 3
+ 0 5
= 4 6
all 7
all 8
all 9
z
s 11
+ 12 3
* 12 1
s 14
= 13 15
bot
imp 16 17
all 18
imp 19 17
* 3 15
+ 21 11
= 0 22
imp 23 17
all 24
imp 25 17
imp 26 17
imp 20 27
imp 28 17
v n3
s 30
+ 31 3
v n4
s 33
* 34 1
s 35
= 32 36
imp 37 17
all 38
imp 39 17
* 3 36
+ 41 30
= 0 42
imp 43 17
all 44
imp 45 17
imp 46 17
imp 40 47
imp 48 17
s 1
+ 50 3
v n5
= 51 52
imp 53 17
all 54
imp 55 17
s 0
+ 57 3
* 31 33
s 59
= 58 60
imp 61 17
all 62
imp 63 17
* 3 60
+ 65 0
= 52 66
imp 67 17
all 68
imp 69 17
imp 70 17
imp 64 71
imp 72 17
s 52
v n11
* 74 75
s 76
= 58 77
imp 78 17
all 79
imp 80 17
v n12
* 3 77
+ 83 0
= 82 84
imp 85 17
all 86
imp 87 17
imp 88 17
imp 81 89
imp 90 17
v n10
s 92
+ 93 3
= 94 52
imp 95 17
all 96
imp 97 17
= 3 11
imp 98 99
+ 52 3
= 101 92
imp 102 17
all 103
imp 104 17
v n8
+ 106 30
v n13
= 107 108
s 12
+ 110 3
= 111 15
imp 112 17
all 113
imp 114 17
+ 21 12
= 0 116
imp 117 17
all 118
imp 119 17
imp 120 17
imp 115 121
imp 122 17
v n18
= 58 124
imp 125 17
all 126
imp 127 17
* 57 30
s 129
= 51 130
imp 131 17
all 132
imp 133 17
* 3 130
+ 135 1
= 33 136
imp 137 17
all 138
imp 139 17
imp 140 17
imp 134 141
imp 142 17
* 57 1
s 144
+ 145 3
s 57
* 147 30
s 148
= 146 149
imp 150 17
all 151
imp 152 17
* 3 149
+ 154 144
= 33 155
imp 156 17
all 157
imp 158 17
imp 159 17
imp 153 160
imp 161 17
imp 143 162
imp 128 163
all 164
all 165
+ 74 3
v n16
s 168
* 169 1
s 170
= 167 171
imp 172 17
all 173
imp 174 17
* 3 171
+ 176 52
= 0 177
imp 178 17
all 179
imp 180 17
imp 181 17
imp 175 182
imp 183 17
imp 184 17
imp 166 185
imp 186 17
imp 187 17
imp 123 188
imp 189 17
imp 190 17
all 191
imp 192 17
imp 193 17
all 194
imp 195 17
= 58 108
imp 197 17
all 198
imp 199 17
imp 200 163
all 201
all 202
+ 34 3
s 75
* 205 1
s 206
= 204 207
imp 208 17
all 209
imp 210 17
* 3 207
+ 212 33
= 0 213
imp 214 17
all 215
imp 216 17
imp 217 17
imp 211 218
imp 219 17
imp 220 17
imp 203 221
imp 222 17
imp 223 17
imp 123 224
imp 225 17
imp 226 17
all 227
imp 228 17
imp 229 17
all 230
imp 231 17
= 58 106
imp 233 17
all 234
imp 235 17
imp 236 163
all 237
all 238
v n6
s 240
* 241 1
s 242
= 32 243
imp 244 17
all 245
imp 246 17
* 3 243
+ 248 30
= 0 249
imp 250 17
all 251
imp 252 17
imp 253 17
imp 247 254
imp 255 17
imp 256 17
imp 239 257
imp 258 17
imp 259 17
imp 123 260
imp 261 17
imp 262 17
all 263
imp 264 17
imp 265 17
all 266
imp 267 17
* 1 3
* 269 33
= 270 0
imp 271 17
imp 268 272
imp 273 17
imp 274 17
imp 232 275
imp 276 17
imp 277 17
imp 196 278
imp 279 17
imp 280 17
imp 109 281
imp 282 17
imp 283 17
all 284
imp 285 17
imp 286 17
all 287
imp 288 17
imp 289 17
all 290
imp 291 17
imp 292 17
all 293
imp 294 17
imp 105 295
imp 296 17
imp 100 297
imp 298 17
= 0 269
imp 300 17
imp 299 301
imp 302 17
imp 303 17
imp 91 304
imp 305 17
imp 306 17
all 307
imp 308 17
imp 309 17
all 310
imp 311 17
s 2
+ 313 3
s 31
* 315 33
s 316
= 314 317
imp 318 17
all 319
imp 320 17
* 3 317
+ 322 2
= 52 323
imp 324 17
all 325
imp 326 17
imp 327 17
imp 321 328
imp 329 17
imp 330 17
imp 312 331
imp 332 17
imp 333 17
imp 73 334
imp 335 17
imp 336 17
all 337
imp 338 17
imp 339 17
all 340
imp 341 17
imp 56 342
all 343
imp 344 17
imp 49 345
imp 346 17
imp 347 17
imp 29 348
imp 349 17
imp 350 17
all 351
imp 352 17
imp 353 17
all 354
imp 355 17
imp 356 17
all 357
imp 358 17
all 359
all 360
all 361
all 362
imp 363 363
s 110
s 365
s 366
* 367 1
s 368
= 32 369
imp 370 17
all 371
imp 372 17
* 3 369
+ 374 30
= 0 375
imp 376 17
all 377
imp 378 17
imp 379 17
imp 373 380
imp 381 17
= 51 366
imp 383 17
all 384
imp 385 17
* 74 108
s 387
= 58 388
imp 389 17
all 390
imp 391 17
v n14
* 3 388
+ 394 0
= 393 395
imp 396 17
all 397
imp 398 17
imp 399 17
imp 392 400
imp 401 17
+ 367 3
= 403 52
imp 404 17
all 405
imp 406 17
imp 407 99
= 101 366
imp 409 17
all 410
imp 411 17
= 107 366
= 58 366
imp 414 17
all 415
imp 416 17
imp 417 163
all 418
all 419
= 167 369
imp 421 17
all 422
imp 423 17
+ 374 52
= 0 425
imp 426 17
all 427
imp 428 17
imp 429 17
imp 424 430
imp 431 17
imp 432 17
imp 420 433
imp 434 17
imp 435 17
imp 123 436
imp 437 17
imp 438 17
all 439
imp 440 17
imp 441 17
all 442
imp 443 17
imp 444 278
imp 445 17
imp 446 17
imp 413 447
imp 448 17
imp 449 17
all 450
imp 451 17
imp 452 17
all 453
imp 454 17
imp 455 17
all 456
imp 457 17
imp 458 17
all 459
imp 460 17
imp 412 461
imp 462 17
imp 408 463
imp 464 17
imp 465 301
imp 466 17
imp 467 17
imp 402 468
imp 469 17
imp 470 17
all 471
imp 472 17
imp 473 17
all 474
imp 475 17
imp 476 331
imp 477 17
imp 478 17
imp 73 479
imp 480 17
imp 481 17
all 482
imp 483 17
imp 484 17
all 485
imp 486 17
imp 386 487
all 488
imp 489 17
imp 382 490
imp 491 17
imp 492 17
imp 29 493
imp 494 17
imp 495 17
all 496
imp 497 17
imp 498 17
all 499
imp 500 17
* 12 240
s 502
= 167 503
imp 504 17
all 505
imp 506 17
v n7
* 3 503
+ 509 52
= 508 510
imp 511 17
all 512
imp 513 17
imp 514 17
imp 507 515
imp 516 17
* 110 240
s 518
= 204 519
imp 520 17
all 521
imp 522 17
* 3 519
+ 524 33
= 508 525
imp 526 17
all 527
imp 528 17
imp 529 17
imp 523 530
imp 531 17
* 365 240
s 533
= 32 534
imp 535 17
all 536
imp 537 17
* 3 534
+ 539 30
= 508 540
imp 541 17
all 542
imp 543 17
imp 544 17
imp 538 545
imp 546 17
* 366 240
s 548
= 58 549
imp 550 17
all 551
imp 552 17
* 3 549
+ 554 0
= 508 555
imp 556 17
all 557
imp 558 17
imp 559 17
imp 553 560
imp 561 17
* 12 33
+ 11 563
* 366 30
+ 564 565
s 367
* 567 0
+ 566 568
* 366 1
+ 569 570
= 3 571
imp 562 572
imp 547 573
imp 532 574
imp 517 575
imp 501 576
all 577
all 578
all 579
all 580
all 581
all 582
all 583
imp 584 584
v n20
* 74 586
s 587
= 58 588
imp 589 17
all 590
imp 591 17
v n21
* 3 588
+ 594 0
= 593 595
imp 596 17
all 597
imp 598 17
imp 599 17
imp 592 600
imp 601 17
imp 602 468
imp 603 17
imp 604 17
all 605
imp 606 17
imp 607 17
all 608
imp 609 17
imp 610 331
imp 611 17
imp 612 17
imp 73 613
imp 614 17
imp 615 17
all 616
imp 617 17
imp 618 17
all 619
imp 620 17
imp 386 621
all 622
imp 623 17
imp 382 624
imp 625 17
imp 626 17
imp 29 627
imp 628 17
imp 629 17
all 630
imp 631 17
imp 632 17
all 633
imp 634 17
imp 635 17
all 636
* 74 593
s 638
= 58 639
imp 640 17
all 641
imp 642 17
v n22
* 3 639
+ 645 0
= 644 646
imp 647 17
all 648
imp 649 17
imp 650 17
imp 643 651
imp 652 17
imp 653 468
imp 654 17
imp 655 17
all 656
imp 657 17
imp 658 17
all 659
imp 660 17
imp 661 331
imp 662 17
imp 663 17
imp 73 664
imp 665 17
imp 666 17
all 667
imp 668 17
imp 669 17
all 670
imp 671 17
imp 56 672
all 673
imp 674 17
imp 49 675
imp 676 17
imp 677 17
imp 29 678
imp 679 17
imp 680 17
all 681
imp 682 17
imp 683 17
all 684
imp 685 17
imp 686 17
all 687
imp 688 17
* 74 644
s 690
= 58 691
imp 692 17
all 693
imp 694 17
v n23
* 3 691
+ 697 0
= 696 698
imp 699 17
all 700
imp 701 17
imp 702 17
imp 695 703
imp 704 17
imp 705 304
imp 706 17
imp 707 17
all 708
imp 709 17
imp 710 17
all 711
imp 712 17
imp 713 331
imp 714 17
imp 715 17
imp 73 716
imp 717 17
imp 718 17
all 719
imp 720 17
imp 721 17
all 722
imp 723 17
imp 56 724
all 725
imp 726 17
imp 49 727
imp 728 17
imp 729 17
imp 29 730
imp 731 17
imp 732 17
all 733
imp 734 17
imp 735 17
all 736
imp 737 17
imp 738 17
all 739
imp 740 17
all 741
v n24
= 743 84
imp 744 17
all 745
imp 746 17
imp 747 17
imp 81 748
imp 749 17
imp 750 304
imp 751 17
imp 752 17
all 753
imp 754 17
imp 755 17
all 756
imp 757 17
imp 758 331
imp 759 17
imp 760 17
imp 73 761
imp 762 17
imp 763 17
all 764
imp 765 17
imp 766 17
all 767
imp 768 17
imp 56 769
all 770
imp 771 17
imp 49 772
imp 773 17
imp 774 17
imp 29 775
imp 776 17
imp 777 17
all 778
imp 779 17
imp 780 17
all 781
imp 782 17
imp 783 17
all 784
imp 785 17
all 786
all 787
hyp
mp 363 789 789
spec 362 82 790
spec 788 75 791
spec 742 366 792
spec 689 366 793
* 12 106
+ 11 795
* 366 508
+ 796 797
* 567 240
+ 798 799
* 366 52
+ 800 801
v n9
* 366 803
+ 571 804
= 802 805
v n19
* 74 807
s 808
= 58 809
imp 810 17
all 811
imp 812 17
* 3 809
+ 814 0
= 586 815
imp 816 17
all 817
imp 818 17
imp 819 17
imp 813 820
imp 821 17
imp 822 468
imp 823 17
imp 824 17
all 825
imp 826 17
imp 827 17
all 828
imp 829 17
imp 830 331
imp 831 17
imp 832 17
imp 73 833
imp 834 17
imp 835 17
all 836
imp 837 17
imp 838 17
all 839
imp 840 17
imp 386 841
all 842
imp 843 17
imp 382 844
imp 845 17
imp 846 17
imp 29 847
imp 848 17
imp 849 17
all 850
imp 851 17
imp 852 17
all 853
imp 854 17
imp 855 17
all 856
imp 56 621
all 858
imp 859 17
imp 49 860
imp 861 17
imp 862 17
imp 29 863
imp 864 17
imp 865 17
all 866
imp 867 17
imp 868 17
all 869
imp 870 17
imp 871 17
all 872
imp 873 17
imp 653 304
imp 875 17
imp 876 17
all 877
imp 878 17
imp 879 17
all 880
imp 881 17
imp 882 331
imp 883 17
imp 884 17
imp 73 885
imp 886 17
imp 887 17
all 888
imp 889 17
imp 890 17
all 891
imp 892 17
imp 56 893
all 894
imp 895 17
imp 49 896
imp 897 17
imp 898 17
imp 29 899
imp 900 17
imp 901 17
all 902
imp 903 17
imp 904 17
all 905
imp 906 17
imp 907 17
all 908
imp 909 17
all 910
= 696 84
imp 912 17
all 913
imp 914 17
imp 915 17
imp 81 916
imp 917 17
imp 918 304
imp 919 17
imp 920 17
all 921
imp 922 17
imp 923 17
all 924
imp 925 17
imp 926 331
imp 927 17
imp 928 17
imp 73 929
imp 930 17
imp 931 17
all 932
imp 933 17
imp 934 17
all 935
imp 936 17
imp 56 937
all 938
imp 939 17
imp 49 940
imp 941 17
imp 942 17
imp 29 943
imp 944 17
imp 945 17
all 946
imp 947 17
imp 948 17
all 949
imp 950 17
imp 951 17
all 952
imp 953 17
all 954
all 955
spec 362 75 790
spec 956 92 957
spec 911 366 958
spec 874 366 959
* 12 803
+ 11 961
* 366 106
+ 962 963
* 567 508
+ 964 965
+ 966 548
* 12 52
+ 11 968
* 366 33
+ 969 970
* 567 30
+ 971 972
* 366 0
+ 973 974
* 366 92
+ 975 976
= 967 977
* 12 92
+ 11 979
+ 980 804
* 567 106
+ 981 982
+ 983 797
= 984 3
= 0 3
+ 3 976
* 366 75
+ 3 988
+ 11 502
+ 990 801
* 567 33
+ 991 992
+ 993 565
+ 994 988
= 989 995
= 3 1
* 366 82
s 998
= 32 999
imp 1000 17
all 1001
imp 1002 17
* 3 999
+ 1004 30
= 108 1005
imp 1006 17
all 1007
imp 1008 17
imp 1009 17
imp 1003 1010
imp 1011 17
* 365 82
s 1013
= 204 1014
imp 1015 17
all 1016
imp 1017 17
* 3 1014
+ 1019 33
= 108 1020
imp 1021 17
all 1022
imp 1023 17
imp 1024 17
imp 1018 1025
imp 1026 17
* 110 82
s 1028
= 167 1029
imp 1030 17
all 1031
imp 1032 17
* 3 1029
+ 1034 52
= 108 1035
imp 1036 17
all 1037
imp 1038 17
imp 1039 17
imp 1033 1040
imp 1041 17
+ 241 3
* 12 82
s 1044
= 1043 1045
imp 1046 17
all 1047
imp 1048 17
* 3 1045
+ 1050 240
= 108 1051
imp 1052 17
all 1053
imp 1054 17
imp 1055 17
imp 1049 1056
imp 1057 17
s 508
+ 1059 3
* 12 108
s 1061
= 1060 1062
imp 1063 17
all 1064
imp 1065 17
* 3 1062
+ 1067 508
= 393 1068
imp 1069 17
all 1070
imp 1071 17
imp 1072 17
imp 1066 1073
imp 1074 17
* 110 108
s 1076
= 1043 1077
imp 1078 17
all 1079
imp 1080 17
* 3 1077
+ 1082 240
= 393 1083
imp 1084 17
all 1085
imp 1086 17
imp 1087 17
imp 1081 1088
imp 1089 17
* 365 108
s 1091
= 167 1092
imp 1093 17
all 1094
imp 1095 17
* 3 1092
+ 1097 52
= 393 1098
imp 1099 17
all 1100
imp 1101 17
imp 1102 17
imp 1096 1103
imp 1104 17
* 366 108
s 1106
= 204 1107
imp 1108 17
all 1109
imp 1110 17
* 3 1107
+ 1112 33
= 393 1113
imp 1114 17
all 1115
imp 1116 17
imp 1117 17
imp 1111 1118
imp 1119 17
= 3 994
imp 1120 1121
imp 1105 1122
imp 1090 1123
imp 1075 1124
imp 635 1125
imp 386 672
all 1127
imp 1128 17
imp 382 1129
imp 1130 17
imp 1131 17
imp 29 1132
imp 1133 17
imp 1134 17
all 1135
imp 1136 17
imp 1137 17
all 1138
imp 1139 17
s 106
+ 1141 3
* 12 393
s 1143
= 1142 1144
imp 1145 17
all 1146
imp 1147 17
v n15
* 3 1144
+ 1150 106
= 1149 1151
imp 1152 17
all 1153
imp 1154 17
imp 1155 17
imp 1148 1156
imp 1157 17
* 110 393
s 1159
= 1060 1160
imp 1161 17
all 1162
imp 1163 17
* 3 1160
+ 1165 508
= 1149 1166
imp 1167 17
all 1168
imp 1169 17
imp 1170 17
imp 1164 1171
imp 1172 17
* 365 393
s 1174
= 1043 1175
imp 1176 17
all 1177
imp 1178 17
* 3 1175
+ 1180 240
= 1149 1181
imp 1182 17
all 1183
imp 1184 17
imp 1185 17
imp 1179 1186
imp 1187 17
* 366 393
s 1189
= 58 1190
imp 1191 17
all 1192
imp 1193 17
* 3 1190
+ 1195 0
= 1149 1196
imp 1197 17
all 1198
imp 1199 17
imp 1200 17
imp 1194 1201
imp 1202 17
* 12 508
+ 11 1204
+ 1205 548
* 567 52
+ 1206 1207
+ 1208 570
= 3 1209
imp 1203 1210
imp 1188 1211
imp 1173 1212
imp 1158 1213
imp 1140 1214
all 1215
imp 705 468
imp 1217 17
imp 1218 17
all 1219
imp 1220 17
imp 1221 17
all 1222
imp 1223 17
imp 1224 331
imp 1225 17
imp 1226 17
imp 73 1227
imp 1228 17
imp 1229 17
all 1230
imp 1231 17
imp 1232 17
all 1233
imp 1234 17
imp 386 1235
all 1236
imp 1237 17
imp 382 1238
imp 1239 17
imp 1240 17
imp 29 1241
imp 1242 17
imp 1243 17
all 1244
imp 1245 17
imp 1246 17
all 1247
imp 1248 17
s 803
+ 1250 3
* 12 1149
s 1252
= 1251 1253
imp 1254 17
all 1255
imp 1256 17
* 3 1253
+ 1258 803
= 168 1259
imp 1260 17
all 1261
imp 1262 17
imp 1263 17
imp 1257 1264
imp 1265 17
* 110 1149
s 1267
= 1142 1268
imp 1269 17
all 1270
imp 1271 17
* 3 1268
+ 1273 106
= 168 1274
imp 1275 17
all 1276
imp 1277 17
imp 1278 17
imp 1272 1279
imp 1280 17
* 365 1149
s 1282
= 32 1283
imp 1284 17
all 1285
imp 1286 17
* 3 1283
+ 1288 30
= 168 1289
imp 1290 17
all 1291
imp 1292 17
imp 1293 17
imp 1287 1294
imp 1295 17
* 366 1149
s 1297
= 58 1298
imp 1299 17
all 1300
imp 1301 17
* 3 1298
+ 1303 0
= 168 1304
imp 1305 17
all 1306
imp 1307 17
imp 1308 17
imp 1302 1309
imp 1310 17
+ 798 568
+ 1312 570
= 3 1313
imp 1311 1314
imp 1296 1315
imp 1281 1316
imp 1266 1317
imp 1249 1318
all 1319
all 1320
* 74 696
s 1322
= 58 1323
imp 1324 17
all 1325
imp 1326 17
* 3 1323
+ 1328 0
= 743 1329
imp 1330 17
all 1331
imp 1332 17
imp 1333 17
imp 1327 1334
imp 1335 17
imp 1336 468
imp 1337 17
imp 1338 17
all 1339
imp 1340 17
imp 1341 17
all 1342
imp 1343 17
imp 1344 331
imp 1345 17
imp 1346 17
imp 73 1347
imp 1348 17
imp 1349 17
all 1350
imp 1351 17
imp 1352 17
all 1353
imp 1354 17
imp 386 1355
all 1356
imp 1357 17
imp 382 1358
imp 1359 17
imp 1360 17
imp 29 1361
imp 1362 17
imp 1363 17
all 1364
imp 1365 17
imp 1366 17
all 1367
imp 1368 17
* 12 168
s 1370
= 94 1371
imp 1372 17
all 1373
imp 1374 17
v n17
* 3 1371
+ 1377 92
= 1376 1378
imp 1379 17
all 1380
imp 1381 17
imp 1382 17
imp 1375 1383
imp 1384 17
* 110 168
s 1386
= 204 1387
imp 1388 17
all 1389
imp 1390 17
* 3 1387
+ 1392 33
= 1376 1393
imp 1394 17
all 1395
imp 1396 17
imp 1397 17
imp 1391 1398
imp 1399 17
* 365 168
s 1401
= 32 1402
imp 1403 17
all 1404
imp 1405 17
* 3 1402
+ 1407 30
= 1376 1408
imp 1409 17
all 1410
imp 1411 17
imp 1412 17
imp 1406 1413
imp 1414 17
* 366 168
s 1416
= 58 1417
imp 1418 17
all 1419
imp 1420 17
* 3 1417
+ 1422 0
= 1376 1423
imp 1424 17
all 1425
imp 1426 17
imp 1427 17
imp 1421 1428
imp 1429 17
+ 962 565
+ 1431 568
+ 1432 570
= 3 1433
imp 1430 1434
imp 1415 1435
imp 1400 1436
imp 1385 1437
imp 1369 1438
all 1439
all 1440
all 1441
* 74 743
s 1443
= 58 1444
imp 1445 17
all 1446
imp 1447 17
v n25
* 3 1444
+ 1450 0
= 1449 1451
imp 1452 17
all 1453
imp 1454 17
imp 1455 17
imp 1448 1456
imp 1457 17
imp 1458 468
imp 1459 17
imp 1460 17
all 1461
imp 1462 17
imp 1463 17
all 1464
imp 1465 17
imp 1466 331
imp 1467 17
imp 1468 17
imp 73 1469
imp 1470 17
imp 1471 17
all 1472
imp 1473 17
imp 1474 17
all 1475
imp 1476 17
imp 386 1477
all 1478
imp 1479 17
imp 382 1480
imp 1481 17
imp 1482 17
imp 29 1483
imp 1484 17
imp 1485 17
all 1486
imp 1487 17
imp 1488 17
all 1489
imp 1490 17
* 12 1376
s 1492
= 167 1493
imp 1494 17
all 1495
imp 1496 17
* 3 1493
+ 1498 52
= 124 1499
imp 1500 17
all 1501
imp 1502 17
imp 1503 17
imp 1497 1504
imp 1505 17
* 110 1376
s 1507
= 204 1508
imp 1509 17
all 1510
imp 1511 17
* 3 1508
+ 1513 33
= 124 1514
imp 1515 17
all 1516
imp 1517 17
imp 1518 17
imp 1512 1519
imp 1520 17
* 365 1376
s 1522
= 32 1523
imp 1524 17
all 1525
imp 1526 17
* 3 1523
+ 1528 30
= 124 1529
imp 1530 17
all 1531
imp 1532 17
imp 1533 17
imp 1527 1534
imp 1535 17
* 366 1376
s 1537
= 58 1538
imp 1539 17
all 1540
imp 1541 17
* 3 1538
+ 1543 0
= 124 1544
imp 1545 17
all 1546
imp 1547 17
imp 1548 17
imp 1542 1549
imp 1550 17
imp 1551 572
imp 1536 1552
imp 1521 1553
imp 1506 1554
imp 1491 1555
all 1556
all 1557
all 1558
all 1559
v n26
= 1561 395
imp 1562 17
all 1563
imp 1564 17
imp 1565 17
imp 392 1566
imp 1567 17
imp 1568 468
imp 1569 17
imp 1570 17
all 1571
imp 1572 17
imp 1573 17
all 1574
imp 1575 17
imp 1576 331
imp 1577 17
imp 1578 17
imp 73 1579
imp 1580 17
imp 1581 17
all 1582
imp 1583 17
imp 1584 17
all 1585
imp 1586 17
imp 386 1587
all 1588
imp 1589 17
imp 382 1590
imp 1591 17
imp 1592 17
imp 29 1593
imp 1594 17
imp 1595 17
all 1596
imp 1597 17
imp 1598 17
all 1599
imp 1600 17
= 807 510
imp 1602 17
all 1603
imp 1604 17
imp 1605 17
imp 507 1606
imp 1607 17
= 807 525
imp 1609 17
all 1610
imp 1611 17
imp 1612 17
imp 523 1613
imp 1614 17
= 807 540
imp 1616 17
all 1617
imp 1618 17
imp 1619 17
imp 538 1620
imp 1621 17
= 807 555
imp 1623 17
all 1624
imp 1625 17
imp 1626 17
imp 553 1627
imp 1628 17
imp 1629 572
imp 1622 1630
imp 1615 1631
imp 1608 1632
imp 1601 1633
all 1634
all 1635
all 1636
all 1637
all 1638
mp 584 789 789
spec 583 82 1640
spec 1639 75 1641
spec 1560 52 1642
spec 1442 33 1643
spec 1321 30 1644
spec 1216 0 1645
spec 1126 3 1646
mp 855 1647 789
mp 1058 1648 789
mp 1042 1649 789
mp 1027 1650 789
mp 1012 1651 789
refl 3
law 1653
subst 997 3 975 1652 1654
refl 977
law 1656
subst 996 975 3 1655 1657
= 204 369
imp 1659 17
all 1660
imp 1661 17
+ 374 33
= 0 1663
imp 1664 17
all 1665
imp 1666 17
imp 1667 17
imp 1662 1668
imp 1669 17
imp 1670 1129
imp 1671 17
imp 1672 17
imp 29 1673
imp 1674 17
imp 1675 17
all 1676
imp 1677 17
imp 1678 17
all 1679
imp 1680 17
+ 366 3
= 1682 367
imp 1683 17
all 1684
imp 1685 17
imp 432 1238
imp 1687 17
imp 1688 17
imp 29 1689
imp 1690 17
imp 1691 17
all 1692
imp 1693 17
imp 1694 17
all 1695
imp 1696 17
= 0 989
imp 635 1698
imp 1697 1699
imp 1686 1700
imp 1670 1358
imp 1702 17
imp 1703 17
imp 29 1704
imp 1705 17
imp 1706 17
all 1707
imp 1708 17
imp 1709 17
all 1710
imp 1711 17
+ 3 998
= 1 1713
imp 1140 1714
imp 1712 1715
imp 1686 1716
all 1717
+ 30 3
= 1719 367
imp 1720 17
all 1721
imp 1722 17
* 74 1
s 1724
= 204 1725
imp 1726 17
all 1727
imp 1728 17
* 3 1725
+ 1730 33
= 0 1731
imp 1732 17
all 1733
imp 1734 17
imp 1735 17
imp 1729 1736
imp 1737 17
= 51 240
imp 1739 17
all 1740
imp 1741 17
imp 1458 304
imp 1743 17
imp 1744 17
all 1745
imp 1746 17
imp 1747 17
all 1748
imp 1749 17
imp 1750 331
imp 1751 17
imp 1752 17
imp 73 1753
imp 1754 17
imp 1755 17
all 1756
imp 1757 17
imp 1758 17
all 1759
imp 1760 17
imp 1742 1761
all 1762
imp 1763 17
imp 1738 1764
imp 1765 17
imp 1766 17
imp 29 1767
imp 1768 17
imp 1769 17
all 1770
imp 1771 17
imp 1772 17
all 1773
imp 1774 17
= 32 1725
imp 1776 17
all 1777
imp 1778 17
+ 1730 30
= 0 1780
imp 1781 17
all 1782
imp 1783 17
imp 1784 17
imp 1779 1785
imp 1786 17
imp 1742 724
all 1788
imp 1789 17
imp 1787 1790
imp 1791 17
imp 1792 17
imp 29 1793
imp 1794 17
imp 1795 17
all 1796
imp 1797 17
imp 1798 17
all 1799
imp 1800 17
* 0 108
+ 3 1802
= 1 1803
imp 1801 1804
imp 1775 1805
imp 1723 1806
all 1807
all 1808
spec 1809 366 789
spec 1718 1 1810
spec 1701 3 1811
+ 366 12
= 1813 367
spec 1684 12 789
= 1813 3
+ 12 12
+ 12 1817
+ 12 1818
+ 12 1819
= 3 367
= 367 3
+ 1819 12
= 1823 3
+ 1818 12
+ 12 1825
= 1826 13
= 1825 3
+ 1817 12
+ 12 1829
= 1830 13
+ 1817 3
+ 12 13
= 1832 1833
+ 12 1
+ 1835 3
+ 12 5
= 1836 1837
all 1838
spec 9 12 789
spec 1839 12 1840
spec 1834 12 1841
refl 1830
law 1843
subst 1831 1829 1818 1842 1844
+ 1818 3
+ 12 1832
= 1846 1847
spec 1839 1817 1840
spec 1848 12 1849
subst 1828 1830 1819 1845 1850
refl 1826
law 1852
subst 1827 1825 1819 1851 1853
+ 1819 3
+ 12 1846
= 1855 1856
spec 1839 1818 1840
spec 1857 12 1858
subst 1824 1826 1820 1854 1859
s 1819
= 3 1823
+ 1819 11
s 1863
s 3
= 1864 1865
add0 1819
law 1867
refl 1864
law 1869
subst 1866 1863 1819 1868 1870
addS 1819 11
law 1872
subst 1824 1864 1861 1871 1873
refl 1823
law 1875
subst 1862 1823 1861 1874 1876
= 367 1865
= 366 3
s 1818
= 3 1825
+ 1818 11
s 1882
= 1883 1865
add0 1818
law 1885
refl 1883
law 1887
subst 1884 1882 1818 1886 1888
addS 1818 11
law 1890
subst 1828 1883 1880 1889 1891
refl 1825
law 1893
subst 1881 1825 1880 1892 1894
= 366 1865
= 365 3
s 1817
= 3 1829
= 1829 3
+ 1817 11
s 1901
= 1902 1865
add0 1817
law 1904
refl 1902
law 1906
subst 1903 1901 1817 1905 1907
addS 1817 11
law 1909
subst 1900 1902 1898 1908 1910
refl 1829
law 1912
subst 1899 1829 1898 1911 1913
= 365 1865
= 3 1817
= 1817 3
+ 12 11
s 1918
= 1919 1865
add0 12
law 1921
refl 1919
law 1923
subst 1920 1918 12 1922 1924
addS 12 11
law 1926
subst 1917 1919 110 1925 1927
refl 1817
law 1929
subst 1916 1817 110 1928 1930
refl 365
law 1932
subst 1915 110 1817 1931 1933
subst 1897 1898 1829 1914 1934
subst 1897 1829 1818 1842 1935
refl 366
law 1937
subst 1896 365 1818 1936 1938
subst 1879 1880 1825 1895 1939
subst 1879 1825 1819 1851 1940
refl 367
law 1942
subst 1878 366 1819 1941 1943
subst 1822 1861 1823 1877 1944
subst 1822 1823 1820 1860 1945
subst 1821 367 1820 1946 1943
+ 3 12
= 1813 1948
refl 1813
law 1950
subst 1949 366 1819 1941 1951
subst 1816 1823 1820 1860 1952
subst 1816 1820 367 1947 1953
mp 1814 1815 1954
intro 1955
mp 1686 1812 1956
mp 1681 1957 789
mp 855 1958 789
subst 986 987 977 1658 1959
= 3 0
= 1060 1190
imp 1962 17
all 1963
imp 1964 17
+ 1195 508
= 1149 1966
imp 1967 17
all 1968
imp 1969 17
imp 1970 17
imp 1965 1971
imp 1972 17
= 1142 1175
imp 1974 17
all 1975
imp 1976 17
+ 1180 106
= 1149 1978
imp 1979 17
all 1980
imp 1981 17
imp 1982 17
imp 1977 1983
imp 1984 17
= 1251 1160
imp 1986 17
all 1987
imp 1988 17
+ 1165 803
= 1149 1990
imp 1991 17
all 1992
imp 1993 17
imp 1994 17
imp 1989 1995
imp 1996 17
= 94 1144
imp 1998 17
all 1999
imp 2000 17
+ 1150 92
= 1149 2002
imp 2003 17
all 2004
imp 2005 17
imp 2006 17
imp 2001 2007
imp 2008 17
+ 205 3
= 2010 1253
imp 2011 17
all 2012
imp 2013 17
+ 1258 75
= 168 2015
imp 2016 17
all 2017
imp 2018 17
imp 2019 17
imp 2014 2020
imp 2021 17
= 94 1268
imp 2023 17
all 2024
imp 2025 17
+ 1273 92
= 168 2027
imp 2028 17
all 2029
imp 2030 17
imp 2031 17
imp 2026 2032
imp 2033 17
= 1251 1283
imp 2035 17
all 2036
imp 2037 17
+ 1288 803
= 168 2039
imp 2040 17
all 2041
imp 2042 17
imp 2043 17
imp 2038 2044
imp 2045 17
= 1142 1298
imp 2047 17
all 2048
imp 2049 17
+ 1303 106
= 168 2051
imp 2052 17
all 2053
imp 2054 17
imp 2055 17
imp 2050 2056
imp 2057 17
= 3 984
imp 2058 2059
imp 2046 2060
imp 2034 2061
imp 2022 2062
imp 1249 2063
s 82
+ 2065 3
= 2066 1371
imp 2067 17
all 2068
imp 2069 17
+ 1377 82
= 1376 2071
imp 2072 17
all 2073
imp 2074 17
imp 2075 17
imp 2070 2076
imp 2077 17
= 2010 1387
imp 2079 17
all 2080
imp 2081 17
+ 1392 75
= 1376 2083
imp 2084 17
all 2085
imp 2086 17
imp 2087 17
imp 2082 2088
imp 2089 17
= 94 1402
imp 2091 17
all 2092
imp 2093 17
+ 1407 92
= 1376 2095
imp 2096 17
all 2097
imp 2098 17
imp 2099 17
imp 2094 2100
imp 2101 17
* 12 75
+ 11 2103
+ 2104 976
* 567 803
+ 2105 2106
+ 2107 570
= 3 2108
imp 1430 2109
imp 2102 2110
imp 2090 2111
imp 2078 2112
imp 1369 2113
all 2114
s 108
+ 2116 3
= 2117 1493
imp 2118 17
all 2119
imp 2120 17
+ 1498 108
= 124 2122
imp 2123 17
all 2124
imp 2125 17
imp 2126 17
imp 2121 2127
imp 2128 17
= 2066 1508
imp 2130 17
all 2131
imp 2132 17
+ 1513 82
= 124 2134
imp 2135 17
all 2136
imp 2137 17
imp 2138 17
imp 2133 2139
imp 2140 17
+ 11 1044
+ 2142 988
+ 2143 568
+ 2144 570
= 3 2145
imp 1551 2146
imp 1536 2147
imp 2141 2148
imp 2129 2149
imp 1491 2150
all 2151
all 2152
* 74 1449
s 2154
= 58 2155
imp 2156 17
all 2157
imp 2158 17
* 3 2155
+ 2160 0
= 1561 2161
imp 2162 17
all 2163
imp 2164 17
imp 2165 17
imp 2159 2166
imp 2167 17
imp 2168 468
imp 2169 17
imp 2170 17
all 2171
imp 2172 17
imp 2173 17
all 2174
imp 2175 17
imp 2176 331
imp 2177 17
imp 2178 17
imp 73 2179
imp 2180 17
imp 2181 17
all 2182
imp 2183 17
imp 2184 17
all 2185
imp 2186 17
imp 386 2187
all 2188
imp 2189 17
imp 382 2190
imp 2191 17
imp 2192 17
imp 29 2193
imp 2194 17
imp 2195 17
all 2196
imp 2197 17
imp 2198 17
all 2199
imp 2200 17
s 393
+ 2202 3
* 12 124
s 2204
= 2203 2205
imp 2206 17
all 2207
imp 2208 17
* 3 2205
+ 2210 393
= 807 2211
imp 2212 17
all 2213
imp 2214 17
imp 2215 17
imp 2209 2216
imp 2217 17
* 110 124
s 2219
= 204 2220
imp 2221 17
all 2222
imp 2223 17
* 3 2220
+ 2225 33
= 807 2226
imp 2227 17
all 2228
imp 2229 17
imp 2230 17
imp 2224 2231
imp 2232 17
* 365 124
s 2234
= 32 2235
imp 2236 17
all 2237
imp 2238 17
* 3 2235
+ 2240 30
= 807 2241
imp 2242 17
all 2243
imp 2244 17
imp 2245 17
imp 2239 2246
imp 2247 17
* 366 124
s 2249
= 58 2250
imp 2251 17
all 2252
imp 2253 17
* 3 2250
+ 2255 0
= 807 2256
imp 2257 17
all 2258
imp 2259 17
imp 2260 17
imp 2254 2261
imp 2262 17
+ 11 1061
+ 2264 565
+ 2265 568
+ 2266 570
= 3 2267
imp 2263 2268
imp 2248 2269
imp 2233 2270
imp 2218 2271
imp 2201 2272
all 2273
all 2274
all 2275
* 74 1561
s 2277
= 58 2278
imp 2279 17
all 2280
imp 2281 17
v n27
* 3 2278
+ 2284 0
= 2283 2285
imp 2286 17
all 2287
imp 2288 17
imp 2289 17
imp 2282 2290
imp 2291 17
imp 2292 468
imp 2293 17
imp 2294 17
all 2295
imp 2296 17
imp 2297 17
all 2298
imp 2299 17
imp 2300 331
imp 2301 17
imp 2302 17
imp 73 2303
imp 2304 17
imp 2305 17
all 2306
imp 2307 17
imp 2308 17
all 2309
imp 2310 17
imp 386 2311
all 2312
imp 2313 17
imp 382 2314
imp 2315 17
imp 2316 17
imp 29 2317
imp 2318 17
imp 2319 17
all 2320
imp 2321 17
imp 2322 17
all 2323
imp 2324 17
* 12 807
s 2326
= 167 2327
imp 2328 17
all 2329
imp 2330 17
* 3 2327
+ 2332 52
= 586 2333
imp 2334 17
all 2335
imp 2336 17
imp 2337 17
imp 2331 2338
imp 2339 17
* 110 807
s 2341
= 204 2342
imp 2343 17
all 2344
imp 2345 17
* 3 2342
+ 2347 33
= 586 2348
imp 2349 17
all 2350
imp 2351 17
imp 2352 17
imp 2346 2353
imp 2354 17
* 365 807
s 2356
= 32 2357
imp 2358 17
all 2359
imp 2360 17
* 3 2357
+ 2362 30
= 586 2363
imp 2364 17
all 2365
imp 2366 17
imp 2367 17
imp 2361 2368
imp 2369 17
* 366 807
s 2371
= 58 2372
imp 2373 17
all 2374
imp 2375 17
* 3 2372
+ 2377 0
= 586 2378
imp 2379 17
all 2380
imp 2381 17
imp 2382 17
imp 2376 2383
imp 2384 17
imp 2385 572
imp 2370 2386
imp 2355 2387
imp 2340 2388
imp 2325 2389
all 2390
all 2391
all 2392
all 2393
v n28
= 2395 395
imp 2396 17
all 2397
imp 2398 17
imp 2399 17
imp 392 2400
imp 2401 17
imp 2402 468
imp 2403 17
imp 2404 17
all 2405
imp 2406 17
imp 2407 17
all 2408
imp 2409 17
imp 2410 331
imp 2411 17
imp 2412 17
imp 73 2413
imp 2414 17
imp 2415 17
all 2416
imp 2417 17
imp 2418 17
all 2419
imp 2420 17
imp 386 2421
all 2422
imp 2423 17
imp 382 2424
imp 2425 17
imp 2426 17
imp 29 2427
imp 2428 17
imp 2429 17
all 2430
imp 2431 17
imp 2432 17
all 2433
imp 2434 17
= 593 510
imp 2436 17
all 2437
imp 2438 17
imp 2439 17
imp 507 2440
imp 2441 17
= 593 525
imp 2443 17
all 2444
imp 2445 17
imp 2446 17
imp 523 2447
imp 2448 17
= 593 540
imp 2450 17
all 2451
imp 2452 17
imp 2453 17
imp 538 2454
imp 2455 17
= 593 555
imp 2457 17
all 2458
imp 2459 17
imp 2460 17
imp 553 2461
imp 2462 17
imp 2463 572
imp 2456 2464
imp 2449 2465
imp 2442 2466
imp 2435 2467
all 2468
all 2469
all 2470
all 2471
all 2472
spec 583 393 1640
spec 2473 108 2474
spec 2394 803 2475
spec 2276 106 2476
spec 2153 508 2477
spec 2115 240 2478
spec 2064 1 2479
mp 1681 2480 789
mp 2009 2481 789
mp 1997 2482 789
mp 1985 2483 789
mp 1973 2484 789
refl 1
law 2486
subst 1961 1 967 2485 2487
subst 985 1 977 1960 2488
mp 978 789 2489
intro 2490
gen 2491
mp 857 960 2492
intro 2493
dne 2494
mp 806 789 2495
intro 2496
gen 2497
mp 637 794 2498
intro 2499
dne 2500
intro 2501
intro 2502
intro 2503
intro 2504
intro 2505
intro 2506
intro 2507
intro 2508
intro 2509
gen 2510
gen 2511
gen 2512
gen 2513
gen 2514
gen 2515
gen 2516
gen 2517
gen 2518
gen 2519
gen 2520
gen 2521
gen 2522
intro 2523
intro 2524
intro 2525
intro 789
mp 585 2526 2527
intro 2528
mp 364 2529 2527
intro 2530
+ 2 1865
+ 1 1865
+ 0 2533
= 2532 2534
imp 7 2535
all 2536
+ 5 11
+ 3 11
+ 1 2539
= 2538 2540
ind 7
+ 2 11
= 2543 3
+ 0 3
= 2 2545
+ 1 11
= 3 2547
add0 3
law 2549
refl 2539
law 2551
subst 2548 2539 3 2550 2552
refl 5
law 2554
subst 2546 3 2539 2553 2555
add0 5
law 2557
subst 2544 5 2540 2556 2558
mp 2541 2542 2559
+ 30 0
+ 2561 50
= 2562 3
s 4
+ 2561 1
s 2565
= 2566 3
s 6
+ 30 2
s 2569
= 2570 3
s 5
+ 0 2572
+ 30 313
= 2574 1719
+ 0 50
= 3 2576
addS 1 3
law 2578
refl 2533
law 2580
subst 2577 2533 2572 2579 2581
refl 2573
law 2583
subst 2575 2572 2533 2582 2584
= 3 2574
addS 0 5
law 2587
subst 2586 2573 2568 2588 2584
subst 2571 2573 2534 2585 2589
= 2566 1865
refl 2564
law 2592
subst 2591 4 6 789 2593
subst 2567 2568 2534 2590 2594
addS 2 3
law 2596
subst 2563 2564 2534 2595 2597
intro 2598
gen 2599
mp 2537 2560 2600
gen 2601
gen 2602
mp 10 2531 2603"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ n2) + n12) = n7) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n7 + n12) = n2) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n7 + n12) = n2) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n2) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n8))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n14) = n9) → False)) → False) → (n13 = 0)) → ((((∀ n14 : Nat, (((n9 + n14) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n9 + n14) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n9) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n13) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n11 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + n2)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n4)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) → False)) → False) → (((∀ n7 : Nat, ((n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) + n5)) → False)) → False) → False)) → False) → (n6 = ((((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n4)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, (((n13 + n16) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n13) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n13) * n17))) + n14)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n18) + n19) = n13) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n18) * n1))) → False)) → False) → (((∀ n23 : Nat, ((n0 = ((n23 * (Nat.succ ((Nat.succ n18) * n1))) + n21)) → False)) → False) → False)) → False) → ((((((((∀ n23 : Nat, ((((Nat.succ n13) + n23) = n18) → False)) → False) → (n22 = 0)) → ((((∀ n23 : Nat, (((n18 + n23) = n13) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((((n18 + n23) = n13) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n13) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n13) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n13) * n28))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n18) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n18) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n18) * n28))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n23) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n25 * n26) * n22) = n24) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n20 = (n21 * n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n13) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n13) * n17))) + n15)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n18) + n19) = n13) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n18) * n3))) → False)) → False) → (((∀ n23 : Nat, ((n2 = ((n23 * (Nat.succ ((Nat.succ n18) * n3))) + n21)) → False)) → False) → False)) → False) → ((((((((∀ n23 : Nat, ((((Nat.succ n13) + n23) = n18) → False)) → False) → (n22 = 0)) → ((((∀ n23 : Nat, (((n18 + n23) = n13) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((((n18 + n23) = n13) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n13) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n13) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n13) * n28))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n18) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n18) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n18) * n28))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n23) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n25 * n26) * n22) = n24) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n20 = (n21 * n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n14 = (n15 + (n13 * n4))))))))) → (((((∀ n13 : Nat, ((((Nat.succ n5) + n13) = (Nat.succ ((Nat.succ 0) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ 0) * n1))) + n5)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n6) + n13) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n6)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n7) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n7)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) → False)) → False) → (((∀ n13 : Nat, ((n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) + n8)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ 0) * n3))) + n9)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + n10)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) → False)) → False) → (((∀ n13 : Nat, ((n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) + n12)) → False)) → False) → False)) → False) → (((((0 + ((Nat.succ 0) * n5)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n6)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n7)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n8)) = (((((0 + ((Nat.succ 0) * n9)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n10)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n11)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n12)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4))))))))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((((∃ n12 : Nat, (((Nat.succ n2) + n12) = n7)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n7 + n12) = n2)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n7 + n12) = n2) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n2)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n2) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n2) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9)))))))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n8))) + n6)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)))) ∧ ((((∃ n14 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) + n14) = n9)) → (n13 = 0)) ∧ ((∃ n14 : Nat, ((n9 + n14) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n9 + n14) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n9)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n13) = n15))))))))))) ∧ (n11 = (n12 * n13)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) → (((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ 0) * n1))) + n2)))) → (((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n3)))) → (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n4)))) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)))) ∧ (∃ n7 : Nat, (n0 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) + n5)))) → (n6 = ((((0 + ((Nat.succ 0) * n2)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n4)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n5))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∀ n13 : Nat, (∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, ((n13 + n16) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ (((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n13) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n13) * n17))) + n14)))) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n18) + n19) = n13)) → (∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n18) * n1)))) ∧ (∃ n23 : Nat, (n0 = ((n23 * (Nat.succ ((Nat.succ n18) * n1))) + n21)))) ∧ ((((∃ n23 : Nat, (((Nat.succ n13) + n23) = n18)) → (n22 = 0)) ∧ ((∃ n23 : Nat, ((n18 + n23) = n13)) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (((n18 + n23) = n13) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n13)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n13) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n13) * n28))) + n24)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n18)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n18) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n18) * n28))) + n25)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n23)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)))))))) ∧ (((n25 * n26) * n22) = n24))))))))))) ∧ (n20 = (n21 * n22)))))) ∧ ((∃ n21 : Nat, (((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))))))))))))))) → ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ (((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n13) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n13) * n17))) + n15)))) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n18) + n19) = n13)) → (∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ ((Nat.succ n18) * n3)))) ∧ (∃ n23 : Nat, (n2 = ((n23 * (Nat.succ ((Nat.succ n18) * n3))) + n21)))) ∧ ((((∃ n23 : Nat, (((Nat.succ n13) + n23) = n18)) → (n22 = 0)) ∧ ((∃ n23 : Nat, ((n18 + n23) = n13)) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (((n18 + n23) = n13) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n13)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n13) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n13) * n28))) + n24)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n18)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n18) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n18) * n28))) + n25)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n23)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)))))))) ∧ (((n25 * n26) * n22) = n24))))))))))) ∧ (n20 = (n21 * n22)))))) ∧ ((∃ n21 : Nat, (((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))))))))))))))) → (n14 = (n15 + (n13 * n4))))))))) → (((∃ n13 : Nat, (((Nat.succ n5) + n13) = (Nat.succ ((Nat.succ 0) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ 0) * n1))) + n5)))) → (((∃ n13 : Nat, (((Nat.succ n6) + n13) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n1))) + n6)))) → (((∃ n13 : Nat, (((Nat.succ n7) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n1))) + n7)))) → (((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1)))) ∧ (∃ n13 : Nat, (n0 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n1))) + n8)))) → (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ 0) * n3))) + n9)))) → (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + n10)))) → (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n3))) + n11)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3)))) ∧ (∃ n13 : Nat, (n2 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n3))) + n12)))) → (((((0 + ((Nat.succ 0) * n5)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n6)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n7)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n8)) = (((((0 + ((Nat.succ 0) * n9)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n10)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) * n11)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n12)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * n4))))))))))))))))))))))))))) :=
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
